module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin F. Stout, "Fine-Grained Computation
   in 3-Space: Matrix Multiplication and Graph Problems", arXiv:2412.14441,
   https://arxiv.org/abs/2412.14441. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.LinearAlgebra.Matrix.BilinearScheme
public import Papers.arxiv_2412_14441.MeshModel
public import Papers.arxiv_2412_14441.LowerBounds
public import Papers.arxiv_2412_14441.Routing
public import Papers.arxiv_2412_14441.RingBlockOps
public import Papers.arxiv_2412_14441.RingSubgrids
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2 (Theorem 2): Optimal `Θ(n^(2/3))` Ring Matrix Multiplication in 3-Space (Algorithm B)

This module formalizes **Algorithm B** and **Theorem 2** (`thm:3dringmult`) from Quentin F. Stout,
"Fine-Grained Computation in 3-Space: Matrix Multiplication and Graph Problems"
(`arXiv:2412.14441`).

* Given two `n × n` matrices over any (not necessarily commutative) ring `α` stored in a 3-D mesh
  of volume `Θ(n^2)` (side length `L(n) = Θ(n^(2/3))`), Algorithm B computes their product `A * B`
  in `Θ(n^(2/3))` steps using `6` ring registers per processor.
* This matches Gentleman's communication lower bound (`gentleman_lower_bound_3D`) up to constant
  factors and is optimal over 3-D meshes of arbitrary size.

## Main definitions

* `Papers.arxiv_2412_14441.ringSide`, `Papers.arxiv_2412_14441.ringPos`,
  `Papers.arxiv_2412_14441.algBForN`: `Θ(n^(2/3))`-step 3-D ring matrix multiplication program
  on a `Θ(n^2)`-volume 3-D mesh.

## Main results

* `Papers.arxiv_2412_14441.run_algBForN`: exactness of Algorithm B over every `[Ring α]`.
* `Papers.arxiv_2412_14441.theorem_2_ring_matmul_3d`: Theorem 2 (`thm:3dringmult`) — exact ring
  matrix multiplication in `Θ(n^(2/3))` time on a `Θ(n^2)` 3-D mesh, together with universal
  `Ω(n^(2/3))` optimality over 3-D meshes of arbitrary size.
-/

public section

namespace Papers.arxiv_2412_14441

/-! ### Recursive Algorithm B -/

/-- Single-block load step for `A` (if `isA = true`) or `B` (if `isA = false`) in wave `w`:
copies register `0`/`1`, routes `(r₁, c₁)` into child block `(0, 0, 0)`, broadcasts to all `q^3`
child blocks, and accumulates `coeff • reg 4` into `reg 0`/`1` on `G_{k+1}`. -/
private noncomputable def loadBlockStep (k h : ℕ) (w : Fin ringW) (isA : Bool)
    (r₁ c₁ : Fin ringB) : RingMesh3D (boxSide k (h + 1)) 6 :=
  let regTarget : Fin 6 := if isA then 0 else 1
  let copyIn : RingMesh3D (boxSide k (h + 1)) 6 :=
    localRing3D fun _ r => if r = 3 then .load (.self regTarget) else .load (.self r)
  let routeIn : RingMesh3D (boxSide k (h + 1)) 6 :=
    RingMesh3D.routePermRegs (blockSendPerm k h r₁ c₁) (fun r => decide (r = 3))
  let bcast : RingMesh3D (boxSide k (h + 1)) 6 :=
    castRing3D (boxSide_succ k h).symm
      (RingMesh3D.broadcastBlock3D (M := ringQ) (S := boxSide (k + 1) h) 3 4 5)
  let accum : RingMesh3D (boxSide k (h + 1)) 6 :=
    localRing3D fun p r =>
      if r = regTarget ∧ inSubgrid (k + 1) p then
        let coeff := if isA then leftW w (blockOfCoord k h p) r₁ c₁
                     else rightW w (blockOfCoord k h p) r₁ c₁
        .addZsmul (.self regTarget) coeff (.self 4)
      else .load (.self r)
  ((copyIn.seq routeIn).seq bcast).seq accum

/-- Single-block accumulation step back into `storeC` (reg `2`) on the `(r₁, c₁)` slice of `G_k`. -/
private noncomputable def accumOutBlockStep (k h : ℕ) (w : Fin ringW)
    (r₁ c₁ : Fin ringB) : RingMesh3D (boxSide k (h + 1)) 6 :=
  let scaleOut : RingMesh3D (boxSide k (h + 1)) 6 :=
    localRing3D fun p r =>
      if r = 3 then .addZsmul .none (outW w (blockOfCoord k h p) r₁ c₁) (.self 2)
      else .load (.self r)
  let redSum : RingMesh3D (boxSide k (h + 1)) 6 :=
    castRing3D (boxSide_succ k h).symm
      (RingMesh3D.reduceSumBlock3D (M := ringQ) (S := boxSide (k + 1) h) 3 4 5)
  let routeBack : RingMesh3D (boxSide k (h + 1)) 6 :=
    RingMesh3D.routePermRegs (blockSendPerm k h r₁ c₁).symm (fun r => decide (r = 4))
  let addToC : RingMesh3D (boxSide k (h + 1)) 6 :=
    localRing3D fun p r =>
      if r = 2 ∧ ∃ ij : Fin (ringB ^ h) × Fin (ringB ^ h),
          entryCoord k (h + 1) (mkBlockIdx h r₁ ij.1, mkBlockIdx h c₁ ij.2) = p then
        .add (.self 2) (.self 4)
      else .load (.self r)
  ((scaleOut.seq redSum).seq routeBack).seq addToC

/-- Recursive **Algorithm B** (`algB k h`) multiplying `B^h × B^h` ring matrices stored in
registers `0` and `1` on subgrid `G_k` inside a `boxSide k h` cube, writing `A * B` into register
`2` on `G_k`, while leaving registers `0, 1, 2` untouched on ancestor subgrids `G_j` (`j < k`). -/
private noncomputable def algB : (k h : ℕ) → RingMesh3D (boxSide k h) 6
  | k, 0 =>
    localRing3D fun p r =>
      if r = 2 ∧ inSubgrid k p then .mul (.self 0) (.self 1) else .load (.self r)
  | k, h + 1 =>
    let clearC : RingMesh3D (boxSide k (h + 1)) 6 :=
      localRing3D fun p r => if r = 2 ∧ inSubgrid k p then .zero else .load (.self r)
    let waveProg (w : Fin ringW) : RingMesh3D (boxSide k (h + 1)) 6 :=
      let clearChildAB : RingMesh3D (boxSide k (h + 1)) 6 :=
        localRing3D fun p r =>
          if (r = 0 ∨ r = 1) ∧ inSubgrid (k + 1) p then .zero else .load (.self r)
      let loadA := seqListRing3D (blockPairs.map fun rc => loadBlockStep k h w true rc.1 rc.2)
      let loadB := seqListRing3D (blockPairs.map fun rc => loadBlockStep k h w false rc.1 rc.2)
      let child := algB (k + 1) h
      let parChild : RingMesh3D (boxSide k (h + 1)) 6 :=
        RingMesh3D.parallelGrid 0 0 0 child.steps (fun _ : Coord3D ringQ => child)
      let accumC := seqListRing3D (blockPairs.map fun rc => accumOutBlockStep k h w rc.1 rc.2)
      ((((clearChildAB.seq loadA).seq loadB).seq parChild).seq accumC)
    clearC.seq (seqListRing3D ((List.finRange ringW).map waveProg))

/-! ### Step-Count Recurrence for Algorithm B (`O(boxSide k h)`) -/

/-- Per-level communication overhead constant for Algorithm B. -/
noncomputable def ringStepConstC : ℕ := 60 * ringW * ringB ^ 2 + 2

/-- Overall step-count constant for Algorithm B (`≤ ringStepConstK * boxSide k h`). -/
noncomputable def ringStepConstK : ℕ := ringStepConstC * ringQ

private theorem steps_loadBlockStep (k h : ℕ) (w : Fin ringW) (isA : Bool) (r₁ c₁ : Fin ringB) :
    (loadBlockStep k h w isA r₁ c₁).steps = 17 * boxSide k (h + 1) + 5 := by
  dsimp only [loadBlockStep]
  simp only [RingMesh3D.steps_seq, RingMesh3D.steps_routePermRegs, steps_castRing3D,
    RingMesh3D.steps_broadcastBlock3D, steps_localRing3D, ← boxSide_succ]
  ring

private theorem steps_accumOutBlockStep (k h : ℕ) (w : Fin ringW) (r₁ c₁ : Fin ringB) :
    (accumOutBlockStep k h w r₁ c₁).steps = 17 * boxSide k (h + 1) + 5 := by
  dsimp only [accumOutBlockStep]
  simp only [RingMesh3D.steps_seq, RingMesh3D.steps_routePermRegs, steps_castRing3D,
    RingMesh3D.steps_reduceSumBlock3D, steps_localRing3D, ← boxSide_succ]
  ring

private theorem steps_algB_le : ∀ (h k : ℕ), (algB k h).steps ≤ ringStepConstK * boxSide k h
  | 0, k => by
    dsimp only [algB]
    rw [steps_localRing3D]
    have hC : 1 ≤ ringStepConstC := by dsimp [ringStepConstC]; omega
    have hQ : 1 ≤ ringQ := ringQ_pos
    have hK : 1 ≤ ringStepConstK := by dsimp [ringStepConstK]; nlinarith
    have hS := boxSide_ge_two k 0
    nlinarith
  | h + 1, k => by
    dsimp only [algB]
    rw [RingMesh3D.steps_seq, steps_seqListRing3D, steps_localRing3D, List.map_map]
    have hwave : ∀ w : Fin ringW,
        (RingMesh3D.steps ∘ fun w : Fin ringW =>
          ((((localRing3D (L := boxSide k (h + 1)) (R := 6) fun p r =>
              if (r = 0 ∨ r = 1) ∧ inSubgrid (k + 1) p then .zero else .load (.self r)).seq
            (seqListRing3D (blockPairs.map fun rc => loadBlockStep k h w true rc.1 rc.2))).seq
            (seqListRing3D (blockPairs.map fun rc => loadBlockStep k h w false rc.1 rc.2))).seq
            (RingMesh3D.parallelGrid 0 0 0 (algB (k + 1) h).steps
              (fun _ : Coord3D ringQ => algB (k + 1) h))).seq
            (seqListRing3D (blockPairs.map fun rc => accumOutBlockStep k h w rc.1 rc.2))) w =
        (algB (k + 1) h).steps + 1 + 3 * (ringB * ringB) * (17 * boxSide k (h + 1) + 5) := by
      intro w
      simp only [Function.comp_apply, RingMesh3D.steps_seq, steps_seqListRing3D,
        RingMesh3D.steps_parallelGrid, steps_localRing3D, List.map_map]
      have hsumA : (blockPairs.map (RingMesh3D.steps ∘ fun rc =>
          loadBlockStep k h w true rc.1 rc.2)).sum =
          (ringB * ringB) * (17 * boxSide k (h + 1) + 5) := by
        have hconst : (blockPairs.map (RingMesh3D.steps ∘ fun rc =>
            loadBlockStep k h w true rc.1 rc.2)) =
            List.replicate blockPairs.length (17 * boxSide k (h + 1) + 5) := by
          refine List.ext_getElem (by simp) fun i hi _ => ?_
          simp only [List.getElem_map, Function.comp_apply, steps_loadBlockStep,
            List.getElem_replicate]
        rw [hconst, List.sum_replicate, smul_eq_mul, blockPairs_length]
      have hsumB : (blockPairs.map (RingMesh3D.steps ∘ fun rc =>
          loadBlockStep k h w false rc.1 rc.2)).sum =
          (ringB * ringB) * (17 * boxSide k (h + 1) + 5) := by
        have hconst : (blockPairs.map (RingMesh3D.steps ∘ fun rc =>
            loadBlockStep k h w false rc.1 rc.2)) =
            List.replicate blockPairs.length (17 * boxSide k (h + 1) + 5) := by
          refine List.ext_getElem (by simp) fun i hi _ => ?_
          simp only [List.getElem_map, Function.comp_apply, steps_loadBlockStep,
            List.getElem_replicate]
        rw [hconst, List.sum_replicate, smul_eq_mul, blockPairs_length]
      have hsumC : (blockPairs.map (RingMesh3D.steps ∘ fun rc =>
          accumOutBlockStep k h w rc.1 rc.2)).sum =
          (ringB * ringB) * (17 * boxSide k (h + 1) + 5) := by
        have hconst : (blockPairs.map (RingMesh3D.steps ∘ fun rc =>
            accumOutBlockStep k h w rc.1 rc.2)) =
            List.replicate blockPairs.length (17 * boxSide k (h + 1) + 5) := by
          refine List.ext_getElem (by simp) fun i hi _ => ?_
          simp only [List.getElem_map, Function.comp_apply, steps_accumOutBlockStep,
            List.getElem_replicate]
        rw [hconst, List.sum_replicate, smul_eq_mul, blockPairs_length]
      rw [hsumA, hsumB, hsumC]
      ring
    have hlist_eq : ((List.finRange ringW).map (RingMesh3D.steps ∘ fun w =>
          ((((localRing3D (L := boxSide k (h + 1)) (R := 6) fun p r =>
              if (r = 0 ∨ r = 1) ∧ inSubgrid (k + 1) p then .zero else .load (.self r)).seq
            (seqListRing3D (blockPairs.map fun rc => loadBlockStep k h w true rc.1 rc.2))).seq
            (seqListRing3D (blockPairs.map fun rc => loadBlockStep k h w false rc.1 rc.2))).seq
            (RingMesh3D.parallelGrid 0 0 0 (algB (k + 1) h).steps
              (fun _ : Coord3D ringQ => algB (k + 1) h))).seq
            (seqListRing3D (blockPairs.map fun rc => accumOutBlockStep k h w rc.1 rc.2)))).sum =
        ringW * ((algB (k + 1) h).steps + 1 +
          3 * (ringB * ringB) * (17 * boxSide k (h + 1) + 5)) := by
      have hrep : ((List.finRange ringW).map (RingMesh3D.steps ∘ fun w =>
          ((((localRing3D (L := boxSide k (h + 1)) (R := 6) fun p r =>
              if (r = 0 ∨ r = 1) ∧ inSubgrid (k + 1) p then .zero else .load (.self r)).seq
            (seqListRing3D (blockPairs.map fun rc => loadBlockStep k h w true rc.1 rc.2))).seq
            (seqListRing3D (blockPairs.map fun rc => loadBlockStep k h w false rc.1 rc.2))).seq
            (RingMesh3D.parallelGrid 0 0 0 (algB (k + 1) h).steps
              (fun _ : Coord3D ringQ => algB (k + 1) h))).seq
            (seqListRing3D (blockPairs.map fun rc => accumOutBlockStep k h w rc.1 rc.2)))) =
          List.replicate ringW
            ((algB (k + 1) h).steps + 1 + 3 * (ringB * ringB) * (17 * boxSide k (h + 1) + 5)) := by
        refine List.ext_getElem (by simp) fun i hi _ => ?_
        simp only [List.getElem_map, List.getElem_replicate]
        exact hwave _
      rw [hrep, List.sum_replicate, smul_eq_mul]
    rw [hlist_eq]
    have ih := steps_algB_le h (k + 1)
    have hL2 := boxSide_ge_two k (h + 1)
    have hW1 := ringW_pos
    have hB1 : 1 ≤ ringB ^ 2 := Nat.one_le_pow 2 ringB ringB_pos
    have hWq := ringW_add_one_le_ringQ
    have hsucc := boxSide_succ k h
    have hoverhead : 1 + ringW * (1 + 3 * (ringB * ringB) * (17 * boxSide k (h + 1) + 5)) ≤
        ringStepConstC * boxSide k (h + 1) := by
      dsimp only [ringStepConstC]
      have hsq : ringB * ringB = ringB ^ 2 := by ring
      rw [hsq]
      have h15 : 15 * (ringW * ringB ^ 2) ≤ 8 * (ringW * ringB ^ 2) * boxSide k (h + 1) := by
        have h1 : 15 ≤ 8 * boxSide k (h + 1) := by omega
        calc 15 * (ringW * ringB ^ 2) = (ringW * ringB ^ 2) * 15 := by ring
          _ ≤ (ringW * ringB ^ 2) * (8 * boxSide k (h + 1)) := Nat.mul_le_mul_left _ h1
          _ = 8 * (ringW * ringB ^ 2) * boxSide k (h + 1) := by ring
      have hWle : ringW ≤ ringW * ringB ^ 2 * boxSide k (h + 1) := by
        have h1 : 1 ≤ ringB ^ 2 * boxSide k (h + 1) := by nlinarith
        calc ringW = ringW * 1 := by ring
          _ ≤ ringW * (ringB ^ 2 * boxSide k (h + 1)) := Nat.mul_le_mul_left _ h1
          _ = ringW * ringB ^ 2 * boxSide k (h + 1) := by ring
      linarith
    have hKeq : ringStepConstC * boxSide k (h + 1) = ringStepConstK * boxSide (k + 1) h := by
      dsimp only [ringStepConstK]; rw [hsucc]; ring
    calc 1 + ringW * ((algB (k + 1) h).steps + 1 +
            3 * (ringB * ringB) * (17 * boxSide k (h + 1) + 5))
        = ringW * (algB (k + 1) h).steps +
            (1 + ringW * (1 + 3 * (ringB * ringB) * (17 * boxSide k (h + 1) + 5))) := by ring
      _ ≤ ringW * (ringStepConstK * boxSide (k + 1) h) + ringStepConstC * boxSide k (h + 1) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ ih) hoverhead
      _ = (ringW + 1) * (ringStepConstK * boxSide (k + 1) h) := by rw [hKeq]; ring
      _ ≤ ringQ * (ringStepConstK * boxSide (k + 1) h) := Nat.mul_le_mul_right _ hWq
      _ = ringStepConstK * boxSide k (h + 1) := by rw [hsucc]; ring

/-! ### Exactness and Frame Invariant for Recursive Algorithm B -/

private theorem run_loadBlockStep (k h : ℕ) (w : Fin ringW) (isA : Bool) (r₁ c₁ : Fin ringB)
    (α : Type*) [Ring α] (cfg : Coord3D (boxSide k (h + 1)) → Fin 6 → α) :
    (∀ (b : Coord3D ringQ) (ij : Fin (ringB ^ h) × Fin (ringB ^ h)),
      ((loadBlockStep k h w isA r₁ c₁).toMesh3D α).run cfg
          (childPt k h b (entryCoord (k + 1) h ij)) (if isA then 0 else 1) =
        cfg (childPt k h b (entryCoord (k + 1) h ij)) (if isA then 0 else 1) +
          (if isA then leftW w b r₁ c₁ else rightW w b r₁ c₁) •
            cfg (entryCoord k (h + 1) (mkBlockIdx h r₁ ij.1, mkBlockIdx h c₁ ij.2))
              (if isA then 0 else 1)) ∧
    (∀ p (r : Fin 6), r ≠ (if isA then 0 else 1) → r.val < 3 →
      ((loadBlockStep k h w isA r₁ c₁).toMesh3D α).run cfg p r = cfg p r) ∧
    (∀ p (r : Fin 6), ¬ inSubgrid (k + 1) p → r.val < 3 →
      ((loadBlockStep k h w isA r₁ c₁).toMesh3D α).run cfg p r = cfg p r) := by
  dsimp only [loadBlockStep]
  simp only [RingMesh3D.toMesh3D_seq, Mesh3D.run_seq]
  set regT : Fin 6 := if isA then 0 else 1
  set c1 := ((localRing3D (L := boxSide k (h + 1)) (R := 6)
    (fun _ r => if r = 3 then .load (.self regT) else .load (.self r))).toMesh3D α).run cfg
  have hc1_3 : ∀ p, c1 p 3 = cfg p regT := fun p => by
    dsimp only [c1]
    rw [run_localRing3D]
    simp
  have hc1_lt3 : ∀ p (r : Fin 6), r.val < 3 → c1 p r = cfg p r := fun p r hr => by
    dsimp only [c1]
    rw [run_localRing3D]
    have hne : r ≠ 3 := fun h => by subst h; omega
    simp [hne]
  set c2 := ((RingMesh3D.routePermRegs (blockSendPerm k h r₁ c₁)
    (fun r => decide (r = 3))).toMesh3D α).run c1
  have hc2_3 : ∀ p, c2 p 3 = cfg ((blockSendPerm k h r₁ c₁).symm p) regT := fun p => by
    dsimp only [c2]
    rw [RingMesh3D.run_routePermRegs]
    simp [hc1_3]
  have hc2_lt3 : ∀ p (r : Fin 6), r.val < 3 → c2 p r = cfg p r := fun p r hr => by
    dsimp only [c2]
    rw [RingMesh3D.run_routePermRegs]
    have hne : r ≠ 3 := fun h => by subst h; omega
    simp [hne, hc1_lt3 p r hr]
  set c3 := ((castRing3D (boxSide_succ k h).symm
    (RingMesh3D.broadcastBlock3D (M := ringQ) (S := boxSide (k + 1) h) (R := 6) 3 4 5)).toMesh3D
    α).run c2
  have hc3_4 : ∀ (b : Coord3D ringQ) (lp : Coord3D (boxSide (k + 1) h)),
      c3 (childPt k h b lp) 4 = cfg ((blockSendPerm k h r₁ c₁).symm (childPt k h childZeroBlock lp))
        regT := by
    intro b lp
    rw [← castCoord3D_childPt k h b lp]
    dsimp only [c3]
    rw [run_castRing3D]
    have hbr := (RingMesh3D.run_broadcastBlock3D (M := ringQ) (S := boxSide (k + 1) h)
      (boxSide_pos (k + 1) h) (3 : Fin 6) 4 5 (by decide) α
      (fun q => c2 ((boxSide_succ k h).symm ▸ q))).1 b lp
    rw [hbr]
    have hz : ((⟨0, by have := b.1.isLt; omega⟩, ⟨0, by have := b.2.1.isLt; omega⟩,
        ⟨0, by have := b.2.2.isLt; omega⟩) : Coord3D ringQ) = childZeroBlock := rfl
    rw [hz, castCoord3D_childPt k h childZeroBlock lp, hc2_3]
  have hc3_lt3 : ∀ p (r : Fin 6), r.val < 3 → c3 p r = cfg p r := by
    intro p r hr
    have hne4 : r ≠ 4 := fun h => by subst h; omega
    have hne5 : r ≠ 5 := fun h => by subst h; omega
    let p' : Coord3D (ringQ * boxSide (k + 1) h) := (boxSide_succ k h) ▸ p
    have hp' : ((boxSide_succ k h).symm ▸ p' : Coord3D (boxSide k (h + 1))) = p :=
      castCoord3D_symm_cancel (boxSide_succ k h) p
    rw [← hp']
    dsimp only [c3]
    rw [run_castRing3D]
    have hbr := (RingMesh3D.run_broadcastBlock3D (M := ringQ) (S := boxSide (k + 1) h)
      (boxSide_pos (k + 1) h) (3 : Fin 6) 4 5 (by decide) α
      (fun q => c2 ((boxSide_succ k h).symm ▸ q))).2 p' r hne4 hne5
    rw [hbr, hp', hc2_lt3 p r hr]
  refine ⟨fun b ij => ?_, fun p r hne hr => ?_, fun p r hnot hr => ?_⟩
  · rw [run_localRing3D]
    have hin : inSubgrid (k + 1) (childPt k h b (entryCoord (k + 1) h ij)) :=
      (inSubgrid_gridCoord3D le_rfl b (entryCoord (k + 1) h ij)).mpr
        (entryCoord_inSubgrid (k + 1) h ij)
    have hregLt : regT.val < 3 := by cases isA <;> decide
    have hite :
        (if regT = regT ∧ inSubgrid (k + 1) (childPt k h b (entryCoord (k + 1) h ij)) then
          RingOp.addZsmul (.self regT)
            (if isA then leftW w (blockOfCoord k h (childPt k h b (entryCoord (k + 1) h ij))) r₁ c₁
             else rightW w (blockOfCoord k h (childPt k h b (entryCoord (k + 1) h ij))) r₁ c₁)
            (.self 4)
        else RingOp.load (.self regT)) =
        RingOp.addZsmul (.self regT)
          (if isA then leftW w (blockOfCoord k h (childPt k h b (entryCoord (k + 1) h ij))) r₁ c₁
           else rightW w (blockOfCoord k h (childPt k h b (entryCoord (k + 1) h ij))) r₁ c₁)
          (.self 4) :=
      ite_eq_left_iff.mpr fun h => absurd ⟨rfl, hin⟩ h
    change evalRingOp (c3 (childPt k h b (entryCoord (k + 1) h ij))) _
      (if regT = regT ∧ inSubgrid (k + 1) (childPt k h b (entryCoord (k + 1) h ij)) then _
       else _) = _
    rw [hite]
    simp only [evalRingOp_addZsmul, evalRingSrc_self, hc3_lt3 _ _ hregLt,
      hc3_4 b (entryCoord (k + 1) h ij), blockOfCoord_childPt, blockSendPerm_symm_apply]
  · rw [run_localRing3D]
    have hfalse : ¬ (r = regT ∧ inSubgrid (k + 1) p) := fun h => hne h.1
    simp only [hfalse, ite_false, evalRingOp_load, evalRingSrc_self, hc3_lt3 p r hr]
  · rw [run_localRing3D]
    have hfalse : ¬ (r = regT ∧ inSubgrid (k + 1) p) := fun h => hnot h.2
    simp only [hfalse, ite_false, evalRingOp_load, evalRingSrc_self, hc3_lt3 p r hr]

private theorem run_accumOutBlockStep (k h : ℕ) (w : Fin ringW) (r₁ c₁ : Fin ringB)
    (α : Type*) [Ring α] (cfg : Coord3D (boxSide k (h + 1)) → Fin 6 → α) :
    (∀ (ij : Fin (ringB ^ h) × Fin (ringB ^ h)),
      ((accumOutBlockStep k h w r₁ c₁).toMesh3D α).run cfg
          (entryCoord k (h + 1) (mkBlockIdx h r₁ ij.1, mkBlockIdx h c₁ ij.2)) 2 =
        cfg (entryCoord k (h + 1) (mkBlockIdx h r₁ ij.1, mkBlockIdx h c₁ ij.2)) 2 +
          ∑ b : Coord3D ringQ,
            outW w b r₁ c₁ • cfg (childPt k h b (entryCoord (k + 1) h ij)) 2) ∧
    (∀ (r₂ c₂ : Fin ringB) (ij : Fin (ringB ^ h) × Fin (ringB ^ h)),
      (r₂, c₂) ≠ (r₁, c₁) →
      ((accumOutBlockStep k h w r₁ c₁).toMesh3D α).run cfg
          (entryCoord k (h + 1) (mkBlockIdx h r₂ ij.1, mkBlockIdx h c₂ ij.2)) 2 =
        cfg (entryCoord k (h + 1) (mkBlockIdx h r₂ ij.1, mkBlockIdx h c₂ ij.2)) 2) ∧
    (∀ p (r : Fin 6), r ≠ 2 → r.val < 3 →
      ((accumOutBlockStep k h w r₁ c₁).toMesh3D α).run cfg p r = cfg p r) ∧
    (∀ p (r : Fin 6), ¬ inSubgrid k p → r.val < 3 →
      ((accumOutBlockStep k h w r₁ c₁).toMesh3D α).run cfg p r = cfg p r) := by
  dsimp only [accumOutBlockStep]
  simp only [RingMesh3D.toMesh3D_seq, Mesh3D.run_seq]
  set c1 := ((localRing3D (L := boxSide k (h + 1)) (R := 6)
    (fun p r => if r = 3 then .addZsmul .none (outW w (blockOfCoord k h p) r₁ c₁) (.self 2)
      else .load (.self r))).toMesh3D α).run cfg
  have hc1_3 : ∀ p, c1 p 3 = outW w (blockOfCoord k h p) r₁ c₁ • cfg p 2 := fun p => by
    dsimp only [c1]
    rw [run_localRing3D]
    simp
  have hc1_lt3 : ∀ p (r : Fin 6), r.val < 3 → c1 p r = cfg p r := fun p r hr => by
    dsimp only [c1]
    rw [run_localRing3D]
    have hne : r ≠ 3 := fun h => by subst h; omega
    simp [hne]
  set c2 := ((castRing3D (boxSide_succ k h).symm
    (RingMesh3D.reduceSumBlock3D (M := ringQ) (S := boxSide (k + 1) h) (R := 6) 3 4 5)).toMesh3D
    α).run c1
  have hc2_4 : ∀ lp : Coord3D (boxSide (k + 1) h),
      c2 (childPt k h childZeroBlock lp) 4 =
        ∑ b : Coord3D ringQ, outW w b r₁ c₁ • cfg (childPt k h b lp) 2 := by
    intro lp
    rw [← castCoord3D_childPt k h childZeroBlock lp]
    dsimp only [c2]
    rw [run_castRing3D]
    have hred := (RingMesh3D.run_reduceSumBlock3D (M := ringQ) (S := boxSide (k + 1) h)
      ringQ_pos (boxSide_pos (k + 1) h) (3 : Fin 6) 4 5 (by decide) α
      (fun q => c1 ((boxSide_succ k h).symm ▸ q))).1 lp
    have hzb : childZeroBlock = (⟨0, ringQ_pos⟩, ⟨0, ringQ_pos⟩, ⟨0, ringQ_pos⟩) :=
      Prod.ext (Fin.ext childZeroBlock_fst_val)
        (Prod.ext (Fin.ext childZeroBlock_snd_fst_val) (Fin.ext childZeroBlock_snd_snd_val))
    rw [hzb, hred]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [castCoord3D_childPt k h b lp, hc1_3, blockOfCoord_childPt]
  have hc2_lt3 : ∀ p (r : Fin 6), r.val < 3 → c2 p r = cfg p r := by
    intro p r hr
    have hne4 : r ≠ 4 := fun h => by subst h; omega
    have hne5 : r ≠ 5 := fun h => by subst h; omega
    let p' : Coord3D (ringQ * boxSide (k + 1) h) := (boxSide_succ k h) ▸ p
    have hp' : ((boxSide_succ k h).symm ▸ p' : Coord3D (boxSide k (h + 1))) = p :=
      castCoord3D_symm_cancel (boxSide_succ k h) p
    rw [← hp']
    dsimp only [c2]
    rw [run_castRing3D]
    have hred := (RingMesh3D.run_reduceSumBlock3D (M := ringQ) (S := boxSide (k + 1) h)
      ringQ_pos (boxSide_pos (k + 1) h) (3 : Fin 6) 4 5 (by decide) α
      (fun q => c1 ((boxSide_succ k h).symm ▸ q))).2 p' r hne4 hne5
    rw [hred, hp', hc1_lt3 p r hr]
  set c3 := ((RingMesh3D.routePermRegs (blockSendPerm k h r₁ c₁).symm
    (fun r => decide (r = 4))).toMesh3D α).run c2
  have hc3_4 : ∀ ij : Fin (ringB ^ h) × Fin (ringB ^ h),
      c3 (entryCoord k (h + 1) (mkBlockIdx h r₁ ij.1, mkBlockIdx h c₁ ij.2)) 4 =
        ∑ b : Coord3D ringQ, outW w b r₁ c₁ • cfg (childPt k h b (entryCoord (k + 1) h ij)) 2 := by
    intro ij
    dsimp only [c3]
    rw [RingMesh3D.run_routePermRegs]
    simp only [decide_true, ite_true, Equiv.symm_symm, blockSendPerm_apply]
    exact hc2_4 (entryCoord (k + 1) h ij)
  have hc3_lt3 : ∀ p (r : Fin 6), r.val < 3 → c3 p r = cfg p r := by
    intro p r hr
    dsimp only [c3]
    rw [RingMesh3D.run_routePermRegs]
    have hne4 : r ≠ 4 := fun h => by subst h; omega
    simp [hne4, hc2_lt3 p r hr]
  refine ⟨fun ij => ?_, fun r₂ c₂ ij hne => ?_, fun p r hne hr => ?_, fun p r hnot hr => ?_⟩
  · rw [run_localRing3D]
    have hex : ∃ x : Fin (ringB ^ h) × Fin (ringB ^ h),
        entryCoord k (h + 1) (mkBlockIdx h r₁ x.1, mkBlockIdx h c₁ x.2) =
          entryCoord k (h + 1) (mkBlockIdx h r₁ ij.1, mkBlockIdx h c₁ ij.2) := ⟨ij, rfl⟩
    simp only [hex, and_self, ite_true, evalRingOp_add, evalRingSrc_self, hc3_lt3 _ 2 (by decide),
      hc3_4 ij]
  · rw [run_localRing3D]
    have hnex : ¬ ∃ x : Fin (ringB ^ h) × Fin (ringB ^ h),
        entryCoord k (h + 1) (mkBlockIdx h r₁ x.1, mkBlockIdx h c₁ x.2) =
          entryCoord k (h + 1) (mkBlockIdx h r₂ ij.1, mkBlockIdx h c₂ ij.2) := by
      rintro ⟨x, hEq⟩
      have h1 := entryCoord_injective k (h + 1) hEq
      have hr := (mkBlockIdx_inj (congrArg Prod.fst h1)).1
      have hc := (mkBlockIdx_inj (congrArg Prod.snd h1)).1
      exact hne (Prod.ext hr.symm hc.symm)
    simp only [hnex, and_false, ite_false, evalRingOp_load, evalRingSrc_self,
      hc3_lt3 _ 2 (by decide)]
  · rw [run_localRing3D]
    have hfalse : ¬ (r = 2 ∧ ∃ ij : Fin (ringB ^ h) × Fin (ringB ^ h),
        entryCoord k (h + 1) (mkBlockIdx h r₁ ij.1, mkBlockIdx h c₁ ij.2) = p) := fun h => hne h.1
    simp only [hfalse, ite_false, evalRingOp_load, evalRingSrc_self, hc3_lt3 p r hr]
  · rw [run_localRing3D]
    have hnex : ¬ ∃ x : Fin (ringB ^ h) × Fin (ringB ^ h),
        entryCoord k (h + 1) (mkBlockIdx h r₁ x.1, mkBlockIdx h c₁ x.2) = p := by
      rintro ⟨x, rfl⟩
      exact hnot (entryCoord_inSubgrid k (h + 1) _)
    simp only [hnex, and_false, ite_false, evalRingOp_load, evalRingSrc_self, hc3_lt3 p r hr]

/-- Master exactness + frame invariant of recursive Algorithm B over any ring `α`:
1. On `G_k`, register `2` receives `(A * B) i j` where `A` and `B` are read from registers `0, 1`.
2. On every ancestor subgrid `G_j` with `j < k`, registers `0, 1, 2` are completely preserved. -/
private theorem run_algB : ∀ (h k : ℕ) (α : Type*) [Ring α]
    (cfg : Coord3D (boxSide k h) → Fin 6 → α),
    (∀ i j : Fin (ringB ^ h),
      ((algB k h).toMesh3D α).run cfg (entryCoord k h (i, j)) 2 =
        ((Matrix.of fun r c => cfg (entryCoord k h (r, c)) 0) *
         (Matrix.of fun r c => cfg (entryCoord k h (r, c)) 1)) i j) ∧
    (∀ (j : ℕ), j < k → ∀ p (r : Fin 6), inSubgrid j p → r.val < 3 →
      ((algB k h).toMesh3D α).run cfg p r = cfg p r)
  | 0, k, α, _, cfg => by
    dsimp only [algB]
    refine ⟨fun i j => ?_, fun j hjk p r hj hr => ?_⟩
    · rw [run_localRing3D]
      have hin := entryCoord_inSubgrid k 0 (i, j)
      simp only [hin, and_self, ite_true, evalRingOp_mul, evalRingSrc_self, Matrix.mul_apply,
        Matrix.of_apply]
      have h0 : ringB ^ 0 = 1 := pow_zero ringB
      have hz : 0 < ringB ^ 0 := by rw [h0]; decide
      let z : Fin (ringB ^ 0) := ⟨0, hz⟩
      have heq0 : ∀ t : Fin (ringB ^ 0), t = z := fun t =>
        Fin.ext (by have hlt : t.val < 1 := h0 ▸ t.isLt; omega)
      have huniv : (Finset.univ : Finset (Fin (ringB ^ 0))) = {z} := by
        ext t
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact heq0 t
      rw [huniv, Finset.sum_singleton, heq0 i, heq0 j]
    · rw [run_localRing3D]
      have hnot : ¬ inSubgrid k p := inSubgrid_disjoint hjk hj
      simp only [hnot, and_false, ite_false, evalRingOp_load, evalRingSrc_self]
  | h + 1, k, α, _, cfg => by
    dsimp only [algB]
    rw [RingMesh3D.toMesh3D_seq, Mesh3D.run_seq]
    set A : Matrix (Fin (ringB ^ (h + 1))) (Fin (ringB ^ (h + 1))) α :=
      Matrix.of fun r c => cfg (entryCoord k (h + 1) (r, c)) 0
    set B : Matrix (Fin (ringB ^ (h + 1))) (Fin (ringB ^ (h + 1))) α :=
      Matrix.of fun r c => cfg (entryCoord k (h + 1) (r, c)) 1
    let blkA : Matrix (Fin ringB) (Fin ringB) (Matrix (Fin (ringB ^ h)) (Fin (ringB ^ h)) α) :=
      fun r₁ c₁ i' j' => A (mkBlockIdx h r₁ i') (mkBlockIdx h c₁ j')
    let blkB : Matrix (Fin ringB) (Fin ringB) (Matrix (Fin (ringB ^ h)) (Fin (ringB ^ h)) α) :=
      fun r₁ c₁ i' j' => B (mkBlockIdx h r₁ i') (mkBlockIdx h c₁ j')
    set c0 := ((localRing3D (L := boxSide k (h + 1)) (R := 6)
      fun p r => if r = 2 ∧ inSubgrid k p then .zero else .load (.self r)).toMesh3D α).run cfg
    have hc0_A : ∀ ij, c0 (entryCoord k (h + 1) ij) 0 = cfg (entryCoord k (h + 1) ij) 0 := by
      intro ij; dsimp only [c0]; rw [run_localRing3D]; simp
    have hc0_B : ∀ ij, c0 (entryCoord k (h + 1) ij) 1 = cfg (entryCoord k (h + 1) ij) 1 := by
      intro ij; dsimp only [c0]; rw [run_localRing3D]; simp
    have hc0_C : ∀ ij, c0 (entryCoord k (h + 1) ij) 2 = 0 := by
      intro ij; dsimp only [c0]; rw [run_localRing3D]; simp [entryCoord_inSubgrid]
    have hc0_anc : ∀ j < k, ∀ p (r : Fin 6), inSubgrid j p → r.val < 3 → c0 p r = cfg p r := by
      intro j hjk p r hj _
      dsimp only [c0]
      rw [run_localRing3D]
      have hnot : ¬ inSubgrid k p := inSubgrid_disjoint hjk hj
      simp [hnot]
    let waveProg (w : Fin ringW) : RingMesh3D (boxSide k (h + 1)) 6 :=
      let clearChildAB : RingMesh3D (boxSide k (h + 1)) 6 :=
        localRing3D fun p r =>
          if (r = 0 ∨ r = 1) ∧ inSubgrid (k + 1) p then .zero else .load (.self r)
      let loadA := seqListRing3D (blockPairs.map fun rc => loadBlockStep k h w true rc.1 rc.2)
      let loadB := seqListRing3D (blockPairs.map fun rc => loadBlockStep k h w false rc.1 rc.2)
      let parChild : RingMesh3D (boxSide k (h + 1)) 6 :=
        RingMesh3D.parallelGrid 0 0 0 (algB (k + 1) h).steps
          (fun _ : Coord3D ringQ => algB (k + 1) h)
      let accumC := seqListRing3D (blockPairs.map fun rc => accumOutBlockStep k h w rc.1 rc.2)
      ((((clearChildAB.seq loadA).seq loadB).seq parChild).seq accumC)
    have hwave_spec : ∀ (w : Fin ringW) (cw : Coord3D (boxSide k (h + 1)) → Fin 6 → α),
        (∀ ij, cw (entryCoord k (h + 1) ij) 0 = A ij.1 ij.2) →
        (∀ ij, cw (entryCoord k (h + 1) ij) 1 = B ij.1 ij.2) →
        (∀ ij, ((waveProg w).toMesh3D α).run cw (entryCoord k (h + 1) ij) 0 = A ij.1 ij.2) ∧
        (∀ ij, ((waveProg w).toMesh3D α).run cw (entryCoord k (h + 1) ij) 1 = B ij.1 ij.2) ∧
        (∀ (r₁ c₁ : Fin ringB) (ij : Fin (ringB ^ h) × Fin (ringB ^ h)),
          ((waveProg w).toMesh3D α).run cw
              (entryCoord k (h + 1) (mkBlockIdx h r₁ ij.1, mkBlockIdx h c₁ ij.2)) 2 =
            cw (entryCoord k (h + 1) (mkBlockIdx h r₁ ij.1, mkBlockIdx h c₁ ij.2)) 2 +
              ∑ b : Coord3D ringQ,
                if hl : waveIdx w b < ringRank then
                  ringScheme.outWeight ⟨waveIdx w b, hl⟩ r₁ c₁ •
                    ((ringScheme.evalLeft blkA ⟨waveIdx w b, hl⟩ *
                      ringScheme.evalRight blkB ⟨waveIdx w b, hl⟩) ij.1 ij.2)
                else 0) ∧
        (∀ j < k, ∀ p (r : Fin 6), inSubgrid j p → r.val < 3 →
          ((waveProg w).toMesh3D α).run cw p r = cw p r) := by
      intro w cw hcwA hcwB
      dsimp only [waveProg]
      simp only [RingMesh3D.toMesh3D_seq, Mesh3D.run_seq]
      set s1 := ((localRing3D (L := boxSide k (h + 1)) (R := 6) fun p r =>
        if (r = 0 ∨ r = 1) ∧ inSubgrid (k + 1) p then .zero else .load (.self r)).toMesh3D
        α).run cw
      have hs1_pres : ∀ j ≤ k, ∀ p (r : Fin 6), inSubgrid j p → r.val < 3 → s1 p r = cw p r := by
        intro j hjk p r hj _
        dsimp only [s1]
        rw [run_localRing3D]
        have hnot : ¬ inSubgrid (k + 1) p := inSubgrid_disjoint (by omega) hj
        simp [hnot]
      have hs1_zero : ∀ (b : Coord3D ringQ) (ij : Fin (ringB ^ h) × Fin (ringB ^ h)),
          s1 (childPt k h b (entryCoord (k + 1) h ij)) 0 = 0 ∧
          s1 (childPt k h b (entryCoord (k + 1) h ij)) 1 = 0 := by
        intro b ij
        have hin : inSubgrid (k + 1) (childPt k h b (entryCoord (k + 1) h ij)) :=
          (inSubgrid_gridCoord3D le_rfl b _).mpr (entryCoord_inSubgrid (k + 1) h ij)
        constructor <;> (dsimp only [s1]; rw [run_localRing3D]; simp [hin])
      have hfold_load : ∀ (isA : Bool) (L : List (Fin ringB × Fin ringB))
          (init : Coord3D (boxSide k (h + 1)) → Fin 6 → α),
          (∀ ij, init (entryCoord k (h + 1) ij) (if isA then 0 else 1) =
            (if isA then A ij.1 ij.2 else B ij.1 ij.2)) →
          (∀ b ij, ((seqListRing3D (L.map fun rc => loadBlockStep k h w isA rc.1 rc.2)).toMesh3D
              α).run init (childPt k h b (entryCoord (k + 1) h ij)) (if isA then 0 else 1) =
            init (childPt k h b (entryCoord (k + 1) h ij)) (if isA then 0 else 1) +
              (L.map fun rc =>
                (if isA then leftW w b rc.1 rc.2 else rightW w b rc.1 rc.2) •
                  (if isA then A (mkBlockIdx h rc.1 ij.1) (mkBlockIdx h rc.2 ij.2)
                   else B (mkBlockIdx h rc.1 ij.1) (mkBlockIdx h rc.2 ij.2))).sum) ∧
          (∀ p (r : Fin 6), r ≠ (if isA then 0 else 1) → r.val < 3 →
            ((seqListRing3D (L.map fun rc => loadBlockStep k h w isA rc.1 rc.2)).toMesh3D α).run
              init p r = init p r) ∧
          (∀ j ≤ k, ∀ p (r : Fin 6), inSubgrid j p → r.val < 3 →
            ((seqListRing3D (L.map fun rc => loadBlockStep k h w isA rc.1 rc.2)).toMesh3D α).run
              init p r = init p r) := by
        intro isA L
        induction L with
        | nil =>
          intro init _
          refine ⟨fun b ij => ?_, fun p r _ _ => ?_, fun j _ p r _ _ => ?_⟩
          · rw [List.map_nil, run_seqListRing3D, List.foldl_nil, List.map_nil, List.sum_nil,
              add_zero]
          · rw [List.map_nil, run_seqListRing3D, List.foldl_nil]
          · rw [List.map_nil, run_seqListRing3D, List.foldl_nil]
        | cons rc tl ih =>
          intro init hinit
          set next := ((loadBlockStep k h w isA rc.1 rc.2).toMesh3D α).run init
          have hstep := run_loadBlockStep k h w isA rc.1 rc.2 α init
          have hnext_in : ∀ ij, next (entryCoord k (h + 1) ij) (if isA then 0 else 1) =
              (if isA then A ij.1 ij.2 else B ij.1 ij.2) := fun ij => by
            have hnot : ¬ inSubgrid (k + 1) (entryCoord k (h + 1) ij) :=
              inSubgrid_disjoint (Nat.lt_succ_self k) (entryCoord_inSubgrid k (h + 1) ij)
            dsimp only [next]
            rw [hstep.2.2 _ _ hnot (by cases isA <;> decide), hinit ij]
          have ihtl := ih next hnext_in
          have hseq : ((seqListRing3D ((rc :: tl).map fun x =>
              loadBlockStep k h w isA x.1 x.2)).toMesh3D α).run init =
              ((seqListRing3D (tl.map fun x => loadBlockStep k h w isA x.1 x.2)).toMesh3D α).run
                next := by
            simp only [List.map_cons, run_seqListRing3D, List.foldl_cons, next]
          rw [hseq]
          refine ⟨fun b ij => ?_, fun p r hne hr => ?_, fun j hjk p r hj hr => ?_⟩
          · rw [ihtl.1 b ij]
            dsimp only [next]
            rw [hstep.1 b ij, hinit, List.map_cons, List.sum_cons, add_assoc]
          · rw [ihtl.2.1 p r hne hr]
            dsimp only [next]
            rw [hstep.2.1 p r hne hr]
          · have hnot : ¬ inSubgrid (k + 1) p := inSubgrid_disjoint (by omega) hj
            rw [ihtl.2.2 j hjk p r hj hr]
            dsimp only [next]
            rw [hstep.2.2 p r hnot hr]
      set s2 := ((seqListRing3D (blockPairs.map fun rc =>
        loadBlockStep k h w true rc.1 rc.2)).toMesh3D α).run s1
      have hA_s1 : ∀ ij, s1 (entryCoord k (h + 1) ij) 0 = A ij.1 ij.2 := fun ij => by
        rw [hs1_pres k le_rfl _ 0 (entryCoord_inSubgrid k (h + 1) ij) (by decide), hcwA ij]
      have hs2 := hfold_load true blockPairs s1 hA_s1
      have hs2_val : ∀ b ij, s2 (childPt k h b (entryCoord (k + 1) h ij)) 0 =
          if hl : waveIdx w b < ringRank then
            (ringScheme.evalLeft blkA ⟨waveIdx w b, hl⟩) ij.1 ij.2
          else 0 := by
        intro b ij
        have h2 := hs2.1 b ij
        simp only [ite_true] at h2
        dsimp only [s2]
        rw [h2, (hs1_zero b ij).1, zero_add]
        have hsum : (blockPairs.map fun rc =>
            leftW w b rc.1 rc.2 • A (mkBlockIdx h rc.1 ij.1) (mkBlockIdx h rc.2 ij.2)).sum =
            ∑ rc : Fin ringB × Fin ringB,
              leftW w b rc.1 rc.2 • A (mkBlockIdx h rc.1 ij.1) (mkBlockIdx h rc.2 ij.2) :=
          list_map_sum_eq_fintype_sum blockPairs blockPairs_nodup mem_blockPairs _
        rw [hsum]
        by_cases hl : waveIdx w b < ringRank
        · simp only [hl, dite_true, leftW_of_lt hl, Matrix.BilinearMulScheme.evalLeft_def,
            Matrix.sum_apply, Matrix.smul_apply, Fintype.sum_prod_type]
          rfl
        · simp only [hl, dite_false, leftW_of_not_lt hl, zero_zsmul, Finset.sum_const_zero]
      set s3 := ((seqListRing3D (blockPairs.map fun rc =>
        loadBlockStep k h w false rc.1 rc.2)).toMesh3D α).run s2
      have hB_s2 : ∀ ij, s2 (entryCoord k (h + 1) ij) 1 = B ij.1 ij.2 := fun ij => by
        dsimp only [s2]
        rw [hs2.2.2 k le_rfl _ 1 (entryCoord_inSubgrid k (h + 1) ij) (by decide),
          hs1_pres k le_rfl _ 1 (entryCoord_inSubgrid k (h + 1) ij) (by decide), hcwB ij]
      have hs3 := hfold_load false blockPairs s2 hB_s2
      have hs3_A : ∀ b ij, s3 (childPt k h b (entryCoord (k + 1) h ij)) 0 =
          if hl : waveIdx w b < ringRank then
            (ringScheme.evalLeft blkA ⟨waveIdx w b, hl⟩) ij.1 ij.2
          else 0 := fun b ij => by
        dsimp only [s3]
        rw [hs3.2.1 _ 0 (by decide) (by decide), hs2_val b ij]
      have hs3_B : ∀ b ij, s3 (childPt k h b (entryCoord (k + 1) h ij)) 1 =
          if hl : waveIdx w b < ringRank then
            (ringScheme.evalRight blkB ⟨waveIdx w b, hl⟩) ij.1 ij.2
          else 0 := by
        intro b ij
        have h3 := hs3.1 b ij
        simp only [Bool.false_eq_true, ite_false] at h3
        dsimp only [s3]
        rw [h3]
        dsimp only [s2]
        rw [hs2.2.1 _ 1 (by decide) (by decide), (hs1_zero b ij).2, zero_add]
        have hsum : (blockPairs.map fun rc =>
            rightW w b rc.1 rc.2 • B (mkBlockIdx h rc.1 ij.1) (mkBlockIdx h rc.2 ij.2)).sum =
            ∑ rc : Fin ringB × Fin ringB,
              rightW w b rc.1 rc.2 • B (mkBlockIdx h rc.1 ij.1) (mkBlockIdx h rc.2 ij.2) :=
          list_map_sum_eq_fintype_sum blockPairs blockPairs_nodup mem_blockPairs _
        rw [hsum]
        by_cases hl : waveIdx w b < ringRank
        · simp only [hl, dite_true, rightW_of_lt hl, Matrix.BilinearMulScheme.evalRight_def,
            Matrix.sum_apply, Matrix.smul_apply, Fintype.sum_prod_type]
          rfl
        · simp only [hl, dite_false, rightW_of_not_lt hl, zero_zsmul, Finset.sum_const_zero]
      have hs3_pres : ∀ j ≤ k, ∀ p (r : Fin 6), inSubgrid j p → r.val < 3 → s3 p r = cw p r := by
        intro j hjk p r hj hr
        dsimp only [s3]
        rw [hs3.2.2 j hjk p r hj hr]
        dsimp only [s2]
        rw [hs2.2.2 j hjk p r hj hr, hs1_pres j hjk p r hj hr]
      set s4 := ((RingMesh3D.parallelGrid (L := boxSide k (h + 1)) 0 0 0 (algB (k + 1) h).steps
        (fun _ : Coord3D ringQ => algB (k + 1) h)).toMesh3D α).run s3
      have hchild_run : ∀ (b : Coord3D ringQ) (lp : Coord3D (boxSide (k + 1) h)),
          s4 (childPt k h b lp) =
            ((algB (k + 1) h).toMesh3D α).run (fun q => s3 (childPt k h b q)) lp := by
        intro b lp
        dsimp only [s4]
        rw [childPt_eq, Mesh3D.run_eq_runSteps, RingMesh3D.steps_toMesh3D,
          RingMesh3D.steps_parallelGrid, RingMesh3D.toMesh3D_parallelGrid]
        have hpar := (Mesh3D.runSteps_parallelGrid 0 0 0
          ⟨by rw [boxSide_succ]; omega, by rw [boxSide_succ]; omega, by rw [boxSide_succ]; omega⟩
          (algB (k + 1) h).steps (fun _ : Coord3D ringQ => (algB (k + 1) h).toMesh3D α)
          (algB (k + 1) h).steps s3).1 b lp
        rw [hpar, ← RingMesh3D.steps_toMesh3D (P := algB (k + 1) h) (α := α),
          ← Mesh3D.run_eq_runSteps]
        exact congrArg (fun f => ((algB (k + 1) h).toMesh3D α).run f lp)
          (funext fun q => congrArg s3 (childPt_eq k h b q).symm)
      have hs4_C : ∀ (b : Coord3D ringQ) (ij : Fin (ringB ^ h) × Fin (ringB ^ h)),
          s4 (childPt k h b (entryCoord (k + 1) h ij)) 2 =
            if hl : waveIdx w b < ringRank then
              (ringScheme.evalLeft blkA ⟨waveIdx w b, hl⟩ *
               ringScheme.evalRight blkB ⟨waveIdx w b, hl⟩) ij.1 ij.2
            else 0 := by
        intro b ij
        rw [hchild_run b (entryCoord (k + 1) h ij)]
        rw [(run_algB h (k + 1) α (fun q => s3 (childPt k h b q))).1 ij.1 ij.2]
        by_cases hl : waveIdx w b < ringRank
        · simp only [hl, dite_true, Matrix.mul_apply, Matrix.of_apply]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [hs3_A b (ij.1, t), hs3_B b (t, ij.2)]
          simp only [hl, dite_true]
        · simp only [hl, dite_false, Matrix.mul_apply, Matrix.of_apply]
          refine Finset.sum_eq_zero fun t _ => ?_
          rw [hs3_A b (ij.1, t), hs3_B b (t, ij.2)]
          simp only [hl, dite_false, mul_zero]
      have hs4_pres : ∀ j ≤ k, ∀ p (r : Fin 6), inSubgrid j p → r.val < 3 → s4 p r = cw p r := by
        intro j hjk p r hj hr
        have hS : 0 < boxSide (k + 1) h := boxSide_pos (k + 1) h
        let b := blockOfCoord k h p
        let lp : Coord3D (boxSide (k + 1) h) :=
          (⟨p.1.val % boxSide (k + 1) h, Nat.mod_lt _ hS⟩,
           ⟨p.2.1.val % boxSide (k + 1) h, Nat.mod_lt _ hS⟩,
           ⟨p.2.2.val % boxSide (k + 1) h, Nat.mod_lt _ hS⟩)
        have hpEq : childPt k h b lp = p := by
          refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
          · simp only [childPt_fst_val, b, blockOfCoord_fst_val, lp]
            rw [Nat.mul_comm, Nat.div_add_mod]
          · simp only [childPt_snd_fst_val, b, blockOfCoord_snd_fst_val, lp]
            rw [Nat.mul_comm, Nat.div_add_mod]
          · simp only [childPt_snd_snd_val, b, blockOfCoord_snd_snd_val, lp]
            rw [Nat.mul_comm, Nat.div_add_mod]
        rw [← hpEq, hchild_run b lp]
        have hlp_in : inSubgrid j lp := by
          refine (inSubgrid_gridCoord3D (by omega) b lp).mp ?_
          change inSubgrid j (childPt k h b lp)
          rwa [hpEq]
        rw [(run_algB h (k + 1) α (fun q => s3 (childPt k h b q))).2 j (by omega) lp r hlp_in hr,
          hpEq, hs3_pres j hjk p r hj hr]
      have hfold_out : ∀ (L : List (Fin ringB × Fin ringB))
          (init : Coord3D (boxSide k (h + 1)) → Fin 6 → α),
          L.Nodup →
          (∀ b ij, init (childPt k h b (entryCoord (k + 1) h ij)) 2 =
            s4 (childPt k h b (entryCoord (k + 1) h ij)) 2) →
          (∀ (r₁ c₁ : Fin ringB) (ij : Fin (ringB ^ h) × Fin (ringB ^ h)),
            ((seqListRing3D (L.map fun rc => accumOutBlockStep k h w rc.1 rc.2)).toMesh3D α).run
                init (entryCoord k (h + 1) (mkBlockIdx h r₁ ij.1, mkBlockIdx h c₁ ij.2)) 2 =
              init (entryCoord k (h + 1) (mkBlockIdx h r₁ ij.1, mkBlockIdx h c₁ ij.2)) 2 +
                if (r₁, c₁) ∈ L then
                  ∑ b : Coord3D ringQ,
                    outW w b r₁ c₁ • s4 (childPt k h b (entryCoord (k + 1) h ij)) 2
                else 0) ∧
          (∀ p (r : Fin 6), r ≠ 2 → r.val < 3 →
            ((seqListRing3D (L.map fun rc => accumOutBlockStep k h w rc.1 rc.2)).toMesh3D α).run
              init p r = init p r) ∧
          (∀ j < k, ∀ p (r : Fin 6), inSubgrid j p → r.val < 3 →
            ((seqListRing3D (L.map fun rc => accumOutBlockStep k h w rc.1 rc.2)).toMesh3D α).run
              init p r = init p r) := by
        intro L
        induction L with
        | nil =>
          intro init _ _
          refine ⟨fun r₁ c₁ ij => ?_, fun p r _ _ => ?_, fun j _ p r _ _ => ?_⟩
          · rw [List.map_nil, run_seqListRing3D, List.foldl_nil]
            simp only [List.not_mem_nil, ite_false, add_zero]
          · rw [List.map_nil, run_seqListRing3D, List.foldl_nil]
          · rw [List.map_nil, run_seqListRing3D, List.foldl_nil]
        | cons rc tl ih =>
          intro init hnodup hchild2
          obtain ⟨rc1, rc2⟩ := rc
          rw [List.nodup_cons] at hnodup
          set next := ((accumOutBlockStep k h w rc1 rc2).toMesh3D α).run init
          have hstep := run_accumOutBlockStep k h w rc1 rc2 α init
          have hnext_c2 : ∀ b ij, next (childPt k h b (entryCoord (k + 1) h ij)) 2 =
              s4 (childPt k h b (entryCoord (k + 1) h ij)) 2 := fun b ij => by
            have hnot : ¬ inSubgrid k (childPt k h b (entryCoord (k + 1) h ij)) := by
              intro hk
              exact inSubgrid_disjoint (Nat.lt_succ_self k) hk
                ((inSubgrid_gridCoord3D le_rfl b _).mpr (entryCoord_inSubgrid (k + 1) h ij))
            dsimp only [next]
            rw [hstep.2.2.2 _ 2 hnot (by decide), hchild2 b ij]
          have ihtl := ih next hnodup.2 hnext_c2
          have hseq : ((seqListRing3D (((rc1, rc2) :: tl).map fun x =>
              accumOutBlockStep k h w x.1 x.2)).toMesh3D α).run init =
              ((seqListRing3D (tl.map fun x => accumOutBlockStep k h w x.1 x.2)).toMesh3D α).run
                next := by
            simp only [List.map_cons, run_seqListRing3D, List.foldl_cons, next]
          rw [hseq]
          refine ⟨fun r₁ c₁ ij => ?_, fun p r hne hr => ?_, fun j hjk p r hj hr => ?_⟩
          · rw [ihtl.1 r₁ c₁ ij]
            by_cases heq : (r₁, c₁) = (rc1, rc2)
            · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              have hnotTl : (r₁, c₁) ∉ tl := hnodup.1
              simp only [List.mem_cons, true_or, hnotTl, ite_true, ite_false, add_zero]
              dsimp only [next]
              rw [hstep.1 ij]
              congr 1
              refine Finset.sum_congr rfl fun b _ => by rw [hchild2 b ij]
            · dsimp only [next]
              rw [hstep.2.1 r₁ c₁ ij heq]
              simp only [List.mem_cons, heq, false_or]
          · rw [ihtl.2.1 p r hne hr]
            dsimp only [next]
            rw [hstep.2.2.1 p r hne hr]
          · have hnot : ¬ inSubgrid k p := inSubgrid_disjoint hjk hj
            rw [ihtl.2.2 j hjk p r hj hr]
            dsimp only [next]
            rw [hstep.2.2.2 p r hnot hr]
      have hout := hfold_out blockPairs s4 blockPairs_nodup (fun _ _ => rfl)
      refine ⟨fun ij => ?_, fun ij => ?_, fun r₁ c₁ ij => ?_, fun j hjk p r hj hr => ?_⟩
      · rw [hout.2.1 _ 0 (by decide) (by decide),
          hs4_pres k le_rfl _ 0 (entryCoord_inSubgrid k (h + 1) ij) (by decide), hcwA ij]
      · rw [hout.2.1 _ 1 (by decide) (by decide),
          hs4_pres k le_rfl _ 1 (entryCoord_inSubgrid k (h + 1) ij) (by decide), hcwB ij]
      · rw [hout.1 r₁ c₁ ij,
          hs4_pres k le_rfl _ 2 (entryCoord_inSubgrid k (h + 1) _) (by decide)]
        simp only [mem_blockPairs, ite_true]
        congr 1
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hs4_C b ij]
        by_cases hl : waveIdx w b < ringRank
        · simp [outW_of_lt hl, hl]
        · simp [outW_of_not_lt hl, hl]
      · rw [hout.2.2 j hjk p r hj hr, hs4_pres j (le_of_lt hjk) p r hj hr]
    have hfold_waves : ∀ (Ws : List (Fin ringW)) (init : Coord3D (boxSide k (h + 1)) → Fin 6 → α),
        (∀ ij, init (entryCoord k (h + 1) ij) 0 = A ij.1 ij.2) →
        (∀ ij, init (entryCoord k (h + 1) ij) 1 = B ij.1 ij.2) →
        (∀ (r₁ c₁ : Fin ringB) (ij : Fin (ringB ^ h) × Fin (ringB ^ h)),
          ((seqListRing3D (Ws.map waveProg)).toMesh3D α).run init
              (entryCoord k (h + 1) (mkBlockIdx h r₁ ij.1, mkBlockIdx h c₁ ij.2)) 2 =
            init (entryCoord k (h + 1) (mkBlockIdx h r₁ ij.1, mkBlockIdx h c₁ ij.2)) 2 +
              (Ws.map fun w => ∑ b : Coord3D ringQ,
                if hl : waveIdx w b < ringRank then
                  ringScheme.outWeight ⟨waveIdx w b, hl⟩ r₁ c₁ •
                    ((ringScheme.evalLeft blkA ⟨waveIdx w b, hl⟩ *
                      ringScheme.evalRight blkB ⟨waveIdx w b, hl⟩) ij.1 ij.2)
                else 0).sum) ∧
        (∀ j < k, ∀ p (r : Fin 6), inSubgrid j p → r.val < 3 →
          ((seqListRing3D (Ws.map waveProg)).toMesh3D α).run init p r = init p r) := by
      intro Ws
      induction Ws with
      | nil =>
        intro init _ _
        refine ⟨fun r₁ c₁ ij => ?_, fun j _ p r _ _ => ?_⟩
        · rw [List.map_nil, run_seqListRing3D, List.foldl_nil, List.map_nil, List.sum_nil,
            add_zero]
        · rw [List.map_nil, run_seqListRing3D, List.foldl_nil]
      | cons w tl ih =>
        intro init hA0 hB0
        have hw := hwave_spec w init hA0 hB0
        set next := ((waveProg w).toMesh3D α).run init
        have ihtl := ih next hw.1 hw.2.1
        have hseq : ((seqListRing3D ((w :: tl).map waveProg)).toMesh3D α).run init =
            ((seqListRing3D (tl.map waveProg)).toMesh3D α).run next := by
          simp only [List.map_cons, run_seqListRing3D, List.foldl_cons, next]
        rw [hseq]
        refine ⟨fun r₁ c₁ ij => ?_, fun j hjk p r hj hr => ?_⟩
        · rw [ihtl.1 r₁ c₁ ij, hw.2.2.1 r₁ c₁ ij, List.map_cons, List.sum_cons, add_assoc]
        · rw [ihtl.2 j hjk p r hj hr, hw.2.2.2 j hjk p r hj hr]
    have hall := hfold_waves (List.finRange ringW) c0 hc0_A hc0_B
    refine ⟨fun i j => ?_, fun j hjk p r hj hr => ?_⟩
    · have hBh : 0 < ringB ^ h := Nat.pow_pos ringB_pos
      let r₁ : Fin ringB := ⟨i.val / ringB ^ h, Nat.div_lt_of_lt_mul (by
        calc i.val < ringB ^ (h + 1) := i.isLt
          _ = ringB ^ h * ringB := by rw [pow_succ])⟩
      let c₁ : Fin ringB := ⟨j.val / ringB ^ h, Nat.div_lt_of_lt_mul (by
        calc j.val < ringB ^ (h + 1) := j.isLt
          _ = ringB ^ h * ringB := by rw [pow_succ])⟩
      let i' : Fin (ringB ^ h) := ⟨i.val % ringB ^ h, Nat.mod_lt _ hBh⟩
      let j' : Fin (ringB ^ h) := ⟨j.val % ringB ^ h, Nat.mod_lt _ hBh⟩
      have hiEq : mkBlockIdx h r₁ i' = i := Fin.ext (by
        change (i.val / ringB ^ h) * ringB ^ h + i.val % ringB ^ h = i.val
        rw [Nat.mul_comm, Nat.div_add_mod])
      have hjEq : mkBlockIdx h c₁ j' = j := Fin.ext (by
        change (j.val / ringB ^ h) * ringB ^ h + j.val % ringB ^ h = j.val
        rw [Nat.mul_comm, Nat.div_add_mod])
      rw [← hiEq, ← hjEq, hall.1 r₁ c₁ (i', j'), hc0_C, zero_add]
      have hlistSum : ((List.finRange ringW).map fun w => ∑ b : Coord3D ringQ,
          if hl : waveIdx w b < ringRank then
            ringScheme.outWeight ⟨waveIdx w b, hl⟩ r₁ c₁ •
              ((ringScheme.evalLeft blkA ⟨waveIdx w b, hl⟩ *
                ringScheme.evalRight blkB ⟨waveIdx w b, hl⟩) i' j')
          else 0).sum =
          ∑ w : Fin ringW, ∑ b : Coord3D ringQ,
            if hl : waveIdx w b < ringRank then
              ringScheme.outWeight ⟨waveIdx w b, hl⟩ r₁ c₁ •
                ((ringScheme.evalLeft blkA ⟨waveIdx w b, hl⟩ *
                  ringScheme.evalRight blkB ⟨waveIdx w b, hl⟩) i' j')
            else 0 :=
        list_map_sum_eq_fintype_sum (List.finRange ringW) (List.nodup_finRange ringW)
          (fun w => List.mem_finRange w) _
      rw [hlistSum, sum_wave_block_eq_sum_rank (fun l =>
        ringScheme.outWeight l r₁ c₁ •
          ((ringScheme.evalLeft blkA l * ringScheme.evalRight blkB l) i' j'))]
      have hexact := Matrix.BilinearMulScheme.isExact_of_satisfiesBrent ringScheme_brent
        (Matrix (Fin (ringB ^ h)) (Fin (ringB ^ h)) α) blkA blkB
      have hblk := congrFun (congrFun (congrFun (congrFun hexact r₁) c₁) i') j'
      rw [Matrix.BilinearMulScheme.eval_apply, Matrix.sum_apply] at hblk
      have hlhs : (∑ l : Fin ringRank,
          ringScheme.outWeight l r₁ c₁ •
            ((ringScheme.evalLeft blkA l * ringScheme.evalRight blkB l) i' j')) =
          (blkA * blkB) r₁ c₁ i' j' := by
        simpa only [Matrix.smul_apply] using hblk
      rw [hlhs, Matrix.mul_apply, Matrix.sum_apply]
      simp_rw [Matrix.mul_apply]
      dsimp only [blkA, blkB]
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_bij (fun p _ => mkBlockIdx h p.1 p.2) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ hEq => mkBlockIdx_injective h hEq) ?_ (fun _ _ => rfl)
      intro t _
      refine ⟨(⟨t.val / ringB ^ h, Nat.div_lt_of_lt_mul (by
          calc t.val < ringB ^ (h + 1) := t.isLt
            _ = ringB ^ h * ringB := by rw [pow_succ])⟩,
        ⟨t.val % ringB ^ h, Nat.mod_lt _ hBh⟩), Finset.mem_univ _,
        Fin.ext (by simp only [mkBlockIdx_val]; rw [Nat.mul_comm, Nat.div_add_mod])⟩
    · rw [hall.2 j hjk p r hj hr, hc0_anc j hjk p r hj hr]

/-! ### Parameterization for Arbitrary `n × n` Matrices and Theorem 2 -/

private theorem exists_ringExp (n : ℕ) : ∃ s : ℕ, n ≤ ringB ^ s := by
  refine ⟨n, ?_⟩
  have h2 : 2 ≤ ringB := by have := ringB_ge_eight; omega
  exact le_of_lt (calc n < 2 ^ n := Nat.lt_two_pow_self
    _ ≤ ringB ^ n := Nat.pow_le_pow_left h2 n)

/-- Recursion depth `s(n)` for Algorithm B: minimal `s` with `n ≤ ringB ^ s`. -/
noncomputable def ringExp (n : ℕ) : ℕ := Nat.find (exists_ringExp n)

private theorem le_ringB_pow_ringExp (n : ℕ) : n ≤ ringB ^ ringExp n :=
  Nat.find_spec (exists_ringExp n)

private theorem ringB_pow_ringExp_lt (n : ℕ) (hn : 1 ≤ n) :
    ringB ^ ringExp n ≤ ringB * n := by
  by_cases hs0 : ringExp n = 0
  · rw [hs0, pow_zero]
    have := ringB_ge_eight; nlinarith
  · have hlt : ringB ^ (ringExp n - 1) < n := by
      by_contra hge
      exact Nat.find_min (exists_ringExp n) (by omega : ringExp n - 1 < ringExp n)
        (Nat.le_of_not_lt hge)
    have hpow : ringB ^ ringExp n = ringB * ringB ^ (ringExp n - 1) := by
      have : ringExp n = (ringExp n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    rw [hpow]
    exact Nat.mul_le_mul_left ringB (le_of_lt hlt)

/-- Side length `L(n) = 2 * β^(2 * s(n)) = Θ(n^(2/3))` of the 3-D mesh for Algorithm B. -/
noncomputable abbrev ringSide (n : ℕ) : ℕ := boxSide 0 (ringExp n)

/-- Input/output processor coordinate for matrix entry `(i, j)` in Algorithm B. -/
noncomputable def ringPos (n : ℕ) (ij : Fin n × Fin n) : Coord3D (ringSide n) :=
  entryCoord 0 (ringExp n)
    (⟨ij.1.val, lt_of_lt_of_le ij.1.isLt (le_ringB_pow_ringExp n)⟩,
     ⟨ij.2.val, lt_of_lt_of_le ij.2.isLt (le_ringB_pow_ringExp n)⟩)

/-- `ringPos n` is injective on `Fin n × Fin n`. -/
theorem ringPos_injective (n : ℕ) : Function.Injective (ringPos n) := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
  have h := entryCoord_injective 0 (ringExp n) hEq
  exact Prod.ext (Fin.ext (congrArg (fun x => x.1.val) h))
    (Fin.ext (congrArg (fun x => x.2.val) h))

/-- Full **Algorithm B** for arbitrary `n × n` matrices over any ring `α` on a 3-D mesh of side
`ringSide n` (volume `Θ(n^2)`): prepends a single 1-step zero-masking step outside `ringPos n` so
initial values at all other processors are irrelevant. -/
noncomputable def algBForN (n : ℕ) : RingMesh3D (ringSide n) 6 :=
  let maskStep : RingMesh3D (ringSide n) 6 :=
    localRing3D fun p r =>
      if r = 0 ∨ r = 1 then
        if ∃ ij : Fin n × Fin n, ringPos n ij = p then .load (.self r) else .zero
      else .load (.self r)
  maskStep.seq (algB 0 (ringExp n) : RingMesh3D (ringSide n) 6)

/-- Exactness of `algBForN n` over every `[Ring α]` (without commutativity) and without
preconditions on initial register values outside `ringPos n`. -/
theorem run_algBForN (n : ℕ) (α : Type*) [Ring α]
    (A B : Matrix (Fin n) (Fin n) α)
    (cfg : Coord3D (ringSide n) → Fin 6 → α)
    (hA : ∀ i j, cfg (ringPos n (i, j)) 0 = A i j)
    (hB : ∀ i j, cfg (ringPos n (i, j)) 1 = B i j)
    (i j : Fin n) :
    ((algBForN n).toMesh3D α).run cfg (ringPos n (i, j)) 2 = (A * B) i j := by
  dsimp only [algBForN]
  rw [RingMesh3D.toMesh3D_seq, Mesh3D.run_seq]
  set cfgM := ((localRing3D (L := ringSide n) (R := 6) fun p r =>
    if r = 0 ∨ r = 1 then
      if ∃ ij : Fin n × Fin n, ringPos n ij = p then .load (.self r) else .zero
    else .load (.self r)).toMesh3D α).run cfg
  have hnM := le_ringB_pow_ringExp n
  have hM0 : ∀ r c : Fin (ringB ^ ringExp n),
      cfgM (entryCoord 0 (ringExp n) (r, c)) 0 =
        if hr : r.val < n then if hc : c.val < n then A ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0 else 0 := by
    intro r c
    dsimp only [cfgM]
    rw [run_localRing3D]
    by_cases hr : r.val < n
    · by_cases hc : c.val < n
      · have hex : ∃ ij : Fin n × Fin n, ringPos n ij = entryCoord 0 (ringExp n) (r, c) :=
          ⟨(⟨r.val, hr⟩, ⟨c.val, hc⟩), rfl⟩
        simp only [true_or, ite_true, hex, evalRingOp_load, evalRingSrc_self, hr, hc, dite_true]
        exact hA ⟨r.val, hr⟩ ⟨c.val, hc⟩
      · have hnex : ¬ ∃ ij : Fin n × Fin n, ringPos n ij = entryCoord 0 (ringExp n) (r, c) := by
          rintro ⟨⟨i', j'⟩, hEq⟩
          have h1 := entryCoord_injective 0 (ringExp n) hEq
          have hj : j'.val = c.val := congrArg (fun x => x.2.val) h1
          exact hc (hj ▸ j'.isLt)
        simp only [true_or, ite_true, hnex, ite_false, evalRingOp_zero, hr, hc, dite_true,
          dite_false]
    · have hnex : ¬ ∃ ij : Fin n × Fin n, ringPos n ij = entryCoord 0 (ringExp n) (r, c) := by
        rintro ⟨⟨i', j'⟩, hEq⟩
        have h1 := entryCoord_injective 0 (ringExp n) hEq
        have hi : i'.val = r.val := congrArg (fun x => x.1.val) h1
        exact hr (hi ▸ i'.isLt)
      simp only [true_or, ite_true, hnex, ite_false, evalRingOp_zero, hr, dite_false]
  have hM1 : ∀ r c : Fin (ringB ^ ringExp n),
      cfgM (entryCoord 0 (ringExp n) (r, c)) 1 =
        if hr : r.val < n then if hc : c.val < n then B ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0 else 0 := by
    intro r c
    dsimp only [cfgM]
    rw [run_localRing3D]
    by_cases hr : r.val < n
    · by_cases hc : c.val < n
      · have hex : ∃ ij : Fin n × Fin n, ringPos n ij = entryCoord 0 (ringExp n) (r, c) :=
          ⟨(⟨r.val, hr⟩, ⟨c.val, hc⟩), rfl⟩
        simp only [or_true, ite_true, hex, evalRingOp_load, evalRingSrc_self, hr, hc, dite_true]
        exact hB ⟨r.val, hr⟩ ⟨c.val, hc⟩
      · have hnex : ¬ ∃ ij : Fin n × Fin n, ringPos n ij = entryCoord 0 (ringExp n) (r, c) := by
          rintro ⟨⟨i', j'⟩, hEq⟩
          have h1 := entryCoord_injective 0 (ringExp n) hEq
          have hj : j'.val = c.val := congrArg (fun x => x.2.val) h1
          exact hc (hj ▸ j'.isLt)
        simp only [or_true, ite_true, hnex, ite_false, evalRingOp_zero, hr, hc, dite_true,
          dite_false]
    · have hnex : ¬ ∃ ij : Fin n × Fin n, ringPos n ij = entryCoord 0 (ringExp n) (r, c) := by
        rintro ⟨⟨i', j'⟩, hEq⟩
        have h1 := entryCoord_injective 0 (ringExp n) hEq
        have hi : i'.val = r.val := congrArg (fun x => x.1.val) h1
        exact hr (hi ▸ i'.isLt)
      simp only [or_true, ite_true, hnex, ite_false, evalRingOp_zero, hr, dite_false]
  rw [ringPos, (run_algB (ringExp n) 0 α cfgM).1]
  simp only [Matrix.mul_apply, Matrix.of_apply, hM0, hM1, i.isLt, j.isLt, dite_true]
  let S : Finset (Fin (ringB ^ ringExp n)) := Finset.univ.filter fun k => k.val < n
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_bij (fun k hk => (⟨k.val, (Finset.mem_filter.mp hk).2⟩ : Fin n))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (fun x : Fin n => x.val) h))
      (fun k _ => ⟨⟨k.val, lt_of_lt_of_le k.isLt hnM⟩, by simp [S, k.isLt], rfl⟩) ?_
    intro k hk
    have hlt : k.val < n := (Finset.mem_filter.mp hk).2
    simp [hlt]
  · intro k _ hnot
    have hge : ¬ k.val < n := by simpa [S] using hnot
    simp [hge]

/-- Explicit volume bounds `8 * n^2 ≤ (ringSide n)^3 ≤ 8 * ringB^2 * n^2` for `1 ≤ n`. -/
theorem ringSide_vol_bounds {n : ℕ} (hn : 1 ≤ n) :
    8 * (n : ℝ) ^ 2 ≤ ((ringSide n : ℝ) ^ 3) ∧
      ((ringSide n : ℝ) ^ 3) ≤ 8 * (ringB : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
  have hcube : (ringSide n) ^ 3 = 8 * (ringB ^ ringExp n) ^ 2 := by
    dsimp only [ringSide, ringB]
    rw [boxSide_eq, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    ring_nf
  have hcubeR : ((ringSide n : ℝ) ^ 3) = 8 * ((ringB ^ ringExp n : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast hcube
  rw [hcubeR]
  have hlo : (n : ℝ) ≤ (ringB ^ ringExp n : ℕ) := by exact_mod_cast le_ringB_pow_ringExp n
  have hhi : ((ringB ^ ringExp n : ℕ) : ℝ) ≤ (ringB : ℝ) * (n : ℝ) := by
    exact_mod_cast ringB_pow_ringExp_lt n hn
  constructor
  · nlinarith
  · have hsq : ((ringB ^ ringExp n : ℕ) : ℝ) ^ 2 ≤ ((ringB : ℝ) * (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hhi 2
    nlinarith

/-- Explicit step-count bounds `(1/5) * n^(2/3) ≤ (algBForN n).steps ≤ C * n^(2/3)` for `1 ≤ n`. -/
theorem steps_algBForN_bounds {n : ℕ} (hn : 1 ≤ n) :
    (1 / 5 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ ((algBForN n).steps : ℝ) ∧
      ((algBForN n).steps : ℝ) ≤
        (2 * ringStepConstK + 1 : ℝ) * (ringB : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hBpos : (0 : ℝ) < (ringB : ℝ) := by exact_mod_cast ringB_pos
  constructor
  · let initZ : Matrix (Fin n) (Fin n) ℤ → Matrix (Fin n) (Fin n) ℤ →
        Coord3D (ringSide n) → Fin 6 → ℤ := fun A B p r =>
      if r = 0 then
        if h : ∃ ij, ringPos n ij = p then A (Classical.choose h).1 (Classical.choose h).2 else 0
      else if r = 1 then
        if h : ∃ ij, ringPos n ij = p then B (Classical.choose h).1 (Classical.choose h).2 else 0
      else 0
    have hlb := gentleman_lower_bound_3D (L := ringSide n) (State := Fin 6 → ℤ) (R := ℤ)
      ((algBForN n).toMesh3D ℤ) (ringPos n) (ringPos n) (ringPos n)
      (ringPos_injective n) initZ
      (fun A₁ A₂ B q hAeq => by
        funext r
        dsimp only [initZ]
        split_ifs with hr0 h
        · exact hAeq _ _ (Classical.choose_spec h)
        · rfl
        · rfl
        · rfl
        · rfl)
      (fun A B₁ B₂ q hBeq => by
        funext r
        dsimp only [initZ]
        split_ifs with hr0 h hr1 h'
        · rfl
        · rfl
        · exact hBeq _ _ (Classical.choose_spec h')
        · rfl
        · rfl)
      (fun s => s 2)
      (fun A B i j => by
        refine run_algBForN n ℤ A B (initZ A B) ?_ ?_ i j
        · intro r c
          have hex : ∃ ij, ringPos n ij = ringPos n (r, c) := ⟨(r, c), rfl⟩
          simp only [initZ, ite_true, hex, dite_true]
          have hch := ringPos_injective n (Classical.choose_spec hex)
          rw [hch]
        · intro r c
          have hex : ∃ ij, ringPos n ij = ringPos n (r, c) := ⟨(r, c), rfl⟩
          simp only [initZ, Fin.reduceEq, ite_false, ite_true, hex, dite_true]
          have hch := ringPos_injective n (Classical.choose_spec hex)
          rw [hch])
    rw [RingMesh3D.steps_toMesh3D] at hlb
    have hrpow := gentleman_lower_bound_3D_rpow hlb
    have hsteps_pos : (1 : ℝ) ≤ ((algBForN n).steps : ℝ) := by
      have h1 : 1 ≤ (algBForN n).steps := by
        dsimp only [algBForN]; rw [RingMesh3D.steps_seq, steps_localRing3D]; omega
      exact_mod_cast h1
    linarith
  · have hsteps : (algBForN n).steps ≤ 1 + ringStepConstK * ringSide n := by
      dsimp only [algBForN, ringSide]
      rw [RingMesh3D.steps_seq, steps_localRing3D]
      exact Nat.add_le_add_left (steps_algB_le (ringExp n) 0) 1
    have hvol := (ringSide_vol_bounds hn).2
    have hside_le : (ringSide n : ℝ) ≤
        2 * (ringB : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
      have hpow3 : (2 * (ringB : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 =
          8 * (ringB : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((ringB : ℝ) ^ _),
          ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul (le_of_lt hBpos),
          ← Real.rpow_mul (le_of_lt hnPos)]
        norm_num
      by_contra hgt
      push Not at hgt
      have h3 : (2 * (ringB : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 <
          (ringSide n : ℝ) ^ 3 := pow_lt_pow_left₀ hgt (by positivity) (by decide)
      rw [hpow3] at h3
      linarith
    have h1le : (1 : ℝ) ≤ (ringB : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
      have h1 : (1 : ℝ) ≤ (ringB : ℝ) ^ ((2 : ℝ) / 3) :=
        Real.one_le_rpow (by exact_mod_cast ringB_pos) (by norm_num)
      have h2 : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) :=
        Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
      nlinarith
    have hstepsR : ((algBForN n).steps : ℝ) ≤ 1 + (ringStepConstK : ℝ) * (ringSide n : ℝ) := by
      exact_mod_cast hsteps
    have hKnonneg : (0 : ℝ) ≤ (ringStepConstK : ℝ) := Nat.cast_nonneg _
    nlinarith

/-- **Theorem 2 (`thm:3dringmult`)**: Algorithm B (`algBForN`) computes the product of arbitrary
`n × n` matrices over any ring `α` on a 3-D mesh of volume `L(n)^3 = Θ(n^2)` in `Θ(n^(2/3))` time
using `6` ring registers per processor; moreover, `Ω(n^(2/3))` is optimal over 3-D meshes of any
size by Gentleman's 3-D communication lower bound. -/
theorem theorem_2_ring_matmul_3d :
    (∀ n, Function.Injective (ringPos n)) ∧
    (∀ n (α : Type*) [Ring α] (A B : Matrix (Fin n) (Fin n) α)
      (cfg : Coord3D (ringSide n) → Fin 6 → α),
      (∀ i j, cfg (ringPos n (i, j)) 0 = A i j) →
      (∀ i j, cfg (ringPos n (i, j)) 1 = B i j) →
      ∀ i j, ((algBForN n).toMesh3D α).run cfg (ringPos n (i, j)) 2 = (A * B) i j) ∧
    (fun n : ℕ => ((ringSide n : ℝ) ^ 3)) =Θ[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ 2) ∧
    (fun n : ℕ => ((algBForN n).steps : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ ((2 : ℝ) / 3)) ∧
    (∀ (L : ℕ → ℕ) (State : ℕ → Type) (P : ∀ n, Mesh3D (L n) (State n))
      (posA posB posC : ∀ n, Fin n × Fin n → Coord3D (L n))
      (read : ∀ n, State n → ℤ)
      (init : ∀ n, Matrix (Fin n) (Fin n) ℤ → Matrix (Fin n) (Fin n) ℤ →
        Coord3D (L n) → State n),
      (∀ n, 1 ≤ n → Function.Injective (posA n)) →
      (∀ n, 1 ≤ n → ∀ (A₁ A₂ B : Matrix (Fin n) (Fin n) ℤ) (q : Coord3D (L n)),
        (∀ i k, posA n (i, k) = q → A₁ i k = A₂ i k) → init n A₁ B q = init n A₂ B q) →
      (∀ n, 1 ≤ n → ∀ (A B₁ B₂ : Matrix (Fin n) (Fin n) ℤ) (q : Coord3D (L n)),
        (∀ k j, posB n (k, j) = q → B₁ k j = B₂ k j) → init n A B₁ q = init n A B₂ q) →
      (∀ n, 1 ≤ n → ∀ (A B : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n),
        read n ((P n).run (init n A B) (posC n (i, j))) = (A * B) i j) →
      (fun n : ℕ => (n : ℝ) ^ ((2 : ℝ) / 3)) =O[Filter.atTop]
        (fun n : ℕ => ((P n).steps + 1 : ℝ))) := by
  refine ⟨ringPos_injective, fun n α _ A B cfg hA hB i j =>
      run_algBForN n α A B cfg hA hB i j, ?_, ?_, ?_⟩
  · constructor
    · rw [Asymptotics.isBigO_iff]
      refine ⟨8 * (ringB : ℝ) ^ 2, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact (ringSide_vol_bounds hn).2
    · rw [Asymptotics.isBigO_iff]
      refine ⟨1 / 8, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      linarith [(ringSide_vol_bounds hn).1]
  · constructor
    · rw [Asymptotics.isBigO_iff]
      refine ⟨(2 * ringStepConstK + 1 : ℝ) * (ringB : ℝ) ^ ((2 : ℝ) / 3),
        Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
      have hpos : (0 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg n) _
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hpos]
      exact (steps_algBForN_bounds hn).2
    · rw [Asymptotics.isBigO_iff]
      refine ⟨5, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
      have hpos : (0 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg n) _
      rw [Real.norm_of_nonneg hpos, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      linarith [(steps_algBForN_bounds hn).1]
  · intro L State P posA posB posC read init hAinj hinitA hinitB hcorr
    rw [Asymptotics.isBigO_iff]
    refine ⟨4, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
    have hpos : (0 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    rw [Real.norm_of_nonneg hpos, Real.norm_of_nonneg (by positivity)]
    have hlb := gentleman_lower_bound_3D (P n) (posA n) (posB n) (posC n)
      (hAinj n hn) (init n) (hinitA n hn) (hinitB n hn) (read n) (hcorr n hn)
    have hrpow := gentleman_lower_bound_3D_rpow hlb
    linarith

end Papers.arxiv_2412_14441
