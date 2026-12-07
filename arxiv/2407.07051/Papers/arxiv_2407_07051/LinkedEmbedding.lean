module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051v3,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07051.LinkedRouter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linked-Subgraph `3SAT-3` Embedding: Stage-2 Builder, Correctness, and Runtime

This module completes the `3SAT-3` to `DecColSub(H)` linked-subgraph reduction used in
Theorem 1.1 (`fact:density-makes-hard`) and Theorem A.6 (`fact:density-makes-hard-decision`):
* `pow2Unary` and `computableInO_pow2Unary`: unary exponential bridge `D ↦ 2 ^ D` in time
  `O((D + 1)^3 * 2^D)`.
* `buildFromUnary` and `computableInPolyTime_buildFromUnary`: single universal-degree
  polynomial-time Stage-2 builder independent of `k`, `t`, and `H`.
* `embedGraph`, `embedGraph_numVertices_le`, `embedGraph_correct`, and `exists_degree_embedGraph`:
  produces an `H`-colored graph with `≤ k * 2^16 * 2^(12 * (φ.length / t))` vertices in time
  `O_H(2^(12 * d_emb * (φ.length / t)) * poly(|encCNF φ|))` for a universal constant `d_emb ≥ 1`
  independent of `H`, such that `φ ∈ ThreeSATThree ↔ 0 < encColSubCount H (embedGraph r φ)`.
-/

public section

namespace Papers.arxiv_2407_07051

open Cslib.Complexity Cslib.Logic.PL Turing Turing.MultiTapeTM SimpleGraph Finset
open scoped BigOperators

/-! ### Section 1: `pow2Unary` Bridge and Universal-Degree Stage 2 (`buildFromUnary`) -/

section Stage2Builder

/-- Exponential bridge `D ↦ 2 ^ D` converting binary `D` to unary `2 ^ D`. -/
def pow2Unary (D : ℕ) : ℕ := 2 ^ D

theorem pow2Unary_eq (D : ℕ) : pow2Unary D = 2 ^ D := by rfl

/-- `pow2Unary` is computable from `encNat` to `encUnary` in time `O((D + 1)^3 * 2^D)`. -/
theorem computableInO_pow2Unary :
    ComputableInO pow2Unary encNat encUnary
      (fun D => (D + 1) ^ 3 * 2 ^ D + (D + 1) ^ 3)
      (fun D => (D + 1) ^ 2 * 2 ^ D + (D + 1) ^ 2) := by
  have hdbl_lin : ComputableInO (fun u : ℕ => u + u) encUnary encUnary
      (fun u => u + 1) (fun u => u + 1) := by
    have hcat : ComputableInDegree (fun w : List Bool => w ++ w) encBits encBits 1 1 :=
      (ComputableInDegree.id' (enc := encBits)).append
        (ComputableInDegree.id' (enc := encBits)) (fun _ => rfl)
    have h1 := hcat.inO.of_encIn_eq (encD := encUnary) (fun u : ℕ => List.replicate u true)
      fun u => by simp [encUnary_apply, encBits_apply]
    refine (h1.of_enc_eq (g := fun u : ℕ => u + u) (encC := encUnary) fun u => by
      dsimp only [Function.comp_apply]
      rw [encUnary_apply, encBits_apply, List.replicate_add]).mono 1 (fun u => ?_) (fun u => ?_)
    · simp
    · simp
  have hiter_eq : ∀ D : ℕ, (fun u : ℕ => u + u)^[D] 1 = 2 ^ D := by
    intro D
    induction D with
    | zero => rfl
    | succ D ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ', two_mul]
  have hiter := ComputableInO.iterate (encIn := encNat) (encB := encUnary)
    (n := id) (init := fun _ => (1 : ℕ)) (step := fun u => u + u)
    (ComputableInO.of_eq fun _ => rfl)
    (ComputableInO.const 1)
    hdbl_lin
    (R := fun D => 2 ^ D + 1) (Q := fun D => 2 ^ D + 1) (B := fun D => 2 ^ D)
    (fun D k hk => by
      rw [hiter_eq k]; exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hk) 1)
    (fun D k hk => by
      rw [hiter_eq k]; exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hk) 1)
    (fun D k hk => by
      rw [hiter_eq k, encUnary_apply, List.length_replicate]
      exact Nat.pow_le_pow_right (by decide) hk)
  refine (hiter.of_enc_eq fun D => by simp [pow2Unary, hiter_eq]).mono 8 (fun D => ?_) (fun D => ?_)
  · dsimp only [id]
    have hbits : (encNat D).length ≤ D + 1 := by
      have := Nat.size_le_self D
      rw [encNat_apply, Nat.size_eq_bits_len]; omega
    have hbits_sq : ((encNat D).length + 1) ^ 2 ≤ 4 * (D + 1) ^ 2 := by nlinarith
    have hpow1 : 1 ≤ 2 ^ D := Nat.one_le_two_pow
    have hD_le_cub : D + 1 ≤ (D + 1) ^ 3 := Nat.le_self_pow (by decide) (D + 1)
    have hDpow : (D + 1) * 2 ^ D ≤ (D + 1) ^ 3 * 2 ^ D := Nat.mul_le_mul_right _ hD_le_cub
    have hmul : (D + 1) * (2 ^ D + 1 + 2 ^ D + ((encNat D).length + 1) ^ 2) ≤
        (D + 1) * (3 * 2 ^ D + 4 * (D + 1) ^ 2) :=
      Nat.mul_le_mul_left _ (by linarith)
    have hdist : (D + 1) * (3 * 2 ^ D + 4 * (D + 1) ^ 2) =
        3 * ((D + 1) * 2 ^ D) + 4 * (D + 1) ^ 3 := by ring
    rw [hdist] at hmul
    have h3 : 3 * ((D + 1) * 2 ^ D) ≤ 3 * ((D + 1) ^ 3 * 2 ^ D) := Nat.mul_le_mul_left 3 hDpow
    omega
  · dsimp only [id]
    have hbits : (encNat D).length ≤ D + 1 := by
      have := Nat.size_le_self D
      rw [encNat_apply, Nat.size_eq_bits_len]; omega
    have hpow1 : 1 ≤ 2 ^ D := Nat.one_le_two_pow
    have hsq1 : 1 ≤ (D + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos D)
    have hD_le_sq : D + 1 ≤ (D + 1) ^ 2 := Nat.le_self_pow (by decide) (D + 1)
    have hpow_le : 2 ^ D ≤ (D + 1) ^ 2 * 2 ^ D := Nat.le_mul_of_pos_left _ hsq1
    linarith

/-- Capped power of two `min (2 ^ a) U` computed by a bounded unary fold (intermediate states
`≤ U`). -/
def pow2Cap (U a : ℕ) : ℕ :=
  (List.range a).foldl (fun acc _ => min (acc + acc) U) (min 1 U)

private theorem pow2Cap_eq (U a : ℕ) : pow2Cap U a = min (2 ^ a) U := by
  have hgen : ∀ (l : List ℕ) (x : ℕ),
      l.foldl (fun acc _ => min (acc + acc) U) (min x U) = min (2 ^ l.length * x) U := by
    intro l
    induction l with
    | nil => intro x; simp
    | cons _ rest ih =>
      intro x
      rw [List.foldl_cons, List.length_cons, pow_succ, mul_assoc]
      have hmin : min (min x U + min x U) U = min (2 * x) U := by omega
      rw [hmin, ih (2 * x)]
  have := hgen (List.range a) 1
  simpa [pow2Cap] using this

private theorem computableInPolyTime_pow2Cap :
    ComputableInPolyTime (fun p : ℕ × ℕ => pow2Cap p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => min (q.1.2 + q.1.2) q.1.1)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    ComputableInPolyTime.unary_min.comp ((ComputableInPolyTime.unary_add'
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))).prod
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  have hinit : ComputableInPolyTime (fun p : ℕ × ℕ => min 1 p.1)
      (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_min.comp
      ((ComputableInPolyTime.const 1).prod (ComputableInPolyTime.fst encUnary encUnary))
  have hfold := ComputableInPolyTime.foldlWith (encIn := encPair encUnary encUnary)
    (encP := encUnary) (encA := encUnary) (encB := encUnary)
    (par := Prod.fst) (list := fun p => List.range p.2)
    (init := fun p => min 1 p.1) (step := fun U acc _ => min (acc + acc) U)
    (ComputableInPolyTime.fst _ _)
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.snd _ _))
    hinit hstep
    (B := fun p => (encPair encUnary encUnary p).length) .self
    (fun p i _ => by
      have hle : ((List.range p.2).take i).foldl (fun acc _ => min (acc + acc) p.1) (min 1 p.1) ≤
          p.1 := by
        have hgen : ∀ (l : List ℕ) (x : ℕ), x ≤ p.1 →
            l.foldl (fun acc _ => min (acc + acc) p.1) x ≤ p.1 := by
          intro l; induction l with
          | nil => intro x hx; exact hx
          | cons _ rest ih => intro x _; exact ih _ (min_le_right _ _)
        exact hgen _ _ (min_le_right _ _)
      rw [encUnary_apply, List.length_replicate, length_encPair, encUnary_apply,
        List.length_replicate]
      omega)
  exact hfold.of_enc_eq fun _ => rfl

/-- Check whether assignment bitmask `mask` is locally valid at pattern vertex `w`. -/
def isValidMask (termL termR : List ℕ) (clausesByBucket : List (List ℕ))
    (U w : ℕ) (act : List OccRec) (mask : ℕ) : Bool :=
  decide (mask < pow2Cap U act.length) &&
  (!(decide (w ∈ termL)) ||
    act.zipIdx.all fun ep₁ =>
      act.zipIdx.all fun ep₂ =>
        decide (ep₁.1.1.2 ≠ ep₂.1.1.2) || (mask.testBit ep₁.2 == mask.testBit ep₂.2)) &&
  (match termR.idxOf? w with
   | none => true
   | some j =>
     (clausesByBucket.getD j []).all fun cIdx =>
       act.zipIdx.any fun ep =>
         decide (ep.1.2.1 = cIdx) && (mask.testBit ep.2 == ep.1.2.2))

/-- Check whether two local masks `(u, m₁)` and `(v, m₂)` agree on all shared literal
occurrences. -/
def masksConsistent (actU actV : List OccRec) (m₁ m₂ : ℕ) : Bool :=
  actU.zipIdx.all fun ep₁ =>
    actV.zipIdx.all fun ep₂ =>
      decide (ep₁.1.1.1 ≠ ep₂.1.1.1) || (m₁.testBit ep₁.2 == m₂.testBit ep₂.2)

private theorem masksConsistent_symm (actU actV : List OccRec) (m₁ m₂ : ℕ) :
    masksConsistent actU actV m₁ m₂ = true → masksConsistent actV actU m₂ m₁ = true := by
  simp only [masksConsistent, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  intro h ep₂ h2 ep₁ h1
  rcases h ep₁ h1 ep₂ h2 with hne | heq
  · exact Or.inl hne.symm
  · exact Or.inr heq.symm

/-- **Universal-degree Stage-2 builder**: given `(prepData, U)` with `U` in unary, construct the
`H`-colored graph `G` with `≤ k * U` vertices whose colorful `H`-subgraphs correspond 1-to-1 to
satisfying assignments of `φ`. Crucially, this single function is independent of `H`, `k`, `t`. -/
def buildFromUnary (p : PrepData × ℕ) : EncColoredGraph :=
  let k := p.1.1.1
  let edgesH := p.1.1.2
  let termL := p.1.2.1.1
  let termR := p.1.2.1.2
  let activeByVertex := p.1.2.2.1
  let clausesByBucket := p.1.2.2.2
  let U := p.2
  let rawVerts : List (ℕ × ℕ) := (List.range k).flatMap fun w =>
    let act := activeByVertex.getD w []
    ((List.range U).filter fun mask =>
      isValidMask termL termR clausesByBucket U w act mask).map fun mask => (w, mask)
  let verts : List ((ℕ × ℕ) × ℕ) := rawVerts.zipIdx
  let coloredVertices : List (ℕ × ℕ) := verts.map fun v => (v.2, v.1.1)
  let edges : List (ℕ × ℕ) := verts.flatMap fun v₁ =>
    (verts.filter fun v₂ =>
      decide (v₁.2 < v₂.2) &&
      EncColoredGraph.memEdgeList edgesH v₁.1.1 v₂.1.1 &&
      masksConsistent (activeByVertex.getD v₁.1.1 []) (activeByVertex.getD v₂.1.1 [])
        v₁.1.2 v₂.1.2).map fun v₂ => (v₁.2, v₂.2)
  ⟨coloredVertices, edges⟩

private theorem computableInPolyTime_isValidMask :
    ComputableInPolyTime
      (fun q : ((List ℕ × List ℕ) × (List (List ℕ) × ℕ)) × ((ℕ × List OccRec) × ℕ) =>
        isValidMask q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2.1.1 q.2.1.2 q.2.2)
      (encPair (encPair (encPair (encList encUnary) (encList encUnary))
        (encPair (encList (encList encUnary)) encUnary))
        (encPair (encPair encUnary (encList encOccRec)) encUnary))
      encBool := by
  have hp2 := computableInPolyTime_pow2Cap
  have hidx_eq (termR : List ℕ) (clausesByBucket : List (List ℕ)) (w : ℕ)
      (act : List OccRec) (mask : ℕ) :
      (match termR.idxOf? w with
       | none => true
       | some j =>
         (clausesByBucket.getD j []).all fun cIdx =>
           act.zipIdx.any fun ep =>
             decide (ep.1.2.1 = cIdx) && (mask.testBit ep.2 == ep.1.2.2)) =
      (!(decide (w ∈ termR)) ||
        (clausesByBucket.getD (termR.idxOf w) []).all fun cIdx =>
          act.zipIdx.any fun ep =>
            decide (ep.1.2.1 = cIdx) && (mask.testBit ep.2 == ep.1.2.2)) := by
    by_cases hw : w ∈ termR
    · have hsome : ∀ (l : List ℕ), w ∈ l → l.idxOf? w = some (l.idxOf w) := by
        intro l hl
        induction l with
        | nil => cases hl
        | cons a rest ih =>
          simp only [List.idxOf?_cons, List.idxOf_cons]
          by_cases h : a = w
          · subst h; simp
          · have hw' : w ∈ rest := (List.mem_cons.mp hl).resolve_left (Ne.symm h)
            simp [beq_false_of_ne h, ih hw']
      simp [hw, hsome termR hw]
    · have hnone : termR.idxOf? w = none := List.idxOf?_eq_none_iff.mpr hw
      simp [hw, hnone]
  have hmain : ComputableInPolyTime
      (fun q : ((List ℕ × List ℕ) × (List (List ℕ) × ℕ)) × ((ℕ × List OccRec) × ℕ) =>
        decide (q.2.2 < pow2Cap q.1.2.2 q.2.1.2.length) &&
        (!(decide (q.2.1.1 ∈ q.1.1.1)) ||
          q.2.1.2.zipIdx.all fun ep₁ =>
            q.2.1.2.zipIdx.all fun ep₂ =>
              decide (ep₁.1.1.2 ≠ ep₂.1.1.2) ||
                (q.2.2.testBit ep₁.2 == q.2.2.testBit ep₂.2)) &&
        (!(decide (q.2.1.1 ∈ q.1.1.2)) ||
          (q.1.2.1.getD (q.1.1.2.idxOf q.2.1.1) []).all fun cIdx =>
            q.2.1.2.zipIdx.any fun ep =>
              decide (ep.1.2.1 = cIdx) && (q.2.2.testBit ep.2 == ep.1.2.2)))
      (encPair (encPair (encPair (encList encUnary) (encList encUnary))
        (encPair (encList (encList encUnary)) encUnary))
        (encPair (encPair encUnary (encList encOccRec)) encUnary))
      encBool := by
    fun_prop
  exact hmain.of_enc_eq fun q => by
    simp only [isValidMask, hidx_eq]

private theorem computableInPolyTime_masksConsistent :
    ComputableInPolyTime
      (fun q : (List OccRec × List OccRec) × (ℕ × ℕ) =>
        masksConsistent q.1.1 q.1.2 q.2.1 q.2.2)
      (encPair (encPair (encList encOccRec) (encList encOccRec)) (encPair encUnary encUnary))
      encBool := by
  unfold masksConsistent
  fun_prop

private theorem computableInPolyTime_memEdgeListUnary :
    ComputableInPolyTime
      (fun q : List (ℕ × ℕ) × (ℕ × ℕ) => EncColoredGraph.memEdgeList q.1 q.2.1 q.2.2)
      (encPair (encList (encPair encUnary encUnary)) (encPair encUnary encUnary)) encBool := by
  have heq : ∀ q : List (ℕ × ℕ) × (ℕ × ℕ),
      EncColoredGraph.memEdgeList q.1 q.2.1 q.2.2 =
        (decide (q.2.1 ≠ q.2.2) &&
          (decide ((q.2.1, q.2.2) ∈ q.1) || decide ((q.2.2, q.2.1) ∈ q.1))) := fun q => by
    rw [Bool.eq_iff_iff, EncColoredGraph.memEdgeList_eq_true_iff]
    simp
  exact (show ComputableInPolyTime
    (fun q : List (ℕ × ℕ) × (ℕ × ℕ) =>
      decide (q.2.1 ≠ q.2.2) &&
        (decide ((q.2.1, q.2.2) ∈ q.1) || decide ((q.2.2, q.2.1) ∈ q.1)))
    (encPair (encList (encPair encUnary encUnary)) (encPair encUnary encUnary)) encBool by
      fun_prop).of_enc_eq fun q => by rw [heq q]

private theorem computableInPolyTime_buildEdgesStep :
    ComputableInPolyTime
      (fun q : ((List (ℕ × ℕ) × List (List OccRec)) × List ((ℕ × ℕ) × ℕ)) =>
        q.2.flatMap fun v₁ =>
          (q.2.filter fun v₂ =>
            decide (v₁.2 < v₂.2) &&
            EncColoredGraph.memEdgeList q.1.1 v₁.1.1 v₂.1.1 &&
            masksConsistent (q.1.2.getD v₁.1.1 []) (q.1.2.getD v₂.1.1 [])
              v₁.1.2 v₂.1.2).map fun v₂ => (v₁.2, v₂.2))
      (encPair (encPair (encList (encPair encUnary encUnary)) (encList (encList encOccRec)))
        (encList (encPair (encPair encUnary encUnary) encUnary)))
      (encList (encPair encUnary encUnary)) := by
  have hmemU := computableInPolyTime_memEdgeListUnary
  have hcon := computableInPolyTime_masksConsistent
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.snd _ _) ?_
  have hfilt : ComputableInPolyTime
      (fun r : ((List (ℕ × ℕ) × List (List OccRec)) × List ((ℕ × ℕ) × ℕ)) ×
          ((ℕ × ℕ) × ℕ) =>
        r.1.2.filter fun v₂ =>
          decide (r.2.2 < v₂.2) &&
          EncColoredGraph.memEdgeList r.1.1.1 r.2.1.1 v₂.1.1 &&
          masksConsistent (r.1.1.2.getD r.2.1.1 []) (r.1.1.2.getD v₂.1.1 [])
            r.2.1.2 v₂.1.2)
      (encPair (encPair (encPair (encList (encPair encUnary encUnary))
        (encList (encList encOccRec)))
        (encList (encPair (encPair encUnary encUnary) encUnary)))
        (encPair (encPair encUnary encUnary) encUnary))
      (encList (encPair (encPair encUnary encUnary) encUnary)) := by
    refine ComputableInPolyTime.filterWithInput
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) ?_
    let encStep := encPair (encPair (encPair (encPair (encList (encPair encUnary encUnary))
      (encList (encList encOccRec)))
      (encList (encPair (encPair encUnary encUnary) encUnary)))
      (encPair (encPair encUnary encUnary) encUnary))
      (encPair (encPair encUnary encUnary) encUnary)
    have hlt : ComputableInPolyTime
        (fun s : (((List (ℕ × ℕ) × List (List OccRec)) × List ((ℕ × ℕ) × ℕ)) ×
            ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) => decide (s.1.2.2 < s.2.2))
        encStep encBool := by fun_prop
    have hme : ComputableInPolyTime
        (fun s : (((List (ℕ × ℕ) × List (List OccRec)) × List ((ℕ × ℕ) × ℕ)) ×
            ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) =>
          EncColoredGraph.memEdgeList s.1.1.1.1 s.1.2.1.1 s.2.1.1)
        encStep encBool :=
      hmemU.comp (show ComputableInPolyTime
        (fun s : (((List (ℕ × ℕ) × List (List OccRec)) × List ((ℕ × ℕ) × ℕ)) ×
            ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) => (s.1.1.1.1, (s.1.2.1.1, s.2.1.1)))
        encStep (encPair (encList (encPair encUnary encUnary)) (encPair encUnary encUnary)) by
          fun_prop)
    have hmc : ComputableInPolyTime
        (fun s : (((List (ℕ × ℕ) × List (List OccRec)) × List ((ℕ × ℕ) × ℕ)) ×
            ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) =>
          masksConsistent (s.1.1.1.2.getD s.1.2.1.1 []) (s.1.1.1.2.getD s.2.1.1 [])
            s.1.2.1.2 s.2.1.2)
        encStep encBool :=
      hcon.comp (show ComputableInPolyTime
        (fun s : (((List (ℕ × ℕ) × List (List OccRec)) × List ((ℕ × ℕ) × ℕ)) ×
            ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) =>
          ((s.1.1.1.2.getD s.1.2.1.1 [], s.1.1.1.2.getD s.2.1.1 []), (s.1.2.1.2, s.2.1.2)))
        encStep
        (encPair (encPair (encList encOccRec) (encList encOccRec)) (encPair encUnary encUnary))
        by fun_prop)
    have hand : ComputableInPolyTime (fun q : Bool × Bool => q.1 && q.2)
        (encPair encBool encBool) encBool := by fun_prop
    exact hand.comp ((hand.comp (hlt.prod hme)).prod hmc)
  exact ComputableInPolyTime.mapWithInput hfilt (by fun_prop)

/-- **Universal-degree Stage-2 polynomial time**: `buildFromUnary` is a single fixed
`ComputableInPolyTime` function independent of `H`, `k`, and `t`. -/
theorem computableInPolyTime_buildFromUnary :
    ComputableInPolyTime buildFromUnary (encPair encPrepData encUnary) encColoredGraph := by
  have hval := computableInPolyTime_isValidMask
  have hrawVerts : ComputableInPolyTime
      (fun p : PrepData × ℕ =>
        (List.range p.1.1.1).flatMap fun w =>
          ((List.range p.2).filter fun mask =>
            isValidMask p.1.2.1.1 p.1.2.1.2 p.1.2.2.2 p.2 w (p.1.2.2.1.getD w []) mask).map
              fun mask => (w, mask))
      (encPair encPrepData encUnary) (encList (encPair encUnary encUnary)) := by
    have hrangeK : ComputableInPolyTime (fun p : PrepData × ℕ => List.range p.1.1.1)
        (encPair encPrepData encUnary) (encList encUnary) := by fun_prop
    refine ComputableInPolyTime.flatMapWithInput hrangeK ?_
    have hrangeU : ComputableInPolyTime (fun pw : (PrepData × ℕ) × ℕ => List.range pw.1.2)
        (encPair (encPair encPrepData encUnary) encUnary) (encList encUnary) := by fun_prop
    have hfilt : ComputableInPolyTime
        (fun pw : (PrepData × ℕ) × ℕ =>
          (List.range pw.1.2).filter fun mask =>
            isValidMask pw.1.1.2.1.1 pw.1.1.2.1.2 pw.1.1.2.2.2 pw.1.2 pw.2
              (pw.1.1.2.2.1.getD pw.2 []) mask)
        (encPair (encPair encPrepData encUnary) encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput hrangeU ?_
      have harg : ComputableInPolyTime
          (fun pwm : ((PrepData × ℕ) × ℕ) × ℕ =>
            (((pwm.1.1.1.2.1.1, pwm.1.1.1.2.1.2), (pwm.1.1.1.2.2.2, pwm.1.1.2)),
             ((pwm.1.2, pwm.1.1.1.2.2.1.getD pwm.1.2 []), pwm.2)))
          (encPair (encPair (encPair encPrepData encUnary) encUnary) encUnary)
          (encPair (encPair (encPair (encList encUnary) (encList encUnary))
            (encPair (encList (encList encUnary)) encUnary))
            (encPair (encPair encUnary (encList encOccRec)) encUnary)) := by
        fun_prop
      exact hval.comp harg
    exact ComputableInPolyTime.mapWithInput hfilt (by fun_prop)
  have hverts : ComputableInPolyTime
      (fun p : PrepData × ℕ =>
        ((List.range p.1.1.1).flatMap fun w =>
          ((List.range p.2).filter fun mask =>
            isValidMask p.1.2.1.1 p.1.2.1.2 p.1.2.2.2 p.2 w (p.1.2.2.1.getD w []) mask).map
              fun mask => (w, mask)).zipIdx)
      (encPair encPrepData encUnary) (encList (encPair (encPair encUnary encUnary) encUnary)) :=
    (ComputableInPolyTime.zipIdx (encPair encUnary encUnary)).comp hrawVerts
  have hcvs : ComputableInPolyTime (fun p : PrepData × ℕ => (buildFromUnary p).coloredVertices)
      (encPair encPrepData encUnary) (encList (encPair encNat encNat)) := by
    have hmap := ComputableInPolyTime.mapWith
      (ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)) |>.prod
        (ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.fst _ _).comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)))))
      (ComputableInPolyTime.const (encIn := encPair encPrepData encUnary) (encOut := encUnit) ())
      hverts
    exact hmap.of_enc_eq fun _ => rfl
  have hedges : ComputableInPolyTime (fun p : PrepData × ℕ => (buildFromUnary p).edges)
      (encPair encPrepData encUnary) (encList (encPair encNat encNat)) := by
    have hprepArgs : ComputableInPolyTime
        (fun p : PrepData × ℕ => (p.1.1.2, p.1.2.2.1))
        (encPair encPrepData encUnary)
        (encPair (encList (encPair encUnary encUnary)) (encList (encList encOccRec))) := by
      fun_prop
    have hflat := computableInPolyTime_buildEdgesStep.comp (hprepArgs.prod hverts)
    have hconv : ComputableInPolyTime
        (fun l : List (ℕ × ℕ) => l)
        (encList (encPair encUnary encUnary)) (encList (encPair encNat encNat)) := by
      have h1 := ComputableInPolyTime.mapWith
        ((ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))).prod
          (ComputableInPolyTime.unary_to_binary.comp
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))))
        (ComputableInPolyTime.const (encIn := encList (encPair encUnary encUnary))
          (encOut := encUnit) ()) .id'
      exact h1.of_enc_eq fun l => by simp [List.map_id']
    exact (hconv.comp hflat).of_enc_eq fun _ => rfl
  exact (encColoredGraph_mk_polyTime.comp (hcvs.prod hedges)).of_enc_eq fun p => by
    cases h : buildFromUnary p
    simp [h]

/-- The full `3SAT-3`-to-`DecColSub(H)` embedding graph associated to a `LinkedRouter k t H`. -/
noncomputable def embedGraph {k t : ℕ} {H : SimpleGraph (Fin k)} [DecidableRel H.Adj]
    (r : LinkedRouter k t H) (φ : CNF ℕ) : EncColoredGraph :=
  let prep := prepEmbed k t (encEdgesOfFin H) r.termL r.termR r.tbl φ
  buildFromUnary (prep.1, pow2Unary prep.2)

end Stage2Builder

/-! ### Section 2: Size Bound, Exact Correctness, and Universal-Degree Runtime -/

section EmbeddingCorrectness

private def maskOfBits : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n + 1, f => (if f 0 then 1 else 0) + 2 * maskOfBits n (fun i => f (i + 1))

private theorem maskOfBits_lt (n : ℕ) (f : ℕ → Bool) : maskOfBits n f < 2 ^ n := by
  induction n generalizing f with
  | zero => simp [maskOfBits]
  | succ n ih =>
    simp only [maskOfBits, pow_succ']
    have := ih (fun i => f (i + 1))
    split_ifs <;> omega

private theorem testBit_maskOfBits (n : ℕ) (f : ℕ → Bool) {p : ℕ} (hp : p < n) :
    (maskOfBits n f).testBit p = f p := by
  induction n generalizing f p with
  | zero => omega
  | succ n ih =>
    cases p with
    | zero =>
      simp only [maskOfBits, Nat.testBit_zero]
      cases h0 : f 0 <;> simp
    | succ q =>
      simp only [maskOfBits, Nat.testBit_succ]
      have hdiv : ((if f 0 then 1 else 0) + 2 * maskOfBits n (fun i => f (i + 1))) / 2 =
          maskOfBits n (fun i => f (i + 1)) := by
        split_ifs <;> omega
      rw [hdiv]
      exact ih (fun i => f (i + 1)) (by omega)

private theorem of_mem_zipIdx {α : Type*} {l : List α} {p : α × ℕ} (h : p ∈ l.zipIdx) :
    p.1 ∈ l := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp ((List.mem_zipIdx_iff_getElem?).mp h)
  exact hget ▸ List.getElem_mem hlt

/-- The declared vertex IDs of `embedGraph r φ` are pairwise distinct. -/
theorem embedGraph_nodup_vertices {k t : ℕ} {H : SimpleGraph (Fin k)} [DecidableRel H.Adj]
    (r : LinkedRouter k t H) (φ : CNF ℕ) :
    ((embedGraph r φ).coloredVertices.map Prod.fst).Nodup := by
  let prep := prepEmbed k t (encEdgesOfFin H) r.termL r.termR r.tbl φ
  change (((buildFromUnary (prep.1, pow2Unary prep.2)).coloredVertices).map Prod.fst).Nodup
  dsimp only [buildFromUnary]
  rw [List.map_map]
  have : ((Prod.fst : ℕ × ℕ → ℕ) ∘ fun v : (ℕ × ℕ) × ℕ => (v.2, v.1.1)) = Prod.snd := rfl
  rw [this, List.nodup_iff_injective_getElem]
  intro i j hij; exact Fin.ext (by simpa using hij)

/-- The embedded graph `embedGraph r φ` has at most `k * 2^16 * 2^(12 * (φ.length / t))`
vertices. -/
theorem embedGraph_numVertices_le {k t : ℕ} {H : SimpleGraph (Fin k)} [DecidableRel H.Adj]
    (r : LinkedRouter k t H) (φ : CNF ℕ) :
    (embedGraph r φ).numVertices ≤ k * 2 ^ 16 * 2 ^ (12 * (φ.length / t)) := by
  have h1 : (embedGraph r φ).numVertices ≤ (embedGraph r φ).coloredVertices.length := by
    rw [EncColoredGraph.numVertices_eq, Cslib.Complexity.Graph.length_distinctVertices,
      EncColoredGraph.toGraph_vertices]
    exact (List.toFinset_card_le _).trans (by simp)
  have hbuild_len : ∀ (pd : PrepData) (U : ℕ),
      (buildFromUnary (pd, U)).coloredVertices.length ≤ pd.1.1 * U := by
    intro pd U
    dsimp only [buildFromUnary]
    rw [List.length_map, List.length_zipIdx, List.length_flatMap]
    have hle : ((List.range pd.1.1).map fun w =>
        (((List.range U).filter fun mask =>
          isValidMask pd.2.1.1 pd.2.1.2 pd.2.2.2 U w (pd.2.2.1.getD w []) mask).map
            fun mask => (w, mask)).length).sum ≤
        ((List.range pd.1.1).map fun _ => U).sum := by
      have hgen : ∀ (l : List ℕ) (f : ℕ → ℕ), (∀ x ∈ l, f x ≤ U) →
          (l.map f).sum ≤ (l.map fun _ => U).sum := by
        intro l f hf
        induction l with
        | nil => simp
        | cons a rest ih =>
          simp only [List.map_cons, List.sum_cons]
          have := hf a List.mem_cons_self
          have := ih fun x hx => hf x (List.mem_cons_of_mem a hx)
          omega
      refine hgen _ _ fun w _ => ?_
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    have hsum_const : ((List.range pd.1.1).map fun _ => U).sum = pd.1.1 * U := by
      simp [List.sum_replicate]
    omega
  have h2 := hbuild_len (prepEmbed k t (encEdgesOfFin H) r.termL r.termR r.tbl φ).1
    (pow2Unary (prepEmbed k t (encEdgesOfFin H) r.termL r.termR r.tbl φ).2)
  have h3 : (prepEmbed k t (encEdgesOfFin H) r.termL r.termR r.tbl φ).1.1.1 = k := by
    cases hs : is3SAT3Syntax φ
    · rw [prepEmbed_of_false hs]
    · rw [prepEmbed_of_true hs]
  have h4 : pow2Unary (prepEmbed k t (encEdgesOfFin H) r.termL r.termR r.tbl φ).2 ≤
      2 ^ 16 * 2 ^ (12 * (φ.length / t)) := by
    cases hs : is3SAT3Syntax φ
    · rw [prepEmbed_of_false hs, pow2Unary]
      have : 1 ≤ 2 ^ (12 * (φ.length / t)) := Nat.one_le_two_pow
      have : 1 ≤ 2 ^ 16 * 2 ^ (12 * (φ.length / t)) := by nlinarith
      simpa using this
    · rw [prepEmbed_of_true hs, pow2Unary]
      dsimp only
      rw [pow_add, mul_comm]
  calc (embedGraph r φ).numVertices ≤ (embedGraph r φ).coloredVertices.length := h1
    _ ≤ k * pow2Unary (prepEmbed k t (encEdgesOfFin H) r.termL r.termR r.tbl φ).2 := by
        simpa [embedGraph, h3] using h2
    _ ≤ k * (2 ^ 16 * 2 ^ (12 * (φ.length / t))) := Nat.mul_le_mul_left k h4
    _ = k * 2 ^ 16 * 2 ^ (12 * (φ.length / t)) := by ring

/-- **Exact correctness of `embedGraph`**: for every `k ≥ 1`, `t ≥ 1`, `H : SimpleGraph (Fin k)`,
`r : LinkedRouter k t H`, and `φ : CNF ℕ`,
`φ ∈ ThreeSATThree ↔ 0 < #Sub(H^{can} → embedGraph r φ)`. -/
theorem embedGraph_correct {k t : ℕ} (ht : 1 ≤ t) {H : SimpleGraph (Fin k)} [DecidableRel H.Adj]
    (r : LinkedRouter k t H) (φ : CNF ℕ) :
    φ ∈ ThreeSATThree ↔ 0 < EncColoredGraph.encColSubCount H (embedGraph r φ) := by
  classical
  rw [EncColoredGraph.encColSubCount_eq_card_hom, Nat.card_pos_iff]
  have hfin_hom : Finite {ψ : Fin k → ℕ //
      (∀ i, ψ i ∈ (embedGraph r φ).toGraph.vertices) ∧
      (∀ i, (embedGraph r φ).colorOf (ψ i) = i.1) ∧
      ∀ i j, H.Adj i j → (embedGraph r φ).toGraph.toSimpleGraph.Adj (ψ i) (ψ j)} := by
    have : Finite {v : ℕ // v ∈ (embedGraph r φ).toGraph.vertices} :=
      Finite.of_injective
        (fun x : {v : ℕ // v ∈ (embedGraph r φ).toGraph.vertices} =>
          (⟨x.1, List.mem_toFinset.mpr x.2⟩ : (embedGraph r φ).toGraph.vertices.toFinset))
        fun _ _ h => Subtype.ext
          (congrArg (Subtype.val : (embedGraph r φ).toGraph.vertices.toFinset → ℕ) h)
    refine Finite.of_injective
      (fun ψ => fun i : Fin k =>
        (⟨ψ.1 i, ψ.2.1 i⟩ : {v : ℕ // v ∈ (embedGraph r φ).toGraph.vertices}))
      fun a b h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  simp only [hfin_hom, and_true, nonempty_subtype]
  -- Case 1: invalid `3SAT-3` syntax (`is3SAT3Syntax φ = false`).
  by_cases hsyn : is3SAT3Syntax φ = true
  swap
  · have hnot3 : φ ∉ ThreeSATThree := by
      intro ⟨hw, ho, _⟩
      exact hsyn ((is3SAT3Syntax_eq_true_iff φ).mpr ⟨hw, ho⟩)
    refine ⟨fun h => absurd h hnot3, fun ⟨ψ, hψv, hψc, _⟩ => ?_⟩
    exfalso
    have hR0_lt : 0 < r.termR.length := by rw [r.lenR]; omega
    set w0 := r.termR[0]'hR0_lt
    have hw0_lt : w0 < k := r.ltR w0 (List.getElem_mem hR0_lt)
    have hmem_v : ψ ⟨w0, hw0_lt⟩ ∈ (embedGraph r φ).toGraph.vertices := hψv ⟨w0, hw0_lt⟩
    have hcol_v : (embedGraph r φ).colorOf (ψ ⟨w0, hw0_lt⟩) = w0 := hψc ⟨w0, hw0_lt⟩
    have hsf : is3SAT3Syntax φ = false := Bool.eq_false_iff.mpr hsyn
    have hG_eq : embedGraph r φ = buildFromUnary
        (((k, encEdgesOfFin H), ((r.termL, r.termR),
          (List.replicate k [], [0] :: List.replicate (t - 1) []))), 1) := by
      simp [embedGraph, prepEmbed_of_false hsf, pow2Unary]
    rw [hG_eq] at hmem_v hcol_v
    set G0 := buildFromUnary (((k, encEdgesOfFin H), ((r.termL, r.termR),
      (List.replicate k [], [0] :: List.replicate (t - 1) []))), 1)
    have hnd_fst : (G0.coloredVertices.map Prod.fst).Nodup := by
      dsimp only [G0, buildFromUnary]
      rw [List.map_map]
      have : ((Prod.fst : ℕ × ℕ → ℕ) ∘ fun v : (ℕ × ℕ) × ℕ => (v.2, v.1.1)) = Prod.snd := rfl
      rw [this, List.nodup_iff_injective_getElem]
      intro i j hij; exact Fin.ext (by simpa using hij)
    rw [EncColoredGraph.toGraph_vertices, List.mem_map] at hmem_v
    obtain ⟨⟨id0, c0⟩, hpair_mem, hid_eq⟩ := hmem_v
    dsimp only at hid_eq; subst hid_eq
    have hc0_eq : c0 = w0 :=
      (EncColoredGraph.colorOf_eq_of_nodup hnd_fst hpair_mem).symm.trans hcol_v
    subst hc0_eq
    dsimp only [G0, buildFromUnary] at hpair_mem
    rcases List.mem_map.mp hpair_mem with ⟨⟨⟨w', mask'⟩, idx'⟩, hzip_mem, hpeq⟩
    have hw'_eq : w' = w0 := congrArg Prod.snd hpeq
    subst hw'_eq
    have hraw_mem : (w0, mask') ∈ (List.range k).flatMap fun w =>
        ((List.range 1).filter fun mask =>
          isValidMask r.termL r.termR ([0] :: List.replicate (t - 1) []) 1 w
            ((List.replicate k []).getD w []) mask).map fun mask => (w, mask) :=
      of_mem_zipIdx hzip_mem
    rcases List.mem_flatMap.mp hraw_mem with ⟨w1, _, hmap_m⟩
    rcases List.mem_map.mp hmap_m with ⟨mask1, hfilt_m, hmpeq⟩
    have hw1 : w1 = w0 := congrArg Prod.fst hmpeq
    subst hw1
    have hval1 := (List.mem_filter.mp hfilt_m).2
    have hidx0 : r.termR.idxOf? w0 = some 0 := by
      rw [List.idxOf?_eq_some_iff]
      exact ⟨hR0_lt, rfl, fun j hj => by omega⟩
    have hact0 : (List.replicate k ([] : List OccRec)).getD w0 [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hw0_lt]),
        Option.getD_some, List.getElem_replicate]
    rw [hact0] at hval1
    simp [isValidMask, hidx0] at hval1
  -- Case 2: valid `3SAT-3` syntax (`is3SAT3Syntax φ = true`).
  obtain ⟨hw, ho⟩ := (is3SAT3Syntax_eq_true_iff φ).mp hsyn
  set occs := extractOccs φ
  set colored := greedyColor t occs
  set routed := routeOccs t r.tbl colored
  set activeByVertex := (List.range k).map fun w =>
    (routed.filter fun rp => decide (w ∈ rp.2)).map Prod.fst
  set clausesByBucket := (List.range t).map fun j =>
    (List.range φ.length).filter fun cIdx => decide (cIdx % t = j)
  set D := 12 * (φ.length / t) + 16
  set U := 2 ^ D
  set pd : PrepData :=
    ((k, encEdgesOfFin H), ((r.termL, r.termR), (activeByVertex, clausesByBucket)))
  have hG_eq : embedGraph r φ = buildFromUnary (pd, U) := by
    simp [embedGraph, prepEmbed_of_true hsyn, pow2Unary, pd, activeByVertex, clausesByBucket,
      routed, colored, occs, D, U]
  rw [hG_eq]
  obtain ⟨_, hocc_spec, hocc_nd_id, hocc_iff, hocc_back⟩ := extractOccs_spec φ
  obtain ⟨hcol_map, _, hcol_match⟩ := greedyColor_invariants t occs
  have hcol_bound := greedyColor_bound ht hsyn
  have hoccs_nodup : occs.Nodup := List.Nodup.of_map (fun e : OccRec => e.1.1) hocc_nd_id
  have hcol_nd_fst : (colored.map Prod.fst).Nodup := by
    rw [hcol_map]; exact List.nodup_reverse.mpr hoccs_nodup
  have hcol_nodup : colored.Nodup := List.Nodup.of_map Prod.fst hcol_nd_fst
  -- Factor `routeOccs` via `pairsOf`, `permOf`, `pathsOf`, `pathOf`.
  let pairsOf (c : ℕ) : List (ℕ × ℕ) :=
    (colored.filter fun ec' => decide (ec'.2 = c)).map fun ec' => (ec'.1.1.2 % t, ec'.1.2.1 % t)
  let permOf (c : ℕ) : List ℕ := completePerm t (pairsOf c)
  let pathsOf (c : ℕ) : List (List ℕ) :=
    ((r.tbl.find? fun tp => decide (tp.1 = permOf c)).map Prod.snd).getD []
  let pathOf (ec : OccRec × ℕ) : List ℕ := (pathsOf ec.2).getD (ec.1.1.2 % t) []
  have hrouted_eq : routed = colored.map fun ec => (ec.1, pathOf ec) :=
    routeOccs_eq_map t r.tbl colored
  -- Verify `pathsOf c` properties for every color `c`.
  have hpathsOf_spec (c : ℕ) :
      (permOf c).Perm (List.range t) ∧
      (∀ ec ∈ colored, ec.2 = c →
        (permOf c)[ec.1.1.2 % t]'(by rw [completePerm_length]; exact Nat.mod_lt _ (by omega)) =
          ec.1.2.1 % t) ∧
      ∃ hplen : (pathsOf c).length = t,
        (∀ i (hi : i < t),
          let P := (pathsOf c)[i]'(by omega)
          P.Nodup ∧ (∀ v ∈ P, v < k) ∧
          P.head? = some (r.termL[i]'(by rw [r.lenL]; exact hi)) ∧
          (∀ rIdx, (permOf c)[i]'(by rw [completePerm_length]; exact hi) = rIdx →
            ∃ hr_lt : rIdx < t, P.getLast? = some (r.termR[rIdx]'(by rw [r.lenR]; exact hr_lt))) ∧
          ∀ j (hj : j + 1 < P.length),
          ∃ (h1 : P[j]'(by omega) < k) (h2 : P[j + 1]'hj < k),
            H.Adj ⟨P[j]'(by omega), h1⟩ ⟨P[j + 1]'hj, h2⟩) ∧
      ∀ i j (hi : i < t) (hj : j < t), i ≠ j →
        ((pathsOf c)[i]'(by omega)).Disjoint ((pathsOf c)[j]'(by omega)) := by
    have hpairs_lt : ∀ p ∈ pairsOf c, p.1 < t ∧ p.2 < t := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨_, _, rfl⟩
      exact ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩
    have hpairs_ndL : ((pairsOf c).map Prod.fst).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i j hEq
      set fl := colored.filter fun ec' => decide (ec'.2 = c)
      have hi : i.1 < fl.length := by simpa [pairsOf, fl] using i.2
      have hj : j.1 < fl.length := by simpa [pairsOf, fl] using j.2
      have hfl_nd : fl.Nodup := hcol_nodup.filter _
      have hi_mem := List.mem_filter.mp (List.getElem_mem hi)
      have hj_mem := List.mem_filter.mp (List.getElem_mem hj)
      by_contra hne
      have hne_el : fl[i.1]'hi ≠ fl[j.1]'hj :=
        fun h => hne (Fin.ext ((List.Nodup.getElem_inj_iff hfl_nd).mp h))
      have hcol_eq : (fl[i.1]'hi).2 = (fl[j.1]'hj).2 :=
        (decide_eq_true_eq.mp hi_mem.2).trans (decide_eq_true_eq.mp hj_mem.2).symm
      have hdis := (hcol_match _ hi_mem.1 _ hj_mem.1 hne_el hcol_eq).1
      simp only [pairsOf, List.map_map, Function.comp_apply, List.getElem_map] at hEq
      exact hdis hEq
    have hpairs_ndR : ((pairsOf c).map Prod.snd).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i j hEq
      set fl := colored.filter fun ec' => decide (ec'.2 = c)
      have hi : i.1 < fl.length := by simpa [pairsOf, fl] using i.2
      have hj : j.1 < fl.length := by simpa [pairsOf, fl] using j.2
      have hfl_nd : fl.Nodup := hcol_nodup.filter _
      have hi_mem := List.mem_filter.mp (List.getElem_mem hi)
      have hj_mem := List.mem_filter.mp (List.getElem_mem hj)
      by_contra hne
      have hne_el : fl[i.1]'hi ≠ fl[j.1]'hj :=
        fun h => hne (Fin.ext ((List.Nodup.getElem_inj_iff hfl_nd).mp h))
      have hcol_eq : (fl[i.1]'hi).2 = (fl[j.1]'hj).2 :=
        (decide_eq_true_eq.mp hi_mem.2).trans (decide_eq_true_eq.mp hj_mem.2).symm
      have hdis := (hcol_match _ hi_mem.1 _ hj_mem.1 hne_el hcol_eq).2
      simp only [pairsOf, List.map_map, Function.comp_apply, List.getElem_map] at hEq
      exact hdis hEq
    obtain ⟨hperm, hext⟩ := completePerm_spec t (pairsOf c) hpairs_lt hpairs_ndL hpairs_ndR
    obtain ⟨paths, hfind, hplen, hpok, hpdisj⟩ := r.tbl_sound (permOf c) hperm
    have hpeq : pathsOf c = paths := by simp [pathsOf, hfind]
    refine ⟨hperm, ?_, by rw [hpeq]; exact hplen, ?_, ?_⟩
    · intro ec hec hcc
      have hmem : (ec.1.1.2 % t, ec.1.2.1 % t) ∈ pairsOf c :=
        List.mem_map.mpr ⟨ec, List.mem_filter.mpr ⟨hec, decide_eq_true hcc⟩, rfl⟩
      exact hext _ hmem
    · intro i hi
      simpa only [hpeq] using hpok i hi
    · intro i j hi hj hij
      simpa only [hpeq] using hpdisj i j hi hj hij
  -- Active occurrence list at each `w < k`.
  have hact_eq (w : ℕ) (hw_lt : w < k) :
      activeByVertex.getD w [] =
        (colored.filter fun ec => decide (w ∈ pathOf ec)).map Prod.fst := by
    dsimp only [activeByVertex]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hw_lt]), Option.getD_some,
      List.getElem_map, List.getElem_range, hrouted_eq, List.filter_map, List.map_map]
    rfl
  have hact_len (w : ℕ) (hw_lt : w < k) : (activeByVertex.getD w []).length ≤ D := by
    rw [hact_eq w hw_lt, List.length_map]
    set F := colored.filter fun ec => decide (w ∈ pathOf ec)
    have hF_nd : F.Nodup := hcol_nodup.filter _
    have hF_col_nd : (F.map Prod.snd).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i j hEq
      have hi : i.1 < F.length := by simpa using i.2
      have hj : j.1 < F.length := by simpa using j.2
      have h1 := List.mem_filter.mp (List.getElem_mem hi)
      have h2 := List.mem_filter.mp (List.getElem_mem hj)
      have hcol_eq : (F[i.1]'hi).2 = (F[j.1]'hj).2 := by simpa using hEq
      by_contra hne
      have hne_el : F[i.1]'hi ≠ F[j.1]'hj :=
        fun h => hne (Fin.ext ((List.Nodup.getElem_inj_iff hF_nd).mp h))
      have hneL := (hcol_match _ h1.1 _ h2.1 hne_el hcol_eq).1
      obtain ⟨_, _, hplen, _, hpdisj⟩ := hpathsOf_spec (F[i.1]'hi).2
      have hi_mod : (F[i.1]'hi).1.1.2 % t < t := Nat.mod_lt _ (by omega)
      have hj_mod : (F[j.1]'hj).1.1.2 % t < t := Nat.mod_lt _ (by omega)
      have hdis := hpdisj _ _ hi_mod hj_mod hneL
      have hw1 : w ∈ (pathsOf (F[i.1]'hi).2)[(F[i.1]'hi).1.1.2 % t]'(by omega) := by
        have h := decide_eq_true_eq.mp h1.2
        dsimp only [pathOf] at h
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h
        exact h
      have hw2 : w ∈ (pathsOf (F[i.1]'hi).2)[(F[j.1]'hj).1.1.2 % t]'(by omega) := by
        have h := decide_eq_true_eq.mp h2.2
        dsimp only [pathOf] at h
        rw [← hcol_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
          Option.getD_some] at h
        exact h
      exact List.disjoint_left.mp hdis hw1 hw2
    have hsub : (F.map Prod.snd).toFinset ⊆ Finset.range D := by
      intro c hc
      rcases List.mem_map.mp (List.mem_toFinset.mp hc) with ⟨ec, hec, rfl⟩
      exact Finset.mem_range.mpr (hcol_bound ec (List.mem_filter.mp hec).1)
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hF_col_nd, List.length_map, Finset.card_range] at hcard
    exact hcard
  have hpow2Cap_eq (w : ℕ) (hw_lt : w < k) :
      pow2Cap U (activeByVertex.getD w []).length = 2 ^ (activeByVertex.getD w []).length := by
    rw [pow2Cap_eq]
    exact min_eq_left (Nat.pow_le_pow_right (by decide) (hact_len w hw_lt))
  -- Common `buildFromUnary` vertex structure.
  let rawVerts : List (ℕ × ℕ) := (List.range k).flatMap fun w =>
    let act := activeByVertex.getD w []
    ((List.range U).filter fun mask =>
      isValidMask r.termL r.termR clausesByBucket U w act mask).map fun mask => (w, mask)
  let verts : List ((ℕ × ℕ) × ℕ) := rawVerts.zipIdx
  have hnd_fst : ((buildFromUnary (pd, U)).coloredVertices.map Prod.fst).Nodup := by
    dsimp only [buildFromUnary, pd]
    rw [List.map_map]
    have : ((Prod.fst : ℕ × ℕ → ℕ) ∘ fun v : (ℕ × ℕ) × ℕ => (v.2, v.1.1)) = Prod.snd := rfl
    rw [this, List.nodup_iff_injective_getElem]
    intro i j hij; exact Fin.ext (by simpa using hij)
  have hraw_mem_iff (w mask : ℕ) :
      (w, mask) ∈ rawVerts ↔ w < k ∧ mask < U ∧
        isValidMask r.termL r.termR clausesByBucket U w (activeByVertex.getD w []) mask = true := by
    simp only [rawVerts, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
      Prod.mk.injEq]
    constructor
    · rintro ⟨w', hw', mask', ⟨hm', hval⟩, rfl, rfl⟩
      exact ⟨hw', hm', hval⟩
    · rintro ⟨hw', hm', hval⟩
      exact ⟨w, hw', mask, ⟨hm', hval⟩, rfl, rfl⟩
  have htermR_nodup : r.termR.Nodup := (List.nodup_append.mp r.nodup_terms).2.1
  have htermR_idxOf (j : ℕ) (hj : j < t) :
      r.termR.idxOf? (r.termR[j]'(by rw [r.lenR]; exact hj)) = some j := by
    rw [List.idxOf?_eq_some_iff]
    refine ⟨by rw [r.lenR]; exact hj, rfl, fun i hi => ?_⟩
    intro heq
    have := (List.Nodup.getElem_inj_iff htermR_nodup).mp heq
    omega
  have hclauses_getD (j : ℕ) (hj : j < t) :
      clausesByBucket.getD j [] =
        (List.range φ.length).filter fun cIdx => decide (cIdx % t = j) := by
    dsimp only [clausesByBucket]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hj]), Option.getD_some,
      List.getElem_map, List.getElem_range]
  -- Also note: every occurrence in `activeByVertex.getD w []` belongs to `occs`.
  have hact_mem_occs (w : ℕ) (hw_lt : w < k) (e : OccRec)
      (he : e ∈ activeByVertex.getD w []) : e ∈ occs := by
    rw [hact_eq w hw_lt] at he
    rcases List.mem_map.mp he with ⟨ec, hec, rfl⟩
    have h1 : ec.1 ∈ occs.reverse :=
      hcol_map ▸ List.mem_map.mpr ⟨ec, (List.mem_filter.mp hec).1, rfl⟩
    exact List.mem_reverse.mp h1
  -- Split into `(→)` and `(←)`.
  constructor
  · -- Direction `(→)`: a satisfying assignment `σ` yields a colorful `H`-subgraph `ψ`.
    rintro ⟨_, _, σ, hσ⟩
    let maskW (w : ℕ) : ℕ :=
      let act := activeByVertex.getD w []
      maskOfBits act.length fun p =>
        match act[p]? with
        | some e => σ (φ.distinctVars.getD e.1.2 0)
        | none => false
    have hmask_bit (w : ℕ) (ep : OccRec × ℕ) (hep : ep ∈ (activeByVertex.getD w []).zipIdx) :
        (maskW w).testBit ep.2 = σ (φ.distinctVars.getD ep.1.1.2 0) := by
      have hget := (List.mem_zipIdx_iff_getElem?).mp hep
      obtain ⟨hp, he⟩ := List.getElem?_eq_some_iff.mp hget
      dsimp only [maskW]
      rw [testBit_maskOfBits _ _ hp, hget]
    have hmask_valid (w : ℕ) (hw_lt : w < k) :
        maskW w < U ∧
        isValidMask r.termL r.termR clausesByBucket U w (activeByVertex.getD w []) (maskW w) =
          true := by
      have hlt_pow : maskW w < 2 ^ (activeByVertex.getD w []).length := maskOfBits_lt _ _
      have hlt_U : maskW w < U :=
        hlt_pow.trans_le (Nat.pow_le_pow_right (by decide) (hact_len w hw_lt))
      refine ⟨hlt_U, ?_⟩
      simp only [isValidMask, hpow2Cap_eq w hw_lt, Bool.and_eq_true, decide_eq_true_eq,
        Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true, beq_iff_eq]
      refine ⟨⟨hlt_pow, ?_⟩, ?_⟩
      · right
        intro ep₁ h1 ep₂ h2
        by_cases heq : ep₁.1.1.2 = ep₂.1.1.2
        · right
          rw [hmask_bit w ep₁ h1, hmask_bit w ep₂ h2, heq]
        · exact Or.inl heq
      · cases hidx : r.termR.idxOf? w with
        | none => rfl
        | some j =>
          have hj_lt : j < t := by
            have := (List.idxOf?_eq_some_iff.mp hidx).1
            rw [r.lenR] at this; exact this
          have hw_eq : r.termR[j]'(by rw [r.lenR]; exact hj_lt) = w :=
            (List.idxOf?_eq_some_iff.mp hidx).2.1
          dsimp only
          rw [hclauses_getD j hj_lt]
          simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
            beq_iff_eq]
          intro cIdx hcIdx
          have hc_lt : cIdx < φ.length := List.mem_range.mp (List.mem_filter.mp hcIdx).1
          have hc_mod : cIdx % t = j := decide_eq_true_eq.mp (List.mem_filter.mp hcIdx).2
          have hcl_sat : (φ[cIdx]'hc_lt).eval σ = true :=
            (CNF.eval_eq_true_iff σ φ).mp hσ (φ[cIdx]'hc_lt) (List.getElem_mem hc_lt)
          obtain ⟨lit, hlit_mem, hlit_eq⟩ := (Clause.eval_eq_true_iff σ (φ[cIdx]'hc_lt)).mp hcl_sat
          obtain ⟨e, he_occs, he_v, he_c, he_p⟩ := (hocc_iff cIdx hc_lt lit).mp hlit_mem
          have he_col : ∃ ec ∈ colored, ec.1 = e := by
            have hmem : e ∈ colored.map Prod.fst := by
              rw [hcol_map]; exact List.mem_reverse.mpr he_occs
            exact List.mem_map.mp hmem
          obtain ⟨ec, hec_mem, rfl⟩ := he_col
          -- Show `w ∈ pathOf ec` since `pathOf ec` ends at `r.termR[ec.1.2.1 % t] = r.termR[j] =
          -- w`.
          obtain ⟨_, hperm_val, hplen, hpok, _⟩ := hpathsOf_spec ec.2
          have hi_mod : ec.1.1.2 % t < t := Nat.mod_lt _ (by omega)
          have hlast := (hpok (ec.1.1.2 % t) hi_mod).2.2.2.1 (ec.1.2.1 % t)
            (hperm_val ec hec_mem rfl)
          obtain ⟨_, hlast_eq⟩ := hlast
          have hw_in_path : w ∈ pathOf ec := by
            have hpeq : pathOf ec = (pathsOf ec.2)[ec.1.1.2 % t]'(by omega) := by
              simp [pathOf, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by omega : ec.1.1.2 % t < (pathsOf ec.2).length)]
            rw [hpeq]
            have hlast_w : ((pathsOf ec.2)[ec.1.1.2 % t]'(by omega)).getLast? = some w := by
              simpa [he_c, hc_mod, hw_eq] using hlast_eq
            exact List.mem_of_getLast? hlast_w
          have he_act : ec.1 ∈ activeByVertex.getD w [] := by
            rw [hact_eq w hw_lt]
            exact List.mem_map.mpr ⟨ec, List.mem_filter.mpr ⟨hec_mem, decide_eq_true hw_in_path⟩,
              rfl⟩
          obtain ⟨p, hp, hget_e⟩ := List.getElem_of_mem he_act
          have hep_mem : (ec.1, p) ∈ (activeByVertex.getD w []).zipIdx :=
            (List.mem_zipIdx_iff_getElem?).mpr
              (by rw [List.getElem?_eq_getElem hp, hget_e])
          refine ⟨(ec.1, p), hep_mem, he_c, ?_⟩
          rw [hmask_bit w (ec.1, p) hep_mem]
          have hlit_var : lit.1 ∈ φ.distinctVars := by
            rw [← List.mem_toFinset, CNF.distinctVars_toFinset, List.mem_toFinset]
            exact List.mem_map.mpr ⟨lit, List.mem_flatten.mpr
              ⟨φ[cIdx]'hc_lt, List.getElem_mem hc_lt, hlit_mem⟩, rfl⟩
          have hv_lt : φ.distinctVars.idxOf lit.1 < φ.distinctVars.length :=
            List.idxOf_lt_length_of_mem hlit_var
          rw [he_v, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv_lt, Option.getD_some,
            List.getElem_idxOf, hlit_eq, he_p]
    have hraw_w (w : Fin k) : (w.1, maskW w.1) ∈ rawVerts :=
      (hraw_mem_iff w.1 (maskW w.1)).mpr ⟨w.2, (hmask_valid w.1 w.2).1, (hmask_valid w.1 w.2).2⟩
    choose idx hidx_lt hidx_get using fun w : Fin k => List.getElem_of_mem (hraw_w w)
    have hmem_verts (w : Fin k) : ((w.1, maskW w.1), idx w) ∈ verts :=
      (List.mem_zipIdx_iff_getElem?).mpr (by rw [List.getElem?_eq_getElem (hidx_lt w), hidx_get w])
    refine ⟨idx, ?_, ?_, ?_⟩
    · intro w
      rw [EncColoredGraph.toGraph_vertices]
      exact List.mem_map.mpr
        ⟨(idx w, w.1), List.mem_map.mpr ⟨((w.1, maskW w.1), idx w), hmem_verts w, rfl⟩, rfl⟩
    · intro w
      have hpair : (idx w, w.1) ∈ (buildFromUnary (pd, U)).coloredVertices :=
        List.mem_map.mpr ⟨((w.1, maskW w.1), idx w), hmem_verts w, rfl⟩
      exact EncColoredGraph.colorOf_eq_of_nodup hnd_fst hpair
    · intro u v huv
      have hne_uv : u ≠ v := H.ne_of_adj huv
      have hne_idx : idx u ≠ idx v := by
        intro heq
        have h1 : (some (u.1, maskW u.1) : Option (ℕ × ℕ)) = some (v.1, maskW v.1) := by
          rw [← hidx_get u, ← List.getElem?_eq_getElem (hidx_lt u), heq,
            List.getElem?_eq_getElem (hidx_lt v), hidx_get v]
        exact hne_uv (Fin.ext (congrArg Prod.fst (Option.some.inj h1)))
      have hcons (a b : Fin k) :
          masksConsistent (activeByVertex.getD a.1 []) (activeByVertex.getD b.1 [])
            (maskW a.1) (maskW b.1) = true := by
        simp only [masksConsistent, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
          beq_iff_eq]
        intro ep₁ h1 ep₂ h2
        by_cases heId : ep₁.1.1.1 = ep₂.1.1.1
        · right
          rw [hmask_bit a.1 ep₁ h1, hmask_bit b.1 ep₂ h2]
          have hm1 : ep₁.1 ∈ occs := hact_mem_occs a.1 a.2 ep₁.1 (of_mem_zipIdx h1)
          have hm2 : ep₂.1 ∈ occs := hact_mem_occs b.1 b.2 ep₂.1 (of_mem_zipIdx h2)
          obtain ⟨i1, hi1, hg1⟩ := List.getElem_of_mem hm1
          obtain ⟨i2, hi2, hg2⟩ := List.getElem_of_mem hm2
          have hfst : (occs.map fun e => e.1.1)[i1]'(by simpa using hi1) =
              (occs.map fun e => e.1.1)[i2]'(by simpa using hi2) := by
            simp only [List.getElem_map, hg1, hg2]; exact heId
          have hi12 : i1 = i2 := (List.Nodup.getElem_inj_iff hocc_nd_id).mp hfst
          subst hi12
          have heq_e : ep₁.1 = ep₂.1 := hg1.symm.trans hg2
          rw [heq_e]
        · exact Or.inl heId
      have hmem_e (a b : Fin k) (hab : H.Adj a b) (hlt_idx : idx a < idx b) :
          (idx a, idx b) ∈ (buildFromUnary (pd, U)).edges := by
        dsimp only [buildFromUnary, pd]
        refine List.mem_flatMap.mpr ⟨((a.1, maskW a.1), idx a), hmem_verts a,
          List.mem_map.mpr ⟨((b.1, maskW b.1), idx b), List.mem_filter.mpr ⟨hmem_verts b, ?_⟩, rfl⟩⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hlt_idx, (memEdgeList_encEdgesOfFin_iff H a b).mpr hab⟩, hcons a b⟩
      rw [Cslib.Complexity.Graph.toSimpleGraph_adj, EncColoredGraph.toGraph_edges]
      refine ⟨hne_idx, ?_⟩
      rcases lt_or_gt_of_ne hne_idx with hlt | hgt
      · exact Or.inl (hmem_e u v huv hlt)
      · exact Or.inr (hmem_e v u huv.symm hgt)
  · -- Direction `(←)`: a colorful `H`-subgraph `ψ` yields a satisfying assignment `σ`.
    rintro ⟨ψ, hψv, hψc, hψadj⟩
    -- Extract the unique valid mask `maskW w` represented by `ψ w` for each `w : Fin k`.
    have hψ_extract (w : Fin k) :
        ∃ mask : ℕ, (w.1, mask) = rawVerts[ψ w]'(by
          have hv := hψv w
          rw [EncColoredGraph.toGraph_vertices] at hv
          dsimp only [buildFromUnary, pd] at hv
          rcases List.mem_map.mp hv with ⟨⟨id0, c0⟩, hpair, hid⟩
          dsimp only at hid; subst hid
          rcases List.mem_map.mp hpair with ⟨⟨rv, idx⟩, hzip, hpeq⟩
          have hid' : idx = ψ w := congrArg Prod.fst hpeq
          subst hid'
          have hget := (List.mem_zipIdx_iff_getElem?).mp hzip
          exact (List.getElem?_eq_some_iff.mp hget).1) ∧
        mask < U ∧
        isValidMask r.termL r.termR clausesByBucket U w.1 (activeByVertex.getD w.1 []) mask =
          true := by
      have hv := hψv w
      rw [EncColoredGraph.toGraph_vertices] at hv
      rcases List.mem_map.mp hv with ⟨⟨id0, c0⟩, hpair, hid⟩
      dsimp only at hid; subst hid
      have hc0 : c0 = w.1 := (EncColoredGraph.colorOf_eq_of_nodup hnd_fst hpair).symm.trans (hψc w)
      subst hc0
      dsimp only [buildFromUnary, pd] at hpair
      rcases List.mem_map.mp hpair with ⟨⟨⟨w', mask⟩, idx⟩, hzip, hpeq⟩
      have hidx_eq : idx = ψ w := congrArg Prod.fst hpeq
      have hw'_eq : w' = w.1 := congrArg Prod.snd hpeq
      subst hidx_eq; subst hw'_eq
      have hget := (List.mem_zipIdx_iff_getElem?).mp hzip
      obtain ⟨hlt, hget_eq⟩ := List.getElem?_eq_some_iff.mp hget
      change rawVerts[ψ w]'hlt = (w.1, mask) at hget_eq
      have hmem_raw : (w.1, mask) ∈ rawVerts := hget_eq ▸ List.getElem_mem hlt
      obtain ⟨_, hmU, hval⟩ := (hraw_mem_iff w.1 mask).mp hmem_raw
      exact ⟨mask, hget_eq.symm, hmU, hval⟩
    choose maskW hmask_get _ hmask_valid using hψ_extract
    have hψ_lt (w : Fin k) : ψ w < rawVerts.length := by
      have hv := hψv w
      rw [EncColoredGraph.toGraph_vertices] at hv
      dsimp only [buildFromUnary, pd] at hv
      rcases List.mem_map.mp hv with ⟨⟨id0, c0⟩, hpair, hid⟩
      dsimp only at hid; subst hid
      rcases List.mem_map.mp hpair with ⟨⟨rv, idx⟩, hzip, hpeq⟩
      have hid' : idx = ψ w := congrArg Prod.fst hpeq
      subst hid'
      have hget := (List.mem_zipIdx_iff_getElem?).mp hzip
      exact (List.getElem?_eq_some_iff.mp hget).1
    -- Any `H`-edge `(u, v)` enforces `masksConsistent` between `maskW u` and `maskW v`.
    have hadj_cons (u v : Fin k) (huv : H.Adj u v) :
        masksConsistent (activeByVertex.getD u.1 []) (activeByVertex.getD v.1 [])
          (maskW u) (maskW v) = true := by
      have hadj := (Cslib.Complexity.Graph.toSimpleGraph_adj).mp (hψadj u v huv)
      rw [EncColoredGraph.toGraph_edges] at hadj
      have hfrom_edge : ∀ a b : Fin k, (ψ a, ψ b) ∈ (buildFromUnary (pd, U)).edges →
          masksConsistent (activeByVertex.getD a.1 []) (activeByVertex.getD b.1 [])
            (maskW a) (maskW b) = true := by
        intro a b hab
        dsimp only [buildFromUnary, pd] at hab
        rcases List.mem_flatMap.mp hab with ⟨⟨⟨wa, ma⟩, ia⟩, hva, hmap⟩
        rcases List.mem_map.mp hmap with ⟨⟨⟨wb, mb⟩, ib⟩, hfb, hpeq⟩
        have hia : ia = ψ a := congrArg Prod.fst hpeq
        have hib : ib = ψ b := congrArg Prod.snd hpeq
        subst hia; subst hib
        have hvb := (List.mem_filter.mp hfb).1
        have hcond := (List.mem_filter.mp hfb).2
        simp only [Bool.and_eq_true] at hcond
        have ha_eq : (wa, ma) = (a.1, maskW a) := by
          have hg := (List.mem_zipIdx_iff_getElem?).mp hva
          have h1 := (List.getElem?_eq_some_iff.mp hg).2
          exact h1.symm.trans (hmask_get a).symm
        have hb_eq : (wb, mb) = (b.1, maskW b) := by
          have hg := (List.mem_zipIdx_iff_getElem?).mp hvb
          have h1 := (List.getElem?_eq_some_iff.mp hg).2
          exact h1.symm.trans (hmask_get b).symm
        cases ha_eq; cases hb_eq
        exact hcond.2
      rcases hadj.2 with h1 | h2
      · exact hfrom_edge u v h1
      · exact masksConsistent_symm _ _ _ _ (hfrom_edge v u h2)
    -- Path propagation: along `pathOf ec`, the bit of `ec.1` is constant!
    have hpath_const (ec : OccRec × ℕ) (hec : ec ∈ colored) :
        let P := pathOf ec
        ∀ j (hj : j < P.length) (h0 : 0 < P.length)
          (hu0 : P[0]'h0 < k) (huj : P[j]'hj < k)
          (p0 pj : ℕ),
          (ec.1, p0) ∈ (activeByVertex.getD (P[0]'h0) []).zipIdx →
          (ec.1, pj) ∈ (activeByVertex.getD (P[j]'hj) []).zipIdx →
          (maskW ⟨P[j]'hj, huj⟩).testBit pj = (maskW ⟨P[0]'h0, hu0⟩).testBit p0 := by
      intro P j
      induction j with
      | zero =>
        intro hj h0 hu0 huj p0 pj hp0 hpj
        -- At the same vertex, `ec.1` appears at a unique position (no duplicate `eId`s!).
        have hget0 := (List.mem_zipIdx_iff_getElem?).mp hp0
        have hgetj := (List.mem_zipIdx_iff_getElem?).mp hpj
        obtain ⟨hp0_lt, he0⟩ := List.getElem?_eq_some_iff.mp hget0
        obtain ⟨hpj_lt, hej⟩ := List.getElem?_eq_some_iff.mp hgetj
        have hact_nd : (activeByVertex.getD (P[0]'h0) []).Nodup := by
          rw [hact_eq _ hu0]
          exact hcol_nd_fst.sublist (List.Sublist.map Prod.fst List.filter_sublist)
        have hp_eq : pj = p0 :=
          (List.Nodup.getElem_inj_iff hact_nd).mp (hej.trans he0.symm)
        rw [hp_eq]
      | succ j ih =>
        intro hj h0 hu0 huj p0 pj hp0 hpj
        have hj_prev : j < P.length := by omega
        obtain ⟨_, _, hplen, hpok, _⟩ := hpathsOf_spec ec.2
        have hi_mod : ec.1.1.2 % t < t := Nat.mod_lt _ (by omega)
        have hP_eq : P = (pathsOf ec.2)[ec.1.1.2 % t]'(by omega) := by
          simp [P, pathOf, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : ec.1.1.2 % t < (pathsOf ec.2).length)]
        have hstep_adj : ∃ (h1 : P[j]'hj_prev < k) (h2 : P[j + 1]'hj < k),
            H.Adj ⟨P[j]'hj_prev, h1⟩ ⟨P[j + 1]'hj, h2⟩ := by
          have := (hpok (ec.1.1.2 % t) hi_mod).2.2.2.2 j (by simpa [hP_eq] using hj)
          simpa [hP_eq] using this
        obtain ⟨hprev_lt, _, hadj_step⟩ := hstep_adj
        have hprev_in : P[j]'hj_prev ∈ pathOf ec := List.getElem_mem hj_prev
        have he_prev : ec.1 ∈ activeByVertex.getD (P[j]'hj_prev) [] := by
          rw [hact_eq _ hprev_lt]
          exact List.mem_map.mpr ⟨ec, List.mem_filter.mpr ⟨hec, decide_eq_true hprev_in⟩, rfl⟩
        obtain ⟨pPrev, hpPrev_lt, hpPrev_get⟩ := List.getElem_of_mem he_prev
        have hpPrev_zip : (ec.1, pPrev) ∈ (activeByVertex.getD (P[j]'hj_prev) []).zipIdx :=
          (List.mem_zipIdx_iff_getElem?).mpr
            (by rw [List.getElem?_eq_getElem hpPrev_lt, hpPrev_get])
        have hcons := hadj_cons ⟨P[j]'hj_prev, hprev_lt⟩ ⟨P[j + 1]'hj, huj⟩ hadj_step
        simp only [masksConsistent, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
          beq_iff_eq] at hcons
        have hbit_step : (maskW ⟨P[j]'hj_prev, hprev_lt⟩).testBit pPrev =
            (maskW ⟨P[j + 1]'hj, huj⟩).testBit pj := by
          rcases hcons (ec.1, pPrev) hpPrev_zip (ec.1, pj) hpj with hne | heq
          · exact absurd rfl hne
          · exact heq
        exact hbit_step.symm.trans (ih hj_prev h0 hu0 hprev_lt p0 pPrev hp0 hpPrev_zip)
    -- Define the truth assignment `σ : ℕ → Bool` by reading each variable's bit at its left
    -- terminal.
    let σ (v : ℕ) : Bool :=
      let vIdx := φ.distinctVars.idxOf v
      let wL := r.termL[vIdx % t]'(by rw [r.lenL]; exact Nat.mod_lt _ (by omega))
      let hwL : wL < k := r.ltL wL (List.getElem_mem _)
      match (activeByVertex.getD wL []).zipIdx.find? fun ep => decide (ep.1.1.2 = vIdx) with
      | some ep => (maskW ⟨wL, hwL⟩).testBit ep.2
      | none => false
    -- For every `ec ∈ colored`, `σ (φ.distinctVars[ec.1.1.2])` equals its bit at its left terminal.
    have hσ_eq_left (ec : OccRec × ℕ) (hec : ec ∈ colored)
        (hv_lt : ec.1.1.2 < φ.distinctVars.length) :
        let wL := r.termL[ec.1.1.2 % t]'(by rw [r.lenL]; exact Nat.mod_lt _ (by omega))
        ∀ (hwL : wL < k) (pL : ℕ),
          (ec.1, pL) ∈ (activeByVertex.getD wL []).zipIdx →
          σ (φ.distinctVars[ec.1.1.2]'hv_lt) = (maskW ⟨wL, hwL⟩).testBit pL := by
      intro wL hwL pL hpL
      have hidx_eq : φ.distinctVars.idxOf (φ.distinctVars[ec.1.1.2]'hv_lt) = ec.1.1.2 :=
        List.Nodup.idxOf_getElem (CNF.nodup_distinctVars φ) ec.1.1.2 hv_lt
      dsimp only [σ]
      simp only [hidx_eq]
      cases hf : (activeByVertex.getD wL []).zipIdx.find?
          (fun ep => decide (ep.1.1.2 = ec.1.1.2)) with
      | none =>
        have := List.find?_eq_none.mp hf (ec.1, pL) hpL
        simp at this
      | some ep =>
        have hep_mem := List.mem_of_find?_eq_some hf
        have hep_v : ep.1.1.2 = ec.1.1.2 := by simpa using List.find?_some hf
        have hval := hmask_valid ⟨wL, hwL⟩
        simp only [isValidMask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hval
        have hwL_mem : wL ∈ r.termL := List.getElem_mem _
        rcases hval.1.2 with hnot | hall
        · exact absurd hwL_mem hnot
        · rcases hall ep hep_mem (ec.1, pL) hpL with hne | heq
          · exact absurd hep_v hne
          · exact heq
    -- Verify that `φ.eval σ = true`, hence `φ ∈ ThreeSATThree`.
    refine ⟨hw, ho, σ, ?_⟩
    rw [CNF.eval_eq_true_iff]
    intro c hc_mem
    obtain ⟨cIdx, hc_lt, rfl⟩ := List.getElem_of_mem hc_mem
    set j := cIdx % t
    have hj_lt : j < t := Nat.mod_lt _ (by omega)
    set wR := r.termR[j]'(by rw [r.lenR]; exact hj_lt)
    have hwR_lt : wR < k := r.ltR wR (List.getElem_mem _)
    have hvalR := hmask_valid ⟨wR, hwR_lt⟩
    have hidxR : r.termR.idxOf? wR = some j := htermR_idxOf j hj_lt
    simp only [isValidMask, hidxR, hclauses_getD j hj_lt, Bool.and_eq_true,
      List.all_eq_true, List.any_eq_true, decide_eq_true_eq, beq_iff_eq] at hvalR
    have hcIdx_mem : cIdx ∈ (List.range φ.length).filter fun x => decide (x % t = j) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hc_lt, decide_eq_true rfl⟩
    obtain ⟨⟨e, pR⟩, hepR, he_cIdx, hbitR⟩ := hvalR.2 cIdx hcIdx_mem
    -- Recover `ec ∈ colored` with `ec.1 = e`.
    have he_actR0 : e ∈ activeByVertex.getD wR [] := of_mem_zipIdx hepR
    have he_actR := he_actR0
    rw [hact_eq wR hwR_lt] at he_actR
    obtain ⟨ec, hec_filt, rfl⟩ := List.mem_map.mp he_actR
    have hec_mem : ec ∈ colored := (List.mem_filter.mp hec_filt).1
    have he_occs : ec.1 ∈ occs := hact_mem_occs wR hwR_lt ec.1 he_actR0
    obtain ⟨hc', v, hv_mem, hv_idx, hlit_in⟩ := hocc_back ec.1 he_occs
    have hv_lt : ec.1.1.2 < φ.distinctVars.length := (hocc_spec ec.1 he_occs).2.1
    have hv_eq : φ.distinctVars[ec.1.1.2]'hv_lt = v := by
      have h1 : φ.distinctVars[φ.distinctVars.idxOf v]'(List.idxOf_lt_length_of_mem hv_mem) = v :=
        List.getElem_idxOf _
      simpa [hv_idx] using h1
    -- Connect left and right endpoints of `pathOf ec`.
    obtain ⟨_, hperm_val, hplen, hpok, _⟩ := hpathsOf_spec ec.2
    have hi_mod : ec.1.1.2 % t < t := Nat.mod_lt _ (by omega)
    have hP_eq : pathOf ec = (pathsOf ec.2)[ec.1.1.2 % t]'(by omega) := by
      simp [pathOf, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : ec.1.1.2 % t < (pathsOf ec.2).length)]
    have hP_head : (pathOf ec).head? =
        some (r.termL[ec.1.1.2 % t]'(by rw [r.lenL]; exact hi_mod)) := by
      simpa [hP_eq] using (hpok (ec.1.1.2 % t) hi_mod).2.2.1
    obtain ⟨_, hP_last_raw⟩ :=
      (hpok (ec.1.1.2 % t) hi_mod).2.2.2.1 (ec.1.2.1 % t) (hperm_val ec hec_mem rfl)
    have hP_last : (pathOf ec).getLast? = some wR := by
      rw [hP_eq]
      have hwr : r.termR[ec.1.2.1 % t]'(by rw [r.lenR]; exact Nat.mod_lt _ (by omega)) = wR :=
        Option.some.inj (by rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, he_cIdx])
      rwa [hwr] at hP_last_raw
    have hP_pos : 0 < (pathOf ec).length := by
      cases hp : pathOf ec with
      | nil => simp [hp] at hP_head
      | cons _ _ => simp
    have hP_zero : (pathOf ec)[0]'hP_pos =
        r.termL[ec.1.1.2 % t]'(by rw [r.lenL]; exact hi_mod) := by
      have h1 : (pathOf ec).head? = (pathOf ec)[0]? := List.head?_eq_getElem?
      rw [hP_head, List.getElem?_eq_getElem hP_pos] at h1
      exact (Option.some.inj h1).symm
    have hP_end_lt : (pathOf ec).length - 1 < (pathOf ec).length := by omega
    have hP_end : (pathOf ec)[(pathOf ec).length - 1]'hP_end_lt = wR := by
      have hne : pathOf ec ≠ [] := List.ne_nil_of_length_pos hP_pos
      rw [List.getLast?_eq_some_getLast hne] at hP_last
      have h1 : (pathOf ec).getLast hne = wR := Option.some.inj hP_last
      rw [List.getLast_eq_getElem] at h1
      exact h1
    set wL := r.termL[ec.1.1.2 % t]'(by rw [r.lenL]; exact hi_mod)
    have hwL_lt : wL < k := r.ltL wL (List.getElem_mem _)
    have hwL_in : wL ∈ pathOf ec := List.mem_of_head? hP_head
    have he_actL : ec.1 ∈ activeByVertex.getD wL [] := by
      rw [hact_eq wL hwL_lt]
      exact List.mem_map.mpr ⟨ec, List.mem_filter.mpr ⟨hec_mem, decide_eq_true hwL_in⟩, rfl⟩
    obtain ⟨pL, hpL_lt, hpL_get⟩ := List.getElem_of_mem he_actL
    have hpL_zip : (ec.1, pL) ∈ (activeByVertex.getD wL []).zipIdx :=
      (List.mem_zipIdx_iff_getElem?).mpr
        (by rw [List.getElem?_eq_getElem hpL_lt, hpL_get])
    have hbit_prop : (maskW ⟨wR, hwR_lt⟩).testBit pR = (maskW ⟨wL, hwL_lt⟩).testBit pL := by
      have h1 := hpath_const ec hec_mem ((pathOf ec).length - 1) hP_end_lt hP_pos
        (by rw [hP_zero]; exact hwL_lt) (by rw [hP_end]; exact hwR_lt) pL pR
        (by simpa [hP_zero] using hpL_zip) (by simpa [hP_end] using hepR)
      have hfinR : (⟨(pathOf ec)[(pathOf ec).length - 1]'hP_end_lt,
          by rw [hP_end]; exact hwR_lt⟩ : Fin k) = ⟨wR, hwR_lt⟩ := Fin.ext hP_end
      have hfinL : (⟨(pathOf ec)[0]'hP_pos,
          by rw [hP_zero]; exact hwL_lt⟩ : Fin k) = ⟨wL, hwL_lt⟩ := Fin.ext hP_zero
      simpa [hfinR, hfinL] using h1
    have hσv : σ v = ec.1.2.2 := by
      rw [← hv_eq, hσ_eq_left ec hec_mem hv_lt hwL_lt pL hpL_zip, ← hbit_prop, hbitR]
    rw [Clause.eval_eq_true_iff]
    refine ⟨(v, ec.1.2.2), ?_, hσv⟩
    have hceq : φ[ec.1.2.1]'hc' = φ[cIdx]'hc_lt :=
      Option.some.inj (by rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, he_cIdx])
    rwa [hceq] at hlit_in

/-- **Universal-degree fine-grained runtime of `embedGraph`**: there exists a universal polynomial
degree `d_emb ≥ 1` (independent of `k`, `t`, `H`, and `r`) such that for every
`r : LinkedRouter k t H`, `embedGraph r` is `ComputableInO` within time and space
`C * 2 ^ (12 * d_emb * (φ.length / t)) * (|encCNF φ| + 1) ^ e`. -/
theorem exists_degree_embedGraph :
    ∃ d_emb : ℕ, 1 ≤ d_emb ∧ ∀ {k t : ℕ} {H : SimpleGraph (Fin k)} [DecidableRel H.Adj]
      (r : LinkedRouter k t H),
      ∃ C e : ℕ, ComputableInO (embedGraph r) encCNF encColoredGraph
        (fun φ => C * 2 ^ (12 * d_emb * (φ.length / t)) * ((encCNF φ).length + 1) ^ e)
        (fun φ => C * 2 ^ (12 * d_emb * (φ.length / t)) * ((encCNF φ).length + 1) ^ e) := by
  obtain ⟨dB, _, hB⟩ := computableInPolyTime_buildFromUnary.exists_degree
  set dEmb := max dB 1
  refine ⟨dEmb, le_max_right dB 1, fun {k t} {H} _ r => ?_⟩
  obtain ⟨dP, eP, hP⟩ := (computableInPolyTime_prepEmbed k t (encEdgesOfFin H)
    r.termL r.termR r.tbl).exists_degree
  obtain ⟨lP, hlP⟩ := hP.inO.length_le
  have hprep1 : ComputableInO (fun φ => (prepEmbed k t (encEdgesOfFin H) r.termL r.termR r.tbl φ).1)
      encCNF encPrepData (fun φ => ((encCNF φ).length + 1) ^ dP + 1)
      (fun φ => ((encCNF φ).length + 1) ^ dP + 1) := by
    have h1 := (ComputableInDegree.fst encPrepData encNat).inO_one.comp hP.inO
    exact h1.mono (lP + 2) (fun φ => by
      have := hlP φ
      have : 1 ≤ ((encCNF φ).length + 1) ^ dP := Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith) (fun φ => by
      have := hlP φ
      have : 1 ≤ ((encCNF φ).length + 1) ^ dP := Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith)
  have hprep2 : ComputableInO (fun φ => (prepEmbed k t (encEdgesOfFin H) r.termL r.termR r.tbl φ).2)
      encCNF encNat (fun φ => ((encCNF φ).length + 1) ^ dP + 1)
      (fun φ => ((encCNF φ).length + 1) ^ dP + 1) := by
    have h1 := (ComputableInDegree.snd encPrepData encNat).inO_one.comp hP.inO
    exact h1.mono (lP + 2) (fun φ => by
      have := hlP φ
      have : 1 ≤ ((encCNF φ).length + 1) ^ dP := Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith) (fun φ => by
      have := hlP φ
      have : 1 ≤ ((encCNF φ).length + 1) ^ dP := Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith)
  have hpow := computableInO_pow2Unary.comp hprep2
  have hpair := hprep1.prod hpow
  have hfull := hB.inO.comp hpair
  have hD_le (φ : CNF ℕ) :
      (prepEmbed k t (encEdgesOfFin H) r.termL r.termR r.tbl φ).2 ≤ 12 * (φ.length / t) + 16 := by
    cases hs : is3SAT3Syntax φ
    · rw [prepEmbed_of_false hs]; exact Nat.zero_le _
    · rw [prepEmbed_of_true hs]
  have hD_L (φ : CNF ℕ) :
      (prepEmbed k t (encEdgesOfFin H) r.termL r.termR r.tbl φ).2 ≤
        12 * (encCNF φ).length + 16 := by
    have h1 := hD_le φ
    have h2 : φ.length / t ≤ φ.length := Nat.div_le_self _ _
    have h3 : φ.length ≤ (encCNF φ).length := length_le_length_encList _ φ
    omega
  have hU_le (φ : CNF ℕ) :
      pow2Unary (prepEmbed k t (encEdgesOfFin H) r.termL r.termR r.tbl φ).2 ≤
        2 ^ 16 * 2 ^ (12 * (φ.length / t)) := by
    rw [pow2Unary]
    calc 2 ^ (prepEmbed k t (encEdgesOfFin H) r.termL r.termR r.tbl φ).2
        ≤ 2 ^ (12 * (φ.length / t) + 16) := Nat.pow_le_pow_right (by decide) (hD_le φ)
      _ = 2 ^ 16 * 2 ^ (12 * (φ.length / t)) := by rw [pow_add, mul_comm]
  have hP1_len (φ : CNF ℕ) :
      (encPrepData (prepEmbed k t (encEdgesOfFin H) r.termL r.termR r.tbl φ).1).length ≤
        lP * (((encCNF φ).length + 1) ^ dP + 1) := by
    have h1 := hlP φ
    rw [length_encPair] at h1
    omega
  set E := dB * dP + dP + 3
  set K0 := (4 * lP + 2 ^ 16 + 10) ^ dB
  set C0 := 20 * K0 + 20 * 2 ^ 16 * 20 ^ 3 + 20
  refine ⟨C0, E, (hfull.of_enc_eq fun _ => rfl).mono 1 (fun φ => ?_) (fun φ => ?_)⟩
  all_goals
    simp only [Function.comp_apply]
    set L := (encCNF φ).length
    set M := 2 ^ (12 * (φ.length / t))
    set Dval := (prepEmbed k t (encEdgesOfFin H) r.termL r.termR r.tbl φ).2
    have hM1 : 1 ≤ M := Nat.one_le_two_pow
    have hMdEmb_eq : M ^ dEmb = 2 ^ (12 * dEmb * (φ.length / t)) := by
      dsimp only [M]; rw [← pow_mul]; congr 1; ring
    have hL1 : 1 ≤ L + 1 := Nat.succ_pos L
    have hLE : 1 ≤ (L + 1) ^ E := Nat.one_le_pow _ _ hL1
    have hD_bound : Dval + 1 ≤ 20 * (L + 1) := by have := hD_L φ; omega
    have h2D : 2 ^ Dval ≤ 2 ^ 16 * M := hU_le φ
    have hlen_pair : (encPair encPrepData encUnary
        ((prepEmbed k t (encEdgesOfFin H) r.termL r.termR r.tbl φ).1, pow2Unary Dval)).length + 1 ≤
        (4 * lP + 2 ^ 16 + 10) * M * (L + 1) ^ dP := by
      rw [length_encPair, encUnary_apply, List.length_replicate]
      have h1 : (encPrepData (prepEmbed k t (encEdgesOfFin H) r.termL r.termR r.tbl φ).1).length ≤
          lP * ((L + 1) ^ dP + 1) := hP1_len φ
      have h2 : pow2Unary Dval ≤ 2 ^ 16 * M := hU_le φ
      have hLdP : 1 ≤ (L + 1) ^ dP := Nat.one_le_pow _ _ hL1
      have h1a : 2 *
          (encPrepData (prepEmbed k t (encEdgesOfFin H) r.termL r.termR r.tbl φ).1).length ≤
          4 * lP * (L + 1) ^ dP := by nlinarith
      have h1b : 4 * lP * (L + 1) ^ dP ≤ 4 * lP * M * (L + 1) ^ dP := by
        have := Nat.mul_le_mul_right ((L + 1) ^ dP) (Nat.le_mul_of_pos_right (4 * lP) hM1)
        simpa [Nat.mul_assoc] using this
      have h2b : 2 ^ 16 * M ≤ 2 ^ 16 * M * (L + 1) ^ dP :=
        Nat.le_mul_of_pos_right _ hLdP
      have h3b : 1 ≤ M * (L + 1) ^ dP := Nat.mul_pos hM1 hLdP
      linarith
    have hpow_pair : ((encPair encPrepData encUnary
        ((prepEmbed k t (encEdgesOfFin H) r.termL r.termR r.tbl φ).1, pow2Unary Dval)).length + 1) ^
          dB ≤
        K0 * M ^ dB * (L + 1) ^ (dB * dP) := by
      calc _ ≤ ((4 * lP + 2 ^ 16 + 10) * M * (L + 1) ^ dP) ^ dB := Nat.pow_le_pow_left hlen_pair dB
        _ = K0 * M ^ dB * (L + 1) ^ (dB * dP) := by
            dsimp only [K0]
            rw [Nat.mul_pow, Nat.mul_pow, ← pow_mul (L + 1), mul_comm dP dB]
    have hM_le : M ≤ M ^ dEmb := Nat.le_self_pow (by omega) M
    have hMdB_le : M ^ dB ≤ M ^ dEmb := Nat.pow_le_pow_right hM1 (le_max_left dB 1)
    have h1_le : 1 ≤ M ^ dEmb := Nat.one_le_pow _ _ hM1
    have hE1 : (L + 1) ^ (dB * dP) ≤ (L + 1) ^ E := Nat.pow_le_pow_right hL1 (by omega)
    have hE2 : (L + 1) ^ dP ≤ (L + 1) ^ E := Nat.pow_le_pow_right hL1 (by omega)
    have hE3 : (L + 1) ^ 3 ≤ (L + 1) ^ E := Nat.pow_le_pow_right hL1 (by omega)
    have hD3 : (Dval + 1) ^ 3 ≤ 20 ^ 3 * (L + 1) ^ 3 := by
      calc (Dval + 1) ^ 3 ≤ (20 * (L + 1)) ^ 3 := Nat.pow_le_pow_left hD_bound 3
        _ = 20 ^ 3 * (L + 1) ^ 3 := by rw [Nat.mul_pow]
    have hD2 : (Dval + 1) ^ 2 ≤ 20 ^ 3 * (L + 1) ^ 3 := by
      have hsq : (Dval + 1) ^ 2 ≤ (Dval + 1) ^ 3 :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
      exact hsq.trans hD3
    have hterm_pair : K0 * M ^ dB * (L + 1) ^ (dB * dP) ≤ K0 * M ^ dEmb * (L + 1) ^ E :=
      Nat.mul_le_mul (Nat.mul_le_mul_left K0 hMdB_le) hE1
    have hterm_pow3 : (Dval + 1) ^ 3 * 2 ^ Dval ≤ 2 ^ 16 * 20 ^ 3 * M ^ dEmb * (L + 1) ^ E := by
      have h1 := Nat.mul_le_mul hD3 h2D
      have h2 : 20 ^ 3 * (L + 1) ^ 3 * (2 ^ 16 * M) = 2 ^ 16 * 20 ^ 3 * M * (L + 1) ^ 3 := by ring
      rw [h2] at h1
      exact h1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hM_le) hE3)
    have hterm_pow2 : (Dval + 1) ^ 2 * 2 ^ Dval ≤ 2 ^ 16 * 20 ^ 3 * M ^ dEmb * (L + 1) ^ E := by
      have h1 := Nat.mul_le_mul hD2 h2D
      have h2 : 20 ^ 3 * (L + 1) ^ 3 * (2 ^ 16 * M) = 2 ^ 16 * 20 ^ 3 * M * (L + 1) ^ 3 := by ring
      rw [h2] at h1
      exact h1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hM_le) hE3)
    have hterm_d3 : (Dval + 1) ^ 3 ≤ 20 ^ 3 * M ^ dEmb * (L + 1) ^ E := by
      have h1 : (Dval + 1) ^ 3 ≤ 20 ^ 3 * 1 * (L + 1) ^ E := by
        simpa using hD3.trans (Nat.mul_le_mul_left _ hE3)
      exact h1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1_le))
    have hterm_d2 : (Dval + 1) ^ 2 ≤ 20 ^ 3 * M ^ dEmb * (L + 1) ^ E :=
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)).trans hterm_d3
    have hterm_p : (L + 1) ^ dP ≤ M ^ dEmb * (L + 1) ^ E :=
      hE2.trans (Nat.le_mul_of_pos_left _ (by omega))
    have hterm_1 : 1 ≤ M ^ dEmb * (L + 1) ^ E := by nlinarith
    rw [← hMdEmb_eq, one_mul]
    simp only [C0]
    nlinarith

end EmbeddingCorrectness

end Papers.arxiv_2407_07051
