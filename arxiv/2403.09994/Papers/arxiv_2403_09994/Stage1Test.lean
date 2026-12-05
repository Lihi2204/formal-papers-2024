module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Yirka, "Even quantum advice is
   unlikely to solve PP", arXiv:2403.09994 (v2), https://arxiv.org/abs/2403.09994, DOI:
   https://doi.org/10.4086/toc.2025.v021a007. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09994.Stage1Layout

import CslibFrontier.Computability.Circuit.Quantum.Controlled
import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stage-1 Advice-Testing Quantum Primitives: `queryOp`, Quantum LFKN, and Fredkin Telescoping

This module establishes the abstract quantum-circuit and Hilbert-space primitives powering the
unconditional proof of `PP ⊆ BQP/qpoly → PP ⊆ YQP*` in `Papers.arxiv_2403_09994.PPInYQPStar`,
proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Advice-register swap and uncomputed `EvalPerm` query operators** (`advSwap`, `xorInCodes`,
   `queryOp`, `sum_norm_sq_queryOp`, `norm_queryOp_sub_sq`, `queryOp_embedState`,
   `eval_queryCall`): relocating the advice block to wires `0 .. advLen - 1`, evaluating
   uncomputed calls to a shared `EvalPerm` register `H`, and lifting `queryOp` across disjoint
   environment registers.
2. **Abstract quantum LFKN interactive verification soundness & completeness** (`lfknAcceptSq`,
   `lfknAcceptSq_le_norm_sq`, `lfknAcceptSq_false_le`, `testOneAcceptSq`,
   `testOneAcceptSq_soundness`, `testOneAcceptSq_honest`): proving that for any state `v` on
   `Qubits W`, the squared Hilbert-space displacement `‖Q A yTrue v - v‖ ^ 2` is bounded by twice
   the LFKN test failure probability `‖v‖ ^ 2 - testOneAcceptSq ... v`.
3. **Fredkin-guarded random-stopping Stage-1 telescoping** (`passOrCodes`, `stage1StopCodes`,
   `eval_stage1StopCodes_telescope`): executing `T = 2 ^ L_T` copies of a single-round quantum
   test `testGs` controlled by `decide (t* ≤ t)` via `fredkinBlockCodes` so that rounds `t ≥ t*`
   decouple unitarily onto a dummy register `H_dummy`, yielding exact norm averaging and the
   `≤ 1 / T` fresh-test failure telescoping bound directly on the post-Stage-1 accepted vector.
-/

public section

namespace Papers.arxiv_2403_09994

open Cslib Cslib.Complexity Cslib.Quantum Cslib.Quantum.GateCode Finset
open PaperLib PaperLib.Computability PaperLib.Computability.Complexity
  PaperLib.Computability.Quantum
open _root_.Turing.MultiTapeTM
  (ComputableInPolyTime encBits encBool encList encNat encPair encUnary ofBits ofBits_lowBits)

/-! ### 1. Advice-block relabeling `advSwap` and uncomputed `EvalPerm` query operators -/

/-- Piecewise bijection on `[0, W)` moving the advice block `[advBase, advBase + advLen)` to
`[0, advLen)` while keeping all wires `≥ advBase + advLen` fixed. -/
def advSwap (advBase advLen w : ℕ) : ℕ :=
  if advBase ≤ w ∧ w < advBase + advLen then w - advBase
  else if w < advBase then advLen + w
  else w

theorem advSwap_lt {W advBase advLen w : ℕ} (hadv : advBase + advLen ≤ W) (hw : w < W) :
    advSwap advBase advLen w < W := by
  dsimp only [advSwap]; split_ifs <;> omega

theorem advSwap_inj {advBase advLen w₁ w₂ : ℕ}
    (heq : advSwap advBase advLen w₁ = advSwap advBase advLen w₂) : w₁ = w₂ := by
  dsimp only [advSwap] at heq; split_ifs at heq <;> omega

theorem advSwap_of_ge {advBase advLen w : ℕ} (hw : advBase + advLen ≤ w) :
    advSwap advBase advLen w = w := by
  dsimp only [advSwap]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem advSwap_adv {advBase advLen i : ℕ} (hi : i < advLen) :
    advSwap advBase advLen (advBase + i) = i := by
  dsimp only [advSwap]; rw [ite_eq_left ⟨by omega, by omega⟩]; omega

theorem computableInPolyTime_advSwap {γ : Type} {enc : γ ↪ List Bool}
    {advBase advLen w : γ → ℕ}
    (hb : ComputableInPolyTime advBase enc encUnary)
    (hl : ComputableInPolyTime advLen enc encUnary)
    (hw : ComputableInPolyTime w enc encUnary) :
    ComputableInPolyTime (fun c ↦ advSwap (advBase c) (advLen c) (w c)) enc encUnary := by
  have hadd {f g : γ → ℕ} (hf : ComputableInPolyTime f enc encUnary)
      (hg : ComputableInPolyTime g enc encUnary) :=
    ComputableInPolyTime.unary_add.comp (hf.prod hg)
  have hsub {f g : γ → ℕ} (hf : ComputableInPolyTime f enc encUnary)
      (hg : ComputableInPolyTime g enc encUnary) :=
    ComputableInPolyTime.unary_sub.comp (hf.prod hg)
  have hlt {f g : γ → ℕ} (hf : ComputableInPolyTime f enc encUnary)
      (hg : ComputableInPolyTime g enc encUnary) :=
    ComputableInPolyTime.unary_lt.comp (hf.prod hg)
  have hle {f g : γ → ℕ} (hf : ComputableInPolyTime f enc encUnary)
      (hg : ComputableInPolyTime g enc encUnary) :=
    ComputableInPolyTime.unary_le.comp (hf.prod hg)
  have hc1 := ComputableInPolyTime.bool_and' (hle hb hw) (hlt hw (hadd hb hl))
  have hc2 := hlt hw hb
  convert hc1.ite' (hsub hw hb) (hc2.ite' (hadd hl hw) hw) using 1
  funext c; simp [advSwap]

/-- Uncomputed `EvalPerm` query operator `X_in† ∘ U† ∘ Π_{out = y} ∘ U ∘ X_in` on `Qubits W`. -/
noncomputable def queryOp (W inBase outBase bP : ℕ) (gs : List GateCode)
    (hout : outBase + bP ≤ W) (xIn : List Bool) (y : Fin bP → Bool) :
    Qubits W →ₗ[ℂ] Qubits W :=
  uncomputeProj
    ((Circuit.eval (Circuit.ofCodes W (xorInCodes inBase xIn))).trans
      (Circuit.eval (Circuit.ofCodes W gs)))
    (fun z : Fin W → Bool ↦ ∀ j : Fin bP, z ⟨outBase + j.val, by omega⟩ = y j)

theorem norm_queryOp_le {W inBase outBase bP : ℕ} {gs : List GateCode}
    (hout : outBase + bP ≤ W) (xIn : List Bool) (y : Fin bP → Bool) (v : Qubits W) :
    ‖queryOp W inBase outBase bP gs hout xIn y v‖ ≤ ‖v‖ :=
  norm_uncomputeProj_le _ _ v

theorem norm_queryOp_sub_sq {W inBase outBase bP : ℕ} {gs : List GateCode}
    (hout : outBase + bP ≤ W) (xIn : List Bool) (y : Fin bP → Bool) (v : Qubits W) :
    ‖queryOp W inBase outBase bP gs hout xIn y v - v‖ ^ 2 =
      ‖v‖ ^ 2 - ‖queryOp W inBase outBase bP gs hout xIn y v‖ ^ 2 := by
  dsimp only [queryOp]
  rw [norm_uncomputeProj_sub_sq, norm_uncomputeProj_sq]
  set U := (Circuit.eval (Circuit.ofCodes W (xorInCodes inBase xIn))).trans
    (Circuit.eval (Circuit.ofCodes W gs))
  have hcompl : (univ.filter fun z : Fin W → Bool ↦
        ¬ ∀ j : Fin bP, z ⟨outBase + j.val, by omega⟩ = y j) =
      (univ.filter fun z : Fin W → Bool ↦
        ∀ j : Fin bP, z ⟨outBase + j.val, by omega⟩ = y j)ᶜ := by
    ext z; simp
  rw [hcompl, measureProb_compl, LinearIsometryEquiv.norm_map]

theorem norm_queryOp_sq {W inBase outBase bP : ℕ} {gs : List GateCode}
    (hout : outBase + bP ≤ W) (xIn : List Bool) (y : Fin bP → Bool) (v : Qubits W) :
    ‖queryOp W inBase outBase bP gs hout xIn y v‖ ^ 2 =
      measureProb (((Circuit.eval (Circuit.ofCodes W (xorInCodes inBase xIn))).trans
        (Circuit.eval (Circuit.ofCodes W gs))) v)
        (univ.filter fun z : Fin W → Bool ↦
          ∀ j : Fin bP, z ⟨outBase + j.val, by omega⟩ = y j) :=
  norm_uncomputeProj_sq _ _ v

theorem sum_norm_sq_queryOp {W inBase outBase bP : ℕ} {gs : List GateCode}
    (hout : outBase + bP ≤ W) (xIn : List Bool) (v : Qubits W) :
    ∑ y : Fin bP → Bool, ‖queryOp W inBase outBase bP gs hout xIn y v‖ ^ 2 = ‖v‖ ^ 2 := by
  set U := (Circuit.eval (Circuit.ofCodes W (xorInCodes inBase xIn))).trans
    (Circuit.eval (Circuit.ofCodes W gs))
  simp_rw [norm_queryOp_sq, measureProb]
  have hpart :
      ∑ y : Fin bP → Bool,
          ∑ z ∈ univ.filter (fun z : Fin W → Bool ↦
            ∀ j : Fin bP, z ⟨outBase + j.val, by omega⟩ = y j),
            ‖(U v).ofLp z‖ ^ 2 =
        ∑ z : Fin W → Bool, ‖(U v).ofLp z‖ ^ 2 := by
    let proj (z : Fin W → Bool) : Fin bP → Bool := fun j ↦ z ⟨outBase + j.val, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := univ) (fun _ _ ↦ mem_univ _)]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext z; simp [proj, funext_iff]
  rw [hpart, ← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map]

/-- Lifting `queryOp` across an `embedState` wire embedding `blockEmb hBase hH`. -/
theorem queryOp_embedState {W_H W_tot hBase inBase outBase bP : ℕ}
    (hH : hBase + W_H ≤ W_tot) {gs_H : List GateCode} (hgs : ∀ g ∈ gs_H, WellFormed W_H g)
    {xIn : List Bool} (hin : inBase + xIn.length ≤ W_H) (hout : outBase + bP ≤ W_H)
    (y : Fin bP → Bool) (bg : Fin W_tot → Bool) (Φ : Qubits W_H) :
    queryOp W_tot (hBase + inBase) (hBase + outBase) bP (gs_H.map (GateCode.shift hBase))
        (by omega) xIn y (embedState (blockEmb hBase hH) bg Φ) =
      embedState (blockEmb hBase hH) bg (queryOp W_H inBase outBase bP gs_H hout xIn y Φ) := by
  let eH : Fin W_H ↪ Fin W_tot := blockEmb hBase hH
  have hshift_xor : xorInCodes (hBase + inBase) xIn =
      (xorInCodes inBase xIn).map (GateCode.shift hBase) :=
    xorInCodes_add_eq_map_shift hBase inBase xIn
  have hwf_xor : ∀ g ∈ xorInCodes inBase xIn, WellFormed W_H g := fun g hg ↦
    (isClassical_xorInCodes hin g hg).2
  have hof_xor : Circuit.ofCodes W_tot (xorInCodes (hBase + inBase) xIn) =
      (Circuit.ofCodes W_H (xorInCodes inBase xIn)).mapWires eH := by
    rw [hshift_xor]; exact Circuit.ofCodes_map_shift hH hwf_xor
  have hof_gs : Circuit.ofCodes W_tot (gs_H.map (GateCode.shift hBase)) =
      (Circuit.ofCodes W_H gs_H).mapWires eH :=
    Circuit.ofCodes_map_shift hH hgs
  have hU_emb (u : Qubits W_H) :
      ((Circuit.eval (Circuit.ofCodes W_tot (xorInCodes (hBase + inBase) xIn))).trans
        (Circuit.eval (Circuit.ofCodes W_tot (gs_H.map (GateCode.shift hBase)))))
        (embedState eH bg u) =
      embedState eH bg
        (((Circuit.eval (Circuit.ofCodes W_H (xorInCodes inBase xIn))).trans
          (Circuit.eval (Circuit.ofCodes W_H gs_H))) u) := by
    simp only [LinearIsometryEquiv.trans_apply, hof_xor, hof_gs, Circuit.eval_mapWires_embedState]
  have hUsymm_emb (u : Qubits W_H) :
      ((Circuit.eval (Circuit.ofCodes W_tot (xorInCodes (hBase + inBase) xIn))).trans
        (Circuit.eval (Circuit.ofCodes W_tot (gs_H.map (GateCode.shift hBase))))).symm
        (embedState eH bg u) =
      embedState eH bg
        (((Circuit.eval (Circuit.ofCodes W_H (xorInCodes inBase xIn))).trans
          (Circuit.eval (Circuit.ofCodes W_H gs_H))).symm u) := by
    apply ((Circuit.eval (Circuit.ofCodes W_tot (xorInCodes (hBase + inBase) xIn))).trans
      (Circuit.eval (Circuit.ofCodes W_tot (gs_H.map (GateCode.shift hBase))))).injective
    rw [LinearIsometryEquiv.apply_symm_apply, hU_emb, LinearIsometryEquiv.apply_symm_apply]
  have hproj_emb (u : Qubits W_H) :
      projOutcomes (fun z : Fin W_tot → Bool ↦
          ∀ j : Fin bP, z ⟨hBase + outBase + j.val, by omega⟩ = y j) (embedState eH bg u) =
        embedState eH bg
          (projOutcomes (fun z : Fin W_H → Bool ↦
            ∀ j : Fin bP, z ⟨outBase + j.val, by omega⟩ = y j) u) := by
    ext z
    simp only [projOutcomes_apply, embedState_apply]
    by_cases ha : AgreeOff eH z bg
    · have hiff : (∀ j : Fin bP, z ⟨hBase + outBase + j.val, by omega⟩ = y j) ↔
          (∀ j : Fin bP, (z ∘ eH) ⟨outBase + j.val, by omega⟩ = y j) := by
        refine forall_congr' fun j ↦ ?_
        have heq : (⟨hBase + outBase + j.val, by omega⟩ : Fin W_tot) =
            eH ⟨outBase + j.val, by omega⟩ := Fin.ext (by simp [eH]; omega)
        rw [heq]; rfl
      by_cases hp : ∀ j : Fin bP, (z ∘ eH) ⟨outBase + j.val, by omega⟩ = y j
      · simp only [ite_eq_left ha, ite_eq_left (hiff.mpr hp), ite_eq_left hp]
      · simp only [ite_eq_left ha, ite_eq_right (mt hiff.mp hp), ite_eq_right hp]
    · simp [ha]
  dsimp only [queryOp]
  rw [uncomputeProj_apply, uncomputeProj_apply, hU_emb, hproj_emb, hUsymm_emb]

/-- **Single-query quantum branching evaluation**: if a reversible classical circuit `revGs`
loads `xIn` onto `hBase + inBase .. hBase + inBase + xIn.length - 1` (acting as `xorInCodes` on
`embedState eH bg' Φ` whenever `bg'` agrees with `bg` outside `recBase .. recBase + bP - 1`), then
`revGs ++ recordBitsAndUncomputeCodes (hBase + outBase) recBase bP (gs_H.map shift) ++`
`revGs.reverse` branches cleanly over `y : Fin bP → Bool` recording `y` into `recBase` while
applying `queryOp W_H inBase outBase bP gs_H hout xIn y` to `Φ`. -/
theorem eval_queryCall {W_H W_tot hBase inBase outBase bP recBase : ℕ}
    (hH : hBase + W_H ≤ W_tot) (hout : outBase + bP ≤ W_H)
    (hrec_ge : hBase + W_H ≤ recBase) (hrec_lt : recBase + bP ≤ W_tot)
    {gs_H revGs : List GateCode}
    (hgs_wf : ∀ g ∈ gs_H, WellFormed W_H g)
    (hrev_wf : ∀ g ∈ revGs, WellFormed W_tot g)
    {xIn : List Bool} (bg : Fin W_tot → Bool)
    (hrec0 : ∀ j : Fin bP, bg ⟨recBase + j.val, by omega⟩ = false)
    (hrev_eval : ∀ (y : Fin bP → Bool) (Φ : Qubits W_H),
      Circuit.eval (Circuit.ofCodes W_tot revGs)
          (embedState (blockEmb hBase hH) (glue (blockEmb recBase hrec_lt) y bg) Φ) =
        embedState (blockEmb hBase hH) (glue (blockEmb recBase hrec_lt) y bg)
          (Circuit.eval (Circuit.ofCodes W_H (xorInCodes inBase xIn)) Φ))
    (Φ : Qubits W_H) :
    Circuit.eval (Circuit.ofCodes W_tot
        (revGs ++
          recordBitsAndUncomputeCodes (hBase + outBase) recBase bP
            (gs_H.map (GateCode.shift hBase)) ++
          revGs.reverse))
        (embedState (blockEmb hBase hH) bg Φ) =
      ∑ y : Fin bP → Bool,
        embedState (blockEmb hBase hH) (glue (blockEmb recBase hrec_lt) y bg)
          (queryOp W_H inBase outBase bP gs_H hout xIn y Φ) := by
  let eH : Fin W_H ↪ Fin W_tot := blockEmb hBase hH
  let eRec : Fin bP ↪ Fin W_tot := blockEmb recBase hrec_lt
  have hbg_zero : glue eRec (fun _ ↦ false) bg = bg := by
    funext w
    by_cases hw : recBase ≤ w.val ∧ w.val < recBase + bP
    · have he : w = eRec ⟨w.val - recBase, by omega⟩ := Fin.ext (by simp [eRec]; omega)
      rw [he, glue_apply_emb]
      have h0 := hrec0 ⟨w.val - recBase, by omega⟩
      have h1 : (⟨recBase + (w.val - recBase), by omega⟩ : Fin W_tot) =
          eRec ⟨w.val - recBase, by omega⟩ := Fin.ext (by simp [eRec]; omega)
      rw [h1] at h0; exact h0.symm
    · rw [glue_of_not eRec _ _ fun j hj ↦ by
        have := j.2; have := congrArg Fin.val hj; simp [eRec] at this; omega]
  have hrev_bg : Circuit.eval (Circuit.ofCodes W_tot revGs) (embedState eH bg Φ) =
      embedState eH bg (Circuit.eval (Circuit.ofCodes W_H (xorInCodes inBase xIn)) Φ) := by
    have h0 := hrev_eval (fun _ ↦ false) Φ
    rwa [show glue (blockEmb recBase hrec_lt) (fun _ ↦ false) bg = bg from hbg_zero] at h0
  have hrev_symm (y : Fin bP → Bool) (u : Qubits W_H) :
      Circuit.eval (Circuit.ofCodes W_tot revGs.reverse) (embedState eH (glue eRec y bg) u) =
        embedState eH (glue eRec y bg)
          ((Circuit.eval (Circuit.ofCodes W_H (xorInCodes inBase xIn))).symm u) := by
    have hfwd := hrev_eval y ((Circuit.eval (Circuit.ofCodes W_H (xorInCodes inBase xIn))).symm u)
    rw [LinearIsometryEquiv.apply_symm_apply] at hfwd
    rw [← hfwd, Circuit.eval_ofCodes_reverse hrev_wf]
  -- Evaluate `recordBitsAndUncomputeCodes` on `embedState eH bg (X_in Φ)` via shifting `H` to `0`?
  -- Even cleaner: use `Wsub = hBase + W_H` via `blockEmb 0`!
  have hsub_tot : 0 + (hBase + W_H) ≤ W_tot := by omega
  have hgs_sub_wf : ∀ g ∈ gs_H.map (GateCode.shift hBase), WellFormed (hBase + W_H) g := by
    intro g hg; obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    exact (hgs_wf g₀ hg₀).shift le_rfl
  let eSub : Fin (hBase + W_H) ↪ Fin W_tot := blockEmb 0 hsub_tot
  let eHsub : Fin W_H ↪ Fin (hBase + W_H) := blockEmb hBase le_rfl
  let bgSub : Fin (hBase + W_H) → Bool := fun w ↦ bg (eSub w)
  have hemb_split (bg' : Fin W_tot → Bool) (u : Qubits W_H) :
      embedState eH bg' u = embedState eSub bg' (embedState eHsub (fun w ↦ bg' (eSub w)) u) := by
    rw [← sum_smul_ket u]
    simp only [map_sum, map_smul, embedState_ket]
    refine sum_congr rfl fun z _ ↦
      congrArg (fun f : Fin W_tot → Bool ↦ u.ofLp z • ket f) (funext fun q ↦ ?_)
    by_cases hq1 : hBase ≤ q.val ∧ q.val < hBase + W_H
    · have h1 : q = eH ⟨q.val - hBase, by omega⟩ := Fin.ext (by simp [eH]; omega)
      have h2 : q = eSub ⟨q.val, by omega⟩ := Fin.ext (by simp [eSub])
      have h3 : (⟨q.val, by omega⟩ : Fin (hBase + W_H)) =
          eHsub ⟨q.val - hBase, by omega⟩ := Fin.ext (by simp [eHsub]; omega)
      conv_lhs => rw [h1, glue_apply_emb]
      conv_rhs => rw [h2, glue_apply_emb, h3, glue_apply_emb]
    · rw [glue_of_not eH _ _ fun j hj ↦ by
        have := j.2; have := congrArg Fin.val hj; simp [eH] at this; omega]
      by_cases hq2 : q.val < hBase + W_H
      · have h2 : q = eSub ⟨q.val, hq2⟩ := Fin.ext (by simp [eSub])
        conv_rhs => rw [h2, glue_apply_emb]
        rw [glue_of_not eHsub _ _ fun j hj ↦ by
          have := j.2; have := congrArg Fin.val hj; simp [eHsub] at this; omega]
        exact congrArg bg' h2
      · rw [glue_of_not eSub _ _ fun j hj ↦ by
          have := j.2; have := congrArg Fin.val hj; simp [eSub] at this; omega]
  have hbgSub_rec (y : Fin bP → Bool) (w : Fin (hBase + W_H)) :
      glue eRec y bg (eSub w) = bgSub w := by
    dsimp only [bgSub]
    exact glue_of_not eRec y bg fun j hj ↦ by
      have := w.2; have := congrArg Fin.val hj; simp [eRec, eSub] at this; omega
  rw [Circuit.ofCodes_append, Circuit.ofCodes_append, Quantum.Circuit.eval_append,
    Quantum.Circuit.eval_append, hrev_bg, hemb_split bg]
  rw [eval_recordBitsAndUncomputeCodes (Wsub := hBase + W_H) (Wtot := W_tot) hsub_tot
    (by omega) hrec_ge hrec_lt hgs_sub_wf bg hrec0]
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hof_sub : Circuit.ofCodes (hBase + W_H) (gs_H.map (GateCode.shift hBase)) =
      (Circuit.ofCodes W_H gs_H).mapWires eHsub :=
    Circuit.ofCodes_map_shift le_rfl hgs_wf
  have hproj_sub :
      uncomputeProj (Circuit.eval (Circuit.ofCodes (hBase + W_H) (gs_H.map (GateCode.shift hBase))))
          (fun z : Fin (hBase + W_H) → Bool ↦
            ∀ j : Fin bP, z ⟨hBase + outBase + j.val, by omega⟩ = y j)
          (embedState eHsub bgSub
            (Circuit.eval (Circuit.ofCodes W_H (xorInCodes inBase xIn)) Φ)) =
        embedState eHsub bgSub
          (uncomputeProj (Circuit.eval (Circuit.ofCodes W_H gs_H))
            (fun z : Fin W_H → Bool ↦ ∀ j : Fin bP, z ⟨outBase + j.val, by omega⟩ = y j)
            (Circuit.eval (Circuit.ofCodes W_H (xorInCodes inBase xIn)) Φ)) := by
    have hU_sub (u : Qubits W_H) :
        Circuit.eval (Circuit.ofCodes (hBase + W_H) (gs_H.map (GateCode.shift hBase)))
            (embedState eHsub bgSub u) =
          embedState eHsub bgSub (Circuit.eval (Circuit.ofCodes W_H gs_H) u) := by
      rw [hof_sub, Circuit.eval_mapWires_embedState]
    have hUsymm_sub (u : Qubits W_H) :
        (Circuit.eval (Circuit.ofCodes (hBase + W_H) (gs_H.map (GateCode.shift hBase)))).symm
            (embedState eHsub bgSub u) =
          embedState eHsub bgSub ((Circuit.eval (Circuit.ofCodes W_H gs_H)).symm u) := by
      apply (Circuit.eval
        (Circuit.ofCodes (hBase + W_H) (gs_H.map (GateCode.shift hBase)))).injective
      rw [LinearIsometryEquiv.apply_symm_apply, hU_sub, LinearIsometryEquiv.apply_symm_apply]
    have hP_sub (u : Qubits W_H) :
        projOutcomes (fun z : Fin (hBase + W_H) → Bool ↦
            ∀ j : Fin bP, z ⟨hBase + outBase + j.val, by omega⟩ = y j)
            (embedState eHsub bgSub u) =
          embedState eHsub bgSub
            (projOutcomes (fun z : Fin W_H → Bool ↦
              ∀ j : Fin bP, z ⟨outBase + j.val, by omega⟩ = y j) u) := by
      ext z
      simp only [projOutcomes_apply, embedState_apply]
      by_cases ha : AgreeOff eHsub z bgSub
      · have hiff : (∀ j : Fin bP, z ⟨hBase + outBase + j.val, by omega⟩ = y j) ↔
            (∀ j : Fin bP, (z ∘ eHsub) ⟨outBase + j.val, by omega⟩ = y j) := by
          refine forall_congr' fun j ↦ ?_
          have heq : (⟨hBase + outBase + j.val, by omega⟩ : Fin (hBase + W_H)) =
              eHsub ⟨outBase + j.val, by omega⟩ := Fin.ext (by simp [eHsub]; omega)
          rw [heq]; rfl
        by_cases hp : ∀ j : Fin bP, (z ∘ eHsub) ⟨outBase + j.val, by omega⟩ = y j
        · simp only [ite_eq_left ha, ite_eq_left (hiff.mpr hp), ite_eq_left hp]
        · simp only [ite_eq_left ha, ite_eq_right (mt hiff.mp hp), ite_eq_right hp]
      · simp [ha]
    rw [uncomputeProj_apply, uncomputeProj_apply, hU_sub, hP_sub, hUsymm_sub]
  rw [hproj_sub]
  have hglue_back :
      embedState eSub (glue eRec y bg)
          (embedState eHsub bgSub
            (uncomputeProj (Circuit.eval (Circuit.ofCodes W_H gs_H))
              (fun z : Fin W_H → Bool ↦ ∀ j : Fin bP, z ⟨outBase + j.val, by omega⟩ = y j)
              (Circuit.eval (Circuit.ofCodes W_H (xorInCodes inBase xIn)) Φ))) =
        embedState eH (glue eRec y bg)
          (uncomputeProj (Circuit.eval (Circuit.ofCodes W_H gs_H))
            (fun z : Fin W_H → Bool ↦ ∀ j : Fin bP, z ⟨outBase + j.val, by omega⟩ = y j)
            (Circuit.eval (Circuit.ofCodes W_H (xorInCodes inBase xIn)) Φ)) := by
    rw [hemb_split (glue eRec y bg)]
    exact congrArg (fun f ↦ embedState eSub (glue eRec y bg) (embedState eHsub f _))
      (funext fun w ↦ (hbgSub_rec y w).symm)
  rw [hglue_back, hrev_symm y]
  congr 1
  dsimp only [queryOp]
  rw [uncomputeProj_trans]

/-! ### 2. Abstract quantum LFKN verification soundness & completeness -/

/-- Recursive squared acceptance norm of the `k`-dimensional LFKN quantum verifier starting from
claimed permanent `v_claim` on matrix `A` and Hilbert-space state `w : Qubits W`, using
uncomputed query operators `Q : List (List ℕ) → (Fin bP → Bool) → Qubits W →ₗ[ℂ] Qubits W` and
`s_r`-bit random challenges reduced modulo `p`. -/
@[expose] noncomputable def lfknAcceptSq {W : ℕ} (p N bP s_r : ℕ)
    (Q : List (List ℕ) → (Fin bP → Bool) → Qubits W →ₗ[ℂ] Qubits W) :
    (k : ℕ) → List (List ℕ) → ℕ → Qubits W → ℝ
  | 0, _, _, _ => 0
  | 1, A, v_claim, w =>
      if v_claim % p = (A.getD 0 []).getD 0 0 % p then ‖w‖ ^ 2 else 0
  | k + 2, A, v_claim, w =>
      ∑ ys : Fin ((k + 1) ^ 2 + 1) → (Fin bP → Bool),
        let msg : List ℕ := List.ofFn fun a : Fin ((k + 1) ^ 2 + 1) ↦ ofBits (List.ofFn (ys a))
        if lfknRoundCheck (k + 2) p v_claim A msg = true then
          let ops : List (Qubits W →ₗ[ℂ] Qubits W) :=
            List.ofFn fun a : Fin ((k + 1) ^ 2 + 1) ↦
              Q (padNatTable N (curveMatrixNat (k + 2) p A (a.val + 1))) (ys a)
          let w_next := applySeq ops w
          ((2 : ℝ) ^ s_r)⁻¹ * ∑ c_r : Fin (2 ^ s_r),
            let next := lfknRoundNext (k + 2) p A msg (c_r.val % p)
            lfknAcceptSq p N bP s_r Q (k + 1) next.1 next.2 w_next
        else 0

theorem lfknAcceptSq_one {W : ℕ} (p N bP s_r : ℕ)
    (Q : List (List ℕ) → (Fin bP → Bool) → Qubits W →ₗ[ℂ] Qubits W)
    (A : List (List ℕ)) (v_claim : ℕ) (w : Qubits W) :
    lfknAcceptSq p N bP s_r Q 1 A v_claim w =
      if v_claim % p = (A.getD 0 []).getD 0 0 % p then ‖w‖ ^ 2 else 0 := rfl

theorem lfknAcceptSq_add_two {W : ℕ} (p N bP s_r : ℕ)
    (Q : List (List ℕ) → (Fin bP → Bool) → Qubits W →ₗ[ℂ] Qubits W)
    (k : ℕ) (A : List (List ℕ)) (v_claim : ℕ) (w : Qubits W) :
    lfknAcceptSq p N bP s_r Q (k + 2) A v_claim w =
      ∑ ys : Fin ((k + 1) ^ 2 + 1) → (Fin bP → Bool),
        let msg : List ℕ := List.ofFn fun a : Fin ((k + 1) ^ 2 + 1) ↦ ofBits (List.ofFn (ys a))
        if lfknRoundCheck (k + 2) p v_claim A msg = true then
          let ops : List (Qubits W →ₗ[ℂ] Qubits W) :=
            List.ofFn fun a : Fin ((k + 1) ^ 2 + 1) ↦
              Q (padNatTable N (curveMatrixNat (k + 2) p A (a.val + 1))) (ys a)
          let w_next := applySeq ops w
          ((2 : ℝ) ^ s_r)⁻¹ * ∑ c_r : Fin (2 ^ s_r),
            let next := lfknRoundNext (k + 2) p A msg (c_r.val % p)
            lfknAcceptSq p N bP s_r Q (k + 1) next.1 next.2 w_next
        else 0 := rfl

/-- Helper: summing `‖applySeq (List.ofFn fun i ↦ Q (As i) (ys i)) w‖ ^ 2` over all outcome tuples
`ys : Fin m → (Fin bP → Bool)` equals `‖w‖ ^ 2` whenever each `Q A` is a complete POVM. -/
theorem sum_norm_sq_applySeq_ofFn {W bP : ℕ}
    (Q : List (List ℕ) → (Fin bP → Bool) → Qubits W →ₗ[ℂ] Qubits W)
    (hQsum : ∀ A v, ∑ y : Fin bP → Bool, ‖Q A y v‖ ^ 2 = ‖v‖ ^ 2) :
    ∀ (m : ℕ) (As : Fin m → List (List ℕ)) (w : Qubits W),
      ∑ ys : Fin m → (Fin bP → Bool),
        ‖applySeq (List.ofFn fun i : Fin m ↦ Q (As i) (ys i)) w‖ ^ 2 = ‖w‖ ^ 2
  | 0, _, w => by simp [applySeq_nil]
  | m + 1, As, w => by
    let e : (Fin (m + 1) → (Fin bP → Bool)) ≃ (Fin bP → Bool) × (Fin m → (Fin bP → Bool)) :=
      { toFun := fun ys ↦ (ys 0, fun i ↦ ys i.succ)
        invFun := fun p i ↦ Fin.cases p.1 p.2 i
        left_inv := fun ys ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨y0, yt⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl) }
    rw [← Equiv.sum_comp e.symm]
    simp only [Fintype.sum_prod_type]
    have hstep (y0 : Fin bP → Bool) (yt : Fin m → (Fin bP → Bool)) :
        List.ofFn (fun i : Fin (m + 1) ↦ Q (As i) (e.symm (y0, yt) i)) =
          Q (As 0) y0 :: List.ofFn (fun i : Fin m ↦ Q (As i.succ) (yt i)) := by
      rw [List.ofFn_succ]; rfl
    simp_rw [hstep, applySeq_cons]
    have hinner (y0 : Fin bP → Bool) :
        ∑ yt : Fin m → (Fin bP → Bool),
          ‖applySeq (List.ofFn fun i : Fin m ↦ Q (As i.succ) (yt i)) (Q (As 0) y0 w)‖ ^ 2 =
          ‖Q (As 0) y0 w‖ ^ 2 :=
      sum_norm_sq_applySeq_ofFn Q hQsum m (fun i ↦ As i.succ) (Q (As 0) y0 w)
    simp_rw [hinner]
    exact hQsum (As 0) w

theorem lfknAcceptSq_nonneg {W : ℕ} (p N bP s_r : ℕ)
    (Q : List (List ℕ) → (Fin bP → Bool) → Qubits W →ₗ[ℂ] Qubits W) :
    ∀ (k : ℕ) (A : List (List ℕ)) (v_claim : ℕ) (w : Qubits W),
      0 ≤ lfknAcceptSq p N bP s_r Q k A v_claim w
  | 0, _, _, _ => le_rfl
  | 1, _, _, _ => by dsimp only [lfknAcceptSq]; split_ifs <;> positivity
  | k + 2, A, v_claim, w => by
    dsimp only [lfknAcceptSq]
    refine Finset.sum_nonneg fun ys _ ↦ ?_
    split_ifs
    · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun c_r _ ↦ ?_)
      exact lfknAcceptSq_nonneg p N bP s_r Q (k + 1) _ _ _
    · exact le_rfl

theorem lfknAcceptSq_le_norm_sq {W : ℕ} (p N bP s_r : ℕ)
    (Q : List (List ℕ) → (Fin bP → Bool) → Qubits W →ₗ[ℂ] Qubits W)
    (hQsum : ∀ A v, ∑ y : Fin bP → Bool, ‖Q A y v‖ ^ 2 = ‖v‖ ^ 2) :
    ∀ (k : ℕ) (A : List (List ℕ)) (v_claim : ℕ) (w : Qubits W),
      lfknAcceptSq p N bP s_r Q k A v_claim w ≤ ‖w‖ ^ 2
  | 0, _, _, _ => by dsimp only [lfknAcceptSq]; positivity
  | 1, _, _, _ => by dsimp only [lfknAcceptSq]; split_ifs <;> [exact le_rfl; positivity]
  | k + 2, A, v_claim, w => by
    dsimp only [lfknAcceptSq]
    have hterm (ys : Fin ((k + 1) ^ 2 + 1) → (Fin bP → Bool)) :
        (if lfknRoundCheck (k + 2) p v_claim A
            (List.ofFn fun a : Fin ((k + 1) ^ 2 + 1) ↦ ofBits (List.ofFn (ys a))) = true then
          ((2 : ℝ) ^ s_r)⁻¹ * ∑ c_r : Fin (2 ^ s_r),
            let next := lfknRoundNext (k + 2) p A
              (List.ofFn fun a : Fin ((k + 1) ^ 2 + 1) ↦ ofBits (List.ofFn (ys a))) (c_r.val % p)
            lfknAcceptSq p N bP s_r Q (k + 1) next.1 next.2
              (applySeq (List.ofFn fun a : Fin ((k + 1) ^ 2 + 1) ↦
                Q (padNatTable N (curveMatrixNat (k + 2) p A (a.val + 1))) (ys a)) w)
        else 0) ≤
        ‖applySeq (List.ofFn fun a : Fin ((k + 1) ^ 2 + 1) ↦
          Q (padNatTable N (curveMatrixNat (k + 2) p A (a.val + 1))) (ys a)) w‖ ^ 2 := by
      set w_next := applySeq (List.ofFn fun a : Fin ((k + 1) ^ 2 + 1) ↦
        Q (padNatTable N (curveMatrixNat (k + 2) p A (a.val + 1))) (ys a)) w
      split_ifs
      · calc
          ((2 : ℝ) ^ s_r)⁻¹ * ∑ c_r : Fin (2 ^ s_r),
              lfknAcceptSq p N bP s_r Q (k + 1) _ _ w_next
            ≤ ((2 : ℝ) ^ s_r)⁻¹ * ∑ _c_r : Fin (2 ^ s_r), ‖w_next‖ ^ 2 :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun c_r _ ↦ lfknAcceptSq_le_norm_sq p N bP s_r Q hQsum (k + 1)
                  _ _ w_next)
                (by positivity)
          _ = ‖w_next‖ ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; field_simp
      · positivity
    exact (Finset.sum_le_sum fun ys _ ↦ hterm ys).trans_eq
      (sum_norm_sq_applySeq_ofFn Q hQsum ((k + 1) ^ 2 + 1) _ w)

/-- **Abstract quantum LFKN soundness**: whenever `p` is prime, `1 ≤ k`, `k ^ 2 + 1 < p`,
`2 * p ≤ 2 ^ s_r`, and `(v_claim : ZMod p) ≠ (tableMatrixMod p k A).permanent`, the squared
acceptance norm of `lfknAcceptSq` is at most `(2 * k ^ 3 / p) * ‖w‖ ^ 2`. -/
theorem lfknAcceptSq_false_le {W : ℕ} {p N bP s_r : ℕ}
    (Q : List (List ℕ) → (Fin bP → Bool) → Qubits W →ₗ[ℂ] Qubits W)
    (hQsum : ∀ A v, ∑ y : Fin bP → Bool, ‖Q A y v‖ ^ 2 = ‖v‖ ^ 2)
    (hp : p.Prime) (hsr : 2 * p ≤ 2 ^ s_r) :
    ∀ (k : ℕ), 1 ≤ k → k ^ 2 + 1 < p → ∀ (A : List (List ℕ)) (v_claim : ℕ) (w : Qubits W),
      (v_claim : ZMod p) ≠ (tableMatrixMod p k A).permanent →
      lfknAcceptSq p N bP s_r Q k A v_claim w ≤ ((2 * (k : ℝ) ^ 3) / (p : ℝ)) * ‖w‖ ^ 2
  | 0, hk, _, _, _, _, _ => by omega
  | 1, _, _, A, v_claim, w, hfalse => by
    have : Fact p.Prime := ⟨hp⟩
    dsimp only [lfknAcceptSq]
    have hne : v_claim % p ≠ (A.getD 0 []).getD 0 0 % p := by
      intro heq
      apply hfalse
      have hperm : (tableMatrixMod p 1 A).permanent = (((A.getD 0 []).getD 0 0 : ℕ) : ZMod p) := by
        simp [Matrix.permanent, tableMatrixMod_apply]
      rw [hperm, ← ZMod.natCast_mod v_claim p, ← ZMod.natCast_mod ((A.getD 0 []).getD 0 0) p, heq]
    rw [ite_eq_right hne]
    positivity
  | k + 2, _, hkp, A, v_claim, w, hfalse => by
    have hp_pos : 0 < p := hp.pos
    have hp_rpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
    have h2sr_pos : (0 : ℝ) < (2 : ℝ) ^ s_r := by positivity
    dsimp only [lfknAcceptSq]
    have hterm (ys : Fin ((k + 1) ^ 2 + 1) → (Fin bP → Bool)) :
        (if lfknRoundCheck (k + 2) p v_claim A
            (List.ofFn fun a : Fin ((k + 1) ^ 2 + 1) ↦ ofBits (List.ofFn (ys a))) = true then
          ((2 : ℝ) ^ s_r)⁻¹ * ∑ c_r : Fin (2 ^ s_r),
            let next := lfknRoundNext (k + 2) p A
              (List.ofFn fun a : Fin ((k + 1) ^ 2 + 1) ↦ ofBits (List.ofFn (ys a))) (c_r.val % p)
            lfknAcceptSq p N bP s_r Q (k + 1) next.1 next.2
              (applySeq (List.ofFn fun a : Fin ((k + 1) ^ 2 + 1) ↦
                Q (padNatTable N (curveMatrixNat (k + 2) p A (a.val + 1))) (ys a)) w)
        else 0) ≤
        ((2 * ((k + 2 : ℕ) : ℝ) ^ 3) / (p : ℝ)) *
          ‖applySeq (List.ofFn fun a : Fin ((k + 1) ^ 2 + 1) ↦
            Q (padNatTable N (curveMatrixNat (k + 2) p A (a.val + 1))) (ys a)) w‖ ^ 2 := by
      set msg : List ℕ := List.ofFn fun a : Fin ((k + 1) ^ 2 + 1) ↦ ofBits (List.ofFn (ys a))
      set w_next := applySeq (List.ofFn fun a : Fin ((k + 1) ^ 2 + 1) ↦
        Q (padNatTable N (curveMatrixNat (k + 2) p A (a.val + 1))) (ys a)) w
      by_cases hchk : lfknRoundCheck (k + 2) p v_claim A msg = true
      · rw [ite_eq_left hchk]
        let badRes : Finset (Fin p) := univ.filter fun r : Fin p ↦
          ((lfknRoundNext (k + 2) p A msg r.val).2 : ZMod p) =
            (tableMatrixMod p (k + 1) (lfknRoundNext (k + 2) p A msg r.val).1).permanent
        have hbad_card : badRes.card ≤ (k + 1) ^ 2 :=
          card_lfkn_round_bad_le hp (by omega) (by nlinarith) A msg hfalse hchk
        let badCoins : Finset (Fin (2 ^ s_r)) := univ.filter fun c_r : Fin (2 ^ s_r) ↦
          (⟨c_r.val % p, Nat.mod_lt _ hp_pos⟩ : Fin p) ∈ badRes
        have hbadCoins_card : (badCoins.card : ℝ) ≤ (2 * ((k + 1 : ℕ) : ℝ) ^ 2 / (p : ℝ)) *
            (2 : ℝ) ^ s_r := by
          have hfiber : badCoins.card =
              ∑ r ∈ badRes, (univ.filter fun c_r : Fin (2 ^ s_r) ↦ c_r.val % p = r.val).card := by
            have hmaps : ∀ c_r ∈ badCoins, (⟨c_r.val % p, Nat.mod_lt _ hp_pos⟩ : Fin p) ∈ badRes :=
              fun c_r hc ↦ (mem_filter.mp hc).2
            rw [Finset.card_eq_sum_ones,
              ← Finset.sum_fiberwise_of_maps_to (g := fun c_r : Fin (2 ^ s_r) ↦
                (⟨c_r.val % p, Nat.mod_lt _ hp_pos⟩ : Fin p)) hmaps]
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            rw [← Finset.card_eq_sum_ones]
            congr 1; ext c_r
            simp only [badCoins, mem_filter, mem_univ, true_and, Fin.ext_iff]
            exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦
              ⟨by
                rw [show (⟨c_r.val % p, Nat.mod_lt _ hp_pos⟩ : Fin p) = r from Fin.ext h]
                exact hr, h⟩⟩
          have hsingle (r : Fin p) :
              ((univ.filter fun c_r : Fin (2 ^ s_r) ↦ c_r.val % p = r.val).card : ℝ) ≤
                (2 : ℝ) / (p : ℝ) * (2 : ℝ) ^ s_r := by
            have hle_nat := card_mod_le (K := 2 ^ s_r) (m := p) (r := r.val)
            have hdiv_r : ((2 ^ s_r / p : ℕ) : ℝ) ≤ (2 : ℝ) ^ s_r / (p : ℝ) := by
              rw [le_div_iff₀ hp_rpos]
              exact_mod_cast Nat.div_mul_le_self (2 ^ s_r) p
            have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ s_r / (p : ℝ) := by
              rw [le_div_iff₀ hp_rpos, one_mul]
              exact_mod_cast (show p ≤ 2 ^ s_r by omega)
            have hcast : ((univ.filter fun c_r : Fin (2 ^ s_r) ↦ c_r.val % p = r.val).card : ℝ) ≤
                ((2 ^ s_r / p : ℕ) : ℝ) + 1 := by exact_mod_cast hle_nat
            calc
              ((univ.filter fun c_r : Fin (2 ^ s_r) ↦ c_r.val % p = r.val).card : ℝ)
                ≤ ((2 ^ s_r / p : ℕ) : ℝ) + 1 := hcast
              _ ≤ (2 : ℝ) ^ s_r / (p : ℝ) + (2 : ℝ) ^ s_r / (p : ℝ) := by linarith
              _ = (2 : ℝ) / (p : ℝ) * (2 : ℝ) ^ s_r := by ring
          calc
            (badCoins.card : ℝ)
              = ∑ r ∈ badRes,
                  ((univ.filter fun c_r : Fin (2 ^ s_r) ↦ c_r.val % p = r.val).card : ℝ) := by
                  rw [hfiber]; push_cast; rfl
            _ ≤ ∑ _r ∈ badRes, ((2 : ℝ) / (p : ℝ) * (2 : ℝ) ^ s_r) :=
                  Finset.sum_le_sum fun r _ ↦ hsingle r
            _ = (badRes.card : ℝ) * ((2 : ℝ) / (p : ℝ) * (2 : ℝ) ^ s_r) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (((k + 1 : ℕ) : ℝ) ^ 2) * ((2 : ℝ) / (p : ℝ) * (2 : ℝ) ^ s_r) := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  exact_mod_cast hbad_card
            _ = (2 * ((k + 1 : ℕ) : ℝ) ^ 2 / (p : ℝ)) * (2 : ℝ) ^ s_r := by ring
        have hsplit := (Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin (2 ^ s_r)))
          (fun c_r : Fin (2 ^ s_r) ↦ (⟨c_r.val % p, Nat.mod_lt _ hp_pos⟩ : Fin p) ∈ badRes)
          (fun c_r ↦ let next := lfknRoundNext (k + 2) p A msg (c_r.val % p)
            lfknAcceptSq p N bP s_r Q (k + 1) next.1 next.2 w_next)).symm
        have hbad_sum :
            ∑ c_r ∈ badCoins,
                lfknAcceptSq p N bP s_r Q (k + 1) (lfknRoundNext (k + 2) p A msg (c_r.val % p)).1
                  (lfknRoundNext (k + 2) p A msg (c_r.val % p)).2 w_next ≤
              (2 * ((k + 1 : ℕ) : ℝ) ^ 2 / (p : ℝ)) * (2 : ℝ) ^ s_r * ‖w_next‖ ^ 2 := by
          calc
            _ ≤ ∑ _c_r ∈ badCoins, ‖w_next‖ ^ 2 :=
                Finset.sum_le_sum fun c_r _ ↦ lfknAcceptSq_le_norm_sq p N bP s_r Q hQsum (k + 1)
                  _ _ w_next
            _ = (badCoins.card : ℝ) * ‖w_next‖ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (2 * ((k + 1 : ℕ) : ℝ) ^ 2 / (p : ℝ)) * (2 : ℝ) ^ s_r * ‖w_next‖ ^ 2 :=
                mul_le_mul_of_nonneg_right hbadCoins_card (sq_nonneg _)
        have hgood_sum :
            ∑ c_r ∈ univ.filter (fun c_r : Fin (2 ^ s_r) ↦
                  ¬ (⟨c_r.val % p, Nat.mod_lt _ hp_pos⟩ : Fin p) ∈ badRes),
                lfknAcceptSq p N bP s_r Q (k + 1) (lfknRoundNext (k + 2) p A msg (c_r.val % p)).1
                  (lfknRoundNext (k + 2) p A msg (c_r.val % p)).2 w_next ≤
              (2 * ((k + 1 : ℕ) : ℝ) ^ 3 / (p : ℝ)) * (2 : ℝ) ^ s_r * ‖w_next‖ ^ 2 := by
          have hcard_le : ((univ.filter fun c_r : Fin (2 ^ s_r) ↦
              ¬ (⟨c_r.val % p, Nat.mod_lt _ hp_pos⟩ : Fin p) ∈ badRes).card : ℝ) ≤
              (2 : ℝ) ^ s_r := by
            have hle : (univ.filter fun c_r : Fin (2 ^ s_r) ↦
                ¬ (⟨c_r.val % p, Nat.mod_lt _ hp_pos⟩ : Fin p) ∈ badRes).card ≤ 2 ^ s_r :=
              (Finset.card_filter_le _ _).trans_eq (by simp)
            exact_mod_cast hle
          calc
            _ ≤ ∑ _c_r ∈ univ.filter (fun c_r : Fin (2 ^ s_r) ↦
                    ¬ (⟨c_r.val % p, Nat.mod_lt _ hp_pos⟩ : Fin p) ∈ badRes),
                  ((2 * ((k + 1 : ℕ) : ℝ) ^ 3) / (p : ℝ)) * ‖w_next‖ ^ 2 := by
                refine Finset.sum_le_sum fun c_r hc ↦ ?_
                have hnot : (⟨c_r.val % p, Nat.mod_lt _ hp_pos⟩ : Fin p) ∉ badRes :=
                  (mem_filter.mp hc).2
                have hne_next :
                    ((lfknRoundNext (k + 2) p A msg (c_r.val % p)).2 : ZMod p) ≠
                      (tableMatrixMod p (k + 1)
                        (lfknRoundNext (k + 2) p A msg (c_r.val % p)).1).permanent := by
                  simpa only [badRes, mem_filter, mem_univ, true_and] using hnot
                exact lfknAcceptSq_false_le Q hQsum hp hsr (k + 1) (by omega) (by nlinarith)
                  _ _ w_next hne_next
            _ = ((univ.filter fun c_r : Fin (2 ^ s_r) ↦
                    ¬ (⟨c_r.val % p, Nat.mod_lt _ hp_pos⟩ : Fin p) ∈ badRes).card : ℝ) *
                  (((2 * ((k + 1 : ℕ) : ℝ) ^ 3) / (p : ℝ)) * ‖w_next‖ ^ 2) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (2 : ℝ) ^ s_r * (((2 * ((k + 1 : ℕ) : ℝ) ^ 3) / (p : ℝ)) * ‖w_next‖ ^ 2) :=
                mul_le_mul_of_nonneg_right hcard_le (by positivity)
            _ = (2 * ((k + 1 : ℕ) : ℝ) ^ 3 / (p : ℝ)) * (2 : ℝ) ^ s_r * ‖w_next‖ ^ 2 := by ring
        have hsum_le :
            ((2 : ℝ) ^ s_r)⁻¹ * ∑ c_r : Fin (2 ^ s_r),
                lfknAcceptSq p N bP s_r Q (k + 1) (lfknRoundNext (k + 2) p A msg (c_r.val % p)).1
                  (lfknRoundNext (k + 2) p A msg (c_r.val % p)).2 w_next ≤
              ((2 * ((k + 1 : ℕ) : ℝ) ^ 2 + 2 * ((k + 1 : ℕ) : ℝ) ^ 3) / (p : ℝ)) *
                ‖w_next‖ ^ 2 := by
          rw [hsplit]
          calc
            ((2 : ℝ) ^ s_r)⁻¹ * (_ + _)
              ≤ ((2 : ℝ) ^ s_r)⁻¹ *
                  ((2 * ((k + 1 : ℕ) : ℝ) ^ 2 / (p : ℝ)) * (2 : ℝ) ^ s_r * ‖w_next‖ ^ 2 +
                   (2 * ((k + 1 : ℕ) : ℝ) ^ 3 / (p : ℝ)) * (2 : ℝ) ^ s_r * ‖w_next‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (add_le_add hbad_sum hgood_sum) (by positivity)
            _ = ((2 * ((k + 1 : ℕ) : ℝ) ^ 2 + 2 * ((k + 1 : ℕ) : ℝ) ^ 3) / (p : ℝ)) *
                  ‖w_next‖ ^ 2 := by field_simp
        refine hsum_le.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
        rw [div_le_div_iff_of_pos_right hp_rpos]
        push_cast
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith
      · rw [ite_eq_right hchk]; positivity
    calc
      ∑ ys : Fin ((k + 1) ^ 2 + 1) → (Fin bP → Bool), _
        ≤ ∑ ys : Fin ((k + 1) ^ 2 + 1) → (Fin bP → Bool),
            ((2 * ((k + 2 : ℕ) : ℝ) ^ 3) / (p : ℝ)) *
              ‖applySeq (List.ofFn fun a : Fin ((k + 1) ^ 2 + 1) ↦
                Q (padNatTable N (curveMatrixNat (k + 2) p A (a.val + 1))) (ys a)) w‖ ^ 2 :=
          Finset.sum_le_sum fun ys _ ↦ hterm ys
      _ = ((2 * ((k + 2 : ℕ) : ℝ) ^ 3) / (p : ℝ)) *
            ∑ ys : Fin ((k + 1) ^ 2 + 1) → (Fin bP → Bool),
              ‖applySeq (List.ofFn fun a : Fin ((k + 1) ^ 2 + 1) ↦
                Q (padNatTable N (curveMatrixNat (k + 2) p A (a.val + 1))) (ys a)) w‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ = ((2 * ((k + 2 : ℕ) : ℝ) ^ 3) / (p : ℝ)) * ‖w‖ ^ 2 := by
          rw [sum_norm_sq_applySeq_ofFn Q hQsum ((k + 1) ^ 2 + 1) _ w]

/-- Full single-instance `(p, A)` quantum test acceptance squared norm: first query `Q A` to get
`y₀`, verify `ofBits y₀ < p`, then run `lfknAcceptSq` on `(N, A, ofBits y₀)`. -/
@[expose] noncomputable def testOneAcceptSq {W : ℕ} (p N bP s_r : ℕ)
    (Q : List (List ℕ) → (Fin bP → Bool) → Qubits W →ₗ[ℂ] Qubits W)
    (A : List (List ℕ)) (v : Qubits W) : ℝ :=
  ∑ y₀ : Fin bP → Bool,
    if ofBits (List.ofFn y₀) < p then
      lfknAcceptSq p N bP s_r Q N A (ofBits (List.ofFn y₀)) (Q A y₀ v)
    else 0

theorem eq_testOneAcceptSq_of_forall {W : ℕ} {p N bP s_r : ℕ}
    {Q : List (List ℕ) → (Fin bP → Bool) → Qubits W →ₗ[ℂ] Qubits W}
    {A : List (List ℕ)} {v : Qubits W} {f : (Fin bP → Bool) → ℝ}
    (hf : ∀ y₀ : Fin bP → Bool, f y₀ =
      if ofBits (List.ofFn y₀) < p then
        lfknAcceptSq p N bP s_r Q N A (ofBits (List.ofFn y₀)) (Q A y₀ v)
      else 0) :
    ∑ y₀ : Fin bP → Bool, f y₀ = testOneAcceptSq p N bP s_r Q A v :=
  Finset.sum_congr rfl fun y₀ _ ↦ hf y₀

theorem testOneAcceptSq_le_norm_sq {W : ℕ} (p N bP s_r : ℕ)
    (Q : List (List ℕ) → (Fin bP → Bool) → Qubits W →ₗ[ℂ] Qubits W)
    (hQsum : ∀ A v, ∑ y : Fin bP → Bool, ‖Q A y v‖ ^ 2 = ‖v‖ ^ 2)
    (A : List (List ℕ)) (v : Qubits W) :
    testOneAcceptSq p N bP s_r Q A v ≤ ‖v‖ ^ 2 := by
  dsimp only [testOneAcceptSq]
  calc
    _ ≤ ∑ y₀ : Fin bP → Bool, ‖Q A y₀ v‖ ^ 2 := Finset.sum_le_sum fun y₀ _ ↦ by
        split_ifs
        · exact lfknAcceptSq_le_norm_sq p N bP s_r Q hQsum N A _ (Q A y₀ v)
        · positivity
    _ = ‖v‖ ^ 2 := hQsum A v

/-- **Exact bitstring soundness of `TestOne`**: if `p` is prime, `1 ≤ N`, `4 * N ^ 3 ≤ p`,
`p < 2 ^ bP`, `2 * p ≤ 2 ^ s_r`, and `A.length = N`, then the squared displacement of the exact
bitstring outcome `yTrue := lowBits bP (NatPermanent A % p)` satisfies
`‖Q A yTrue v - v‖ ^ 2 ≤ 2 * (‖v‖ ^ 2 - testOneAcceptSq p N bP s_r Q A v)`. -/
theorem testOneAcceptSq_soundness {W : ℕ} {p N bP s_r : ℕ}
    (Q : List (List ℕ) → (Fin bP → Bool) → Qubits W →ₗ[ℂ] Qubits W)
    (hQsum : ∀ A v, ∑ y : Fin bP → Bool, ‖Q A y v‖ ^ 2 = ‖v‖ ^ 2)
    (hQsub : ∀ A y v, ‖Q A y v - v‖ ^ 2 = ‖v‖ ^ 2 - ‖Q A y v‖ ^ 2)
    (hp : p.Prime) (hN : 1 ≤ N) (h4N : 4 * N ^ 3 ≤ p) (hpbP : p < 2 ^ bP) (hsr : 2 * p ≤ 2 ^ s_r)
    {A : List (List ℕ)} (hA_len : A.length = N) (v : Qubits W) :
    let yTrue : Fin bP → Bool :=
      fun j ↦ (BitString.lowBits bP (NatPermanent A % p)).getD j.val false
    ‖Q A yTrue v - v‖ ^ 2 ≤ 2 * (‖v‖ ^ 2 - testOneAcceptSq p N bP s_r Q A v) := by
  intro yTrue
  have : Fact p.Prime := ⟨hp⟩
  have hkp : N ^ 2 + 1 < p := by nlinarith
  have hperm_cast : ((NatPermanent A % p : ℕ) : ZMod p) = (tableMatrixMod p N A).permanent := by
    rw [ZMod.natCast_mod, NatPermanent, Matrix.permanent, Matrix.permanent, Nat.cast_sum]
    refine Fintype.sum_equiv (Equiv.permCongr (finCongr hA_len)) _ _ fun σ ↦ ?_
    rw [Nat.cast_prod]
    refine Fintype.prod_equiv (finCongr hA_len) _ _ fun i ↦ ?_
    have h1 : (Equiv.permCongr (finCongr hA_len) σ (finCongr hA_len i)).val = (σ i).val := by
      simp [Equiv.permCongr_apply]
    rw [tableMatrix_apply, tableMatrixMod_apply, h1]
    simp only [finCongr_apply, Fin.val_cast, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (σ i).2, Option.getD_some]
    rfl
  have hyTrue_val : ofBits (List.ofFn yTrue) = NatPermanent A % p := by
    have hof : List.ofFn yTrue = BitString.lowBits bP (NatPermanent A % p) := by
      apply List.ext_getElem (by simp [BitString.length_lowBits])
      intro i hi1 hi2
      simp only [List.getElem_ofFn, yTrue, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi2, Option.getD_some]
    rw [hof, ofBits_lowBits (lt_trans (Nat.mod_lt _ hp.pos) hpbP)]
  have hy_ne_perm : ∀ y₀ : Fin bP → Bool, y₀ ≠ yTrue → ofBits (List.ofFn y₀) < p →
      (ofBits (List.ofFn y₀) : ZMod p) ≠ (tableMatrixMod p N A).permanent := by
    intro y₀ hne hlt heq
    apply hne
    rw [← hperm_cast] at heq
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
      Nat.mod_eq_of_lt (Nat.mod_lt _ hp.pos), ← hyTrue_val] at hval
    rw [Turing.MultiTapeTM.ofBits_ofFn, Turing.MultiTapeTM.ofBits_ofFn] at hval
    exact (BitString.equivFin bP).injective (Fin.ext hval)
  have hhalf : (2 * (N : ℝ) ^ 3) / (p : ℝ) ≤ 1 / 2 := by
    have hp_rpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    rw [div_le_div_iff₀ hp_rpos (by norm_num)]
    have h4Nr : 4 * (N : ℝ) ^ 3 ≤ (p : ℝ) := by exact_mod_cast h4N
    linarith
  have htest_ub :
      testOneAcceptSq p N bP s_r Q A v ≤
        ‖Q A yTrue v‖ ^ 2 + (1 / 2 : ℝ) * (‖v‖ ^ 2 - ‖Q A yTrue v‖ ^ 2) := by
    dsimp only [testOneAcceptSq]
    rw [← Finset.add_sum_erase univ _ (mem_univ yTrue)]
    have hmain :
        (if ofBits (List.ofFn yTrue) < p then
          lfknAcceptSq p N bP s_r Q N A (ofBits (List.ofFn yTrue)) (Q A yTrue v)
        else 0) ≤ ‖Q A yTrue v‖ ^ 2 := by
      split_ifs
      · exact lfknAcceptSq_le_norm_sq p N bP s_r Q hQsum N A _ (Q A yTrue v)
      · positivity
    have herase :
        ∑ y₀ ∈ univ.erase yTrue,
            (if ofBits (List.ofFn y₀) < p then
              lfknAcceptSq p N bP s_r Q N A (ofBits (List.ofFn y₀)) (Q A y₀ v)
            else 0) ≤
          (1 / 2 : ℝ) * (‖v‖ ^ 2 - ‖Q A yTrue v‖ ^ 2) := by
      have hterm (y₀ : Fin bP → Bool) (hy₀ : y₀ ∈ univ.erase yTrue) :
          (if ofBits (List.ofFn y₀) < p then
            lfknAcceptSq p N bP s_r Q N A (ofBits (List.ofFn y₀)) (Q A y₀ v)
          else 0) ≤ (1 / 2 : ℝ) * ‖Q A y₀ v‖ ^ 2 := by
        split_ifs with hlt
        · have hne : y₀ ≠ yTrue := (mem_erase.mp hy₀).1
          have h1 := lfknAcceptSq_false_le (N := N) Q hQsum hp hsr N hN hkp A
            (ofBits (List.ofFn y₀)) (Q A y₀ v) (hy_ne_perm y₀ hne hlt)
          exact h1.trans (mul_le_mul_of_nonneg_right hhalf (sq_nonneg _))
        · positivity
      have hsum_er :
          ∑ y₀ ∈ univ.erase yTrue, ‖Q A y₀ v‖ ^ 2 = ‖v‖ ^ 2 - ‖Q A yTrue v‖ ^ 2 := by
        have htot := hQsum A v
        rw [← Finset.add_sum_erase univ _ (mem_univ yTrue)] at htot
        linarith
      calc
        _ ≤ ∑ y₀ ∈ univ.erase yTrue, (1 / 2 : ℝ) * ‖Q A y₀ v‖ ^ 2 :=
            Finset.sum_le_sum hterm
        _ = (1 / 2 : ℝ) * ∑ y₀ ∈ univ.erase yTrue, ‖Q A y₀ v‖ ^ 2 := by rw [← Finset.mul_sum]
        _ = (1 / 2 : ℝ) * (‖v‖ ^ 2 - ‖Q A yTrue v‖ ^ 2) := by rw [hsum_er]
    linarith
  rw [hQsub A yTrue v]
  linarith

/-! ### 3. General quantum-circuit commutation, tensor-product, and support primitives -/

/-- Any operator `M_tot` acting strictly through `embedState eH` commutes with any circuit whose
gates never touch wires in the range of `eH`. -/
theorem eval_ofCodes_comm_of_embed {W_H W_tot : ℕ} (eH : Fin W_H ↪ Fin W_tot)
    (M : Qubits W_H →ₗ[ℂ] Qubits W_H) (M_tot : Qubits W_tot →ₗ[ℂ] Qubits W_tot)
    (hM : ∀ bg Φ, M_tot (embedState eH bg Φ) = embedState eH bg (M Φ))
    {gs_ext : List GateCode} (hgs : ∀ g ∈ gs_ext, WellFormed W_tot g)
    (hdisj : ∀ g ∈ gs_ext, ∀ w ∈ g.2.1 :: g.2.2, ∀ i : Fin W_H, (eH i).val ≠ w)
    (Ψ : Qubits W_tot) :
    M_tot (Circuit.eval (Circuit.ofCodes W_tot gs_ext) Ψ) =
      Circuit.eval (Circuit.ofCodes W_tot gs_ext) (M_tot Ψ) := by
  have hsingle (g : GateCode) (hg : WellFormed W_tot g)
      (hgd : ∀ w ∈ g.2.1 :: g.2.2, ∀ i : Fin W_H, (eH i).val ≠ w)
      (bg : Fin W_tot → Bool) (Φ : Qubits W_H) :
      M_tot (Circuit.eval (Circuit.ofCodes W_tot [g]) (embedState eH bg Φ)) =
        Circuit.eval (Circuit.ofCodes W_tot [g]) (M_tot (embedState eH bg Φ)) := by
    obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp (isSome_toPlacedGate?_iff.mpr hg)
    have hof : Circuit.ofCodes W_tot [g] = [pg] := by simp [Circuit.ofCodes, hpg]
    obtain ⟨_ | _, t, cs⟩ := g
    · have hcl : IsClassical W_tot [(false, t, cs)] := by
        simp only [IsClassical, List.mem_singleton, forall_eq]; exact ⟨trivial, hg⟩
      have hact (u : Qubits W_H) :
          Circuit.eval (Circuit.ofCodes W_tot [(false, t, cs)]) (embedState eH bg u) =
            embedState eH (classicalStep (false, t, cs) bg) u := by
        rw [← sum_smul_ket u]
        simp only [map_sum, map_smul, embedState_ket, Circuit.eval_ofCodes_ket hcl,
          classicalRun_cons, classicalRun_nil]
        refine sum_congr rfl fun z _ ↦ congrArg (u.ofLp z • ket ·) ?_
        refine funext_readBit fun w ↦ ?_
        have ht_off : ∀ i : Fin W_H, (eH i).val ≠ t := hgd t (List.mem_cons_self ..)
        have hcs_off : ∀ c ∈ cs, ∀ i : Fin W_H, (eH i).val ≠ c :=
          fun c hc ↦ hgd c (List.mem_cons_of_mem _ hc)
        have hall : cs.all (readBit (glue eH z bg)) = cs.all (readBit bg) := by
          rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
          refine forall_congr' fun c ↦ imp_congr_right fun hc ↦ ?_
          have hclt : c < W_tot := hg.2.2 c (List.mem_cons_of_mem _ hc)
          rw [readBit_of_lt _ hclt, readBit_of_lt _ hclt,
            glue_of_not eH _ _ fun i hi ↦ hcs_off c hc i (congrArg Fin.val hi)]
        rw [readBit_classicalStep, target_mk, controls_mk, hall]
        by_cases hwe : ∃ i : Fin W_H, (eH i).val = w
        · obtain ⟨i, rfl⟩ := hwe
          have hne : (eH i).val ≠ t := ht_off i
          simp only [hne, false_and, decide_false, Bool.false_and, Bool.xor_false]
          rw [readBit_of_lt _ (eH i).2, readBit_of_lt _ (eH i).2, glue_apply_emb, glue_apply_emb]
        · push Not at hwe
          by_cases hw : w < W_tot
          · have hnot : ∀ i : Fin W_H, eH i ≠ ⟨w, hw⟩ := fun i hi ↦ hwe i (congrArg Fin.val hi)
            rw [readBit_of_lt _ hw, readBit_of_lt _ hw, glue_of_not eH _ _ hnot,
              glue_of_not eH _ _ hnot, ← readBit_fin (classicalStep (false, t, cs) bg) ⟨w, hw⟩,
              readBit_classicalStep, target_mk, controls_mk, readBit_of_lt _ hw]
          · have hne_t : w ≠ t := by have := hg.2.2 t (List.mem_cons_self ..); omega
            rw [readBit_of_le _ (not_lt.mp hw), readBit_of_le _ (not_lt.mp hw)]
            simp [hne_t]
      rw [hact Φ, hM, hM, hact (M Φ)]
    · have ht : t < W_tot := hg.1
      cases hg.2
      have ht_off : ∀ i : Fin W_H, eH i ≠ ⟨t, ht⟩ :=
        fun i hi ↦ hgd t (List.mem_cons_self ..) i (congrArg Fin.val hi)
      have hact (u : Qubits W_H) :
          Circuit.eval (Circuit.ofCodes W_tot [(true, t, [])]) (embedState eH bg u) =
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • embedState eH (Function.update bg ⟨t, ht⟩ false) u +
              (if bg ⟨t, ht⟩ then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
                embedState eH (Function.update bg ⟨t, ht⟩ true) u := by
        rw [hof, Circuit.eval_cons, Circuit.eval_nil, ← sum_smul_ket u]
        simp only [map_sum, map_smul, embedState_ket, smul_sum]
        rw [← Finset.sum_add_distrib]
        refine sum_congr rfl fun z _ ↦ ?_
        rw [eval_toPlacedGate_hadamard_ket hpg ht, Fintype.sum_bool, smul_add,
          glue_of_not eH z bg ht_off]
        have hupd (b : Bool) : Function.update (glue eH z bg) ⟨t, ht⟩ b =
            glue eH z (Function.update bg ⟨t, ht⟩ b) := by
          funext q
          by_cases hqt : q = ⟨t, ht⟩
          · subst hqt; rw [Function.update_self, glue_of_not eH _ _ ht_off, Function.update_self]
          · rw [Function.update_of_ne hqt]
            by_cases hqe : ∃ i : Fin W_H, eH i = q
            · obtain ⟨i, rfl⟩ := hqe; rw [glue_apply_emb, glue_apply_emb]
            · push Not at hqe
              rw [glue_of_not eH _ _ hqe, glue_of_not eH _ _ hqe, Function.update_of_ne hqt]
        rw [hupd false, hupd true]
        cases bg ⟨t, ht⟩ <;> simp [smul_smul, mul_comm, add_comm]
      rw [hact Φ, map_add, map_smul, map_smul, hM, hM, hM, hact (M Φ)]
  have hsingle_all (g : GateCode) (hg : WellFormed W_tot g)
      (hgd : ∀ w ∈ g.2.1 :: g.2.2, ∀ i : Fin W_H, (eH i).val ≠ w) (v : Qubits W_tot) :
      M_tot (Circuit.eval (Circuit.ofCodes W_tot [g]) v) =
        Circuit.eval (Circuit.ofCodes W_tot [g]) (M_tot v) := by
    rw [← sum_smul_ket v]
    simp only [map_sum, map_smul]
    refine sum_congr rfl fun z _ ↦ congrArg (v.ofLp z • ·) ?_
    have hkz : ket z = embedState eH z (ket (z ∘ eH)) := by
      rw [embedState_ket]; congr 1; funext q
      by_cases hq : ∃ i : Fin W_H, eH i = q
      · obtain ⟨i, rfl⟩ := hq; rw [glue_apply_emb]; rfl
      · push Not at hq; rw [glue_of_not eH _ _ hq]
    rw [hkz]; exact hsingle g hg hgd z (ket (z ∘ eH))
  induction gs_ext generalizing Ψ with
  | nil => simp
  | cons g gs ih =>
    have hcons : g :: gs = [g] ++ gs := rfl
    rw [hcons, Circuit.ofCodes_append, Quantum.Circuit.eval_append, Quantum.Circuit.eval_append,
      ih (fun g' hg' ↦ hgs g' (List.mem_cons_of_mem _ hg'))
        (fun g' hg' ↦ hdisj g' (List.mem_cons_of_mem _ hg')),
      hsingle_all g (hgs g (List.mem_cons_self ..)) (hdisj g (List.mem_cons_self ..))]

/-- Tensor product of two pure register states `u : Qubits W₁` and `v : Qubits W₂` aligned with
`0 .. W₁ - 1` and `W₁ .. W₁ + W₂ - 1`. -/
noncomputable def tensor2 {W₁ W₂ : ℕ} (u : Qubits W₁) (v : Qubits W₂) : Qubits (W₁ + W₂) :=
  WithLp.toLp 2 fun z ↦
    u.ofLp (fun i ↦ z ⟨i.val, by omega⟩) * v.ofLp (fun j ↦ z ⟨W₁ + j.val, by omega⟩)

theorem tensor2_apply {W₁ W₂ : ℕ} (u : Qubits W₁) (v : Qubits W₂) (z : Fin (W₁ + W₂) → Bool) :
    (tensor2 u v).ofLp z =
      u.ofLp (fun i ↦ z ⟨i.val, by omega⟩) * v.ofLp (fun j ↦ z ⟨W₁ + j.val, by omega⟩) := by rfl

theorem tensor2_ket_zero {W₁ W₂ : ℕ} (u : Qubits W₁) :
    tensor2 u (ket (fun _ : Fin W₂ ↦ false)) =
      embedState (blockEmb 0 (by omega : 0 + W₁ ≤ W₁ + W₂)) (fun _ ↦ false) u := by
  ext z
  simp only [tensor2, WithLp.ofLp_toLp, ket_apply, embedState_apply]
  have hiff : (fun j : Fin W₂ ↦ z ⟨W₁ + j.val, by omega⟩) = (fun _ ↦ false) ↔
      AgreeOff (blockEmb 0 (by omega : 0 + W₁ ≤ W₁ + W₂)) z (fun _ ↦ false) := by
    constructor
    · intro h q hq
      have hge : W₁ ≤ q.val := by
        by_contra hlt; push Not at hlt
        exact hq ⟨q.val, hlt⟩ (Fin.ext (by simp))
      have heq := congrFun h ⟨q.val - W₁, by omega⟩
      simpa [show W₁ + (q.val - W₁) = q.val by omega] using heq
    · intro h; funext j
      exact h ⟨W₁ + j.val, by omega⟩ fun i hi ↦ by
        have := i.2; have := congrArg Fin.val hi; simp at this; omega
  by_cases hp : (fun j : Fin W₂ ↦ z ⟨W₁ + j.val, by omega⟩) = (fun _ ↦ false)
  · simp only [hp, ↓reduceIte, mul_one, hiff.mp hp]
    exact congrArg u.ofLp (funext fun i ↦ congrArg z (Fin.ext (by simp)))
  · simp [hp, mt hiff.mpr hp]

/-- Orthogonality of a sum of vectors supported on disjoint values of a contiguous wire block. -/
theorem norm_sum_disjoint_block_sq {W base len : ℕ} (hlen : base + len ≤ W)
    (v : (Fin len → Bool) → Qubits W)
    (hsupp : ∀ b z, (v b).ofLp z ≠ 0 → ∀ i : Fin len, z ⟨base + i.val, by omega⟩ = b i) :
    ‖∑ b : Fin len → Bool, v b‖ ^ 2 = ∑ b : Fin len → Bool, ‖v b‖ ^ 2 := by
  let proj (z : Fin W → Bool) : Fin len → Bool := fun i ↦ z ⟨base + i.val, by omega⟩
  have hcoord (z : Fin W → Bool) : (∑ b : Fin len → Bool, v b).ofLp z = (v (proj z)).ofLp z := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_eq_single (proj z) (fun b _ hne ↦ ?_) (by simp)
    by_contra hnz
    exact hne (funext fun i ↦ (hsupp b z hnz i).symm)
  simp_rw [EuclideanSpace.norm_sq_eq]
  calc
    ∑ z : Fin W → Bool, ‖(∑ b : Fin len → Bool, v b).ofLp z‖ ^ 2
      = ∑ z : Fin W → Bool, ‖(v (proj z)).ofLp z‖ ^ 2 :=
          Finset.sum_congr rfl fun z _ ↦ by rw [hcoord z]
    _ = ∑ b : Fin len → Bool, ∑ z ∈ univ.filter (fun z ↦ proj z = b), ‖(v (proj z)).ofLp z‖ ^ 2 :=
          (Finset.sum_fiberwise_of_maps_to (g := proj) (t := univ) (fun _ _ ↦ mem_univ _)
            (fun z ↦ ‖(v (proj z)).ofLp z‖ ^ 2)).symm
    _ = ∑ b : Fin len → Bool, ∑ z : Fin W → Bool, ‖(v b).ofLp z‖ ^ 2 := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_congr rfl fun z hz ↦ by rw [(mem_filter.mp hz).2]]
          refine Finset.sum_subset (subset_univ _) fun z _ hnot ↦ ?_
          have h0 : (v b).ofLp z = 0 := by
            by_contra hnz
            exact hnot (mem_filter.mpr ⟨mem_univ _, funext fun i ↦ hsupp b z hnz i⟩)
          simp [h0]

/-- Action of `projOutcomes` on a computational basis ket. -/
theorem projOutcomes_ket_eq {W : ℕ} (P : (Fin W → Bool) → Prop) [DecidablePred P]
    (z : Fin W → Bool) : projOutcomes P (ket z) = if P z then ket z else 0 := by
  ext w; simp only [projOutcomes_apply, ket_apply]
  by_cases h : w = z
  · subst h; by_cases hP : P w <;> simp [hP]
  · by_cases hP : P w <;> by_cases hPz : P z <;> simp [h, hP, hPz]

/-- Support preservation along any predicate invariant under every gate target of `gs`. -/
theorem support_eval_ofCodes_of_invariant {W : ℕ} {gs : List GateCode}
    (hgs : ∀ g ∈ gs, WellFormed W g) {P : (Fin W → Bool) → Prop}
    (hP : ∀ g ∈ gs, ∀ y : Fin W → Bool, ∀ b : Bool,
      (ht : target g < W) → P (Function.update y ⟨target g, ht⟩ b) ↔ P y)
    {u : Qubits W} (hu : ∀ z, u.ofLp z ≠ 0 → P z) :
    ∀ z, (Circuit.eval (Circuit.ofCodes W gs) u).ofLp z ≠ 0 → P z := by
  classical
  have hcomm := projOutcomes_eval_ofCodes_comm hgs hP u
  have hfix : projOutcomes P u = u := by
    ext y; simp only [projOutcomes_apply]
    by_cases h : u.ofLp y = 0 <;> [simp [h]; simp [hu y h]]
  intro z hz
  have hnz : (projOutcomes P (Circuit.eval (Circuit.ofCodes W gs) u)).ofLp z ≠ 0 := by
    rw [hcomm, hfix]; exact hz
  rw [projOutcomes_apply] at hnz
  by_contra hne; exact hnz (by simp [hne])

/-- Coordinate formula for an involutive classical circuit `gs`. -/
theorem eval_ofCodes_apply_of_invol {W : ℕ} {gs : List GateCode} (hcl : IsClassical W gs)
    (hinv : ∀ y : Fin W → Bool, classicalRun gs (classicalRun gs y) = y)
    (u : Qubits W) (z : Fin W → Bool) :
    (Circuit.eval (Circuit.ofCodes W gs) u).ofLp z = u.ofLp (classicalRun gs z) := by
  conv_lhs => rw [← sum_smul_ket u]
  rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  rw [sum_eq_single (classicalRun gs z) (fun y _ hne ↦ ?_) (by simp)]
  · rw [map_smul, Circuit.eval_ofCodes_ket hcl, hinv, WithLp.ofLp_smul, Pi.smul_apply,
      ket_apply, ite_eq_left rfl, smul_eq_mul, mul_one]
  · rw [map_smul, Circuit.eval_ofCodes_ket hcl, WithLp.ofLp_smul, Pi.smul_apply, ket_apply]
    have hne' : z ≠ classicalRun gs y := fun h ↦ hne (by rw [h, hinv])
    simp [hne']

end Papers.arxiv_2403_09994
