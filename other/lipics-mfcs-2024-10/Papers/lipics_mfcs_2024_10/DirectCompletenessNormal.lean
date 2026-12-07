module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, and
   Juha Kontinen, "A New Characterization of $\mathrm{FAC}^{0}$ via Discrete Ordinary
   Differential Equations", lipics-mfcs-2024-10, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2024.10. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import «Papers».lipics_mfcs_2024_10.DirectCompleteness

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strict Normal-Form Direct Completeness (`circ_C = {C, L₀ⁱⁿ, L₀¬}`, Section 3.4)

Formalizes Section 3.4 of Antonelli, Durand, and Kontinen (MFCS 2024) in the paper's strict
normal-form circuit oracle model:
1. Strict normal-form conditions `IsStrictACNormalForm` and `IsStrictTCNormalForm` on
   `LayeredCircuitFam p` (strictly alternating layers, no `.const true` gates at layer 0, and
   full output width `outWidth = width` where unused output wires evaluate to `false`).
2. Minimal oracle family `circNormalOfFamily F = {circGate0In F, circGate0Not F, circEdge F e}`
   (`{L₀ⁱⁿ, L₀¬, C}`) without `circOutLt`, `circGate0ConstTrue`, `circGateLayerAnd`, or
   `circGateLayerOr`.
3. **Remark 27** for both Dlogtime-uniformity and `circNormalOfFamily`.
4. **Propositions 28 & 31** directly for strict normal-form circuits
   (`inACDLWith_normal_of_computes`, `inTCDLWith_normal_of_computes`), plus normalizers
   showing every `AC⁰` / `TC⁰` circuit family normalizes to strict normal form while preserving the
   computed function.
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

/-! ### Strict Normal-Form Predicates and `{C, L₀ⁱⁿ, L₀¬}` Oracles -/

namespace LayeredCircuitFam

/-- A circuit family has no `.const true` gates at layer `0`. -/
@[expose] def NoConstTrue {p : ℕ} (F : LayeredCircuitFam p) : Prop :=
  ∀ n (a : Fin (F.circ n).width), (F.circ n).gate0 a ≠ .const true

/-- Every wire at the final layer is a designated output wire (`outWidth = width`, with unused
output positions wired to `false`). -/
@[expose] def FullOutput {p : ℕ} (F : LayeredCircuitFam p) : Prop :=
  ∀ n, (F.circ n).outWidth = (F.circ n).width

/-- Strict Section 3.4.1 `FAC⁰` normal form (`IsACNormalForm ∧ NoConstTrue ∧ FullOutput`). -/
@[expose] def IsStrictACNormalForm {p : ℕ} (F : LayeredCircuitFam p) : Prop :=
  F.IsACNormalForm ∧ F.NoConstTrue ∧ F.FullOutput

/-- Strict Section 3.4.2 `FTC⁰` normal form (`IsTCNormalForm ∧ NoConstTrue ∧ FullOutput`). -/
@[expose] def IsStrictTCNormalForm {p : ℕ} (F : LayeredCircuitFam p) : Prop :=
  F.IsTCNormalForm ∧ F.NoConstTrue ∧ F.FullOutput

end LayeredCircuitFam

/-- Strict Section 3.4 circuit-oracle set `{C, L₀ⁱⁿ, L₀¬}` for normal-form circuit families. -/
inductive MemCircNormalOfFamily {p : ℕ} (F : LayeredCircuitFam p) :
    ∀ {q : ℕ}, ((Fin q → ℕ) → ℕ) → Prop
  | gate0In : MemCircNormalOfFamily F (circGate0In F)
  | gate0Not : MemCircNormalOfFamily F (circGate0Not F)
  | edge (e : Fin F.depth) : MemCircNormalOfFamily F (circEdge F e)

/-- The strict normal-form circuit-oracle family `{C, L₀ⁱⁿ, L₀¬}` as sets by arity. -/
@[expose] def circNormalOfFamily {p : ℕ} (F : LayeredCircuitFam p) :
    ∀ q : ℕ, Set ((Fin q → ℕ) → ℕ) :=
  fun q ↦ {f | @MemCircNormalOfFamily p F q f}

theorem memCircOfFamily_of_memCircNormalOfFamily {p q : ℕ} {F : LayeredCircuitFam p}
    {g : (Fin q → ℕ) → ℕ} (hg : MemCircNormalOfFamily F g) : MemCircOfFamily F g := by
  cases hg with
  | gate0In => exact MemCircOfFamily.gate0In
  | gate0Not => exact MemCircOfFamily.gate0Not
  | edge e => exact MemCircOfFamily.edge e

theorem circNormalOfFamily_subset_circOfFamily {p : ℕ} (F : LayeredCircuitFam p) (q : ℕ) :
    circNormalOfFamily F q ⊆ circOfFamily F q :=
  fun _ hg ↦ memCircOfFamily_of_memCircNormalOfFamily (F := F) hg

/-! ### Remark 27 for `circNormalOfFamily` and Dlogtime-Uniformity -/

/-- **Remark 27 (`circNormalOfFamily` under FO-uniformity)**: every function in `{C, L₀ⁱⁿ, L₀¬}`
lies in `A₀` when `F` is FO-uniform. -/
theorem inA0_of_mem_circNormalOfFamily {p : ℕ} {F : LayeredCircuitFam p} (hU : F.IsFOUniform)
    {q : ℕ} {g : (Fin q → ℕ) → ℕ} (hg : g ∈ circNormalOfFamily F q) : InA0 g :=
  inA0_of_mem_circOfFamily hU (circNormalOfFamily_subset_circOfFamily F q hg)

/-- **Remark 27 (`circNormalOfFamily` under Dlogtime-uniformity)**. -/
theorem inA0_of_mem_circNormalOfFamily_dlogtime {p : ℕ} {F : LayeredCircuitFam p}
    (hU : F.IsDlogtimeUniform) {q : ℕ} {g : (Fin q → ℕ) → ℕ}
    (hg : g ∈ circNormalOfFamily F q) : InA0 g :=
  inA0_of_mem_circNormalOfFamily (isFOUniform_of_isDlogtimeUniform hU) hg

/-- **Remark 27 (`circOfFamily` under Dlogtime-uniformity)**. -/
theorem inA0_of_mem_circOfFamily_dlogtime {p : ℕ} {F : LayeredCircuitFam p}
    (hU : F.IsDlogtimeUniform) {q : ℕ} {g : (Fin q → ℕ) → ℕ}
    (hg : g ∈ circOfFamily F q) : InA0 g :=
  inA0_of_mem_circOfFamily (isFOUniform_of_isDlogtimeUniform hU) hg

/-- **Remark 27 (`ACDL_C = ACDL` for strict normal form and FO-uniform `F`)**. -/
theorem inACDL_of_inACDLWith_normal_foUniform {p : ℕ} {F : LayeredCircuitFam p}
    (hU : F.IsFOUniform) {q : ℕ} {f : (Fin q → ℕ) → ℕ}
    (hf : InACDLWith (circNormalOfFamily F) f) : InACDL f :=
  inODEAlg_elim_extra (fun hg ↦ inODEAlg_of_inA0 (inA0_of_mem_circNormalOfFamily hU hg)) hf

/-- **Remark 27 (`TCDL_C = TCDL*` for strict normal form and FO-uniform `F`)**. -/
theorem inTCDLStar_of_inTCDLWith_normal_foUniform {p : ℕ} {F : LayeredCircuitFam p}
    (hU : F.IsFOUniform) {q : ℕ} {f : (Fin q → ℕ) → ℕ}
    (hf : InTCDLWith (circNormalOfFamily F) f) : InTCDLStar f :=
  inODEAlg_elim_extra (fun hg ↦ inODEAlg_of_inA0 (inA0_of_mem_circNormalOfFamily hU hg)) hf

/-- **Remark 27 (`ACDL_C = ACDL` for Dlogtime-uniform `F`)**. -/
theorem inACDL_of_inACDLWith_dlogtimeUniform {p : ℕ} {F : LayeredCircuitFam p}
    (hU : F.IsDlogtimeUniform) {q : ℕ} {f : (Fin q → ℕ) → ℕ}
    (hf : InACDLWith (circOfFamily F) f) : InACDL f :=
  inACDL_of_inACDLWith_foUniform (isFOUniform_of_isDlogtimeUniform hU) hf

/-- **Remark 27 (`TCDL_C = TCDL*` for Dlogtime-uniform `F`)**. -/
theorem inTCDLStar_of_inTCDLWith_dlogtimeUniform {p : ℕ} {F : LayeredCircuitFam p}
    (hU : F.IsDlogtimeUniform) {q : ℕ} {f : (Fin q → ℕ) → ℕ}
    (hf : InTCDLWith (circOfFamily F) f) : InTCDLStar f :=
  inTCDLStar_of_inTCDLWith_foUniform (isFOUniform_of_isDlogtimeUniform hU) hf

/-- **Remark 27 (`ACDL_C = ACDL` for strict normal form and Dlogtime-uniform `F`)**. -/
theorem inACDL_of_inACDLWith_normal_dlogtimeUniform {p : ℕ} {F : LayeredCircuitFam p}
    (hU : F.IsDlogtimeUniform) {q : ℕ} {f : (Fin q → ℕ) → ℕ}
    (hf : InACDLWith (circNormalOfFamily F) f) : InACDL f :=
  inACDL_of_inACDLWith_normal_foUniform (isFOUniform_of_isDlogtimeUniform hU) hf

/-- **Remark 27 (`TCDL_C = TCDL*` for strict normal form and Dlogtime-uniform `F`)**. -/
theorem inTCDLStar_of_inTCDLWith_normal_dlogtimeUniform {p : ℕ} {F : LayeredCircuitFam p}
    (hU : F.IsDlogtimeUniform) {q : ℕ} {f : (Fin q → ℕ) → ℕ}
    (hf : InTCDLWith (circNormalOfFamily F) f) : InTCDLStar f :=
  inTCDLStar_of_inTCDLWith_normal_foUniform (isFOUniform_of_isDlogtimeUniform hU) hf

/-! ### Propositions 28 & 31 for Strict Normal-Form Oracles `{C, L₀ⁱⁿ, L₀¬}` -/

private theorem inODEAlg_normal_extraBin {hasMul : Bool} {mode : ODEMode} {p q : ℕ}
    {F : LayeredCircuitFam p} {g : (Fin 2 → ℕ) → ℕ}
    (hg : MemCircNormalOfFamily F g) {a b : (Fin q → ℕ) → ℕ}
    (ha : InODEAlg hasMul mode (circNormalOfFamily F) a)
    (hb : InODEAlg hasMul mode (circNormalOfFamily F) b) :
    InODEAlg hasMul mode (circNormalOfFamily F) (fun v ↦ g ![a v, b v]) :=
  inODEAlg_of_bin (op := fun x y ↦ g ![x, y]) (by
    convert InODEAlg.extraFn (hasMul := hasMul) (mode := mode)
      (extra := circNormalOfFamily F) hg using 1
    funext v; congr 1; funext i; fin_cases i <;> rfl) ha hb

private theorem inODEAlg_normal_extraTer {hasMul : Bool} {mode : ODEMode} {p q : ℕ}
    {F : LayeredCircuitFam p} {g : (Fin 3 → ℕ) → ℕ}
    (hg : MemCircNormalOfFamily F g) {a b c : (Fin q → ℕ) → ℕ}
    (ha : InODEAlg hasMul mode (circNormalOfFamily F) a)
    (hb : InODEAlg hasMul mode (circNormalOfFamily F) b)
    (hc : InODEAlg hasMul mode (circNormalOfFamily F) c) :
    InODEAlg hasMul mode (circNormalOfFamily F) (fun v ↦ g ![a v, b v, c v]) :=
  inODEAlg_of_ter (op := fun x y z ↦ g ![x, y, z]) (by
    convert InODEAlg.extraFn (hasMul := hasMul) (mode := mode)
      (extra := circNormalOfFamily F) hg using 1
    funext v; congr 1; funext i; fin_cases i <;> rfl) ha hb hc

/-- Inductive layer evaluation using ONLY `{circGate0In, circGate0Not, circEdge}` under strict
normal form (`NoConstTrue`, and either `IsACNormalForm` or `IsTCNormalForm` with `ode2Star`). -/
theorem inODEAlg_evalLayerFn_normal {p : ℕ} (F : LayeredCircuitFam p)
    {hasMul : Bool} {mode : ODEMode}
    (hnoT : F.NoConstTrue)
    (hcompat : F.IsACNormalForm ∨ (F.IsTCNormalForm ∧ mode = .ode2Star))
    (ℓ : ℕ) (hℓ : ℓ ≤ F.depth) :
    InODEAlg hasMul mode (circNormalOfFamily F) (evalLayerFn F ℓ) := by
  have hAnd : InODEAlg hasMul mode (circNormalOfFamily F)
      (fun v : Fin 2 → ℕ ↦ if sgNat (v 0) = 1 ∧ sgNat (v 1) = 1 then 1 else 0) :=
    inODEAlg_of_inA0 inCloteAlg_and01
  have hOr : InODEAlg hasMul mode (circNormalOfFamily F)
      (fun v : Fin 2 → ℕ ↦ if sgNat (v 0) = 1 ∨ sgNat (v 1) = 1 then 1 else 0) :=
    inODEAlg_of_inA0 inCloteAlg_or01
  let mkAnd : ∀ {q : ℕ} {a b : (Fin q → ℕ) → ℕ},
      InODEAlg hasMul mode (circNormalOfFamily F) a →
      InODEAlg hasMul mode (circNormalOfFamily F) b →
      InODEAlg hasMul mode (circNormalOfFamily F)
        (fun v ↦ if sgNat (a v) = 1 ∧ sgNat (b v) = 1 then 1 else 0) :=
    fun ha hb ↦ inODEAlg_of_bin (op := fun u v ↦ if sgNat u = 1 ∧ sgNat v = 1 then 1 else 0)
      hAnd ha hb
  let mkOr : ∀ {q : ℕ} {a b : (Fin q → ℕ) → ℕ},
      InODEAlg hasMul mode (circNormalOfFamily F) a →
      InODEAlg hasMul mode (circNormalOfFamily F) b →
      InODEAlg hasMul mode (circNormalOfFamily F)
        (fun v ↦ if sgNat (a v) = 1 ∨ sgNat (b v) = 1 then 1 else 0) :=
    fun ha hb ↦ inODEAlg_of_bin (op := fun u v ↦ if sgNat u = 1 ∨ sgNat v = 1 then 1 else 0)
      hOr ha hb
  let nWord : (Fin (p + 1) → ℕ) → ℕ := fun w ↦ argSum p (Fin.tail w)
  have hnWord : InODEAlg hasMul mode (circNormalOfFamily F) nWord :=
    InODEAlg.comp (gs := fun i w ↦ w i.succ) (inODEAlg_argSum p) (fun i ↦ .proj (p + 1) i.succ)
  let W_w : (Fin (p + 1) → ℕ) → ℕ := fun w ↦ widthWitness F.deg (nWord w)
  have hWw : InODEAlg hasMul mode (circNormalOfFamily F) W_w :=
    inODEAlg_of_un (inODEAlg_of_inA0 (inA0_widthWitness F.deg)) hnWord
  induction ℓ with
  | zero =>
    let W_pn : (Fin (p + 1) → ℕ) → ℕ := fun w ↦ alpha (p * binLen (nWord w))
    have hWpn : InODEAlg hasMul mode (circNormalOfFamily F) W_pn := by
      have hA0 : InA0 (fun u : Fin 1 → ℕ ↦ alpha (p * binLen (u 0))) := by
        have h := (inA0_arithTerm_len (fun u : Fin 1 → ℕ ↦ u 0) (.proj 1 0)
          finZeroElim (fun i ↦ i.elim0) (.mul (.const p) .nParam)).1
        convert h using 1; funext u; rfl
      exact inODEAlg_of_un (op := fun x ↦ alpha (p * binLen x)) (inODEAlg_of_inA0 hA0) hnWord
    let P_pos : ℕ → (Fin (p + 1) → ℕ) → ℕ := fun pos w ↦
      if sgNat (if sgNat (circGate0In F ![nWord w, w 0, pos]) = 1 ∧
            sgNat (encodeBitAt pos (Fin.tail w)) = 1 then 1 else 0) = 1 ∨
          sgNat (if sgNat (circGate0Not F ![nWord w, w 0, pos]) = 1 ∧
            sgNat (cosgNat (encodeBitAt pos (Fin.tail w))) = 1 then 1 else 0) = 1
      then 1 else 0
    have hP_pos : InODEAlg hasMul mode (circNormalOfFamily F)
        (fun z : Fin (p + 2) → ℕ ↦ P_pos (binLen (z 0)) (Fin.tail z)) := by
      have hpos : InODEAlg hasMul mode (circNormalOfFamily F)
          (fun z : Fin (p + 2) → ℕ ↦ binLen (z 0)) :=
        inODEAlg_of_un .binLen (.proj (p + 2) 0)
      have hnWz : InODEAlg hasMul mode (circNormalOfFamily F)
          (fun z : Fin (p + 2) → ℕ ↦ nWord (Fin.tail z)) :=
        InODEAlg.comp (gs := fun i z ↦ z i.succ) hnWord (fun i ↦ .proj (p + 2) i.succ)
      have hIn_z := inODEAlg_normal_extraTer MemCircNormalOfFamily.gate0In
        hnWz (.proj (p + 2) 1) hpos
      have hNot_z := inODEAlg_normal_extraTer MemCircNormalOfFamily.gate0Not
        hnWz (.proj (p + 2) 1) hpos
      have henc_z : InODEAlg hasMul mode (circNormalOfFamily F)
          (fun z : Fin (p + 2) → ℕ ↦ encodeBitAt (binLen (z 0)) (Fin.tail (Fin.tail z))) := by
        convert inODEAlg_comp_cons (inODEAlg_encodeBitAt p) hpos
          (fun i ↦ .proj (p + 2) i.succ.succ) using 1
        funext z; simp only [Fin.cons_zero, Fin.tail_cons]; rfl
      have hcosg_z : InODEAlg hasMul mode (circNormalOfFamily F)
          (fun z : Fin (p + 2) → ℕ ↦
            cosgNat (encodeBitAt (binLen (z 0)) (Fin.tail (Fin.tail z)))) :=
        inODEAlg_of_bin .sub (.constOne (p + 2)) (inODEAlg_of_un .sg henc_z)
      exact mkOr (mkAnd hIn_z henc_z) (mkAnd hNot_z hcosg_z)
    have hex := inODEAlg_exists_lt_binLen W_pn P_pos hWpn hP_pos
    convert hex using 1
    funext w; dsimp only [evalLayerFn, W_pn, nWord]; rw [binLen_alpha]
    set n := binLen (argSum p (Fin.tail w))
    by_cases ha : w 0 < (F.circ n).width
    · simp only [ha, ↓reduceDIte, LayeredCircuit.evalLayer]
      rcases (F.circ n).hgate0 ⟨w 0, ha⟩ with ⟨pos₀, hpos₀, hgk | hgk⟩ | ⟨val, hgk⟩
      · have heq_ex : (∃ j < p * n, sgNat (P_pos j w) = 1) ↔
            encodeArgs n (Fin.tail w) ⟨pos₀, hpos₀⟩ = true := by
          constructor
          · rintro ⟨j, hj, hsg⟩
            have hnot0 : circGate0Not F ![argSum p (Fin.tail w), w 0, j] = 0 := by
              simp [circGate0Not, n, ha, hgk]
            by_cases hjeq : j = pos₀
            · subst hjeq
              have hin1 : circGate0In F ![argSum p (Fin.tail w), w 0, j] = 1 := by
                simp [circGate0In, n, ha, hgk, hpos₀]
              dsimp only [P_pos, nWord] at hsg; rw [hin1, hnot0] at hsg
              simp only [sgNat, Nat.lt_irrefl, ↓reduceIte, zero_ne_one, false_and, or_false] at hsg
              dsimp only [encodeBitAt] at hsg
              cases hb : encodeArgs n (Fin.tail w) ⟨j, hpos₀⟩ <;>
                simp [n, hpos₀, hb] at hsg ⊢
            · have hin0 : circGate0In F ![argSum p (Fin.tail w), w 0, j] = 0 := by
                simp [circGate0In, n, ha, hgk, Ne.symm hjeq]
              dsimp only [P_pos, nWord] at hsg; rw [hin0, hnot0] at hsg; simp [sgNat] at hsg
          · intro htr
            refine ⟨pos₀, hpos₀, ?_⟩
            have hin1 : circGate0In F ![argSum p (Fin.tail w), w 0, pos₀] = 1 := by
              simp [circGate0In, n, ha, hgk, hpos₀]
            have heb1 : encodeBitAt pos₀ (Fin.tail w) = 1 := by
              simp [encodeBitAt, n, hpos₀, htr]
            dsimp only [P_pos, nWord]; rw [hin1, heb1]; simp [sgNat]
        simp only [hgk, hpos₀, ↓reduceDIte]
        by_cases htr : encodeArgs n (Fin.tail w) ⟨pos₀, hpos₀⟩ = true
        · have hyes := heq_ex.mpr htr; simp only [htr, eq_true hyes, ↓reduceIte]
        · have hno : ¬∃ j < p * n, sgNat (P_pos j w) = 1 := fun h ↦ htr (heq_ex.mp h)
          simp only [htr, eq_false hno, ↓reduceIte]; rfl
      · have heq_ex : (∃ j < p * n, sgNat (P_pos j w) = 1) ↔
            (!encodeArgs n (Fin.tail w) ⟨pos₀, hpos₀⟩) = true := by
          constructor
          · rintro ⟨j, hj, hsg⟩
            have hin0 : circGate0In F ![argSum p (Fin.tail w), w 0, j] = 0 := by
              simp [circGate0In, n, ha, hgk]
            by_cases hjeq : j = pos₀
            · subst hjeq
              have hnot1 : circGate0Not F ![argSum p (Fin.tail w), w 0, j] = 1 := by
                simp [circGate0Not, n, ha, hgk, hpos₀]
              dsimp only [P_pos, nWord] at hsg; rw [hin0, hnot1] at hsg
              simp only [sgNat, Nat.lt_irrefl, ↓reduceIte, zero_ne_one, false_and, false_or] at hsg
              dsimp only [encodeBitAt, cosgNat] at hsg
              cases hb : encodeArgs n (Fin.tail w) ⟨j, hpos₀⟩ <;>
                simp [n, hpos₀, hb, sgNat] at hsg ⊢
            · have hnot0 : circGate0Not F ![argSum p (Fin.tail w), w 0, j] = 0 := by
                simp [circGate0Not, n, ha, hgk, Ne.symm hjeq]
              dsimp only [P_pos, nWord] at hsg; rw [hin0, hnot0] at hsg; simp [sgNat] at hsg
          · intro htr
            refine ⟨pos₀, hpos₀, ?_⟩
            have hnot1 : circGate0Not F ![argSum p (Fin.tail w), w 0, pos₀] = 1 := by
              simp [circGate0Not, n, ha, hgk, hpos₀]
            have hbf : encodeArgs n (Fin.tail w) ⟨pos₀, hpos₀⟩ = false := by
              cases hb : encodeArgs n (Fin.tail w) ⟨pos₀, hpos₀⟩ <;> simp [hb] at htr ⊢
            have heb0 : cosgNat (encodeBitAt pos₀ (Fin.tail w)) = 1 := by
              simp [encodeBitAt, n, hpos₀, hbf, cosgNat, sgNat]
            dsimp only [P_pos, nWord]; rw [hnot1, heb0]; simp [sgNat]
        simp only [hgk, hpos₀, ↓reduceDIte]
        by_cases htr : (!encodeArgs n (Fin.tail w) ⟨pos₀, hpos₀⟩) = true
        · have hyes := heq_ex.mpr htr; simp only [htr, eq_true hyes, ↓reduceIte]
        · have hno : ¬∃ j < p * n, sgNat (P_pos j w) = 1 := fun h ↦ htr (heq_ex.mp h)
          simp only [htr, eq_false hno, ↓reduceIte]; rfl
      · have hvalf : val = false := by
          cases val
          · rfl
          · exact absurd hgk (hnoT n ⟨w 0, ha⟩)
        subst hvalf
        have hno : ¬∃ j < p * n, sgNat (P_pos j w) = 1 := by
          rintro ⟨j, _, hsg⟩
          have hin0 : circGate0In F ![argSum p (Fin.tail w), w 0, j] = 0 := by
            simp [circGate0In, n, ha, hgk]
          have hnot0 : circGate0Not F ![argSum p (Fin.tail w), w 0, j] = 0 := by
            simp [circGate0Not, n, ha, hgk]
          dsimp only [P_pos, nWord] at hsg; rw [hin0, hnot0] at hsg; simp [sgNat] at hsg
        simp only [hgk, eq_false hno, ↓reduceIte]; rfl
    · have hno : ¬∃ j < p * n, sgNat (P_pos j w) = 1 := by
        rintro ⟨j, _, hsg⟩
        have hin0 : circGate0In F ![argSum p (Fin.tail w), w 0, j] = 0 := by
          simp [circGate0In, n, ha]
        have hnot0 : circGate0Not F ![argSum p (Fin.tail w), w 0, j] = 0 := by
          simp [circGate0Not, n, ha]
        dsimp only [P_pos, nWord] at hsg; rw [hin0, hnot0] at hsg; simp [sgNat] at hsg
      simp only [ha, ↓reduceDIte, eq_false hno, ↓reduceIte]
  | succ ℓ ih =>
    have hℓ_lt : ℓ < F.depth := hℓ
    have ih' := ih (Nat.le_of_lt hℓ_lt)
    let e : Fin F.depth := ⟨ℓ, hℓ_lt⟩
    have hedge_z := inODEAlg_normal_extraTer (MemCircNormalOfFamily.edge e)
      (InODEAlg.comp (gs := fun i z ↦ z i.succ) hnWord (fun i ↦ .proj (p + 2) i.succ))
      (inODEAlg_of_un .binLen (.proj (p + 2) 0)) (.proj (p + 2) 1)
    have hevalPrev_z : InODEAlg hasMul mode (circNormalOfFamily F)
        (fun z : Fin (p + 2) → ℕ ↦
          evalLayerFn F ℓ (Fin.cons (binLen (z 0)) (Fin.tail (Fin.tail z)))) :=
      inODEAlg_comp_cons ih' (inODEAlg_of_un .binLen (.proj (p + 2) 0))
        (fun i ↦ .proj (p + 2) i.succ.succ)
    have hltW : InODEAlg hasMul mode (circNormalOfFamily F)
        (fun w : Fin (p + 1) → ℕ ↦ if w 0 < binLen (W_w w) then 1 else 0) :=
      inODEAlg_of_ltNat (.proj (p + 1) 0) (inODEAlg_of_un .binLen hWw)
    rcases hcompat with hAC | ⟨hTC, hstar⟩
    · by_cases heven : ℓ % 2 = 0
      · let P_or : ℕ → (Fin (p + 1) → ℕ) → ℕ := fun a w ↦
          if sgNat (circEdge F e ![nWord w, a, w 0]) = 1 ∧
              sgNat (evalLayerFn F ℓ (Fin.cons a (Fin.tail w))) = 1
          then 1 else 0
        have hP_or : InODEAlg hasMul mode (circNormalOfFamily F)
            (fun z : Fin (p + 2) → ℕ ↦ P_or (binLen (z 0)) (Fin.tail z)) :=
          mkAnd hedge_z hevalPrev_z
        let orVal : (Fin (p + 1) → ℕ) → ℕ := fun w ↦
          if ∃ a < binLen (W_w w), sgNat (P_or a w) = 1 then 1 else 0
        have horVal := inODEAlg_exists_lt_binLen W_w P_or hWw hP_or
        have hres := inODEAlg_of_if hltW (.constZero (p + 1)) horVal
        convert hres using 1
        funext w; dsimp only [evalLayerFn]; set n := binLen (nWord w)
        have hW_eq : binLen (W_w w) = (F.circ n).width := by
          dsimp only [W_w]; rw [binLen_widthWitness, F.hwidth n]
        by_cases hb : w 0 < (F.circ n).width
        · have hℓd : ℓ < (F.circ n).depth := (F.hdepth n).symm ▸ hℓ_lt
          have hgl := (hAC n).2 ⟨ℓ, hℓd⟩ ⟨w 0, hb⟩
          simp only [heven, ↓reduceIte] at hgl
          simp only [hb, ↓reduceDIte, LayeredCircuit.evalLayer, hℓd, hgl, decide_eq_true_eq]
          have hW_lt : w 0 < binLen (W_w w) := hW_eq ▸ hb
          simp only [hW_lt, ↓reduceIte, one_ne_zero]
          rw [hW_eq]
          congr 1; apply propext; constructor
          · rintro ⟨a, hedge, hev⟩
            refine ⟨a.1, a.2, ?_⟩
            have he1 : circEdge F e ![nWord w, a.1, w 0] = 1 := by
              simp [circEdge, e, n, a.2, hb, hedge]
            have hv1 : evalLayerFn F ℓ (Fin.cons a.1 (Fin.tail w)) = 1 := by
              rw [evalLayerFn_cons]; simp [n, nWord, a.2, hev]
            simp [P_or, he1, hv1, sgNat]
          · rintro ⟨a, ha, hsg⟩
            by_cases hc : sgNat (circEdge F e ![nWord w, a, w 0]) = 1 ∧
                sgNat (evalLayerFn F ℓ (Fin.cons a (Fin.tail w))) = 1
            · refine ⟨⟨a, ha⟩, ?_, ?_⟩
              · have h1 := hc.1
                cases hed : (F.circ n).edge ⟨ℓ, hℓd⟩ ⟨a, ha⟩ ⟨w 0, hb⟩
                · simp [circEdge, e, n, ha, hb, hed, sgNat] at h1
                · rfl
              · have h2 := hc.2
                rw [evalLayerFn_cons] at h2
                cases hev : (F.circ n).evalLayer (encodeArgs n (Fin.tail w)) ℓ ⟨a, ha⟩ <;>
                  simp [n, nWord, ha, hev, sgNat] at h2 ⊢
            · simp only [P_or, eq_false hc, ↓reduceIte] at hsg; simp [sgNat] at hsg
        · have hW_not : ¬(w 0 < binLen (W_w w)) := hW_eq ▸ hb
          simp [hb, hW_not]
      · let P_and : ℕ → (Fin (p + 1) → ℕ) → ℕ := fun a w ↦
          if circEdge F e ![nWord w, a, w 0] = 0 then 1
          else evalLayerFn F ℓ (Fin.cons a (Fin.tail w))
        have hP_and : InODEAlg hasMul mode (circNormalOfFamily F)
            (fun z : Fin (p + 2) → ℕ ↦ P_and (binLen (z 0)) (Fin.tail z)) :=
          inODEAlg_of_if hedge_z (.constOne (p + 2)) hevalPrev_z
        let andVal : (Fin (p + 1) → ℕ) → ℕ := fun w ↦
          if ∀ a < binLen (W_w w), sgNat (P_and a w) = 1 then 1 else 0
        have handVal := inODEAlg_forall_lt_binLen W_w P_and hWw hP_and
        have hres := inODEAlg_of_if hltW (.constZero (p + 1)) handVal
        convert hres using 1
        funext w; dsimp only [evalLayerFn]; set n := binLen (nWord w)
        have hW_eq : binLen (W_w w) = (F.circ n).width := by
          dsimp only [W_w]; rw [binLen_widthWitness, F.hwidth n]
        by_cases hb : w 0 < (F.circ n).width
        · have hℓd : ℓ < (F.circ n).depth := (F.hdepth n).symm ▸ hℓ_lt
          have hgl := (hAC n).2 ⟨ℓ, hℓd⟩ ⟨w 0, hb⟩
          simp only [heven, ↓reduceIte] at hgl
          simp only [hb, ↓reduceDIte, LayeredCircuit.evalLayer, hℓd, hgl, decide_eq_true_eq]
          have hW_lt : w 0 < binLen (W_w w) := hW_eq ▸ hb
          simp only [hW_lt, ↓reduceIte, one_ne_zero]
          rw [hW_eq]
          congr 1; apply propext; constructor
          · intro h a ha
            by_cases hedge : (F.circ n).edge ⟨ℓ, hℓd⟩ ⟨a, ha⟩ ⟨w 0, hb⟩ = true
            · have he1 : circEdge F e ![nWord w, a, w 0] = 1 := by
                simp [circEdge, e, n, ha, hb, hedge]
              have hev := h ⟨a, ha⟩ hedge
              dsimp only [P_and]; rw [he1, evalLayerFn_cons]; simp [n, nWord, ha, hev, sgNat]
            · have he0 : circEdge F e ![nWord w, a, w 0] = 0 := by
                simp [circEdge, e, n, ha, hb, hedge]
              simp [P_and, he0, sgNat]
          · intro h a hedge
            have h1 := h a.1 a.2
            have he1 : circEdge F e ![nWord w, a.1, w 0] = 1 := by
              simp [circEdge, e, n, a.2, hb, hedge]
            dsimp only [P_and] at h1
            rw [he1, evalLayerFn_cons] at h1
            simp only [one_ne_zero, ↓reduceIte] at h1
            cases hev : (F.circ n).evalLayer (encodeArgs n (Fin.tail w)) ℓ a <;>
              simp [n, nWord, a.2, hev, sgNat] at h1 ⊢
        · have hW_not : ¬(w 0 < binLen (W_w w)) := hW_eq ▸ hb
          simp [hb, hW_not]
    · subst hstar
      by_cases hm0 : ℓ % 3 = 0
      · let P_or : ℕ → (Fin (p + 1) → ℕ) → ℕ := fun a w ↦
          if sgNat (circEdge F e ![nWord w, a, w 0]) = 1 ∧
              sgNat (evalLayerFn F ℓ (Fin.cons a (Fin.tail w))) = 1
          then 1 else 0
        have hP_or : InODEAlg hasMul .ode2Star (circNormalOfFamily F)
            (fun z : Fin (p + 2) → ℕ ↦ P_or (binLen (z 0)) (Fin.tail z)) :=
          mkAnd hedge_z hevalPrev_z
        let orVal : (Fin (p + 1) → ℕ) → ℕ := fun w ↦
          if ∃ a < binLen (W_w w), sgNat (P_or a w) = 1 then 1 else 0
        have horVal := inODEAlg_exists_lt_binLen W_w P_or hWw hP_or
        have hres := inODEAlg_of_if hltW (.constZero (p + 1)) horVal
        convert hres using 1
        funext w; dsimp only [evalLayerFn]; set n := binLen (nWord w)
        have hW_eq : binLen (W_w w) = (F.circ n).width := by
          dsimp only [W_w]; rw [binLen_widthWitness, F.hwidth n]
        by_cases hb : w 0 < (F.circ n).width
        · have hℓd : ℓ < (F.circ n).depth := (F.hdepth n).symm ▸ hℓ_lt
          have hgl := (hTC n).2 ⟨ℓ, hℓd⟩ ⟨w 0, hb⟩
          simp only [hm0, ↓reduceIte] at hgl
          simp only [hb, ↓reduceDIte, LayeredCircuit.evalLayer, hℓd, hgl, decide_eq_true_eq]
          have hW_lt : w 0 < binLen (W_w w) := hW_eq ▸ hb
          simp only [hW_lt, ↓reduceIte, one_ne_zero]
          rw [hW_eq]
          congr 1; apply propext; constructor
          · rintro ⟨a, hedge, hev⟩
            refine ⟨a.1, a.2, ?_⟩
            have he1 : circEdge F e ![nWord w, a.1, w 0] = 1 := by
              simp [circEdge, e, n, a.2, hb, hedge]
            have hv1 : evalLayerFn F ℓ (Fin.cons a.1 (Fin.tail w)) = 1 := by
              rw [evalLayerFn_cons]; simp [n, nWord, a.2, hev]
            simp [P_or, he1, hv1, sgNat]
          · rintro ⟨a, ha, hsg⟩
            by_cases hc : sgNat (circEdge F e ![nWord w, a, w 0]) = 1 ∧
                sgNat (evalLayerFn F ℓ (Fin.cons a (Fin.tail w))) = 1
            · refine ⟨⟨a, ha⟩, ?_, ?_⟩
              · have h1 := hc.1
                cases hed : (F.circ n).edge ⟨ℓ, hℓd⟩ ⟨a, ha⟩ ⟨w 0, hb⟩
                · simp [circEdge, e, n, ha, hb, hed, sgNat] at h1
                · rfl
              · have h2 := hc.2
                rw [evalLayerFn_cons] at h2
                cases hev : (F.circ n).evalLayer (encodeArgs n (Fin.tail w)) ℓ ⟨a, ha⟩ <;>
                  simp [n, nWord, ha, hev, sgNat] at h2 ⊢
            · simp only [P_or, eq_false hc, ↓reduceIte] at hsg; simp [sgNat] at hsg
        · have hW_not : ¬(w 0 < binLen (W_w w)) := hW_eq ▸ hb
          simp [hb, hW_not]
      · by_cases hm1 : ℓ % 3 = 1
        · let P_and : ℕ → (Fin (p + 1) → ℕ) → ℕ := fun a w ↦
            if circEdge F e ![nWord w, a, w 0] = 0 then 1
            else evalLayerFn F ℓ (Fin.cons a (Fin.tail w))
          have hP_and : InODEAlg hasMul .ode2Star (circNormalOfFamily F)
              (fun z : Fin (p + 2) → ℕ ↦ P_and (binLen (z 0)) (Fin.tail z)) :=
            inODEAlg_of_if hedge_z (.constOne (p + 2)) hevalPrev_z
          let andVal : (Fin (p + 1) → ℕ) → ℕ := fun w ↦
            if ∀ a < binLen (W_w w), sgNat (P_and a w) = 1 then 1 else 0
          have handVal := inODEAlg_forall_lt_binLen W_w P_and hWw hP_and
          have hres := inODEAlg_of_if hltW (.constZero (p + 1)) handVal
          convert hres using 1
          funext w; dsimp only [evalLayerFn]; set n := binLen (nWord w)
          have hW_eq : binLen (W_w w) = (F.circ n).width := by
            dsimp only [W_w]; rw [binLen_widthWitness, F.hwidth n]
          by_cases hb : w 0 < (F.circ n).width
          · have hℓd : ℓ < (F.circ n).depth := (F.hdepth n).symm ▸ hℓ_lt
            have hgl : (F.circ n).gateLayer ⟨ℓ, hℓd⟩ ⟨w 0, hb⟩ = .and := by
              simpa [hm0, hm1] using (hTC n).2 ⟨ℓ, hℓd⟩ ⟨w 0, hb⟩
            simp only [hb, ↓reduceDIte, LayeredCircuit.evalLayer, hℓd, hgl, decide_eq_true_eq]
            have hW_lt : w 0 < binLen (W_w w) := hW_eq ▸ hb
            simp only [hW_lt, ↓reduceIte, one_ne_zero]
            rw [hW_eq]
            congr 1; apply propext; constructor
            · intro h a ha
              by_cases hedge : (F.circ n).edge ⟨ℓ, hℓd⟩ ⟨a, ha⟩ ⟨w 0, hb⟩ = true
              · have he1 : circEdge F e ![nWord w, a, w 0] = 1 := by
                  simp [circEdge, e, n, ha, hb, hedge]
                have hev := h ⟨a, ha⟩ hedge
                dsimp only [P_and]; rw [he1, evalLayerFn_cons]; simp [n, nWord, ha, hev, sgNat]
              · have he0 : circEdge F e ![nWord w, a, w 0] = 0 := by
                  simp [circEdge, e, n, ha, hb, hedge]
                simp [P_and, he0, sgNat]
            · intro h a hedge
              have h1 := h a.1 a.2
              have he1 : circEdge F e ![nWord w, a.1, w 0] = 1 := by
                simp [circEdge, e, n, a.2, hb, hedge]
              dsimp only [P_and] at h1
              rw [he1, evalLayerFn_cons] at h1
              simp only [one_ne_zero, ↓reduceIte] at h1
              cases hev : (F.circ n).evalLayer (encodeArgs n (Fin.tail w)) ℓ a <;>
                simp [n, nWord, a.2, hev, sgNat] at h1 ⊢
          · have hW_not : ¬(w 0 < binLen (W_w w)) := hW_eq ▸ hb
            simp [hb, hW_not]
        · let edgeH : (Fin (p + 2) → ℕ) → ℕ :=
            fun z ↦ circEdge F e ![nWord (Fin.tail z), z 0, z 1]
          have hedgeH : InODEAlg hasMul .ode2Star (circNormalOfFamily F) edgeH :=
            inODEAlg_normal_extraTer (MemCircNormalOfFamily.edge e)
              (InODEAlg.comp (gs := fun i z ↦ z i.succ) hnWord (fun i ↦ .proj (p + 2) i.succ))
              (.proj (p + 2) 0) (.proj (p + 2) 1)
          let degFn : (Fin (p + 1) → ℕ) → ℕ := fun w ↦
            ∑ a ∈ Finset.range (binLen (W_w w)), edgeH (Fin.cons a w)
          have hdegFn : InODEAlg hasMul .ode2Star (circNormalOfFamily F) degFn :=
            inODEAlg_iterSum_le1 (Or.inl rfl) W_w edgeH hWw hedgeH
              (fun _ ↦ by dsimp only [edgeH, circEdge]; split_ifs <;> omega)
          let evalPrevH : (Fin (p + 2) → ℕ) → ℕ :=
            fun z ↦ evalLayerFn F ℓ (Fin.cons (z 0) (Fin.tail (Fin.tail z)))
          have hevalPrevH : InODEAlg hasMul .ode2Star (circNormalOfFamily F) evalPrevH :=
            inODEAlg_comp_cons ih' (.proj (p + 2) 0) (fun i ↦ .proj (p + 2) i.succ.succ)
          let orH : (Fin (p + 2) → ℕ) → ℕ := fun z ↦
            if sgNat (edgeH z) = 1 ∧ sgNat (evalPrevH z) = 1 then 1 else 0
          have horH : InODEAlg hasMul .ode2Star (circNormalOfFamily F) orH :=
            mkAnd hedgeH hevalPrevH
          let onesFn : (Fin (p + 1) → ℕ) → ℕ := fun w ↦
            ∑ a ∈ Finset.range (binLen (W_w w)), orH (Fin.cons a w)
          have honesFn : InODEAlg hasMul .ode2Star (circNormalOfFamily F) onesFn :=
            inODEAlg_iterSum_le1 (Or.inl rfl) W_w orH hWw horH
              (fun _ ↦ by dsimp [orH]; split_ifs <;> omega)
          let majVal : (Fin (p + 1) → ℕ) → ℕ := fun w ↦
            sgNat ((onesFn w + onesFn w) - degFn w)
          have hmajVal : InODEAlg hasMul .ode2Star (circNormalOfFamily F) majVal :=
            inODEAlg_of_un .sg (inODEAlg_of_bin .sub (inODEAlg_of_bin .add honesFn honesFn) hdegFn)
          have hres := inODEAlg_of_if hltW (.constZero (p + 1)) hmajVal
          convert hres using 1
          funext w; dsimp only [evalLayerFn]; set n := binLen (nWord w)
          have hW_eq : binLen (W_w w) = (F.circ n).width := by
            dsimp only [W_w]; rw [binLen_widthWitness, F.hwidth n]
          by_cases hb : w 0 < (F.circ n).width
          · have hℓd : ℓ < (F.circ n).depth := (F.hdepth n).symm ▸ hℓ_lt
            have hgl : (F.circ n).gateLayer ⟨ℓ, hℓd⟩ ⟨w 0, hb⟩ = .maj := by
              simpa [hm0, hm1] using (hTC n).2 ⟨ℓ, hℓd⟩ ⟨w 0, hb⟩
            simp only [hb, ↓reduceDIte, LayeredCircuit.evalLayer, hℓd, hgl]
            have hW_lt : w 0 < binLen (W_w w) := hW_eq ▸ hb
            simp only [hW_lt, ↓reduceIte, one_ne_zero]
            dsimp only [majVal, degFn, onesFn]; rw [hW_eq]
            let inputs := (Finset.univ : Finset (Fin (F.circ n).width)).filter
              (fun a ↦ (F.circ n).edge ⟨ℓ, hℓd⟩ a ⟨w 0, hb⟩ = true)
            let ones := inputs.filter
              (fun a ↦ (F.circ n).evalLayer (encodeArgs n (Fin.tail w)) ℓ a = true)
            have hdeg_eq : (∑ a ∈ Finset.range (F.circ n).width,
                edgeH (Fin.cons a w)) = inputs.card := by
              rw [← Fin.sum_univ_eq_sum_range (fun a ↦ edgeH (Fin.cons a w))]
              calc ∑ a : Fin (F.circ n).width, edgeH (Fin.cons a.1 w)
                  = ∑ a : Fin (F.circ n).width,
                      if (F.circ n).edge ⟨ℓ, hℓd⟩ a ⟨w 0, hb⟩ = true then 1 else 0 := by
                    refine Finset.sum_congr rfl fun a _ ↦ ?_
                    dsimp only [edgeH]; rw [Fin.tail_cons, Fin.cons_zero, Fin.cons_one]
                    cases hed : (F.circ n).edge ⟨ℓ, hℓd⟩ a ⟨w 0, hb⟩ <;>
                      simp [circEdge, e, n, a.2, hb, hed]
                _ = inputs.card := by simp [inputs, Finset.sum_boole]
            have hones_eq : (∑ a ∈ Finset.range (F.circ n).width,
                orH (Fin.cons a w)) = ones.card := by
              rw [← Fin.sum_univ_eq_sum_range (fun a ↦ orH (Fin.cons a w))]
              calc ∑ a : Fin (F.circ n).width, orH (Fin.cons a.1 w)
                  = ∑ a : Fin (F.circ n).width,
                      if (F.circ n).edge ⟨ℓ, hℓd⟩ a ⟨w 0, hb⟩ = true ∧
                        (F.circ n).evalLayer (encodeArgs n (Fin.tail w)) ℓ a = true
                      then 1 else 0 := by
                    refine Finset.sum_congr rfl fun a _ ↦ ?_
                    dsimp only [orH, edgeH, evalPrevH]
                    simp only [Fin.tail_cons, Fin.cons_zero, Fin.cons_one, evalLayerFn_cons]
                    cases hed : (F.circ n).edge ⟨ℓ, hℓd⟩ a ⟨w 0, hb⟩ <;>
                      cases hev : (F.circ n).evalLayer (encodeArgs n (Fin.tail w)) ℓ a <;>
                      simp [circEdge, e, n, nWord, a.2, hb, hed, hev, sgNat]
                _ = ones.card := by
                    simp only [Finset.sum_boole, Nat.cast_id]
                    congr 1; ext a; simp [ones, inputs]
            rw [hdeg_eq, hones_eq]
            change (if decide (inputs.card < 2 * ones.card) = true then 1 else 0) =
              sgNat (ones.card + ones.card - inputs.card)
            dsimp only [sgNat]
            by_cases hlt : inputs.card < 2 * ones.card
            · have hpos : 0 < ones.card + ones.card - inputs.card := by omega
              simp [hlt, hpos]
            · have hnot : ¬(0 < ones.card + ones.card - inputs.card) := by omega
              simp [hlt, hnot]
          · have hW_not : ¬(w 0 < binLen (W_w w)) := hW_eq ▸ hb
            simp [hb, hW_not]

/-- Unified direct completeness for strict normal-form circuits over `{C, L₀ⁱⁿ, L₀¬}`. -/
theorem inODEAlg_of_computes_normal {p : ℕ} (F : LayeredCircuitFam p)
    {hasMul : Bool} {mode : ODEMode}
    (hnoT : F.NoConstTrue) (hfull : F.FullOutput)
    (hcompat : F.IsACNormalForm ∨ (F.IsTCNormalForm ∧ mode = .ode2Star))
    {f : (Fin p → ℕ) → ℕ} (hcomp : F.Computes f) :
    InODEAlg hasMul mode (circNormalOfFamily F) f := by
  have hevalD := inODEAlg_evalLayerFn_normal (hasMul := hasMul) (mode := mode)
    F hnoT hcompat F.depth le_rfl
  let W_v : (Fin p → ℕ) → ℕ := fun v ↦ widthWitness F.deg (argSum p v)
  have hWv : InODEAlg hasMul mode (circNormalOfFamily F) W_v :=
    inODEAlg_of_un (inODEAlg_of_inA0 (inA0_widthWitness F.deg)) (inODEAlg_argSum p)
  have houtBit : InODEAlg hasMul mode (circNormalOfFamily F)
      (fun w : Fin (p + 1) → ℕ ↦ evalLayerFn F F.depth (Fin.cons (binLen (w 0)) (Fin.tail w))) :=
    inODEAlg_comp_cons hevalD (inODEAlg_of_un .binLen (.proj (p + 1) 0))
      (fun i ↦ .proj (p + 1) i.succ)
  have hba := inODEAlg_bitAssemble W_v (fun t v ↦ evalLayerFn F F.depth (Fin.cons t v))
    hWv houtBit (fun _ _ ↦ evalLayerFn_le_one F F.depth _)
  convert hba using 1
  funext v; set n := binLen (argSum p v)
  have hf := hcomp n v (fun i ↦ binLen_le_binLen_argSum v i)
  rw [← hf]; dsimp only [W_v, LayeredCircuit.evalNat]
  rw [binLen_widthWitness, ← F.hwidth n, ← hfull n]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hto : t < (F.circ n).outWidth := Finset.mem_range.mp ht
  have htw : t < (F.circ n).width := lt_of_lt_of_le hto (F.circ n).hout_le
  rw [evalLayerFn_cons]
  dsimp only [LayeredCircuit.evalOutBit]
  simp only [hto, ↓reduceDIte, F.hdepth n, n, htw]

/-- **Proposition 28 (Strict Normal Form `ACDL_C`)**: every function computed by a strict
normal-form `FAC⁰` circuit family `F` belongs to `ACDL_F` over `{C, L₀ⁱⁿ, L₀¬}`. -/
theorem inACDLWith_normal_of_computes {p : ℕ} {F : LayeredCircuitFam p}
    (hN : F.IsStrictACNormalForm) {f : (Fin p → ℕ) → ℕ} (hcomp : F.Computes f) :
    InACDLWith (circNormalOfFamily F) f :=
  inODEAlg_of_computes_normal F hN.2.1 hN.2.2 (Or.inl hN.1) hcomp

/-- **Proposition 31 (Strict Normal Form `TCDL_C`)**: every function computed by a strict
normal-form `FTC⁰` circuit family `F` belongs to `TCDL_F` over `{C, L₀ⁱⁿ, L₀¬}`. -/
theorem inTCDLWith_normal_of_computes {p : ℕ} {F : LayeredCircuitFam p}
    (hN : F.IsStrictTCNormalForm) {f : (Fin p → ℕ) → ℕ} (hcomp : F.Computes f) :
    InTCDLWith (circNormalOfFamily F) f :=
  inODEAlg_of_computes_normal F hN.2.1 hN.2.2 (Or.inr ⟨hN.1, rfl⟩) hcomp


end Papers.lipics_mfcs_2024_10
