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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
public import Papers.arxiv_2403_09994.EvalPerm
public import Papers.arxiv_2403_09994.FredkinStop
public import Papers.arxiv_2403_09994.PPInYQPStarHelpers
public import Papers.arxiv_2403_09994.TestOneBridge

import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Circuit Bridges for `PP ⊆ BQP/qpoly → PP ⊆ YQP*`

Standalone quantum-circuit bridge lemmas connecting `EvalPerm`, `FredkinStop`, and Stage-2
Lipton–CRT evaluation:

* `advSwap_evalPerm_acc`: translates `EvalPerm` measurement accuracy into `queryOp` operator
  disturbance after wire-relabeling `advSwap`.
* `stage1_shift_factorization`: factors the shifted input-oblivious Stage-1 acceptance map of `Y`
  into `embedState (blockEmb n _)` applied to the local `Stage1Layout` accepted vector.
* `eval_stage2_lower_bound`: evaluates the Stage-2 Hadamard + `M_q`-query + classical-decoder
  circuit and bounds the target output probability below by the uniform average of honest-transcript
  `applySeq` norm squares.
-/

public section

namespace Papers.arxiv_2403_09994

open Cslib Cslib.Complexity Cslib.Quantum Cslib.Quantum.GateCode Finset
open PaperLib PaperLib.Computability PaperLib.Computability.Complexity
  PaperLib.Computability.Quantum
open _root_.Turing.MultiTapeTM (ofBits)

private lemma norm_smul_sqrt_inv_pow_pp {W : ℕ} (k : ℕ) (u : Qubits W) :
    ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k • u‖ ^ 2 = ((2 : ℝ) ^ k)⁻¹ * ‖u‖ ^ 2 := by
  rw [norm_smul, mul_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    inv_pow, inv_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (by norm_num)]

/-! ### 1. Advice-block relabeling (`advSwap`) accuracy bridge -/

/-- Translates `EvalPerm` output error bound into `queryOp` disturbance after `advSwap` relabeling
of the advice register to wire `0`. -/
theorem advSwap_evalPerm_acc {W_H advBase advLen inBase outBase bP inLen : ℕ}
    (hb1 : advBase + advLen ≤ inBase) (hb2 : inBase + inLen ≤ outBase) (hb3 : outBase + bP ≤ W_H)
    {gs_eval : List GateCode} (hgs_wf : ∀ g ∈ gs_eval, WellFormed W_H g)
    {Ψ_honest : Qubits advLen} (hΨ : ‖Ψ_honest‖ = 1)
    {inBits : List Bool} (hin_len : inBits.length = inLen)
    (yTrue : Fin bP → Bool) {ε : ℝ}
    (hacc :
      let eAdv : Fin advLen ↪ Fin W_H := blockEmb advBase (by omega)
      let bg : Fin W_H → Bool := fun w ↦
        if inBase ≤ w.val ∧ w.val < inBase + inLen then inBits.getD (w.val - inBase) false
        else false
      measureProb (Circuit.eval (Circuit.ofCodes W_H gs_eval) (embedState eAdv bg Ψ_honest))
        (univ.filter fun y : Fin W_H → Bool ↦
          ¬ ∀ j : Fin bP, y ⟨outBase + j.val, by omega⟩ = yTrue j) ≤ ε) :
    let gs_H := gs_eval.map (relabelGate (advSwap advBase advLen))
    let Φ₀ : Qubits W_H := embedState (blockEmb 0 (by omega)) (fun _ ↦ false) Ψ_honest
    ‖queryOp W_H inBase outBase bP gs_H hb3 inBits yTrue Φ₀ - Φ₀‖ ≤ Real.sqrt ε := by
  intro gs_H Φ₀
  let fSwap : Fin W_H → Fin W_H := fun i ↦ ⟨advSwap advBase advLen i.val, advSwap_lt (by omega) i.2⟩
  have hfSwap_inj : Function.Injective fSwap :=
    fun a b hab ↦ Fin.ext (advSwap_inj (congrArg Fin.val hab))
  let eSwap : Fin W_H ≃ Fin W_H :=
    Equiv.ofBijective fSwap (Finite.injective_iff_bijective.mp hfSwap_inj)
  have heSwap_apply (i : Fin W_H) : (eSwap i).val = advSwap advBase advLen i.val := rfl
  have hof : Circuit.ofCodes W_H gs_H = (Circuit.ofCodes W_H gs_eval).mapWires eSwap.toEmbedding :=
    ofCodes_map_relabelGate eSwap.toEmbedding (fun _ ↦ rfl) hgs_wf
  let eAdv : Fin advLen ↪ Fin W_H := blockEmb advBase (by omega)
  let bg : Fin W_H → Bool := fun w ↦
    if inBase ≤ w.val ∧ w.val < inBase + inLen then inBits.getD (w.val - inBase) false else false
  have heSwap_adv (i : Fin advLen) : eSwap (eAdv i) = ⟨i.val, by have := i.2; omega⟩ :=
    Fin.ext (by rw [heSwap_apply, blockEmb_apply_val, Nat.add_comm]; exact advSwap_adv i.2)
  have heSwap_ge (q : Fin W_H) (hq : advBase + advLen ≤ q.val) : eSwap q = q :=
    Fin.ext (by rw [heSwap_apply]; exact advSwap_of_ge hq)
  have hXin_eq :
      Circuit.eval (Circuit.ofCodes W_H (xorInCodes inBase inBits)) Φ₀ =
        embedState eSwap.toEmbedding (fun _ ↦ false) (embedState eAdv bg Ψ_honest) := by
    have hcl : IsClassical W_H (xorInCodes inBase inBits) :=
      isClassical_xorInCodes (by omega)
    dsimp only [Φ₀]
    rw [← sum_smul_ket Ψ_honest]
    simp only [map_sum, map_smul, embedState_ket, Circuit.eval_ofCodes_ket hcl]
    refine Finset.sum_congr rfl fun z _ ↦ congrArg (Ψ_honest.ofLp z • ket ·) ?_
    refine funext_readBit fun c ↦ ?_
    rw [readBit_classicalRun_xorInCodes (by omega), hin_len]
    by_cases hcW : c < W_H
    · rw [readBit_of_lt _ hcW, readBit_of_lt _ hcW]
      have hc_eq : (⟨c, hcW⟩ : Fin W_H) = eSwap.toEmbedding (eSwap.symm ⟨c, hcW⟩) := by
        simp [Equiv.toEmbedding_apply]
      conv_rhs => rw [hc_eq, glue_apply_emb]
      by_cases hc_adv : c < advLen
      · have h1 : (⟨c, hcW⟩ : Fin W_H) = blockEmb 0 (by omega) ⟨c, hc_adv⟩ := Fin.ext (by simp)
        have h2 : eSwap.symm ⟨c, hcW⟩ = eAdv ⟨c, hc_adv⟩ :=
          eSwap.symm_apply_eq.mpr (heSwap_adv ⟨c, hc_adv⟩).symm
        conv_lhs => rw [h1, glue_apply_emb, ite_eq_right (by omega), Bool.xor_false]
        rw [h2, glue_apply_emb]
      · rw [glue_of_not (blockEmb 0 (by omega)) _ _ fun j hj ↦ by
          have := j.2; have := congrArg Fin.val hj; simp at this; omega]
        rw [glue_of_not eAdv _ _ fun j hj ↦ by
          have h3 := congrArg eSwap hj
          rw [Equiv.apply_symm_apply, heSwap_adv] at h3
          have := j.2; have := congrArg Fin.val h3; dsimp at this; omega]
        by_cases hc_in : inBase ≤ c ∧ c < inBase + inLen
        · have hsym : eSwap.symm ⟨c, hcW⟩ = ⟨c, hcW⟩ :=
            eSwap.symm_apply_eq.mpr (heSwap_ge ⟨c, hcW⟩ (by dsimp; omega)).symm
          rw [hsym]; simp [bg, hc_in]
        · have hsym_not : ¬ (inBase ≤ (eSwap.symm ⟨c, hcW⟩).val ∧
              (eSwap.symm ⟨c, hcW⟩).val < inBase + inLen) := by
            intro h
            have hfix := heSwap_ge (eSwap.symm ⟨c, hcW⟩) (by omega)
            rw [Equiv.apply_symm_apply] at hfix
            rw [← hfix] at h
            exact hc_in h
          simp [bg, hc_in, hsym_not]
    · rw [readBit_of_le _ (not_lt.mp hcW), readBit_of_le _ (not_lt.mp hcW),
        ite_eq_right (by omega), Bool.xor_false]
  have hsq : ‖queryOp W_H inBase outBase bP gs_H hb3 inBits yTrue Φ₀ - Φ₀‖ ^ 2 ≤ ε := by
    rw [norm_queryOp_sub_sq, norm_queryOp_sq]
    set U := (Circuit.eval (Circuit.ofCodes W_H (xorInCodes inBase inBits))).trans
      (Circuit.eval (Circuit.ofCodes W_H gs_H))
    have hU_eq : U Φ₀ = embedState eSwap.toEmbedding (fun _ ↦ false)
        (Circuit.eval (Circuit.ofCodes W_H gs_eval) (embedState eAdv bg Ψ_honest)) := by
      simp only [U, LinearIsometryEquiv.trans_apply, hXin_eq, hof, Circuit.eval_mapWires_embedState]
    have hcompl : (univ.filter fun y : Fin W_H → Bool ↦
          ∀ j : Fin bP, y ⟨outBase + j.val, by omega⟩ = yTrue j) =
        (univ.filter fun y : Fin W_H → Bool ↦
          ¬ ∀ j : Fin bP, y ⟨outBase + j.val, by omega⟩ = yTrue j)ᶜ := by
      ext y; simp
    have hnormΦ : ‖U Φ₀‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map]; dsimp [Φ₀]; rw [LinearIsometry.norm_map, hΨ]
    have hnormΦ0 : ‖Φ₀‖ = 1 := by dsimp [Φ₀]; rw [LinearIsometry.norm_map, hΨ]
    rw [hcompl, measureProb_compl, hnormΦ, hnormΦ0, one_pow, sub_sub_cancel, hU_eq]
    have hmp_eq :
        measureProb (embedState eSwap.toEmbedding (fun _ ↦ false)
            (Circuit.eval (Circuit.ofCodes W_H gs_eval) (embedState eAdv bg Ψ_honest)))
          (univ.filter fun y : Fin W_H → Bool ↦
            ¬ ∀ j : Fin bP, y ⟨outBase + j.val, by omega⟩ = yTrue j) =
        measureProb (Circuit.eval (Circuit.ofCodes W_H gs_eval) (embedState eAdv bg Ψ_honest))
          (univ.filter fun y : Fin W_H → Bool ↦
            ¬ ∀ j : Fin bP, y ⟨outBase + j.val, by omega⟩ = yTrue j) := by
      simp only [measureProb, sum_filter]
      let ePerm : (Fin W_H → Bool) ≃ (Fin W_H → Bool) := Equiv.arrowCongr eSwap (Equiv.refl Bool)
      refine Fintype.sum_equiv ePerm.symm _ _ fun y ↦ ?_
      have hag : AgreeOff eSwap.toEmbedding y (fun _ ↦ false) := fun q hq ↦
        absurd (Equiv.apply_symm_apply eSwap q) (hq (eSwap.symm q))
      rw [embedState_apply, ite_eq_left hag]
      have hout_fix (j : Fin bP) :
          (ePerm.symm y) ⟨outBase + j.val, by omega⟩ = y ⟨outBase + j.val, by omega⟩ := by
        simp only [ePerm, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply, Equiv.refl_symm,
          Function.comp_apply, Equiv.refl_apply]
        exact congrArg y (heSwap_ge ⟨outBase + j.val, by omega⟩ (by dsimp; omega))
      have hycomp : y ∘ eSwap.toEmbedding = ePerm.symm y := by
        funext i; rfl
      simp_rw [hout_fix, hycomp]
    rw [hmp_eq]
    exact hacc
  exact Real.le_sqrt_of_sq_le hsq

/-! ### 2. Shifted Stage-1 factorization and Stage-2 lower bound -/

/-- Factors the shifted Stage-1 acceptance map `Y.stage1AcceptMapAt n x ψ` into
`embedState (blockEmb n _)` applied to the local `Stage1Layout` accepted vector. -/
theorem stage1_shift_factorization (L₀ : Stage1Layout) (h0 : L₀.hBase = 0)
    (n W_Y advLen : ℕ) (hW1 : n + L₀.W_tot ≤ W_Y) (hadv : advLen ≤ L₀.W_H)
    (inactRevGs testLocalGs : List GateCode)
    (hinact : ∀ g ∈ inactRevGs, WellFormed L₀.W_tot g)
    (htest : ∀ g ∈ testLocalGs, WellFormed (L₀.W_H + L₀.W_aux) g)
    (Y : TwoStageQuantumFamily)
    (hY_W : Y.width n = W_Y) (hY_advL : Y.adviceLength n = advLen)
    (hY_advW : Y.advWire n = n + L₀.advW)
    (hY_s1 : Y.stage1Gates n = (L₀.codes inactRevGs testLocalGs).map (GateCode.shift n))
    (x : List Bool) (hx : x.length ≤ n) (ψ : Qubits (Y.adviceLength n)) :
    let Φ_ψ : Qubits L₀.W_H :=
      embedState (blockEmb 0 (by omega)) (fun _ ↦ false) (hY_advL ▸ ψ)
    let V_loc : Qubits L₀.W_tot :=
      projOutcomes (fun y : Fin L₀.W_tot → Bool ↦ y ⟨L₀.advW, L₀.h8⟩ = true)
        (Circuit.eval (Circuit.ofCodes L₀.W_tot (L₀.codes inactRevGs testLocalGs))
          (embedState L₀.eH (fun _ ↦ false) Φ_ψ))
    Y.stage1AcceptMapAt n x ψ =
      embedState (blockEmb n (by omega : n + L₀.W_tot ≤ Y.width n))
        (inputState (Y.width n) x) V_loc := by
  cases hY_W; cases hY_advL
  intro Φ_ψ V_loc
  have hwf_s1 : ∀ g ∈ L₀.codes inactRevGs testLocalGs, WellFormed L₀.W_tot g :=
    L₀.wellFormed_codes hinact htest
  let e1 : Fin L₀.W_tot ↪ Fin (Y.width n) := blockEmb n hW1
  have hinit :
      embedState (Y.adviceQubits n) (inputState (Y.width n) x) ψ =
        embedState e1 (inputState (Y.width n) x) (embedState L₀.eH (fun _ ↦ false) Φ_ψ) := by
    dsimp only [Φ_ψ]
    rw [← sum_smul_ket ψ]
    simp only [map_sum, map_smul, embedState_ket]
    refine Finset.sum_congr rfl fun z _ ↦
      congrArg (fun u : Fin (Y.width n) → Bool ↦ ψ.ofLp z • ket u) ?_
    refine funext fun q ↦ ?_
    by_cases hqa : n ≤ q.val ∧ q.val < n + Y.adviceLength n
    · have h1 : q = Y.adviceQubits n ⟨q.val - n, by omega⟩ :=
        Fin.ext (by rw [Y.adviceQubits_apply_val]; dsimp; omega)
      have h2 : q = e1 ⟨q.val - n,
          by have := L₀.hBase_le_auxBase; have := L₀.auxBase_lt_W_tot; omega⟩ :=
        Fin.ext (by simp [e1]; omega)
      have h3 : (⟨q.val - n,
            by have := L₀.hBase_le_auxBase; have := L₀.auxBase_lt_W_tot; omega⟩ :
            Fin L₀.W_tot) = L₀.eH ⟨q.val - n, by omega⟩ :=
        Fin.ext (by simp [h0])
      let eAdvH : Fin (Y.adviceLength n) ↪ Fin L₀.W_H := blockEmb 0 (by omega)
      have h4 : (⟨q.val - n, by omega⟩ : Fin L₀.W_H) = eAdvH ⟨q.val - n, by omega⟩ :=
        Fin.ext (by simp [eAdvH])
      conv_lhs => rw [h1, glue_apply_emb]
      conv_rhs => rw [h2, glue_apply_emb, h3, glue_apply_emb, h4, glue_apply_emb]
    · rw [glue_of_not (Y.adviceQubits n) _ _ fun j hj ↦ by
        have := j.2; have hval := congrArg Fin.val hj
        rw [Y.adviceQubits_apply_val] at hval; omega]
      by_cases hq1 : n ≤ q.val ∧ q.val < n + L₀.W_tot
      · have h2 : q = e1 ⟨q.val - n, by omega⟩ := Fin.ext (by simp [e1]; omega)
        conv_rhs => rw [h2, glue_apply_emb]
        have hx0 : inputState (Y.width n) x q = false := by
          rw [← readBit_fin (inputState (Y.width n) x) q, readBit_inputState_of_le (by omega)]
        rw [hx0]
        by_cases hqH : q.val - n < L₀.W_H
        · have h3 : (⟨q.val - n, by omega⟩ : Fin L₀.W_tot) = L₀.eH ⟨q.val - n, hqH⟩ :=
            Fin.ext (by simp [h0])
          rw [h3, glue_apply_emb, glue_of_not (blockEmb 0 (by omega)) _ _ fun j hj ↦ by
            have := j.2; have := congrArg Fin.val hj; simp at this; omega]
        · rw [glue_of_not L₀.eH _ _ fun j hj ↦ by
            have := j.2; have := congrArg Fin.val hj; simp [h0] at this; omega]
      · rw [glue_of_not e1 _ _ fun j hj ↦ by
          have := j.2; have := congrArg Fin.val hj; simp [e1] at this; omega]
  rw [Y.stage1AcceptMapAt_apply, hinit, hY_s1, Circuit.ofCodes_map_shift hW1 hwf_s1,
    Circuit.eval_mapWires_embedState]
  ext z
  simp only [V_loc, projOutcomes_apply, embedState_apply]
  by_cases ha : AgreeOff e1 z (inputState (Y.width n) x)
  · have hEq : (⟨Y.advWire n, Y.advWire_lt n⟩ : Fin (Y.width n)) = e1 ⟨L₀.advW, L₀.h8⟩ :=
      Fin.ext (by simp [e1, hY_advW]; omega)
    rw [ite_eq_left ha, hEq]
    change (if (z ∘ e1) ⟨L₀.advW, L₀.h8⟩ = true then _ else _) = _
    split_ifs <;> simp
  · dsimp only [e1] at ha; simp only [ha, ↓reduceIte]; split_ifs <;> rfl

/-- Classical Stage-2 background wire assignment on `W_Y` wires after `m ≤ M_q` recorded answers. -/
@[expose] def stage2Bg {W_Y n bP nRC M_q rCoinBase s2RecBase : ℕ}
    (x : List Bool) (c_R : Fin nRC → Bool) (ys : Fin M_q → (Fin bP → Bool)) (m : ℕ)
    (hm : m ≤ M_q) : Fin W_Y → Bool :=
  fun w ↦
    if _h : w.val < n then x.getD w.val false
    else if hrc : rCoinBase ≤ w.val ∧ w.val < rCoinBase + nRC then
      c_R ⟨w.val - rCoinBase, by omega⟩
    else if hrec : s2RecBase ≤ w.val ∧ w.val < s2RecBase + m * bP then
      if hb : 0 < bP then
        ys ⟨(w.val - s2RecBase) / bP, by
            have := (Nat.div_lt_iff_lt_mul hb).mpr (by omega : w.val - s2RecBase < m * bP)
            omega⟩ ⟨(w.val - s2RecBase) % bP, Nat.mod_lt _ hb⟩
      else false
    else false

/-- Evaluates the Stage-2 Hadamard + `M_q`-query + classical-decoder circuit on `embedState` of
`V_loc`, bounding the target output probability below by the average honest-transcript norm
square. -/
theorem eval_stage2_lower_bound {n W1 W_Y inBase outBase bP nRC M_q rCoinBase s2RecBase
    outWire : ℕ}
    (hW1 : n + W1 ≤ W_Y) (hout : outBase + bP ≤ W1)
    (hrc_ge : n + W1 ≤ rCoinBase) (hrc_rec : rCoinBase + nRC ≤ s2RecBase)
    (hrec_out : s2RecBase + M_q * bP ≤ outWire) (hout_lt : outWire < W_Y)
    {gs_H : List GateCode} (hgs_wf : ∀ g ∈ gs_H, WellFormed W1 g)
    (qRevGs : ℕ → List GateCode) (hqRev_wf : ∀ q < M_q, ∀ g ∈ qRevGs q, WellFormed W_Y g)
    (outRevGs : List GateCode)
    (x : List Bool) (hx : x.length = n)
    (xIn : (Fin nRC → Bool) → Fin M_q → List Bool)
    (yHon : (Fin nRC → Bool) → Fin M_q → (Fin bP → Bool))
    (target : Bool)
    (hbg_rec : ∀ (c_R : Fin nRC → Bool) (ys : Fin M_q → (Fin bP → Bool)) (m : ℕ) (hm : m < M_q)
      (y : Fin bP → Bool) (Φ : Qubits W1),
        let bgM : Fin W_Y → Bool :=
          stage2Bg (W_Y := W_Y) (n := n) (rCoinBase := rCoinBase) (s2RecBase := s2RecBase)
            x c_R ys m hm.le
        Circuit.eval (Circuit.ofCodes W_Y (qRevGs m))
            (embedState (blockEmb n hW1)
              (glue (blockEmb (s2RecBase + m * bP) (by
                have h1 : (m + 1) * bP ≤ M_q * bP := Nat.mul_le_mul_right bP hm
                rw [Nat.add_mul, Nat.one_mul] at h1; omega)) y bgM) Φ) =
          embedState (blockEmb n hW1)
            (glue (blockEmb (s2RecBase + m * bP) (by
              have h1 : (m + 1) * bP ≤ M_q * bP := Nat.mul_le_mul_right bP hm
              rw [Nat.add_mul, Nat.one_mul] at h1; omega)) y bgM)
            (Circuit.eval (Circuit.ofCodes W1 (xorInCodes inBase (xIn c_R ⟨m, hm⟩))) Φ))
    (hout_sem : ∀ (c_R : Fin nRC → Bool) (ys : Fin M_q → (Fin bP → Bool)),
      let bgFull : Fin W_Y → Bool :=
        stage2Bg (W_Y := W_Y) (n := n) (rCoinBase := rCoinBase) (s2RecBase := s2RecBase)
          x c_R ys M_q le_rfl
      ∃ bgOut : Fin W_Y → Bool,
        (∀ Φ : Qubits W1,
          Circuit.eval (Circuit.ofCodes W_Y outRevGs) (embedState (blockEmb n hW1) bgFull Φ) =
            embedState (blockEmb n hW1) bgOut Φ) ∧
        (∀ i : Fin nRC, bgOut ⟨rCoinBase + i.val, by omega⟩ = c_R i) ∧
        (∀ q : Fin M_q, ∀ j : Fin bP,
          bgOut ⟨s2RecBase + q.val * bP + j.val, by
            have h1 : (q.val + 1) * bP ≤ M_q * bP := Nat.mul_le_mul_right bP q.2
            rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩ = ys q j) ∧
        (ys = yHon c_R → bgOut ⟨outWire, hout_lt⟩ = target))
    (V_loc : Qubits W1) :
    let stage2Gs : List GateCode :=
      hadamardCodes rCoinBase nRC ++
      ((List.range M_q).flatMap fun q ↦
        qRevGs q ++
        recordBitsAndUncomputeCodes (n + outBase) (s2RecBase + q * bP) bP
          (gs_H.map (GateCode.shift n)) ++
        (qRevGs q).reverse) ++
      outRevGs
    ((2 : ℝ) ^ nRC)⁻¹ *
      (∑ c_R : Fin nRC → Bool,
        ‖applySeq (List.ofFn fun q : Fin M_q ↦
          queryOp W1 inBase outBase bP gs_H hout (xIn c_R q) (yHon c_R q)) V_loc‖ ^ 2) ≤
      measureProb
        (Circuit.eval (Circuit.ofCodes W_Y stage2Gs)
          (embedState (blockEmb n hW1) (inputState W_Y x) V_loc))
        (univ.filter fun y : Fin W_Y → Bool ↦ y ⟨outWire, hout_lt⟩ = target) := by
  intro stage2Gs
  let e1 : Fin W1 ↪ Fin W_Y := blockEmb n hW1
  let eRC : Fin nRC ↪ Fin W_Y := blockEmb rCoinBase (by omega)
  let bgAt (c_R : Fin nRC → Bool) (ys : Fin M_q → (Fin bP → Bool)) (m : ℕ) (hm : m ≤ M_q) :
      Fin W_Y → Bool :=
    stage2Bg (W_Y := W_Y) (n := n) (rCoinBase := rCoinBase) (s2RecBase := s2RecBase) x c_R ys m hm
  -- 1. Evaluate `hadamardCodes rCoinBase nRC`.
  have hhad :
      Circuit.eval (Circuit.ofCodes W_Y (hadamardCodes rCoinBase nRC))
          (embedState e1 (inputState W_Y x) V_loc) =
        ∑ c_R : Fin nRC → Bool,
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ nRC •
            embedState e1 (bgAt c_R (fun _ _ ↦ false) 0 (Nat.zero_le _)) V_loc := by
    have hket (z : Fin W1 → Bool) :
        Circuit.eval (Circuit.ofCodes W_Y (hadamardCodes rCoinBase nRC))
            (ket (glue e1 z (inputState W_Y x))) =
          ∑ c_R : Fin nRC → Bool,
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ nRC •
              ket (glue e1 z (bgAt c_R (fun _ _ ↦ false) 0 (Nat.zero_le _))) := by
      rw [eval_hadamardCodes_ket (by omega)]
      · refine Finset.sum_congr rfl fun c_R _ ↦ ?_
        congr 2
        funext w
        by_cases hw1 : n ≤ w.val ∧ w.val < n + W1
        · have hwe : w = e1 ⟨w.val - n, by omega⟩ := Fin.ext (by simp [e1]; omega)
          rw [hwe, glue_of_not eRC _ _ fun j hj ↦ by
            have := j.2; have := congrArg Fin.val hj; simp [eRC, e1] at this; omega,
            glue_apply_emb, glue_apply_emb]
        · rw [glue_of_not e1 _ _ fun j hj ↦ by
            have := j.2; have := congrArg Fin.val hj; simp [e1] at this; omega]
          by_cases hwR : rCoinBase ≤ w.val ∧ w.val < rCoinBase + nRC
          · have hwr : w = eRC ⟨w.val - rCoinBase, by omega⟩ := Fin.ext (by simp [eRC]; omega)
            conv_lhs => rw [hwr, glue_apply_emb]
            dsimp only [bgAt, stage2Bg]
            rw [dite_eq_right (by omega), dite_eq_left hwR]
          · rw [glue_of_not eRC _ _ fun j hj ↦ by
              have := j.2; have := congrArg Fin.val hj; simp [eRC] at this; omega,
              glue_of_not e1 _ _ fun j hj ↦ by
              have := j.2; have := congrArg Fin.val hj; simp [e1] at this; omega]
            dsimp only [bgAt, stage2Bg]
            by_cases hwx : w.val < n
            · rw [dite_eq_left hwx, ← readBit_fin (inputState W_Y x) w,
                readBit_inputState (by omega)]
            · rw [dite_eq_right hwx, dite_eq_right hwR, dite_eq_right (by omega),
                ← readBit_fin (inputState W_Y x) w, readBit_inputState_of_le (by omega)]
      · intro i
        rw [← readBit_fin (glue e1 z (inputState W_Y x)),
          readBit_glue_of_forall_ne e1 _ _ (fun j hj ↦ by
            have := j.2; simp [e1] at hj; omega),
          readBit_inputState_of_le (by dsimp; omega)]
    rw [← sum_smul_ket V_loc]
    simp only [map_sum, map_smul, embedState_ket, smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [hket z, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c_R _ ↦ smul_comm _ _ _
  -- 2. Evaluate the `M_q` Stage-2 query calls by induction on `m ≤ M_q`.
  let stepGs (q : ℕ) : List GateCode :=
    qRevGs q ++
    recordBitsAndUncomputeCodes (n + outBase) (s2RecBase + q * bP) bP
      (gs_H.map (GateCode.shift n)) ++
    (qRevGs q).reverse
  have hloop (c_R : Fin nRC → Bool) :
      ∀ m (hm : m ≤ M_q),
        Circuit.eval (Circuit.ofCodes W_Y ((List.range m).flatMap stepGs))
            (embedState e1 (bgAt c_R (fun _ _ ↦ false) 0 (Nat.zero_le _)) V_loc) =
          ∑ ys : Fin m → (Fin bP → Bool),
            embedState e1 (bgAt c_R (fun q ↦ if hq : q.val < m then ys ⟨q.val, hq⟩
              else fun _ ↦ false) m hm)
              (applySeq (List.ofFn fun q : Fin m ↦
                queryOp W1 inBase outBase bP gs_H hout (xIn c_R ⟨q.val, by omega⟩) (ys q))
                V_loc) := by
    intro m; induction m with
    | zero =>
      intro _
      simp only [List.range_zero, List.flatMap_nil, Circuit.ofCodes_nil, Circuit.eval_nil,
        Fintype.sum_unique, List.ofFn_zero, applySeq_nil]
      congr 1
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, Circuit.ofCodes_append,
        Quantum.Circuit.eval_append, ih (by omega), map_sum]
      let sp : (Fin (m + 1) → (Fin bP → Bool)) ≃
          (Fin m → (Fin bP → Bool)) × (Fin bP → Bool) :=
        { toFun := fun ys ↦ (fun q ↦ ys q.castSucc, ys (Fin.last m))
          invFun := fun p q ↦ Fin.lastCases p.2 p.1 q
          left_inv := fun ys ↦ funext fun q ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) q
          right_inv := fun ⟨ys, y⟩ ↦ Prod.ext (funext fun _ ↦ by simp) (by simp) }
      rw [← Equiv.sum_comp sp.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ys _ ↦ ?_
      have hm_lt : m < M_q := by omega
      have hrec_lt : s2RecBase + m * bP + bP ≤ W_Y := by
        have h1 : (m + 1) * bP ≤ M_q * bP := Nat.mul_le_mul_right bP hm
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      let ysExt : Fin M_q → (Fin bP → Bool) :=
        fun q ↦ if hq : q.val < m then ys ⟨q.val, hq⟩ else fun _ ↦ false
      have hcall := eval_queryCall hW1 hout (by omega : n + W1 ≤ s2RecBase + m * bP) hrec_lt
        hgs_wf (hqRev_wf m hm_lt) (bgAt c_R ysExt m hm_lt.le)
        (fun j ↦ by
          dsimp only [bgAt, stage2Bg]
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)])
        (fun y Φ ↦ hbg_rec c_R ysExt m hm_lt y Φ)
        (applySeq (List.ofFn fun q : Fin m ↦
          queryOp W1 inBase outBase bP gs_H hout (xIn c_R ⟨q.val, by omega⟩) (ys q)) V_loc)
      rw [show stepGs m = qRevGs m ++
          recordBitsAndUncomputeCodes (n + outBase) (s2RecBase + m * bP) bP
            (gs_H.map (GateCode.shift n)) ++ (qRevGs m).reverse from rfl, hcall]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hbg_eq :
          glue (blockEmb (s2RecBase + m * bP) hrec_lt) y (bgAt c_R ysExt m hm_lt.le) =
            bgAt c_R (fun q ↦ if hq : q.val < m + 1 then sp.symm (ys, y) ⟨q.val, hq⟩
              else fun _ ↦ false) (m + 1) hm := by
        funext w
        by_cases hwm : s2RecBase + m * bP ≤ w.val ∧ w.val < s2RecBase + m * bP + bP
        · have hb : 0 < bP := by omega
          have he : w = blockEmb (s2RecBase + m * bP) hrec_lt
              ⟨w.val - (s2RecBase + m * bP), by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [he, glue_apply_emb]
          dsimp only [bgAt, stage2Bg]
          have hmul : (m + 1) * bP = m * bP + bP := by ring
          rw [dite_eq_right (by simp; omega), dite_eq_right (by simp; omega),
            dite_eq_left (by simp; omega), dite_eq_left hb]
          have hsub : (blockEmb (s2RecBase + m * bP) hrec_lt
              ⟨w.val - (s2RecBase + m * bP), by omega⟩).val - s2RecBase =
              (w.val - (s2RecBase + m * bP)) + bP * m := by
            simp only [blockEmb_apply_val]; ring_nf; omega
          have hdiv : ((blockEmb (s2RecBase + m * bP) hrec_lt
              ⟨w.val - (s2RecBase + m * bP), by omega⟩).val - s2RecBase) / bP = m := by
            rw [hsub, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (by omega), zero_add]
          have hmod : ((blockEmb (s2RecBase + m * bP) hrec_lt
              ⟨w.val - (s2RecBase + m * bP), by omega⟩).val - s2RecBase) % bP =
              w.val - (s2RecBase + m * bP) := by
            rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          rw [dite_eq_left (by rw [hdiv]; omega)]
          have hidx : (⟨((blockEmb (s2RecBase + m * bP) hrec_lt
              ⟨w.val - (s2RecBase + m * bP), by omega⟩).val - s2RecBase) / bP,
              by rw [hdiv]; omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext hdiv
          have hj : (⟨((blockEmb (s2RecBase + m * bP) hrec_lt
              ⟨w.val - (s2RecBase + m * bP), by omega⟩).val - s2RecBase) % bP,
              Nat.mod_lt _ hb⟩ : Fin bP) = ⟨w.val - (s2RecBase + m * bP), by omega⟩ :=
            Fin.ext hmod
          rw [hidx, hj]; simp [sp]
        · rw [glue_of_not (blockEmb (s2RecBase + m * bP) hrec_lt) _ _ fun j hj ↦ by
            have := j.2; have := congrArg Fin.val hj; simp at this; omega]
          dsimp only [bgAt, stage2Bg]
          by_cases h1 : w.val < n
          · simp [h1]
          · by_cases h2 : rCoinBase ≤ w.val ∧ w.val < rCoinBase + nRC
            · simp [h1, h2]
            · have hmul : (m + 1) * bP = m * bP + bP := by ring
              by_cases h3 : s2RecBase ≤ w.val ∧ w.val < s2RecBase + m * bP
              · have hb : 0 < bP := by
                  by_contra h0; have hb0 : bP = 0 := by omega
                  rw [hb0, mul_zero] at h3; omega
                have h3' : s2RecBase ≤ w.val ∧ w.val < s2RecBase + (m + 1) * bP := by omega
                rw [dite_eq_right h1, dite_eq_right h1, dite_eq_right h2, dite_eq_right h2,
                  dite_eq_left h3, dite_eq_left hb, dite_eq_left h3', dite_eq_left hb]
                have hq_lt : (w.val - s2RecBase) / bP < m :=
                  (Nat.div_lt_iff_lt_mul hb).mpr (by omega)
                dsimp only [ysExt]
                rw [dite_eq_left hq_lt, dite_eq_left (by omega : (w.val - s2RecBase) / bP < m + 1)]
                change ys ⟨(w.val - s2RecBase) / bP, hq_lt⟩ _ =
                  Fin.lastCases y ys (Fin.castSucc ⟨(w.val - s2RecBase) / bP, hq_lt⟩) _
                rw [Fin.lastCases_castSucc]
              · rw [dite_eq_right h1, dite_eq_right h1, dite_eq_right h2, dite_eq_right h2,
                  dite_eq_right h3, dite_eq_right (by omega)]
      have hops_eq :
          (List.ofFn fun q : Fin (m + 1) ↦
              queryOp W1 inBase outBase bP gs_H hout (xIn c_R ⟨q.val, by omega⟩)
                (sp.symm (ys, y) q)) =
            (List.ofFn fun q : Fin m ↦
              queryOp W1 inBase outBase bP gs_H hout (xIn c_R ⟨q.val, by omega⟩) (ys q)) ++
            [queryOp W1 inBase outBase bP gs_H hout (xIn c_R ⟨m, hm_lt⟩) y] := by
        rw [List.ofFn_succ']
        apply List.ext_getElem (by simp)
        intro i hi1 hi2; simp [sp]
      rw [hbg_eq, hops_eq, applySeq_append, applySeq_cons, applySeq_nil]
  -- 3. Apply `outRevGs` and project onto `outWire = target`.
  choose bgOut hbgOut_eval hbgOut_rc hbgOut_rec hbgOut_hon using hout_sem
  have hfull :
      Circuit.eval (Circuit.ofCodes W_Y stage2Gs)
          (embedState e1 (inputState W_Y x) V_loc) =
        ∑ c_R : Fin nRC → Bool,
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ nRC •
            ∑ ys : Fin M_q → (Fin bP → Bool),
              embedState e1 (bgOut c_R ys)
                (applySeq (List.ofFn fun q : Fin M_q ↦
                  queryOp W1 inBase outBase bP gs_H hout (xIn c_R q) (ys q)) V_loc) := by
    dsimp only [stage2Gs]
    rw [Circuit.ofCodes_append, Circuit.ofCodes_append, Quantum.Circuit.eval_append,
      Quantum.Circuit.eval_append, hhad, map_sum, map_sum]
    refine Finset.sum_congr rfl fun c_R _ ↦ ?_
    rw [map_smul, map_smul, hloop c_R M_q le_rfl, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun ys _ ↦ ?_
    have hbg_eq : bgAt c_R (fun q ↦ if hq : q.val < M_q then ys ⟨q.val, hq⟩
        else fun _ ↦ false) M_q le_rfl = bgAt c_R ys M_q le_rfl := by
      funext w; dsimp only [bgAt, stage2Bg]
      by_cases h1 : w.val < n
      · simp [h1]
      · by_cases h2 : rCoinBase ≤ w.val ∧ w.val < rCoinBase + nRC
        · simp [h1, h2]
        · by_cases h3 : s2RecBase ≤ w.val ∧ w.val < s2RecBase + M_q * bP
          · by_cases h4 : 0 < bP
            · have hq : (w.val - s2RecBase) / bP < M_q := (Nat.div_lt_iff_lt_mul h4).mpr (by omega)
              simp only [h1, h2, h3, h4, hq, ↓reduceDIte]
            · simp [h1, h2, h3, h4]
          · simp [h1, h2, h3]
    rw [hbg_eq, hbgOut_eval c_R ys]
  rw [← norm_projOutcomes_sq, hfull, map_sum]
  have hproj_in (c_R : Fin nRC → Bool) :
      projOutcomes (fun y : Fin W_Y → Bool ↦ y ⟨outWire, hout_lt⟩ = target)
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ nRC •
            ∑ ys : Fin M_q → (Fin bP → Bool),
              embedState e1 (bgOut c_R ys)
                (applySeq (List.ofFn fun q : Fin M_q ↦
                  queryOp W1 inBase outBase bP gs_H hout (xIn c_R q) (ys q)) V_loc)) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ nRC •
          ∑ ys : Fin M_q → (Fin bP → Bool),
            embedState e1 (bgOut c_R ys)
              (if bgOut c_R ys ⟨outWire, hout_lt⟩ = target then
                applySeq (List.ofFn fun q : Fin M_q ↦
                  queryOp W1 inBase outBase bP gs_H hout (xIn c_R q) (ys q)) V_loc
               else 0) := by
    rw [map_smul, map_sum]; congr 1
    refine Finset.sum_congr rfl fun ys _ ↦ ?_
    ext z; simp only [projOutcomes_apply, embedState_apply]
    by_cases ha : AgreeOff e1 z (bgOut c_R ys)
    · have hnot1 : ∀ i : Fin W1, e1 i ≠ ⟨outWire, hout_lt⟩ := fun i hi ↦ by
        have := i.2; have := congrArg Fin.val hi; simp [e1] at this; omega
      rw [ite_eq_left ha, ha _ hnot1]
      split_ifs <;> simp
    · simp only [ha, ↓reduceIte]; split_ifs <;> rfl
  simp_rw [hproj_in]
  rw [norm_sum_disjoint_block_sq (base := rCoinBase) (len := nRC) (by omega)]
  · simp_rw [norm_smul_sqrt_inv_pow_pp, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c_R _ ↦ ?_) (by positivity)
    have hdisj : ∀ {y₁ y₂ : Fin M_q → (Fin bP → Bool)}, y₁ ≠ y₂ →
        ∃ q : Fin W_Y, (∀ i : Fin W1, e1 i ≠ q) ∧ bgOut c_R y₁ q ≠ bgOut c_R y₂ q := by
      intro y₁ y₂ hne
      have hex : ∃ q : Fin M_q, y₁ q ≠ y₂ q := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨q, hq⟩ := hex
      have hexj : ∃ j : Fin bP, y₁ q j ≠ y₂ q j := by
        by_contra hall; push Not at hall; exact hq (funext hall)
      obtain ⟨j, hj⟩ := hexj
      have h1 : (q.val + 1) * bP ≤ M_q * bP := Nat.mul_le_mul_right bP q.2
      rw [Nat.add_mul, Nat.one_mul] at h1
      refine ⟨⟨s2RecBase + q.val * bP + j.val, by omega⟩,
        fun i hi ↦ by have := i.2; have := congrArg Fin.val hi; simp [e1] at this; omega, ?_⟩
      rw [hbgOut_rec c_R y₁ q j, hbgOut_rec c_R y₂ q j]; exact hj
    rw [norm_sum_embedState_sq _ hdisj]
    have hsingle := Finset.single_le_sum
      (f := fun ys : Fin M_q → (Fin bP → Bool) ↦
        ‖if bgOut c_R ys ⟨outWire, hout_lt⟩ = target then
          applySeq (List.ofFn fun q : Fin M_q ↦
            queryOp W1 inBase outBase bP gs_H hout (xIn c_R q) (ys q)) V_loc
         else 0‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (mem_univ (yHon c_R))
    rwa [ite_eq_left (hbgOut_hon c_R (yHon c_R) rfl)] at hsingle
  · intro c_R z hz i
    have hnz : (∑ ys : Fin M_q → (Fin bP → Bool),
        embedState e1 (bgOut c_R ys)
          (if bgOut c_R ys ⟨outWire, hout_lt⟩ = target then
            applySeq (List.ofFn fun q : Fin M_q ↦
              queryOp W1 inBase outBase bP gs_H hout (xIn c_R q) (ys q)) V_loc
           else 0)).ofLp z ≠ 0 := fun h0 ↦ hz (by simp [h0])
    rw [WithLp.ofLp_sum, Finset.sum_apply] at hnz
    obtain ⟨ys, -, hys⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    rw [embedState_apply] at hys
    have ha : AgreeOff e1 z (bgOut c_R ys) := by by_contra hna; exact hys (by simp [hna])
    rw [ha ⟨rCoinBase + i.val, by omega⟩ fun j hj ↦ by
      have := j.2; have := congrArg Fin.val hj; simp [e1] at this; omega]
    exact hbgOut_rc c_R ys i

/-! ### 4. Classical-relabeling semantics for Stage-1 `inactRev` and Stage-2 `qRev`/`outRev` -/

/-- Shifting wire indices by `k` coincides with `relabelGate (k + ·)`. -/
theorem shift_eq_relabelGate (k : ℕ) (g : GateCode) :
    GateCode.shift k g = relabelGate (k + ·) g := by
  rcases g with ⟨b, t, cs⟩
  refine Prod.ext (by simp [GateCode.shift, relabelGate_fst]) (Prod.ext ?_ ?_)
  · simp [GateCode.shift, target, relabelGate_target, Nat.add_comm]
  · simp [GateCode.shift, controls, relabelGate_controls, Nat.add_comm]

/-- Semantics of the shifted Stage-1 inactivity-bit reversible circuit `inactRevGs`. -/
theorem inactRev_sem_bridge (L₀ : Stage1Layout) (hhBase : L₀.hBase = 0)
    {outStartI revWI : ℕ} {revGsI : List GateCode}
    (hinact_eq : L₀.inactBase = L₀.tBase + outStartI)
    (hI_b1 : L₀.L_T ≤ outStartI) (hI_b2 : outStartI + L₀.T ≤ revWI)
    (hI_le : L₀.tBase + revWI ≤ L₀.W_tot) (hI_cl : IsClassical revWI revGsI)
    (hI_sem : ∀ (X : Fin revWI → Bool),
      (∀ w, L₀.L_T ≤ w → w < outStartI → readBit X w = false) →
      ∀ c, readBit (classicalRun revGsI X) c =
        if outStartI ≤ c ∧ c < outStartI + L₀.T then
          readBit X c ^^
            ((List.range L₀.T).flatMap fun t ↦
              [decide (ofBits (List.ofFn fun i : Fin L₀.L_T ↦ readBit X i.val) ≤ t)]).getD
              (c - outStartI) false
        else readBit X c)
    (tBits : Fin L₀.L_T → Bool) (zH : Fin L₀.W_H → Bool) :
    classicalRun (revGsI.map (GateCode.shift L₀.tBase))
        (glue L₀.eH zH (glue L₀.eT tBits (fun _ ↦ false))) =
      glue L₀.eH zH (glue L₀.eInact
        (fun t : Fin L₀.T ↦ decide (ofBits (List.ofFn tBits) ≤ t.val))
        (glue L₀.eT tBits (fun _ ↦ false))) := by
  have h1 := L₀.h1; have h2 := L₀.h2; have h3 := L₀.h3; have h4 := L₀.h4
  have h5 := L₀.h5; have h6 := L₀.h6; have h7 := L₀.h7; have h8 := L₀.h8
  let eI : Fin revWI ↪ Fin L₀.W_tot := blockEmb L₀.tBase hI_le
  have hshift : revGsI.map (GateCode.shift L₀.tBase) =
      revGsI.map (relabelGate (L₀.tBase + ·)) :=
    List.map_congr_left fun g _ ↦ shift_eq_relabelGate L₀.tBase g
  set X₀ := glue L₀.eH zH (glue L₀.eT tBits (fun _ ↦ false))
  have hX₀_split : X₀ = glue eI (fun i ↦ X₀ (eI i)) X₀ := by
    funext q; by_cases hex : ∃ i, eI i = q
    · obtain ⟨i, rfl⟩ := hex; rw [glue_apply_emb]
    · push Not at hex; rw [glue_of_not eI _ _ hex]
  rw [hshift]; conv_lhs => rw [hX₀_split]
  rw [classicalRun_map_relabelGate eI (fun i ↦ by simp [eI]; omega) hI_cl]
  have hscr : ∀ w, L₀.L_T ≤ w → w < outStartI →
      readBit (fun i : Fin revWI ↦ X₀ (eI i)) w = false := by
    intro w hw1 hw2
    have hw_lt : w < revWI := by omega
    rw [readBit_of_lt _ hw_lt]; dsimp only [X₀]
    rw [glue_of_not L₀.eH _ _ (fun j hj ↦ by
        have := j.2; have := congrArg Fin.val hj
        simp [eI, hhBase] at this; omega),
      glue_of_not L₀.eT _ _ (fun j hj ↦ by
        have := j.2; have := congrArg Fin.val hj; simp [eI] at this; omega)]
  have hsem := hI_sem (fun i : Fin revWI ↦ X₀ (eI i)) hscr
  have hxs : (List.ofFn fun i : Fin L₀.L_T ↦
      readBit (fun j : Fin revWI ↦ X₀ (eI j)) i.val) = List.ofFn tBits := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    have hi : i < L₀.L_T := by simpa using hi2
    have hi_rev : i < revWI := by omega
    rw [List.getElem_ofFn, List.getElem_ofFn, readBit_of_lt _ hi_rev]
    dsimp only [X₀]
    rw [glue_of_not L₀.eH _ _ (fun j hj ↦ by
      have := j.2; have := congrArg Fin.val hj
      simp [eI, hhBase] at this; omega)]
    have heT_eq : eI ⟨i, hi_rev⟩ = L₀.eT ⟨i, hi⟩ := Fin.ext (by simp [eI, Nat.add_comm])
    rw [heT_eq, glue_apply_emb]
  refine funext_readBit fun c ↦ ?_
  by_cases hc : L₀.inactBase ≤ c ∧ c < L₀.inactBase + L₀.T
  · have hci_lt : c - L₀.tBase < revWI := by omega
    have hcW : c < L₀.W_tot := by omega
    have hceI : (⟨c, hcW⟩ : Fin L₀.W_tot) = eI ⟨c - L₀.tBase, hci_lt⟩ :=
      Fin.ext (by simp [eI]; omega)
    have hceIn : (⟨c, hcW⟩ : Fin L₀.W_tot) = L₀.eInact ⟨c - L₀.inactBase, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [readBit_of_lt _ hcW, readBit_of_lt _ hcW]
    conv_lhs => rw [hceI, glue_apply_emb]
    rw [← readBit_fin (classicalRun revGsI (fun i ↦ X₀ (eI i))) ⟨c - L₀.tBase, hci_lt⟩,
      hsem (c - L₀.tBase), ite_eq_left (by omega), hxs]
    have hX₀_0 : readBit (fun i : Fin revWI ↦ X₀ (eI i)) (c - L₀.tBase) = false := by
      rw [readBit_of_lt _ hci_lt]; dsimp only [X₀]
      rw [glue_of_not L₀.eH _ _ (fun j hj ↦ by
          have := j.2; have := congrArg Fin.val hj
          simp [eI, hhBase] at this; omega),
        glue_of_not L₀.eT _ _ (fun j hj ↦ by
          have := j.2; have := congrArg Fin.val hj; simp [eI] at this; omega)]
    rw [hX₀_0, Bool.false_xor,
      glue_of_not L₀.eH _ _ (fun j hj ↦ by
        have := j.2; have := congrArg Fin.val hj; simp [hhBase] at this; omega),
      hceIn, glue_apply_emb]
    have hflat_eq : ((List.range L₀.T).flatMap fun t ↦
        [decide (ofBits (List.ofFn tBits) ≤ t)]) =
        (List.range L₀.T).map fun t ↦ decide (ofBits (List.ofFn tBits) ≤ t) := by
      induction (List.range L₀.T) with
      | nil => rfl
      | cons a as ih => simp [ih]
    rw [hflat_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by omega), Option.map_some, Option.getD_some]
    exact congrArg (fun k ↦ decide (ofBits (List.ofFn tBits) ≤ k)) (by dsimp; omega)
  · by_cases hcW : c < L₀.W_tot
    · rw [readBit_of_lt _ hcW, readBit_of_lt _ hcW]
      have hnotIn : ∀ j : Fin L₀.T, L₀.eInact j ≠ ⟨c, hcW⟩ := fun j hj ↦ by
        have := j.2; have := congrArg Fin.val hj; simp at this; omega
      have hrhs : (glue L₀.eH zH (glue L₀.eInact
          (fun t : Fin L₀.T ↦ decide (ofBits (List.ofFn tBits) ≤ t.val))
          (glue L₀.eT tBits (fun _ ↦ false)))) ⟨c, hcW⟩ = X₀ ⟨c, hcW⟩ := by
        by_cases hcH : c < L₀.W_H
        · have h1' : (⟨c, hcW⟩ : Fin L₀.W_tot) = L₀.eH ⟨c, hcH⟩ :=
            Fin.ext (by simp [hhBase])
          rw [h1', glue_apply_emb]; dsimp [X₀]; rw [glue_apply_emb]
        · have hnotH : ∀ j : Fin L₀.W_H, L₀.eH j ≠ ⟨c, hcW⟩ := fun j hj ↦ by
            have := j.2; have := congrArg Fin.val hj
            simp [hhBase] at this; omega
          rw [glue_of_not L₀.eH _ _ hnotH, glue_of_not L₀.eInact _ _ hnotIn]
          dsimp [X₀]; rw [glue_of_not L₀.eH _ _ hnotH]
      rw [hrhs]
      by_cases hce : L₀.tBase ≤ c ∧ c < L₀.tBase + revWI
      · have hci_lt : c - L₀.tBase < revWI := by omega
        have he : (⟨c, hcW⟩ : Fin L₀.W_tot) = eI ⟨c - L₀.tBase, hci_lt⟩ :=
          Fin.ext (by simp [eI]; omega)
        rw [he, glue_apply_emb,
          ← readBit_fin (classicalRun revGsI (fun i ↦ X₀ (eI i))) ⟨c - L₀.tBase, hci_lt⟩,
          hsem (c - L₀.tBase), ite_eq_right (by omega), readBit_of_lt _ hci_lt]
      · rw [glue_of_not eI _ _ fun j hj ↦ by
          have := j.2; have := congrArg Fin.val hj; simp [eI] at this; omega]
    · rw [readBit_of_le _ (not_lt.mp hcW), readBit_of_le _ (not_lt.mp hcW)]

/-- Stage-2 query wire relabeling map sending `(x, c_R)` inputs, scratch wires, and XOR outputs
onto disjoint regions of the `W_Y`-qubit workspace. -/
@[expose] def mapS2QWire (n nRC rCoinBase s2ScrBase outStart inBase w : ℕ) : ℕ :=
  if w < n then w
  else if w < n + nRC then rCoinBase + (w - n)
  else if w < outStart then s2ScrBase + (w - (n + nRC))
  else n + inBase + (w - outStart)

/-- Stage-2 decoder wire relabeling map sending `(x, recorded answers)`, scratch wires, and the
single output bit onto `outWire`. -/
@[expose] def mapS2OWire (n recLen s2RecBase s2ScrBase outStart outWire w : ℕ) : ℕ :=
  if w < n then w
  else if w < n + recLen then s2RecBase + (w - n)
  else if w < outStart then s2ScrBase + (w - (n + recLen))
  else outWire

lemma mapS2QWire_lt {n W1 W_Y inBase inLen nRC M_q bP rCoinBase s2RecBase s2ScrBase outStart
    revW : ℕ}
    (hW1 : n + W1 ≤ W_Y) (hin : inBase + inLen ≤ W1)
    (hrc_ge : n + W1 ≤ rCoinBase) (hrc_rec : rCoinBase + nRC ≤ s2RecBase)
    (hrec_scr : s2RecBase + M_q * bP ≤ s2ScrBase)
    (hscr_lt : s2ScrBase + outStart ≤ W_Y)
    (hb2 : outStart + inLen ≤ revW) (hb3 : revW ≤ outStart + inLen)
    {w : ℕ} (hw : w < revW) :
    mapS2QWire n nRC rCoinBase s2ScrBase outStart inBase w < W_Y := by
  dsimp only [mapS2QWire]; split_ifs <;> omega

lemma mapS2QWire_inj {n W1 inBase inLen nRC M_q bP rCoinBase s2RecBase s2ScrBase outStart : ℕ}
    (hin : inBase + inLen ≤ W1)
    (hrc_ge : n + W1 ≤ rCoinBase) (hrc_rec : rCoinBase + nRC ≤ s2RecBase)
    (hrec_scr : s2RecBase + M_q * bP ≤ s2ScrBase)
    {w₁ w₂ : ℕ} (hw₁ : w₁ < outStart + inLen) (hw₂ : w₂ < outStart + inLen)
    (heq : mapS2QWire n nRC rCoinBase s2ScrBase outStart inBase w₁ =
      mapS2QWire n nRC rCoinBase s2ScrBase outStart inBase w₂) : w₁ = w₂ := by
  dsimp only [mapS2QWire] at heq; split_ifs at heq <;> omega

lemma mapS2OWire_lt {n W1 W_Y recLen s2RecBase s2ScrBase outStart outWire : ℕ}
    (hW1 : n + W1 ≤ W_Y) (hrec_scr : s2RecBase + recLen ≤ s2ScrBase)
    (hscr_out : s2ScrBase + outStart ≤ outWire) (hout_lt : outWire < W_Y) {w : ℕ} :
    mapS2OWire n recLen s2RecBase s2ScrBase outStart outWire w < W_Y := by
  dsimp only [mapS2OWire]; split_ifs <;> omega

lemma mapS2OWire_inj {n W1 recLen rCoinBase nRC s2RecBase s2ScrBase outStart outWire : ℕ}
    (hrc_ge : n + W1 ≤ rCoinBase) (hrc_rec : rCoinBase + nRC ≤ s2RecBase)
    (hrec_scr : s2RecBase + recLen ≤ s2ScrBase) (hscr_out : s2ScrBase + outStart ≤ outWire)
    {w₁ w₂ : ℕ} (hw₁ : w₁ < outStart + 1) (hw₂ : w₂ < outStart + 1)
    (heq : mapS2OWire n recLen s2RecBase s2ScrBase outStart outWire w₁ =
      mapS2OWire n recLen s2RecBase s2ScrBase outStart outWire w₂) : w₁ = w₂ := by
  dsimp only [mapS2OWire] at heq; split_ifs at heq <;> omega

theorem computableInPolyTime_mapS2QWire {γ : Type} {enc : γ ↪ List Bool}
    {n nRC rCoinBase s2ScrBase outStart inBase w : γ → ℕ}
    (hn : _root_.Turing.MultiTapeTM.ComputableInPolyTime n enc
      _root_.Turing.MultiTapeTM.encUnary)
    (hnRC : _root_.Turing.MultiTapeTM.ComputableInPolyTime nRC enc
      _root_.Turing.MultiTapeTM.encUnary)
    (hrcB : _root_.Turing.MultiTapeTM.ComputableInPolyTime rCoinBase enc
      _root_.Turing.MultiTapeTM.encUnary)
    (hscrB : _root_.Turing.MultiTapeTM.ComputableInPolyTime s2ScrBase enc
      _root_.Turing.MultiTapeTM.encUnary)
    (hos : _root_.Turing.MultiTapeTM.ComputableInPolyTime outStart enc
      _root_.Turing.MultiTapeTM.encUnary)
    (hinB : _root_.Turing.MultiTapeTM.ComputableInPolyTime inBase enc
      _root_.Turing.MultiTapeTM.encUnary)
    (hw : _root_.Turing.MultiTapeTM.ComputableInPolyTime w enc
      _root_.Turing.MultiTapeTM.encUnary) :
    _root_.Turing.MultiTapeTM.ComputableInPolyTime
      (fun z ↦ mapS2QWire (n z) (nRC z) (rCoinBase z) (s2ScrBase z) (outStart z) (inBase z) (w z))
      enc _root_.Turing.MultiTapeTM.encUnary := by
  have hn_rc := _root_.Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hn hnRC
  have h1 := _root_.Turing.MultiTapeTM.ComputableInPolyTime.unary_lt.comp (hw.prod hn)
  have h2 := _root_.Turing.MultiTapeTM.ComputableInPolyTime.unary_lt.comp (hw.prod hn_rc)
  have h3 := _root_.Turing.MultiTapeTM.ComputableInPolyTime.unary_lt.comp (hw.prod hos)
  have he1 := _root_.Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hrcB
    (_root_.Turing.MultiTapeTM.ComputableInPolyTime.unary_sub' hw hn)
  have he2 := _root_.Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hscrB
    (_root_.Turing.MultiTapeTM.ComputableInPolyTime.unary_sub' hw hn_rc)
  have he3 := _root_.Turing.MultiTapeTM.ComputableInPolyTime.unary_add'
    (_root_.Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hn hinB)
    (_root_.Turing.MultiTapeTM.ComputableInPolyTime.unary_sub' hw hos)
  convert h1.ite' hw (h2.ite' he1 (h3.ite' he2 he3)) using 1
  funext z; simp [mapS2QWire]

theorem computableInPolyTime_mapS2OWire {γ : Type} {enc : γ ↪ List Bool}
    {n recLen s2RecBase s2ScrBase outStart outWire w : γ → ℕ}
    (hn : _root_.Turing.MultiTapeTM.ComputableInPolyTime n enc
      _root_.Turing.MultiTapeTM.encUnary)
    (hrecL : _root_.Turing.MultiTapeTM.ComputableInPolyTime recLen enc
      _root_.Turing.MultiTapeTM.encUnary)
    (hrecB : _root_.Turing.MultiTapeTM.ComputableInPolyTime s2RecBase enc
      _root_.Turing.MultiTapeTM.encUnary)
    (hscrB : _root_.Turing.MultiTapeTM.ComputableInPolyTime s2ScrBase enc
      _root_.Turing.MultiTapeTM.encUnary)
    (hos : _root_.Turing.MultiTapeTM.ComputableInPolyTime outStart enc
      _root_.Turing.MultiTapeTM.encUnary)
    (houtW : _root_.Turing.MultiTapeTM.ComputableInPolyTime outWire enc
      _root_.Turing.MultiTapeTM.encUnary)
    (hw : _root_.Turing.MultiTapeTM.ComputableInPolyTime w enc
      _root_.Turing.MultiTapeTM.encUnary) :
    _root_.Turing.MultiTapeTM.ComputableInPolyTime
      (fun z ↦ mapS2OWire (n z) (recLen z) (s2RecBase z) (s2ScrBase z) (outStart z) (outWire z)
        (w z))
      enc _root_.Turing.MultiTapeTM.encUnary := by
  have hn_rec := _root_.Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hn hrecL
  have h1 := _root_.Turing.MultiTapeTM.ComputableInPolyTime.unary_lt.comp (hw.prod hn)
  have h2 := _root_.Turing.MultiTapeTM.ComputableInPolyTime.unary_lt.comp (hw.prod hn_rec)
  have h3 := _root_.Turing.MultiTapeTM.ComputableInPolyTime.unary_lt.comp (hw.prod hos)
  have he1 := _root_.Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hrecB
    (_root_.Turing.MultiTapeTM.ComputableInPolyTime.unary_sub' hw hn)
  have he2 := _root_.Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hscrB
    (_root_.Turing.MultiTapeTM.ComputableInPolyTime.unary_sub' hw hn_rec)
  convert h1.ite' hw (h2.ite' he1 (h3.ite' he2 houtW)) using 1
  funext z; simp [mapS2OWire]

/-- Semantics of the relabeled Stage-2 query-input reversible circuit `revGsS2Q`. -/
theorem stage2_qRev_sem_bridge {n W1 W_Y inBase bP inLen nRC M_q rCoinBase s2RecBase s2ScrBase
    outStart revW : ℕ}
    (hW1 : n + W1 ≤ W_Y) (hin : inBase + inLen ≤ W1)
    (hrc_ge : n + W1 ≤ rCoinBase) (hrc_rec : rCoinBase + nRC ≤ s2RecBase)
    (hrec_scr : s2RecBase + M_q * bP ≤ s2ScrBase)
    (hscr_lt : s2ScrBase + outStart ≤ W_Y)
    (hb1 : n + nRC ≤ outStart) (hb2 : revW = outStart + inLen)
    {revGs : List GateCode} (hcl : IsClassical revW revGs)
    {F : List Bool → List Bool}
    (hsem : ∀ (X : Fin revW → Bool),
      (∀ w, n + nRC ≤ w → w < outStart → readBit X w = false) →
      ∀ c, readBit (classicalRun revGs X) c =
        if outStart ≤ c ∧ c < outStart + inLen then
          readBit X c ^^
            (F (List.ofFn fun i : Fin (n + nRC) ↦ readBit X i.val)).getD (c - outStart) false
        else readBit X c)
    (x : List Bool) (hx : x.length = n)
    (c_R : Fin nRC → Bool) (ys : Fin M_q → (Fin bP → Bool))
    (m : ℕ) (hm : m < M_q) (y : Fin bP → Bool) (Φ : Qubits W1)
    (hF_len : (F (x ++ List.ofFn c_R)).length = inLen) :
    let bgM : Fin W_Y → Bool :=
      stage2Bg (W_Y := W_Y) (n := n) (rCoinBase := rCoinBase) (s2RecBase := s2RecBase)
        x c_R ys m hm.le
    let hrec_lt : s2RecBase + m * bP + bP ≤ W_Y := by
      have h1 : (m + 1) * bP ≤ M_q * bP := Nat.mul_le_mul_right bP hm
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    Circuit.eval
        (Circuit.ofCodes W_Y
          (revGs.map (relabelGate (mapS2QWire n nRC rCoinBase s2ScrBase outStart inBase))))
        (embedState (blockEmb n hW1) (glue (blockEmb (s2RecBase + m * bP) hrec_lt) y bgM) Φ) =
      embedState (blockEmb n hW1) (glue (blockEmb (s2RecBase + m * bP) hrec_lt) y bgM)
        (Circuit.eval (Circuit.ofCodes W1 (xorInCodes inBase (F (x ++ List.ofFn c_R)))) Φ) := by
  intro bgM hrec_lt
  have hmap_lt : ∀ w < revW, mapS2QWire n nRC rCoinBase s2ScrBase outStart inBase w < W_Y :=
    fun w hw ↦ mapS2QWire_lt hW1 hin hrc_ge hrc_rec hrec_scr hscr_lt (by omega) (by omega) hw
  have hmap_inj : ∀ w₁ < revW, ∀ w₂ < revW,
      mapS2QWire n nRC rCoinBase s2ScrBase outStart inBase w₁ =
        mapS2QWire n nRC rCoinBase s2ScrBase outStart inBase w₂ → w₁ = w₂ :=
    fun w₁ hw₁ w₂ hw₂ heq ↦
      mapS2QWire_inj hin hrc_ge hrc_rec hrec_scr (by omega) (by omega) heq
  let eQ : Fin revW ↪ Fin W_Y :=
    ⟨fun i ↦ ⟨mapS2QWire n nRC rCoinBase s2ScrBase outStart inBase i.val, hmap_lt i.val i.2⟩,
     fun a b hab ↦ Fin.ext (hmap_inj a.val a.2 b.val b.2 (congrArg Fin.val hab))⟩
  have hcl_map : IsClassical W_Y
      (revGs.map (relabelGate (mapS2QWire n nRC rCoinBase s2ScrBase outStart inBase))) :=
    isClassical_map_relabelGate hmap_lt hmap_inj hcl
  have hxor_cl : IsClassical W1 (xorInCodes inBase (F (x ++ List.ofFn c_R))) :=
    isClassical_xorInCodes (by rw [hF_len]; exact hin)
  set bg' := glue (blockEmb (s2RecBase + m * bP) hrec_lt) y bgM
  rw [← sum_smul_ket Φ]
  simp only [map_sum, map_smul, embedState_ket, Circuit.eval_ofCodes_ket hcl_map,
    Circuit.eval_ofCodes_ket hxor_cl]
  refine Finset.sum_congr rfl fun z _ ↦ congrArg (Φ.ofLp z • ket ·) ?_
  set Z₀ := glue (blockEmb n hW1) z bg'
  have hZ₀_split : Z₀ = glue eQ (fun i ↦ Z₀ (eQ i)) Z₀ := by
    funext w; by_cases hex : ∃ i, eQ i = w
    · obtain ⟨i, rfl⟩ := hex; rw [glue_apply_emb]
    · push Not at hex; rw [glue_of_not eQ _ _ hex]
  conv_lhs => rw [hZ₀_split]
  rw [classicalRun_map_relabelGate eQ (fun _ ↦ rfl) hcl]
  have hscr : ∀ w, n + nRC ≤ w → w < outStart →
      readBit (fun i : Fin revW ↦ Z₀ (eQ i)) w = false := by
    intro w hw1 hw2
    have hw_lt : w < revW := by omega
    rw [readBit_of_lt _ hw_lt]
    have hev : (eQ ⟨w, hw_lt⟩).val = s2ScrBase + (w - (n + nRC)) := by
      change mapS2QWire n nRC rCoinBase s2ScrBase outStart inBase w = _
      dsimp only [mapS2QWire]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hw2]
    dsimp only [Z₀, bg']
    rw [glue_of_not (blockEmb n hW1) _ _ (fun j hj ↦ by
        have := j.2; have := congrArg Fin.val hj; rw [hev] at this
        simp only [blockEmb_apply_val] at this; omega),
      glue_of_not (blockEmb (s2RecBase + m * bP) hrec_lt) _ _ (fun j hj ↦ by
        have := j.2; have := congrArg Fin.val hj; rw [hev] at this
        have h1 : (m + 1) * bP ≤ M_q * bP := Nat.mul_le_mul_right bP hm
        rw [Nat.add_mul, Nat.one_mul] at h1
        simp only [blockEmb_apply_val] at this; omega)]
    dsimp only [bgM, stage2Bg]
    rw [dite_eq_right (by rw [hev]; omega), dite_eq_right (by rw [hev]; omega),
      dite_eq_right (by
        have h1 : m * bP ≤ M_q * bP := Nat.mul_le_mul_right bP hm.le; rw [hev]; omega)]
  have hsem' := hsem (fun i : Fin revW ↦ Z₀ (eQ i)) hscr
  let xs := List.ofFn fun i : Fin (n + nRC) ↦ readBit (fun j : Fin revW ↦ Z₀ (eQ j)) i.val
  have hxs_eq : xs = x ++ List.ofFn c_R := by
    apply List.ext_getElem (by simp [xs, hx])
    intro i hi1 hi2
    have hi : i < n + nRC := by simpa [xs] using hi1
    have hi_rev : i < revW := by omega
    simp only [xs, List.getElem_ofFn, readBit_of_lt _ hi_rev]
    by_cases hix : i < n
    · rw [List.getElem_append_left (by omega)]
      have hev : (eQ ⟨i, hi_rev⟩).val = i := by
        change mapS2QWire n nRC rCoinBase s2ScrBase outStart inBase i = i
        dsimp only [mapS2QWire]; rw [ite_eq_left hix]
      dsimp only [Z₀, bg']
      rw [glue_of_not (blockEmb n hW1) _ _ (fun j hj ↦ by
          have := congrArg Fin.val hj; rw [hev] at this; simp at this; omega),
        glue_of_not (blockEmb (s2RecBase + m * bP) hrec_lt) _ _ (fun j hj ↦ by
          have := congrArg Fin.val hj; rw [hev] at this; simp at this; omega)]
      dsimp only [bgM, stage2Bg]
      rw [dite_eq_left (by rw [hev]; exact hix), hev, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    · rw [List.getElem_append_right (by omega), List.getElem_ofFn]
      have hev : (eQ ⟨i, hi_rev⟩).val = rCoinBase + (i - n) := by
        change mapS2QWire n nRC rCoinBase s2ScrBase outStart inBase i = _
        dsimp only [mapS2QWire]; rw [ite_eq_right hix, ite_eq_left hi]
      dsimp only [Z₀, bg']
      rw [glue_of_not (blockEmb n hW1) _ _ (fun j hj ↦ by
          have := j.2; have := congrArg Fin.val hj; rw [hev] at this; simp at this; omega),
        glue_of_not (blockEmb (s2RecBase + m * bP) hrec_lt) _ _ (fun j hj ↦ by
          have := congrArg Fin.val hj; rw [hev] at this; simp at this; omega)]
      dsimp only [bgM, stage2Bg]
      rw [dite_eq_right (by rw [hev]; omega), dite_eq_left (by rw [hev]; omega)]
      congr 1; exact Fin.ext (by dsimp; rw [hev]; omega)
  refine funext_readBit fun c ↦ ?_
  by_cases hcin : n + inBase ≤ c ∧ c < n + inBase + inLen
  · have hcW : c < W_Y := by omega
    have hi_lt : outStart + (c - (n + inBase)) < revW := by omega
    have heQ_c : eQ ⟨outStart + (c - (n + inBase)), hi_lt⟩ = ⟨c, hcW⟩ := by
      apply Fin.ext
      change mapS2QWire n nRC rCoinBase s2ScrBase outStart inBase
        (outStart + (c - (n + inBase))) = c
      dsimp only [mapS2QWire]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    have hc_e1 : (⟨c, hcW⟩ : Fin W_Y) = blockEmb n hW1 ⟨c - n, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [readBit_of_lt _ hcW, readBit_of_lt _ hcW]
    conv_lhs => rw [← heQ_c, glue_apply_emb]
    rw [← readBit_fin (classicalRun revGs (fun i ↦ Z₀ (eQ i)))
        ⟨outStart + (c - (n + inBase)), hi_lt⟩,
      hsem' (outStart + (c - (n + inBase))), ite_eq_left (by omega), Nat.add_sub_cancel_left,
      show (List.ofFn fun i : Fin (n + nRC) ↦ readBit (fun j : Fin revW ↦ Z₀ (eQ j)) i.val) =
        xs from rfl, hxs_eq, readBit_of_lt _ hi_lt, heQ_c]
    conv_rhs => rw [hc_e1, glue_apply_emb]
    rw [← readBit_fin (classicalRun (xorInCodes inBase (F (x ++ List.ofFn c_R))) z)
        ⟨c - n, by omega⟩,
      readBit_classicalRun_xorInCodes (by rw [hF_len]; exact hin), hF_len,
      ite_eq_left (by dsimp; omega), show (⟨c - n, by omega⟩ : Fin W1).val - inBase =
        c - (n + inBase) by dsimp; omega]
    dsimp only [Z₀]; rw [hc_e1, glue_apply_emb, readBit_of_lt z (by omega)]
  · by_cases hcW : c < W_Y
    · rw [readBit_of_lt _ hcW, readBit_of_lt _ hcW]
      have hlhs : (glue eQ (classicalRun revGs (fun i ↦ Z₀ (eQ i))) Z₀) ⟨c, hcW⟩ =
          Z₀ ⟨c, hcW⟩ := by
        by_cases hex : ∃ i : Fin revW, eQ i = ⟨c, hcW⟩
        · obtain ⟨i, hi⟩ := hex
          rw [← hi, glue_apply_emb, ← readBit_fin (classicalRun revGs (fun i ↦ Z₀ (eQ i))) i,
            hsem' i.val]
          have hnot_out : ¬ (outStart ≤ i.val ∧ i.val < outStart + inLen) := by
            intro h
            have hv : mapS2QWire n nRC rCoinBase s2ScrBase outStart inBase i.val = c :=
              congrArg Fin.val hi
            dsimp only [mapS2QWire] at hv
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at hv
            omega
          rw [ite_eq_right hnot_out, readBit_of_lt _ i.2, hi]
        · push Not at hex; rw [glue_of_not eQ _ _ hex]
      rw [hlhs]
      by_cases hc1 : n ≤ c ∧ c < n + W1
      · have hce : (⟨c, hcW⟩ : Fin W_Y) = blockEmb n hW1 ⟨c - n, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hce]; dsimp only [Z₀]; rw [glue_apply_emb, glue_apply_emb,
          ← readBit_fin (classicalRun (xorInCodes inBase (F (x ++ List.ofFn c_R))) z)
            ⟨c - n, by omega⟩,
          readBit_classicalRun_xorInCodes (by rw [hF_len]; exact hin), hF_len,
          ite_eq_right (by dsimp; omega), Bool.xor_false, readBit_fin]
      · dsimp only [Z₀]
        rw [glue_of_not (blockEmb n hW1) _ _ (fun j hj ↦ by
            have := j.2; have := congrArg Fin.val hj; simp at this; omega),
          glue_of_not (blockEmb n hW1) _ _ (fun j hj ↦ by
            have := j.2; have := congrArg Fin.val hj; simp at this; omega)]
    · rw [readBit_of_le _ (not_lt.mp hcW), readBit_of_le _ (not_lt.mp hcW)]

/-- Semantics of the relabeled Stage-2 output decoder circuit `revGsS2O`. -/
theorem stage2_outRev_sem_bridge {n W1 W_Y bP nRC M_q rCoinBase s2RecBase s2ScrBase outWire
    outStart revW : ℕ}
    (hW1 : n + W1 ≤ W_Y) (hrc_ge : n + W1 ≤ rCoinBase)
    (hrc_rec : rCoinBase + nRC ≤ s2RecBase) (hrec_scr : s2RecBase + M_q * bP ≤ s2ScrBase)
    (hscr_out : s2ScrBase + outStart ≤ outWire) (hout_lt : outWire < W_Y)
    (hb1 : n + M_q * bP ≤ outStart) (hb2 : revW = outStart + 1)
    {revGs : List GateCode} (hcl : IsClassical revW revGs)
    {outFn : List Bool → Bool}
    (hsem : ∀ (X : Fin revW → Bool),
      (∀ w, n + M_q * bP ≤ w → w < outStart → readBit X w = false) →
      ∀ c, readBit (classicalRun revGs X) c =
        if outStart ≤ c ∧ c < outStart + 1 then
          readBit X c ^^
            ([outFn (List.ofFn fun i : Fin (n + M_q * bP) ↦ readBit X i.val)]).getD
              (c - outStart) false
        else readBit X c)
    (x : List Bool) (hx : x.length = n)
    (c_R : Fin nRC → Bool) (ys : Fin M_q → (Fin bP → Bool))
    (yHon : Fin M_q → (Fin bP → Bool)) (target : Bool)
    (hhon : outFn (x ++ flattenRec yHon) = target) :
    let bgFull : Fin W_Y → Bool :=
      stage2Bg (W_Y := W_Y) (n := n) (rCoinBase := rCoinBase) (s2RecBase := s2RecBase)
        x c_R ys M_q le_rfl
    ∃ bgOut : Fin W_Y → Bool,
      (∀ Φ : Qubits W1,
        Circuit.eval
            (Circuit.ofCodes W_Y
              (revGs.map (relabelGate (mapS2OWire n (M_q * bP) s2RecBase s2ScrBase outStart
                outWire))))
            (embedState (blockEmb n hW1) bgFull Φ) =
          embedState (blockEmb n hW1) bgOut Φ) ∧
      (∀ i : Fin nRC, bgOut ⟨rCoinBase + i.val, by omega⟩ = c_R i) ∧
      (∀ q : Fin M_q, ∀ j : Fin bP,
        bgOut ⟨s2RecBase + q.val * bP + j.val, by
          have h1 : (q.val + 1) * bP ≤ M_q * bP := Nat.mul_le_mul_right bP q.2
          rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩ = ys q j) ∧
      (ys = yHon → bgOut ⟨outWire, hout_lt⟩ = target) := by
  intro bgFull
  have hmap_lt : ∀ w < revW,
      mapS2OWire n (M_q * bP) s2RecBase s2ScrBase outStart outWire w < W_Y :=
    fun _ _ ↦ mapS2OWire_lt hW1 hrec_scr hscr_out hout_lt
  have hmap_inj : ∀ w₁ < revW, ∀ w₂ < revW,
      mapS2OWire n (M_q * bP) s2RecBase s2ScrBase outStart outWire w₁ =
        mapS2OWire n (M_q * bP) s2RecBase s2ScrBase outStart outWire w₂ → w₁ = w₂ :=
    fun w₁ hw₁ w₂ hw₂ heq ↦
      mapS2OWire_inj hrc_ge hrc_rec hrec_scr hscr_out (by omega) (by omega) heq
  let eO : Fin revW ↪ Fin W_Y :=
    ⟨fun i ↦ ⟨mapS2OWire n (M_q * bP) s2RecBase s2ScrBase outStart outWire i.val,
        hmap_lt i.val i.2⟩,
     fun a b hab ↦ Fin.ext (hmap_inj a.val a.2 b.val b.2 (congrArg Fin.val hab))⟩
  have hcl_map : IsClassical W_Y
      (revGs.map (relabelGate (mapS2OWire n (M_q * bP) s2RecBase s2ScrBase outStart outWire))) :=
    isClassical_map_relabelGate hmap_lt hmap_inj hcl
  have hdisjO : ∀ i : Fin revW, ∀ j : Fin W1, blockEmb n hW1 j ≠ eO i := fun i j hj ↦ by
    have := j.2
    have hval : n + j.val = (eO i).val := by
      simpa [blockEmb_apply_val, Nat.add_comm] using congrArg Fin.val hj
    change n + j.val = mapS2OWire n (M_q * bP) s2RecBase s2ScrBase outStart outWire i.val at hval
    dsimp only [mapS2OWire] at hval; split_ifs at hval <;> omega
  let bgOut := Function.update bgFull ⟨outWire, hout_lt⟩ (outFn (x ++ flattenRec ys))
  refine ⟨bgOut, fun Φ ↦ ?_, fun i ↦ ?_, fun q j ↦ ?_, fun hy_eq ↦ ?_⟩
  · rw [← sum_smul_ket Φ]
    simp only [map_sum, map_smul, embedState_ket, Circuit.eval_ofCodes_ket hcl_map]
    refine Finset.sum_congr rfl fun z _ ↦ congrArg (Φ.ofLp z • ket ·) ?_
    set Z₀ := glue (blockEmb n hW1) z bgFull
    have hZ₀_split : Z₀ = glue eO (fun i ↦ Z₀ (eO i)) Z₀ := by
      funext w; by_cases hex : ∃ i, eO i = w
      · obtain ⟨i, rfl⟩ := hex; rw [glue_apply_emb]
      · push Not at hex; rw [glue_of_not eO _ _ hex]
    conv_lhs => rw [hZ₀_split]
    rw [classicalRun_map_relabelGate eO (fun _ ↦ rfl) hcl]
    have hscr : ∀ w, n + M_q * bP ≤ w → w < outStart →
        readBit (fun i : Fin revW ↦ Z₀ (eO i)) w = false := by
      intro w hw1 hw2
      have hw_lt : w < revW := by omega
      rw [readBit_of_lt _ hw_lt]; dsimp only [Z₀]
      rw [glue_of_not (blockEmb n hW1) _ _ fun j hj ↦ hdisjO ⟨w, hw_lt⟩ j hj]
      have hev : (eO ⟨w, hw_lt⟩).val = s2ScrBase + (w - (n + M_q * bP)) := by
        change mapS2OWire n (M_q * bP) s2RecBase s2ScrBase outStart outWire w = _
        dsimp only [mapS2OWire]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hw2]
      dsimp only [bgFull, stage2Bg]
      rw [dite_eq_right (by rw [hev]; omega), dite_eq_right (by rw [hev]; omega),
        dite_eq_right (by rw [hev]; omega)]
    have hsem' := hsem (fun i : Fin revW ↦ Z₀ (eO i)) hscr
    let xs := List.ofFn fun i : Fin (n + M_q * bP) ↦ readBit (fun j : Fin revW ↦ Z₀ (eO j)) i.val
    have hxs_eq : xs = x ++ flattenRec ys := by
      apply List.ext_getElem (by simp [xs, length_flattenRec, hx])
      intro i hi1 hi2
      have hi : i < n + M_q * bP := by simpa [xs] using hi1
      have hi_rev : i < revW := by omega
      simp only [xs, List.getElem_ofFn, readBit_of_lt _ hi_rev]
      dsimp only [Z₀]
      rw [glue_of_not (blockEmb n hW1) _ _ fun j hj ↦ hdisjO ⟨i, hi_rev⟩ j hj]
      by_cases hix : i < n
      · rw [List.getElem_append_left (by omega)]
        have hev : (eO ⟨i, hi_rev⟩).val = i := by
          change mapS2OWire n (M_q * bP) s2RecBase s2ScrBase outStart outWire i = i
          dsimp only [mapS2OWire]; rw [ite_eq_left hix]
        dsimp only [bgFull, stage2Bg]
        rw [dite_eq_left (by rw [hev]; exact hix), hev, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega), Option.getD_some]
      · rw [List.getElem_append_right (by omega)]
        have hev : (eO ⟨i, hi_rev⟩).val = s2RecBase + (i - n) := by
          change mapS2OWire n (M_q * bP) s2RecBase s2ScrBase outStart outWire i = _
          dsimp only [mapS2OWire]; rw [ite_eq_right hix, ite_eq_left hi]
        have hb : 0 < bP := by
          by_contra h0; have hb0 : bP = 0 := by omega
          rw [hb0, mul_zero] at hi; omega
        have hq : (i - n) / bP < M_q := (Nat.div_lt_iff_lt_mul hb).mpr (by omega)
        have hj : (i - n) % bP < bP := Nat.mod_lt _ hb
        dsimp only [bgFull, stage2Bg]
        rw [dite_eq_right (by rw [hev]; omega), dite_eq_right (by rw [hev]; omega),
          dite_eq_left (by rw [hev]; omega), dite_eq_left hb]
        have hg := getD_flattenRec ys hq hj
        have hdm : (i - n) / bP * bP + (i - n) % bP = i - n := by
          rw [mul_comm]; exact Nat.div_add_mod (i - n) bP
        rw [hdm, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [length_flattenRec]; omega), Option.getD_some] at hg
        have hsub : (eO ⟨i, hi_rev⟩).val - s2RecBase = i - n := by rw [hev]; omega
        have hfl : i - n < (flattenRec ys).length := by rw [length_flattenRec]; omega
        rw [show (flattenRec ys)[i - x.length]'(by rwa [hx]) = (flattenRec ys)[i - n]'hfl by
            simp [hx], hg]
        exact congr (congrArg ys (Fin.ext (by dsimp; rw [hsub]))) (Fin.ext (by dsimp; rw [hsub]))
    refine funext_readBit fun c ↦ ?_
    by_cases hco : c = outWire
    · subst c
      have hi_lt : outStart < revW := by omega
      have heO_c : eO ⟨outStart, hi_lt⟩ = ⟨outWire, hout_lt⟩ := by
        apply Fin.ext
        change mapS2OWire n (M_q * bP) s2RecBase s2ScrBase outStart outWire outStart = outWire
        dsimp only [mapS2OWire]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [readBit_of_lt _ hout_lt, readBit_of_lt _ hout_lt]
      conv_lhs => rw [← heO_c, glue_apply_emb]
      rw [← readBit_fin (classicalRun revGs (fun i ↦ Z₀ (eO i))) ⟨outStart, hi_lt⟩,
        hsem' outStart, ite_eq_left (by omega), Nat.sub_self,
        show (List.ofFn fun i : Fin (n + M_q * bP) ↦
          readBit (fun j : Fin revW ↦ Z₀ (eO j)) i.val) = xs from rfl, hxs_eq,
        readBit_of_lt _ hi_lt, heO_c]
      have hZ0 : Z₀ ⟨outWire, hout_lt⟩ = false := by
        dsimp only [Z₀]
        rw [glue_of_not (blockEmb n hW1) _ _ fun j hj ↦ hdisjO ⟨outStart, hi_lt⟩ j
          (by rw [heO_c]; exact hj)]
        dsimp only [bgFull, stage2Bg]
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
      rw [hZ0, Bool.false_xor, glue_of_not (blockEmb n hW1) _ _ fun j hj ↦
          hdisjO ⟨outStart, hi_lt⟩ j (by rw [heO_c]; exact hj)]
      simp [bgOut]
    · by_cases hcW : c < W_Y
      · rw [readBit_of_lt _ hcW, readBit_of_lt _ hcW]
        have hlhs : (glue eO (classicalRun revGs (fun i ↦ Z₀ (eO i))) Z₀) ⟨c, hcW⟩ =
            Z₀ ⟨c, hcW⟩ := by
          by_cases hex : ∃ i : Fin revW, eO i = ⟨c, hcW⟩
          · obtain ⟨i, hi⟩ := hex
            rw [← hi, glue_apply_emb, ← readBit_fin (classicalRun revGs (fun i ↦ Z₀ (eO i))) i,
              hsem' i.val]
            have hnot_out : ¬ (outStart ≤ i.val ∧ i.val < outStart + 1) := by
              intro h
              have hv : mapS2OWire n (M_q * bP) s2RecBase s2ScrBase outStart outWire i.val = c :=
                congrArg Fin.val hi
              dsimp only [mapS2OWire] at hv
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at hv
              exact hco hv.symm
            rw [ite_eq_right hnot_out, readBit_of_lt _ i.2, hi]
          · push Not at hex; rw [glue_of_not eO _ _ hex]
        rw [hlhs]
        by_cases hc1 : n ≤ c ∧ c < n + W1
        · have hce : (⟨c, hcW⟩ : Fin W_Y) = blockEmb n hW1 ⟨c - n, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [hce]; dsimp only [Z₀]; rw [glue_apply_emb, glue_apply_emb]
        · dsimp only [Z₀, bgOut]
          rw [glue_of_not (blockEmb n hW1) _ _ (fun j hj ↦ by
              have := j.2; have := congrArg Fin.val hj; simp at this; omega),
            glue_of_not (blockEmb n hW1) _ _ (fun j hj ↦ by
              have := j.2; have := congrArg Fin.val hj; simp at this; omega),
            Function.update_of_ne (fun h ↦ hco (congrArg Fin.val h))]
      · rw [readBit_of_le _ (not_lt.mp hcW), readBit_of_le _ (not_lt.mp hcW)]
  · dsimp only [bgOut]
    rw [Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]
    dsimp only [bgFull, stage2Bg]
    rw [dite_eq_right (by omega), dite_eq_left (by omega)]
    congr 1; exact Fin.ext (by dsimp; omega)
  · dsimp only [bgOut]
    have h1 : (q.val + 1) * bP ≤ M_q * bP := Nat.mul_le_mul_right bP q.2
    rw [Nat.add_mul, Nat.one_mul] at h1
    rw [Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]
    dsimp only [bgFull, stage2Bg]
    have hb : 0 < bP := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega),
      dite_eq_left hb]
    have hsub : s2RecBase + q.val * bP + j.val - s2RecBase = j.val + bP * q.val := by
      ring_nf; omega
    have hdiv : (s2RecBase + q.val * bP + j.val - s2RecBase) / bP = q.val := by
      rw [hsub, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt j.2, zero_add]
    have hmod : (s2RecBase + q.val * bP + j.val - s2RecBase) % bP = j.val := by
      rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
    refine congr (congrArg ys (Fin.ext hdiv)) (Fin.ext hmod)
  · subst hy_eq; dsimp only [bgOut]; rw [Function.update_self]; exact hhon

end Papers.arxiv_2403_09994
