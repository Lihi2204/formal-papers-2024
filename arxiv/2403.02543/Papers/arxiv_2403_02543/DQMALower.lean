module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, Vishnu Iyer,
   Simon C. Marshall, Ronak Ramachandran, "PDQMA = DQMA = NEXP: QMA With Hidden Variables and
   Non-collapsing Measurements", arXiv:2403.02543, https://arxiv.org/abs/2403.02543. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.EXP
public import Papers.arxiv_2403_02543.Defs
public import Papers.arxiv_2403_02543.DQMALowerComplete

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
import CslibFrontier.Foundations.Data.BitString.List.Binary
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_02543.AffineCubeInterpPoly
import Papers.arxiv_2403_02543.AffineCubeLDT
import Papers.arxiv_2403_02543.AffineCubeRREF
import Papers.arxiv_2403_02543.FiniteFieldInterp
import Papers.arxiv_2403_02543.PCPAlgebra
import Papers.arxiv_2403_02543.PCPNEXP
import Papers.arxiv_2403_02543.PCPOuterCodec
import Papers.arxiv_2403_02543.PDQMAFiber
import Papers.arxiv_2403_02543.ReversibleClean

/-!
# Soundness of `dqmaLowerVerifier` and Proof of `NEXP ⊆ DQMA`

Proves soundness (`≤ 1 / 3`) of `dqmaLowerVerifier` under every valid hidden-variable theory `T`
via conflict-escape amplification and the affine-cube low-degree test, and combines it with
`dqmaLower_complete` to establish `NEXP ⊆ DQMA` (`NEXP_subset_DQMA`).

## Main results

* `Papers.arxiv_2403_02543.NEXP_subset_DQMA`: every language in `NEXP` belongs to `DQMA_std`.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.BitString Cslib.Complexity Cslib.Quantum Cslib.Quantum.GateCode
open Turing.MultiTapeTM ComputableInPolyTime Matrix Finset Real
open scoped BigOperators

/-! ### Part 3: Soundness of `dqmaLowerVerifier` (`≤ 1 / 3`) and `NEXP ⊆ DQMA` -/

private theorem dqmaPostState_eq_of_eq_sound {K : ℕ} (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N outStart : ℕ → ℕ) (x : List Bool) {m : ℕ}
    (hWR : fiberWitLen K N x.length + fiberCoinsLen K C N x.length ≤ m)
    {w₁ w₂ : Fin (fiberWitLen K N x.length) → Bool}
    {r₁ r₂ : Fin (fiberCoinsLen K C N x.length) → Bool}
    (h : dqmaPostState K V_pcp C N outStart x m w₁ r₁ =
      dqmaPostState K V_pcp C N outStart x m w₂ r₂) :
    w₁ = w₂ ∧ r₁ = r₂ := by
  refine ⟨funext fun i => ?_, funext fun j => ?_⟩
  · have := congrFun h ⟨i.val, by omega⟩; simpa [dqmaPostState_apply, i.isLt] using this
  · have := congrFun h ⟨fiberWitLen K N x.length + j.val, by omega⟩
    have h1 : ¬ fiberWitLen K N x.length + j.val < fiberWitLen K N x.length := by omega
    have h2 : fiberWitLen K N x.length + j.val <
        fiberWitLen K N x.length + fiberCoinsLen K C N x.length := by omega
    simp only [dqmaPostState_apply, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left] at this
    exact this

private theorem norm_castQubits_sound {m₁ m₂ : ℕ} (h : m₁ = m₂) (ψ : Qubits m₁) :
    ‖(h ▸ ψ : Qubits m₂)‖ = ‖ψ‖ := by
  subst h; rfl

private theorem acceptProb_eq_of_fields_sound (V : DQPVerifier) (T : HiddenVariableTheory)
    (x : List Bool) {W anc m : ℕ}
    (hW : V.witnessLength x.length = W)
    (hAnc : V.ancillaLength x.length = anc)
    (hm : W + anc = m)
    {gs : List DQPGate} (hgs : V.gates x = gs)
    {acc : List Bool × List (List Bool) → Bool} (hacc : V.accept = acc)
    (φ : Qubits W) :
    V.acceptProb T x (hW.symm ▸ φ) =
      ∑ h ∈ (Finset.univ.filter fun h : Fin (gs.length + 1) → Fin (2 ^ m) =>
          acc (x, DQPVerifier.decodeHistory m (gs.length + 1) h) = true),
        hiddenVariableHistoryProb T m gs (hm ▸ witnessInitState (anc := anc) φ) h := by
  subst hW; subst hAnc; subst hm; subst hgs; subst hacc; rw [Finset.sum_filter]; rfl

private theorem stateAt_cast_dqmaInit_sound {K : ℕ} (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N outStart : ℕ → ℕ) (x : List Bool) (gs : List DQPGate) (t : ℕ)
    (φ : Qubits (fiberWitLen K N x.length)) {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (ψ : Qubits m₁) (h : stateAt m₁ gs ψ t = dqmaInitState K V_pcp C N outStart x m₁ φ) :
    stateAt m₂ gs (hm ▸ ψ) t = dqmaInitState K V_pcp C N outStart x m₂ φ := by
  subst hm; exact h

private theorem card_filter_cast_ofFn_param {n₁ n₂ B₁ B₂ : ℕ} (hn : n₁ = n₂) (hB : B₁ = B₂)
    (P : ℕ → List Bool → Prop)
    (P₁ : (Fin n₁ → Bool) → Prop) [DecidablePred P₁]
    (P₂ : (Fin n₂ → Bool) → Prop) [DecidablePred P₂]
    (h₁ : ∀ r, P₁ r ↔ P B₁ (List.ofFn r))
    (h₂ : ∀ r, P₂ r ↔ P B₂ (List.ofFn r)) :
    (Finset.univ.filter P₁).card = (Finset.univ.filter P₂).card := by
  subst hn; subst hB
  congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (h₁ r).trans (h₂ r).symm

private theorem sum_union_le_add {α : Type*} [DecidableEq α] (w : α → ℝ) (hw : ∀ h, 0 ≤ w h)
    (A B : Finset α) : (∑ h ∈ A ∪ B, w h) ≤ (∑ h ∈ A, w h) + ∑ h ∈ B, w h := by
  have h1 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := w)
  have h2 : 0 ≤ ∑ h ∈ A ∩ B, w h := Finset.sum_nonneg fun h _ => hw h
  linarith only [h1, h2]

private theorem sum_biUnion_le_sum {α ι : Type*} [DecidableEq α] (w : α → ℝ) (hw : ∀ h, 0 ≤ w h)
    (S : Finset ι) (F : ι → Finset α) :
    (∑ h ∈ S.biUnion F, w h) ≤ ∑ i ∈ S, ∑ h ∈ F i, w h := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_add w hw _ _).trans (add_le_add le_rfl ih)

private theorem sum_le_cons_add_conf {α β γ : Type*} [Fintype β]
    (w : α → ℝ) (hw : ∀ h, 0 ≤ w h)
    (H_acc H_cons : Finset α) (Bad : Finset γ) (H_conf : β → γ → Finset α)
    (hcover : ∀ h ∈ H_acc, 0 < w h → h ∈ H_cons ∨ ∃ r i, i ∈ Bad ∧ h ∈ H_conf r i) :
    (∑ h ∈ H_acc, w h) ≤
      (∑ h ∈ H_cons, w h) + ∑ r : β, ∑ i ∈ Bad, ∑ h ∈ H_conf r i, w h := by
  classical
  let H_acc_pos := H_acc.filter fun h => 0 < w h
  have hacc_pos_eq : (∑ h ∈ H_acc, w h) = ∑ h ∈ H_acc_pos, w h := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun h hh hnot => ?_
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨hh, lt_of_le_of_ne (hw h) (Ne.symm hne)⟩)
  let H_allConf := (Finset.univ : Finset β).biUnion fun r => Bad.biUnion fun i => H_conf r i
  have hsub_union : H_acc_pos ⊆ H_cons ∪ H_allConf := by
    intro h hh
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hh
    rcases hcover h h1 h2 with hc | ⟨r, i, hi, hri⟩
    · exact Finset.mem_union_left _ hc
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨i, hi, hri⟩⟩)
  have hconf_bi : (∑ h ∈ H_allConf, w h) ≤ ∑ r : β, ∑ i ∈ Bad, ∑ h ∈ H_conf r i, w h := by
    calc (∑ h ∈ H_allConf, w h)
        ≤ ∑ r : β, ∑ h ∈ Bad.biUnion (fun i => H_conf r i), w h := sum_biUnion_le_sum w hw _ _
      _ ≤ ∑ r : β, ∑ i ∈ Bad, ∑ h ∈ H_conf r i, w h :=
          Finset.sum_le_sum fun r _ => sum_biUnion_le_sum w hw _ _
  rw [hacc_pos_eq]
  calc (∑ h ∈ H_acc_pos, w h)
      ≤ ∑ h ∈ (H_cons ∪ H_allConf), w h :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_union fun h _ _ => hw h
    _ ≤ (∑ h ∈ H_cons, w h) + ∑ h ∈ H_allConf, w h := sum_union_le_add w hw _ _
    _ ≤ (∑ h ∈ H_cons, w h) + ∑ r : β, ∑ i ∈ Bad, ∑ h ∈ H_conf r i, w h :=
        add_le_add le_rfl hconf_bi

private theorem sum_checkpoint_zero {T : HiddenVariableTheory} (hM : MarginalizationAxiom T)
    (m : ℕ) (gs : List DQPGate) {ψ₀ : Qubits m} (hψ₀ : ‖ψ₀‖ = 1)
    (t0 : ℕ) (ht0 : t0 ≤ gs.length) (S : Finset (Fin (2 ^ m))) :
    (∑ h ∈ (Finset.univ.filter fun h : Fin (gs.length + 1) → Fin (2 ^ m) =>
        h ⟨t0, by omega⟩ ∈ S), hiddenVariableHistoryProb T m gs ψ₀ h) =
      ∑ u ∈ S, ‖(stateAt m gs ψ₀ t0).ofLp ((BitString.equivFin m).symm u)‖ ^ 2 := by
  classical
  have hev := sum_hiddenVariableHistoryProb_checkpoint_event hM m gs hψ₀ (R := 0)
    (fun _ => t0) (fun _ _ _ => le_rfl) ht0 (fun v => v 0 ∈ S)
  convert hev.trans ?_
  refine Finset.sum_nbij' (fun v => v 0) (fun u _ => u)
    (fun v hv => (Finset.mem_filter.mp hv).2)
    (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
    (fun v _ => funext fun r => by rw [Fin.eq_zero r]) (fun _ _ => rfl)
    (fun v _ => by simp [checkpointProb_eq])

private theorem dqmaLower_sound {K : ℕ} (hK : 0 < K)
    (V_pcp : PCPAlphaVerifier (List Bool) (Fin K)) (hV_pt : V_pcp.PolyTime encBits (encFin K))
    (C N outStart hashOutStart : ℕ → ℕ) (gen hashGen : List Bool → List GateCode)
    (hC_pt : ComputableInPolyTime C encUnary encUnary)
    (hN_pt : ComputableInPolyTime N encUnary encUnary)
    (hOS_pt : ComputableInPolyTime outStart encUnary encUnary)
    (hHOS_pt : ComputableInPolyTime hashOutStart encUnary encUnary)
    (hgen_pt : ComputableInPolyTime gen encBits (encList encGateCode))
    (hHgen_pt : ComputableInPolyTime hashGen encBits (encList encGateCode))
    (hOS_ge : ∀ n, fiberInLen K C N n + n + 1 ≤ outStart n)
    (hgen_cls : ∀ x W, outStart x.length + fiberOutLen K N x.length ≤ W → IsClassical W (gen x))
    (hgen_sem : ∀ (x : List Bool) (W : ℕ), outStart x.length + fiberOutLen K N x.length ≤ W →
      ∀ (X : Fin W → Bool),
      (∀ p, fiberInLen K C N x.length ≤ p → p < outStart x.length → readBit X p = false) →
      let inp := (List.range (fiberInLen K C N x.length)).map (readBit X)
      ∀ p, readBit (classicalRun (gen x) X) p =
        if outStart x.length ≤ p ∧ p < outStart x.length + fiberOutLen K N x.length then
          readBit X p ^^ (fiberMapBits K V_pcp C N (x.length, inp ++ x)).getD
            (p - outStart x.length) false
        else readBit X p)
    (hHOS_ge : ∀ n, hashInLen n + n + 1 ≤ hashOutStart n)
    (hHcls : ∀ x W, hashOutStart x.length + x.length ≤ W → IsClassical W (hashGen x))
    (hHtgt : ∀ x c, c ∈ hashGen x → hashInLen x.length ≤ target c)
    (hHsem : ∀ (xLen k W : ℕ),
      let n := xLen + k
      hashOutStart n + n ≤ W →
      ∀ (X : Fin W → Bool),
      (∀ p, hashInLen n ≤ p → p < hashOutStart n → readBit X p = false) →
      (∀ p, xLen ≤ p → p < n → readBit X p = false) →
      let xBits := (List.range xLen).map (readBit X)
      let seedBits := (List.range (6 * gfHalfDeg n)).map fun j => readBit X (n + j)
      ∀ p, readBit (classicalRun (hashGen (hashParamBits xLen k)) X) p =
        if hashOutStart n ≤ p ∧ p < hashOutStart n + k then
          readBit X p ^^
            (gfHash3Bits (gfHalfDeg n) k seedBits xBits).getD (p - hashOutStart n) false
        else readBit X p)
    (T : HiddenVariableTheory) (hT : IsValidHiddenVariableTheory T)
    (x : List Bool) (hC_ge : V_pcp.coins x ≤ C x.length) (hN6 : 6 ≤ N x.length)
    (hqs_len : ∀ ρ, ρ.length = V_pcp.coins x → (V_pcp.queries (x, ρ)).length ≤ 2)
    (hsound : ∀ pf : ℕ → Fin K, V_pcp.acceptProb x pf ≤ 1 / 1000)
    (φ : Qubits (fiberWitLen K N x.length)) (hφ_unit : ‖φ‖ = 1) :
    let V := dqmaLowerVerifier K hK V_pcp hV_pt C N outStart hashOutStart gen hashGen
      hC_pt hN_pt hOS_pt hHOS_pt hgen_pt hHgen_pt hOS_ge hgen_cls hHOS_ge hHcls
    V.acceptProb T x φ ≤ 1 / 3 := by
  intro V
  classical
  rcases hT with ⟨hM, hI, _⟩
  obtain ⟨p, hp_eq⟩ : ∃ p, p = fiberPrime K N x.length := ⟨_, rfl⟩
  let b := fiberElemBits K N x.length
  let B := fiberRandBits K N x.length
  let NN := N x.length
  let W := fiberWitLen K N x.length
  let R := fiberCoinsLen K C N x.length
  let OS := outStart x.length
  let outL := fiberOutLen K N x.length
  let ancStart := OS + outL
  let m := dqmaTotalWidth K N outStart hashOutStart x.length
  let gs := dqmaLowerGates K C N outStart gen hashGen x
  let t0 := R + (gen x).length
  let L_sr := (dqmaLowerSuperRound K N outStart hashGen x.length).length
  let R_jug := dqmaJuggleRounds K N x.length
  let K_conf := dqmaConfSweeps K N x.length
  let swLen := (escapeSweep hashGen (NN * b) b ancStart).length
  have ⟨hp_prime, hKp, hp_large, hNN_deg⟩ := hp_eq ▸ fiberPrime_spec K N x.length
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_pos : 0 < p := hp_prime.pos
  have hb_lt : p < 2 ^ b := hp_eq ▸ fiberPrime_lt_two_pow_elemBits K N x.length
  have hb_ge24 : 24 ≤ b := fiberElemBits_ge_24 K N x.length
  have hb_ub : 2 ^ b ≤ 2 ^ 24 + 2 * p := hp_eq ▸ two_pow_fiberElemBits_le K N x.length
  have hOS_in : W + R + x.length + 1 ≤ OS := hOS_ge x.length
  have hm_def : m = ancStart +
      (hashOutStart (W + dqmaHashK K N x.length) + (W + dqmaHashK K N x.length)) +
      (hashOutStart (b + (b + 1)) + (b + (b + 1))) :=
    dqmaTotalWidth_eq K N outStart hashOutStart x.length
  have hW_le : W ≤ m := by dsimp only [ancStart] at hm_def; omega
  have hWR_le : W + R ≤ m := by dsimp only [ancStart] at hm_def; omega
  have hOS_le : OS + outL ≤ m := by dsimp only [ancStart] at hm_def; omega
  have hNb_W : NN * b + b = W := by
    have : W = (NN + 1) * b := rfl
    rw [Nat.succ_mul] at this; exact this.symm
  have hNb_m : NN * b + b ≤ m := by omega
  have hex_ψ₀ : ∃ ψ₀ : Qubits m,
      ‖ψ₀‖ = 1 ∧
      V.acceptProb T x φ =
        (∑ h ∈ (Finset.univ.filter fun h : Fin (gs.length + 1) → Fin (2 ^ m) =>
            dqmaLowerAcceptFn K hK V_pcp C N outStart gen hashGen
              (x, DQPVerifier.decodeHistory m (gs.length + 1) h) = true),
          hiddenVariableHistoryProb T m gs ψ₀ h) ∧
      stateAt m gs ψ₀ t0 = dqmaInitState K V_pcp C N outStart x m φ := by
    have hm_eq : W + (m - W) = m := Nat.add_sub_of_le hW_le
    refine ⟨hm_eq ▸ witnessInitState (anc := m - W) φ, ?_, ?_, ?_⟩
    · exact (norm_castQubits_sound hm_eq _).trans (by rw [norm_witnessInitState, hφ_unit])
    · have hW_eq : V.witnessLength x.length = W := rfl
      have hAnc_eq : V.ancillaLength x.length = m - W := rfl
      have hgs_eq : V.gates x = gs := rfl
      have hacc_fn : V.accept = dqmaLowerAcceptFn K hK V_pcp C N outStart gen hashGen := rfl
      exact acceptProb_eq_of_fields_sound V T x hW_eq hAnc_eq hm_eq hgs_eq hacc_fn φ
    · have h1 := stateAt_dqmaLowerGates_init (hashOutStart := hashOutStart) (hashGen := hashGen)
        V_pcp hOS_ge hgen_cls hgen_sem x φ
      dsimp only at h1
      have h1' : stateAt (W + (m - W)) gs (witnessInitState (anc := m - W) φ) t0 =
          dqmaInitState K V_pcp C N outStart x (W + (m - W)) φ := by
        dsimp only [W, m, gs, t0, R]; exact h1
      exact stateAt_cast_dqmaInit_sound V_pcp C N outStart x gs t0 φ hm_eq _ h1'
  obtain ⟨ψ₀, hψ₀_unit, hacc_eq, hst_init⟩ := hex_ψ₀
  rw [hacc_eq]
  have hst_sample (r : ℕ) (hr : r ≤ R_jug) : stateAt m gs ψ₀ (t0 + r * L_sr) =
      dqmaInitState K V_pcp C N outStart x m φ := by
    rw [stateAt_dqmaLowerGates_sample (gen := gen) (hashOutStart := hashOutStart)
      hOS_ge hHOS_ge hHcls x ψ₀ hr, hst_init]
  have hts_le (r : Fin (R_jug + 1)) : t0 + r.val * L_sr ≤ gs.length := by
    dsimp only [gs, L_sr, t0, R, R_jug]
    rw [dqmaLowerGates_eq]
    simp only [List.length_append, length_hadamardSeq, codesToDQPGates_eq, List.length_map,
      length_repeatCircuit]
    have : r.val * (dqmaLowerSuperRound K N outStart hashGen x.length).length ≤
        dqmaJuggleRounds K N x.length *
          (dqmaLowerSuperRound K N outStart hashGen x.length).length :=
      Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp r.isLt)
    omega
  -- Choose `f : F^NN → F` maximizing `‖φ(encZY z y)‖²` over `y : ZMod p`.
  have hex_max (z : Fin NN → ZMod p) :
      ∃ y₀ : ZMod p, ∀ y : ZMod p,
        ‖φ.ofLp (encZY hb_lt z y)‖ ^ 2 ≤ ‖φ.ofLp (encZY hb_lt z y₀)‖ ^ 2 := by
    obtain ⟨y₀, -, hy₀⟩ := Finset.exists_max_image Finset.univ
      (fun y : ZMod p => ‖φ.ofLp (encZY hb_lt z y)‖ ^ 2) ⟨0, Finset.mem_univ _⟩
    exact ⟨y₀, fun y => hy₀ y (Finset.mem_univ y)⟩
  let f : (Fin NN → ZMod p) → ZMod p := fun z => (hex_max z).choose
  have hf_max (z : Fin NN → ZMod p) (y : ZMod p) :
      ‖φ.ofLp (encZY hb_lt z y)‖ ^ 2 ≤ ‖φ.ofLp (encZY hb_lt z (f z))‖ ^ 2 :=
    (hex_max z).choose_spec y
  -- Bad states `xBad` with `y ≠ f(z)` and positive support in `ψ_init`.
  let IsBadState (i : Fin (2 ^ m)) : Prop :=
    0 < ‖(dqmaInitState K V_pcp C N outStart x m φ).ofLp ((BitString.equivFin m).symm i)‖ ^ 2 ∧
    ∃ (r_c : Fin R → Bool) (z : Fin NN → ZMod p) (y : ZMod p),
      y ≠ f z ∧ (BitString.equivFin m).symm i = dqmaPostState K V_pcp C N outStart x m
        (encZY hb_lt z y) r_c
  let GoodRW (r_c : Fin R → Bool) (wBits : Fin W → Bool) : Prop :=
    let ρ := (List.ofFn r_c).take (V_pcp.coins x)
    let dirs := extractDirsNat p B NN ((List.ofFn r_c).drop (C x.length))
    let v0 := listToVec (N := NN) p dirs.1
    let v1 := listToVec (N := NN) p dirs.2.1
    let v2 := listToVec (N := NN) p dirs.2.2.1
    let v3 := listToVec (N := NN) p dirs.2.2.2
    let qs := V_pcp.queries (x, ρ)
    let w : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 0 0))
    let w' : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 1 0))
    let U := rrefBasis [w' - w, v0, v1, v2, v3]
    let z := listToVec (N := NN) p (unpackRawUnaryList p b NN ((List.ofFn wBits).take (NN * b)))
    (canonRep U w z).1 = true ∧
      FiberConsGood K hK V_pcp p NN x ρ v0 v1 v2 v3 f (canonRep U w z).2
  let H_acc := Finset.univ.filter fun h : Fin (gs.length + 1) → Fin (2 ^ m) =>
    dqmaLowerAcceptFn K hK V_pcp C N outStart gen hashGen
      (x, DQPVerifier.decodeHistory m (gs.length + 1) h) = true
  let H_conf (r : Fin (R_jug + 1)) (i : Fin (2 ^ m)) :=
    Finset.univ.filter fun h : Fin (gs.length + 1) → Fin (2 ^ m) =>
      h ⟨t0 + r.val * L_sr, by have := hts_le r; omega⟩ = i ∧
      dqmaYConstOk K C N outStart gen hashGen x (DQPVerifier.decodeHistory m (gs.length + 1) h) =
        true
  let GoodInit : Finset (Fin (2 ^ m)) :=
    Finset.univ.filter fun i => ∃ (r_c : Fin R → Bool) (wBits : Fin W → Bool),
      GoodRW r_c wBits ∧ i = BitString.equivFin m (dqmaPostState K V_pcp C N outStart x m wBits r_c)
  let H_cons := Finset.univ.filter fun h : Fin (gs.length + 1) → Fin (2 ^ m) =>
    h ⟨t0, by have := hts_le ⟨0, Nat.succ_pos _⟩; omega⟩ ∈ GoodInit
  -- Claim 1: every positive-probability `h ∈ H_acc` belongs to `H_cons` or some `H_conf r i`
  -- with `IsBadState i`.
  have hcover : ∀ h ∈ H_acc, 0 < hiddenVariableHistoryProb T m gs ψ₀ h →
      h ∈ H_cons ∨ ∃ (r : Fin (R_jug + 1)) (i : Fin (2 ^ m)), IsBadState i ∧ h ∈ H_conf r i := by
    intro h hh hpos
    have hacc := (Finset.mem_filter.mp hh).2
    rw [dqmaLowerAcceptFn_eq] at hacc; dsimp only at hacc
    rw [← hp_eq] at hacc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
    rcases hacc with ⟨⟨⟨⟨⟨⟨⟨⟨hyConst, hok0⟩, heOk⟩, hsamplesOk⟩, hbuilt1⟩, hlowOk⟩, hvalW_lt⟩,
      hvalW'_lt⟩, hverd⟩
    by_cases hbad : ∃ (r : Fin (R_jug + 1)), IsBadState (h ⟨t0 + r.val * L_sr,
        by have := hts_le r; omega⟩)
    · right
      obtain ⟨r, hr_bad⟩ := hbad
      exact ⟨r, h ⟨t0 + r.val * L_sr, by have := hts_le r; omega⟩, hr_bad,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hyConst⟩⟩
    · left
      push Not at hbad
      have hsupp0 := hvHistoryProb_pos_mem_supp hM m gs hψ₀_unit h hpos
        ⟨t0, by have := hts_le ⟨0, Nat.succ_pos _⟩; omega⟩
      rw [hst_init] at hsupp0
      have hne0 : (dqmaInitState K V_pcp C N outStart x m φ).ofLp
          ((BitString.equivFin m).symm (h ⟨t0, by have := hts_le ⟨0, Nat.succ_pos _⟩; omega⟩)) ≠
            0 := fun h0 => by rw [h0, norm_zero,
              zero_pow two_ne_zero] at hsupp0; exact lt_irrefl 0 hsupp0
      rw [dqmaInitState_apply K V_pcp C N outStart x hWR_le] at hne0
      split_ifs at hne0 with hex0
      · set w₀ := hex0.choose.1
        set r₀ := hex0.choose.2
        have hs0_post : (BitString.equivFin m).symm
            (h ⟨t0, by have := hts_le ⟨0, Nat.succ_pos _⟩; omega⟩) =
            dqmaPostState K V_pcp C N outStart x m w₀ r₀ := hex0.choose_spec.symm
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          r₀, w₀, ?_, (BitString.equivFin m).symm.injective (by simpa using hs0_post)⟩⟩
        -- Every sample `r : Fin (R_jug + 1)` lies in `supp(ψ_init)` with same `(r₀, yOut₀)` and
        -- `w_r = encZY z_r (f z_r)`.
        let S := (List.range (R_jug + 1)).map fun r =>
          (DQPVerifier.decodeHistory m (gs.length + 1) h).getD (t0 + r * L_sr) []
        have hS_get (r : Fin (R_jug + 1)) :
            (DQPVerifier.decodeHistory m (gs.length + 1) h).getD (t0 + r.val * L_sr) [] =
              List.ofFn ((BitString.equivFin m).symm
                (h ⟨t0 + r.val * L_sr, by have := hts_le r; omega⟩)) := by
          rw [DQPVerifier.decodeHistory_eq]
          rw [List.getD_eq_getElem _ _ (by simp; have := hts_le r; omega), List.getElem_ofFn]
        have hs0_list : S.getD 0 [] = List.ofFn (dqmaPostState K V_pcp C N outStart x m w₀ r₀) := by
          dsimp only [S]
          rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
          simpa [hs0_post] using hS_get ⟨0, Nat.succ_pos _⟩
        let ρ := (List.ofFn r₀).take (V_pcp.coins x)
        let dirs := extractDirsNat p B NN ((List.ofFn r₀).drop (C x.length))
        let v0 := listToVec (N := NN) p dirs.1
        let v1 := listToVec (N := NN) p dirs.2.1
        let v2 := listToVec (N := NN) p dirs.2.2.1
        let v3 := listToVec (N := NN) p dirs.2.2.2
        let qs := V_pcp.queries (x, ρ)
        let w : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 0 0))
        let w' : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 1 0))
        obtain ⟨U_nat, hU_nat_eq⟩ : ∃ U_nat,
            U_nat = buildFiberBasisNat K V_pcp p B NN x ρ ((List.ofFn r₀).drop (C x.length)) :=
          ⟨_, rfl⟩
        have ⟨hU_wf, hU_eq, hU_le5, hbit0, hpack₀, _⟩ :=
          pdqmaOutBits_spec K V_pcp C N x hp_eq hC_ge w₀ r₀
        rw [← hU_nat_eq] at hU_wf hU_eq hU_le5
        have ⟨hρ0, hv0, _⟩ := dqmaPostState_drop_eq K V_pcp C N outStart x hC_ge hWR_le w₀ r₀
        have hs0_raw :
            ((List.range (dqmaJuggleRounds K N x.length + 1)).map fun r =>
              (DQPVerifier.decodeHistory m (gs.length + 1) h).getD
                (fiberCoinsLen K C N x.length + (gen x).length +
                  r * (dqmaLowerSuperRound K N outStart hashGen x.length).length) []).getD 0 [] =
            List.ofFn (dqmaPostState K V_pcp C N outStart x m w₀ r₀) := hs0_list
        have hok_true : (pdqmaOutBits K V_pcp C N x w₀ r₀).getD 0 false = true := by
          have hOS_lt : OS < m := by
            have : 1 ≤ outL := by dsimp only [outL]; rw [fiberOutLen_eq]; omega
            omega
          rw [hs0_raw, List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; exact hOS_lt),
            List.getElem_ofFn] at hok0
          have h0 := dqmaPostState_out_eq K V_pcp C N outStart x (by omega) hOS_le w₀ r₀ 0
            (by rw [fiberOutLen_eq]; omega)
          simpa [Nat.add_zero] using h0.symm.trans hok0
        rw [hbit0, Bool.and_eq_true] at hok_true
        have he_drop : (((S.getD 0 []).drop (OS + 1)).take (NN * b)) =
            ((pdqmaOutBits K V_pcp C N x w₀ r₀).drop 1).take (NN * b) := by
          have hlen_o := (pdqmaOutBits_spec K V_pcp C N x hp_eq hC_ge w₀ r₀).2.2.2.2.2
          have houtL_eq : 1 + NN * b = outL := rfl
          apply List.ext_getElem
          · simp only [List.length_take, List.length_drop, hs0_list, List.length_ofFn,
            hlen_o]; omega
          · intro i hi _
            simp only [List.length_take, List.length_drop, hs0_list, List.length_ofFn] at hi
            have hilt : i < NN * b := lt_of_lt_of_le hi (Nat.min_le_left _ _)
            have hi_m : OS + 1 + i < m := by omega
            have hi_m' : OS + (1 + i) < m := by omega
            simp only [List.getElem_take, List.getElem_drop, hs0_list, List.getElem_ofFn]
            have hk := dqmaPostState_out_eq K V_pcp C N outStart x (by omega) hOS_le w₀ r₀ (1 + i)
              (by change 1 + i < outL; omega)
            have hidx : (⟨OS + 1 + i, hi_m⟩ : Fin m) = ⟨OS + (1 + i), hi_m'⟩ :=
              Fin.ext (Nat.add_assoc OS 1 i)
            rw [hidx, hk, List.getD_eq_getElem _ _ (by rw [hlen_o]; omega)]
        have he_vec : listToVec (N := NN) p
            (unpackRawUnaryList p b NN (((S.getD 0 []).drop (OS + 1)).take (NN * b))) =
            (canonRep (rrefBasis [w' - w, v0, v1, v2, v3]) w
              (listToVec (N :=
                NN) p (unpackRawUnaryList p b NN ((List.ofFn w₀).take (NN * b))))).2 := by
          rw [he_drop, hpack₀]
          have hcr := canonRepNat_eq_canonRep (N := NN) (p := p) U_nat hU_wf
            (length_queryToFieldVec NN (qs.getD 0 0))
            (length_unpackRawUnaryList p b NN ((List.ofFn w₀).take (NN * b)))
          rw [hU_eq, listToVec_queryToFieldVec] at hcr
          rw [← hU_nat_eq]; exact hcr.2
        let zyList := S.map (decodeSampleZY p b NN)
        have hzy_inRange : ∀ zy ∈ zyList, zy.1.length = NN ∧ (∀ a ∈ zy.1, a < p) ∧ zy.2 < p := by
          intro zy hzy
          rw [allSamplesInRange_eq] at hsamplesOk
          rw [List.all_eq_true] at hsamplesOk
          have hmem := hsamplesOk zy hzy
          simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hmem
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hzy
          exact ⟨length_unpackRawUnaryList _ _ _ _, hmem.1, hmem.2⟩
        have hzy_is_f : ∀ zy ∈ zyList, zy.2 = (f (listToVec (N := NN) p zy.1)).val := by
          intro zy hzy
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hzy
          obtain ⟨r, hr_mem, rfl⟩ := List.mem_map.mp hs
          let rF : Fin (R_jug + 1) := ⟨r, List.mem_range.mp hr_mem⟩
          have hsr := hvHistoryProb_pos_mem_supp hM m gs hψ₀_unit h hpos
            ⟨t0 + rF.val * L_sr, by have := hts_le rF; omega⟩
          rw [hst_sample rF.val (Nat.lt_succ_iff.mp rF.isLt)] at hsr
          have hner : (dqmaInitState K V_pcp C N outStart x m φ).ofLp
              ((BitString.equivFin m).symm (h ⟨t0 + rF.val * L_sr, by have := hts_le rF; omega⟩)) ≠
                0 := fun h0 => by rw [h0, norm_zero,
                  zero_pow two_ne_zero] at hsr; exact lt_irrefl 0 hsr
          rw [dqmaInitState_apply K V_pcp C N outStart x hWR_le] at hner
          split_ifs at hner with hexr
          · set wr := hexr.choose.1
            set rr := hexr.choose.2
            have hsr_eq : (BitString.equivFin m).symm
                (h ⟨t0 + rF.val * L_sr, by have := hts_le rF; omega⟩) =
                dqmaPostState K V_pcp C N outStart x m wr rr := hexr.choose_spec.symm
            have hdec_s : decodeSampleZY p b NN
                ((DQPVerifier.decodeHistory m (gs.length + 1) h).getD (t0 + rF.val * L_sr) []) =
                decodeSampleZY p b NN (List.ofFn wr) := by
              rw [hS_get rF, hsr_eq]
              have htw := (dqmaPostState_drop_eq K V_pcp C N outStart x hC_ge hWR_le wr rr).2.2
              rw [decodeSampleZY_eq, decodeSampleZY_eq]
              have hNb_le : NN * b ≤ W := Nat.mul_le_mul_right b (Nat.le_succ NN)
              have hW_sub : b ≤ W - NN * b := by omega
              rw [show (List.ofFn (dqmaPostState K V_pcp C N outStart x m wr rr)).take (NN * b) =
                    (List.ofFn wr).take (NN * b) by rw [← htw, List.take_take,
                      Nat.min_eq_left hNb_le],
                  show ((List.ofFn (dqmaPostState K V_pcp C N outStart x m wr rr)).drop
                      (NN * b)).take b =
                    ((List.ofFn wr).drop (NN * b)).take b by
                    rw [← htw, List.drop_take, List.take_take, Nat.min_eq_left hW_sub]]
            have ⟨_, hlt1, hlt2⟩ := hzy_inRange _ (List.mem_map.mpr
              ⟨_, List.mem_map.mpr ⟨r, hr_mem, rfl⟩, rfl⟩)
            rw [hdec_s] at hlt1 hlt2 ⊢
            set dec := decodeSampleZY p b NN (List.ofFn wr)
            set zr := listToVec (N := NN) p dec.1
            set yr : ZMod p := ((dec.2 : ℕ) : ZMod p)
            have hwr_enc : wr = encZY hb_lt zr yr :=
              wBits_eq_encZY_of_inRange hb_lt wr
                (List.all_eq_true.mpr fun a ha => decide_eq_true (hlt1 a ha)) hlt2
            have hyr_eq : yr = f zr := by
              by_contra hne
              apply hbad rF
              exact ⟨hsr, rr, zr, yr, hne, hwr_enc ▸ hsr_eq⟩
            have hval : dec.2 = yr.val := (ZMod.val_natCast_of_lt hlt2).symm
            rw [hval, hyr_eq]
          · exact absurd rfl hner
        have hzy_raw :
            ((List.range (dqmaJuggleRounds K N x.length + 1)).map fun r =>
              (DQPVerifier.decodeHistory m (gs.length + 1) h).getD
                (fiberCoinsLen K C N x.length + (gen x).length +
                  r * (dqmaLowerSuperRound K N outStart hashGen x.length).length) []).map
              (decodeSampleZY p (fiberElemBits K N x.length) (N x.length)) = zyList := rfl
        rw [hs0_raw, hzy_raw, hρ0] at hbuilt1 hlowOk hvalW_lt hvalW'_lt hverd
        have hU_simp : buildFiberBasisNat K V_pcp p (fiberRandBits K N x.length) (N x.length) x ρ
            ((List.ofFn (dqmaPostState K V_pcp C N outStart x m w₀ r₀)).drop
              (fiberWitLen K N x.length + C x.length)) = U_nat := by
          rw [hU_nat_eq, buildFiberBasisNat_eq, buildFiberBasisNat_eq, hp_eq, hv0]
        rw [hU_simp] at hbuilt1 hlowOk hvalW_lt hvalW'_lt hverd
        have ⟨hbuilt_iff, hbuilt_val⟩ := pdqmaBuildTable_spec (c0 := 1) U_nat hU_le5 hU_wf
          (queryToFieldVec NN (qs.getD 0 0))
          (unpackRawUnaryList p b NN
            (((List.ofFn (dqmaPostState K V_pcp C N outStart x m w₀ r₀)).drop (OS + 1)).take
              (NN * b)))
          (length_queryToFieldVec _ _) (length_unpackRawUnaryList _ _ _ _) zyList hzy_inRange
        have he_vec_post : listToVec (N := NN) p
            (unpackRawUnaryList p b NN
              (((List.ofFn (dqmaPostState K V_pcp C N outStart x m w₀ r₀)).drop (OS + 1)).take
                (NN * b))) =
            (canonRep (rrefBasis [w' - w, v0, v1, v2, v3]) w
              (listToVec (N := NN) p
                (unpackRawUnaryList p b NN ((List.ofFn w₀).take (NN * b))))).2 := by
          rw [← hs0_list]; exact he_vec
        rw [listToVec_queryToFieldVec, he_vec_post] at hbuilt_iff hbuilt_val
        have hall_hits := hbuilt_iff.mp hbuilt1
        have htab_eq_f (t : Fin (U_nat.length + 1) → ZMod p)
            (htne : t (Fin.last U_nat.length) ≠ 0) :
            (((pdqmaBuildTable p 1 U_nat (queryToFieldVec NN (qs.getD 0 0))
                (unpackRawUnaryList p b NN
                  (((List.ofFn (dqmaPostState K V_pcp C N outStart x m w₀ r₀)).drop (OS + 1)).take
                    (NN * b)))
                zyList).2.getD (gridIdx p fun i => ⟨(t i).val, ZMod.val_lt _⟩) 0 : ℕ) : ZMod p) =
              f (pointOfCoords (basisToZMod (N := NN) p U_nat) w
                (canonRep (rrefBasis [w' - w, v0, v1, v2, v3]) w
                  (listToVec (N :=
                    NN) p (unpackRawUnaryList p b NN ((List.ofFn w₀).take (NN * b))))).2
                (fun i => t ⟨i.val, lt_of_lt_of_eq i.isLt
                  (congrArg (· + 1) (basisToZMod_length U_nat hU_wf))⟩)) := by
          rw [hbuilt_val t htne]
          have ⟨hc, _⟩ := hall_hits t htne
          have h0lt : 0 < (zyList.filter fun zy => decide (listToVec (N := NN) p zy.1 =
              pointOfCoords (basisToZMod (N := NN) p U_nat) w
                (canonRep (rrefBasis [w' - w, v0, v1, v2, v3]) w
                  (listToVec (N := NN) p
                    (unpackRawUnaryList p b NN ((List.ofFn w₀).take (NN * b))))).2
                (fun i => t ⟨i.val, lt_of_lt_of_eq i.isLt
                  (congrArg (· + 1) (basisToZMod_length U_nat hU_wf))⟩))).length :=
            Nat.lt_of_lt_of_le Nat.zero_lt_one hc
          rw [List.getD_eq_getElem _ _ h0lt]
          have hmem_f := List.getElem_mem h0lt
          obtain ⟨hmem_zy, hvec_eq⟩ := List.mem_filter.mp hmem_f
          rw [decide_eq_true_eq] at hvec_eq
          rw [hzy_is_f _ hmem_zy, hvec_eq, ZMod.natCast_zmod_val]
        refine ⟨hok_true.1, (table_agree_fiberConsGood_iff hK V_pcp x ρ v0 v1 v2 v3 _ f
          U_nat hU_le5 hU_wf hU_eq _ htab_eq_f).mp
          ⟨hlowOk, hvalW_lt, hvalW'_lt, hverd⟩⟩
      · exact absurd rfl hne0
  -- Claim 2: bound conflict-accepting histories via `dqma_yConflict_stay_prob_le`.
  let BadStates := Finset.univ.filter IsBadState
  have hconf_sum_le :
      (∑ r : Fin (R_jug + 1), ∑ i ∈ BadStates,
        ∑ h ∈ H_conf r i, hiddenVariableHistoryProb T m gs ψ₀ h) ≤ 1 / 1000 := by
    have hper_ri (r : Fin (R_jug + 1)) (i : Fin (2 ^ m)) (hi : i ∈ BadStates) :
        (∑ h ∈ H_conf r i, hiddenVariableHistoryProb T m gs ψ₀ h) ≤
          ‖(dqmaInitState K V_pcp C N outStart x m φ).ofLp ((BitString.equivFin m).symm i)‖ ^ 2 *
            (1 - 1 / (6400 * (b : ℝ) * (2 ^ b : ℝ))) ^ K_conf := by
      obtain ⟨hx_pos, r_c, z, y, hyne, hx_eq⟩ := (Finset.mem_filter.mp hi).2
      let xSt := dqmaPostState K V_pcp C N outStart x m (encZY hb_lt z y) r_c
      let ySt := dqmaPostState K V_pcp C N outStart x m (encZY hb_lt z (f z)) r_c
      have hxy : xSt ≠ ySt := fun h =>
        hyne (Prod.mk.inj (encZY_injective hb_lt
          (dqmaPostState_eq_of_eq_sound V_pcp C N outStart x hWR_le h).1)).2
      have hagree : ∀ w : Fin m, (w.val < NN * b ∨ NN * b + b ≤ w.val) → xSt w = ySt w := by
        intro w hw
        dsimp only [xSt, ySt]
        refine (dqmaPostState_apply K V_pcp C N outStart x m (encZY hb_lt z y) r_c w).trans
          (Eq.trans ?_
            (dqmaPostState_apply K V_pcp C N outStart x m (encZY hb_lt z (f z)) r_c w).symm)
        by_cases h1 : w.val < fiberWitLen K N x.length
        · simp only [h1, ↓reduceDIte]
          have hltNb : w.val < NN * b := by dsimp only [W] at hNb_W; omega
          have htake : (List.ofFn (encZY hb_lt z y)).take (NN * b) =
              (List.ofFn (encZY hb_lt z (f z))).take (NN * b) := by
            rw [ofFn_encZY, ofFn_encZY, encZYBits_eq, encZYBits_eq]
            have hlen : (packNatList p b (List.ofFn fun j => (z j).val)).length = NN * b := by
              rw [length_packNatList hp_pos hb_lt, List.length_ofFn]
            rw [List.take_left' hlen, List.take_left' hlen]
          have hget := congrArg (fun l : List Bool => l.getD w.val false) htake
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
            List.getElem_take, List.getElem_take, List.getElem_ofFn, List.getElem_ofFn] at hget
          exact hget
        · simp only [h1, ↓reduceDIte]
          by_cases h2 : w.val < fiberWitLen K N x.length + fiberCoinsLen K C N x.length
          · simp only [h2, ↓reduceDIte]
          · simp only [h2, ↓reduceDIte]
            by_cases h3 : outStart x.length ≤ w.val ∧
              w.val < outStart x.length + fiberOutLen K N x.length
            · simp only [h3]
              rw [pdqmaOutBits_eq_of_same_z K V_pcp C N x hC_ge hp_eq hb_lt z y (f z) r_c]
            · simp only [h3, ↓reduceDIte]
      have hxy_le : ‖(dqmaInitState K V_pcp C N outStart x m φ).ofLp xSt‖ ^ 2 ≤
          ‖(dqmaInitState K V_pcp C N outStart x m φ).ofLp ySt‖ ^ 2 := by
        dsimp only [xSt, ySt]
        have h1 := dqmaInitState_norm_sq_post K V_pcp C N outStart x hWR_le φ
          (encZY hb_lt z y) r_c
        have h2 := dqmaInitState_norm_sq_post K V_pcp C N outStart x hWR_le φ
          (encZY hb_lt z (f z)) r_c
        rw [h1, h2]
        exact mul_le_mul_of_nonneg_left (hf_max z y) (by positivity)
      have hsub : H_conf r i ⊆
          Finset.univ.filter fun h : Fin (gs.length + 1) → Fin (2 ^ m) =>
            (∃ ht0 : t0 + r.val * L_sr < gs.length + 1,
              h ⟨t0 + r.val * L_sr, ht0⟩ = BitString.equivFin m xSt) ∧
            ∀ (j : Fin K_conf) (idx : Fin (8 * b + 1)),
              let t := t0 + r.val * L_sr + j.val * swLen +
                escapeSweepOffset hashGen (NN * b) b ancStart idx.val
              ∀ ht : t < gs.length + 1,
                sliceBits (NN * b) b hNb_m ((BitString.equivFin m).symm (h ⟨t, ht⟩)) =
                  sliceBits (NN * b) b hNb_m xSt := by
        intro h hh
        obtain ⟨hx0, hyC⟩ := (Finset.mem_filter.mp hh).2
        have hix : BitString.equivFin m xSt = i := by
          dsimp only [xSt]; rw [← hx_eq, Equiv.apply_symm_apply]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by have := hts_le r; omega,
          hx0.trans hix.symm⟩, fun j idx ht => ?_⟩
        rw [dqmaYConstOk_eq] at hyC; dsimp only at hyC
        rw [List.all_eq_true] at hyC
        have h1 := hyC r.val (List.mem_range.mpr r.isLt)
        rw [List.all_eq_true] at h1
        have h2 := h1 j.val (List.mem_range.mpr j.isLt)
        rw [List.all_eq_true] at h2
        have h3 := h2 (escapeSweepOffset hashGen (NN * b) b ancStart idx.val)
          ((mem_dqmaSweepOffsets_iff K N outStart hashGen x.length _).mpr ⟨idx, rfl⟩)
        rw [decide_eq_true_eq] at h3
        rw [DQPVerifier.decodeHistory_eq] at h3
        have ht_raw : fiberCoinsLen K C N x.length + (gen x).length +
            r.val * (dqmaLowerSuperRound K N outStart hashGen x.length).length +
            j.val * (escapeSweep hashGen (N x.length * fiberElemBits K N x.length)
              (fiberElemBits K N x.length) (outStart x.length + fiberOutLen K N x.length)).length +
            escapeSweepOffset hashGen (N x.length * fiberElemBits K N x.length)
              (fiberElemBits K N x.length) (outStart x.length + fiberOutLen K N x.length) idx.val <
            gs.length + 1 := ht
        have hr_raw : fiberCoinsLen K C N x.length + (gen x).length +
            r.val * (dqmaLowerSuperRound K N outStart hashGen x.length).length < gs.length + 1 := by
          have := hts_le r; dsimp only [t0, R, L_sr] at this; omega
        rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact ht_raw), List.getElem_ofFn,
          List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hr_raw),
            List.getElem_ofFn] at h3
        change binaryValue (((List.ofFn ((BitString.equivFin m).symm (h ⟨_, ht⟩))).drop
            (NN * b)).take b) =
          binaryValue (((List.ofFn ((BitString.equivFin m).symm
            (h ⟨t0 + r.val * L_sr, by have := hts_le r; omega⟩))).drop (NN * b)).take b) at h3
        rw [hx0, hx_eq] at h3
        exact (ySlice_binaryValue_eq_iff hNb_m _ _).mp h3
      have hanc_m : ancStart + (hashOutStart (b + (b + 1)) + (b + (b + 1))) ≤ m := by omega
      have hdec := dqma_yConflict_stay_prob_le hM hI hHOS_ge hHcls hHtgt hHsem
        m (NN * b) b ancStart K_conf (t0 + r.val * L_sr) (by omega) hanc_m gs hψ₀_unit
        (fun j hj s hs => getElem_dqmaLowerGates_confSweep K C N outStart gen hashGen x
          (Nat.lt_succ_iff.mp r.isLt) hj hs)
        Set.univ (fun _ _ _ => Iff.rfl)
        (by rw [hst_sample r.val (Nat.lt_succ_iff.mp r.isLt)]
            exact dqmaInitState_zero_anc K V_pcp C N outStart x (by omega) hWR_le φ)
        xSt ySt hxy trivial trivial hagree
        (by rw [hst_sample r.val (Nat.lt_succ_iff.mp r.isLt)]; dsimp only [xSt]; rw [← hx_eq]
            exact hx_pos)
        (by rw [hst_sample r.val (Nat.lt_succ_iff.mp r.isLt)]; exact hxy_le)
      have hle_xSt := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun h _ _ =>
        hiddenVariableHistoryProb_nonneg T m gs hψ₀_unit h).trans hdec
      rw [hst_sample r.val (Nat.lt_succ_iff.mp r.isLt)] at hle_xSt
      have hx_st : xSt = (BitString.equivFin m).symm i := hx_eq.symm
      rw [hx_st] at hle_xSt
      exact hle_xSt
    have hnorm_init : (∑ i : Fin (2 ^ m),
        ‖(dqmaInitState K V_pcp C N outStart x m φ).ofLp ((BitString.equivFin m).symm i)‖ ^ 2) =
        1 := by
      rw [← hst_init, Fintype.sum_equiv (BitString.equivFin m).symm _
        (fun z => ‖(stateAt m gs ψ₀ t0).ofLp z‖ ^ 2) fun _ => rfl,
        ← EuclideanSpace.norm_sq_eq, norm_stateAt, hψ₀_unit, one_pow]
    calc (∑ r : Fin (R_jug + 1), ∑ i ∈ BadStates,
            ∑ h ∈ H_conf r i, hiddenVariableHistoryProb T m gs ψ₀ h)
        ≤ ∑ _r : Fin (R_jug + 1), ∑ i ∈ BadStates,
            ‖(dqmaInitState K V_pcp C N outStart x m φ).ofLp ((BitString.equivFin m).symm i)‖ ^ 2 *
              (1 - 1 / (6400 * (b : ℝ) * (2 ^ b : ℝ))) ^ K_conf :=
          Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun i hi => hper_ri r i hi
      _ ≤ ∑ _r : Fin (R_jug + 1), (1 - 1 / (6400 * (b : ℝ) * (2 ^ b : ℝ))) ^ K_conf := by
          refine Finset.sum_le_sum fun _ _ => ?_
          rw [← Finset.sum_mul]
          have hle1 : (∑ i ∈ BadStates,
              ‖(dqmaInitState K V_pcp C N outStart x m φ).ofLp
                ((BitString.equivFin m).symm i)‖ ^ 2) ≤
              1 := by
            rw [← hnorm_init]
            exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
          have hnn : 0 ≤ (1 - 1 / (6400 * (b : ℝ) * (2 ^ b : ℝ))) ^ K_conf := by
            refine pow_nonneg ?_ _
            have hle_one : 1 / (6400 * (b : ℝ) * (2 ^ b : ℝ)) ≤ 1 := by
              rw [div_le_one (by positivity)]
              have hbr : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
              have h2b : (1 : ℝ) ≤ (2 ^ b : ℝ) := one_le_pow₀ (by norm_num)
              nlinarith only [hbr, h2b]
            linarith only [hle_one]
          exact mul_le_of_le_one_left hnn hle1
      _ = ((R_jug + 1 : ℕ) : ℝ) * (1 - 1 / (6400 * (b : ℝ) * (2 ^ b : ℝ))) ^ K_conf := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ 1 / 1000 := by
          have hR_eq : R_jug + 1 = 16 * p ^ 6 * (7 * b + 30) + 1 := by
            dsimp only [R_jug, b]; rw [dqmaJuggleRounds_eq, ← hp_eq]
          have hK_eq : K_conf = 6400 * b * (2 ^ 24 + 2 * p) * (7 * b + 30) := by
            dsimp only [K_conf, b]; rw [dqmaConfSweeps_eq, ← hp_eq]
          rw [hR_eq, hK_eq]
          exact dqma_conflict_union_le hp_pos hb_ge24 hb_lt hb_ub
  -- Claim 3: bound consistent-fiber histories via `fiber_consGood_soundness`.
  have hcons_sum_le : (∑ h ∈ H_cons, hiddenVariableHistoryProb T m gs ψ₀ h) ≤ 66 / 1000 := by
    have ht0_le : t0 ≤ gs.length := by
      have := hts_le ⟨0, Nat.succ_pos _⟩; simpa using this
    have hsum_eq : (∑ h ∈ H_cons, hiddenVariableHistoryProb T m gs ψ₀ h) =
        ∑ u ∈ GoodInit, ‖(dqmaInitState K V_pcp C N outStart x m φ).ofLp
          ((BitString.equivFin m).symm u)‖ ^ 2 := by
      rw [← hst_init]
      convert sum_checkpoint_zero hM m gs hψ₀_unit t0 ht0_le GoodInit
    rw [hsum_eq]
    have hsub : GoodInit ⊆ ((Finset.univ : Finset ((Fin R → Bool) × (Fin W → Bool))).filter
        fun q => GoodRW q.1 q.2).image fun q =>
          BitString.equivFin m (dqmaPostState K V_pcp C N outStart x m q.2 q.1) := by
      intro i hi
      obtain ⟨r_c, wBits, hg, rfl⟩ := (Finset.mem_filter.mp hi).2
      exact Finset.mem_image.mpr ⟨(r_c, wBits), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, rfl⟩
    calc (∑ u ∈ GoodInit, ‖(dqmaInitState K V_pcp C N outStart x m φ).ofLp
            ((BitString.equivFin m).symm u)‖ ^ 2)
        ≤ ∑ u ∈ (((Finset.univ : Finset ((Fin R → Bool) × (Fin W → Bool))).filter
            fun q => GoodRW q.1 q.2).image fun q =>
              BitString.equivFin m (dqmaPostState K V_pcp C N outStart x m q.2 q.1)),
            ‖(dqmaInitState K V_pcp C N outStart x m φ).ofLp ((BitString.equivFin m).symm u)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      _ = ∑ q ∈ (Finset.univ.filter fun q : (Fin R → Bool) × (Fin W → Bool) => GoodRW q.1 q.2),
            (1 / (2 : ℝ) ^ R) * ‖φ.ofLp q.2‖ ^ 2 := by
          rw [Finset.sum_image (fun q₁ _ q₂ _ h => by
            have ⟨hw, hr⟩ := dqmaPostState_eq_of_eq_sound V_pcp C N outStart x hWR_le
              ((BitString.equivFin m).injective h)
            exact Prod.ext hr hw)]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Equiv.symm_apply_apply, dqmaInitState_norm_sq_post K V_pcp C N outStart x hWR_le]
      _ = ∑ wBits : Fin W → Bool, ‖φ.ofLp wBits‖ ^ 2 *
            (((Finset.univ.filter fun r_c : Fin R → Bool => GoodRW r_c wBits).card : ℝ) /
              (2 : ℝ) ^ R) := by
          rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun wBits _ => ?_
          dsimp only
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ wBits : Fin W → Bool, ‖φ.ofLp wBits‖ ^ 2 * (66 / 1000 : ℝ) := by
          refine Finset.sum_le_sum fun wBits _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hB_eq : B = p.size + NN.size + 30 := by
            dsimp only [B, NN]; rw [fiberRandBits_eq, fiberElemBits_eq, hp_eq]
          have hR_eq : R = C x.length + 4 * NN * (p.size + NN.size + 30) := by
            change C x.length + 4 * NN * B = C x.length + 4 * NN * (p.size + NN.size + 30)
            rw [hB_eq]
          have hfg := fiber_consGood_soundness (C := C x.length) hK (by dsimp only [NN]; omega)
            hp_large (by omega : 30000 * NN < p) V_pcp x hC_ge hqs_len hsound f
            (listToVec (N := NN) p (unpackRawUnaryList p b NN ((List.ofFn wBits).take (NN * b))))
          have hcard_eq : (Finset.univ.filter fun r : Fin R → Bool => GoodRW r wBits).card =
              (Finset.univ.filter fun r : Fin (C x.length + 4 * NN * (p.size + NN.size + 30)) →
                  Bool =>
                let rBits := List.ofFn r
                let ρ := rBits.take (V_pcp.coins x)
                let dirs := extractDirsNat p (p.size + NN.size + 30) NN (rBits.drop (C x.length))
                let v0 := listToVec (N := NN) p dirs.1
                let v1 := listToVec (N := NN) p dirs.2.1
                let v2 := listToVec (N := NN) p dirs.2.2.1
                let v3 := listToVec (N := NN) p dirs.2.2.2
                let qs := V_pcp.queries (x, ρ)
                let w : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 0 0))
                let w' : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 1 0))
                let U := rrefBasis [w' - w, v0, v1, v2, v3]
                let z := listToVec (N := NN) p
                  (unpackRawUnaryList p b NN ((List.ofFn wBits).take (NN * b)))
                (canonRep U w z).1 = true ∧
                  FiberConsGood K hK V_pcp p NN x ρ v0 v1 v2 v3 f (canonRep U w z).2).card :=
            card_filter_cast_ofFn_param hR_eq hB_eq (fun B' rBits =>
              let ρ := rBits.take (V_pcp.coins x)
              let dirs := extractDirsNat p B' NN (rBits.drop (C x.length))
              let v0 := listToVec (N := NN) p dirs.1
              let v1 := listToVec (N := NN) p dirs.2.1
              let v2 := listToVec (N := NN) p dirs.2.2.1
              let v3 := listToVec (N := NN) p dirs.2.2.2
              let qs := V_pcp.queries (x, ρ)
              let w : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 0 0))
              let w' : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 1 0))
              let U := rrefBasis [w' - w, v0, v1, v2, v3]
              let z := listToVec (N := NN) p
                (unpackRawUnaryList p b NN ((List.ofFn wBits).take (NN * b)))
              (canonRep U w z).1 = true ∧
                FiberConsGood K hK V_pcp p NN x ρ v0 v1 v2 v3 f (canonRep U w z).2)
              _ _ (fun _ => Iff.rfl) (fun _ => Iff.rfl)
          rw [hcard_eq, hR_eq]; exact hfg
      _ = 66 / 1000 := by
          rw [← Finset.sum_mul, ← EuclideanSpace.norm_sq_eq, hφ_unit, one_pow, one_mul]
  -- Combine Claims 1, 2, and 3.
  calc (∑ h ∈ H_acc, hiddenVariableHistoryProb T m gs ψ₀ h)
      ≤ (∑ h ∈ H_cons, hiddenVariableHistoryProb T m gs ψ₀ h) +
          ∑ r : Fin (R_jug + 1), ∑ i ∈ BadStates,
            ∑ h ∈ H_conf r i, hiddenVariableHistoryProb T m gs ψ₀ h :=
        sum_le_cons_add_conf _ (hiddenVariableHistoryProb_nonneg T m gs hψ₀_unit)
          H_acc H_cons BadStates H_conf (fun h hh hpos => by
            rcases hcover h hh hpos with hc | ⟨r, i, hi, hri⟩
            · exact Or.inl hc
            · exact Or.inr ⟨r, i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hri⟩)
    _ ≤ 66 / 1000 + 1 / 1000 := add_le_add hcons_sum_le hconf_sum_le
    _ ≤ 1 / 3 := by norm_num

/-- **Main lower bound (`NEXP ⊆ DQMA`, Theorem `thm:dqma-eq-nexp`)**: every language in `NEXP`
admits a P-uniform `DQP` verifier with completeness `≥ 2 / 3` and soundness `≤ 1 / 3` under every
valid hidden-variable theory `T`. -/
theorem NEXP_subset_DQMA : NEXP encBits ⊆ DQMA_std := by
  intro A hA
  obtain ⟨K, hK2, hPCP_eq⟩ := mipnexp_const_alphabet (1 / 1000) (by norm_num) (by norm_num)
  have hK : 0 < K := by omega
  have hA_pcp : A ∈ PCPAlphaPoly 1 (1 / 1000) 2 (encFin K) encBits := hPCP_eq.symm ▸ hA
  obtain ⟨V_pcp, k_c, d_c, hV_pt, hV⟩ := hA_pcp
  let C (n : ℕ) : ℕ := k_c * (n + 1) ^ d_c
  have hC_pt : ComputableInPolyTime C encUnary encUnary :=
    unary_mul' (const k_c) ((unary_pow d_c).comp (unary_add' id' (const 1)))
  have hC_ge (x : List Bool) : V_pcp.coins x ≤ C x.length := by
    simpa [C, encBits_apply] using hV.coins_le x
  obtain ⟨N, hN_pt, hN6, hqs_lt⟩ := exists_query_bitwidth_bound V_pcp hV_pt hC_pt hC_ge
  obtain ⟨outStart, gen, hOS_pt, hgen_pt, hOS_ge, hgen_cls, hgen_sem⟩ :=
    exists_cleanCircuitFamily (computableInPolyTime_fiberInLen K hC_pt hN_pt)
      (computableInPolyTime_fiberOutLen K hN_pt)
      (computableInPolyTime_fiberMapBits K V_pcp hV_pt hC_pt hN_pt)
  obtain ⟨hashOutStart, hashGen, hHOS_pt, hHgen_pt, hHOS_ge, hHcls, hHtgt, hHsem⟩ :=
    exists_cleanHashCircuitFamily
  refine ⟨dqmaLowerVerifier K hK V_pcp hV_pt C N outStart hashOutStart gen hashGen
    hC_pt hN_pt hOS_pt hHOS_pt hgen_pt hHgen_pt hOS_ge hgen_cls hHOS_ge hHcls,
    fun T hT x => ⟨fun hx => ?_, fun hx φ hφ => ?_⟩⟩
  · obtain ⟨pf, hpf⟩ := hV.complete x hx
    exact dqmaLower_complete hK V_pcp hV_pt C N outStart hashOutStart gen hashGen
      hC_pt hN_pt hOS_pt hHOS_pt hgen_pt hHgen_pt hOS_ge hgen_cls hgen_sem hHOS_ge hHcls hHtgt
      hHsem T hT x (hC_ge x) (hN6 x.length) (hV.length_queries_le x) (hqs_lt x) pf hpf
  · exact dqmaLower_sound hK V_pcp hV_pt C N outStart hashOutStart gen hashGen
      hC_pt hN_pt hOS_pt hHOS_pt hgen_pt hHgen_pt hOS_ge hgen_cls hgen_sem hHOS_ge hHcls hHtgt
      hHsem T hT x (hC_ge x) (hN6 x.length) (hV.length_queries_le x) (hV.sound x hx) φ hφ

end Papers.arxiv_2403_02543
