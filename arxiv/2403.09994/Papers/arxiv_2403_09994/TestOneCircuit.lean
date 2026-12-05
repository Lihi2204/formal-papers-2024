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

public import Papers.arxiv_2403_09994.TestOneBridge

import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Uniform `TestOne` Quantum LFKN Circuit Family

Constructs the concrete polynomial-time uniform single-round quantum LFKN advice-testing circuit
`exists_testOneCircuit` on `W_H + W_aux` qubits using `Papers.arxiv_2403_09994.TestOneTrace`,
proving both the per-round soundness inequality (for `Stage1Layout.lift_local_step_bound` and
`Stage1Layout.eval_codes_telescope`) and the honest-advice local distance bound (for
`Stage1Layout.eval_codes_honest`), strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2403_09994

open Cslib Cslib.Complexity Cslib.Quantum Cslib.Quantum.GateCode Finset
open PaperLib PaperLib.Computability PaperLib.Computability.Complexity
  PaperLib.Computability.Quantum
open _root_.Turing.MultiTapeTM
  (ComputableInPolyTime encBits encBool encList encNat encPair encUnary ofBits ofBits_lowBits)

private lemma norm_smul_sqrt_inv_pow_loc {W : ℕ} (k : ℕ) (u : Qubits W) :
    ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k • u‖ ^ 2 = ((2 : ℝ) ^ k)⁻¹ * ‖u‖ ^ 2 := by
  rw [norm_smul, mul_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    inv_pow, inv_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (by norm_num)]

private def split_bits_equiv (a b : ℕ) :
    (Fin (a + b) → Bool) ≃ (Fin a → Bool) × (Fin b → Bool) where
  toFun f := (fun i ↦ f ⟨i.val, by omega⟩, fun j ↦ f ⟨a + j.val, by omega⟩)
  invFun p i := if h : i.val < a then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - a, by omega⟩
  left_inv f := funext fun i ↦ by
    by_cases h : i.val < a
    · simp [h]
    · simp only [dite_eq_right h]; congr 1; exact Fin.ext (by dsimp; omega)
  right_inv p := Prod.ext
    (funext fun i ↦ by simp [i.2])
    (funext fun j ↦ by simp only [show ¬ (a + j.val < a) by omega, ↓reduceDIte,
      Nat.add_sub_cancel_left])

private lemma list_ofFn_split_bits {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) :
    List.ofFn ((split_bits_equiv a b).symm (u, v)) = List.ofFn u ++ List.ofFn v := by
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  rw [List.getElem_ofFn]
  dsimp only [split_bits_equiv, Equiv.coe_fn_symm_mk]
  by_cases h : i < a
  · rw [dite_eq_left h, List.getElem_append_left (by simp [h]), List.getElem_ofFn]
  · rw [dite_eq_right h, List.getElem_append_right (by simp; omega)]
    simp only [List.length_ofFn, List.getElem_ofFn]

private lemma testOne_honest_bound
    {W_H inBase outBase N bP s_p s_mat s_r W_aux : ℕ}
    {ps : List ℕ} {gs_H testLocalGs : List GateCode}
    (hout_le : outBase + bP ≤ W_H)
    (hok_lt : s_p + N * N * s_mat + (N - 1) * s_r + testOneNumQueries N * bP < W_aux)
    (hN1 : 1 ≤ N) (hps1 : 1 ≤ ps.length)
    (hprimes : ∀ p ∈ ps, p.Prime ∧ 4 * N ^ 3 ≤ p ∧ p < 2 ^ bP)
    {Φ₀ : Qubits W_H} {δ : ℝ} (hΦ₀ : ‖Φ₀‖ = 1) (hδ : 0 ≤ δ)
    (hMδ : (testOneNumQueries N : ℝ) * δ ≤ 1)
    (hΦ₀_acc : ∀ (p : ℕ) (A : List (List ℕ)),
      p ∈ ps → A.length = N → (∀ i < N, (A.getD i []).length = N) →
      (∀ i < N, ∀ j < N, (A.getD i []).getD j 0 < p) →
      ‖queryOp W_H inBase outBase bP gs_H hout_le (encModMat N bP p A)
          (fun j ↦ (BitString.lowBits bP (NatPermanent A % p)).getD j.val false) Φ₀ - Φ₀‖ ≤ δ)
    (hsum_ops : ∀ coins : Fin (s_p + N * N * s_mat + (N - 1) * s_r) → Bool,
      (∑ ys : Fin (testOneNumQueries N) → (Fin bP → Bool),
        ‖applySeq (List.ofFn fun q : Fin (testOneNumQueries N) ↦
          let p := decCoinPrime ps s_p (List.ofFn coins)
          queryOp W_H inBase outBase bP gs_H hout_le
            (encModMat N bP p (testOneQueryMatrix N bP p s_p s_mat s_r
              (List.ofFn coins) (flattenRec ys) q.val)) (ys q)) Φ₀‖ ^ 2) = ‖Φ₀‖ ^ 2)
    (heval :
      let nCoins := s_p + N * N * s_mat + (N - 1) * s_r; let M_test := testOneNumQueries N
      let okOff := nCoins + M_test * bP; let W_tot := W_H + W_aux
      let recBase := W_H + nCoins; let okWire := W_H + okOff
      let eH : Fin W_H ↪ Fin W_tot := blockEmb 0 (by omega)
      let bgFull (coins : Fin nCoins → Bool)
          (ys : Fin M_test → (Fin bP → Bool)) (okb : Bool) : Fin W_tot → Bool :=
        fun w ↦
          if h1 : W_H ≤ w.val ∧ w.val < recBase then coins ⟨w.val - W_H, by omega⟩
          else if _h2 : recBase ≤ w.val ∧ w.val < okWire then
            (flattenRec ys).getD (w.val - recBase) false
          else if w.val = okWire then okb else false
      let okVal (coins : Fin nCoins → Bool) (ys : Fin M_test → (Fin bP → Bool)) : Bool :=
        testOneFinalOk N bP (decCoinPrime ps s_p (List.ofFn coins))
          s_p s_mat s_r (List.ofFn coins) (flattenRec ys)
      let opsFull (coins : Fin nCoins → Bool) (ys : Fin M_test → (Fin bP → Bool)) :
          List (Qubits W_H →ₗ[ℂ] Qubits W_H) :=
        let p := decCoinPrime ps s_p (List.ofFn coins)
        List.ofFn fun q : Fin M_test ↦
          queryOp W_H inBase outBase bP gs_H hout_le
            (encModMat N bP p (testOneQueryMatrix N bP p s_p s_mat s_r
              (List.ofFn coins) (flattenRec ys) q.val)) (ys q)
      projOutcomes (fun y : Fin W_tot → Bool ↦
            y ⟨okWire, by dsimp [okWire, okOff, W_tot, nCoins, M_test]; omega⟩ = true)
          (Circuit.eval (Circuit.ofCodes W_tot testLocalGs)
            (tensor2 Φ₀ (ket fun _ : Fin W_aux ↦ false))) =
        ∑ coins : Fin nCoins → Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ nCoins •
          ∑ ys : Fin M_test → (Fin bP → Bool),
            if okVal coins ys = true then
              embedState eH (bgFull coins ys true) (applySeq (opsFull coins ys) Φ₀)
            else 0) :
    ∃ α : Qubits W_aux, ‖α‖ = 1 ∧
      ‖projOutcomes (fun y : Fin (W_H + W_aux) → Bool ↦
            y ⟨W_H + (s_p + N * N * s_mat + (N - 1) * s_r + testOneNumQueries N * bP),
              by omega⟩ = true)
          (Circuit.eval (Circuit.ofCodes (W_H + W_aux) testLocalGs)
            (tensor2 Φ₀ (ket fun _ : Fin W_aux ↦ false))) -
        tensor2 Φ₀ α‖ ≤ Real.sqrt (3 * (testOneNumQueries N : ℝ) * δ) := by
  let nCoins := s_p + N * N * s_mat + (N - 1) * s_r; let M_test := testOneNumQueries N
  let okOff := nCoins + M_test * bP; let W_tot := W_H + W_aux
  let recBase := W_H + nCoins; let okWire := W_H + okOff
  let eH : Fin W_H ↪ Fin W_tot := blockEmb 0 (by omega)
  let bgFull (coins : Fin nCoins → Bool)
      (ys : Fin M_test → (Fin bP → Bool)) (okb : Bool) : Fin W_tot → Bool :=
    fun w ↦
      if h1 : W_H ≤ w.val ∧ w.val < recBase then coins ⟨w.val - W_H, by omega⟩
      else if _h2 : recBase ≤ w.val ∧ w.val < okWire then
        (flattenRec ys).getD (w.val - recBase) false
      else if w.val = okWire then okb else false
  let okVal (coins : Fin nCoins → Bool) (ys : Fin M_test → (Fin bP → Bool)) : Bool :=
    testOneFinalOk N bP (decCoinPrime ps s_p (List.ofFn coins))
      s_p s_mat s_r (List.ofFn coins) (flattenRec ys)
  let opsFull (coins : Fin nCoins → Bool) (ys : Fin M_test → (Fin bP → Bool)) :
      List (Qubits W_H →ₗ[ℂ] Qubits W_H) :=
    let p := decCoinPrime ps s_p (List.ofFn coins)
    List.ofFn fun q : Fin M_test ↦
      queryOp W_H inBase outBase bP gs_H hout_le
        (encModMat N bP p (testOneQueryMatrix N bP p s_p s_mat s_r
          (List.ofFn coins) (flattenRec ys) q.val)) (ys q)
  let yHon (coins : Fin nCoins → Bool) : Fin M_test → (Fin bP → Bool) :=
    honestRecFn N bP (decCoinPrime ps s_p (List.ofFn coins)) s_p s_mat s_r (List.ofFn coins)
  let auxBits (coins : Fin nCoins → Bool) : Fin W_aux → Bool :=
    fun j ↦ bgFull coins (yHon coins) true ⟨W_H + j.val, by omega⟩
  let α : Qubits W_aux :=
    ∑ coins : Fin nCoins → Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ nCoins • ket (auxBits coins)
  have hα_unit : ‖α‖ = 1 := by
    have hsq : ‖α‖ ^ 2 = 1 := by
      dsimp only [α]
      rw [norm_sum_disjoint_block_sq (base := 0) (len := nCoins) (by omega)]
      · simp_rw [norm_smul_sqrt_inv_pow_loc, norm_ket, one_pow, mul_one, Finset.sum_const,
          Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp
      · intro coins z hz i
        have hnz : (ket (auxBits coins)).ofLp z ≠ 0 :=
          fun h0 ↦ hz (by rw [WithLp.ofLp_smul, Pi.smul_apply, h0, smul_zero])
        have hzeq : z = auxBits coins := by
          by_contra hne; exact hnz (by simp [ket_apply, hne])
        rw [hzeq]; dsimp only [auxBits, bgFull]
        rw [dite_eq_left (by have := i.2; omega)]
        congr 1; exact Fin.ext (by simp)
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hsq
  have htensor_α :
      tensor2 Φ₀ α =
        ∑ coins : Fin nCoins → Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ nCoins •
          embedState eH (bgFull coins (yHon coins) true) Φ₀ := by
    ext z
    rw [tensor2_apply, WithLp.ofLp_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun coins _ ↦ ?_
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, embedState_apply]
    have hiff : (fun j : Fin W_aux ↦ z ⟨W_H + j.val, by omega⟩) = auxBits coins ↔
        AgreeOff eH z (bgFull coins (yHon coins) true) := by
      constructor
      · intro h q hq
        have hge : W_H ≤ q.val := by
          by_contra hlt; push Not at hlt
          exact hq ⟨q.val, hlt⟩ (Fin.ext (by simp [eH]))
        have heq := congrFun h ⟨q.val - W_H, by have := q.2; omega⟩
        simpa [auxBits, show W_H + (q.val - W_H) = q.val by omega] using heq
      · intro ha; funext j
        exact ha ⟨W_H + j.val, by omega⟩ fun i hi ↦ by
          have := i.2; have := congrArg Fin.val hi; simp [eH] at this; omega
    by_cases h1 : (fun j : Fin W_aux ↦ z ⟨W_H + j.val, by omega⟩) = auxBits coins
    · simp only [h1, hiff.mp h1, ↓reduceIte, mul_one]; rw [mul_comm]; congr 1
    · simp [h1, mt hiff.mpr h1]
  have hokW : okWire < W_tot := by dsimp [okWire, okOff, W_tot, nCoins, M_test]; omega
  have hsq_le :
      ‖projOutcomes (fun y : Fin W_tot → Bool ↦ y ⟨okWire, hokW⟩ = true)
          (Circuit.eval (Circuit.ofCodes W_tot testLocalGs)
            (tensor2 Φ₀ (ket fun _ : Fin W_aux ↦ false))) -
        tensor2 Φ₀ α‖ ^ 2 ≤ 3 * (M_test : ℝ) * δ := by
    have hdiff :
        projOutcomes (fun y : Fin W_tot → Bool ↦ y ⟨okWire, hokW⟩ = true)
            (Circuit.eval (Circuit.ofCodes W_tot testLocalGs)
              (tensor2 Φ₀ (ket fun _ : Fin W_aux ↦ false))) -
          tensor2 Φ₀ α =
        ∑ coins : Fin nCoins → Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ nCoins •
          ∑ ys : Fin M_test → (Fin bP → Bool),
            embedState eH (bgFull coins ys true)
              (if ys = yHon coins then applySeq (opsFull coins ys) Φ₀ - Φ₀
               else if okVal coins ys = true then applySeq (opsFull coins ys) Φ₀ else 0) := by
      rw [heval, htensor_α, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun coins _ ↦ ?_
      rw [← smul_sub]; congr 1
      have hok_hon : okVal coins (yHon coins) = true := by
        set p := decCoinPrime ps s_p (List.ofFn coins)
        obtain ⟨hp_pr, h4N, hpbP⟩ := hprimes p (decCoinPrime_mem hps1 s_p (List.ofFn coins))
        exact testOneFinalOk_honest hN1 hp_pr h4N hpbP (List.ofFn coins)
      have hsingle : embedState eH (bgFull coins (yHon coins) true) Φ₀ =
          ∑ ys : Fin M_test → (Fin bP → Bool),
            if ys = yHon coins then embedState eH (bgFull coins ys true) Φ₀ else 0 := by
        rw [Finset.sum_ite_eq' univ (yHon coins)]; simp
      rw [hsingle, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ys _ ↦ ?_
      by_cases hy : ys = yHon coins
      · subst hy; rw [ite_eq_left hok_hon, ite_eq_left rfl, ite_eq_left rfl, map_sub]
      · rw [ite_eq_right hy, ite_eq_right hy, sub_zero]
        by_cases hok : okVal coins ys = true
        · rw [ite_eq_left hok, ite_eq_left hok]
        · rw [ite_eq_right hok, ite_eq_right hok, map_zero]
    rw [hdiff, norm_sum_disjoint_block_sq (base := W_H) (len := nCoins) (by omega)]
    · simp_rw [norm_smul_sqrt_inv_pow_loc, ← Finset.mul_sum]
      have hper_coin (coins : Fin nCoins → Bool) :
          ‖∑ ys : Fin M_test → (Fin bP → Bool),
              embedState eH (bgFull coins ys true)
                (if ys = yHon coins then applySeq (opsFull coins ys) Φ₀ - Φ₀
                 else if okVal coins ys = true then applySeq (opsFull coins ys) Φ₀ else 0)‖ ^ 2 ≤
            3 * (M_test : ℝ) * δ := by
        have hdisj : ∀ {y₁ y₂ : Fin M_test → (Fin bP → Bool)}, y₁ ≠ y₂ →
            ∃ q : Fin W_tot, (∀ i : Fin W_H, eH i ≠ q) ∧
              bgFull coins y₁ true q ≠ bgFull coins y₂ true q := by
          intro y₁ y₂ hne
          have hex : ∃ q : Fin M_test, y₁ q ≠ y₂ q := by
            by_contra hall; push Not at hall; exact hne (funext hall)
          obtain ⟨q, hq⟩ := hex
          have hexj : ∃ j : Fin bP, y₁ q j ≠ y₂ q j := by
            by_contra hall; push Not at hall; exact hq (funext hall)
          obtain ⟨j, hj⟩ := hexj
          have hmul : (q.val + 1) * bP ≤ M_test * bP := Nat.mul_le_mul_right bP q.2
          rw [Nat.add_mul, Nat.one_mul] at hmul
          refine ⟨⟨recBase + q.val * bP + j.val, by dsimp [M_test] at hmul ⊢; omega⟩,
            fun i hi ↦ by have := i.2; have := congrArg Fin.val hi; simp [eH] at this; omega, ?_⟩
          dsimp only [bgFull]
          have hnot1 : ¬ (W_H ≤ recBase + q.val * bP + j.val ∧
              recBase + q.val * bP + j.val < recBase) := by omega
          have hyes2 : recBase ≤ recBase + q.val * bP + j.val ∧
              recBase + q.val * bP + j.val < okWire := by have := j.2; omega
          simp only [hnot1, hyes2, ↓reduceDIte, show recBase + q.val * bP + j.val - recBase =
            q.val * bP + j.val by omega, getD_flattenRec _ q.2 j.2]
          exact hj
        rw [norm_sum_embedState_sq _ hdisj, ← Finset.add_sum_erase univ _ (mem_univ (yHon coins))]
        simp only [↓reduceIte]
        set p := decCoinPrime ps s_p (List.ofFn coins)
        have hp_mem : p ∈ ps := decCoinPrime_mem hps1 s_p (List.ofFn coins)
        have hp2 : 2 ≤ p := (hprimes p hp_mem).1.two_le
        have hcon : ∀ M ∈ opsFull coins (yHon coins), ∀ w, ‖M w‖ ≤ ‖w‖ := by
          intro M hM w
          obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hM
          exact norm_queryOp_le hout_le _ _ w
        have hstep_disp (q : Fin M_test) :
            ‖queryOp W_H inBase outBase bP gs_H hout_le
                (encModMat N bP p (testOneQueryMatrix N bP p s_p s_mat s_r
                  (List.ofFn coins) (flattenRec (yHon coins)) q.val))
                (yHon coins q) Φ₀ - Φ₀‖ ≤ δ := by
          have hsh := testOneQueryMatrix_shape (N := N) (bP := bP) (p := p) (s_p := s_p)
            (s_mat := s_mat) (s_r := s_r) hp2 (List.ofFn coins) (flattenRec (yHon coins)) q.val
          dsimp only [yHon]; rw [honestRecFn_eq_yTrue]
          exact hΦ₀_acc p _ hp_mem hsh.1 hsh.2.1 hsh.2.2
        have hsum_disp :
            ((opsFull coins (yHon coins)).map fun M ↦ ‖M Φ₀ - Φ₀‖).sum ≤ (M_test : ℝ) * δ := by
          dsimp only [opsFull]; rw [List.map_ofFn]
          have hgen : ∀ (m : ℕ) (f : Fin m → ℝ), (∀ i, f i ≤ δ) →
              (List.ofFn f).sum ≤ (m : ℝ) * δ := by
            intro m f hf; induction m with
            | zero => simp
            | succ m ih =>
              rw [List.ofFn_succ, List.sum_cons]
              have h1 := ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ); have h2 := hf 0
              push_cast; linarith
          exact hgen M_test _ hstep_disp
        have hmain_sq : ‖applySeq (opsFull coins (yHon coins)) Φ₀ - Φ₀‖ ^ 2 ≤
            ((M_test : ℝ) * δ) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
            ((norm_applySeq_sub_le _ hcon Φ₀).trans hsum_disp)
        have hmain_ge : 1 - 2 * (M_test : ℝ) * δ ≤
            ‖applySeq (opsFull coins (yHon coins)) Φ₀‖ ^ 2 := by
          have h1 := one_sub_two_mul_le_norm_sq_applySeq _ hcon hΦ₀
          linarith only [h1, hsum_disp]
        have herase_le :
            (∑ ys ∈ univ.erase (yHon coins),
                ‖if ys = yHon coins then applySeq (opsFull coins ys) Φ₀ - Φ₀
                 else if okVal coins ys = true then applySeq (opsFull coins ys) Φ₀ else 0‖ ^ 2) ≤
              2 * (M_test : ℝ) * δ := by
          have h1 :
              (∑ ys ∈ univ.erase (yHon coins),
                  ‖if ys = yHon coins then applySeq (opsFull coins ys) Φ₀ - Φ₀
                   else if okVal coins ys = true then applySeq (opsFull coins ys) Φ₀ else 0‖ ^ 2) ≤
                ∑ ys ∈ univ.erase (yHon coins), ‖applySeq (opsFull coins ys) Φ₀‖ ^ 2 := by
            refine Finset.sum_le_sum fun ys hys ↦ ?_
            rw [ite_eq_right (mem_erase.mp hys).1]
            split_ifs
            · exact le_rfl
            · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
              positivity
          have htot : (∑ ys : Fin M_test → (Fin bP → Bool),
              ‖applySeq (opsFull coins ys) Φ₀‖ ^ 2) = ‖Φ₀‖ ^ 2 := hsum_ops coins
          rw [hΦ₀, one_pow, ← Finset.add_sum_erase univ _ (mem_univ (yHon coins))] at htot
          linarith only [h1, htot, hmain_ge]
        have hsq_m : ((M_test : ℝ) * δ) ^ 2 ≤ (M_test : ℝ) * δ := by
          have hnn : 0 ≤ (M_test : ℝ) * δ := by positivity
          nlinarith only [hnn, hMδ]
        linarith only [hmain_sq, herase_le, hsq_m]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ hper_coin c)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast; field_simp
    · intro coins z hz i
      rw [WithLp.ofLp_smul, Pi.smul_apply] at hz
      have hnz := right_ne_zero_of_smul hz
      rw [WithLp.ofLp_sum, Finset.sum_apply] at hnz
      obtain ⟨ys, -, hys⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      rw [embedState_apply] at hys
      have ha : AgreeOff eH z (bgFull coins ys true) := by
        by_contra hna; exact hys (by rw [ite_eq_right hna])
      have hnotH : ∀ j : Fin W_H, eH j ≠ ⟨W_H + i.val, by omega⟩ := fun j hj ↦ by
        have := j.2; have := congrArg Fin.val hj; simp [eH] at this; omega
      rw [ha _ hnotH]; dsimp only [bgFull]
      rw [dite_eq_left (by have := i.2; omega)]
      congr 1; exact Fin.ext (by dsimp; omega)
  exact ⟨α, hα_unit, Real.le_sqrt_of_sq_le hsq_le⟩

/-- **Existence of the uniform `TestOne` quantum LFKN circuit family**: given polynomial-time
parameters and a uniform `W_H`-qubit `EvalPerm` subroutine `gs_H`, produces a polynomial-time
uniform `(W_H + W_aux)`-qubit circuit family `testLocalGs` with designated accept bit `okOff`
satisfying both per-round soundness and honest-advice completeness. -/
theorem exists_testOneCircuit
    {W_H inBase outBase N bP s_p s_mat s_r : ℕ → ℕ}
    {ps : ℕ → List ℕ} {gs_H : ℕ → List GateCode}
    (hW_H : ComputableInPolyTime W_H encUnary encUnary)
    (hinBase : ComputableInPolyTime inBase encUnary encUnary)
    (houtBase : ComputableInPolyTime outBase encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hbP : ComputableInPolyTime bP encUnary encUnary)
    (hsp : ComputableInPolyTime s_p encUnary encUnary)
    (hsmat : ComputableInPolyTime s_mat encUnary encUnary)
    (hsr : ComputableInPolyTime s_r encUnary encUnary)
    (hps : ComputableInPolyTime ps encUnary (encList encUnary))
    (hgs_H : ComputableInPolyTime gs_H encUnary (encList encGateCode))
    (hin_le : ∀ n, inBase n + (bP n + N n * N n * bP n) ≤ W_H n)
    (hout_le : ∀ n, outBase n + bP n ≤ W_H n)
    (hgs_H_wf : ∀ n, ∀ g ∈ gs_H n, WellFormed (W_H n) g) :
    ∃ (W_aux okOff : ℕ → ℕ) (testLocalGs : ℕ → List GateCode) (hok_lt : ∀ n, okOff n < W_aux n),
      ComputableInPolyTime W_aux encUnary encUnary ∧
      ComputableInPolyTime okOff encUnary encUnary ∧
      ComputableInPolyTime testLocalGs encUnary (encList encGateCode) ∧
      (∀ n, ∀ g ∈ testLocalGs n, WellFormed (W_H n + W_aux n) g) ∧
      -- 1. Per-round soundness bound for `Stage1Layout.lift_local_step_bound`:
      (∀ (n : ℕ),
        1 ≤ N n → 1 ≤ (ps n).length →
        (∀ p ∈ ps n, p.Prime ∧ 4 * (N n) ^ 3 ≤ p ∧ p < 2 ^ bP n ∧ 2 * p ≤ 2 ^ s_r n) →
        ∀ (Φ : Qubits (W_H n)),
          let nPM := s_p n + N n * N n * s_mat n
          let Q (p : ℕ) (A : List (List ℕ)) (y : Fin (bP n) → Bool) :=
            queryOp (W_H n) (inBase n) (outBase n) (bP n) (gs_H n) (hout_le n)
              (encModMat (N n) (bP n) p A) y
          let yTrue (p : ℕ) (A : List (List ℕ)) : Fin (bP n) → Bool :=
            fun j ↦ (BitString.lowBits (bP n) (NatPermanent A % p)).getD j.val false
          let stepLoc :=
            projOutcomes (fun y : Fin (W_H n + W_aux n) → Bool ↦
                y ⟨W_H n + okOff n, by have := hok_lt n; omega⟩ = true) ∘ₗ
              (Circuit.eval (Circuit.ofCodes (W_H n + W_aux n) (testLocalGs n))).toLinearMap
          (∑ c_pm : Fin nPM → Bool,
              let p := decCoinPrime (ps n) (s_p n) (List.ofFn c_pm)
              let A := decCoinMat (N n) p (s_p n) (s_mat n) (List.ofFn c_pm)
              ‖Q p A (yTrue p A) Φ - Φ‖ ^ 2) ≤
            (2 * (2 : ℝ) ^ nPM) *
              (‖Φ‖ ^ 2 - ‖stepLoc (tensor2 Φ (ket fun _ : Fin (W_aux n) ↦ false))‖ ^ 2)) ∧
      -- 2. Honest-advice local distance bound for `Stage1Layout.eval_codes_honest`:
      (∀ (n : ℕ),
        1 ≤ N n → 1 ≤ (ps n).length →
        (∀ p ∈ ps n, p.Prime ∧ 4 * (N n) ^ 3 ≤ p ∧ p < 2 ^ bP n) →
        ∀ (Φ₀ : Qubits (W_H n)) (δ : ℝ),
          ‖Φ₀‖ = 1 → 0 ≤ δ → (testOneNumQueries (N n) : ℝ) * δ ≤ 1 →
          (∀ (p : ℕ) (A : List (List ℕ)),
            p ∈ ps n → A.length = N n →
            (∀ i < N n, (A.getD i []).length = N n) →
            (∀ i < N n, ∀ j < N n, (A.getD i []).getD j 0 < p) →
            let Q := queryOp (W_H n) (inBase n) (outBase n) (bP n) (gs_H n) (hout_le n)
              (encModMat (N n) (bP n) p A)
            let yTrue : Fin (bP n) → Bool :=
              fun j ↦ (BitString.lowBits (bP n) (NatPermanent A % p)).getD j.val false
            ‖Q yTrue Φ₀ - Φ₀‖ ≤ δ) →
          ∃ α : Qubits (W_aux n), ‖α‖ = 1 ∧
            ‖projOutcomes (fun y : Fin (W_H n + W_aux n) → Bool ↦
                  y ⟨W_H n + okOff n, by have := hok_lt n; omega⟩ = true)
                (Circuit.eval (Circuit.ofCodes (W_H n + W_aux n) (testLocalGs n))
                  (tensor2 Φ₀ (ket fun _ : Fin (W_aux n) ↦ false))) -
              tensor2 Φ₀ α‖ ≤
              Real.sqrt (3 * (testOneNumQueries (N n) : ℝ) * δ)) := by
  let inLen (n : ℕ) : ℕ := bP n + N n * N n * bP n
  let nPM (n : ℕ) : ℕ := s_p n + N n * N n * s_mat n
  let nCoins (n : ℕ) : ℕ := nPM n + (N n - 1) * s_r n
  let M_test (n : ℕ) : ℕ := testOneNumQueries (N n)
  let inCR (n : ℕ) : ℕ := nCoins n + M_test n * bP n
  have hinLen_poly : ComputableInPolyTime inLen encUnary encUnary := by dsimp [inLen]; fun_prop
  have hnPM_poly : ComputableInPolyTime nPM encUnary encUnary := by dsimp [nPM]; fun_prop
  have hnCoins_poly : ComputableInPolyTime nCoins encUnary encUnary :=
    ComputableInPolyTime.unary_add' hnPM_poly
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_sub' hN (.const 1)) hsr)
  have hMtest_poly : ComputableInPolyTime M_test encUnary encUnary :=
    computableInPolyTime_testOneNumQueries hN
  have hinCR_poly : ComputableInPolyTime inCR encUnary encUnary := by
    dsimp [inCR]; fun_prop
  -- 1. Compile reversible query-input builder `qFun` and final acceptance check `okFun`.
  let qFun (r : (ℕ × ℕ) × List Bool) : List Bool :=
    let n := r.1.1; let q := r.1.2
    let coins := r.2.take (nCoins n); let recBits := r.2.drop (nCoins n)
    let p := decCoinPrime (ps n) (s_p n) coins
    let A := testOneQueryMatrix (N n) (bP n) p (s_p n) (s_mat n) (s_r n) coins recBits q
    encModMat (N n) (bP n) p A
  have hqFun_poly :
      ComputableInPolyTime qFun (encPair (encPair encUnary encUnary) encBits) encBits := by
    let encIn := encPair (encPair encUnary encUnary) encBits
    have hn : ComputableInPolyTime (fun r : (ℕ × ℕ) × List Bool ↦ r.1.1) encIn encUnary :=
      (ComputableInPolyTime.fst (encPair encUnary encUnary) encBits).fst'
    have hq : ComputableInPolyTime (fun r : (ℕ × ℕ) × List Bool ↦ r.1.2) encIn encUnary :=
      (ComputableInPolyTime.fst (encPair encUnary encUnary) encBits).snd'
    have hbs : ComputableInPolyTime (fun r : (ℕ × ℕ) × List Bool ↦ r.2) encIn encBits :=
      ComputableInPolyTime.snd (encPair encUnary encUnary) encBits
    have hcoins := ComputableInPolyTime.bitsTakeWithInput hbs (hnCoins_poly.comp hn)
    have hrec := ComputableInPolyTime.bitsDropWithInput hbs (hnCoins_poly.comp hn)
    have hp := computableInPolyTime_decCoinPrime (hps.comp hn) (hsp.comp hn) hcoins
    have hA := computableInPolyTime_testOneQueryMatrix (hN.comp hn) (hbP.comp hn) hp
      (hsp.comp hn) (hsmat.comp hn) (hsr.comp hn) hcoins hrec hq
    exact computableInPolyTime_encModMat (hN.comp hn) (hbP.comp hn)
      (ComputableInPolyTime.unary_to_binary.comp hp) hA
  obtain ⟨outStartQ, revWQ, revGsQ, houtStartQ_poly, -, hrevGsQ_poly, hQ_bounds, hQ_cl, hQ_tgt,
      hQ_sem⟩ :=
    exists_cleanReversibleFamily (α := ℕ × ℕ) (enc := encPair encUnary encUnary)
      (nIn := fun p ↦ inCR p.1) (nOut := fun p ↦ inLen p.1) (F := qFun)
      (hinCR_poly.comp (.fst encUnary encUnary)) (hinLen_poly.comp (.fst encUnary encUnary))
      hqFun_poly
  let okFun (r : ℕ × List Bool) : List Bool :=
    let n := r.1
    let coins := r.2.take (nCoins n); let recBits := r.2.drop (nCoins n)
    let p := decCoinPrime (ps n) (s_p n) coins
    [testOneFinalOk (N n) (bP n) p (s_p n) (s_mat n) (s_r n) coins recBits]
  have hokFun_poly : ComputableInPolyTime okFun (encPair encUnary encBits) encBits := by
    let encIn := encPair encUnary encBits
    have hn : ComputableInPolyTime (fun r : ℕ × List Bool ↦ r.1) encIn encUnary :=
      ComputableInPolyTime.fst encUnary encBits
    have hbs : ComputableInPolyTime (fun r : ℕ × List Bool ↦ r.2) encIn encBits :=
      ComputableInPolyTime.snd encUnary encBits
    have hcoins := ComputableInPolyTime.bitsTakeWithInput hbs (hnCoins_poly.comp hn)
    have hrec := ComputableInPolyTime.bitsDropWithInput hbs (hnCoins_poly.comp hn)
    have hp := computableInPolyTime_decCoinPrime (hps.comp hn) (hsp.comp hn) hcoins
    have hok := computableInPolyTime_testOneFinalOk (hN.comp hn) (hbP.comp hn) hp
      (hsp.comp hn) (hsmat.comp hn) (hsr.comp hn) hcoins hrec
    exact ComputableInPolyTime.bitsCons hok (.const [])
  obtain ⟨outStartOk, revWOk, revGsOk, houtStartOk_poly, -, hrevGsOk_poly, hOk_bounds, hOk_cl,
      hOk_tgt, hOk_sem⟩ :=
    exists_cleanReversibleFamily (α := ℕ) (enc := encUnary)
      (nIn := inCR) (nOut := fun _ ↦ 1) (F := okFun) hinCR_poly (.const 1) hokFun_poly
  -- 2. Auxiliary wire layout and uniform `testLocalGs`.
  let maxScrQ (n : ℕ) : ℕ := ((List.range (M_test n)).map fun q ↦ outStartQ (n, q)).sum
  let okOff (n : ℕ) : ℕ := inCR n
  let W_aux (n : ℕ) : ℕ := inCR n + 1 + maxScrQ n + outStartOk n + 1
  let W_tot (n : ℕ) : ℕ := W_H n + W_aux n
  let recBase (n : ℕ) : ℕ := W_H n + nCoins n
  let okWire (n : ℕ) : ℕ := W_H n + okOff n
  let scrBase (n : ℕ) : ℕ := okWire n + 1
  let mapQ (n q w : ℕ) : ℕ :=
    if w < inCR n then W_H n + w
    else if w < outStartQ (n, q) then scrBase n + (w - inCR n)
    else inBase n + (w - outStartQ (n, q))
  let mapOk (n w : ℕ) : ℕ :=
    if w < inCR n then W_H n + w
    else if w < outStartOk n then scrBase n + (w - inCR n)
    else okWire n
  let stepCodes (n q : ℕ) : List GateCode :=
    let qGs := (revGsQ (n, q)).map (relabelGate (mapQ n q))
    qGs ++ recordBitsAndUncomputeCodes (outBase n) (recBase n + q * bP n) (bP n) (gs_H n) ++
      qGs.reverse
  let queryCodes (n : ℕ) : List GateCode := (List.range (M_test n)).flatMap (stepCodes n)
  let okCodes (n : ℕ) : List GateCode := (revGsOk n).map (relabelGate (mapOk n))
  let testLocalGs (n : ℕ) : List GateCode :=
    hadamardCodes (W_H n) (nCoins n) ++ queryCodes n ++ okCodes n
  -- 3. Polytime certificates & well-formedness.
  have hmaxScrQ_poly : ComputableInPolyTime maxScrQ encUnary encUnary := by
    have hflat : ComputableInPolyTime
        (fun n ↦ (List.range (M_test n)).flatMap fun q ↦ encUnary (outStartQ (n, q)))
        encUnary encBits :=
      ComputableInPolyTime.flatMapToBitsWithInput (ComputableInPolyTime.range.comp hMtest_poly)
        ((ComputableInPolyTime.of_eq (f := encUnary) (encOut := encBits) fun _ ↦ rfl).comp
          houtStartQ_poly)
    convert ComputableInPolyTime.length_bits.comp hflat using 1
    funext n; simp [maxScrQ, List.length_flatMap, Turing.MultiTapeTM.encUnary_apply]
  have hWaux_poly : ComputableInPolyTime W_aux encUnary encUnary := by dsimp [W_aux]; fun_prop
  have hokOff_poly : ComputableInPolyTime okOff encUnary encUnary := hinCR_poly
  have htestLocalGs_poly : ComputableInPolyTime testLocalGs encUnary (encList encGateCode) := by
    have hhad := computableInPolyTime_hadamardCodes hW_H hnCoins_poly
    have hmapQ_poly : ComputableInPolyTime
        (fun r : (ℕ × ℕ) × ℕ ↦ mapQ r.1.1 r.1.2 r.2)
        (encPair (encPair encUnary encUnary) encUnary) encUnary := by
      let encR := encPair (encPair encUnary encUnary) encUnary
      have hn : ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ ↦ r.1.1) encR encUnary :=
        (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).fst'
      have hnp : ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ ↦ r.1) encR
          (encPair encUnary encUnary) := ComputableInPolyTime.fst _ _
      have hw : ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ ↦ r.2) encR encUnary :=
        ComputableInPolyTime.snd _ _
      have hinCR' := hinCR_poly.comp hn; have hWH' := hW_H.comp hn
      have hscr' : ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ ↦ scrBase r.1.1) encR encUnary := by
        dsimp [scrBase, okWire, okOff]; fun_prop
      have hinB' := hinBase.comp hn
      have houtQ' := houtStartQ_poly.comp hnp
      have hc1 := ComputableInPolyTime.unary_lt.comp (hw.prod hinCR')
      have hc2 := ComputableInPolyTime.unary_lt.comp (hw.prod houtQ')
      have hb1 : ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ ↦ W_H r.1.1 + r.2) encR encUnary :=
        ComputableInPolyTime.unary_add' hWH' hw
      have hb2 : ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ ↦ scrBase r.1.1 + (r.2 - inCR r.1.1))
          encR encUnary :=
        ComputableInPolyTime.unary_add' hscr' (ComputableInPolyTime.unary_sub' hw hinCR')
      have hb3 : ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ ↦ inBase r.1.1 + (r.2 - outStartQ r.1))
          encR encUnary :=
        ComputableInPolyTime.unary_add' hinB' (ComputableInPolyTime.unary_sub' hw houtQ')
      convert hc1.ite' hb1 (hc2.ite' hb2 hb3) using 1
      funext r; simp [mapQ]
    have hstep_poly : ComputableInPolyTime (fun p : ℕ × ℕ ↦ stepCodes p.1 p.2)
        (encPair encUnary encUnary) (encList encGateCode) := by
      have hn : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1) (encPair encUnary encUnary) encUnary :=
        ComputableInPolyTime.fst _ _
      have hq : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2) (encPair encUnary encUnary) encUnary :=
        ComputableInPolyTime.snd _ _
      have hqGs : ComputableInPolyTime
          (fun p : ℕ × ℕ ↦ (revGsQ p).map (relabelGate (mapQ p.1 p.2)))
          (encPair encUnary encUnary) (encList encGateCode) :=
        ComputableInPolyTime.mapWithInput hrevGsQ_poly
          (computableInPolyTime_relabelGate (f := fun p : ℕ × ℕ ↦ mapQ p.1 p.2) hmapQ_poly)
      have hrec := computableInPolyTime_recordBitsAndUncomputeCodes
        (houtBase.comp hn)
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' (hW_H.comp hn) (hnCoins_poly.comp hn))
          (ComputableInPolyTime.unary_mul' hq (hbP.comp hn)))
        (hbP.comp hn) (hgs_H.comp hn)
      have hrev := (ComputableInPolyTime.listReverse encGateCode).comp hqGs
      exact (ComputableInPolyTime.listAppend encGateCode).comp
        (((ComputableInPolyTime.listAppend encGateCode).comp (hqGs.prod hrec)).prod hrev)
    have hqCodes : ComputableInPolyTime queryCodes encUnary (encList encGateCode) :=
      ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hMtest_poly) hstep_poly
    have hmapOk_poly : ComputableInPolyTime (fun r : ℕ × ℕ ↦ mapOk r.1 r.2)
        (encPair encUnary encUnary) encUnary := by
      let encR := encPair encUnary encUnary
      have hn : ComputableInPolyTime (fun r : ℕ × ℕ ↦ r.1) encR encUnary :=
        ComputableInPolyTime.fst _ _
      have hw : ComputableInPolyTime (fun r : ℕ × ℕ ↦ r.2) encR encUnary :=
        ComputableInPolyTime.snd _ _
      have hinCR' := hinCR_poly.comp hn; have hWH' := hW_H.comp hn
      have hokW' : ComputableInPolyTime (fun r : ℕ × ℕ ↦ okWire r.1) encR encUnary := by
        dsimp [okWire, okOff]; fun_prop
      have hscr' : ComputableInPolyTime (fun r : ℕ × ℕ ↦ scrBase r.1) encR encUnary := by
        dsimp [scrBase, okWire, okOff]; fun_prop
      have houtOk' := houtStartOk_poly.comp hn
      have hc1 := ComputableInPolyTime.unary_lt.comp (hw.prod hinCR')
      have hc2 := ComputableInPolyTime.unary_lt.comp (hw.prod houtOk')
      have hb1 : ComputableInPolyTime (fun r : ℕ × ℕ ↦ W_H r.1 + r.2) encR encUnary :=
        ComputableInPolyTime.unary_add' hWH' hw
      have hb2 : ComputableInPolyTime (fun r : ℕ × ℕ ↦ scrBase r.1 + (r.2 - inCR r.1))
          encR encUnary :=
        ComputableInPolyTime.unary_add' hscr' (ComputableInPolyTime.unary_sub' hw hinCR')
      convert hc1.ite' hb1 (hc2.ite' hb2 hokW') using 1
      funext r; simp [mapOk]
    have hokCodes : ComputableInPolyTime okCodes encUnary (encList encGateCode) :=
      ComputableInPolyTime.mapWithInput hrevGsOk_poly (computableInPolyTime_relabelGate hmapOk_poly)
    exact (ComputableInPolyTime.listAppend encGateCode).comp
      (((ComputableInPolyTime.listAppend encGateCode).comp (hhad.prod hqCodes)).prod hokCodes)
  have houtStartQ_le (n q : ℕ) (hq : q < M_test n) : outStartQ (n, q) ≤ maxScrQ n :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩)
  have hmapQ_lt (n q : ℕ) (hq : q < M_test n) (w : ℕ) (hw : w < revWQ (n, q)) :
      mapQ n q w < W_tot n := by
    have hb := hQ_bounds (n, q); dsimp only at hb
    have hle := houtStartQ_le n q hq; have hin := hin_le n
    dsimp only [mapQ, W_tot, W_aux, scrBase, okWire, okOff, inLen] at *; split_ifs <;> omega
  have hmapQ_inj (n q : ℕ) (w₁ w₂ : ℕ) (hw₁ : w₁ < revWQ (n, q)) (hw₂ : w₂ < revWQ (n, q))
      (heq : mapQ n q w₁ = mapQ n q w₂) : w₁ = w₂ := by
    have hb := hQ_bounds (n, q); dsimp only at hb; have hin := hin_le n
    dsimp only [mapQ, scrBase, okWire, okOff, inLen] at *; split_ifs at heq <;> omega
  have hmapOk_lt (n w : ℕ) (hw : w < revWOk n) : mapOk n w < W_tot n := by
    have hb := hOk_bounds n
    dsimp only [mapOk, W_tot, W_aux, scrBase, okWire, okOff] at *; split_ifs <;> omega
  have hmapOk_inj (n w₁ w₂ : ℕ) (hw₁ : w₁ < revWOk n) (hw₂ : w₂ < revWOk n)
      (heq : mapOk n w₁ = mapOk n w₂) : w₁ = w₂ := by
    have hb := hOk_bounds n
    dsimp only [mapOk, scrBase, okWire, okOff] at *; split_ifs at heq <;> omega
  have hqGs_cl (n q : ℕ) (hq : q < M_test n) :
      IsClassical (W_tot n) ((revGsQ (n, q)).map (relabelGate (mapQ n q))) :=
    isClassical_map_relabelGate (hmapQ_lt n q hq)
      (fun _ h1 _ h2 ↦ hmapQ_inj n q _ _ h1 h2) (hQ_cl (n, q))
  have hokGs_cl (n : ℕ) : IsClassical (W_tot n) (okCodes n) :=
    isClassical_map_relabelGate (hmapOk_lt n) (fun _ h1 _ h2 ↦ hmapOk_inj n _ _ h1 h2) (hOk_cl n)
  have htest_wf (n : ℕ) : ∀ g ∈ testLocalGs n, WellFormed (W_tot n) g := by
    intro g hg
    dsimp only [testLocalGs, queryCodes] at hg
    simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hg
    rcases hg with ((hg | ⟨q, hq, hg⟩) | hg)
    · exact wellFormed_hadamardCodes (by dsimp [W_tot, W_aux, inCR]; omega) g hg
    · dsimp only [stepCodes] at hg
      simp only [List.mem_append] at hg
      rcases hg with (hg | hg) | hg
      · exact (hqGs_cl n q hq g hg).2
      · have hq_mul : (q + 1) * bP n ≤ M_test n * bP n := Nat.mul_le_mul_right (bP n) hq
        rw [Nat.add_mul, Nat.one_mul] at hq_mul
        exact wellFormed_recordBitsAndUncomputeCodes (Wsub := W_H n) (Wtot := W_tot n)
          (by dsimp [W_tot]; omega) (hout_le n) (by dsimp [recBase]; omega)
          (by dsimp [W_tot, W_aux, recBase, inCR]; omega) (hgs_H_wf n) g hg
      · exact (hqGs_cl n q hq g (List.mem_reverse.mp hg)).2
    · exact (hokGs_cl n g hg).2
  -- 4. Master circuit evaluation lemma for `testLocalGs n` on `tensor2 Φ |0⟩`.
  have heval_master (n : ℕ) (Φ : Qubits (W_H n)) :
      let eH : Fin (W_H n) ↪ Fin (W_tot n) := blockEmb 0 (by dsimp [W_tot]; omega)
      let bgFull (coins : Fin (nCoins n) → Bool)
          (ys : Fin (M_test n) → (Fin (bP n) → Bool)) (okb : Bool) : Fin (W_tot n) → Bool :=
        fun w ↦
          if h1 : W_H n ≤ w.val ∧ w.val < recBase n then
            coins ⟨w.val - W_H n, by dsimp [recBase] at h1; omega⟩
          else if h2 : recBase n ≤ w.val ∧ w.val < okWire n then
            (flattenRec ys).getD (w.val - recBase n) false
          else if w.val = okWire n then okb
          else false
      let okVal (coins : Fin (nCoins n) → Bool) (ys : Fin (M_test n) → (Fin (bP n) → Bool)) :
          Bool :=
        testOneFinalOk (N n) (bP n) (decCoinPrime (ps n) (s_p n) (List.ofFn coins))
          (s_p n) (s_mat n) (s_r n) (List.ofFn coins) (flattenRec ys)
      let opsFull (coins : Fin (nCoins n) → Bool) (ys : Fin (M_test n) → (Fin (bP n) → Bool)) :
          List (Qubits (W_H n) →ₗ[ℂ] Qubits (W_H n)) :=
        let p := decCoinPrime (ps n) (s_p n) (List.ofFn coins)
        List.ofFn fun q : Fin (M_test n) ↦
          queryOp (W_H n) (inBase n) (outBase n) (bP n) (gs_H n) (hout_le n)
            (encModMat (N n) (bP n) p
              (testOneQueryMatrix (N n) (bP n) p (s_p n) (s_mat n) (s_r n)
                (List.ofFn coins) (flattenRec ys) q.val)) (ys q)
      (∀ coins : Fin (nCoins n) → Bool,
        (∑ ys : Fin (M_test n) → (Fin (bP n) → Bool),
          ‖applySeq (opsFull coins ys) Φ‖ ^ 2) = ‖Φ‖ ^ 2) ∧
      projOutcomes (fun y : Fin (W_tot n) → Bool ↦
            y ⟨okWire n, by dsimp [W_tot, W_aux, okWire, okOff]; omega⟩ = true)
          (Circuit.eval (Circuit.ofCodes (W_tot n) (testLocalGs n))
            (tensor2 Φ (ket fun _ : Fin (W_aux n) ↦ false))) =
        ∑ coins : Fin (nCoins n) → Bool,
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ nCoins n •
            ∑ ys : Fin (M_test n) → (Fin (bP n) → Bool),
              if okVal coins ys = true then
                embedState eH (bgFull coins ys true) (applySeq (opsFull coins ys) Φ)
              else 0 := by
    intro eH bgFull okVal opsFull
    let eCoins : Fin (nCoins n) ↪ Fin (W_tot n) :=
      blockEmb (W_H n) (by dsimp [W_tot, W_aux, inCR]; omega)
    let bgCoins (coins : Fin (nCoins n) → Bool) : Fin (W_tot n) → Bool :=
      glue eCoins coins (fun _ ↦ false)
    -- Step A: evaluate `hadamardCodes (W_H n) (nCoins n)` on `tensor2 Φ |0⟩`.
    have hhad :
        Circuit.eval (Circuit.ofCodes (W_tot n) (hadamardCodes (W_H n) (nCoins n)))
            (tensor2 Φ (ket fun _ : Fin (W_aux n) ↦ false)) =
          ∑ coins : Fin (nCoins n) → Bool,
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ nCoins n • embedState eH (bgCoins coins) Φ := by
      rw [tensor2_ket_zero]
      change Circuit.eval (Circuit.ofCodes (W_tot n) (hadamardCodes (W_H n) (nCoins n)))
          (embedState eH (fun _ ↦ false) Φ) = _
      have hket (zH : Fin (W_H n) → Bool) :
          Circuit.eval (Circuit.ofCodes (W_tot n) (hadamardCodes (W_H n) (nCoins n)))
              (embedState eH (fun _ ↦ false) (ket zH)) =
            ∑ coins : Fin (nCoins n) → Bool,
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ nCoins n • embedState eH (bgCoins coins) (ket zH) := by
        rw [embedState_ket, eval_hadamardCodes_ket (by dsimp [W_tot, W_aux, inCR]; omega)]
        · refine sum_congr rfl fun coins _ ↦ ?_
          rw [embedState_ket]; congr 2; funext q
          dsimp only [bgCoins]
          change glue eCoins coins (glue eH zH (fun _ ↦ false)) q = _
          by_cases hq1 : ∃ i : Fin (nCoins n), eCoins i = q
          · obtain ⟨i, rfl⟩ := hq1
            rw [glue_apply_emb, glue_of_not eH _ _ fun j hj ↦ by
              have := j.2; have := congrArg Fin.val hj; simp [eH, eCoins] at this; omega,
              glue_apply_emb]
          · push Not at hq1
            rw [glue_of_not eCoins _ _ hq1]
            by_cases hq2 : ∃ j : Fin (W_H n), eH j = q
            · obtain ⟨j, rfl⟩ := hq2; rw [glue_apply_emb, glue_apply_emb]
            · push Not at hq2
              rw [glue_of_not eH _ _ hq2, glue_of_not eH _ _ hq2, glue_of_not eCoins _ _ hq1]
        · intro i
          exact glue_of_not eH zH (fun _ ↦ false) fun j hj ↦ by
            have := j.2; have := congrArg Fin.val hj; simp [eH] at this; omega
      rw [← sum_smul_ket Φ, map_sum, map_sum]
      simp_rw [map_smul, hket, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun coins _ ↦ ?_
      rw [map_sum, Finset.smul_sum]
      refine sum_congr rfl fun zH _ ↦ ?_
      rw [map_smul, smul_comm]
    -- Step B: for each fixed `coins`, evaluate `((List.range k).flatMap (stepCodes n))` by
    -- induction.
    let bgPref (k : ℕ) (coins : Fin (nCoins n) → Bool)
        (ys : Fin k → (Fin (bP n) → Bool)) : Fin (W_tot n) → Bool :=
      fun w ↦
        if h1 : W_H n ≤ w.val ∧ w.val < recBase n then
          coins ⟨w.val - W_H n, by dsimp [recBase] at h1; omega⟩
        else if h2 : recBase n ≤ w.val ∧ w.val < recBase n + k * bP n then
          (flattenRec ys).getD (w.val - recBase n) false
        else false
    have hqueries (coins : Fin (nCoins n) → Bool) :
        ∀ k ≤ M_test n,
          Circuit.eval (Circuit.ofCodes (W_tot n) ((List.range k).flatMap (stepCodes n)))
              (embedState eH (bgCoins coins) Φ) =
            ∑ ys : Fin k → (Fin (bP n) → Bool),
              embedState eH (bgPref k coins ys)
                (applySeq (List.ofFn fun q : Fin k ↦
                  let p := decCoinPrime (ps n) (s_p n) (List.ofFn coins)
                  queryOp (W_H n) (inBase n) (outBase n) (bP n) (gs_H n) (hout_le n)
                    (encModMat (N n) (bP n) p
                      (testOneQueryMatrix (N n) (bP n) p (s_p n) (s_mat n) (s_r n)
                        (List.ofFn coins) (flattenRec ys) q.val)) (ys q)) Φ) := by
      intro k hk; induction k with
      | zero =>
        rw [List.range_zero, List.flatMap_nil, Circuit.ofCodes_nil, Quantum.Circuit.eval_nil,
          Fintype.sum_unique, List.ofFn_zero, applySeq_nil]
        congr 2; funext w; dsimp only [bgCoins, bgPref]
        by_cases h1 : W_H n ≤ w.val ∧ w.val < recBase n
        · rw [dite_eq_left h1]
          have hw_eq : w = eCoins ⟨w.val - W_H n, by dsimp [recBase] at h1; omega⟩ :=
            Fin.ext (by simp [eCoins]; omega)
          conv_lhs => rw [hw_eq, glue_apply_emb]
        · rw [dite_eq_right h1, dite_eq_right (by omega), glue_of_not eCoins _ _ fun i hi ↦ by
            have := i.2; have := congrArg Fin.val hi; simp [eCoins, recBase] at this h1; omega]
      | succ k ih =>
        have hk_lt : k < M_test n := by omega
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, Circuit.ofCodes_append,
          Quantum.Circuit.eval_append, ih (by omega), map_sum]
        have hk_mul : (k + 1) * bP n ≤ M_test n * bP n := Nat.mul_le_mul_right (bP n) hk
        rw [Nat.add_mul, Nat.one_mul] at hk_mul
        let eRec_k : Fin (bP n) ↪ Fin (W_tot n) :=
          blockEmb (recBase n + k * bP n) (by dsimp [W_tot, W_aux, recBase, inCR]; omega)
        -- Apply `eval_queryCall` to every `ys : Fin k → (Fin (bP n) → Bool)` branch!
        have hstep_branch (ys : Fin k → (Fin (bP n) → Bool)) (u : Qubits (W_H n)) :
            Circuit.eval (Circuit.ofCodes (W_tot n) (stepCodes n k))
                (embedState eH (bgPref k coins ys) u) =
              ∑ y : Fin (bP n) → Bool,
                embedState eH (glue eRec_k y (bgPref k coins ys))
                  (let p := decCoinPrime (ps n) (s_p n) (List.ofFn coins)
                   queryOp (W_H n) (inBase n) (outBase n) (bP n) (gs_H n) (hout_le n)
                     (encModMat (N n) (bP n) p
                       (testOneQueryMatrix (N n) (bP n) p (s_p n) (s_mat n) (s_r n)
                         (List.ofFn coins) (flattenRec ys) k)) y u) := by
          let p := decCoinPrime (ps n) (s_p n) (List.ofFn coins)
          let xIn := encModMat (N n) (bP n) p
            (testOneQueryMatrix (N n) (bP n) p (s_p n) (s_mat n) (s_r n)
              (List.ofFn coins) (flattenRec ys) k)
          have hxIn_len : xIn.length = inLen n := length_encModMat (N n) (bP n) p _
          have hgs_shift : (gs_H n).map (GateCode.shift 0) = gs_H n :=
            List.map_id'' GateCode.shift_zero (gs_H n)
          have hrec0 : ∀ j : Fin (bP n),
              bgPref k coins ys ⟨recBase n + k * bP n + j.val, by
                dsimp [W_tot, W_aux, recBase, inCR]; omega⟩ = false := fun j ↦ by
            dsimp only [bgPref]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
          have hrev_eval (y : Fin (bP n) → Bool) (v : Qubits (W_H n)) :
              Circuit.eval (Circuit.ofCodes (W_tot n)
                  ((revGsQ (n, k)).map (relabelGate (mapQ n k))))
                  (embedState eH (glue eRec_k y (bgPref k coins ys)) v) =
                embedState eH (glue eRec_k y (bgPref k coins ys))
                  (Circuit.eval (Circuit.ofCodes (W_H n) (xorInCodes (inBase n) xIn)) v) := by
            have hcl_q := hqGs_cl n k hk_lt
            have hcl_xor : IsClassical (W_H n) (xorInCodes (inBase n) xIn) :=
              isClassical_xorInCodes (by rw [hxIn_len]; exact hin_le n)
            rw [← sum_smul_ket v]
            simp only [map_sum, map_smul, embedState_ket,
              Circuit.eval_ofCodes_ket hcl_q, Circuit.eval_ofCodes_ket hcl_xor]
            refine Finset.sum_congr rfl fun zH _ ↦ ?_
            congr 1; congr 1
            -- Compare `classicalRun` of `revGsQ` relabeled via `mapQ n k`!
            set bg' := glue eRec_k y (bgPref k coins ys)
            set X₀ := glue eH zH bg'
            let eQ : Fin (revWQ (n, k)) ↪ Fin (W_tot n) :=
              ⟨fun w ↦ ⟨mapQ n k w.val, hmapQ_lt n k hk_lt w.val w.2⟩,
               fun a b hab ↦ Fin.ext (hmapQ_inj n k a.val b.val a.2 b.2 (congrArg Fin.val hab))⟩
            have hrun_emb :
                classicalRun ((revGsQ (n, k)).map (relabelGate (mapQ n k))) X₀ =
                  glue eQ (classicalRun (revGsQ (n, k)) (X₀ ∘ eQ)) X₀ := by
              have hX₀_split : X₀ = glue eQ (X₀ ∘ eQ) X₀ := by
                funext q; by_cases hq : ∃ i, eQ i = q
                · obtain ⟨i, rfl⟩ := hq; rw [glue_apply_emb]; rfl
                · push Not at hq; rw [glue_of_not eQ _ _ hq]
              conv_lhs => rw [hX₀_split]
              exact classicalRun_map_relabelGate eQ (fun _ ↦ rfl) (hQ_cl (n, k)) (X₀ ∘ eQ) X₀
            have hhb := hQ_bounds (n, k); dsimp only at hhb
            have hX₀_scr : ∀ i : ℕ, inCR n ≤ i → i < outStartQ (n, k) →
                readBit (X₀ ∘ eQ) i = false := by
              intro i hi1 hi2
              rw [readBit_of_lt _ (by omega)]
              change X₀ (eQ ⟨i, by omega⟩) = false
              have heQi : (eQ ⟨i, by omega⟩).val = scrBase n + (i - inCR n) := by
                change mapQ n k i = _
                dsimp only [mapQ]
                rw [ite_eq_right (by omega), ite_eq_left hi2]
              dsimp only [X₀, bg']
              rw [glue_of_not eH _ _ fun j hj ↦ by
                  have := j.2; have hval := congrArg Fin.val hj
                  rw [heQi] at hval; simp [eH, scrBase, okWire, okOff] at hval; omega,
                glue_of_not eRec_k _ _ fun j hj ↦ by
                  have := j.2; have hval := congrArg Fin.val hj
                  rw [heQi] at hval
                  simp only [eRec_k, blockEmb_apply_val, scrBase, okWire, okOff, recBase,
                    inCR] at hval
                  omega]
              dsimp only [bgPref]
              rw [dite_eq_right (by
                    rw [heQi]; dsimp [scrBase, okWire, okOff, recBase, inCR]; omega),
                dite_eq_right (by rw [heQi]; dsimp [scrBase, okWire, okOff, recBase, inCR]; omega)]
            -- Identify `qFun ((n, k), inBits)` with `xIn` via `testOneQueryMatrix_congr_rec`!
            set inBitsQ := List.ofFn fun i : Fin (inCR n) ↦ readBit (X₀ ∘ eQ) i.val
            have hin_take : inBitsQ.take (nCoins n) = List.ofFn coins := by
              apply List.ext_getElem (by simp [inBitsQ, inCR])
              intro i hi1 hi2
              simp only [List.getElem_take, List.getElem_ofFn, inBitsQ]
              have hi_lt : i < nCoins n := by simpa using hi2
              have hi_inCR : i < inCR n := by dsimp [inCR]; omega
              have hi_rev : i < revWQ (n, k) := by omega
              rw [readBit_of_lt _ hi_rev]
              change X₀ (eQ ⟨i, hi_rev⟩) = coins ⟨i, hi_lt⟩
              have heQi : (eQ ⟨i, hi_rev⟩).val = W_H n + i := by
                change mapQ n k i = _; dsimp only [mapQ]; rw [ite_eq_left hi_inCR]
              dsimp only [X₀, bg']
              rw [glue_of_not eH _ _ fun j hj ↦ by
                  have := j.2; have hval := congrArg Fin.val hj
                  rw [heQi] at hval; simp [eH] at hval; omega,
                glue_of_not eRec_k _ _ fun j hj ↦ by
                  have := j.2; have hval := congrArg Fin.val hj
                  rw [heQi] at hval; simp [eRec_k, recBase] at hval; omega]
              dsimp only [bgPref]
              rw [dite_eq_left (by rw [heQi]; dsimp [recBase]; omega)]
              congr 1; exact Fin.ext (by dsimp; rw [heQi]; omega)
            have hin_drop_agree : ∀ j < k * bP n,
                (inBitsQ.drop (nCoins n)).getD j false = (flattenRec ys).getD j false := by
              intro j hj
              have hj_lt : nCoins n + j < inCR n := by dsimp [inCR]; omega
              have hj_rev : nCoins n + j < revWQ (n, k) := by omega
              rw [List.getD_eq_getElem?_getD, List.getElem?_drop,
                List.getElem?_eq_getElem (by simp only [inBitsQ, List.length_ofFn]; exact hj_lt),
                Option.getD_some]
              simp only [inBitsQ, List.getElem_ofFn]
              rw [readBit_of_lt _ hj_rev]
              change X₀ (eQ ⟨nCoins n + j, hj_rev⟩) = (flattenRec ys).getD j false
              have heQi : (eQ ⟨nCoins n + j, hj_rev⟩).val = recBase n + j := by
                change mapQ n k (nCoins n + j) = _
                dsimp only [mapQ, recBase]; rw [ite_eq_left hj_lt]; omega
              dsimp only [X₀, bg']
              rw [glue_of_not eH _ _ fun u hu ↦ by
                  have := u.2; have hval := congrArg Fin.val hu
                  rw [heQi] at hval; simp [eH, recBase] at hval; omega,
                glue_of_not eRec_k _ _ fun u hu ↦ by
                  have := u.2; have hval := congrArg Fin.val hu
                  rw [heQi] at hval; simp [eRec_k] at hval; omega]
              dsimp only [bgPref]
              rw [dite_eq_right (by rw [heQi]; omega), dite_eq_left (by rw [heQi]; omega), heQi,
                Nat.add_sub_cancel_left]
            have hqFun_eq : qFun ((n, k), inBitsQ) = xIn := by
              dsimp only [qFun, xIn, p]
              rw [hin_take, testOneQueryMatrix_congr_rec hk_lt hin_drop_agree]
            have hsem := hQ_sem (n, k) (X₀ ∘ eQ) hX₀_scr
            rw [hrun_emb]
            refine funext_readBit fun c ↦ ?_
            by_cases hc_in : inBase n ≤ c ∧ c < inBase n + inLen n
            · have hc_lt : c < W_tot n := by have := hin_le n; dsimp [W_tot, inLen] at *; omega
              have hc_rev : outStartQ (n, k) + (c - inBase n) < revWQ (n, k) := by omega
              have hw_eq : (⟨c, hc_lt⟩ : Fin (W_tot n)) =
                  eQ ⟨outStartQ (n, k) + (c - inBase n), hc_rev⟩ := by
                apply Fin.ext
                change c = mapQ n k (outStartQ (n, k) + (c - inBase n))
                dsimp only [mapQ]
                rw [ite_eq_right (by omega), ite_eq_right (by omega)]
                omega
              have hc_ltH : c < W_H n := by have := hin_le n; dsimp [inLen] at hc_in ⊢; omega
              have hwH_eq : (⟨c, hc_lt⟩ : Fin (W_tot n)) = eH ⟨c, hc_ltH⟩ := Fin.ext (by simp [eH])
              rw [readBit_of_lt _ hc_lt, readBit_of_lt _ hc_lt, hw_eq, glue_apply_emb,
                ← readBit_fin (classicalRun (revGsQ (n, k)) (X₀ ∘ eQ))
                  ⟨outStartQ (n, k) + (c - inBase n), hc_rev⟩, hsem,
                ite_eq_left (by dsimp; omega), Nat.add_sub_cancel_left,
                show (List.ofFn fun i : Fin (inCR n) ↦ readBit (X₀ ∘ eQ) i.val) = inBitsQ from rfl,
                hqFun_eq, ← hw_eq, hwH_eq, glue_apply_emb]
              rw [← readBit_fin (classicalRun (xorInCodes (inBase n) xIn) zH) ⟨c, hc_ltH⟩,
                readBit_classicalRun_xorInCodes (by rw [hxIn_len]; exact hin_le n)]
              simp only [hxIn_len, hc_in, and_self, ↓reduceIte]
              rw [readBit_of_lt _ hc_rev, Function.comp_apply, ← hw_eq, hwH_eq]
              dsimp only [X₀]
              rw [glue_apply_emb, readBit_of_lt _ hc_ltH]
            · by_cases hcW : c < W_tot n
              · rw [readBit_of_lt _ hcW, readBit_of_lt _ hcW]
                have hleft : glue eQ (classicalRun (revGsQ (n, k)) (X₀ ∘ eQ)) X₀ ⟨c, hcW⟩ =
                    X₀ ⟨c, hcW⟩ := by
                  by_cases hex : ∃ w : Fin (revWQ (n, k)), eQ w = ⟨c, hcW⟩
                  · obtain ⟨w, hw⟩ := hex
                    rw [← hw, glue_apply_emb,
                      ← readBit_fin (classicalRun (revGsQ (n, k)) (X₀ ∘ eQ)) w, hsem]
                    have hw_lt_out : w.val < outStartQ (n, k) := by
                      by_contra hge
                      have hval : mapQ n k w.val = c := congrArg Fin.val hw
                      dsimp only [mapQ] at hval
                      rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hval
                      have := w.2; omega
                    rw [ite_eq_right (by omega), readBit_of_lt _ w.2, Function.comp_apply, hw]
                  · push Not at hex; rw [glue_of_not eQ _ _ hex]
                rw [hleft]
                dsimp only [X₀]
                by_cases hcH : c < W_H n
                · have hwH : (⟨c, hcW⟩ : Fin (W_tot n)) = eH ⟨c, hcH⟩ := Fin.ext (by simp [eH])
                  rw [hwH, glue_apply_emb, glue_apply_emb, ← readBit_fin zH ⟨c, hcH⟩,
                    ← readBit_fin (classicalRun (xorInCodes (inBase n) xIn) zH) ⟨c, hcH⟩,
                    readBit_classicalRun_xorInCodes (by rw [hxIn_len]; exact hin_le n),
                    hxIn_len, ite_eq_right hc_in, Bool.xor_false]
                · rw [glue_of_not eH _ _ fun j hj ↦ by
                      have := j.2; have := congrArg Fin.val hj; simp [eH] at this; omega,
                    glue_of_not eH _ _ fun j hj ↦ by
                      have := j.2; have := congrArg Fin.val hj; simp [eH] at this; omega]
              · rw [readBit_of_le _ (not_lt.mp hcW), readBit_of_le _ (not_lt.mp hcW)]
          have hcall := eval_queryCall (W_H := W_H n) (W_tot := W_tot n) (hBase := 0)
            (inBase := inBase n) (outBase := outBase n) (bP := bP n)
            (recBase := recBase n + k * bP n)
            (by dsimp [W_tot]; omega) (hout_le n) (by dsimp [recBase]; omega)
            (by dsimp [W_tot, W_aux, recBase, inCR]; omega) (hgs_H_wf n)
            (fun g hg ↦ (hqGs_cl n k hk_lt g hg).2) (xIn := xIn) (bgPref k coins ys) hrec0
            hrev_eval u
          simpa only [stepCodes, zero_add, hgs_shift] using hcall
        simp_rw [hstep_branch]
        -- Reindex `(ys, y)` into `ys' : Fin (k + 1) → (Fin (bP n) → Bool)`.
        let sp : (Fin (k + 1) → (Fin (bP n) → Bool)) ≃
            (Fin k → (Fin (bP n) → Bool)) × (Fin (bP n) → Bool) :=
          { toFun := fun f ↦ (fun i ↦ f i.castSucc, f (Fin.last k))
            invFun := fun p i ↦ Fin.lastCases p.2 p.1 i
            left_inv := fun f ↦ funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i
            right_inv := fun ⟨a, b⟩ ↦ Prod.ext (funext fun _ ↦ by simp) (by simp) }
        rw [← Equiv.sum_comp sp.symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ys _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        have hflat_sp : flattenRec (sp.symm (ys, y)) = flattenRec ys ++ List.ofFn y := by
          have h1 : flattenRec (fun _ : Fin 1 ↦ y) = List.ofFn y := flattenRec_finOne y
          rw [← h1, ← flattenRec_eq_append ys (fun _ : Fin 1 ↦ y)]
          apply List.ext_getElem (by rw [length_flattenRec, length_flattenRec])
          intro u hu1 hu2
          have hbP_pos : 0 < bP n := by
            rw [length_flattenRec] at hu1
            by_contra h0; have hb0 : bP n = 0 := by omega
            rw [hb0, mul_zero] at hu1; omega
          set q := u / bP n; set j := u % bP n
          have hu_eq : q * bP n + j = u := by rw [mul_comm]; exact Nat.div_add_mod u (bP n)
          have hj : j < bP n := Nat.mod_lt u hbP_pos
          have hq : q < k + 1 :=
            (Nat.div_lt_iff_lt_mul hbP_pos).mpr (by rwa [length_flattenRec] at hu1)
          have hL := getD_flattenRec (sp.symm (ys, y)) hq hj
          have hR := getD_flattenRec (fun i : Fin (k + 1) ↦
            if h : i.val < k then ys ⟨i.val, h⟩ else y) hq hj
          rw [hu_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu1,
            Option.getD_some] at hL
          rw [hu_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu2,
            Option.getD_some] at hR
          rw [hL, hR]
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq) with hlt | heq
          · rw [dite_eq_left hlt]
            change Fin.lastCases y ys (Fin.castSucc ⟨q, hlt⟩) ⟨j, hj⟩ = ys ⟨q, hlt⟩ ⟨j, hj⟩
            rw [Fin.lastCases_castSucc]
          · have hnk : ¬ q < k := by dsimp [q] at heq ⊢; omega
            have hlast : (⟨q, hq⟩ : Fin (k + 1)) = Fin.last k := Fin.ext heq
            rw [dite_eq_right hnk]
            conv_lhs => rw [hlast]
            simp [sp]
        have hbg_sp : glue eRec_k y (bgPref k coins ys) =
          bgPref (k + 1) coins (sp.symm (ys, y)) := by
          funext w; dsimp only [bgPref]
          by_cases h1 : W_H n ≤ w.val ∧ w.val < recBase n
          · rw [dite_eq_left h1, glue_of_not eRec_k _ _ fun j hj ↦ by
              have := j.2; have := congrArg Fin.val hj; simp [eRec_k, recBase] at this h1; omega,
              dite_eq_left h1]
          · rw [dite_eq_right h1]
            by_cases h2 : recBase n ≤ w.val ∧ w.val < recBase n + k * bP n
            · have h2' : recBase n ≤ w.val ∧ w.val < recBase n + (k + 1) * bP n := by
                rw [Nat.add_mul, Nat.one_mul]; omega
              rw [dite_eq_left h2', glue_of_not eRec_k _ _ fun j hj ↦ by
                have := j.2; have := congrArg Fin.val hj; simp [eRec_k] at this; omega,
                dite_eq_right h1, dite_eq_left h2, hflat_sp,
                List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by rw [length_flattenRec]; omega)]
            · by_cases h3 : recBase n + k * bP n ≤ w.val ∧ w.val < recBase n + (k + 1) * bP n
              · have h2' : recBase n ≤ w.val ∧ w.val < recBase n + (k + 1) * bP n := by omega
                have hj_lt : w.val - (recBase n + k * bP n) < bP n := by
                  rw [Nat.add_mul, Nat.one_mul] at h3; omega
                have hw_eq : w = eRec_k ⟨w.val - (recBase n + k * bP n), hj_lt⟩ :=
                  Fin.ext (by simp [eRec_k]; omega)
                rw [dite_eq_left h2', hw_eq, glue_apply_emb, hflat_sp,
                  List.getD_eq_getElem?_getD, List.getElem?_append_right (by
                    rw [length_flattenRec]; simp [eRec_k]; omega),
                  length_flattenRec, List.getElem?_eq_getElem (by simp [eRec_k]; omega),
                  List.getElem_ofFn, Option.getD_some]
                congr 1; exact Fin.ext (by simp [eRec_k]; omega)
              · rw [dite_eq_right (by rw [Nat.add_mul, Nat.one_mul] at h3 ⊢; omega),
                  glue_of_not eRec_k _ _ fun j hj ↦ by
                    have := j.2; have := congrArg Fin.val hj
                    simp only [eRec_k, blockEmb_apply_val] at this
                    rw [Nat.add_mul, Nat.one_mul] at h3; omega,
                  dite_eq_right h1, dite_eq_right h2]
        have hops_sp :
            (List.ofFn fun q : Fin (k + 1) ↦
              let p := decCoinPrime (ps n) (s_p n) (List.ofFn coins)
              queryOp (W_H n) (inBase n) (outBase n) (bP n) (gs_H n) (hout_le n)
                (encModMat (N n) (bP n) p
                  (testOneQueryMatrix (N n) (bP n) p (s_p n) (s_mat n) (s_r n)
                    (List.ofFn coins) (flattenRec (sp.symm (ys, y))) q.val))
                (sp.symm (ys, y) q)) =
            (List.ofFn fun q : Fin k ↦
              let p := decCoinPrime (ps n) (s_p n) (List.ofFn coins)
              queryOp (W_H n) (inBase n) (outBase n) (bP n) (gs_H n) (hout_le n)
                (encModMat (N n) (bP n) p
                  (testOneQueryMatrix (N n) (bP n) p (s_p n) (s_mat n) (s_r n)
                    (List.ofFn coins) (flattenRec ys) q.val)) (ys q)) ++
            [let p := decCoinPrime (ps n) (s_p n) (List.ofFn coins)
             queryOp (W_H n) (inBase n) (outBase n) (bP n) (gs_H n) (hout_le n)
               (encModMat (N n) (bP n) p
                 (testOneQueryMatrix (N n) (bP n) p (s_p n) (s_mat n) (s_r n)
                   (List.ofFn coins) (flattenRec ys) k)) y] := by
          apply List.ext_getElem (by simp)
          intro idx h1 h2
          rw [List.getElem_ofFn]
          have h1' : idx < k + 1 := by simpa using h1
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1') with hlt | heq
          · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
            have hq_mat : testOneQueryMatrix (N n) (bP n)
                (decCoinPrime (ps n) (s_p n) (List.ofFn coins)) (s_p n) (s_mat n) (s_r n)
                (List.ofFn coins) (flattenRec (sp.symm (ys, y))) idx =
              testOneQueryMatrix (N n) (bP n)
                (decCoinPrime (ps n) (s_p n) (List.ofFn coins)) (s_p n) (s_mat n) (s_r n)
                (List.ofFn coins) (flattenRec ys) idx :=
              testOneQueryMatrix_congr_rec (by dsimp [M_test] at hk_lt; omega) fun j hj ↦ by
                rw [hflat_sp, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by
                    rw [length_flattenRec]
                    exact lt_of_lt_of_le hj (Nat.mul_le_mul_right (bP n) hlt.le))]
            have hys_eq : sp.symm (ys, y) ⟨idx, h1'⟩ = ys ⟨idx, hlt⟩ := by
              change Fin.lastCases y ys (Fin.castSucc ⟨idx, hlt⟩) = ys ⟨idx, hlt⟩
              rw [Fin.lastCases_castSucc]
            dsimp only
            rw [hq_mat, hys_eq]
          · subst heq
            rw [List.getElem_append_right (by simp)]
            simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton]
            have hq_mat : testOneQueryMatrix (N n) (bP n)
                (decCoinPrime (ps n) (s_p n) (List.ofFn coins)) (s_p n) (s_mat n) (s_r n)
                (List.ofFn coins) (flattenRec (sp.symm (ys, y))) idx =
              testOneQueryMatrix (N n) (bP n)
                (decCoinPrime (ps n) (s_p n) (List.ofFn coins)) (s_p n) (s_mat n) (s_r n)
                (List.ofFn coins) (flattenRec ys) idx :=
              testOneQueryMatrix_congr_rec hk_lt fun j hj ↦ by
                rw [hflat_sp, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by rw [length_flattenRec]; exact hj)]
            have hy_eq : sp.symm (ys, y) ⟨idx, h1'⟩ = y := by
              change sp.symm (ys, y) (Fin.last idx) = _; simp [sp]
            rw [hq_mat, hy_eq]
        rw [hbg_sp, hops_sp, applySeq_append, applySeq_cons, applySeq_nil]
    have hbgPref_eq (coins : Fin (nCoins n) → Bool) (ys : Fin (M_test n) → (Fin (bP n) → Bool)) :
        bgPref (M_test n) coins ys = bgFull coins ys false := by
      funext w; dsimp only [bgPref, bgFull, okWire, okOff, recBase, inCR]
      by_cases h1 : W_H n ≤ w.val ∧ w.val < W_H n + nCoins n
      · rw [dite_eq_left h1, dite_eq_left h1]
      · rw [dite_eq_right h1, dite_eq_right h1]
        have hiff : (W_H n + nCoins n ≤ w.val ∧ w.val < W_H n + nCoins n + M_test n * bP n) ↔
            (W_H n + nCoins n ≤ w.val ∧ w.val < W_H n + (nCoins n + M_test n * bP n)) := by omega
        by_cases h2 : W_H n + nCoins n ≤ w.val ∧ w.val < W_H n + nCoins n + M_test n * bP n
        · rw [dite_eq_left h2, dite_eq_left (hiff.mp h2)]
        · rw [dite_eq_right h2, dite_eq_right (mt hiff.mpr h2)]; split_ifs <;> rfl
    -- Step C: unitarity gives `∑ ys, ‖applySeq (opsFull coins ys) Φ‖ ^ 2 = ‖Φ‖ ^ 2`!
    have hsum_ops (coins : Fin (nCoins n) → Bool) :
        ∑ ys : Fin (M_test n) → (Fin (bP n) → Bool), ‖applySeq (opsFull coins ys) Φ‖ ^ 2 =
          ‖Φ‖ ^ 2 := by
      have hq_full := hqueries coins (M_test n) le_rfl
      have hnorm :
          ‖Circuit.eval (Circuit.ofCodes (W_tot n) (queryCodes n))
              (embedState eH (bgCoins coins) Φ)‖ ^ 2 = ‖Φ‖ ^ 2 := by
        rw [LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]
      rw [← hnorm, show queryCodes n = (List.range (M_test n)).flatMap (stepCodes n) from rfl,
        hq_full]
      have hdisj : ∀ {y₁ y₂ : Fin (M_test n) → (Fin (bP n) → Bool)}, y₁ ≠ y₂ →
          ∃ q : Fin (W_tot n), (∀ i : Fin (W_H n), eH i ≠ q) ∧
            bgPref (M_test n) coins y₁ q ≠ bgPref (M_test n) coins y₂ q := by
        intro y₁ y₂ hne
        have hex : ∃ q : Fin (M_test n), y₁ q ≠ y₂ q := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        obtain ⟨q, hq⟩ := hex
        have hexj : ∃ j : Fin (bP n), y₁ q j ≠ y₂ q j := by
          by_contra hall; push Not at hall; exact hq (funext hall)
        obtain ⟨j, hj⟩ := hexj
        have hmul : (q.val + 1) * bP n ≤ M_test n * bP n := Nat.mul_le_mul_right (bP n) q.2
        rw [Nat.add_mul, Nat.one_mul] at hmul
        refine ⟨⟨recBase n + q.val * bP n + j.val, by dsimp [W_tot, W_aux, recBase, inCR]; omega⟩,
          fun i hi ↦ by have := i.2; have := congrArg Fin.val hi; simp [eH, recBase] at this; omega,
          ?_⟩
        dsimp only [bgPref]
        have hnot1 : ¬ (W_H n ≤ recBase n + q.val * bP n + j.val ∧
            recBase n + q.val * bP n + j.val < recBase n) := by omega
        have hyes2 : recBase n ≤ recBase n + q.val * bP n + j.val ∧
            recBase n + q.val * bP n + j.val < recBase n + M_test n * bP n := by
          have := j.2; omega
        simp only [hnot1, hyes2, ↓reduceDIte, show recBase n + q.val * bP n + j.val - recBase n =
          q.val * bP n + j.val by omega, getD_flattenRec _ q.2 j.2]
        exact hj
      exact (norm_sum_embedState_sq _ hdisj _).symm
    -- Step D: evaluate `okCodes n` on `embedState eH (bgFull coins ys false) u`.
    have hok_eval (coins : Fin (nCoins n) → Bool)
        (ys : Fin (M_test n) → (Fin (bP n) → Bool)) (u : Qubits (W_H n)) :
        Circuit.eval (Circuit.ofCodes (W_tot n) (okCodes n))
            (embedState eH (bgFull coins ys false) u) =
          embedState eH (bgFull coins ys (okVal coins ys)) u := by
      have hcl_ok := hokGs_cl n
      rw [← sum_smul_ket u]
      simp only [map_sum, map_smul, embedState_ket, Circuit.eval_ofCodes_ket hcl_ok]
      refine Finset.sum_congr rfl fun zH _ ↦ ?_
      congr 1; congr 1
      set X₀ := glue eH zH (bgFull coins ys false)
      let eOk : Fin (revWOk n) ↪ Fin (W_tot n) :=
        ⟨fun w ↦ ⟨mapOk n w.val, hmapOk_lt n w.val w.2⟩,
         fun a b hab ↦ Fin.ext (hmapOk_inj n a.val b.val a.2 b.2 (congrArg Fin.val hab))⟩
      have hrun_emb : classicalRun (okCodes n) X₀ =
          glue eOk (classicalRun (revGsOk n) (X₀ ∘ eOk)) X₀ := by
        have hX₀_split : X₀ = glue eOk (X₀ ∘ eOk) X₀ := by
          funext q; by_cases hq : ∃ i, eOk i = q
          · obtain ⟨i, rfl⟩ := hq; rw [glue_apply_emb]; rfl
          · push Not at hq; rw [glue_of_not eOk _ _ hq]
        conv_lhs => rw [hX₀_split]
        exact classicalRun_map_relabelGate eOk (fun _ ↦ rfl) (hOk_cl n) (X₀ ∘ eOk) X₀
      have hhb := hOk_bounds n
      have hX₀_scr : ∀ i : ℕ, inCR n ≤ i → i < outStartOk n → readBit (X₀ ∘ eOk) i = false := by
        intro i hi1 hi2
        rw [readBit_of_lt _ (by omega)]
        change X₀ (eOk ⟨i, by omega⟩) = false
        have heOi : (eOk ⟨i, by omega⟩).val = scrBase n + (i - inCR n) := by
          change mapOk n i = _; dsimp only [mapOk]; rw [ite_eq_right (by omega), ite_eq_left hi2]
        dsimp only [X₀]
        rw [glue_of_not eH _ _ fun j hj ↦ by
            have := j.2; have hval := congrArg Fin.val hj
            rw [heOi] at hval; simp [eH, scrBase, okWire, okOff] at hval; omega]
        dsimp only [bgFull]
        rw [dite_eq_right (by rw [heOi]; dsimp [scrBase, okWire, okOff, recBase, inCR]; omega),
          dite_eq_right (by rw [heOi]; dsimp [scrBase, okWire, okOff, recBase, inCR]; omega),
          ite_eq_right (by rw [heOi]; dsimp [scrBase]; omega)]
      set inBitsOk := List.ofFn fun i : Fin (inCR n) ↦ readBit (X₀ ∘ eOk) i.val
      have hin_eq : inBitsOk = List.ofFn coins ++ flattenRec ys := by
        apply List.ext_getElem (by simp [inBitsOk, length_flattenRec, inCR])
        intro i hi1 hi2
        simp only [inBitsOk, List.getElem_ofFn]
        have hi_lt : i < inCR n := by simpa [inBitsOk] using hi1
        rw [readBit_of_lt _ (by omega)]
        change X₀ (eOk ⟨i, by omega⟩) = _
        have heOi : (eOk ⟨i, by omega⟩).val = W_H n + i := by
          change mapOk n i = _; dsimp only [mapOk]; rw [ite_eq_left hi_lt]
        dsimp only [X₀]
        rw [glue_of_not eH _ _ fun j hj ↦ by
            have := j.2; have hval := congrArg Fin.val hj
            rw [heOi] at hval; simp [eH] at hval; omega]
        dsimp only [bgFull]
        by_cases h1 : i < nCoins n
        · rw [dite_eq_left (by rw [heOi]; dsimp [recBase]; omega),
            List.getElem_append_left (by simp [h1]), List.getElem_ofFn]
          congr 1; exact Fin.ext (by dsimp; rw [heOi]; omega)
        · rw [dite_eq_right (by rw [heOi]; dsimp [recBase]; omega),
            dite_eq_left (by rw [heOi]; dsimp [okWire, okOff, recBase, inCR] at hi_lt ⊢; omega),
            List.getElem_append_right (by simp; omega)]
          have hsub : (eOk ⟨i, by omega⟩).val - recBase n = i - nCoins n := by
            rw [heOi]; dsimp [recBase]; omega
          have hlt_flat : i - nCoins n < (flattenRec ys).length := by
            rw [length_flattenRec]; dsimp [inCR] at hi_lt; omega
          rw [hsub, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_flat,
            Option.getD_some]
          simp only [List.length_ofFn]
      have hokFun_eq : okFun (n, inBitsOk) = [okVal coins ys] := by
        dsimp only [okFun, okVal]
        rw [hin_eq, List.take_left' (List.length_ofFn (f := coins)),
          List.drop_left' (List.length_ofFn (f := coins))]
      have hsem := hOk_sem n (X₀ ∘ eOk) hX₀_scr
      rw [hrun_emb]
      refine funext_readBit fun c ↦ ?_
      by_cases hc_ok : c = okWire n
      · subst hc_ok
        have hc_lt : okWire n < W_tot n := by dsimp [W_tot, W_aux, okWire, okOff]; omega
        have hw_eq : (⟨okWire n, hc_lt⟩ : Fin (W_tot n)) = eOk ⟨outStartOk n, by omega⟩ := by
          apply Fin.ext
          change okWire n = mapOk n (outStartOk n)
          dsimp only [mapOk]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [readBit_of_lt _ hc_lt, readBit_of_lt _ hc_lt, hw_eq, glue_apply_emb,
          ← readBit_fin (classicalRun (revGsOk n) (X₀ ∘ eOk)) ⟨outStartOk n, by omega⟩, hsem,
          ite_eq_left (by dsimp; omega), Nat.sub_self,
          show (List.ofFn fun i : Fin (inCR n) ↦ readBit (X₀ ∘ eOk) i.val) = inBitsOk from rfl,
          hokFun_eq]
        have hX0_ok : readBit (X₀ ∘ eOk) (outStartOk n) = false := by
          rw [readBit_of_lt _ (by omega), Function.comp_apply, ← hw_eq]
          dsimp only [X₀]
          rw [glue_of_not eH _ _ fun j hj ↦ by
            have := j.2; have := congrArg Fin.val hj; simp [eH, okWire, okOff] at this; omega]
          dsimp only [bgFull]
          rw [dite_eq_right (by dsimp [okWire, okOff, recBase, inCR]; omega),
            dite_eq_right (by dsimp [okWire, okOff, recBase, inCR]; omega), ite_eq_left rfl]
        rw [hX0_ok, Bool.false_xor, List.getD_cons_zero, ← hw_eq,
          glue_of_not eH _ _ fun j hj ↦ by
            have := j.2; have := congrArg Fin.val hj; simp [eH, okWire, okOff] at this; omega]
        dsimp only [bgFull]
        rw [dite_eq_right (by dsimp [okWire, okOff, recBase, inCR]; omega),
          dite_eq_right (by dsimp [okWire, okOff, recBase, inCR]; omega), ite_eq_left rfl]
      · by_cases hcW : c < W_tot n
        · rw [readBit_of_lt _ hcW, readBit_of_lt _ hcW]
          have hleft : glue eOk (classicalRun (revGsOk n) (X₀ ∘ eOk)) X₀ ⟨c, hcW⟩ =
              X₀ ⟨c, hcW⟩ := by
            by_cases hex : ∃ w : Fin (revWOk n), eOk w = ⟨c, hcW⟩
            · obtain ⟨w, hw⟩ := hex
              rw [← hw, glue_apply_emb,
                ← readBit_fin (classicalRun (revGsOk n) (X₀ ∘ eOk)) w, hsem]
              have hw_lt_out : w.val < outStartOk n := by
                by_contra hge
                have hval : mapOk n w.val = c := congrArg Fin.val hw
                dsimp only [mapOk] at hval
                rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hval
                exact hc_ok hval.symm
              rw [ite_eq_right (by omega), readBit_of_lt _ w.2, Function.comp_apply, hw]
            · push Not at hex; rw [glue_of_not eOk _ _ hex]
          rw [hleft]
          dsimp only [X₀]
          by_cases hcH : c < W_H n
          · have hwH : (⟨c, hcW⟩ : Fin (W_tot n)) = eH ⟨c, hcH⟩ := Fin.ext (by simp [eH])
            rw [hwH, glue_apply_emb, glue_apply_emb]
          · rw [glue_of_not eH _ _ fun j hj ↦ by
                have := j.2; have := congrArg Fin.val hj; simp [eH] at this; omega,
              glue_of_not eH _ _ fun j hj ↦ by
                have := j.2; have := congrArg Fin.val hj; simp [eH] at this; omega]
            dsimp only [bgFull]
            by_cases h1 : W_H n ≤ c ∧ c < recBase n
            · simp [h1]
            · by_cases h2 : recBase n ≤ c ∧ c < okWire n
              · simp [h1, h2]
              · simp [h1, h2, hc_ok]
        · rw [readBit_of_le _ (not_lt.mp hcW), readBit_of_le _ (not_lt.mp hcW)]
    -- Step E: combine Hadamard, queries, `okCodes`, and `projOutcomes`.
    refine ⟨hsum_ops, ?_⟩
    dsimp only [testLocalGs]
    rw [Circuit.ofCodes_append, Circuit.ofCodes_append, Quantum.Circuit.eval_append,
      Quantum.Circuit.eval_append, hhad, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun coins _ ↦ ?_
    rw [map_smul, map_smul, map_smul]
    congr 1
    rw [show queryCodes n = (List.range (M_test n)).flatMap (stepCodes n) from rfl,
      hqueries coins (M_test n) le_rfl]
    simp_rw [hbgPref_eq]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun ys _ ↦ ?_
    rw [hok_eval coins ys]
    ext z
    simp only [projOutcomes_apply, embedState_apply]
    have hok_bg : bgFull coins ys (okVal coins ys)
        ⟨okWire n, by dsimp [W_tot, W_aux, okWire, okOff]; omega⟩ = okVal coins ys := by
      dsimp only [bgFull]
      rw [dite_eq_right (by dsimp [okWire, okOff, recBase, inCR]; omega),
        dite_eq_right (by dsimp [okWire, okOff, recBase, inCR]; omega), ite_eq_left rfl]
    have hok_notH : ∀ i : Fin (W_H n), eH i ≠
        ⟨okWire n, by dsimp [W_tot, W_aux, okWire, okOff]; omega⟩ := fun i hi ↦ by
      have := i.2; have := congrArg Fin.val hi; simp [eH, okWire, okOff] at this; omega
    cases hokv : okVal coins ys
    · simp only [Bool.false_eq_true, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply]
      by_cases ha : AgreeOff eH z (bgFull coins ys false)
      · have hz := ha _ hok_notH
        rw [hokv] at hok_bg; rw [hok_bg] at hz
        simp [hz]
      · simp [ha]
    · simp only [↓reduceIte, embedState_apply]
      by_cases ha : AgreeOff eH z (bgFull coins ys true)
      · have hz := ha _ hok_notH
        rw [hokv] at hok_bg; rw [hok_bg] at hz
        rw [ite_eq_left hz, ite_eq_left ha]
      · simp [ha]
  -- 5. Assemble the existential witness and prove both soundness and honest completeness.
  refine ⟨W_aux, okOff, testLocalGs, fun n ↦ by dsimp [W_aux, okOff]; omega,
    hWaux_poly, hokOff_poly, htestLocalGs_poly, htest_wf, ?_, ?_⟩
  · -- Soundness bound!
    intro n hN1 hps1 hprimes Φ
    obtain ⟨-, heval⟩ := heval_master n Φ
    let eH : Fin (W_H n) ↪ Fin (W_tot n) := blockEmb 0 (by dsimp [W_tot]; omega)
    let bgFull (coins : Fin (nCoins n) → Bool)
        (ys : Fin (M_test n) → (Fin (bP n) → Bool)) (okb : Bool) : Fin (W_tot n) → Bool :=
      fun w ↦
        if h1 : W_H n ≤ w.val ∧ w.val < recBase n then
          coins ⟨w.val - W_H n, by dsimp [recBase] at h1; omega⟩
        else if h2 : recBase n ≤ w.val ∧ w.val < okWire n then
          (flattenRec ys).getD (w.val - recBase n) false
        else if w.val = okWire n then okb
        else false
    let okVal (coins : Fin (nCoins n) → Bool) (ys : Fin (M_test n) → (Fin (bP n) → Bool)) :
        Bool :=
      testOneFinalOk (N n) (bP n) (decCoinPrime (ps n) (s_p n) (List.ofFn coins))
        (s_p n) (s_mat n) (s_r n) (List.ofFn coins) (flattenRec ys)
    let opsFull (coins : Fin (nCoins n) → Bool) (ys : Fin (M_test n) → (Fin (bP n) → Bool)) :
        List (Qubits (W_H n) →ₗ[ℂ] Qubits (W_H n)) :=
      let p := decCoinPrime (ps n) (s_p n) (List.ofFn coins)
      List.ofFn fun q : Fin (M_test n) ↦
        queryOp (W_H n) (inBase n) (outBase n) (bP n) (gs_H n) (hout_le n)
          (encModMat (N n) (bP n) p
            (testOneQueryMatrix (N n) (bP n) p (s_p n) (s_mat n) (s_r n)
              (List.ofFn coins) (flattenRec ys) q.val)) (ys q)
    -- Compute `‖stepLoc (tensor2 Φ |0⟩)‖ ^ 2` via orthogonality on `(coins, ys)`.
    have hnorm_sq :
        ‖projOutcomes (fun y : Fin (W_tot n) → Bool ↦
              y ⟨okWire n, by dsimp [W_tot, W_aux, okWire, okOff]; omega⟩ = true)
            (Circuit.eval (Circuit.ofCodes (W_tot n) (testLocalGs n))
              (tensor2 Φ (ket fun _ : Fin (W_aux n) ↦ false)))‖ ^ 2 =
          ((2 : ℝ) ^ nCoins n)⁻¹ *
            ∑ coins : Fin (nCoins n) → Bool,
              ∑ ys : Fin (M_test n) → (Fin (bP n) → Bool),
                if okVal coins ys = true then ‖applySeq (opsFull coins ys) Φ‖ ^ 2 else 0 := by
      rw [heval, norm_sum_disjoint_block_sq (base := W_H n) (len := nCoins n)
        (by dsimp [W_tot, W_aux, inCR]; omega)]
      · simp_rw [norm_smul_sqrt_inv_pow_loc, ← Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun coins _ ↦ ?_
        have hdisj : ∀ {y₁ y₂ : Fin (M_test n) → (Fin (bP n) → Bool)}, y₁ ≠ y₂ →
            ∃ q : Fin (W_tot n), (∀ i : Fin (W_H n), eH i ≠ q) ∧
              bgFull coins y₁ true q ≠ bgFull coins y₂ true q := by
          intro y₁ y₂ hne
          have hex : ∃ q : Fin (M_test n), y₁ q ≠ y₂ q := by
            by_contra hall; push Not at hall; exact hne (funext hall)
          obtain ⟨q, hq⟩ := hex
          have hexj : ∃ j : Fin (bP n), y₁ q j ≠ y₂ q j := by
            by_contra hall; push Not at hall; exact hq (funext hall)
          obtain ⟨j, hj⟩ := hexj
          have hmul : (q.val + 1) * bP n ≤ M_test n * bP n := Nat.mul_le_mul_right (bP n) q.2
          rw [Nat.add_mul, Nat.one_mul] at hmul
          refine ⟨⟨recBase n + q.val * bP n + j.val,
              by dsimp [W_tot, W_aux, recBase, inCR]; omega⟩,
            fun i hi ↦ by
              have := i.2; have := congrArg Fin.val hi; simp [eH, recBase] at this; omega,
            ?_⟩
          dsimp only [bgFull]
          have hnot1 : ¬ (W_H n ≤ recBase n + q.val * bP n + j.val ∧
              recBase n + q.val * bP n + j.val < recBase n) := by omega
          have hyes2 : recBase n ≤ recBase n + q.val * bP n + j.val ∧
              recBase n + q.val * bP n + j.val < okWire n := by
            have := j.2; dsimp [okWire, okOff, recBase, inCR]; omega
          simp only [hnot1, hyes2, ↓reduceDIte, show recBase n + q.val * bP n + j.val - recBase n =
            q.val * bP n + j.val by omega, getD_flattenRec _ q.2 j.2]
          exact hj
        have hrew : (∑ ys : Fin (M_test n) → (Fin (bP n) → Bool),
              if okVal coins ys = true then
                embedState eH (bgFull coins ys true) (applySeq (opsFull coins ys) Φ)
              else 0) =
            ∑ ys : Fin (M_test n) → (Fin (bP n) → Bool),
              embedState eH (bgFull coins ys true)
                (if okVal coins ys = true then applySeq (opsFull coins ys) Φ else 0) :=
          Finset.sum_congr rfl fun ys _ ↦ by split_ifs <;> simp
        rw [hrew, norm_sum_embedState_sq _ hdisj]
        refine Finset.sum_congr rfl fun ys _ ↦ by split_ifs <;> simp
      · intro coins z hz i
        have hnz : (∑ ys : Fin (M_test n) → (Fin (bP n) → Bool),
            if okVal coins ys = true then
              embedState eH (bgFull coins ys true) (applySeq (opsFull coins ys) Φ)
            else 0).ofLp z ≠ 0 :=
          fun h0 ↦ hz (by rw [WithLp.ofLp_smul, Pi.smul_apply, h0, smul_zero])
        rw [WithLp.ofLp_sum, Finset.sum_apply] at hnz
        obtain ⟨ys, -, hys⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
        split_ifs at hys with hok
        · rw [embedState_apply] at hys
          have ha : AgreeOff eH z (bgFull coins ys true) := by
            by_contra hna; exact hys (by rw [ite_eq_right hna])
          have hnotH : ∀ j : Fin (W_H n), eH j ≠ ⟨W_H n + i.val, by
              dsimp [W_tot, W_aux, inCR]; omega⟩ := fun j hj ↦ by
            have := j.2; have := congrArg Fin.val hj; simp [eH] at this; omega
          rw [ha _ hnotH]; dsimp only [bgFull]
          rw [dite_eq_left (by dsimp [recBase]; have := i.2; omega)]
          congr 1; exact Fin.ext (by dsimp; omega)
        · exact absurd rfl hys
    -- Split `coins` into `(c_pm, c_R)` and apply `sum_testOneFinalOk_eq_testOneAcceptSq`!
    have hnorm_accept :
        ‖projOutcomes (fun y : Fin (W_tot n) → Bool ↦
              y ⟨okWire n, by dsimp [W_tot, W_aux, okWire, okOff]; omega⟩ = true)
            (Circuit.eval (Circuit.ofCodes (W_tot n) (testLocalGs n))
              (tensor2 Φ (ket fun _ : Fin (W_aux n) ↦ false)))‖ ^ 2 =
          ((2 : ℝ) ^ nPM n)⁻¹ *
            ∑ c_pm : Fin (nPM n) → Bool,
              let p := decCoinPrime (ps n) (s_p n) (List.ofFn c_pm)
              let A := decCoinMat (N n) p (s_p n) (s_mat n) (List.ofFn c_pm)
              testOneAcceptSq p (N n) (bP n) (s_r n)
                (fun B y ↦ queryOp (W_H n) (inBase n) (outBase n) (bP n) (gs_H n) (hout_le n)
                  (encModMat (N n) (bP n) p B) y) A Φ := by
      rw [hnorm_sq, ← Equiv.sum_comp (split_bits_equiv (nPM n) ((N n - 1) * s_r n)).symm,
        Fintype.sum_prod_type]
      dsimp only [nCoins]; rw [pow_add, mul_inv, mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun c_pm _ ↦ ?_
      set p := decCoinPrime (ps n) (s_p n) (List.ofFn c_pm)
      have hp_mem : p ∈ ps n := decCoinPrime_mem hps1 (s_p n) (List.ofFn c_pm)
      have hp_pos : 0 < p := (hprimes p hp_mem).1.pos
      have hp_eq (c_R : Fin ((N n - 1) * s_r n) → Bool) :
          decCoinPrime (ps n) (s_p n) (List.ofFn c_pm ++ List.ofFn c_R) = p :=
        decCoinPrime_congr fun j hj ↦ by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by simp [nPM]; omega)]
      have hrew_R (c_R : Fin ((N n - 1) * s_r n) → Bool) :
          (∑ ys : Fin (M_test n) → (Fin (bP n) → Bool),
            if okVal ((split_bits_equiv (nPM n) ((N n - 1) * s_r n)).symm (c_pm, c_R)) ys =
              true then
              ‖applySeq (opsFull ((split_bits_equiv (nPM n) ((N n - 1) * s_r n)).symm (c_pm, c_R))
                ys) Φ‖ ^ 2
            else 0) =
          ∑ ys : Fin (testOneNumQueries (N n)) → (Fin (bP n) → Bool),
            if testOneFinalOk (N n) (bP n) p (s_p n) (s_mat n) (s_r n)
                (List.ofFn c_pm ++ List.ofFn c_R) (flattenRec ys) = true then
              ‖applySeq (List.ofFn fun q : Fin (testOneNumQueries (N n)) ↦
                queryOp (W_H n) (inBase n) (outBase n) (bP n) (gs_H n) (hout_le n)
                  (encModMat (N n) (bP n) p
                    (testOneQueryMatrix (N n) (bP n) p (s_p n) (s_mat n) (s_r n)
                      (List.ofFn c_pm ++ List.ofFn c_R) (flattenRec ys) q.val)) (ys q)) Φ‖ ^ 2
            else 0 := by
        refine Finset.sum_congr rfl fun ys _ ↦ ?_
        simp only [okVal, opsFull, list_ofFn_split_bits, hp_eq c_R]
        rfl
      simp_rw [hrew_R]
      exact sum_testOneFinalOk_eq_testOneAcceptSq hN1 hp_pos
        (fun B y ↦ queryOp (W_H n) (inBase n) (outBase n) (bP n) (gs_H n) (hout_le n)
          (encModMat (N n) (bP n) p B) y) c_pm Φ
    change (∑ c_pm : Fin (nPM n) → Bool, _) ≤
      (2 * (2 : ℝ) ^ nPM n) *
        (‖Φ‖ ^ 2 -
          ‖projOutcomes (fun y : Fin (W_tot n) → Bool ↦
              y ⟨okWire n, by dsimp [W_tot, W_aux, okWire, okOff]; omega⟩ = true)
            (Circuit.eval (Circuit.ofCodes (W_tot n) (testLocalGs n))
              (tensor2 Φ (ket fun _ : Fin (W_aux n) ↦ false)))‖ ^ 2)
    rw [hnorm_accept]
    have hsum_le :
        (∑ c_pm : Fin (nPM n) → Bool,
            let p := decCoinPrime (ps n) (s_p n) (List.ofFn c_pm)
            let A := decCoinMat (N n) p (s_p n) (s_mat n) (List.ofFn c_pm)
            ‖queryOp (W_H n) (inBase n) (outBase n) (bP n) (gs_H n) (hout_le n)
                (encModMat (N n) (bP n) p A)
                (fun j ↦ (BitString.lowBits (bP n) (NatPermanent A % p)).getD j.val false) Φ -
                  Φ‖ ^ 2) ≤
          (∑ c_pm : Fin (nPM n) → Bool,
            let p := decCoinPrime (ps n) (s_p n) (List.ofFn c_pm)
            let A := decCoinMat (N n) p (s_p n) (s_mat n) (List.ofFn c_pm)
            2 * (‖Φ‖ ^ 2 - testOneAcceptSq p (N n) (bP n) (s_r n)
              (fun B y ↦ queryOp (W_H n) (inBase n) (outBase n) (bP n) (gs_H n) (hout_le n)
                (encModMat (N n) (bP n) p B) y) A Φ)) := by
      refine Finset.sum_le_sum fun c_pm _ ↦ ?_
      set p := decCoinPrime (ps n) (s_p n) (List.ofFn c_pm)
      obtain ⟨hp_pr, h4N, hpbP, hsr⟩ := hprimes p (decCoinPrime_mem hps1 (s_p n) (List.ofFn c_pm))
      exact testOneAcceptSq_soundness
        (fun B y ↦ queryOp (W_H n) (inBase n) (outBase n) (bP n) (gs_H n) (hout_le n)
          (encModMat (N n) (bP n) p B) y)
        (fun B v ↦ sum_norm_sq_queryOp (hout_le n) _ v)
        (fun B y v ↦ norm_queryOp_sub_sq (hout_le n) _ y v)
        hp_pr hN1 h4N hpbP hsr (length_decCoinMat _ _ _ _ _) Φ
    refine hsum_le.trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have h2ne : (2 : ℝ) ^ nPM n ≠ 0 := by positivity
    field_simp [h2ne]
  · -- Honest-advice completeness local distance bound!
    intro n hN1 hps1 hprimes Φ₀ δ hΦ₀ hδ hMδ hΦ₀_acc
    obtain ⟨hsum_ops, heval⟩ := heval_master n Φ₀
    exact testOne_honest_bound (hout_le n) (by dsimp [W_aux, inCR, nCoins, nPM, M_test]; omega)
      hN1 hps1 hprimes hΦ₀ hδ hMδ hΦ₀_acc hsum_ops heval

end Papers.arxiv_2403_09994
