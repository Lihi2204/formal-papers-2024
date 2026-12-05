module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Tom Gur, Siddhartha Jain, Jiawei
   Li, "Quantum Communication Advantage in TFNP", arXiv:2411.03296,
   https://arxiv.org/abs/2411.03296. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03296.TotalQuantumSetup

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Worst-Case Quantum SMP Easiness and Totality of `T-BiNC`

This module combines Zhandry's `k`-wise independent quantum query indistinguishability
(`zhandry_2q_wise_expect_eq`), a Chebyshev bad-flag bound on Algorithm 3's `M = 1000 * P.t` query
copies, and the `BiNC` Algorithm 2 average-case error bound (`claim_6_4_expected_bounds`) to prove
worst-case quantum SMP easiness (`lem: quantum easiness of TBNC`, `main.tex:929-931`) and totality
of `T-BiNC` (`main.tex:920-923`) for *Quantum Communication Advantage in TFNP* (`arXiv:2411.03296`).

## Main results

* `Papers.arxiv_2411_03296.expect_tbincBlockFailProb_eq_uniform`: replacing the `n^2`-wise
  independent XOR-shifted hash family by a truly uniform 6-bit oracle preserves the expected
  single-block failure probability exactly whenever `20 ≤ P.t`.
* `Papers.arxiv_2411_03296.tbincBlockFailProb_le`: pointwise single-block failure decomposition
  into the bad-flag probability plus the Algorithm 2 `BiNC` error terms.
* `Papers.arxiv_2411_03296.lem_quantum_easiness_tbinc`: worst-case success probability of
  Algorithm 3 is at least `2 / 3` using at most `49000 * P.n ^ 9` qubits for all `P.t ≥ 2000`.
* `Papers.arxiv_2411_03296.totalBiNCRel_total`: `TotalBiNCRel P` is total for every `P.t ≥ 2000`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03296

open Finset
open Cslib.Quantum Cslib.Probability
open scoped BigOperators ENNReal ComplexConjugate InnerProductSpace

/-! ### Zhandry replacement, Chebyshev flag bound, and `lem: quantum easiness of TBNC` -/

section QuantumEasinessTBNC

/-- Replacing the `P.n ^ 2`-wise independent XOR-shifted hash family by a truly uniform 6-bit
oracle preserves `tbincBlockFailProb` exactly whenever `20 ≤ P.t`. -/
theorem expect_tbincBlockFailProb_eq_uniform (P : CodeParams) (ht : 20 ≤ P.t)
    (H₀ : Fin P.n → P.Alphabet → (Fin 6 → Bool)) :
    (𝔼 k : HashKey P, tbincBlockFailProb P (xorOracle H₀ (hashEval P k))) =
      𝔼 G : Fin P.n → P.Alphabet → (Fin 6 → Bool), tbincBlockFailProb P G := by
  classical
  -- Uncurry `Fin P.n → P.Alphabet → (Fin 6 → Bool)` to `(Fin P.n × P.Alphabet) → (Fin 6 → Bool)`.
  let eOra : (Fin P.n × P.Alphabet → (Fin 6 → Bool)) ≃ (Fin P.n → P.Alphabet → (Fin 6 → Bool)) :=
    Equiv.curry (Fin P.n) P.Alphabet (Fin 6 → Bool)
  have hkr : 2 * (P.n * tbincCopies P) + P.n ≤ hashDegree P := by
    have h2t : 2000 * P.t + 2 ≤ 2 ^ P.t := by
      have hind : ∀ t, 20 ≤ t → 2000 * t + 2 ≤ 2 ^ t := by
        intro t ht'
        induction t with
        | zero => omega
        | succ m ih =>
          by_cases hm : 20 ≤ m
          · have hih := ih hm
            rw [pow_succ']
            omega
          · have hm19 : m = 19 := by omega
            subst hm19; norm_num
      exact hind P.t ht
    have h2m : 2 * tbincCopies P + 1 ≤ P.n := by
      rw [tbincCopies_eq, CodeParams.n_eq]; omega
    rw [hashDegree_eq]
    calc 2 * (P.n * tbincCopies P) + P.n = P.n * (2 * tbincCopies P + 1) := by ring
      _ ≤ P.n * P.n := Nat.mul_le_mul_left P.n h2m
      _ = P.n ^ 2 := (sq P.n).symm
  have hh : IsKWiseIndependentHash (hashDegree P)
      (fun k (p : Fin P.n × P.Alphabet) => xorBits (H₀ p.1 p.2) (hashEval P k p.1 p.2)) :=
    isKWiseIndependentHash_xorShift (isKWiseIndependent_hashEval P) (fun p => H₀ p.1 p.2)
  let Q : BlockReg P → Finset (Fin P.n × P.Alphabet) := fun s =>
    Finset.univ.image fun jr : Fin P.n × Fin (tbincCopies P) => (jr.1, (s.1 jr).1)
  have hQ : ∀ s : BlockReg P, #(Q s) ≤ P.n * tbincCopies P := fun s => by
    calc #(Q s) ≤ #(Finset.univ : Finset (Fin P.n × Fin (tbincCopies P))) := Finset.card_image_le
      _ = P.n * tbincCopies P := by simp
  let fψ : ∀ s : BlockReg P, (Q s → (Fin 6 → Bool)) → ℂ := fun s g =>
    (∏ jr : Fin P.n × Fin (tbincCopies P),
      if g ⟨(jr.1, (s.1 jr).1),
          Finset.mem_image.mpr ⟨jr, Finset.mem_univ _, rfl⟩⟩ = (s.1 jr).2 then
        ((Real.sqrt (Fintype.card P.Alphabet))⁻¹ : ℂ) else 0) *
    (codeAmp P.code s.2.1 * (ket (0 : Fin P.n → P.Alphabet)).ofLp s.2.2)
  have hψ : ∀ (g : Fin P.n × P.Alphabet → (Fin 6 → Bool)) (s : BlockReg P),
      (tbincBlockInputState P (eOra g)).ofLp s = fψ s ((Q s).restrict g) := fun g s => by
    simp only [tbincBlockInputState_eq, prodState_apply, piProdState_ofLp, querySingleVec_ofLp,
      fψ, eOra, Equiv.curry_apply, Function.curry_apply, Finset.restrict]
    congr 1
  let R : BlockReg P → Finset (Fin P.n × P.Alphabet) := fun z =>
    Finset.univ.image fun j : Fin P.n => (j, z.2.2 j)
  have hR : ∀ z : BlockReg P, #(R z) ≤ P.n := fun z => by
    calc #(R z) ≤ #(Finset.univ : Finset (Fin P.n)) := Finset.card_image_le
      _ = P.n := by simp
  let fE : ∀ z : BlockReg P, (R z → (Fin 6 → Bool)) → Bool := fun z g =>
    !decide (z.2.2 ∈ P.code ∧
      ∀ j : Fin P.n, and6 (g ⟨(j, z.2.2 j), Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩) =
        false)
  have hE : ∀ (g : Fin P.n × P.Alphabet → (Fin 6 → Bool)) (z : BlockReg P),
      decide (z ∈ tbincBlockFailSet P (eOra g)) = fE z ((R z).restrict g) := fun g z => by
    simp only [mem_tbincBlockFailSet_iff, nullCodewordRel_iff, and6Oracle_apply,
      eOra, Equiv.curry_apply, Function.curry_apply, fE, Finset.restrict, decide_not]
    congr 1
  have hz := zhandry_2q_wise_expect_eq hkr hh (tbincFixedBlockUnitary P)
    (fun g => tbincBlockInputState P (eOra g)) Q hQ fψ hψ
    (fun g => tbincBlockFailSet P (eOra g)) R hR fE hE
  -- Identify both expectations with `tbincBlockFailProb P`.
  have hL : (𝔼 k : HashKey P, tbincBlockFailProb P (xorOracle H₀ (hashEval P k))) =
      𝔼 k : HashKey P, Cslib.Quantum.measureProb
        (tbincFixedBlockUnitary P (tbincBlockInputState P
          (eOra fun p => xorBits (H₀ p.1 p.2) (hashEval P k p.1 p.2))))
        (tbincBlockFailSet P (eOra fun p => xorBits (H₀ p.1 p.2) (hashEval P k p.1 p.2))) := rfl
  have hR_eq : (𝔼 g : Fin P.n × P.Alphabet → (Fin 6 → Bool),
      Cslib.Quantum.measureProb
        (tbincFixedBlockUnitary P (tbincBlockInputState P (eOra g)))
        (tbincBlockFailSet P (eOra g))) =
      𝔼 G : Fin P.n → P.Alphabet → (Fin 6 → Bool), tbincBlockFailProb P G := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, Fintype.card_congr eOra]
    congr 1
    exact Fintype.sum_equiv eOra _ _ fun _ => rfl
  rw [hL, hz, hR_eq]

/-- Pointwise single-block failure decomposition: for EVERY fixed 6-bit oracle `G`,
`tbincBlockFailProb P G` is bounded by the bad-flag probability `∑ j, (1 - |T_j| / (63 |Σ|)) ^ M`
plus the `BiNC` Algorithm 2 error `2 * epsOf (and6Oracle G) + 2 * delOf (and6Oracle G)`. -/
theorem tbincBlockFailProb_le (P : CodeParams)
    (G : Fin P.n → P.Alphabet → (Fin 6 → Bool)) :
    let GOOD : Finset ((Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet)) :=
      @Finset.filter _ (fun q => q.1 ∈ dualFoldedCode P.code ∧ q.2 ∈ goodErrors (1 / 64) 0.01)
        (Classical.decPred _) Finset.univ
    let H := and6Oracle G
    tbincBlockFailProb P G ≤
      (∑ j : Fin P.n,
        (1 - ((Finset.univ.filter fun a : P.Alphabet => H j a = false).card : ℝ) /
          (63 * (Fintype.card P.Alphabet : ℝ))) ^ tbincCopies P) +
      2 * (∑ q ∈ GOODᶜ, ‖qftSpace 2 (codeAmp P.code) q.1 * qftSpace 2 (oracleAmp H) q.2‖ ^ 2) +
      2 * (∑ z : Fin P.n → P.Alphabet,
        ‖∑ q ∈ GOODᶜ.filter (fun q => q.1 + q.2 = z),
          qftSpace 2 (codeAmp P.code) q.1 * qftSpace 2 (oracleAmp H) q.2‖ ^ 2) := by
  classical
  intro GOOD H
  let ψ0 := tbincBlockInputState P G
  let ψ1 := leftTensorId ((Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet))
    (tensorPiIsometry (idTensorVU0 P.Alphabet)) ψ0
  let ψ2 := reindexIsometry (tbincSelectEquiv P) ψ1
  let ψ3 := idTensorRight (CopyReg P) (tbincCoreUnitary P) ψ2
  have hψ3 : tbincFixedBlockUnitary P ψ0 = ψ3 := rfl
  have hψ1_eq : ψ1 = prodState
      (piProdState fun jr : Fin P.n × Fin (tbincCopies P) =>
        idTensorVU0 P.Alphabet (querySingleVec (G jr.1)))
      (prodState (WithLp.toLp 2 (codeAmp P.code)) (ket (0 : Fin P.n → P.Alphabet))) := by
    dsimp only [ψ1, ψ0]
    rw [tbincBlockInputState_eq, leftTensorId_prodState, tensorPiIsometry_piProdState]
  -- Split `tbincBlockFailProb P G` by `GoodFlags P q.1`.
  have hsplit : tbincBlockFailProb P G ≤
      (∑ c ∈ Finset.univ.filter (fun c => ¬GoodFlags P c),
        ∑ xw : (Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet), ‖ψ3.ofLp (c, xw)‖ ^ 2) +
      (∑ c ∈ Finset.univ.filter (fun c => GoodFlags P c),
        ∑ xw ∈ Finset.univ.filter (fun xw : (Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet) =>
            ¬NullCodewordRel (P.code : Set (Fin P.n → P.Alphabet)) H xw.2),
          ‖ψ3.ofLp (c, xw)‖ ^ 2) := by
    rw [tbincBlockFailProb_eq]; unfold Cslib.Quantum.measureProb
    rw [hψ3]
    have hfilt : ∑ y ∈ tbincBlockFailSet P G, ‖ψ3.ofLp y‖ ^ 2 =
        ∑ c : CopyReg P, ∑ xw : (Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet),
          if (c, xw) ∈ tbincBlockFailSet P G then ‖ψ3.ofLp (c, xw)‖ ^ 2 else 0 := by
      rw [← Fintype.sum_prod_type (f := fun y : BlockReg P =>
          if y ∈ tbincBlockFailSet P G then ‖ψ3.ofLp y‖ ^ 2 else 0),
        ← Finset.sum_filter]
      congr 1; ext y; simp
    rw [hfilt]
    have hsplit_c : ∀ c : CopyReg P,
        (∑ xw : (Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet),
          if (c, xw) ∈ tbincBlockFailSet P G then ‖ψ3.ofLp (c, xw)‖ ^ 2 else 0) ≤
        (if ¬GoodFlags P c then ∑ xw, ‖ψ3.ofLp (c, xw)‖ ^ 2 else 0) +
        (if GoodFlags P c then
          ∑ xw ∈ Finset.univ.filter (fun xw : (Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet) =>
            ¬NullCodewordRel (P.code : Set (Fin P.n → P.Alphabet)) H xw.2),
            ‖ψ3.ofLp (c, xw)‖ ^ 2 else 0) := fun c => by
      by_cases hg : GoodFlags P c
      · simp only [hg, not_true_eq_false, ↓reduceIte, zero_add]
        rw [Finset.sum_filter]
        refine le_of_eq (Finset.sum_congr rfl fun xw _ => ?_)
        simp [mem_tbincBlockFailSet_iff, H]
      · simp only [hg, not_false_eq_true, ↓reduceIte, add_zero]
        refine Finset.sum_le_sum fun xw _ => ?_
        split_ifs
        · exact le_rfl
        · exact sq_nonneg _
    refine (Finset.sum_le_sum fun c _ => hsplit_c c).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  -- Part 1: Bad-flags sum equals `1 - ∏_j (1 - (1 - |T_j| / (63 |Σ|))^M) ≤ ∑_j (...)^M`.
  have hbad_flags :
      ∑ c ∈ Finset.univ.filter (fun c => ¬GoodFlags P c),
        ∑ xw : (Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet), ‖ψ3.ofLp (c, xw)‖ ^ 2 ≤
      ∑ j : Fin P.n,
        (1 - ((Finset.univ.filter fun a : P.Alphabet => H j a = false).card : ℝ) /
          (63 * (Fintype.card P.Alphabet : ℝ))) ^ tbincCopies P := by
    have hslice_norm : ∀ c : CopyReg P,
        ∑ xw : (Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet), ‖ψ3.ofLp (c, xw)‖ ^ 2 =
          ∑ xw : (Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet), ‖ψ2.ofLp (c, xw)‖ ^ 2 := by
      intro c
      have h1 : ∑ xw, ‖ψ3.ofLp (c, xw)‖ ^ 2 =
          ‖tbincCoreUnitary P (WithLp.toLp 2 fun xw => ψ2.ofLp (c, xw))‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun xw _ => ?_
        simp only [ψ3, idTensorRight_apply]
      rw [h1, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
    simp_rw [hslice_norm]
    have hrew_sel :
        ∑ c ∈ Finset.univ.filter (fun c => ¬GoodFlags P c),
          ∑ xw : (Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet), ‖ψ2.ofLp (c, xw)‖ ^ 2 =
        ∑ c ∈ Finset.univ.filter (fun c => ¬GoodFlags P c),
          ∑ xw : (Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet), ‖ψ1.ofLp (c, xw)‖ ^ 2 := by
      rw [← Finset.sum_product', ← Finset.sum_product']
      refine Finset.sum_nbij' (fun q => tbincSelectEquiv P q) (fun q => tbincSelectEquiv P q)
        ?_ ?_ ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        refine ⟨fun hg => hq.1 fun j => ?_, trivial⟩
        have := hg j
        rwa [tbincSelectEquiv_apply, firstZeroCopy_tbincSelectFun] at this
      · intro q hq
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        refine ⟨fun hg => hq.1 fun j => ?_, trivial⟩
        have := hg j
        rwa [tbincSelectEquiv_apply, firstZeroCopy_tbincSelectFun] at this
      · intro q _; exact tbincSelectFun_involutive P q
      · intro q _; exact tbincSelectFun_involutive P q
      · intro q _; simp [ψ2, reindexIsometry_apply]
    rw [hrew_sel]
    let φc := piProdState fun jr : Fin P.n × Fin (tbincCopies P) =>
      idTensorVU0 P.Alphabet (querySingleVec (G jr.1))
    have hanc_norm : ‖prodState (WithLp.toLp 2 (codeAmp P.code))
        (ket (0 : Fin P.n → P.Alphabet))‖ ^ 2 = 1 := by
      rw [norm_prodState, norm_codeAmp_vec, norm_ket, mul_one, one_pow]
    have hxw_sum : ∀ c : CopyReg P,
        ∑ xw : (Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet), ‖ψ1.ofLp (c, xw)‖ ^ 2 =
          ‖φc.ofLp c‖ ^ 2 := fun c => by
      have hterm : ∀ xw : (Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet),
          ‖ψ1.ofLp (c, xw)‖ ^ 2 =
            ‖φc.ofLp c‖ ^ 2 *
              ‖(prodState (WithLp.toLp 2 (codeAmp P.code))
                (ket (0 : Fin P.n → P.Alphabet))).ofLp xw‖ ^ 2 := fun xw => by
        rw [hψ1_eq, prodState_apply, norm_mul, mul_pow]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [← EuclideanSpace.norm_sq_eq, hanc_norm, mul_one]
    simp_rw [hxw_sum]
    have hunion :
        ∑ c ∈ Finset.univ.filter (fun c => ¬GoodFlags P c), ‖φc.ofLp c‖ ^ 2 ≤
          ∑ j : Fin P.n, ∑ c ∈ Finset.univ.filter (fun c : CopyReg P =>
              ∀ r : Fin (tbincCopies P), (c (j, r)).2 ≠ fun _ => false), ‖φc.ofLp c‖ ^ 2 := by
      rw [Finset.sum_filter]
      have hpoint : ∀ c : CopyReg P,
          (if ¬GoodFlags P c then ‖φc.ofLp c‖ ^ 2 else 0) ≤
            ∑ j : Fin P.n, if (∀ r : Fin (tbincCopies P), (c (j, r)).2 ≠ fun _ => false) then
              ‖φc.ofLp c‖ ^ 2 else 0 := fun c => by
        by_cases hg : GoodFlags P c
        · simp only [hg, not_true_eq_false, ↓reduceIte]
          exact Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
        · simp only [hg, not_false_eq_true, ↓reduceIte]
          rw [goodFlags_iff] at hg
          push Not at hg
          obtain ⟨j₀, hj₀⟩ := hg
          have hno : ∀ r : Fin (tbincCopies P), (c (j₀, r)).2 ≠ fun _ => false := by
            intro r hr
            exact hj₀ ((firstZeroCopy_isSome_iff P c j₀).mpr ⟨r, hr⟩)
          calc ‖φc.ofLp c‖ ^ 2
              = if (∀ r, (c (j₀, r)).2 ≠ fun _ => false) then ‖φc.ofLp c‖ ^ 2 else 0 := by
                simp [hno]
            _ ≤ ∑ j : Fin P.n, if (∀ r, (c (j, r)).2 ≠ fun _ => false) then
                  ‖φc.ofLp c‖ ^ 2 else 0 :=
                Finset.single_le_sum
                  (f := fun j : Fin P.n =>
                    if (∀ r, (c (j, r)).2 ≠ fun _ => false) then ‖φc.ofLp c‖ ^ 2 else 0)
                  (fun j _ => by split_ifs <;> positivity) (Finset.mem_univ j₀)
      calc ∑ c : CopyReg P, (if ¬GoodFlags P c then ‖φc.ofLp c‖ ^ 2 else 0)
          ≤ ∑ c : CopyReg P, ∑ j : Fin P.n,
              if (∀ r, (c (j, r)).2 ≠ fun _ => false) then ‖φc.ofLp c‖ ^ 2 else 0 :=
            Finset.sum_le_sum fun c _ => hpoint c
        _ = ∑ j : Fin P.n, ∑ c : CopyReg P,
              if (∀ r, (c (j, r)).2 ≠ fun _ => false) then ‖φc.ofLp c‖ ^ 2 else 0 :=
            Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun j _ => (Finset.sum_filter _ _).symm
    refine hunion.trans (Finset.sum_le_sum fun j _ => le_of_eq ?_)
    rw [Finset.sum_filter]
    have hfactor :
        ∑ c : CopyReg P,
          (if (∀ r : Fin (tbincCopies P), (c (j, r)).2 ≠ fun _ => false) then
            ‖φc.ofLp c‖ ^ 2 else 0) =
        ∑ c : CopyReg P, ∏ jr : Fin P.n × Fin (tbincCopies P),
          (if jr.1 = j ∧ (c jr).2 = fun _ => false then 0
           else ‖(idTensorVU0 P.Alphabet (querySingleVec (G jr.1))).ofLp (c jr)‖ ^ 2) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs with hno
      · simp only [φc, piProdState_ofLp, norm_prod, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun jr _ => ?_
        rcases jr with ⟨j', r⟩
        by_cases hj' : j' = j
        · subst hj'; simp [hno r]
        · simp [hj']
      · push Not at hno
        obtain ⟨r₀, hr₀⟩ := hno
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ (j, r₀)) (by simp [hr₀])
    rw [hfactor, ← Fintype.prod_sum
      (fun (jr : Fin P.n × Fin (tbincCopies P)) (ab : P.Alphabet × (Fin 6 → Bool)) =>
        if jr.1 = j ∧ ab.2 = fun _ => false then 0
        else ‖(idTensorVU0 P.Alphabet (querySingleVec (G jr.1))).ofLp ab‖ ^ 2)]
    have hcoord : ∀ jr : Fin P.n × Fin (tbincCopies P),
        (∑ ab : P.Alphabet × (Fin 6 → Bool),
          if jr.1 = j ∧ ab.2 = fun _ => false then 0
          else ‖(idTensorVU0 P.Alphabet (querySingleVec (G jr.1))).ofLp ab‖ ^ 2) =
        if jr.1 = j then
          1 - ((Finset.univ.filter fun a : P.Alphabet => H j a = false).card : ℝ) /
            (63 * (Fintype.card P.Alphabet : ℝ))
        else 1 := fun ⟨j', r⟩ => by
      have htot : ∑ ab : P.Alphabet × (Fin 6 → Bool),
          ‖(idTensorVU0 P.Alphabet (querySingleVec (G j'))).ofLp ab‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map, norm_querySingleVec, one_pow]
      by_cases hj' : j' = j
      · subst hj'
        simp only [↓reduceIte, true_and]
        have hsum_zero : ∑ a : P.Alphabet,
            ‖(idTensorVU0 P.Alphabet (querySingleVec (G j'))).ofLp (a, fun _ => false)‖ ^ 2 =
            ((Finset.univ.filter fun a : P.Alphabet => H j' a = false).card : ℝ) /
              (63 * (Fintype.card P.Alphabet : ℝ)) :=
          prob_zero_idTensorVU0_querySingleVec (G j')
        have hdecomp :
            (∑ ab : P.Alphabet × (Fin 6 → Bool),
              if ab.2 = fun _ => false then 0
              else ‖(idTensorVU0 P.Alphabet (querySingleVec (G j'))).ofLp ab‖ ^ 2) +
            ∑ a : P.Alphabet,
              ‖(idTensorVU0 P.Alphabet (querySingleVec (G j'))).ofLp (a, fun _ => false)‖ ^ 2 =
                1 := by
          rw [← htot, Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_erase_add (s := Finset.univ)
              (f := fun b : Fin 6 → Bool =>
                ‖(idTensorVU0 P.Alphabet (querySingleVec (G j'))).ofLp (a, b)‖ ^ 2)
              (Finset.mem_univ (fun _ : Fin 6 => false)),
            ← Finset.sum_erase_add (s := Finset.univ)
              (f := fun b : Fin 6 → Bool =>
                if b = fun _ => false then 0
                else ‖(idTensorVU0 P.Alphabet (querySingleVec (G j'))).ofLp (a, b)‖ ^ 2)
              (Finset.mem_univ (fun _ : Fin 6 => false))]
          simp only [↓reduceIte, add_zero]
          congr 1
        linarith
      · simp only [hj', false_and, ↓reduceIte, htot]
    simp_rw [hcoord]
    rw [Fintype.prod_prod_type, Finset.prod_eq_single j]
    · simp [Finset.prod_const]
    · intro j' _ hj'
      simp [hj']
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Part 2: Good-flags sum is bounded by `2 * epsOf H + 2 * delOf H`!
  have hgood_flags :
      ∑ c ∈ Finset.univ.filter (fun c => GoodFlags P c),
        ∑ xw ∈ Finset.univ.filter (fun xw : (Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet) =>
            ¬NullCodewordRel (P.code : Set (Fin P.n → P.Alphabet)) H xw.2),
          ‖ψ3.ofLp (c, xw)‖ ^ 2 ≤
      2 * (∑ q ∈ GOODᶜ, ‖qftSpace 2 (codeAmp P.code) q.1 * qftSpace 2 (oracleAmp H) q.2‖ ^ 2) +
      2 * (∑ z : Fin P.n → P.Alphabet,
        ‖∑ q ∈ GOODᶜ.filter (fun q => q.1 + q.2 = z),
          qftSpace 2 (codeAmp P.code) q.1 * qftSpace 2 (oracleAmp H) q.2‖ ^ 2) := by
    let ψ_yz : EuclideanSpace ℂ ((Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet)) :=
      tbincCoreUnitary P (prodState (WithLp.toLp 2 (codeAmp P.code)) (WithLp.toLp 2 (oracleAmp H)))
    let r0 : Fin (tbincCopies P) := ⟨0, by rw [tbincCopies_eq]; have := P.ht; omega⟩
    let coeff : CopyReg P → ℂ := fun c =>
      if ∀ j : Fin P.n, match firstZeroCopy P c j with
          | some r => (c (j, r)).1 = 0
          | none => False then
        (∏ j : Fin P.n,
          ((Real.sqrt (((Finset.univ.filter fun a : P.Alphabet => H j a = false).card : ℝ) /
            (63 * (Fintype.card P.Alphabet : ℝ))) : ℂ) *
            ∏ r ∈ Finset.univ.erase ((firstZeroCopy P c j).getD r0),
              (idTensorVU0 P.Alphabet (querySingleVec (G j))).ofLp (c (j, r))))
      else 0
    have hslice_eq : ∀ c : CopyReg P, GoodFlags P c →
        (WithLp.toLp 2 fun xw => ψ2.ofLp (c, xw)) =
          coeff c • prodState (WithLp.toLp 2 (codeAmp P.code)) (WithLp.toLp 2 (oracleAmp H)) := by
      intro c hg
      have hex : ∀ j : Fin P.n, ∃ r : Fin (tbincCopies P), firstZeroCopy P c j = some r :=
        fun j => Option.isSome_iff_exists.mp (hg j)
      choose rStar hrStar using hex
      ext ⟨x, w⟩
      simp only [ψ2, reindexIsometry_apply, tbincSelectEquiv_symm_apply, hψ1_eq,
        prodState_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      have hsel_w : (tbincSelectFun P (c, x, w)).2.2 = fun j => (c (j, rStar j)).1 := by
        funext j; simp [tbincSelectFun_snd_snd_apply, hrStar j]
      have hsel_x : (tbincSelectFun P (c, x, w)).2.1 = x := rfl
      rw [hsel_x, hsel_w, ket_apply]
      by_cases hzero : ∀ j : Fin P.n, (c (j, rStar j)).1 = 0
      · have hcond_c : ∀ j : Fin P.n, match firstZeroCopy P c j with
            | some r => (c (j, r)).1 = 0
            | none => False := fun j => by rw [hrStar j]; exact hzero j
        have hket1 : (fun j : Fin P.n => (c (j, rStar j)).1) = (0 : Fin P.n → P.Alphabet) :=
          funext hzero
        simp only [hket1, ↓reduceIte, mul_one, coeff, hcond_c, implies_true, piProdState_ofLp]
        rw [Fintype.prod_prod_type]
        have hprod_j :
            ∏ j : Fin P.n, ∏ r : Fin (tbincCopies P),
              (idTensorVU0 P.Alphabet (querySingleVec (G j))).ofLp
                ((tbincSelectFun P (c, x, w)).1 (j, r)) =
            (∏ j : Fin P.n,
              (Real.sqrt (((Finset.univ.filter fun a : P.Alphabet => H j a = false).card : ℝ) /
                (63 * (Fintype.card P.Alphabet : ℝ))) : ℂ) *
                ∏ r ∈ Finset.univ.erase ((firstZeroCopy P c j).getD r0),
                  (idTensorVU0 P.Alphabet (querySingleVec (G j))).ofLp (c (j, r))) *
            oracleAmp H w := by
          rw [oracleAmp_apply]
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (rStar j))]
          have hget : (firstZeroCopy P c j).getD r0 = rStar j := by rw [hrStar j]; rfl
          rw [hget]
          have hhead : (tbincSelectFun P (c, x, w)).1 (j, rStar j) = (w j, fun _ => false) := by
            simp only [tbincSelectFun_fst_apply, hrStar j, ↓reduceIte]
            exact Prod.ext rfl (firstZeroCopy_flag_eq_zero P c j (hrStar j))
          have htail : ∀ r ∈ Finset.univ.erase (rStar j),
              (tbincSelectFun P (c, x, w)).1 (j, r) = c (j, r) := fun r hr => by
            have hne : r ≠ rStar j := (Finset.mem_erase.mp hr).1
            simp only [tbincSelectFun_fst_apply, hrStar j, Option.some.injEq, hne.symm, ↓reduceIte]
          rw [hhead, idTensorVU0_querySingleVec_eq_oracleSingleAmp (G j) (w j)]
          have hprod_eq := Finset.prod_congr rfl fun r hr => congrArg
            (fun ab => (idTensorVU0 P.Alphabet (querySingleVec (G j))).ofLp ab) (htail r hr)
          have hcard_eq :
              (Finset.univ.filter fun a : P.Alphabet => and6 (G j a) = false).card =
                (Finset.univ.filter fun a : P.Alphabet => H j a = false).card :=
            congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)
          rw [hprod_eq, hcard_eq]
          change ((Real.sqrt (((Finset.univ.filter fun a : P.Alphabet => H j a = false).card : ℝ) /
              (63 * (Fintype.card P.Alphabet : ℝ))) : ℂ) * oracleSingleAmp (H j) (w j)) * _ = _
          ring
        rw [hprod_j]; ring
      · have hnot_c : ¬∀ j : Fin P.n, match firstZeroCopy P c j with
            | some r => (c (j, r)).1 = 0
            | none => False := fun h => hzero fun j => by simpa [hrStar j] using h j
        have hket0 : (fun j : Fin P.n => (c (j, rStar j)).1) ≠ (0 : Fin P.n → P.Alphabet) :=
          fun h => hzero fun j => congrFun h j
        simp [hket0, coeff, hnot_c]
    have hψ3_good : ∀ c : CopyReg P, GoodFlags P c →
        ∀ xw : (Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet),
          ψ3.ofLp (c, xw) = coeff c * ψ_yz.ofLp xw := fun c hg xw => by
      rw [show ψ3.ofLp (c, xw) =
          (tbincCoreUnitary P (WithLp.toLp 2 fun xw' => ψ2.ofLp (c, xw'))).ofLp xw from
        idTensorRight_apply _ _ _ _, hslice_eq c hg, map_smul]
      rfl
    by_cases hemp : ∃ j : Fin P.n, ∀ a : P.Alphabet, H j a = true
    · obtain ⟨j₀, hj₀⟩ := hemp
      have hcoeff0 : ∀ c : CopyReg P, GoodFlags P c → coeff c = 0 := fun c _ => by
        dsimp only [coeff]
        split_ifs
        · refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
          have hfilt0 : (Finset.univ.filter fun a : P.Alphabet => H j₀ a = false) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro a _; simp [hj₀ a]
          simp [hfilt0]
        · rfl
      have hzero_sum :
          ∑ c ∈ Finset.univ.filter (fun c => GoodFlags P c),
            ∑ xw ∈ Finset.univ.filter (fun xw : (Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet) =>
                ¬NullCodewordRel (P.code : Set (Fin P.n → P.Alphabet)) H xw.2),
              ‖ψ3.ofLp (c, xw)‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun c hc => Finset.sum_eq_zero fun xw _ => ?_
        rw [hψ3_good c (Finset.mem_filter.mp hc).2 xw, hcoeff0 c (Finset.mem_filter.mp hc).2,
          zero_mul, norm_zero, zero_pow (by norm_num)]
      rw [hzero_sum]
      exact add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    · have hne_all : ∀ j : Fin P.n,
          (Finset.univ.filter fun a : P.Alphabet => H j a = false).Nonempty := by
        intro j
        by_contra h0
        rw [Finset.not_nonempty_iff_eq_empty] at h0
        apply hemp
        refine ⟨j, fun a => ?_⟩
        have hnot : a ∉ Finset.univ.filter (fun a : P.Alphabet => H j a = false) :=
          h0 ▸ Finset.notMem_empty a
        exact Bool.eq_true_of_not_eq_false (by simpa using hnot)
      have horacle_norm : ‖WithLp.toLp 2 (oracleAmp H)‖ = 1 := by
        have hsq : ‖WithLp.toLp 2 (oracleAmp H)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hterm : ∀ e : Fin P.n → P.Alphabet, ‖oracleAmp H e‖ ^ 2 =
              ∏ j : Fin P.n, ‖oracleSingleAmp (H j) (e j)‖ ^ 2 := fun e => by
            rw [oracleAmp_apply, norm_prod, ← Finset.prod_pow]
          have hsum_eq :
              ∑ e : Fin P.n → P.Alphabet, ‖(WithLp.toLp 2 (oracleAmp H)) e‖ ^ 2 =
                ∑ e : Fin P.n → P.Alphabet, ∏ j : Fin P.n, ‖oracleSingleAmp (H j) (e j)‖ ^ 2 :=
            Finset.sum_congr rfl fun e _ => hterm e
          rw [hsum_eq]
          rw [← Fintype.prod_sum
            (fun (j : Fin P.n) (a : P.Alphabet) => ‖oracleSingleAmp (H j) a‖ ^ 2)]
          refine Finset.prod_eq_one fun j _ => ?_
          set T := Finset.univ.filter fun a : P.Alphabet => H j a = false
          have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (hne_all j))
          have hsum : ∑ a : P.Alphabet, ‖oracleSingleAmp (H j) a‖ ^ 2 =
              ∑ _a ∈ T, (T.card : ℝ)⁻¹ := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [oracleSingleAmp_apply]
            split_ifs
            · rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hTpos.le]
            · simp
          rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hTpos.ne']
        rcases sq_eq_one_iff.mp hsq with h1 | h1
        · exact h1
        · linarith [norm_nonneg (WithLp.toLp 2 (oracleAmp H))]
      have hψyz_norm : ‖ψ_yz‖ ^ 2 = 1 := by
        dsimp only [ψ_yz]
        rw [LinearIsometryEquiv.norm_map, norm_prodState, norm_codeAmp_vec, horacle_norm, mul_one,
          one_pow]
      have hcoeff_sum_le :
          ∑ c ∈ Finset.univ.filter (fun c => GoodFlags P c), ‖coeff c‖ ^ 2 ≤ 1 := by
        have hle_tot :
            ∑ c ∈ Finset.univ.filter (fun c => GoodFlags P c), ‖coeff c‖ ^ 2 ≤ ‖ψ3‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
          calc ∑ c ∈ Finset.univ.filter (fun c => GoodFlags P c), ‖coeff c‖ ^ 2
              = ∑ c ∈ Finset.univ.filter (fun c => GoodFlags P c),
                  ∑ xw : (Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet),
                    ‖ψ3.ofLp (c, xw)‖ ^ 2 := by
                refine Finset.sum_congr rfl fun c hc => ?_
                simp_rw [hψ3_good c (Finset.mem_filter.mp hc).2, norm_mul, mul_pow,
                  ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, hψyz_norm, mul_one]
            _ ≤ ∑ c : CopyReg P, ∑ xw, ‖ψ3.ofLp (c, xw)‖ ^ 2 :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hψ3_norm : ‖ψ3‖ ^ 2 = 1 := by
          rw [← hψ3, LinearIsometryEquiv.norm_map]
          dsimp only [ψ0]
          rw [tbincBlockInputState_eq, norm_prodState,
            norm_piProdState _ (fun _ => norm_querySingleVec _), one_mul,
            norm_prodState, norm_codeAmp_vec, norm_ket, mul_one, one_pow]
        linarith
      let F_dec : (Fin P.n → P.Alphabet) → (Fin P.n → P.Alphabet) :=
        fun z => (dualDecode P (1 / 64) z).getD 0
      have hGOOD_dec : ∀ q ∈ GOOD, F_dec (q.1 + q.2) = q.1 := fun q hq => by
        simp only [GOOD, Finset.mem_filter] at hq
        obtain ⟨hx, he⟩ := hq.2
        dsimp only [F_dec]
        rw [dualDecode_eq_of_mem_goodErrors P (by norm_num) (by norm_num) hx he]
        rfl
      have hyz := yz_main_technical_lemma (p := 2) (codeAmp P.code) (oracleAmp H) F_dec GOOD
        hGOOD_dec (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) le_rfl le_rfl
      let target : EuclideanSpace ℂ ((Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet)) :=
        WithLp.toLp 2 fun q =>
          if q.1 = 0 then (Real.sqrt (Fintype.card (Fin P.n → P.Alphabet)) : ℂ) *
            (codeAmp P.code q.2 * oracleAmp H q.2)
          else 0
      have htarget0 : ∀ xw : (Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet),
          ¬NullCodewordRel (P.code : Set (Fin P.n → P.Alphabet)) H xw.2 → target.ofLp xw = 0 := by
        intro ⟨u, z⟩ hnot
        simp only [target]
        split_ifs
        · by_cases hzC : z ∈ P.code
          · have hex : ∃ i : Fin P.n, H i (z i) ≠ false := by
              by_contra hall; push Not at hall; exact hnot ⟨hzC, hall⟩
            obtain ⟨i, hi⟩ := hex
            have hamp0 : oracleAmp H z = 0 := by
              rw [oracleAmp_apply]
              exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [oracleSingleAmp_apply, hi])
            simp [hamp0]
          · simp [codeAmp_of_not_mem hzC]
        · rfl
      have hfail_yz :
          ∑ xw ∈ Finset.univ.filter (fun xw : (Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet) =>
              ¬NullCodewordRel (P.code : Set (Fin P.n → P.Alphabet)) H xw.2),
            ‖ψ_yz.ofLp xw‖ ^ 2 ≤
          2 * (∑ q ∈ GOODᶜ,
            ‖qftSpace 2 (codeAmp P.code) q.1 * qftSpace 2 (oracleAmp H) q.2‖ ^ 2) +
          2 * (∑ z : Fin P.n → P.Alphabet,
            ‖∑ q ∈ GOODᶜ.filter (fun q => q.1 + q.2 = z),
              qftSpace 2 (codeAmp P.code) q.1 * qftSpace 2 (oracleAmp H) q.2‖ ^ 2) := by
        have hle_norm :
            ∑ xw ∈ Finset.univ.filter (fun xw : (Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet) =>
                ¬NullCodewordRel (P.code : Set (Fin P.n → P.Alphabet)) H xw.2),
              ‖ψ_yz.ofLp xw‖ ^ 2 ≤ ‖ψ_yz - target‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ xw ∈ Finset.univ.filter _, ‖ψ_yz.ofLp xw‖ ^ 2
              = ∑ xw ∈ Finset.univ.filter _, ‖(ψ_yz - target).ofLp xw‖ ^ 2 :=
                Finset.sum_congr rfl fun xw hxw => by
                  rw [WithLp.ofLp_sub, Pi.sub_apply, htarget0 xw (Finset.mem_filter.mp hxw).2,
                    sub_zero]
            _ ≤ ∑ xw, ‖(ψ_yz - target).ofLp xw‖ ^ 2 :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        have hsq_le : ‖ψ_yz - target‖ ^ 2 ≤
            2 * (∑ q ∈ GOODᶜ,
              ‖qftSpace 2 (codeAmp P.code) q.1 * qftSpace 2 (oracleAmp H) q.2‖ ^ 2) +
            2 * (∑ z : Fin P.n → P.Alphabet,
              ‖∑ q ∈ GOODᶜ.filter (fun q => q.1 + q.2 = z),
                qftSpace 2 (codeAmp P.code) q.1 * qftSpace 2 (oracleAmp H) q.2‖ ^ 2) := by
          set E₁ := ∑ q ∈ GOODᶜ,
            ‖qftSpace 2 (codeAmp P.code) q.1 * qftSpace 2 (oracleAmp H) q.2‖ ^ 2
          set E₂ := ∑ z : Fin P.n → P.Alphabet,
            ‖∑ q ∈ GOODᶜ.filter (fun q => q.1 + q.2 = z),
              qftSpace 2 (codeAmp P.code) q.1 * qftSpace 2 (oracleAmp H) q.2‖ ^ 2
          have hE1 : 0 ≤ E₁ := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hE2 : 0 ≤ E₂ := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have h1 : ‖ψ_yz - target‖ ≤ Real.sqrt E₁ + Real.sqrt E₂ := hyz
          have h2 : ‖ψ_yz - target‖ ^ 2 ≤ (Real.sqrt E₁ + Real.sqrt E₂) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
          have h3 : (Real.sqrt E₁ + Real.sqrt E₂) ^ 2 ≤ 2 * E₁ + 2 * E₂ := by
            have hdiff : 0 ≤ (Real.sqrt E₁ - Real.sqrt E₂) ^ 2 := sq_nonneg _
            nlinarith [Real.sq_sqrt hE1, Real.sq_sqrt hE2]
          linarith
        exact hle_norm.trans hsq_le
      have hfactor_good :
          ∑ c ∈ Finset.univ.filter (fun c => GoodFlags P c),
            ∑ xw ∈ Finset.univ.filter (fun xw : (Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet) =>
                ¬NullCodewordRel (P.code : Set (Fin P.n → P.Alphabet)) H xw.2),
              ‖ψ3.ofLp (c, xw)‖ ^ 2 =
          (∑ c ∈ Finset.univ.filter (fun c => GoodFlags P c), ‖coeff c‖ ^ 2) *
            ∑ xw ∈ Finset.univ.filter (fun xw : (Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet) =>
                ¬NullCodewordRel (P.code : Set (Fin P.n → P.Alphabet)) H xw.2),
              ‖ψ_yz.ofLp xw‖ ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c hc => ?_
        simp_rw [hψ3_good c (Finset.mem_filter.mp hc).2, norm_mul, mul_pow, ← Finset.mul_sum]
      rw [hfactor_good]
      have hnn_fail : 0 ≤ ∑ xw ∈ Finset.univ.filter
          (fun xw : (Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet) =>
            ¬NullCodewordRel (P.code : Set (Fin P.n → P.Alphabet)) H xw.2),
          ‖ψ_yz.ofLp xw‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc (∑ c ∈ Finset.univ.filter (fun c => GoodFlags P c), ‖coeff c‖ ^ 2) *
            ∑ xw ∈ Finset.univ.filter _, ‖ψ_yz.ofLp xw‖ ^ 2
          ≤ 1 * ∑ xw ∈ Finset.univ.filter _, ‖ψ_yz.ofLp xw‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hcoeff_sum_le hnn_fail
        _ = ∑ xw ∈ Finset.univ.filter _, ‖ψ_yz.ofLp xw‖ ^ 2 := one_mul _
        _ ≤ _ := hfail_yz
  linarith

/-- Chebyshev bound on the single-coordinate bad-flag probability under a uniform 6-bit oracle:
`𝔼_g [(1 - |T(g)| / (63 * |Σ|)) ^ M] ≤ 1 / |Σ| + exp (-M / 128)`. -/
private theorem expect_bad_flag_single_le {Alpha : Type*} [Fintype Alpha] [Nonempty Alpha]
    [DecidableEq Alpha] (M : ℕ) :
    𝔼 g : Alpha → (Fin 6 → Bool),
      (1 - ((Finset.univ.filter fun a : Alpha => and6 (g a) = false).card : ℝ) /
        (63 * (Fintype.card Alpha : ℝ))) ^ M ≤
      (Fintype.card Alpha : ℝ)⁻¹ + Real.exp (-(M : ℝ) / 128) := by
  classical
  set S : ℝ := (Fintype.card Alpha : ℝ)
  have hS_pos : 0 < S := Nat.cast_pos.mpr Fintype.card_pos
  let ind : (Fin 6 → Bool) → ℝ := fun b => if and6 b = false then 1 else 0
  let X : (Alpha → (Fin 6 → Bool)) → ℝ := fun g => ∑ a : Alpha, ind (g a)
  have hX_eq : ∀ g : Alpha → (Fin 6 → Bool),
      ((Finset.univ.filter fun a : Alpha => and6 (g a) = false).card : ℝ) = X g := fun g => by
    simp only [X, ind, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
  -- Exact single-bit expectation `𝔼_b [ind b] = 63 / 64` and variance `63 / 4096`.
  have hmean_b : 𝔼 b : Fin 6 → Bool, ind b = 63 / 64 := by
    have hmap := congrArg ENNReal.toReal (congrArg (fun P => P false) map_and6_uniform)
    rw [PMF.map_apply, tsum_fintype, pBiasedBit_false (by norm_num) (by norm_num)] at hmap
    rw [Fintype.expect_eq_sum_div_card]
    have hcard6 : (Fintype.card (Fin 6 → Bool) : ℝ) = 64 := by norm_num
    rw [hcard6]
    have hsum_eq : (∑ b : Fin 6 → Bool, ind b) / 64 =
        (∑ b : Fin 6 → Bool, if false = and6 b then
          PMF.uniformOfFintype (Fin 6 → Bool) b else 0).toReal := by
      rw [ENNReal.toReal_sum (fun b _ => by
        split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [ind, Cslib.Probability.PMF.uniformOfFintype_apply, eq_comm (a := false)]
      split_ifs
      · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard6, one_div]
      · simp
    have hmap' : (∑ b : Fin 6 → Bool, if false = and6 b then
        PMF.uniformOfFintype (Fin 6 → Bool) b else 0).toReal = 1 - 1 / 64 := by
      rw [← hmap]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : false = and6 b <;> simp only [hb, ↓reduceIte]
    rw [hsum_eq, hmap']
    norm_num
  have hvar_b : 𝔼 b : Fin 6 → Bool, (ind b - 63 / 64) ^ 2 = 63 / 4096 := by
    have hsq : ∀ b : Fin 6 → Bool, (ind b - 63 / 64) ^ 2 =
        (1 - 2 * (63 / 64)) * ind b + (63 / 64) ^ 2 := fun b => by
      dsimp only [ind]; split_ifs <;> ring
    simp_rw [hsq]
    rw [Finset.expect_add_distrib, ← Finset.mul_expect, Finset.expect_const Finset.univ_nonempty,
      hmean_b]
    ring
  -- Cross-term expectation vanishes for `a₁ ≠ a₂` by independence!
  have hcross : ∀ a₁ a₂ : Alpha,
      𝔼 g : Alpha → (Fin 6 → Bool), (ind (g a₁) - 63 / 64) * (ind (g a₂) - 63 / 64) =
        if a₁ = a₂ then 63 / 4096 else 0 := by
    intro a₁ a₂
    by_cases h : a₁ = a₂
    · subst h
      simp only [↓reduceIte, ← sq]
      have heval := Cslib.Probability.PMF.pi_map_eval
        (fun _ : Alpha => PMF.uniformOfFintype (Fin 6 → Bool)) a₁
      have h1 := Cslib.Probability.PMF.sum_map_mul
        (PMF.uniformOfFintype (Alpha → (Fin 6 → Bool))) (fun g => g a₁)
        (fun b => (ind b - 63 / 64) ^ 2)
      rw [uniformOfFintype_pi, heval] at h1
      have hL : 𝔼 g : Alpha → (Fin 6 → Bool), (ind (g a₁) - 63 / 64) ^ 2 =
          ∑ g : Alpha → (Fin 6 → Bool),
            (PMF.uniformOfFintype (Alpha → (Fin 6 → Bool)) g).toReal *
              (ind (g a₁) - 63 / 64) ^ 2 := by
        rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => by
          simp [Cslib.Probability.PMF.uniformOfFintype_apply]
      have hR : 𝔼 b : Fin 6 → Bool, (ind b - 63 / 64) ^ 2 =
          ∑ b : Fin 6 → Bool,
            (PMF.uniformOfFintype (Fin 6 → Bool) b).toReal * (ind b - 63 / 64) ^ 2 := by
        rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by
          simp [Cslib.Probability.PMF.uniformOfFintype_apply]
      rw [hL, ← uniformOfFintype_pi] at *
      rw [← h1, ← hR, hvar_b]
    · simp only [h, ↓reduceIte]
      let eSplit : (Alpha → (Fin 6 → Bool)) ≃
          ((Fin 6 → Bool) × (Fin 6 → Bool)) ×
            ({a : Alpha // a ≠ a₁ ∧ a ≠ a₂} → (Fin 6 → Bool)) :=
        { toFun := fun g => ((g a₁, g a₂), fun a => g a.1)
          invFun := fun t a =>
            if ha1 : a = a₁ then t.1.1
            else if ha2 : a = a₂ then t.1.2
            else t.2 ⟨a, ha1, ha2⟩
          left_inv := fun g => funext fun a => by
            dsimp only; split_ifs with ha1 ha2
            · rw [ha1]
            · rw [ha2]
            · rfl
          right_inv := fun t => Prod.ext
            (Prod.ext (by simp) (by simp [Ne.symm h]))
            (funext fun a => by simp [a.2.1, a.2.2]) }
      rw [Fintype.expect_eq_sum_div_card]
      have hsum0 : ∑ g : Alpha → (Fin 6 → Bool),
          (ind (g a₁) - 63 / 64) * (ind (g a₂) - 63 / 64) = 0 := by
        rw [← Fintype.sum_equiv eSplit.symm
          (fun t => (ind (t.1.1) - 63 / 64) * (ind (t.1.2) - 63 / 64))
          (fun g => (ind (g a₁) - 63 / 64) * (ind (g a₂) - 63 / 64))
          (fun t => by simp [eSplit, Ne.symm h])]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        have hzero_b : ∑ b : Fin 6 → Bool, (ind b - 63 / 64) = 0 := by
          have := hmean_b
          rw [Fintype.expect_eq_sum_div_card] at this
          have hcard6 : (Fintype.card (Fin 6 → Bool) : ℝ) = 64 := by norm_num
          rw [hcard6] at this
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard6]
          linarith
        refine Finset.sum_eq_zero fun b₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun _ _ => ?_
        dsimp only
        rw [← Finset.mul_sum, hzero_b, mul_zero]
      rw [hsum0, zero_div]
  -- Variance identity `𝔼 [(X g - (63 / 64) * S) ^ 2] = S * (63 / 4096)`.
  have hvar_X : 𝔼 g : Alpha → (Fin 6 → Bool), (X g - 63 / 64 * S) ^ 2 = S * (63 / 4096) := by
    have hdiff : ∀ g : Alpha → (Fin 6 → Bool),
        X g - 63 / 64 * S = ∑ a : Alpha, (ind (g a) - 63 / 64) := fun g => by
      simp only [X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, S]
      ring
    simp_rw [hdiff, sq, Finset.sum_mul_sum]
    rw [Finset.expect_sum_comm]
    have hinner : ∀ a₁ : Alpha,
        𝔼 g : Alpha → (Fin 6 → Bool),
          ∑ a₂ : Alpha, (ind (g a₁) - 63 / 64) * (ind (g a₂) - 63 / 64) = 63 / 4096 := fun a₁ => by
      rw [Finset.expect_sum_comm]
      simp_rw [hcross a₁]
      simp
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, S]
  -- Pointwise bound: `(1 - X g / (63 * S)) ^ M ≤ (X g - 63/64 * S)^2 / ((63/128 * S)^2) +
  -- exp(...)`.
  have hpt : ∀ g : Alpha → (Fin 6 → Bool),
      (1 - X g / (63 * S)) ^ M ≤
        (X g - 63 / 64 * S) ^ 2 / ((63 / 128 * S) ^ 2) + Real.exp (-(M : ℝ) / 128) := by
    intro g
    have hX_nn : 0 ≤ X g := Finset.sum_nonneg fun a _ => by
      dsimp only [ind]; split_ifs <;> norm_num
    have hX_le : X g ≤ S := by
      calc X g ≤ ∑ _a : Alpha, (1 : ℝ) := Finset.sum_le_sum fun a _ => by
            dsimp only [ind]; split_ifs <;> norm_num
        _ = S := by simp [S]
    have hbase_nn : 0 ≤ 1 - X g / (63 * S) := by
      have : X g / (63 * S) ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
      linarith
    have hbase_le1 : 1 - X g / (63 * S) ≤ 1 := by
      have : 0 ≤ X g / (63 * S) := by positivity
      linarith
    by_cases hgood : 63 / 128 * S ≤ X g
    · have hbase_le : 1 - X g / (63 * S) ≤ Real.exp (-(1 : ℝ) / 128) := by
        have h1 : 1 / 128 ≤ X g / (63 * S) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        have h2 : 1 - 1 / 128 ≤ Real.exp (-(1 : ℝ) / 128) := by
          have := Real.add_one_le_exp (-(1 : ℝ) / 128)
          linarith
        linarith
      have hpow : (1 - X g / (63 * S)) ^ M ≤ Real.exp (-(M : ℝ) / 128) := by
        calc (1 - X g / (63 * S)) ^ M ≤ (Real.exp (-(1 : ℝ) / 128)) ^ M :=
              pow_le_pow_left₀ hbase_nn hbase_le M
          _ = Real.exp ((M : ℝ) * (-(1 : ℝ) / 128)) := (Real.exp_nat_mul _ M).symm
          _ = Real.exp (-(M : ℝ) / 128) := by ring_nf
      have hsq_nn : 0 ≤ (X g - 63 / 64 * S) ^ 2 / ((63 / 128 * S) ^ 2) := by positivity
      linarith
    · push Not at hgood
      have hpow_le1 : (1 - X g / (63 * S)) ^ M ≤ 1 := pow_le_one₀ hbase_nn hbase_le1
      have hcheb : 1 ≤ (X g - 63 / 64 * S) ^ 2 / ((63 / 128 * S) ^ 2) := by
        rw [one_le_div (by positivity)]
        have hgap : 63 / 128 * S ≤ 63 / 64 * S - X g := by linarith
        nlinarith
      linarith [Real.exp_pos (-(M : ℝ) / 128)]
  -- Take expectation of `hpt`!
  calc 𝔼 g : Alpha → (Fin 6 → Bool),
        (1 - ((Finset.univ.filter fun a => and6 (g a) = false).card : ℝ) / (63 * S)) ^ M
      = 𝔼 g : Alpha → (Fin 6 → Bool), (1 - X g / (63 * S)) ^ M := by simp_rw [hX_eq]
    _ ≤ 𝔼 g : Alpha → (Fin 6 → Bool),
          ((X g - 63 / 64 * S) ^ 2 / ((63 / 128 * S) ^ 2) + Real.exp (-(M : ℝ) / 128)) :=
        Finset.expect_le_expect fun g _ => hpt g
    _ = (𝔼 g : Alpha → (Fin 6 → Bool), (X g - 63 / 64 * S) ^ 2) / ((63 / 128 * S) ^ 2) +
          Real.exp (-(M : ℝ) / 128) := by
        rw [Finset.expect_add_distrib, Finset.expect_div, Finset.expect_const Finset.univ_nonempty]
    _ = (S * (63 / 4096)) / ((63 / 128 * S) ^ 2) + Real.exp (-(M : ℝ) / 128) := by rw [hvar_X]
    _ ≤ S⁻¹ + Real.exp (-(M : ℝ) / 128) := by
        have hsimp : (S * (63 / 4096)) / ((63 / 128 * S) ^ 2) = 4 / (63 * S) := by
          field_simp; ring
        rw [hsimp]
        have : 4 / (63 * S) ≤ S⁻¹ := by
          rw [div_le_iff₀ (by positivity), inv_mul_eq_div, mul_div_cancel_right₀ _ hS_pos.ne']
          norm_num
        linarith

/-- **Lemma `lem: quantum easiness of TBNC`** (`main.tex:929-931`): for every `P : CodeParams` with
`P.t ≥ 2000`, Algorithm 3 (`tbincQSMPProtocol P`) solves `TotalBiNCRel P` in the worst case with
success probability at least `1 - 1 / 3` using at most `49000 * P.n ^ 9` (`poly(P.n)`) qubits. -/
theorem lem_quantum_easiness_tbinc (P : CodeParams) (ht : 2000 ≤ P.t) :
    (tbincQSMPProtocol P).cost ≤ 49000 * P.n ^ 9 ∧
      ∀ hA hB, 1 - (1 / 3 : ℝ) ≤ (tbincQSMPProtocol P).successProb (TotalBiNCRel P) hA hB := by
  classical
  refine ⟨tbincQSMPProtocol_cost_le P, fun hA hB => ?_⟩
  -- Bound `1 - successProb ≤ t * 𝔼_{G ~ uniform} [tbincBlockFailProb P G]`.
  have h1 := tbinc_fail_le_sum_expect_block P hA hB
  have h2 : ∀ i : Fin (tbincInstances P),
      (𝔼 k : HashKey P,
        tbincBlockFailProb P (xorOracle (combine6Oracles (hA i) (hB i)) (hashEval P k))) =
      𝔼 G : Fin P.n → P.Alphabet → (Fin 6 → Bool), tbincBlockFailProb P G :=
    fun i => expect_tbincBlockFailProb_eq_uniform P (by omega) _
  simp_rw [h2] at h1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  -- Bound `𝔼_G [tbincBlockFailProb P G]` via `tbincBlockFailProb_le`, Chebyshev, and `claim_6_4`!
  have havg_block :
      𝔼 G : Fin P.n → P.Alphabet → (Fin 6 → Bool), tbincBlockFailProb P G ≤
        (P.n : ℝ) * ((Fintype.card P.Alphabet : ℝ)⁻¹ + Real.exp (-(tbincCopies P : ℝ) / 128)) +
          4 * Real.exp (-(P.n : ℝ) / 2700) := by
    have hle := Finset.expect_le_expect (s := Finset.univ)
      (f := fun G : Fin P.n → P.Alphabet → (Fin 6 → Bool) => tbincBlockFailProb P G)
      (fun G _ => tbincBlockFailProb_le P G)
    rw [Finset.expect_add_distrib, Finset.expect_add_distrib, Finset.expect_sum_comm,
      ← Finset.mul_expect, ← Finset.mul_expect] at hle
    have hflag_j : ∀ j : Fin P.n,
        𝔼 G : Fin P.n → P.Alphabet → (Fin 6 → Bool),
          (1 - ((Finset.univ.filter fun a : P.Alphabet => and6Oracle G j a = false).card : ℝ) /
            (63 * (Fintype.card P.Alphabet : ℝ))) ^ tbincCopies P ≤
          (Fintype.card P.Alphabet : ℝ)⁻¹ + Real.exp (-(tbincCopies P : ℝ) / 128) := fun j => by
      have heval := Cslib.Probability.PMF.pi_map_eval
        (fun _ : Fin P.n => PMF.uniformOfFintype (P.Alphabet → (Fin 6 → Bool))) j
      have hsm := Cslib.Probability.PMF.sum_map_mul
        (PMF.uniformOfFintype (Fin P.n → P.Alphabet → (Fin 6 → Bool))) (fun G => G j)
        (fun g => (1 - ((Finset.univ.filter fun a : P.Alphabet => and6 (g a) = false).card : ℝ) /
          (63 * (Fintype.card P.Alphabet : ℝ))) ^ tbincCopies P)
      rw [uniformOfFintype_pi, heval] at hsm
      have hL : (𝔼 G : Fin P.n → P.Alphabet → (Fin 6 → Bool),
          (1 - ((Finset.univ.filter fun a : P.Alphabet => and6Oracle G j a = false).card : ℝ) /
            (63 * (Fintype.card P.Alphabet : ℝ))) ^ tbincCopies P) =
          ∑ G : Fin P.n → P.Alphabet → (Fin 6 → Bool),
            (PMF.uniformOfFintype (Fin P.n → P.Alphabet → (Fin 6 → Bool)) G).toReal *
              (1 - ((Finset.univ.filter fun a : P.Alphabet => and6 (G j a) = false).card : ℝ) /
                (63 * (Fintype.card P.Alphabet : ℝ))) ^ tbincCopies P := by
        rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun G _ => ?_
        simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
          ENNReal.toReal_natCast]
        rfl
      have hR : (𝔼 g : P.Alphabet → (Fin 6 → Bool),
          (1 - ((Finset.univ.filter fun a : P.Alphabet => and6 (g a) = false).card : ℝ) /
            (63 * (Fintype.card P.Alphabet : ℝ))) ^ tbincCopies P) =
          ∑ g : P.Alphabet → (Fin 6 → Bool),
            (PMF.uniformOfFintype (P.Alphabet → (Fin 6 → Bool)) g).toReal *
              (1 - ((Finset.univ.filter fun a : P.Alphabet => and6 (g a) = false).card : ℝ) /
                (63 * (Fintype.card P.Alphabet : ℝ))) ^ tbincCopies P := by
        rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => by
          simp [Cslib.Probability.PMF.uniformOfFintype_apply]
      rw [hL, ← uniformOfFintype_pi] at *
      rw [← hsm, ← hR]
      exact expect_bad_flag_single_le (tbincCopies P)
    obtain ⟨h64_1, h64_2⟩ :=
      claim_6_4_expected_bounds P (p := 1 / 64) (by norm_num) (by norm_num)
    have hpush : ∀ F : (Fin P.n → P.Alphabet → Bool) → ℝ,
        (𝔼 G : Fin P.n → P.Alphabet → (Fin 6 → Bool), F (and6Oracle G)) =
          ∑ H : Fin P.n → P.Alphabet → Bool,
            (pBiasedOracle P.n P.Alphabet (1 / 64) (by norm_num) H).toReal * F H := fun F => by
      rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum]
      have h1 : ∑ G : Fin P.n → P.Alphabet → (Fin 6 → Bool),
          (Fintype.card (Fin P.n → P.Alphabet → (Fin 6 → Bool)) : ℝ)⁻¹ * F (and6Oracle G) =
          ∑ G : Fin P.n → P.Alphabet → (Fin 6 → Bool),
            (PMF.uniformOfFintype (Fin P.n → P.Alphabet → (Fin 6 → Bool)) G).toReal *
              F (and6Oracle G) :=
        Finset.sum_congr rfl fun G _ => by simp [Cslib.Probability.PMF.uniformOfFintype_apply]
      rw [h1, ← Cslib.Probability.PMF.sum_map_mul, map_and6Oracle_uniform]
    rw [← hpush] at h64_1 h64_2
    have hsum_flags :
        ∑ j : Fin P.n,
          𝔼 G : Fin P.n → P.Alphabet → (Fin 6 → Bool),
            (1 - ((Finset.univ.filter fun a : P.Alphabet => and6Oracle G j a = false).card : ℝ) /
              (63 * (Fintype.card P.Alphabet : ℝ))) ^ tbincCopies P ≤
        (P.n : ℝ) * ((Fintype.card P.Alphabet : ℝ)⁻¹ + Real.exp (-(tbincCopies P : ℝ) / 128)) := by
      calc ∑ j : Fin P.n, _
          ≤ ∑ _j : Fin P.n,
              ((Fintype.card P.Alphabet : ℝ)⁻¹ + Real.exp (-(tbincCopies P : ℝ) / 128)) :=
            Finset.sum_le_sum fun j _ => hflag_j j
        _ = (P.n : ℝ) * ((Fintype.card P.Alphabet : ℝ)⁻¹ +
              Real.exp (-(tbincCopies P : ℝ) / 128)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  -- Numeric verification for `P.t ≥ 2000`: total failure probability `≤ 3 / 100 < 1 / 3`!
  have ht_pos : (0 : ℝ) < (P.t : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_R : (2000 : ℝ) ≤ (P.t : ℝ) := Nat.cast_le.mpr ht
  have hn_le_2t : (P.n : ℝ) ≤ (2 : ℝ) ^ P.t := by
    have : P.n ≤ 2 ^ P.t := Nat.sub_le _ _
    exact_mod_cast this
  have hn_ge_10_50 : (10 : ℝ) ^ 50 ≤ (P.n : ℝ) := by
    have h2 : (10 : ℝ) ^ 50 + 1 ≤ (2 : ℝ) ^ (200 : ℕ) := by norm_num
    have h2t : (2 : ℝ) ^ (200 : ℕ) ≤ (2 : ℝ) ^ P.t :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 : (2 : ℝ) ^ P.t - 1 = (P.n : ℝ) := by
      rw [CodeParams.n_eq]
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
      simp
    linarith
  have hinst_le : (tbincInstances P : ℝ) ≤ 7 * (P.n : ℝ) ^ 5 := by
    have h1 : tbincInstances P ≤ 7 * P.n ^ 5 := by
      rw [tbincInstances_eq]
      calc P.n * keyBits P ≤ P.n * (7 * P.n ^ 4) := Nat.mul_le_mul_left _ (keyBits_le P)
        _ = 7 * P.n ^ 5 := by ring
    exact_mod_cast h1
  have hlog2_lt : Real.log 2 ≤ 0.7 := (lt_trans Real.log_two_lt_d9 (by norm_num)).le
  have hn_exp : (P.n : ℝ) ≤ Real.exp (0.7 * (P.t : ℝ)) := by
    calc (P.n : ℝ) ≤ (2 : ℝ) ^ P.t := hn_le_2t
      _ = Real.exp ((P.t : ℝ) * Real.log 2) := by
          rw [← Real.rpow_natCast (2 : ℝ) P.t, Real.rpow_def_of_pos (by norm_num), mul_comm]
      _ ≤ Real.exp (0.7 * (P.t : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
  have hterm1 : (tbincInstances P : ℝ) * ((P.n : ℝ) * (Fintype.card P.Alphabet : ℝ)⁻¹) ≤
      1 / 100 := by
    have hcard_ge : (700 : ℝ) * (P.n : ℝ) ^ 6 ≤ (Fintype.card P.Alphabet : ℝ) := by
      have h2m : 700 * P.n ^ 6 ≤ P.q ^ P.m := by
        have hq_ge : P.n ≤ P.q := by
          have : P.n ≤ P.N := by rw [← P.n_mul_m_eq_N]; exact Nat.le_mul_of_pos_right _ P.m_pos
          rw [CodeParams.N_eq] at this; omega
        have hq_big : 700 ≤ P.q := by
          have : 2 ^ 10 ≤ P.q := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hm7 : 7 ≤ P.m := by
          have : 2 ^ 3 ≤ 2 ^ P.t := Nat.pow_le_pow_right (by norm_num) (by omega)
          rw [CodeParams.m_eq]; omega
        calc 700 * P.n ^ 6 ≤ P.q * P.q ^ 6 := Nat.mul_le_mul hq_big (Nat.pow_le_pow_left hq_ge 6)
          _ = P.q ^ 7 := by ring
          _ ≤ P.q ^ P.m := Nat.pow_le_pow_right (by omega) hm7
      rw [P.card_alphabet]; exact_mod_cast h2m
    have hcard_pos : (0 : ℝ) < (Fintype.card P.Alphabet : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    calc (tbincInstances P : ℝ) * ((P.n : ℝ) * (Fintype.card P.Alphabet : ℝ)⁻¹)
        ≤ (7 * (P.n : ℝ) ^ 5) * ((P.n : ℝ) * (Fintype.card P.Alphabet : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right hinst_le (by positivity)
      _ = 7 * (P.n : ℝ) ^ 6 / (Fintype.card P.Alphabet : ℝ) := by ring
      _ ≤ 1 / 100 := by rw [div_le_iff₀ hcard_pos]; linarith
  have hterm2 : (tbincInstances P : ℝ) * ((P.n : ℝ) * Real.exp (-(tbincCopies P : ℝ) / 128)) ≤
      1 / 100 := by
    have hpow6 : (P.n : ℝ) ^ 6 ≤ Real.exp (4.2 * (P.t : ℝ)) := by
      calc (P.n : ℝ) ^ 6 ≤ (Real.exp (0.7 * (P.t : ℝ))) ^ 6 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hn_exp 6
        _ = Real.exp (4.2 * (P.t : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    have hcop_eq : (tbincCopies P : ℝ) = 1000 * (P.t : ℝ) := by
      rw [tbincCopies_eq]; push_cast; rfl
    have hexp_neg : Real.exp (4.2 * (P.t : ℝ) + -(tbincCopies P : ℝ) / 128) ≤ 1 / 700 := by
      have harg : 4.2 * (P.t : ℝ) + -(tbincCopies P : ℝ) / 128 ≤ -700 := by rw [hcop_eq]; linarith
      calc Real.exp (4.2 * (P.t : ℝ) + -(tbincCopies P : ℝ) / 128)
          ≤ Real.exp (-700) := Real.exp_le_exp.mpr harg
        _ = (Real.exp 700)⁻¹ := Real.exp_neg 700
        _ ≤ (700 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (700 : ℝ)])
        _ = 1 / 700 := (one_div (700 : ℝ)).symm
    calc (tbincInstances P : ℝ) * ((P.n : ℝ) * Real.exp (-(tbincCopies P : ℝ) / 128))
        ≤ (7 * (P.n : ℝ) ^ 5) * ((P.n : ℝ) * Real.exp (-(tbincCopies P : ℝ) / 128)) :=
          mul_le_mul_of_nonneg_right hinst_le (by positivity)
      _ = 7 * ((P.n : ℝ) ^ 6 * Real.exp (-(tbincCopies P : ℝ) / 128)) := by ring
      _ ≤ 7 * (Real.exp (4.2 * (P.t : ℝ)) * Real.exp (-(tbincCopies P : ℝ) / 128)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow6 (Real.exp_pos _).le) (by norm_num)
      _ = 7 * Real.exp (4.2 * (P.t : ℝ) + -(tbincCopies P : ℝ) / 128) := by rw [Real.exp_add]
      _ ≤ 7 * (1 / 700) := mul_le_mul_of_nonneg_left hexp_neg (by norm_num)
      _ = 1 / 100 := by norm_num
  have hterm3 : (tbincInstances P : ℝ) * (4 * Real.exp (-(P.n : ℝ) / 2700)) ≤ 1 / 100 := by
    have htail : ((P.n : ℝ) / 2700) ^ 6 / (Nat.factorial 6 : ℝ) ≤ Real.exp ((P.n : ℝ) / 2700) :=
      Real.pow_div_factorial_le_exp _ (by positivity) 6
    have hexp_inv : Real.exp (-(P.n : ℝ) / 2700) ≤
        (Nat.factorial 6 : ℝ) / ((P.n : ℝ) / 2700) ^ 6 := by
      have hneg : -(P.n : ℝ) / 2700 = -((P.n : ℝ) / 2700) := by ring
      rw [hneg, Real.exp_neg]
      have hpos : (0 : ℝ) < ((P.n : ℝ) / 2700) ^ 6 / (Nat.factorial 6 : ℝ) := by positivity
      calc (Real.exp ((P.n : ℝ) / 2700))⁻¹
          ≤ (((P.n : ℝ) / 2700) ^ 6 / (Nat.factorial 6 : ℝ))⁻¹ := inv_anti₀ hpos htail
        _ = (Nat.factorial 6 : ℝ) / ((P.n : ℝ) / 2700) ^ 6 := inv_div _ _
    have hfac6 : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
    calc (tbincInstances P : ℝ) * (4 * Real.exp (-(P.n : ℝ) / 2700))
        ≤ (7 * (P.n : ℝ) ^ 5) * (4 * ((Nat.factorial 6 : ℝ) / ((P.n : ℝ) / 2700) ^ 6)) :=
          mul_le_mul hinst_le (mul_le_mul_of_nonneg_left hexp_inv (by norm_num)) (by positivity)
            (by positivity)
      _ = (28 * 720 * (2700 : ℝ) ^ 6) / (P.n : ℝ) := by
          rw [hfac6]
          have hn_ne : (P.n : ℝ) ≠ 0 := by linarith
          field_simp; ring
      _ ≤ 1 / 100 := by
          rw [div_le_iff₀ (by linarith : (0 : ℝ) < (P.n : ℝ))]
          linarith
  have htotal :
      (tbincInstances P : ℝ) *
        𝔼 G : Fin P.n → P.Alphabet → (Fin 6 → Bool), tbincBlockFailProb P G ≤ 3 / 100 := by
    have hmul := mul_le_mul_of_nonneg_left havg_block (Nat.cast_nonneg (tbincInstances P))
    linarith
  linarith

/-- **Totality of `T-BiNC`** (`main.tex:920-923`): for every `P.t ≥ 2000` and every worst-case
bipartite 6-bit oracle input `(hA, hB)`, there exists a valid solution `(k, x)` in
`TotalBiNCRel P`. -/
theorem totalBiNCRel_total (P : CodeParams) (ht : 2000 ≤ P.t)
    (hA : Fin (tbincInstances P) → Alice6Oracle P)
    (hB : Fin (tbincInstances P) → Bob6Oracle P) :
    ∃ sol : HashKey P × (Fin (tbincInstances P) → Fin P.n → P.Alphabet),
      TotalBiNCRel P hA hB sol := by
  classical
  have hsucc : 1 - (1 / 3 : ℝ) ≤ (tbincQSMPProtocol P).successProb (TotalBiNCRel P) hA hB :=
    (lem_quantum_easiness_tbinc P ht).2 hA hB
  by_contra hnone
  push Not at hnone
  have hzero : (tbincQSMPProtocol P).successProb (TotalBiNCRel P) hA hB = 0 := by
    rw [QSMPProtocol.successProb_eq_measureProb,
      show (Finset.univ.filter fun z =>
          TotalBiNCRel P hA hB ((tbincQSMPProtocol P).charlieDecode z)) = ∅ by
        ext z; simp [hnone]]
    simp [Cslib.Quantum.measureProb]
  linarith

end QuantumEasinessTBNC

end Papers.arxiv_2411_03296
