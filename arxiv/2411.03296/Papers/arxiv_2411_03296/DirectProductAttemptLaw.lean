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

public import Papers.arxiv_2411_03296.DirectProductAttemptBranches
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Exact Single-Attempt Acceptance and Convex Transition Law for Direct Product

This module combines the per-branch rejection-sampling formulas from
`DirectProductAttemptBranches` to prove the exact single-attempt acceptance identity
`attempt_prob_some_eq` and the convex Markov transition law `attemptKernel_eq_convex` for the
communication direct product theorem (`thm: direct product`, [BRWY13], `main.tex:1011-1016`) in
*Quantum Communication Advantage in TFNP* (`arXiv:2411.03296`).

## Main results

* `Papers.arxiv_2411_03296.attempt_prob_some_eq`: one rejection-sampling attempt accepts node `w`
  with exact probability `(256 * (2 * L + 1))⁻¹ * blockDist ... w`.
* `Papers.arxiv_2411_03296.attemptKernel_eq_convex`: exact convex combination transition identity
  for `attemptKernel`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03296

open Finset
open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

section DirectProductAttemptLaw

variable {X Y : Type*} [Fintype X] [Fintype Y]

omit [Fintype X] [Fintype Y] in
private lemma pathRefProb_ne_top {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (v : ProtocolNode p) (bs : List Bool) :
    pathRefProb D v bs ≠ ⊤ := by
  induction bs generalizing v with
  | nil => simp
  | cons b l ih =>
    simp only [pathRefProb_cons]
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (ih _)

private lemma pathStepProb_ne_top {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (x : X) (y : Y)
    (v : ProtocolNode p) (bs : List Bool) :
    pathStepProb D j ε K_max x y v bs ≠ ⊤ := by
  induction bs generalizing v with
  | nil => simp
  | cons b l ih =>
    simp only [pathStepProb_cons]
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (ih _)

/-- **Exact Single-Attempt Acceptance Identity**: when `v.isLeaf = false` and `2^{-L} ≤ ε < 1/2`,
the probability that one attempt accepts node `w` is EXACTLY
`p_acc * blockDist D j ε K_max L x y v (BlockState.init L) w`, where
`p_acc = 1 / (256 * (2 * L + 1))`. -/
theorem attempt_prob_some_eq {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) {ε : ℝ} (hε : ε < 1 / 2)
    (K_max : ℝ) {L : ℕ} (hL : (2 : ℝ) ^ (-(L : ℤ)) ≤ ε)
    (x₀ : X) (y₀ : Y) (x : X) (y : Y) {v : ProtocolNode p} (hv : v.isLeaf = false)
    (w : ProtocolNode p) :
    ((attemptSeedPMF D j ε K_max L x₀ y₀).map
        (fun s => attemptStep D j ε K_max L x₀ y₀ s v x y)) (some w) =
      ENNReal.ofReal (1 / (256 * (2 * (L : ℝ) + 1))) *
        blockDist D j ε K_max L x y v (BlockState.init L) w := by
  classical
  set pOpt : ℝ := 2 * (L : ℝ) + 1
  have hpOpt_pos : (0 : ℝ) < pOpt := by positivity
  have hcard_opt : (Fintype.card (Option (Bool × Fin L)) : ℝ≥0∞) = ENNReal.ofReal pOpt := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, pOpt]
    norm_cast
  have hopt_avg :
      ((attemptSeedPMF D j ε K_max L x₀ y₀).map
          (fun s => attemptStep D j ε K_max L x₀ y₀ s v x y)) (some w) =
        (ENNReal.ofReal pOpt)⁻¹ *
          ∑ opt : Option (Bool × Fin L),
            ((attemptRestPMF D j ε K_max L x₀ y₀).map
              fun rest => attemptStep D j ε K_max L x₀ y₀ (opt, rest) v x y) (some w) := by
    rw [attemptSeedPMF_eq, pairProdDist_map_apply_eq]
    simp_rw [Cslib.Probability.PMF.uniformOfFintype_apply, hcard_opt]
    rw [← Finset.mul_sum]
  rw [hopt_avg]
  have hfac : ENNReal.ofReal (1 / (256 * pOpt)) =
      (ENNReal.ofReal pOpt)⁻¹ * ENNReal.ofReal (1 / 256) := by
    rw [one_div, mul_comm (256 : ℝ) pOpt, mul_inv,
      ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos hpOpt_pos, one_div]
  rw [hfac, mul_assoc]
  congr 1
  set μCoins : PMF (ProtocolNode p → Bool) := PMF.pi (ProtocolNode.refBit D)
  rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool]
  rw [attempt_branch_none_eq D j ε K_max L x₀ y₀ x y v w]
  simp_rw [attempt_branch_steepA_eq D j ε K_max L x₀ y₀ x y v w,
    attempt_branch_steepB_eq D j ε K_max L x₀ y₀ x y v w]
  rw [blockDist_apply_eq_pathStepProb]
  have hcoins_none_imp := coins_none_imp_stoppedPath D j ε K_max L x₀ y₀ x y v w
  have hcoins_steepA_imp := coins_steepA_imp_stoppedPath D j ε K_max L x₀ y₀ x y v w
  have hcoins_steepB_imp := coins_steepB_imp_stoppedPath D j ε K_max L x₀ y₀ x y v w
  -- Now split on `pathBitsFrom v w` and `IsStoppedPath`!
  cases hpb : pathBitsFrom v w with
  | none =>
    simp only [mul_zero]
    rw [Finset.sum_eq_zero (fun coins _ => by
      split_ifs with h
      · exfalso; obtain ⟨bs, hbs, _, _⟩ := hcoins_none_imp coins h.1; rw [hpb] at hbs; cases hbs
      · rfl), zero_mul, zero_add]
    refine add_eq_zero.mpr ⟨Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun u _ => ?_,
      Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun u _ => ?_⟩
    · cases hsb : steepBit L (ProtocolNode.bitB D j ε K_max y u) (ProtocolNode.refBit D u) with
      | none => rfl
      | some bk =>
        rcases bk with ⟨bStar, k'⟩; dsimp only; split_ifs with h1
        · rcases h1 with ⟨rfl, hB, hwEq⟩
          rw [Finset.sum_eq_zero (fun coins _ => by
            split_ifs with hc
            · exfalso
              obtain ⟨bs_pre, hbs, _, _, _⟩ :=
                hcoins_steepB_imp k' u bStar coins hsb hB hwEq hc.1 hc.2.1 hc.2.2.1
              rw [hpb] at hbs; cases hbs
            · rfl), zero_mul]
        · rfl
    · cases hsb : steepBit L (ProtocolNode.bitA D j ε K_max x u) (ProtocolNode.refBit D u) with
      | none => rfl
      | some bk =>
        rcases bk with ⟨bStar, k'⟩; dsimp only; split_ifs with h1
        · rcases h1 with ⟨rfl, hnotB, hwEq⟩
          rw [Finset.sum_eq_zero (fun coins _ => by
            split_ifs with hc
            · exfalso
              obtain ⟨bs_pre, hbs, _, _, _⟩ :=
                hcoins_steepA_imp k' u bStar coins hsb hnotB hwEq hc.1 hc.2.1 hc.2.2.1
              rw [hpb] at hbs; cases hbs
            · rfl), zero_mul]
        · rfl
  | some bs =>
    by_cases hsp : IsStoppedPath D j ε K_max L x y v (BlockState.init L) bs
    · simp only [hsp, ↓reduceIte]
      have hw_eq_path : walkPath v bs = w := walkPath_of_pathBitsFrom bs v w hpb
      -- Since `v.isLeaf = false`, `bs` must be nonempty (`bs = bs_pre ++ [bLast]`)!
      have hbs_ne : bs ≠ [] := by
        intro hnil; subst hnil
        have := hsp.2
        simp only [walkPath_nil, walkState_nil, BlockState.stopped_init_eq_isLeaf] at this
        rw [hv] at this; cases this
      set bs_pre := bs.dropLast
      set bLast := bs.getLast hbs_ne
      have hbs_eq : bs = bs_pre ++ [bLast] := (List.dropLast_append_getLast hbs_ne).symm
      set uPar := walkPath v bs_pre
      set stPar := walkState D j ε K_max L x y v (BlockState.init L) bs_pre
      set stEnd := walkState D j ε K_max L x y v (BlockState.init L) bs
      have huPar_ns : BlockState.stopped uPar stPar = false := by
        have hlt : bs_pre.length < bs.length := by rw [hbs_eq]; simp
        have := hsp.1 bs_pre.length hlt
        simpa [hbs_eq, uPar, stPar] using this
      have huPar_nl : uPar.isLeaf = false :=
        BlockState.isLeaf_eq_false_of_not_stopped (by rw [huPar_ns]; decide)
      have hstPar_A : BlockState.stoppedA uPar stPar = false :=
        (Bool.or_eq_false_iff.mp huPar_ns).1
      have hstPar_B : BlockState.stoppedB uPar stPar = false :=
        (Bool.or_eq_false_iff.mp huPar_ns).2
      have hrA_par_le : stPar.rA ≤ 4 := by
        rw [BlockState.stoppedA_eq] at hstPar_A
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at hstPar_A
        exact hstPar_A.1.1.2
      have hrB_par_le : stPar.rB ≤ 4 := by
        rw [BlockState.stoppedB_eq] at hstPar_B
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at hstPar_B
        exact hstPar_B.1.1.2
      have hstPar_sA : stPar.steepA = false := by
        rw [BlockState.stoppedA_eq] at hstPar_A
        simp only [Bool.or_eq_false_iff] at hstPar_A; exact hstPar_A.2
      have hstPar_sB : stPar.steepB = false := by
        rw [BlockState.stoppedB_eq] at hstPar_B
        simp only [Bool.or_eq_false_iff] at hstPar_B; exact hstPar_B.2
      have hcA_par_lt : ∀ k : Fin L, stPar.cA k < 2 ^ (k.1 + 1) := fun k => by
        rw [BlockState.stoppedA_eq] at hstPar_A
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_exists, not_le] at hstPar_A
        exact hstPar_A.1.2 k
      have hcB_par_lt : ∀ k : Fin L, stPar.cB k < 2 ^ (k.1 + 1) := fun k => by
        rw [BlockState.stoppedB_eq] at hstPar_B
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_exists, not_le] at hstPar_B
        exact hstPar_B.1.2 k
      have hnl_bs : ∀ t, t < bs.length → (walkPath v (bs.take t)).isLeaf = false := fun t ht =>
        BlockState.isLeaf_eq_false_of_not_stopped (by rw [hsp.1 t ht]; decide)
      have hnl_pre : ∀ t, t < bs_pre.length → (walkPath v (bs_pre.take t)).isLeaf = false := by
        intro t ht
        have hlt : t < bs.length := by rw [hbs_eq]; simp; omega
        have h1 := hnl_bs t hlt
        rwa [hbs_eq, List.take_append_of_le_length ht.le] at h1
      have hlen_le_depth : bs.length ≤ p.depth := by
        have hdrop : ∀ t, t ≤ bs.length → (walkPath v (bs.take t)).remDepth + t ≤ v.remDepth := by
          intro t ht
          induction t with
          | zero => simp
          | succ t iht =>
            have hlt : t < bs.length := by omega
            have htake : bs.take (t + 1) = bs.take t ++ [bs[t]] :=
              List.take_succ_eq_append_getElem hlt
            rw [htake, walkPath_append, walkPath_cons, walkPath_nil]
            have hstep := ProtocolNode.remDepth_stepChild_lt (hnl_bs t hlt) bs[t]
            have := iht (by omega)
            omega
        have := hdrop bs.length le_rfl
        have hvd := ProtocolNode.remDepth_le_depth v
        omega
      have hstEnd_eq : stEnd = BlockState.step D j ε K_max L x y uPar bLast stPar := by
        dsimp only [stEnd, uPar, stPar]
        rw [hbs_eq, walkState_append, walkState_cons, walkState_nil]
      have hw_step : ProtocolNode.stepChild uPar bLast = w := by
        rw [← hw_eq_path, hbs_eq, walkPath_append, walkPath_cons, walkPath_nil]
      have hfin_w : finalState D j ε K_max L x y v (BlockState.init L) w = stEnd := by
        simp [finalState_eq, hpb, stEnd]
      have hfin_uPar : finalState D j ε K_max L x y v (BlockState.init L) uPar = stPar := by
        have hpb_u : pathBitsFrom v uPar = some bs_pre :=
          pathBitsFrom_walkPath_of_nonleaf bs_pre v hnl_pre
        simp [finalState_eq, hpb_u, stPar]
      -- Note `stEnd.steepA` and `stEnd.steepB` cannot both be `true`!
      have hnot_both : ¬(stEnd.steepA = true ∧ stEnd.steepB = true) := by
        rw [hstEnd_eq, BlockState.step_eq]; dsimp only
        split_ifs
        · cases steepBit L (ProtocolNode.bitB D j ε K_max y uPar)
              (ProtocolNode.refBit D uPar) <;>
            simp [hstPar_sA]
        · cases steepBit L (ProtocolNode.bitA D j ε K_max x uPar)
              (ProtocolNode.refBit D uPar) <;>
            simp [hstPar_sB]
      -- Case split on the 3 disjoint endpoint types: Alice steep, Bob steep, or regular!
      by_cases hsA : stEnd.steepA = true
      · -- Case 1: Alice steep jump!
        have hsB : stEnd.steepB = false :=
          Bool.eq_false_iff.mpr fun h => hnot_both ⟨hsA, h⟩
        -- Extract the unique `(bLast, kStar)` from `hstEnd_eq` and `hsA`.
        have huPar_notB : uPar.isBobNode = false := by
          by_contra hB
          have hBT : uPar.isBobNode = true := Bool.eq_true_of_not_eq_false hB
          rw [hstEnd_eq, BlockState.step_eq] at hsA; dsimp only at hsA
          rw [hBT] at hsA; simp only [↓reduceIte] at hsA
          cases hsb : steepBit L (ProtocolNode.bitB D j ε K_max y uPar)
              (ProtocolNode.refBit D uPar) <;>
            simp [hsb, hstPar_sA] at hsA
        have hex_k : ∃ kStar : Fin L,
            steepBit L (ProtocolNode.bitA D j ε K_max x uPar) (ProtocolNode.refBit D uPar) =
              some (bLast, kStar) := by
          rw [hstEnd_eq, BlockState.step_eq] at hsA; dsimp only at hsA
          rw [huPar_notB] at hsA; simp only [Bool.false_eq_true, ↓reduceIte] at hsA
          cases hsb : steepBit L (ProtocolNode.bitA D j ε K_max x uPar)
              (ProtocolNode.refBit D uPar) with
          | none => rw [hsb] at hsA; simp [hstPar_sA] at hsA
          | some bk =>
            rcases bk with ⟨b', k'⟩
            rw [hsb] at hsA; simp only [beq_iff_eq] at hsA
            exact ⟨k', by rw [← hsA]⟩
        obtain ⟨kStar, hsb_star⟩ := hex_k
        -- (a) `opt = none` gives 0 because `steepA = true`.
        have hnone_zero : (∑ coins : ProtocolNode p → Bool,
            let dA := firstStop (fun t =>
              BlockState.stoppedA (walkCoins coins v t)
                (walkCoinsState D j ε K_max L x y₀ coins v t)) 0 p.depth
            let dB := firstStop (fun t =>
              BlockState.stoppedB (walkCoins coins v t)
                (walkCoinsState D j ε K_max L x₀ y coins v t)) 0 p.depth
            let d := min dA dB
            if walkCoins coins v d = w ∧
                (walkCoinsState D j ε K_max L x y₀ coins v d).steepA = false ∧
                (walkCoinsState D j ε K_max L x₀ y coins v d).steepB = false then
              μCoins coins else 0) = 0 :=
          Finset.sum_eq_zero fun coins _ => by
            dsimp only
            split_ifs with hc
            · exfalso
              obtain ⟨bs', hbs', _, hcb⟩ := hcoins_none_imp coins hc.1
              rw [hpb] at hbs'; cases hbs'
              have hiA := walkState_alice_indep D j ε K_max L x y₀ y bs v (BlockState.init L)
                (BlockState.init L) ⟨rfl, rfl, rfl⟩
              have hcbA := hc.2.1
              rw [walkCoinsState_eq] at hcbA
              rw [hcb, hiA.2.2] at hcbA
              change stEnd.steepA = false at hcbA
              rw [hsA] at hcbA; cases hcbA
            · rfl
        -- (c) For `opt = some (false, k)`, only `(k, u) = (kStar, uPar)` is nonzero!
        have hsA_eval :
            ∑ k : Fin L, ∑ u : ProtocolNode p,
              (match steepBit L (ProtocolNode.bitA D j ε K_max x u) (ProtocolNode.refBit D u) with
               | some (bStar, k') =>
                   if k' = k ∧ !u.isBobNode ∧ ProtocolNode.stepChild u bStar = w then
                     (∑ coins : ProtocolNode p → Bool,
                       let dA := firstStop (fun t =>
                         let u' := walkCoins coins v t
                         let st' := walkCoinsState D j ε K_max L x y₀ coins v t
                         BlockState.stoppedA u' st' ||
                           aliceSteepTrig D j ε K_max L k
                             ((finalState D j ε K_max L x y₀ v (BlockState.init L) u).cA k)
                             x u' st')
                         0 p.depth
                       let dB := firstStop (fun t =>
                         BlockState.stoppedB (walkCoins coins v t)
                           (walkCoinsState D j ε K_max L x₀ y coins v t)) 0 p.depth
                       if walkCoins coins v dA = u ∧ dA < dB ∧
                           BlockState.stoppedA u (walkCoinsState D j ε K_max L x y₀ coins v dA) =
                             false ∧
                           (walkCoinsState D j ε K_max L x y₀ coins v dA).cA k =
                             (finalState D j ε K_max L x y₀ v (BlockState.init L) u).cA k ∧
                           (finalState D j ε K_max L x y₀ v (BlockState.init L) u).cA k < 2 ^ (k.1 +
                             1) then
                         μCoins coins else 0) *
                     (((2 ^ (k.1 + 1) : ℕ) : ℝ≥0∞)⁻¹ *
                       (ENNReal.ofReal (steepAccProbA D j ε K_max L y₀ v u k x) *
                         ENNReal.ofReal (regAccProbB D j ε K_max L x₀ v u y)))
                   else 0
               | none => 0) =
            ENNReal.ofReal (1 / 256) * pathStepProb D j ε K_max x y v bs := by
          rw [Finset.sum_eq_single kStar]
          · rw [Finset.sum_eq_single uPar]
            · rw [hsb_star]
              simp only [huPar_notB, Bool.not_false, hw_step, and_self, ↓reduceIte]
              -- Show the coins predicate holds iff `walkCoinsBits coins v bs_pre.length = bs_pre`!
              have hfin_u_A := finalState_alice_indep D j ε K_max L x y₀ y v uPar
              have hfin_u_B := finalState_bob_indep D j ε K_max L x₀ x y v uPar
              rw [hfin_uPar] at hfin_u_A hfin_u_B
              have hcoins_iff : ∀ coins : ProtocolNode p → Bool,
                  (let dA := firstStop (fun t =>
                    let u' := walkCoins coins v t
                    let st' := walkCoinsState D j ε K_max L x y₀ coins v t
                    BlockState.stoppedA u' st' ||
                      aliceSteepTrig D j ε K_max L kStar
                        ((finalState D j ε K_max L x y₀ v (BlockState.init L) uPar).cA
                        kStar) x u' st')
                    0 p.depth
                   let dB := firstStop (fun t =>
                    BlockState.stoppedB (walkCoins coins v t)
                      (walkCoinsState D j ε K_max L x₀ y coins v t)) 0 p.depth
                   walkCoins coins v dA = uPar ∧ dA < dB ∧
                     BlockState.stoppedA uPar (walkCoinsState D j ε K_max L x y₀ coins v dA) =
                       false ∧
                     (walkCoinsState D j ε K_max L x y₀ coins v dA).cA kStar =
                       (finalState D j ε K_max L x y₀ v (BlockState.init L) uPar).cA kStar ∧
                     (finalState D j ε K_max L x y₀ v (BlockState.init L) uPar).cA kStar <
                       2 ^ (kStar.1 + 1)) ↔
                  walkCoinsBits coins v bs_pre.length = bs_pre := by
                intro coins
                constructor
                · intro hc
                  obtain ⟨bs', hbs', _, _, hcb⟩ :=
                    hcoins_steepA_imp kStar uPar bLast coins hsb_star (by simp [huPar_notB])
                      hw_step hc.1 hc.2.1 hc.2.2.1
                  rw [hpb, hbs_eq] at hbs'
                  have hpre_eq : bs' = bs_pre :=
                    List.append_inj_left' (Option.some.inj hbs'.symm) rfl
                  subst hpre_eq
                  have hdA_eq := congrArg List.length hcb
                  rw [walkCoinsBits_length] at hdA_eq
                  rwa [← hdA_eq]
                · intro hcb
                  have htake : ∀ t, t ≤ bs_pre.length →
                      walkCoinsBits coins v t = bs_pre.take t := fun t ht => by
                    rw [← walkCoinsBits_take coins v ht, hcb]
                  have hdA_eq : firstStop (fun t =>
                      let u' := walkCoins coins v t
                      let st' := walkCoinsState D j ε K_max L x y₀ coins v t
                      BlockState.stoppedA u' st' ||
                        aliceSteepTrig D j ε K_max L kStar
                          ((finalState D j ε K_max L x y₀ v (BlockState.init L) uPar).cA
                          kStar) x u' st')
                      0 p.depth = bs_pre.length := by
                    refine firstStop_eq_of_first _ 0 p.depth bs_pre.length (Nat.zero_le _)
                      (by rw [hbs_eq] at hlen_le_depth; simp at hlen_le_depth; omega) ?_ ?_
                    · intro t _ ht
                      have hnode : walkCoins coins v t = walkPath v (bs_pre.take t) := by
                        rw [← walkPath_walkCoinsBits, htake t ht.le]
                      have hst_eq : walkCoinsState D j ε K_max L x y₀ coins v t =
                          walkState D j ε K_max L x y₀ v (BlockState.init L) (bs_pre.take t) := by
                        rw [walkCoinsState_eq, htake t ht.le]
                      have hns_t : BlockState.stopped (walkPath v (bs_pre.take t))
                          (walkState D j ε K_max L x y v (BlockState.init L) (bs_pre.take t)) =
                          false := by
                        have hlt : t < bs.length := by rw [hbs_eq]; simp; omega
                        have := hsp.1 t hlt
                        rwa [hbs_eq, List.take_append_of_le_length ht.le] at this
                      have hiA_t := walkState_alice_indep D j ε K_max L x y₀ y (bs_pre.take t) v
                        (BlockState.init L) (BlockState.init L) ⟨rfl, rfl, rfl⟩
                      have hnstA_t : BlockState.stoppedA (walkCoins coins v t)
                          (walkCoinsState D j ε K_max L x y₀ coins v t) = false := by
                        rw [hnode, hst_eq]
                        have h1 := (Bool.or_eq_false_iff.mp hns_t).1
                        rw [BlockState.stoppedA_eq] at h1 ⊢
                        rwa [hiA_t.1, hiA_t.2.1, hiA_t.2.2]
                      rw [Bool.or_eq_false_iff]
                      refine ⟨hnstA_t, ?_⟩
                      -- If `u_t` is an Alice bucket-`kStar` steep node, then `cA kStar` strictly
                      -- increases
                      -- at step `t`, so `st_t.cA kStar < stPar.cA kStar`!
                      rw [aliceSteepTrig_eq, hnode, hst_eq]
                      cases hB_t : (walkPath v (bs_pre.take t)).isBobNode
                      · simp only [Bool.not_false, Bool.true_and]
                        cases hsb_t : steepBit L
                            (ProtocolNode.bitA D j ε K_max x (walkPath v (bs_pre.take t)))
                            (ProtocolNode.refBit D (walkPath v (bs_pre.take t))) with
                        | none => rfl
                        | some bk =>
                          rcases bk with ⟨b_t, k_t⟩
                          by_cases hkEq : k_t = kStar
                          · subst hkEq
                            simp only [beq_self_eq_true, Bool.true_and, decide_eq_false_iff_not]
                            have hsplit_pre : bs_pre =
                              bs_pre.take t ++ bs_pre[t] :: bs_pre.drop (t + 1) := by
                              have h1 := (List.take_append_drop t bs_pre).symm
                              have h2 : bs_pre.drop t = bs_pre[t] :: bs_pre.drop (t + 1) :=
                                List.drop_eq_getElem_cons ht
                              rwa [h2] at h1
                            have hlt_cA : (walkState D j ε K_max L x y v (BlockState.init L)
                                (bs_pre.take t)).cA k_t < stPar.cA k_t := by
                              dsimp only [stPar]
                              conv_rhs => rw [hsplit_pre, walkState_append, walkState_cons]
                              have hinc : (walkState D j ε K_max L x y v (BlockState.init L)
                                  (bs_pre.take t)).cA k_t + 1 =
                                  (BlockState.step D j ε K_max L x y (walkPath v (bs_pre.take t))
                                    bs_pre[t] (walkState D j ε K_max L x y v (BlockState.init L)
                                      (bs_pre.take t))).cA k_t := by
                                rw [BlockState.step_eq, hB_t]; simp [hsb_t]
                              have hmono := walkState_cA_mono D j ε K_max L x y k_t
                                (bs_pre.drop (t + 1))
                                (ProtocolNode.stepChild (walkPath v (bs_pre.take t)) bs_pre[t])
                                (BlockState.step D j ε K_max L x y (walkPath v (bs_pre.take t))
                                  bs_pre[t] (walkState D j ε K_max L x y v (BlockState.init L)
                                    (bs_pre.take t)))
                              omega
                            rw [hiA_t.2.1, hfin_u_A.2.1]; omega
                          · simp [hkEq]
                      · simp
                    · -- At `t = bs_pre.length`, `aliceSteepTrig = true`!
                      have hnode : walkCoins coins v bs_pre.length = uPar := by
                        rw [← walkPath_walkCoinsBits, hcb]
                      have hst_eq : walkCoinsState D j ε K_max L x y₀ coins v bs_pre.length =
                          walkState D j ε K_max L x y₀ v (BlockState.init L) bs_pre := by
                        rw [walkCoinsState_eq, hcb]
                      have hiA := walkState_alice_indep D j ε K_max L x y₀ y bs_pre v
                        (BlockState.init L) (BlockState.init L) ⟨rfl, rfl, rfl⟩
                      rw [Bool.or_eq_true]; right
                      rw [aliceSteepTrig_eq, hnode, hst_eq, huPar_notB, hsb_star, hiA.2.1,
                        hfin_u_A.2.1]
                      simp; rfl
                  have hdB_gt : bs_pre.length < firstStop (fun t =>
                      BlockState.stoppedB (walkCoins coins v t)
                        (walkCoinsState D j ε K_max L x₀ y coins v t)) 0 p.depth := by
                    have hspecB := firstStop_spec (fun t =>
                      BlockState.stoppedB (walkCoins coins v t)
                        (walkCoinsState D j ε K_max L x₀ y coins v t)) 0 p.depth
                      ⟨p.depth, Nat.zero_le _, by omega, by
                        simp [BlockState.stoppedB_eq,
                          walkCoins_isLeaf_of_ge coins p.depth v
                            (ProtocolNode.remDepth_le_depth v)]⟩
                    by_contra hle
                    push Not at hle
                    set dB0 := firstStop (fun t =>
                      BlockState.stoppedB (walkCoins coins v t)
                        (walkCoinsState D j ε K_max L x₀ y coins v t)) 0 p.depth
                    have hnode : walkCoins coins v dB0 = walkPath v (bs_pre.take dB0) := by
                      rw [← walkPath_walkCoinsBits, htake dB0 hle]
                    have hst_eq : walkCoinsState D j ε K_max L x₀ y coins v dB0 =
                        walkState D j ε K_max L x₀ y v (BlockState.init L) (bs_pre.take dB0) := by
                      rw [walkCoinsState_eq, htake dB0 hle]
                    have hns : BlockState.stopped (walkPath v (bs_pre.take dB0))
                        (walkState D j ε K_max L x y v (BlockState.init L) (bs_pre.take dB0)) =
                        false := by
                      have hlt : dB0 < bs.length := by rw [hbs_eq]; simp; omega
                      have := hsp.1 dB0 hlt
                      rwa [hbs_eq, List.take_append_of_le_length hle] at this
                    have hiB := walkState_bob_indep D j ε K_max L x₀ x y (bs_pre.take dB0) v
                      (BlockState.init L) (BlockState.init L) ⟨rfl, rfl, rfl⟩
                    have hnstB : BlockState.stoppedB (walkCoins coins v dB0)
                        (walkCoinsState D j ε K_max L x₀ y coins v dB0) = false := by
                      rw [hnode, hst_eq]
                      have h1 := (Bool.or_eq_false_iff.mp hns).2
                      rw [BlockState.stoppedB_eq] at h1 ⊢
                      rwa [hiB.1, hiB.2.1, hiB.2.2]
                    rw [hspecB.1] at hnstB; cases hnstB
                  rw [hdA_eq]
                  have hnode : walkCoins coins v bs_pre.length = uPar := by
                    rw [← walkPath_walkCoinsBits, hcb]
                  have hst_eq : walkCoinsState D j ε K_max L x y₀ coins v bs_pre.length =
                      walkState D j ε K_max L x y₀ v (BlockState.init L) bs_pre := by
                    rw [walkCoinsState_eq, hcb]
                  have hiA := walkState_alice_indep D j ε K_max L x y₀ y bs_pre v
                    (BlockState.init L) (BlockState.init L) ⟨rfl, rfl, rfl⟩
                  refine ⟨hnode, hdB_gt, ?_, ?_, ?_⟩
                  · rw [hst_eq]; rw [BlockState.stoppedA_eq] at hstPar_A ⊢
                    rwa [hiA.1, hiA.2.1, hiA.2.2]
                  · rw [hst_eq, hiA.2.1, hfin_u_A.2.1]
                  · rw [hfin_u_A.2.1]; exact hcA_par_lt kStar
              rw [Finset.sum_congr rfl
                (g := fun coins => if walkCoinsBits coins v bs_pre.length = bs_pre then
                  PMF.pi (ProtocolNode.refBit D) coins else 0)
                (fun coins _ => by
                  by_cases h : walkCoinsBits coins v bs_pre.length = bs_pre <;>
                    simp [hcoins_iff coins, h, μCoins]),
                prob_walkCoinsBits_eq D v bs_pre hnl_pre]
              -- Now check the exact numerical product!
              have hsp_spec := steepBit_spec hsb_star
              have hprobA_eq : steepAccProbA D j ε K_max L y₀ v uPar kStar x =
                  stPar.rA * (ProtocolNode.bitA D j ε K_max x uPar bLast).toReal *
                    (2 : ℝ) ^ (kStar.1 + 1) / 16 := by
                rw [steepAccProbA_eq, hsb_star, hfin_u_A.1]
                refine min_eq_right ?_
                have h2mul : (ProtocolNode.bitA D j ε K_max x uPar bLast).toReal *
                    (2 : ℝ) ^ (kStar.1 + 1) ≤ 2 := by
                  have hpow : (2 : ℝ) ^ (-(kStar.1 : ℤ)) * (2 : ℝ) ^ (kStar.1 + 1) = 2 := by
                    rw [← zpow_natCast (2 : ℝ) (kStar.1 + 1), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠
                      0)]
                    have : -(kStar.1 : ℤ) + ((kStar.1 + 1 : ℕ) : ℤ) = 1 := by omega
                    rw [this, zpow_one]
                  nlinarith [hsp_spec.2.2, pow_pos (by norm_num : (0 : ℝ) < 2) (kStar.1 + 1)]
                have hrA0 : 0 ≤ stPar.rA :=
                  walkState_rA_nonneg D j ε K_max L x y bs_pre v _ (by simp)
                nlinarith
              have hprobB_eq : regAccProbB D j ε K_max L x₀ v uPar y = stPar.rB / 16 := by
                rw [regAccProbB_eq, hfin_u_B.1]; exact min_eq_right (by linarith)
              rw [hprobA_eq, hprobB_eq]
              have hrA0 : 0 ≤ stPar.rA :=
                walkState_rA_nonneg D j ε K_max L x y bs_pre v _ (by simp)
              have hrB0 : 0 ≤ stPar.rB :=
                walkState_rB_nonneg D j ε K_max L x y bs_pre v _ (by simp)
              have hpath_fac := pathStepProb_toReal_eq_ratios D j hε K_max L x y bs_pre v
                (BlockState.init L)
              have hinitA : (BlockState.init L).rA = 1 := rfl
              have hinitB : (BlockState.init L).rB = 1 := rfl
              simp only [hinitA, hinitB, mul_one] at hpath_fac
              have hne_ref : pathRefProb D v bs_pre ≠ ⊤ := pathRefProb_ne_top D v bs_pre
              have hne_step : pathStepProb D j ε K_max x y v bs ≠ ⊤ :=
                pathStepProb_ne_top D j ε K_max x y v bs
              rw [← ENNReal.ofReal_toReal hne_ref, ← ENNReal.ofReal_toReal hne_step,
                show ((2 ^ (kStar.1 + 1) : ℕ) : ℝ≥0∞)⁻¹ =
                  ENNReal.ofReal (((2 : ℝ) ^ (kStar.1 + 1))⁻¹) by
                    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
                      ENNReal.ofReal_ofNat]; norm_cast]
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              rw [hbs_eq, pathStepProb_append, pathStepProb_cons, pathStepProb_nil, mul_one,
                ENNReal.toReal_mul, hpath_fac]
              have hsb_step : ProtocolNode.stepBit D j ε K_max x y uPar bLast =
                  ProtocolNode.bitA D j ε K_max x uPar bLast := by
                simp [ProtocolNode.stepBit_eq, huPar_notB]
              rw [hsb_step]
              dsimp only [stPar]
              have hpow_ne : (2 : ℝ) ^ (kStar.1 + 1) ≠ 0 := by positivity
              field_simp; ring
            · intro u _ hu_ne
              cases hsb : steepBit L (ProtocolNode.bitA D j ε K_max x u)
                (ProtocolNode.refBit D u) with
              | none => rfl
              | some bk =>
                rcases bk with ⟨bStar, k'⟩
                dsimp only
                split_ifs with h1
                · rcases h1 with ⟨rfl, hnotB, hwEq⟩
                  rw [Finset.sum_eq_zero (fun coins _ => by
                    split_ifs with hc
                    · exfalso
                      obtain ⟨bs', hbs', _, hu_eq, _⟩ :=
                        hcoins_steepA_imp k' u bStar coins hsb hnotB hwEq hc.1 hc.2.1 hc.2.2.1
                      rw [hpb, hbs_eq] at hbs'
                      have hpre_eq : bs' = bs_pre :=
                        List.append_inj_left' (Option.some.inj hbs'.symm) rfl
                      subst hpre_eq
                      exact hu_ne hu_eq.symm
                    · rfl), zero_mul]
                · rfl
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro k _ hk_ne
            refine Finset.sum_eq_zero fun u _ => ?_
            cases hsb : steepBit L (ProtocolNode.bitA D j ε K_max x u)
              (ProtocolNode.refBit D u) with
            | none => rfl
            | some bk =>
              rcases bk with ⟨bStar, k'⟩
              dsimp only
              split_ifs with h1
              · rcases h1 with ⟨rfl, hnotB, hwEq⟩
                rw [Finset.sum_eq_zero (fun coins _ => by
                  split_ifs with hc
                  · exfalso
                    obtain ⟨bs', hbs', _, hu_eq, _⟩ :=
                      hcoins_steepA_imp k' u bStar coins hsb hnotB hwEq hc.1 hc.2.1 hc.2.2.1
                    rw [hpb, hbs_eq] at hbs'
                    have hpre_eq : bs' = bs_pre :=
                      List.append_inj_left' (Option.some.inj hbs'.symm) rfl
                    subst hpre_eq
                    have : u = uPar := hu_eq.symm
                    subst this
                    rw [hsb_star] at hsb; cases hsb; exact hk_ne rfl
                  · rfl), zero_mul]
              · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hnone_zero, zero_mul, zero_add]
        rw [Finset.sum_eq_zero (fun k _ => Finset.sum_eq_zero fun u _ => by
          cases hsb : steepBit L (ProtocolNode.bitB D j ε K_max y u)
              (ProtocolNode.refBit D u) with
          | none => rfl
          | some bk =>
            rcases bk with ⟨bStar, k'⟩; dsimp only; split_ifs with h1
            · rcases h1 with ⟨rfl, hB, hwEq⟩
              rw [Finset.sum_eq_zero (fun coins _ => by
                split_ifs with hc
                · exfalso
                  obtain ⟨bs', hbs', _, hu_eq, _⟩ :=
                    hcoins_steepB_imp k' u bStar coins hsb hB hwEq hc.1 hc.2.1 hc.2.2.1
                  rw [hpb, hbs_eq] at hbs'
                  have hpre_eq : bs' = bs_pre :=
                    List.append_inj_left' (Option.some.inj hbs'.symm) rfl
                  subst hpre_eq
                  have : u = uPar := hu_eq.symm
                  subst this; rw [huPar_notB] at hB; cases hB
                · rfl), zero_mul]
            · rfl), zero_add]
        exact hsA_eval
      · -- Case 2 or 3: `stEnd.steepA = false`. Split on `stEnd.steepB`.
        have hsAF : stEnd.steepA = false := Bool.eq_false_iff.mpr hsA
        by_cases hsB : stEnd.steepB = true
        · -- Case 2: Bob steep jump (symmetric to Case 1)!
          have huPar_B : uPar.isBobNode = true := by
            by_contra hnotB
            have hBF : uPar.isBobNode = false := Bool.eq_false_iff.mpr hnotB
            rw [hstEnd_eq, BlockState.step_eq] at hsB; dsimp only at hsB
            rw [hBF] at hsB; simp only [Bool.false_eq_true, ↓reduceIte] at hsB
            cases hsb : steepBit L (ProtocolNode.bitA D j ε K_max x uPar)
                (ProtocolNode.refBit D uPar) <;>
              simp [hsb, hstPar_sB] at hsB
          have hex_k : ∃ kStar : Fin L,
              steepBit L (ProtocolNode.bitB D j ε K_max y uPar) (ProtocolNode.refBit D uPar) =
                some (bLast, kStar) := by
            rw [hstEnd_eq, BlockState.step_eq] at hsB; dsimp only at hsB
            rw [huPar_B] at hsB; simp only [↓reduceIte] at hsB
            cases hsb : steepBit L (ProtocolNode.bitB D j ε K_max y uPar)
                (ProtocolNode.refBit D uPar) with
            | none => rw [hsb] at hsB; simp [hstPar_sB] at hsB
            | some bk =>
              rcases bk with ⟨b', k'⟩
              rw [hsb] at hsB; simp only [beq_iff_eq] at hsB
              exact ⟨k', by rw [← hsB]⟩
          obtain ⟨kStar, hsb_star⟩ := hex_k
          have hnone_zero : (∑ coins : ProtocolNode p → Bool,
              let dA := firstStop (fun t =>
                BlockState.stoppedA (walkCoins coins v t)
                  (walkCoinsState D j ε K_max L x y₀ coins v t)) 0 p.depth
              let dB := firstStop (fun t =>
                BlockState.stoppedB (walkCoins coins v t)
                  (walkCoinsState D j ε K_max L x₀ y coins v t)) 0 p.depth
              let d := min dA dB
              if walkCoins coins v d = w ∧
                  (walkCoinsState D j ε K_max L x y₀ coins v d).steepA = false ∧
                  (walkCoinsState D j ε K_max L x₀ y coins v d).steepB = false then
                μCoins coins else 0) = 0 :=
            Finset.sum_eq_zero fun coins _ => by
              dsimp only
              split_ifs with hc
              · exfalso
                obtain ⟨bs', hbs', _, hcb⟩ := hcoins_none_imp coins hc.1
                rw [hpb] at hbs'; cases hbs'
                have hiB := walkState_bob_indep D j ε K_max L x₀ x y bs v (BlockState.init L)
                  (BlockState.init L) ⟨rfl, rfl, rfl⟩
                have hcbB := hc.2.2
                rw [walkCoinsState_eq] at hcbB
                rw [hcb, hiB.2.2] at hcbB
                change stEnd.steepB = false at hcbB
                rw [hsB] at hcbB; cases hcbB
              · rfl
          have hsB_eval :
              ∑ k : Fin L, ∑ u : ProtocolNode p,
                (match steepBit L (ProtocolNode.bitB D j ε K_max y u) (ProtocolNode.refBit D u) with
                 | some (bStar, k') =>
                     if k' = k ∧ u.isBobNode ∧ ProtocolNode.stepChild u bStar = w then
                       (∑ coins : ProtocolNode p → Bool,
                         let dB := firstStop (fun t =>
                           let u' := walkCoins coins v t
                           let st' := walkCoinsState D j ε K_max L x₀ y coins v t
                           BlockState.stoppedB u' st' ||
                             bobSteepTrig D j ε K_max L k
                               ((finalState D j ε K_max L x₀ y v (BlockState.init L) u).cB
                               k) y u' st')
                           0 p.depth
                         let dA := firstStop (fun t =>
                           BlockState.stoppedA (walkCoins coins v t)
                             (walkCoinsState D j ε K_max L x y₀ coins v t)) 0 p.depth
                         if walkCoins coins v dB = u ∧ dB < dA ∧
                             BlockState.stoppedB u (walkCoinsState D j ε K_max L x₀ y coins v dB) =
                               false ∧
                             (walkCoinsState D j ε K_max L x₀ y coins v dB).cB k =
                               (finalState D j ε K_max L x₀ y v (BlockState.init L) u).cB k ∧
                             (finalState D j ε K_max L x₀ y v (BlockState.init L) u).cB k <
                               2 ^ (k.1 + 1) then
                           μCoins coins else 0) *
                       (((2 ^ (k.1 + 1) : ℕ) : ℝ≥0∞)⁻¹ *
                         (ENNReal.ofReal (steepAccProbB D j ε K_max L x₀ v u k y) *
                           ENNReal.ofReal (regAccProbA D j ε K_max L y₀ v u x)))
                     else 0
                 | none => 0) =
              ENNReal.ofReal (1 / 256) * pathStepProb D j ε K_max x y v bs := by
            rw [Finset.sum_eq_single kStar]
            · rw [Finset.sum_eq_single uPar]
              · rw [hsb_star]
                simp only [huPar_B, hw_step, and_self, ↓reduceIte]
                have hfin_u_A := finalState_alice_indep D j ε K_max L x y₀ y v uPar
                have hfin_u_B := finalState_bob_indep D j ε K_max L x₀ x y v uPar
                rw [hfin_uPar] at hfin_u_A hfin_u_B
                have hcoins_iff : ∀ coins : ProtocolNode p → Bool,
                    (let dB := firstStop (fun t =>
                      let u' := walkCoins coins v t
                      let st' := walkCoinsState D j ε K_max L x₀ y coins v t
                      BlockState.stoppedB u' st' ||
                        bobSteepTrig D j ε K_max L kStar
                          ((finalState D j ε K_max L x₀ y v (BlockState.init L) uPar).cB
                          kStar) y u' st')
                      0 p.depth
                     let dA := firstStop (fun t =>
                      BlockState.stoppedA (walkCoins coins v t)
                        (walkCoinsState D j ε K_max L x y₀ coins v t)) 0 p.depth
                     walkCoins coins v dB = uPar ∧ dB < dA ∧
                       BlockState.stoppedB uPar (walkCoinsState D j ε K_max L x₀ y coins v dB) =
                         false ∧
                       (walkCoinsState D j ε K_max L x₀ y coins v dB).cB kStar =
                         (finalState D j ε K_max L x₀ y v (BlockState.init L) uPar).cB kStar ∧
                       (finalState D j ε K_max L x₀ y v (BlockState.init L) uPar).cB kStar <
                         2 ^ (kStar.1 + 1)) ↔
                    walkCoinsBits coins v bs_pre.length = bs_pre := by
                  intro coins
                  constructor
                  · intro hc
                    obtain ⟨bs', hbs', _, _, hcb⟩ :=
                      hcoins_steepB_imp kStar uPar bLast coins hsb_star huPar_B
                        hw_step hc.1 hc.2.1 hc.2.2.1
                    rw [hpb, hbs_eq] at hbs'
                    have hpre_eq : bs' = bs_pre :=
                      List.append_inj_left' (Option.some.inj hbs'.symm) rfl
                    subst hpre_eq
                    have hdB_eq := congrArg List.length hcb
                    rw [walkCoinsBits_length] at hdB_eq
                    rwa [← hdB_eq]
                  · intro hcb
                    have htake : ∀ t, t ≤ bs_pre.length →
                        walkCoinsBits coins v t = bs_pre.take t := fun t ht => by
                      rw [← walkCoinsBits_take coins v ht, hcb]
                    have hdB_eq : firstStop (fun t =>
                        let u' := walkCoins coins v t
                        let st' := walkCoinsState D j ε K_max L x₀ y coins v t
                        BlockState.stoppedB u' st' ||
                          bobSteepTrig D j ε K_max L kStar
                            ((finalState D j ε K_max L x₀ y v (BlockState.init L) uPar).cB
                            kStar) y u' st')
                        0 p.depth = bs_pre.length := by
                      refine firstStop_eq_of_first _ 0 p.depth bs_pre.length (Nat.zero_le _)
                        (by rw [hbs_eq] at hlen_le_depth; simp at hlen_le_depth; omega) ?_ ?_
                      · intro t _ ht
                        have hnode : walkCoins coins v t = walkPath v (bs_pre.take t) := by
                          rw [← walkPath_walkCoinsBits, htake t ht.le]
                        have hst_eq : walkCoinsState D j ε K_max L x₀ y coins v t =
                            walkState D j ε K_max L x₀ y v (BlockState.init L) (bs_pre.take t) := by
                          rw [walkCoinsState_eq, htake t ht.le]
                        have hns_t : BlockState.stopped (walkPath v (bs_pre.take t))
                            (walkState D j ε K_max L x y v (BlockState.init L) (bs_pre.take t)) =
                            false := by
                          have hlt : t < bs.length := by rw [hbs_eq]; simp; omega
                          have := hsp.1 t hlt
                          rwa [hbs_eq, List.take_append_of_le_length ht.le] at this
                        have hiB_t := walkState_bob_indep D j ε K_max L x₀ x y (bs_pre.take t) v
                          (BlockState.init L) (BlockState.init L) ⟨rfl, rfl, rfl⟩
                        have hnstB_t : BlockState.stoppedB (walkCoins coins v t)
                            (walkCoinsState D j ε K_max L x₀ y coins v t) = false := by
                          rw [hnode, hst_eq]
                          have h1 := (Bool.or_eq_false_iff.mp hns_t).2
                          rw [BlockState.stoppedB_eq] at h1 ⊢
                          rwa [hiB_t.1, hiB_t.2.1, hiB_t.2.2]
                        rw [Bool.or_eq_false_iff]
                        refine ⟨hnstB_t, ?_⟩
                        rw [bobSteepTrig_eq, hnode, hst_eq]
                        cases hB_t : (walkPath v (bs_pre.take t)).isBobNode
                        · simp
                        · simp only [Bool.true_and]
                          cases hsb_t : steepBit L
                              (ProtocolNode.bitB D j ε K_max y (walkPath v (bs_pre.take t)))
                              (ProtocolNode.refBit D (walkPath v (bs_pre.take t))) with
                          | none => rfl
                          | some bk =>
                            rcases bk with ⟨b_t, k_t⟩
                            by_cases hkEq : k_t = kStar
                            · subst hkEq
                              simp only [beq_self_eq_true, Bool.true_and, decide_eq_false_iff_not]
                              have hsplit_pre : bs_pre =
                                bs_pre.take t ++ bs_pre[t] :: bs_pre.drop (t + 1) := by
                                have h1 := (List.take_append_drop t bs_pre).symm
                                have h2 : bs_pre.drop t = bs_pre[t] :: bs_pre.drop (t + 1) :=
                                  List.drop_eq_getElem_cons ht
                                rwa [h2] at h1
                              have hlt_cB : (walkState D j ε K_max L x y v (BlockState.init L)
                                  (bs_pre.take t)).cB k_t < stPar.cB k_t := by
                                dsimp only [stPar]
                                conv_rhs => rw [hsplit_pre, walkState_append, walkState_cons]
                                have hinc : (walkState D j ε K_max L x y v (BlockState.init L)
                                    (bs_pre.take t)).cB k_t + 1 =
                                    (BlockState.step D j ε K_max L x y (walkPath v (bs_pre.take t))
                                      bs_pre[t] (walkState D j ε K_max L x y v (BlockState.init L)
                                        (bs_pre.take t))).cB k_t := by
                                  rw [BlockState.step_eq, hB_t]; simp [hsb_t]
                                have hmono := walkState_cB_mono D j ε K_max L x y k_t
                                  (bs_pre.drop (t + 1))
                                  (ProtocolNode.stepChild (walkPath v (bs_pre.take t)) bs_pre[t])
                                  (BlockState.step D j ε K_max L x y (walkPath v (bs_pre.take t))
                                    bs_pre[t] (walkState D j ε K_max L x y v (BlockState.init L)
                                      (bs_pre.take t)))
                                omega
                              rw [hiB_t.2.1, hfin_u_B.2.1]; omega
                            · simp [hkEq]
                      · have hnode : walkCoins coins v bs_pre.length = uPar := by
                          rw [← walkPath_walkCoinsBits, hcb]
                        have hst_eq : walkCoinsState D j ε K_max L x₀ y coins v bs_pre.length =
                            walkState D j ε K_max L x₀ y v (BlockState.init L) bs_pre := by
                          rw [walkCoinsState_eq, hcb]
                        have hiB := walkState_bob_indep D j ε K_max L x₀ x y bs_pre v
                          (BlockState.init L) (BlockState.init L) ⟨rfl, rfl, rfl⟩
                        rw [Bool.or_eq_true]; right
                        rw [bobSteepTrig_eq, hnode, hst_eq, huPar_B, hsb_star, hiB.2.1,
                          hfin_u_B.2.1]
                        simp; rfl
                    have hdA_gt : bs_pre.length < firstStop (fun t =>
                        BlockState.stoppedA (walkCoins coins v t)
                          (walkCoinsState D j ε K_max L x y₀ coins v t)) 0 p.depth := by
                      have hspecA := firstStop_spec (fun t =>
                        BlockState.stoppedA (walkCoins coins v t)
                          (walkCoinsState D j ε K_max L x y₀ coins v t)) 0 p.depth
                        ⟨p.depth, Nat.zero_le _, by omega, by
                          simp [BlockState.stoppedA_eq,
                            walkCoins_isLeaf_of_ge coins p.depth v
                              (ProtocolNode.remDepth_le_depth v)]⟩
                      by_contra hle
                      push Not at hle
                      set dA0 := firstStop (fun t =>
                        BlockState.stoppedA (walkCoins coins v t)
                          (walkCoinsState D j ε K_max L x y₀ coins v t)) 0 p.depth
                      have hnode : walkCoins coins v dA0 = walkPath v (bs_pre.take dA0) := by
                        rw [← walkPath_walkCoinsBits, htake dA0 hle]
                      have hst_eq : walkCoinsState D j ε K_max L x y₀ coins v dA0 =
                          walkState D j ε K_max L x y₀ v (BlockState.init L) (bs_pre.take dA0) := by
                        rw [walkCoinsState_eq, htake dA0 hle]
                      have hns : BlockState.stopped (walkPath v (bs_pre.take dA0))
                          (walkState D j ε K_max L x y v (BlockState.init L) (bs_pre.take dA0)) =
                          false := by
                        have hlt : dA0 < bs.length := by rw [hbs_eq]; simp; omega
                        have := hsp.1 dA0 hlt
                        rwa [hbs_eq, List.take_append_of_le_length hle] at this
                      have hiA := walkState_alice_indep D j ε K_max L x y₀ y (bs_pre.take dA0) v
                        (BlockState.init L) (BlockState.init L) ⟨rfl, rfl, rfl⟩
                      have hnstA : BlockState.stoppedA (walkCoins coins v dA0)
                          (walkCoinsState D j ε K_max L x y₀ coins v dA0) = false := by
                        rw [hnode, hst_eq]
                        have h1 := (Bool.or_eq_false_iff.mp hns).1
                        rw [BlockState.stoppedA_eq] at h1 ⊢
                        rwa [hiA.1, hiA.2.1, hiA.2.2]
                      rw [hspecA.1] at hnstA; cases hnstA
                    rw [hdB_eq]
                    have hnode : walkCoins coins v bs_pre.length = uPar := by
                      rw [← walkPath_walkCoinsBits, hcb]
                    have hst_eq : walkCoinsState D j ε K_max L x₀ y coins v bs_pre.length =
                        walkState D j ε K_max L x₀ y v (BlockState.init L) bs_pre := by
                      rw [walkCoinsState_eq, hcb]
                    have hiB := walkState_bob_indep D j ε K_max L x₀ x y bs_pre v
                      (BlockState.init L) (BlockState.init L) ⟨rfl, rfl, rfl⟩
                    refine ⟨hnode, hdA_gt, ?_, ?_, ?_⟩
                    · rw [hst_eq]; rw [BlockState.stoppedB_eq] at hstPar_B ⊢
                      rwa [hiB.1, hiB.2.1, hiB.2.2]
                    · rw [hst_eq, hiB.2.1, hfin_u_B.2.1]
                    · rw [hfin_u_B.2.1]; exact hcB_par_lt kStar
                rw [Finset.sum_congr rfl
                  (g := fun coins => if walkCoinsBits coins v bs_pre.length = bs_pre then
                    PMF.pi (ProtocolNode.refBit D) coins else 0)
                  (fun coins _ => by
                    by_cases h : walkCoinsBits coins v bs_pre.length = bs_pre <;>
                      simp [hcoins_iff coins, h, μCoins]),
                  prob_walkCoinsBits_eq D v bs_pre hnl_pre]
                have hsp_spec := steepBit_spec hsb_star
                have hprobB_eq : steepAccProbB D j ε K_max L x₀ v uPar kStar y =
                    stPar.rB * (ProtocolNode.bitB D j ε K_max y uPar bLast).toReal *
                      (2 : ℝ) ^ (kStar.1 + 1) / 16 := by
                  rw [steepAccProbB_eq, hsb_star, hfin_u_B.1]
                  refine min_eq_right ?_
                  have h2mul : (ProtocolNode.bitB D j ε K_max y uPar bLast).toReal *
                      (2 : ℝ) ^ (kStar.1 + 1) ≤ 2 := by
                    have hpow : (2 : ℝ) ^ (-(kStar.1 : ℤ)) * (2 : ℝ) ^ (kStar.1 + 1) = 2 := by
                      rw [← zpow_natCast (2 : ℝ) (kStar.1 + 1), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠
                        0)]
                      have : -(kStar.1 : ℤ) + ((kStar.1 + 1 : ℕ) : ℤ) = 1 := by omega
                      rw [this, zpow_one]
                    nlinarith [hsp_spec.2.2, pow_pos (by norm_num : (0 : ℝ) < 2) (kStar.1 + 1)]
                  have hrB0 : 0 ≤ stPar.rB :=
                    walkState_rB_nonneg D j ε K_max L x y bs_pre v _ (by simp)
                  nlinarith
                have hprobA_eq : regAccProbA D j ε K_max L y₀ v uPar x = stPar.rA / 16 := by
                  rw [regAccProbA_eq, hfin_u_A.1]; exact min_eq_right (by linarith)
                rw [hprobB_eq, hprobA_eq]
                have hrA0 : 0 ≤ stPar.rA :=
                  walkState_rA_nonneg D j ε K_max L x y bs_pre v _ (by simp)
                have hrB0 : 0 ≤ stPar.rB :=
                  walkState_rB_nonneg D j ε K_max L x y bs_pre v _ (by simp)
                have hpath_fac := pathStepProb_toReal_eq_ratios D j hε K_max L x y bs_pre v
                  (BlockState.init L)
                have hinitA : (BlockState.init L).rA = 1 := rfl
                have hinitB : (BlockState.init L).rB = 1 := rfl
                simp only [hinitA, hinitB, mul_one] at hpath_fac
                have hne_ref : pathRefProb D v bs_pre ≠ ⊤ := pathRefProb_ne_top D v bs_pre
                have hne_step : pathStepProb D j ε K_max x y v bs ≠ ⊤ :=
                  pathStepProb_ne_top D j ε K_max x y v bs
                rw [← ENNReal.ofReal_toReal hne_ref, ← ENNReal.ofReal_toReal hne_step,
                  show ((2 ^ (kStar.1 + 1) : ℕ) : ℝ≥0∞)⁻¹ =
                    ENNReal.ofReal (((2 : ℝ) ^ (kStar.1 + 1))⁻¹) by
                      rw [ENNReal.ofReal_inv_of_pos (by positivity),
                        ENNReal.ofReal_pow (by norm_num),
                        ENNReal.ofReal_ofNat]; norm_cast]
                rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
                  ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
                congr 1
                rw [hbs_eq, pathStepProb_append, pathStepProb_cons, pathStepProb_nil, mul_one,
                  ENNReal.toReal_mul, hpath_fac]
                have hsb_step : ProtocolNode.stepBit D j ε K_max x y uPar bLast =
                    ProtocolNode.bitB D j ε K_max y uPar bLast := by
                  simp [ProtocolNode.stepBit_eq, huPar_B]
                rw [hsb_step]
                dsimp only [stPar]
                have hpow_ne : (2 : ℝ) ^ (kStar.1 + 1) ≠ 0 := by positivity
                field_simp; ring
              · intro u _ hu_ne
                cases hsb : steepBit L (ProtocolNode.bitB D j ε K_max y u)
                  (ProtocolNode.refBit D u) with
                | none => rfl
                | some bk =>
                  rcases bk with ⟨bStar, k'⟩
                  dsimp only
                  split_ifs with h1
                  · rcases h1 with ⟨rfl, hB, hwEq⟩
                    rw [Finset.sum_eq_zero (fun coins _ => by
                      split_ifs with hc
                      · exfalso
                        obtain ⟨bs', hbs', _, hu_eq, _⟩ :=
                          hcoins_steepB_imp k' u bStar coins hsb hB hwEq hc.1 hc.2.1 hc.2.2.1
                        rw [hpb, hbs_eq] at hbs'
                        have hpre_eq : bs' = bs_pre :=
                          List.append_inj_left' (Option.some.inj hbs'.symm) rfl
                        subst hpre_eq
                        exact hu_ne hu_eq.symm
                      · rfl), zero_mul]
                  · rfl
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro k _ hk_ne
              refine Finset.sum_eq_zero fun u _ => ?_
              cases hsb : steepBit L (ProtocolNode.bitB D j ε K_max y u)
                (ProtocolNode.refBit D u) with
              | none => rfl
              | some bk =>
                rcases bk with ⟨bStar, k'⟩
                dsimp only
                split_ifs with h1
                · rcases h1 with ⟨rfl, hB, hwEq⟩
                  rw [Finset.sum_eq_zero (fun coins _ => by
                    split_ifs with hc
                    · exfalso
                      obtain ⟨bs', hbs', _, hu_eq, _⟩ :=
                        hcoins_steepB_imp k' u bStar coins hsb hB hwEq hc.1 hc.2.1 hc.2.2.1
                      rw [hpb, hbs_eq] at hbs'
                      have hpre_eq : bs' = bs_pre :=
                        List.append_inj_left' (Option.some.inj hbs'.symm) rfl
                      subst hpre_eq
                      have : u = uPar := hu_eq.symm
                      subst this
                      rw [hsb_star] at hsb; cases hsb; exact hk_ne rfl
                    · rfl), zero_mul]
                · rfl
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hnone_zero, zero_mul, zero_add, add_comm]
          rw [Finset.sum_eq_zero (fun k _ => Finset.sum_eq_zero fun u _ => by
            cases hsb : steepBit L (ProtocolNode.bitA D j ε K_max x u)
                (ProtocolNode.refBit D u) with
            | none => rfl
            | some bk =>
              rcases bk with ⟨bStar, k'⟩; dsimp only; split_ifs with h1
              · rcases h1 with ⟨rfl, hnotB, hwEq⟩
                rw [Finset.sum_eq_zero (fun coins _ => by
                  split_ifs with hc
                  · exfalso
                    obtain ⟨bs', hbs', _, hu_eq, _⟩ :=
                      hcoins_steepA_imp k' u bStar coins hsb hnotB hwEq hc.1 hc.2.1 hc.2.2.1
                    rw [hpb, hbs_eq] at hbs'
                    have hpre_eq : bs' = bs_pre :=
                      List.append_inj_left' (Option.some.inj hbs'.symm) rfl
                    subst hpre_eq
                    have : u = uPar := hu_eq.symm
                    subst this; simp [huPar_B] at hnotB
                  · rfl), zero_mul]
              · rfl), zero_add]
          exact hsB_eval
        · -- Case 3: Regular stopped node (`stEnd.steepA = false ∧ stEnd.steepB = false`)!
          have hsBF : stEnd.steepB = false := Bool.eq_false_iff.mpr hsB
          -- Evaluate `opt = none`!
          have hcoins_iff : ∀ coins : ProtocolNode p → Bool,
              (let dA := firstStop (fun t =>
                BlockState.stoppedA (walkCoins coins v t)
                  (walkCoinsState D j ε K_max L x y₀ coins v t)) 0 p.depth
               let dB := firstStop (fun t =>
                BlockState.stoppedB (walkCoins coins v t)
                  (walkCoinsState D j ε K_max L x₀ y coins v t)) 0 p.depth
               let d := min dA dB
               walkCoins coins v d = w ∧
                 (walkCoinsState D j ε K_max L x y₀ coins v d).steepA = false ∧
                 (walkCoinsState D j ε K_max L x₀ y coins v d).steepB = false) ↔
              walkCoinsBits coins v bs.length = bs := by
            intro coins
            constructor
            · intro hc
              obtain ⟨bs', hbs', _, hcb⟩ := hcoins_none_imp coins hc.1
              rw [hpb] at hbs'; cases hbs'
              have hd_eq := congrArg List.length hcb
              rw [walkCoinsBits_length] at hd_eq
              rwa [← hd_eq]
            · intro hcb
              have htake : ∀ t, t ≤ bs.length → walkCoinsBits coins v t = bs.take t :=
                fun t ht => by rw [← walkCoinsBits_take coins v ht, hcb]
              set dA := firstStop (fun t =>
                BlockState.stoppedA (walkCoins coins v t)
                  (walkCoinsState D j ε K_max L x y₀ coins v t)) 0 p.depth
              set dB := firstStop (fun t =>
                BlockState.stoppedB (walkCoins coins v t)
                  (walkCoinsState D j ε K_max L x₀ y coins v t)) 0 p.depth
              have hdA_ge : bs.length ≤ dA := by
                have hspecA := firstStop_spec (fun t =>
                  BlockState.stoppedA (walkCoins coins v t)
                    (walkCoinsState D j ε K_max L x y₀ coins v t)) 0 p.depth
                  ⟨p.depth, Nat.zero_le _, by omega, by
                    simp [BlockState.stoppedA_eq,
                      walkCoins_isLeaf_of_ge coins p.depth v (ProtocolNode.remDepth_le_depth v)]⟩
                by_contra hlt; push Not at hlt
                have hnode : walkCoins coins v dA = walkPath v (bs.take dA) := by
                  rw [← walkPath_walkCoinsBits, htake dA hlt.le]
                have hst_eq : walkCoinsState D j ε K_max L x y₀ coins v dA =
                    walkState D j ε K_max L x y₀ v (BlockState.init L) (bs.take dA) := by
                  rw [walkCoinsState_eq, htake dA hlt.le]
                have hns := hsp.1 dA hlt
                have hiA := walkState_alice_indep D j ε K_max L x y₀ y (bs.take dA) v
                  (BlockState.init L) (BlockState.init L) ⟨rfl, rfl, rfl⟩
                have hnstA : BlockState.stoppedA (walkCoins coins v dA)
                    (walkCoinsState D j ε K_max L x y₀ coins v dA) = false := by
                  rw [hnode, hst_eq]
                  have h1 := (Bool.or_eq_false_iff.mp hns).1
                  rw [BlockState.stoppedA_eq] at h1 ⊢
                  rwa [hiA.1, hiA.2.1, hiA.2.2]
                rw [hspecA.1] at hnstA; cases hnstA
              have hdB_ge : bs.length ≤ dB := by
                have hspecB := firstStop_spec (fun t =>
                  BlockState.stoppedB (walkCoins coins v t)
                    (walkCoinsState D j ε K_max L x₀ y coins v t)) 0 p.depth
                  ⟨p.depth, Nat.zero_le _, by omega, by
                    simp [BlockState.stoppedB_eq,
                      walkCoins_isLeaf_of_ge coins p.depth v (ProtocolNode.remDepth_le_depth v)]⟩
                by_contra hlt; push Not at hlt
                have hnode : walkCoins coins v dB = walkPath v (bs.take dB) := by
                  rw [← walkPath_walkCoinsBits, htake dB hlt.le]
                have hst_eq : walkCoinsState D j ε K_max L x₀ y coins v dB =
                    walkState D j ε K_max L x₀ y v (BlockState.init L) (bs.take dB) := by
                  rw [walkCoinsState_eq, htake dB hlt.le]
                have hns := hsp.1 dB hlt
                have hiB := walkState_bob_indep D j ε K_max L x₀ x y (bs.take dB) v
                  (BlockState.init L) (BlockState.init L) ⟨rfl, rfl, rfl⟩
                have hnstB : BlockState.stoppedB (walkCoins coins v dB)
                    (walkCoinsState D j ε K_max L x₀ y coins v dB) = false := by
                  rw [hnode, hst_eq]
                  have h1 := (Bool.or_eq_false_iff.mp hns).2
                  rw [BlockState.stoppedB_eq] at h1 ⊢
                  rwa [hiB.1, hiB.2.1, hiB.2.2]
                rw [hspecB.1] at hnstB; cases hnstB
              have hmin_eq : min dA dB = bs.length := by
                have hnode : walkCoins coins v bs.length = walkPath v bs := by
                  rw [← walkPath_walkCoinsBits, hcb]
                have hst_A_eq : walkCoinsState D j ε K_max L x y₀ coins v bs.length =
                    walkState D j ε K_max L x y₀ v (BlockState.init L) bs := by
                  rw [walkCoinsState_eq, hcb]
                have hst_B_eq : walkCoinsState D j ε K_max L x₀ y coins v bs.length =
                    walkState D j ε K_max L x₀ y v (BlockState.init L) bs := by
                  rw [walkCoinsState_eq, hcb]
                have hiA := walkState_alice_indep D j ε K_max L x y₀ y bs v (BlockState.init L)
                  (BlockState.init L) ⟨rfl, rfl, rfl⟩
                have hiB := walkState_bob_indep D j ε K_max L x₀ x y bs v (BlockState.init L)
                  (BlockState.init L) ⟨rfl, rfl, rfl⟩
                have hstop_end := hsp.2
                rcases Bool.or_eq_true_iff.mp hstop_end with hA_end | hB_end
                · have hAt : BlockState.stoppedA (walkCoins coins v bs.length)
                      (walkCoinsState D j ε K_max L x y₀ coins v bs.length) = true := by
                    rw [hnode, hst_A_eq]; rw [BlockState.stoppedA_eq] at hA_end ⊢
                    rwa [hiA.1, hiA.2.1, hiA.2.2]
                  have hdA_le : dA ≤ bs.length := by
                    have hspecA := firstStop_spec (fun t =>
                      BlockState.stoppedA (walkCoins coins v t)
                        (walkCoinsState D j ε K_max L x y₀ coins v t)) 0 p.depth
                      ⟨bs.length, Nat.zero_le _, by omega, hAt⟩
                    by_contra hgt; push Not at hgt
                    have := hspecA.2 bs.length (Nat.zero_le _) hgt
                    rw [hAt] at this; cases this
                  omega
                · have hBt : BlockState.stoppedB (walkCoins coins v bs.length)
                      (walkCoinsState D j ε K_max L x₀ y coins v bs.length) = true := by
                    rw [hnode, hst_B_eq]; rw [BlockState.stoppedB_eq] at hB_end ⊢
                    rwa [hiB.1, hiB.2.1, hiB.2.2]
                  have hdB_le : dB ≤ bs.length := by
                    have hspecB := firstStop_spec (fun t =>
                      BlockState.stoppedB (walkCoins coins v t)
                        (walkCoinsState D j ε K_max L x₀ y coins v t)) 0 p.depth
                      ⟨bs.length, Nat.zero_le _, by omega, hBt⟩
                    by_contra hgt; push Not at hgt
                    have := hspecB.2 bs.length (Nat.zero_le _) hgt
                    rw [hBt] at this; cases this
                  omega
              have hiA := walkState_alice_indep D j ε K_max L x y₀ y bs v (BlockState.init L)
                (BlockState.init L) ⟨rfl, rfl, rfl⟩
              have hiB := walkState_bob_indep D j ε K_max L x₀ x y bs v (BlockState.init L)
                (BlockState.init L) ⟨rfl, rfl, rfl⟩
              refine ⟨?_, ?_, ?_⟩
              · rw [hmin_eq, ← walkPath_walkCoinsBits, hcb, hw_eq_path]
              · rw [hmin_eq, walkCoinsState_eq, hcb, hiA.2.2]; exact hsAF
              · rw [hmin_eq, walkCoinsState_eq, hcb, hiB.2.2]; exact hsBF
          -- Now show `stEnd.rA ≤ 16` and `stEnd.rB ≤ 16`!
          have hrA_end_le : stEnd.rA ≤ 16 := by
            have hrA_par0 : 0 ≤ stPar.rA :=
              walkState_rA_nonneg D j ε K_max L x y bs_pre v _ (by simp)
            rw [hstEnd_eq, BlockState.step_eq]; dsimp only
            split_ifs with hB
            · cases steepBit L (ProtocolNode.bitB D j ε K_max y uPar)
                (ProtocolNode.refBit D uPar) <;>
                dsimp only <;> linarith
            · have hnot_sb : ∀ k : Fin L,
                  steepBit L (ProtocolNode.bitA D j ε K_max x uPar) (ProtocolNode.refBit D uPar) ≠
                    some (bLast, k) := fun k hk => by
                rw [hstEnd_eq, BlockState.step_eq] at hsAF; dsimp only at hsAF
                simp only [hB, hk] at hsAF; simp at hsAF
              have hsr := safeRatio_le_four_of_not_steep hε hL
                (bitA_clip_or_eq D j hε K_max x uPar) hnot_sb
              cases steepBit L (ProtocolNode.bitA D j ε K_max x uPar)
                  (ProtocolNode.refBit D uPar) <;>
                dsimp only <;> nlinarith [safeRatio_nonneg (ProtocolNode.bitA D j ε K_max x uPar)
                  (ProtocolNode.refBit D uPar) bLast]
          have hrB_end_le : stEnd.rB ≤ 16 := by
            have hrB_par0 : 0 ≤ stPar.rB :=
              walkState_rB_nonneg D j ε K_max L x y bs_pre v _ (by simp)
            rw [hstEnd_eq, BlockState.step_eq]; dsimp only
            split_ifs with hB
            · have hnot_sb : ∀ k : Fin L,
                  steepBit L (ProtocolNode.bitB D j ε K_max y uPar) (ProtocolNode.refBit D uPar) ≠
                    some (bLast, k) := fun k hk => by
                rw [hstEnd_eq, BlockState.step_eq] at hsBF; dsimp only at hsBF
                simp only [hB, ↓reduceIte, hk] at hsBF; simp at hsBF
              have hsr := safeRatio_le_four_of_not_steep hε hL
                (bitB_clip_or_eq D j hε K_max y uPar) hnot_sb
              cases steepBit L (ProtocolNode.bitB D j ε K_max y uPar)
                  (ProtocolNode.refBit D uPar) <;>
                dsimp only <;> nlinarith [safeRatio_nonneg (ProtocolNode.bitB D j ε K_max y uPar)
                  (ProtocolNode.refBit D uPar) bLast]
            · cases steepBit L (ProtocolNode.bitA D j ε K_max x uPar)
                (ProtocolNode.refBit D uPar) <;>
                dsimp only <;> linarith
          have hfin_w_A := finalState_alice_indep D j ε K_max L x y₀ y v w
          have hfin_w_B := finalState_bob_indep D j ε K_max L x₀ x y v w
          rw [hfin_w] at hfin_w_A hfin_w_B
          have hprobA : regAccProbA D j ε K_max L y₀ v w x = stEnd.rA / 16 := by
            rw [regAccProbA_eq, hfin_w_A.1]; exact min_eq_right (by linarith)
          have hprobB : regAccProbB D j ε K_max L x₀ v w y = stEnd.rB / 16 := by
            rw [regAccProbB_eq, hfin_w_B.1]; exact min_eq_right (by linarith)
          rw [Finset.sum_congr rfl
            (g := fun coins => if walkCoinsBits coins v bs.length = bs then
              PMF.pi (ProtocolNode.refBit D) coins else 0)
            (fun coins _ => by
              by_cases h : walkCoinsBits coins v bs.length = bs <;>
                simp [hcoins_iff coins, h]),
            prob_walkCoinsBits_eq D v bs hnl_bs, hprobA, hprobB]
          rw [Finset.sum_eq_zero (fun k _ => Finset.sum_eq_zero fun u _ => by
            cases hsb : steepBit L (ProtocolNode.bitB D j ε K_max y u)
                (ProtocolNode.refBit D u) with
            | none => rfl
            | some bk =>
              rcases bk with ⟨bStar, k'⟩; dsimp only; split_ifs with h1
              · rcases h1 with ⟨rfl, hB, hwEq⟩
                rw [Finset.sum_eq_zero (fun coins _ => by
                  split_ifs with hc
                  · exfalso
                    obtain ⟨bs', hbs', _, hu_eq, _⟩ :=
                      hcoins_steepB_imp k' u bStar coins hsb hB hwEq hc.1 hc.2.1 hc.2.2.1
                    rw [hpb, hbs_eq] at hbs'
                    have hpre_eq : bs' = bs_pre :=
                      List.append_inj_left' (Option.some.inj hbs'.symm) rfl
                    have hb_eq : bStar = bLast := List.singleton_injective
                      (List.append_inj_right' (Option.some.inj hbs'.symm) rfl)
                    subst hpre_eq; subst hb_eq
                    have : u = uPar := hu_eq.symm
                    subst this
                    rw [hstEnd_eq, BlockState.step_eq] at hsBF; dsimp only at hsBF
                    rw [hB] at hsBF; simp [hsb] at hsBF
                  · rfl), zero_mul]
              · rfl), zero_add]
          rw [Finset.sum_eq_zero (fun k _ => Finset.sum_eq_zero fun u _ => by
            cases hsb : steepBit L (ProtocolNode.bitA D j ε K_max x u)
                (ProtocolNode.refBit D u) with
            | none => rfl
            | some bk =>
              rcases bk with ⟨bStar, k'⟩; dsimp only; split_ifs with h1
              · rcases h1 with ⟨rfl, hnotB, hwEq⟩
                rw [Finset.sum_eq_zero (fun coins _ => by
                  split_ifs with hc
                  · exfalso
                    obtain ⟨bs', hbs', _, hu_eq, _⟩ :=
                      hcoins_steepA_imp k' u bStar coins hsb hnotB hwEq hc.1 hc.2.1 hc.2.2.1
                    rw [hpb, hbs_eq] at hbs'
                    have hpre_eq : bs' = bs_pre :=
                      List.append_inj_left' (Option.some.inj hbs'.symm) rfl
                    have hb_eq : bStar = bLast := List.singleton_injective
                      (List.append_inj_right' (Option.some.inj hbs'.symm) rfl)
                    subst hpre_eq; subst hb_eq
                    have : u = uPar := hu_eq.symm
                    subst this
                    rw [hstEnd_eq, BlockState.step_eq] at hsAF; dsimp only at hsAF
                    have huF : uPar.isBobNode = false := by simpa using hnotB
                    rw [huF] at hsAF; simp [hsb] at hsAF
                  · rfl), zero_mul]
              · rfl), add_zero]
          have hrA0 : 0 ≤ stEnd.rA :=
            walkState_rA_nonneg D j ε K_max L x y bs v _ (by simp)
          have hrB0 : 0 ≤ stEnd.rB :=
            walkState_rB_nonneg D j ε K_max L x y bs v _ (by simp)
          have hpath_fac := pathStepProb_toReal_eq_ratios D j hε K_max L x y bs v
            (BlockState.init L)
          have hinitA : (BlockState.init L).rA = 1 := rfl
          have hinitB : (BlockState.init L).rB = 1 := rfl
          simp only [hinitA, hinitB, mul_one] at hpath_fac
          have hne_ref : pathRefProb D v bs ≠ ⊤ := pathRefProb_ne_top D v bs
          have hne_step : pathStepProb D j ε K_max x y v bs ≠ ⊤ :=
            pathStepProb_ne_top D j ε K_max x y v bs
          rw [← ENNReal.ofReal_toReal hne_ref, ← ENNReal.ofReal_toReal hne_step,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          dsimp only [stEnd]
          rw [hpath_fac]; ring
    · -- `¬IsStoppedPath`: all 3 branches give `0`!
      simp only [hsp, ↓reduceIte, mul_zero]
      rw [Finset.sum_eq_zero (fun coins _ => by
        split_ifs with h
        · exfalso
          obtain ⟨bs', hbs', hsp', _⟩ := hcoins_none_imp coins h.1
          rw [hpb] at hbs'; cases hbs'; exact hsp hsp'
        · rfl), zero_mul, zero_add]
      refine add_eq_zero.mpr ⟨Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun u _ => ?_,
        Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun u _ => ?_⟩
      · cases hsb : steepBit L (ProtocolNode.bitB D j ε K_max y u) (ProtocolNode.refBit D u) with
        | none => rfl
        | some bk =>
          rcases bk with ⟨bStar, k'⟩; dsimp only; split_ifs with h1
          · rcases h1 with ⟨rfl, hB, hwEq⟩
            rw [Finset.sum_eq_zero (fun coins _ => by
              split_ifs with hc
              · exfalso
                obtain ⟨bs_pre, hbs, hsp', _, _⟩ :=
                  hcoins_steepB_imp k' u bStar coins hsb hB hwEq hc.1 hc.2.1 hc.2.2.1
                rw [hpb] at hbs; cases hbs; exact hsp hsp'
              · rfl), zero_mul]
          · rfl
      · cases hsb : steepBit L (ProtocolNode.bitA D j ε K_max x u) (ProtocolNode.refBit D u) with
        | none => rfl
        | some bk =>
          rcases bk with ⟨bStar, k'⟩; dsimp only; split_ifs with h1
          · rcases h1 with ⟨rfl, hnotB, hwEq⟩
            rw [Finset.sum_eq_zero (fun coins _ => by
              split_ifs with hc
              · exfalso
                obtain ⟨bs_pre, hbs, hsp', _, _⟩ :=
                  hcoins_steepA_imp k' u bStar coins hsb hnotB hwEq hc.1 hc.2.1 hc.2.2.1
                rw [hpb] at hbs; cases hbs; exact hsp hsp'
              · rfl), zero_mul]
          · rfl

/-- **Exact Convex Combination Law for `attemptKernel`**: on any non-leaf `v`, `attemptKernel`
stays at `v` with probability `1 - p_acc` and transitions via `blockDist v init` with probability
`p_acc = 1 / (256 * (2 * L + 1))`. -/
theorem attemptKernel_eq_convex {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) {ε : ℝ} (hε : ε < 1 / 2)
    (K_max : ℝ) {L : ℕ} (hL : (2 : ℝ) ^ (-(L : ℤ)) ≤ ε)
    (x₀ : X) (y₀ : Y) (x : X) (y : Y) {v : ProtocolNode p} (hv : v.isLeaf = false)
    (w : ProtocolNode p) :
    attemptKernel D j ε K_max L x₀ y₀ x y v w =
      (1 - ENNReal.ofReal (1 / (256 * (2 * (L : ℝ) + 1)))) * PMF.pure v w +
        ENNReal.ofReal (1 / (256 * (2 * (L : ℝ) + 1))) *
          blockDist D j ε K_max L x y v (BlockState.init L) w := by
  classical
  set pAcc : ℝ≥0∞ := ENNReal.ofReal (1 / (256 * (2 * (L : ℝ) + 1)))
  have hpAcc_le : pAcc ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by
      have hpos : (0 : ℝ) < 2 * (L : ℝ) + 1 := by positivity
      rw [div_le_one (by positivity)]; linarith)
  have hbd_v : blockDist D j ε K_max L x y v (BlockState.init L) v = 0 := by
    rw [PMF.apply_eq_zero_iff]
    intro hmem
    have hlt := (blockDist_support_remDepth_le D j ε K_max L x y v (BlockState.init L) hmem).2
      (by rw [BlockState.stopped_init_eq_isLeaf, hv]; decide)
    exact lt_irrefl _ hlt
  have hmap_some := attempt_prob_some_eq D j hε K_max hL x₀ y₀ x y hv
  have hnone_eq : ((attemptSeedPMF D j ε K_max L x₀ y₀).map
      (fun s => attemptStep D j ε K_max L x₀ y₀ s v x y)) none = 1 - pAcc := by
    have hsum1 := PMF.tsum_coe ((attemptSeedPMF D j ε K_max L x₀ y₀).map
      (fun s => attemptStep D j ε K_max L x₀ y₀ s v x y))
    rw [tsum_fintype, Fintype.sum_option] at hsum1
    simp_rw [hmap_some] at hsum1
    have hbd_sum : ∑ u : ProtocolNode p, blockDist D j ε K_max L x y v (BlockState.init L) u = 1 :=
      (tsum_fintype _).symm.trans (PMF.tsum_coe _)
    rw [← Finset.mul_sum, hbd_sum, mul_one] at hsum1
    have hne : pAcc ≠ ⊤ := ENNReal.ofReal_ne_top
    exact ENNReal.eq_sub_of_add_eq hne hsum1
  have hker_eq : attemptKernel D j ε K_max L x₀ y₀ x y v =
      ((attemptSeedPMF D j ε K_max L x₀ y₀).map
        (fun s => attemptStep D j ε K_max L x₀ y₀ s v x y)).map (fun o => o.getD v) := by
    rw [attemptKernel_eq, hv]; simp only [Bool.false_eq_true, ↓reduceIte, PMF.map_comp]; rfl
  rw [hker_eq, PMF.map_apply, tsum_fintype, Fintype.sum_option]
  simp only [Option.getD_none, Option.getD_some, hnone_eq]
  simp_rw [hmap_some]
  by_cases hwv : w = v
  · subst hwv
    simp only [↓reduceIte, PMF.pure_apply_self, mul_one, hbd_v, mul_zero, add_zero]
    rw [Finset.sum_eq_zero]
    · simp
    · intro u _
      by_cases hu : u = w
      · subst hu; simp [hbd_v]
      · simp [Ne.symm hu]
  · simp only [hwv, ↓reduceIte, PMF.pure_apply, mul_zero, zero_add]
    rw [Finset.sum_eq_single w]
    · simp only [↓reduceIte]; rfl
    · intro u _ hu; simp [Ne.symm hu]
    · intro h; exact absurd (Finset.mem_univ _) h


end DirectProductAttemptLaw

end Papers.arxiv_2411_03296
