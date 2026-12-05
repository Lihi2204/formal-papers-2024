module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuichi Hirahara, Zhenjian Lu, Mikito
   Nanashima, "Optimal Coding for Randomized Kolmogorov Complexity and Its Applications",
   arXiv:2409.12744, https://arxiv.org/abs/2409.12744. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12744.AvgHardnessPart2
import Papers.arxiv_2409_12744.ChernoffHash
import Papers.arxiv_2409_12744.Preliminaries
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal

/-!
# Average-Case Hardness of `rK^poly` (Part 3: `Lemma \ref{l:LP-OWF-cond}`)

This module proves `lemma_lpOwfCond` (`Lemma \ref{l:LP-OWF-cond}`, `sec_avghardness.tex:14-19`):
under the nonexistence of infinitely-often one-way functions, for every `λ ∈ [0, 1) ∩ ℚ`, a uniform
strict PPT search algorithm finds `(1 / (ell + 1))-rK^t_λ`-witnesses on `{0, 1}^n` with
`2^{-rK^t_λ(x)}`-weighted error at most `poly(n) / (k + 1)`.
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Crypto Cslib.Kolmogorov Cslib.Probability Cslib.Probability.PMF Cslib.BitString
  Filter Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

private theorem lpF_zeta_eq (cL : ℕ) (mLen : ℕ → ℕ → ℕ → ℕ → ℕ)
    (evalV : ((List Bool × List Bool) × ((ℕ × ℕ) × ℕ)) → List Bool → Bool)
    (seed : List Bool) :
    lpF cL mLen evalV seed =
      if seed.length.unpair.1 ==
          mLen seed.length.unpair.2.unpair.1.unpair.1
            seed.length.unpair.2.unpair.1.unpair.2
            seed.length.unpair.2.unpair.2.unpair.1
            seed.length.unpair.2.unpair.2.unpair.2 +
          (Nat.log 2 (seed.length.unpair.2.unpair.1.unpair.1 + cL) + 1) +
          (seed.length.unpair.2.unpair.1.unpair.1 + cL) +
          seed.length.unpair.2.unpair.1.unpair.2 &&
        mLen seed.length.unpair.2.unpair.1.unpair.1
            seed.length.unpair.2.unpair.1.unpair.2
            seed.length.unpair.2.unpair.2.unpair.1
            seed.length.unpair.2.unpair.2.unpair.2 +
          (Nat.log 2 (seed.length.unpair.2.unpair.1.unpair.1 + cL) + 1) +
          (seed.length.unpair.2.unpair.1.unpair.1 + cL) +
          seed.length.unpair.2.unpair.1.unpair.2 ≤ seed.length then
        (condRandRunFor
          (((seed.drop (mLen seed.length.unpair.2.unpair.1.unpair.1
              seed.length.unpair.2.unpair.1.unpair.2
              seed.length.unpair.2.unpair.2.unpair.1
              seed.length.unpair.2.unpair.2.unpair.2 +
              (Nat.log 2 (seed.length.unpair.2.unpair.1.unpair.1 + cL) + 1))).take
              (seed.length.unpair.2.unpair.1.unpair.1 + cL)).take
            (Cslib.BitString.boundedBinaryValue
              (seed.length.unpair.2.unpair.1.unpair.1 + cL)
              (((seed.drop (mLen seed.length.unpair.2.unpair.1.unpair.1
                seed.length.unpair.2.unpair.1.unpair.2
                seed.length.unpair.2.unpair.2.unpair.1
                seed.length.unpair.2.unpair.2.unpair.2)).take
                (Nat.log 2 (seed.length.unpair.2.unpair.1.unpair.1 + cL) + 1)).reverse)))
          []
          ((seed.drop (mLen seed.length.unpair.2.unpair.1.unpair.1
              seed.length.unpair.2.unpair.1.unpair.2
              seed.length.unpair.2.unpair.2.unpair.1
              seed.length.unpair.2.unpair.2.unpair.2 +
              (Nat.log 2 (seed.length.unpair.2.unpair.1.unpair.1 + cL) + 1) +
              (seed.length.unpair.2.unpair.1.unpair.1 + cL))).take
            seed.length.unpair.2.unpair.1.unpair.2)
          seed.length.unpair.2.unpair.1.unpair.2).elim [false] fun x =>
          if x.length == seed.length.unpair.2.unpair.1.unpair.1 &&
              evalV
                ((x,
                  (((seed.drop (mLen seed.length.unpair.2.unpair.1.unpair.1
                      seed.length.unpair.2.unpair.1.unpair.2
                      seed.length.unpair.2.unpair.2.unpair.1
                      seed.length.unpair.2.unpair.2.unpair.2 +
                      (Nat.log 2 (seed.length.unpair.2.unpair.1.unpair.1 + cL) + 1))).take
                      (seed.length.unpair.2.unpair.1.unpair.1 + cL)).take
                    (Cslib.BitString.boundedBinaryValue
                      (seed.length.unpair.2.unpair.1.unpair.1 + cL)
                      (((seed.drop (mLen seed.length.unpair.2.unpair.1.unpair.1
                        seed.length.unpair.2.unpair.1.unpair.2
                        seed.length.unpair.2.unpair.2.unpair.1
                        seed.length.unpair.2.unpair.2.unpair.2)).take
                        (Nat.log 2 (seed.length.unpair.2.unpair.1.unpair.1 + cL) + 1)).reverse)))),
                 ((seed.length.unpair.2.unpair.1.unpair.2,
                   seed.length.unpair.2.unpair.2.unpair.1),
                  seed.length.unpair.2.unpair.2.unpair.2))
                (seed.take (mLen seed.length.unpair.2.unpair.1.unpair.1
                  seed.length.unpair.2.unpair.1.unpair.2
                  seed.length.unpair.2.unpair.2.unpair.1
                  seed.length.unpair.2.unpair.2.unpair.2)) then
            lpEncodeY
              (seed.take (mLen seed.length.unpair.2.unpair.1.unpair.1
                seed.length.unpair.2.unpair.1.unpair.2
                seed.length.unpair.2.unpair.2.unpair.1
                seed.length.unpair.2.unpair.2.unpair.2))
              ((seed.drop (mLen seed.length.unpair.2.unpair.1.unpair.1
                seed.length.unpair.2.unpair.1.unpair.2
                seed.length.unpair.2.unpair.2.unpair.1
                seed.length.unpair.2.unpair.2.unpair.2)).take
                (Nat.log 2 (seed.length.unpair.2.unpair.1.unpair.1 + cL) + 1))
              x seed.length
          else [false]
      else [false] := by
  rw [lpF_eq]

/-- **Lemma (`l:LP-OWF-cond`, `sec_avghardness.tex:14-19`)**:
if infinitely-often one-way functions do not exist (`¬ ∃ F, IOOneWay F`), then for every rational
`lam ∈ [0, 1) ∩ ℚ`, there exist a polynomial time threshold `p0`, explicit uniform strict PPT
search algorithm `(seedLenA, evalA)`, and polynomial numerator `qNum` such that for all
`n, t, ell, k : ℕ` with `p0.eval n ≤ t`, with probability at least `1 - 1 / (k + 1)` over the seed
`r_A` of `A`,
$$\sum_{x \in \{0, 1\}^n} 2^{-\mathsf{rK}^t_\lambda(x)} \cdot
  1_{[A(x, 1^t, 1^\ell, 1^k; r_A) \notin \lambda\text{-Search-MINrKT}(x, 1^t, 1^\ell)]}
  \le \frac{q_{\mathrm{num}}(n)}{k + 1}.$$ -/
theorem lemma_lpOwfCond
    (hnoIO : ¬ ∃ F : List Bool → List Bool, IOOneWay F)
    (lam : ℚ) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    ∃ (p0 : Polynomial ℕ)
      (seedLenA : ℕ → ℕ → ℕ → ℕ → ℕ)
      (evalA : (((List Bool × ℕ) × ℕ) × ℕ) → List Bool → List Bool)
      (qNum : Polynomial ℕ),
      (∀ m, m + 1 ≤ p0.eval m) ∧ Monotone p0.eval ∧
      ComputableInPolyTime (fun a : (ℕ × ℕ) × (ℕ × ℕ) => seedLenA a.1.1 a.1.2 a.2.1 a.2.2)
        (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encUnary ∧
      ComputableInPolyTime (fun ar => evalA ar.1 ar.2)
        (encPair (encPair (encPair (encPair encBits encUnary) encUnary) encUnary) encBits)
        encBits ∧
      (∀ x t ell k r,
        evalA (((x, t), ell), k) r =
          evalA (((x, t), ell), k) (r.take (seedLenA x.length t ell k))) ∧
      IsPPTOn (encPair (encPair (encPair encBits encUnary) encUnary) encUnary) encBits
        (fun a =>
          (evalA a ·) <$> BitString.sampleList (seedLenA a.1.1.1.length a.1.1.2 a.1.2 a.2)) ∧
      ∀ n t ell k : ℕ, p0.eval n ≤ t →
        1 - 1 / ((k + 1 : ℕ) : ℝ) ≤
          (((BitString.uniformList (seedLenA n t ell k)).map fun rA =>
            @decide (∑ x : BitString n,
              (@ite ℝ (¬ IsRKWitness (lam : ℝ) (1 / ((ell + 1 : ℕ) : ℝ)) t (List.ofFn x)
                  (evalA (((List.ofFn x, t), ell), k) rA))
                (@instDecidableNot _ (Classical.propDecidable _))
                ((2 : ℝ) ^ (-(rkAt (lam : ℝ) t (List.ofFn x)).toNat : ℤ)) 0) ≤
              ((qNum.eval n : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))
              (Classical.propDecidable _)) true).toReal := by
  classical
  by_cases hlam_zero : lam = 0
  · subst hlam_zero
    let p0 : Polynomial ℕ := Polynomial.X + Polynomial.C 1
    let seedLenA : ℕ → ℕ → ℕ → ℕ → ℕ := fun _ _ _ _ => 0
    let evalA : (((List Bool × ℕ) × ℕ) × ℕ) → List Bool → List Bool := fun _ _ => []
    have hcount_in : ComputableInPolyTime
        (fun a : ((List Bool × ℕ) × ℕ) × ℕ => seedLenA a.1.1.1.length a.1.1.2 a.1.2 a.2)
        (encPair (encPair (encPair encBits encUnary) encUnary) encUnary) encUnary :=
      ComputableInPolyTime.const 0
    refine ⟨p0, seedLenA, evalA, Polynomial.C 1,
      fun m => by simp [p0], fun a b hab => by simp [p0]; omega,
      ComputableInPolyTime.const 0, ComputableInPolyTime.const [],
      fun _ _ _ _ _ => rfl,
      IsPPTOn.of_seeded hcount_in (ComputableInPolyTime.const []),
      fun n t ell k _ => ?_⟩
    have hwit : ∀ x : BitString n,
        IsRKWitness ((0 : ℚ) : ℝ) (1 / ((ell + 1 : ℕ) : ℝ)) t (List.ofFn x) [] := by
      intro x
      refine ⟨by simp, ?_⟩
      simp only [Rat.cast_zero, zero_sub]
      linarith [show (0 : ℝ) ≤ 1 / ((ell + 1 : ℕ) : ℝ) by positivity,
        randProb_nonneg [] [] t (List.ofFn x)]
    have hsum0 :
        ∑ x : BitString n,
          (if ¬ IsRKWitness ((0 : ℚ) : ℝ) (1 / ((ell + 1 : ℕ) : ℝ)) t (List.ofFn x) [] then
            (2 : ℝ) ^ (-(rkAt ((0 : ℚ) : ℝ) t (List.ofFn x)).toNat : ℤ)
          else 0) ≤
          ((((Polynomial.C 1 : Polynomial ℕ).eval n : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ) := by
      simp only [hwit, not_true_eq_false, ↓reduceIte, Finset.sum_const_zero]
      positivity
    have htrue_map :
        (((BitString.uniformList (seedLenA n t ell k)).map fun rA =>
          decide (∑ x : BitString n,
            (if ¬ IsRKWitness ((0 : ℚ) : ℝ) (1 / ((ell + 1 : ℕ) : ℝ)) t (List.ofFn x)
                (evalA (((List.ofFn x, t), ell), k) rA) then
              (2 : ℝ) ^ (-(rkAt ((0 : ℚ) : ℝ) t (List.ofFn x)).toNat : ℤ)
            else 0) ≤
            ((((Polynomial.C 1 : Polynomial ℕ).eval n : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ)))
          true).toReal = 1 := by
      simp only [seedLenA, evalA, hsum0, decide_true]
      rw [show (fun _ : List Bool => true) = Function.const _ true from rfl,
        PMF.map_const, PMF.pure_apply_self, ENNReal.toReal_one]
    rw [htrue_map]
    linarith [show (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) by positivity]
  · have hlam_pos_q : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hlam_zero)
    have hlam_pos : (0 : ℝ) < lam := Rat.cast_pos.mpr hlam_pos_q
    obtain ⟨pL, cL, hpL_ge, hpL_mono, hlen_rk⟩ := exists_condRKAt_le_length_add
    obtain ⟨mLen, evalV, hmLen_poly, hevalV_poly, _, _, hV_good⟩ :=
      lemma_validVerifier_pad cL lam hlam0 hlam1
    let f : List Bool → List Bool := lpF cL mLen evalV
    have hf_poly : ComputableInPolyTime f encBits encBits := lpF_poly cL hmLen_poly hevalV_poly
    let qInv : Polynomial ℕ := Polynomial.C 8 * (Polynomial.X + Polynomial.C 1) ^ 2
    have hqInv_pos : ∀ N, 0 < qInv.eval N := fun N => by
      simp only [qInv, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X]
      positivity
    obtain ⟨Inv, hInv_ppt, hInv_ev⟩ :=
      exists_ppt_inverter_eventually_of_not_ioOneWay hnoIO hf_poly hqInv_pos
    rw [Filter.eventually_atTop] at hInv_ev
    obtain ⟨N₀, hN₀⟩ := hInv_ev
    obtain ⟨cI, dI, evalInv, hevalInv, _, hlawInv⟩ :=
      IsPPTOn.exists_total_seeded_evaluator hInv_ppt.on
    let seedLenA : ℕ → ℕ → ℕ → ℕ → ℕ := lpSeedLenA cL N₀ cI dI mLen
    let evalA : (((List Bool × ℕ) × ℕ) × ℕ) → List Bool → List Bool :=
      lpEvalA cL N₀ cI dI mLen evalInv f
    have hseedLenA_poly := lpSeedLenA_poly cL N₀ cI dI mLen hmLen_poly
    have hevalA_poly := lpEvalA_poly cL N₀ cI dI hmLen_poly hevalInv hf_poly
    have hseedA_in : ComputableInPolyTime
        (fun a : ((List Bool × ℕ) × ℕ) × ℕ => seedLenA a.1.1.1.length a.1.1.2 a.1.2 a.2)
        (encPair (encPair (encPair encBits encUnary) encUnary) encUnary) encUnary := by
      let encInA := encPair (encPair (encPair encBits encUnary) encUnary) encUnary
      have hn : ComputableInPolyTime (fun a : ((List Bool × ℕ) × ℕ) × ℕ => a.1.1.1.length)
          encInA encUnary := ComputableInPolyTime.length_bits.comp (by fun_prop)
      have ht : ComputableInPolyTime (fun a : ((List Bool × ℕ) × ℕ) × ℕ => a.1.1.2)
          encInA encUnary := by fun_prop
      have hell : ComputableInPolyTime (fun a : ((List Bool × ℕ) × ℕ) × ℕ => a.1.2)
          encInA encUnary := by fun_prop
      have hk : ComputableInPolyTime (fun a : ((List Bool × ℕ) × ℕ) × ℕ => a.2)
          encInA encUnary := by fun_prop
      exact hseedLenA_poly.comp ((hn.prod ht).prod (hell.prod hk))
    have hPPT_A : IsPPTOn (encPair (encPair (encPair encBits encUnary) encUnary) encUnary) encBits
        (fun a => (evalA a ·) <$> BitString.sampleList (seedLenA a.1.1.1.length a.1.1.2 a.1.2 a.2))
          :=
      IsPPTOn.of_seeded hseedA_in hevalA_poly
    let qNum : Polynomial ℕ :=
      Polynomial.C (lam.den) * (Polynomial.X + Polynomial.C (cL + 1))
    refine ⟨pL, seedLenA, evalA, qNum, hpL_ge, hpL_mono, hseedLenA_poly, hevalA_poly,
      lpEvalA_take cL N₀ cI dI mLen evalInv f, hPPT_A, fun n t ell k ht => ?_⟩
    set k' : ℕ := max k (N₀ + 5)
    set tV : ℕ := mLen n t ell k'
    set width : ℕ := Nat.log 2 (n + cL) + 1
    set progCap : ℕ := n + cL
    set usedLen : ℕ := lpUsedLen cL mLen n t ell k'
    set N : ℕ := lpTagCode cL mLen n t ell k'
    set invL : ℕ := lpInvLen cI dI N
    have hk'_ge_k : k ≤ k' := le_max_left _ _
    have hk'_ge_5 : 5 ≤ k' := le_trans (by omega) (le_max_right k (N₀ + 5))
    have hN_ge_N0 : N₀ ≤ N := le_trans (by omega) (k'_le_lpTagCode cL mLen n t ell k')
    have hk'_le_N : k' ≤ N := k'_le_lpTagCode cL mLen n t ell k'
    have hused_le_N : usedLen ≤ N := lpUsedLen_le_lpTagCode cL mLen n t ell k'
    have hInv_N := hN₀ N hN_ge_N0
    have hgood_rV_prob :
        1 - 1 / (2 : ℝ) ^ k' ≤
          (((BitString.uniformList tV).map fun rV =>
            decide (∀ x : List Bool, x.length = n → ∀ p : List Bool, p.length ≤ 2 * n + cL →
              ((lam : ℝ) ≤ randProb p [] t x → evalV ((x, p), ((t, ell), k')) rV = true) ∧
              (randProb p [] t x < (lam : ℝ) - 1 / ((ell + 1 : ℕ) : ℝ) →
                evalV ((x, p), ((t, ell), k')) rV = false))) true).toReal :=
      hV_good n t ell k'
    have hV_err_bound : (1 : ℝ) / (2 : ℝ) ^ k' ≤ 1 / (2 * ((k' + 1 : ℕ) : ℝ)) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have h2_pow : ∀ m : ℕ, 3 ≤ m → 2 * (m + 1) ≤ 2 ^ m := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
          rcases le_or_gt m 2 with hm2 | hm2
          · interval_cases m <;> omega
          · have := ih hm2
            rw [pow_succ']
            omega
      exact_mod_cast h2_pow k' (by omega)
    let isGoodRV (rV : List Bool) : Bool :=
      decide (∀ x : List Bool, x.length = n → ∀ p : List Bool, p.length ≤ 2 * n + cL →
        ((lam : ℝ) ≤ randProb p [] t x → evalV ((x, p), ((t, ell), k')) rV = true) ∧
        (randProb p [] t x < (lam : ℝ) - 1 / ((ell + 1 : ℕ) : ℝ) →
          evalV ((x, p), ((t, ell), k')) rV = false))
    have hinv_fail_avg :
        (((BitString.uniformList N).bind fun seed =>
          (BitString.uniformList invL).map fun rInv =>
            decide (f (evalInv (N, f seed) rInv) ≠ f seed)) true).toReal ≤
          1 / ((8 * (k' + 1) ^ 2 : ℕ) : ℝ) := by
      have hgame_eq :
          ProbComp.eval (inversionGame f Inv N) =
            (BitString.uniformList N).bind fun seed =>
              (BitString.uniformList invL).map fun rInv =>
                decide (f (evalInv (N, f seed) rInv) = f seed) := by
        simp only [inversionGame, inversionExperiment, ProbComp.eval_bind,
          BitString.eval_sampleList, ProbComp.eval_pure]
        refine PMF.bind_congr_on_support _ _ _ fun seed hseed => ?_
        have hseed_len : seed.length = N := BitString.length_of_mem_support_uniformList hseed
        have hy_len : (f seed).length ≤ 5 * N + 9 := by
          dsimp only [f]
          rw [lpF_zeta_eq]
          split_ifs with hcond
          · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
            set n_s := seed.length.unpair.2.unpair.1.unpair.1
            set t_s := seed.length.unpair.2.unpair.1.unpair.2
            set ell_s := seed.length.unpair.2.unpair.2.unpair.1
            set k'_s := seed.length.unpair.2.unpair.2.unpair.2
            set tV_s := mLen n_s t_s ell_s k'_s
            set width_s := Nat.log 2 (n_s + cL) + 1
            cases hcond_run : condRandRunFor _ [] _ t_s with
            | none => simp
            | some xs =>
              simp only [Option.elim_some]
              split_ifs with hxs
              · simp only [Bool.and_eq_true, beq_iff_eq] at hxs
                have hused_le_N : tV_s + width_s + (n_s + cL) + t_s ≤ N := by
                  rw [← hseed_len]; exact hcond.2
                have hlen_sum : tV_s + width_s + xs.length ≤ N := by
                  rw [hxs.1]; omega
                rw [hseed_len]
                exact length_lpEncodeY_le (List.length_take_le _ _) (List.length_take_le _ _)
                  le_rfl hlen_sum
              · simp
          · simp
        have hinv_bound : cI * ((encPair encUnary encBits (N, f seed)).length + 1) ^ dI ≤ invL := by
          simp only [invL, lpInvLen_eq, length_encPair, encUnary_apply, List.length_replicate,
            encBits_apply]
          exact Nat.mul_le_mul_left cI (Nat.pow_le_pow_left (by omega) dI)
        rw [hlawInv (N, f seed) invL hinv_bound, PMF.bind_map]
        ext b
        simp only [PMF.bind_apply, PMF.map_apply, PMF.pure_apply, Function.comp_def]
        refine tsum_congr fun rInv => ?_
        rw [Bool.eq_iff_iff.mpr (beq_iff_eq.trans decide_eq_true_iff.symm)]
        split_ifs <;> simp
      have hnot_eq :
          (((BitString.uniformList N).bind fun seed =>
            (BitString.uniformList invL).map fun rInv =>
              decide (f (evalInv (N, f seed) rInv) ≠ f seed)) true).toReal =
          1 - (Game.succProbability (ProbComp.eval (inversionGame f Inv N)) : ℝ) := by
        rw [Game.succProbability, hgame_eq]
        have hcompl :
            (BitString.uniformList N).bind (fun seed =>
              (BitString.uniformList invL).map fun rInv =>
                decide (f (evalInv (N, f seed) rInv) ≠ f seed)) =
            ((BitString.uniformList N).bind fun seed =>
              (BitString.uniformList invL).map fun rInv =>
                decide (f (evalInv (N, f seed) rInv) = f seed)).map Bool.not := by
          rw [PMF.map_bind]
          refine PMF.bind_congr_on_support _ _ _ fun seed _ => ?_
          rw [PMF.map_comp]
          congr 1 with rInv : 1
        rw [hcompl, Probability.PMF.map_not_true,
          ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top, ENNReal.toReal_one]
        simp
        rfl
      rw [hnot_eq]
      have hq_ge : 8 * (k' + 1) ^ 2 ≤ qInv.eval N := by
        simp only [qInv, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X]
        exact Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 2)
      have hinv_q : 1 / ((qInv.eval N : ℕ) : ℝ) ≤ 1 / ((8 * (k' + 1) ^ 2 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hq_ge)
      linarith [hInv_N, hinv_q]
    let tailLen : ℕ := width + progCap + t
    have hused_split : usedLen = tV + tailLen := by
      simp [usedLen, lpUsedLen_eq, tailLen, width, progCap]; omega
    let stepSeed (rV rest : List Bool) : List Bool :=
      rV ++ rest ++ List.replicate (N - usedLen) false
    have hf_step : ∀ rV ∈ (BitString.uniformList tV).support,
        ∀ rest ∈ (BitString.uniformList tailLen).support,
        ∀ back ∈ (BitString.uniformList (N - usedLen)).support,
          f (rV ++ rest ++ back) = f (stepSeed rV rest) := by
      intro rV hrV rest hrest back hback
      have hrV_len := BitString.length_of_mem_support_uniformList hrV
      have hrest_len := BitString.length_of_mem_support_uniformList hrest
      have hback_len := BitString.length_of_mem_support_uniformList hback
      have hlen1 : (rV ++ rest ++ back).length = N := by
        simp only [List.length_append, hrV_len, hrest_len, hback_len]
        omega
      have hlen2 : (stepSeed rV rest).length = N := by
        simp only [stepSeed, List.length_append, List.length_replicate, hrV_len, hrest_len]
        omega
      have hmeta : N.unpair = (usedLen, lpMetaCode n t ell k') :=
        Nat.unpair_pair usedLen (lpMetaCode n t ell k')
      have hm1 : (lpMetaCode n t ell k').unpair = (Nat.pair n t, Nat.pair ell k') :=
        Nat.unpair_pair _ _
      have hm2 : (Nat.pair n t).unpair = (n, t) := Nat.unpair_pair _ _
      have hm3 : (Nat.pair ell k').unpair = (ell, k') := Nat.unpair_pair _ _
      have hw_tail : width ≤ rest.length := by rw [hrest_len]; simp [tailLen]; omega
      have hwp_tail : width + progCap ≤ rest.length := by rw [hrest_len]; simp [tailLen]
      have hdrop_tail : t ≤ (rest.drop (width + progCap)).length := by
        rw [List.length_drop, hrest_len]; simp [tailLen]
      have hdrop_w : progCap ≤ (rest.drop width).length := by
        rw [List.length_drop, hrest_len]; simp [tailLen]; omega
      have hrV_eq : (rV ++ rest ++ back).take tV = rV := by
        rw [List.append_assoc, List.take_left' hrV_len]
      have hrV_eq2 : (stepSeed rV rest).take tV = rV := by
        dsimp only [stepSeed]
        rw [List.append_assoc, List.take_left' hrV_len]
      have hiBits_eq : ((rV ++ rest ++ back).drop tV).take width = rest.take width := by
        rw [List.append_assoc, List.drop_left' hrV_len, List.take_append_of_le_length hw_tail]
      have hiBits_eq2 : ((stepSeed rV rest).drop tV).take width = rest.take width := by
        dsimp only [stepSeed]
        rw [List.append_assoc, List.drop_left' hrV_len, List.take_append_of_le_length hw_tail]
      have hprogFull_eq : ((rV ++ rest ++ back).drop (tV + width)).take progCap =
          (rest.drop width).take progCap := by
        rw [List.append_assoc, ← List.drop_drop, List.drop_left' hrV_len,
          List.drop_append_of_le_length hw_tail, List.take_append_of_le_length hdrop_w]
      have hprogFull_eq2 : ((stepSeed rV rest).drop (tV + width)).take progCap =
          (rest.drop width).take progCap := by
        dsimp only [stepSeed]
        rw [List.append_assoc, ← List.drop_drop, List.drop_left' hrV_len,
          List.drop_append_of_le_length hw_tail, List.take_append_of_le_length hdrop_w]
      have hrP_eq : ((rV ++ rest ++ back).drop (tV + width + progCap)).take t =
          (rest.drop (width + progCap)).take t := by
        rw [List.append_assoc, add_assoc tV width progCap, ← List.drop_drop,
          List.drop_left' hrV_len, List.drop_append_of_le_length hwp_tail,
          List.take_append_of_le_length hdrop_tail]
      have hrP_eq2 : ((stepSeed rV rest).drop (tV + width + progCap)).take t =
          (rest.drop (width + progCap)).take t := by
        dsimp only [stepSeed]
        rw [List.append_assoc, add_assoc tV width progCap, ← List.drop_drop,
          List.drop_left' hrV_len, List.drop_append_of_le_length hwp_tail,
          List.take_append_of_le_length hdrop_tail]
      dsimp only [f]
      rw [lpF_zeta_eq, lpF_zeta_eq]
      rw [hlen1, hlen2, hmeta, hm1, hm2, hm3]
      dsimp only
      change (if (usedLen == usedLen && usedLen ≤ N) then _ else [false]) =
        (if (usedLen == usedLen && usedLen ≤ N) then _ else [false])
      rw [hrV_eq, hrV_eq2, hiBits_eq, hiBits_eq2, hprogFull_eq, hprogFull_eq2, hrP_eq, hrP_eq2]
    let failOn (rV rInv rest : List Bool) : Bool :=
      decide (f (evalInv (N, f (stepSeed rV rest)) rInv) ≠ f (stepSeed rV rest))
    have havg_rewrite :
        (((BitString.uniformList tV).bind fun rV =>
          (BitString.uniformList invL).bind fun rInv =>
            (BitString.uniformList tailLen).map fun rest => failOn rV rInv rest) true).toReal ≤
          1 / ((8 * (k' + 1) ^ 2 : ℕ) : ℝ) := by
      have hN_split : BitString.uniformList N =
          (BitString.uniformList usedLen).bind fun front =>
            (BitString.uniformList (N - usedLen)).map (front ++ ·) := by
        conv_lhs => rw [show N = usedLen + (N - usedLen) by omega]
        exact BitString.uniformList_add usedLen (N - usedLen)
      have hused_split_pmf : BitString.uniformList usedLen =
          (BitString.uniformList tV).bind fun rV =>
            (BitString.uniformList tailLen).map (rV ++ ·) := by
        conv_lhs => rw [hused_split]
        exact BitString.uniformList_add tV tailLen
      have hpmf_eq :
          ((BitString.uniformList N).bind fun seed =>
            (BitString.uniformList invL).map fun rInv =>
              decide (f (evalInv (N, f seed) rInv) ≠ f seed)) =
          ((BitString.uniformList tV).bind fun rV =>
            (BitString.uniformList invL).bind fun rInv =>
              (BitString.uniformList tailLen).map fun rest => failOn rV rInv rest) := by
        rw [hN_split, PMF.bind_bind, hused_split_pmf, PMF.bind_bind]
        refine PMF.bind_congr_on_support _ _ _ fun rV hrV => ?_
        rw [PMF.bind_map]
        dsimp only [Function.comp_def]
        have hstep_inner :
            ((BitString.uniformList tailLen).bind fun rest =>
              ((BitString.uniformList (N - usedLen)).map (fun back => (rV ++ rest) ++ back)).bind
                fun seed => (BitString.uniformList invL).map fun rInv =>
                  decide (f (evalInv (N, f seed) rInv) ≠ f seed)) =
            ((BitString.uniformList tailLen).bind fun rest =>
              (BitString.uniformList invL).map fun rInv => failOn rV rInv rest) := by
          refine PMF.bind_congr_on_support _ _ _ fun rest hrest => ?_
          rw [PMF.bind_map]
          dsimp only [Function.comp_def]
          calc (BitString.uniformList (N - usedLen)).bind (fun back =>
                (BitString.uniformList invL).map fun rInv =>
                  decide (f (evalInv (N, f (rV ++ rest ++ back)) rInv) ≠
                    f (rV ++ rest ++ back)))
              = (BitString.uniformList (N - usedLen)).bind (fun _ =>
                  (BitString.uniformList invL).map fun rInv => failOn rV rInv rest) := by
                refine PMF.bind_congr_on_support _ _ _ fun back hback => ?_
                refine congrArg (fun g => PMF.map g (BitString.uniformList invL))
                  (funext fun rInv => ?_)
                dsimp only [failOn]
                rw [hf_step rV hrV rest hrest back hback]
            _ = (BitString.uniformList invL).map fun rInv => failOn rV rInv rest :=
                PMF.bind_const _ _
        rw [hstep_inner]
        change ((BitString.uniformList tailLen).bind fun rest =>
            (BitString.uniformList invL).bind fun rInv => PMF.pure (failOn rV rInv rest)) =
          ((BitString.uniformList invL).bind fun rInv =>
            (BitString.uniformList tailLen).bind fun rest => PMF.pure (failOn rV rInv rest))
        exact PMF.bind_comm _ _ _
      rwa [← hpmf_eq]
    let pInvBad (rV rInv : List Bool) : Bool :=
      decide ((1 : ℝ) / (4 * ((k' + 1 : ℕ) : ℝ)) ≤
        (((BitString.uniformList tailLen).map fun rest => failOn rV rInv rest) true).toReal)
    let joint : PMF (List Bool × List Bool) :=
      (BitString.uniformList tV).bind fun rV =>
        (BitString.uniformList invL).map fun rInv => (rV, rInv)
    have hbad_inv_prob :
        ((joint.map fun q => pInvBad q.1 q.2) true).toReal ≤
          1 / (2 * ((k' + 1 : ℕ) : ℝ)) := by
      let ε₁ : ℝ := 1 / (4 * ((k' + 1 : ℕ) : ℝ))
      have hε₁_pos : 0 < ε₁ := by positivity
      have hmark_enn :
          ENNReal.ofReal ε₁ * (joint.map fun q => pInvBad q.1 q.2) true ≤
            ENNReal.ofReal (1 / ((8 * (k' + 1) ^ 2 : ℕ) : ℝ)) := by
        have hbind_eq :
            (joint.bind fun q => (BitString.uniformList tailLen).map fun rest =>
              failOn q.1 q.2 rest) =
            ((BitString.uniformList tV).bind fun rV =>
              (BitString.uniformList invL).bind fun rInv =>
                (BitString.uniformList tailLen).map fun rest => failOn rV rInv rest) := by
          simp only [joint, PMF.bind_bind, PMF.bind_map]
          rfl
        have hsum_le :
            ENNReal.ofReal ε₁ * (joint.map fun q => pInvBad q.1 q.2) true ≤
              (joint.bind fun q => (BitString.uniformList tailLen).map fun rest =>
                failOn q.1 q.2 rest) true := by
          rw [PMF.map_apply, ← ENNReal.tsum_mul_left, PMF.bind_apply]
          refine tsum_le_tsum fun q => ?_
          by_cases hq : pInvBad q.1 q.2 = true
          · simp only [hq, ↓reduceIte]
            have hle_real : ε₁ ≤
                (((BitString.uniformList tailLen).map fun rest =>
                  failOn q.1 q.2 rest) true).toReal := by
              simpa [pInvBad, ε₁] using hq
            have hle_enn : ENNReal.ofReal ε₁ ≤
                ((BitString.uniformList tailLen).map fun rest => failOn q.1 q.2 rest) true :=
              ENNReal.ofReal_le_of_le_toReal hle_real
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left hle_enn bot_le
          · simp [Bool.eq_false_iff.mpr hq]
        have havg_enn :
            (joint.bind fun q => (BitString.uniformList tailLen).map fun rest =>
              failOn q.1 q.2 rest) true ≤
            ENNReal.ofReal (1 / ((8 * (k' + 1) ^ 2 : ℕ) : ℝ)) := by
          rw [hbind_eq]
          exact ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) (by positivity) |>.mpr
            havg_rewrite
        exact hsum_le.trans havg_enn
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmark_enn
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε₁_pos.le,
        ENNReal.toReal_ofReal (by positivity)] at hto
      have hdiv := (le_div_iff₀' hε₁_pos).mpr hto
      have hrhs_eq :
          (1 / ((8 * (k' + 1) ^ 2 : ℕ) : ℝ)) / ε₁ = 1 / (2 * ((k' + 1 : ℕ) : ℝ)) := by
        dsimp only [ε₁]
        push_cast
        have hk'1 : ((k' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hk'1]
        ring
      exact hdiv.trans_eq hrhs_eq
    let pairBad (rV rInv : List Bool) : Bool := !isGoodRV rV || pInvBad rV rInv
    have hpairBad_prob :
        ((joint.map fun q => pairBad q.1 q.2) true).toReal ≤
          1 / ((k + 1 : ℕ) : ℝ) := by
      have hunion :
          (joint.map fun q => pairBad q.1 q.2) true ≤
            (joint.map fun q => !isGoodRV q.1) true +
            (joint.map fun q => pInvBad q.1 q.2) true := by
        rw [PMF.map_apply, PMF.map_apply, PMF.map_apply, ← tsum_add]
        refine tsum_le_tsum fun q => ?_
        dsimp only [pairBad]
        by_cases h1 : isGoodRV q.1 = true <;> by_cases h2 : pInvBad q.1 q.2 = true <;>
          simp [h1, h2]
      have hnot_good_rv :
          ((joint.map fun q => !isGoodRV q.1) true).toReal ≤
            1 / (2 * ((k' + 1 : ℕ) : ℝ)) := by
        have hmarg : (joint.map fun q => !isGoodRV q.1) =
            (BitString.uniformList tV).map fun rV => !isGoodRV rV := by
          simp only [joint, PMF.map_bind, PMF.map_comp, Function.comp_def]
          rw [PMF.map]
          congr 1
          funext rV
          exact PMF.map_const _ _
        rw [hmarg, Probability.PMF.map_not_true,
          ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top, ENNReal.toReal_one]
        exact (by linarith [hgood_rV_prob] :
          1 - (((BitString.uniformList tV).map isGoodRV) true).toReal ≤ 1 / (2 : ℝ) ^ k').trans
          hV_err_bound
      have hto := (ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) hunion).trans_eq
        (ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
      have hsum_bd : 1 / (2 * ((k' + 1 : ℕ) : ℝ)) + 1 / (2 * ((k' + 1 : ℕ) : ℝ)) ≤
          1 / ((k + 1 : ℕ) : ℝ) := by
        have h1 : 1 / ((k' + 1 : ℕ) : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk'_ge_k)
        have hhalf :
            1 / (2 * ((k' + 1 : ℕ) : ℝ)) + 1 / (2 * ((k' + 1 : ℕ) : ℝ)) =
              1 / ((k' + 1 : ℕ) : ℝ) := by ring
        linarith
      linarith [hto, hnot_good_rv, hbad_inv_prob, hsum_bd]
    have hgood_pair_impl :
        ∀ rV ∈ (BitString.uniformList tV).support,
        ∀ rInv ∈ (BitString.uniformList invL).support,
          pairBad rV rInv = false →
          ∑ x : BitString n,
            (if ¬ IsRKWitness (lam : ℝ) (1 / ((ell + 1 : ℕ) : ℝ)) t (List.ofFn x)
                (evalA (((List.ofFn x, t), ell), k) (rV ++ rInv)) then
              (2 : ℝ) ^ (-(rkAt (lam : ℝ) t (List.ofFn x)).toNat : ℤ)
            else 0) ≤
            ((qNum.eval n : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      intro rV hrV rInv hrInv hgood_pair
      have hrV_len := BitString.length_of_mem_support_uniformList hrV
      have hrInv_len := BitString.length_of_mem_support_uniformList hrInv
      simp only [pairBad, Bool.or_eq_false_iff, Bool.not_eq_false'] at hgood_pair
      have hgoodV : isGoodRV rV = true := hgood_pair.1
      have hinv_fail_lt :
          (((BitString.uniformList tailLen).map fun rest => failOn rV rInv rest) true).toReal <
            1 / (4 * ((k' + 1 : ℕ) : ℝ)) := by
        simpa [pInvBad] using hgood_pair.2
      have hf_inj : ∀ (xList : List Bool) (i : ℕ),
          xList.length = n → i ≤ progCap →
          f (evalInv (N, lpEncodeY rV (Cslib.BitString.lowBits width i) xList N) rInv) =
            lpEncodeY rV (Cslib.BitString.lowBits width i) xList N →
          let z := evalInv (N, lpEncodeY rV (Cslib.BitString.lowBits width i) xList N) rInv
          let prog0 := ((z.drop (tV + width)).take progCap).take i
          prog0.length ≤ i ∧
          (lam : ℝ) - 1 / ((ell + 1 : ℕ) : ℝ) ≤ randProb prog0 [] t xList := by
        intro xList i hxLen hiCap heq
        set z := evalInv (N, lpEncodeY rV (Cslib.BitString.lowBits width i) xList N) rInv
        change f z = lpEncodeY rV (Cslib.BitString.lowBits width i) xList N at heq
        have hz_ne_false : f z ≠ [false] := by
          rw [heq]
          exact lpEncodeY_ne_false _ _ _ _
        dsimp only [f] at heq hz_ne_false
        rw [lpF_zeta_eq] at heq hz_ne_false
        split_ifs at heq hz_ne_false with hcond
        · cases hrun : condRandRunFor _ [] _ z.length.unpair.2.unpair.1.unpair.2 with
          | none =>
            rw [hrun] at hz_ne_false
            simp at hz_ne_false
          | some xz =>
            rw [hrun] at heq hz_ne_false
            simp only [Option.elim_some] at heq hz_ne_false
            split_ifs at heq hz_ne_false with hxz
            · obtain ⟨hrV_z, hiBits_z, hx_z, hN_z⟩ := lpEncodeY_inj heq
              have hmeta_z : z.length.unpair = (usedLen, lpMetaCode n t ell k') := by
                rw [hN_z]; exact Nat.unpair_pair usedLen (lpMetaCode n t ell k')
              have hm1 : (lpMetaCode n t ell k').unpair = (Nat.pair n t, Nat.pair ell k') :=
                Nat.unpair_pair _ _
              have hm2 : (Nat.pair n t).unpair = (n, t) := Nat.unpair_pair _ _
              have hm3 : (Nat.pair ell k').unpair = (ell, k') := Nat.unpair_pair _ _
              have hn_z : z.length.unpair.2.unpair.1.unpair.1 = n := by rw [hmeta_z, hm1, hm2]
              have ht_z : z.length.unpair.2.unpair.1.unpair.2 = t := by rw [hmeta_z, hm1, hm2]
              have hell_z : z.length.unpair.2.unpair.2.unpair.1 = ell := by rw [hmeta_z, hm1, hm3]
              have hk'_z : z.length.unpair.2.unpair.2.unpair.2 = k' := by rw [hmeta_z, hm1, hm3]
              have hi_lt : i < 2 ^ width :=
                lt_of_le_of_lt hiCap (Nat.lt_pow_succ_log_self Nat.one_lt_two (n + cL))
              have hiVal_z : Cslib.BitString.boundedBinaryValue
                  (z.length.unpair.2.unpair.1.unpair.1 + cL)
                  ((z.drop (mLen z.length.unpair.2.unpair.1.unpair.1
                    z.length.unpair.2.unpair.1.unpair.2 z.length.unpair.2.unpair.2.unpair.1
                    z.length.unpair.2.unpair.2.unpair.2)).take
                    (Nat.log 2 (z.length.unpair.2.unpair.1.unpair.1 + cL) + 1)).reverse = i := by
                rw [hn_z, ht_z, hell_z, hk'_z] at hrV_z hiBits_z ⊢
                change Cslib.BitString.boundedBinaryValue progCap ((z.drop tV).take width).reverse =
                  i
                rw [hiBits_z, Cslib.BitString.boundedBinaryValue_eq, binaryValue_reverse_lowBits,
                  Nat.mod_eq_of_lt hi_lt, Nat.min_eq_right hiCap]
              set prog0 := ((z.drop (tV + width)).take progCap).take i
              have hprog_eq :
                  ((z.drop (mLen z.length.unpair.2.unpair.1.unpair.1
                    z.length.unpair.2.unpair.1.unpair.2 z.length.unpair.2.unpair.2.unpair.1
                    z.length.unpair.2.unpair.2.unpair.2 +
                    (Nat.log 2 (z.length.unpair.2.unpair.1.unpair.1 + cL) + 1))).take
                    (z.length.unpair.2.unpair.1.unpair.1 + cL)).take
                    (Cslib.BitString.boundedBinaryValue (z.length.unpair.2.unpair.1.unpair.1 + cL)
                      ((z.drop (mLen z.length.unpair.2.unpair.1.unpair.1
                        z.length.unpair.2.unpair.1.unpair.2 z.length.unpair.2.unpair.2.unpair.1
                        z.length.unpair.2.unpair.2.unpair.2)).take
                        (Nat.log 2 (z.length.unpair.2.unpair.1.unpair.1 + cL) + 1)).reverse) =
                          prog0 := by
                rw [hiVal_z, hn_z, ht_z, hell_z, hk'_z]
              simp only [Bool.and_eq_true, beq_iff_eq] at hxz
              have hevalV_true : evalV ((xList, prog0), ((t, ell), k')) rV = true := by
                rw [← hrV_z, ← hx_z, ← hprog_eq, ← ht_z, ← hell_z, ← hk'_z]
                exact hxz.2
              have hlen_prog0 : prog0.length ≤ i := List.length_take_le _ _
              refine ⟨hlen_prog0, ?_⟩
              have hg := (decide_eq_true_iff.mp hgoodV) xList hxLen prog0 (by omega)
              by_contra hlt
              push Not at hlt
              have := hg.2 hlt
              rw [hevalV_true] at this
              cases this
            · exact absurd rfl hz_ne_false
        · exact absurd rfl hz_ne_false
      let witnessData (x : BitString n) :
          { iStar : ℕ // iStar ≤ progCap ∧ rkAt (lam : ℝ) t (List.ofFn x) = (iStar : ℕ∞) ∧
            ∃ pStar : List Bool, pStar.length = iStar ∧
              (lam : ℝ) ≤ randProb pStar [] t (List.ofFn x) } := by
        have hxLen : (List.ofFn x).length = n := List.length_ofFn
        have hrk_le : rkAt (lam : ℝ) t (List.ofFn x) ≤ (progCap : ℕ∞) := by
          calc rkAt (lam : ℝ) t (List.ofFn x)
              ≤ rkAt 1 t (List.ofFn x) :=
                condRKAt_mono_lam (by exact_mod_cast le_of_lt hlam1) _ _ _
            _ ≤ ((List.ofFn x).length + cL : ℕ) :=
                hlen_rk (List.ofFn x) [] t (by simpa [hxLen] using ht)
            _ = progCap := by rw [hxLen]
        have hne_top : rkAt (lam : ℝ) t (List.ofFn x) ≠ ⊤ :=
          ne_top_of_le_ne_top (ENat.natCast_ne_top _) hrk_le
        let iStar := (rkAt (lam : ℝ) t (List.ofFn x)).toNat
        have hiStar_eq : rkAt (lam : ℝ) t (List.ofFn x) = (iStar : ℕ∞) :=
          (ENat.natCast_toNat hne_top).symm
        have hiStar_le : iStar ≤ progCap := by
          have : (iStar : ℕ∞) ≤ (progCap : ℕ∞) := hiStar_eq ▸ hrk_le
          exact_mod_cast this
        have hex : ∃ p : List Bool, p.length ≤ iStar ∧
            (lam : ℝ) ≤ randProb p [] t (List.ofFn x) :=
          condRKAt_le_natCast_iff.mp (le_of_eq hiStar_eq)
        let pStar := hex.choose
        have hp_len_le : pStar.length ≤ iStar := hex.choose_spec.1
        have hp_prob : (lam : ℝ) ≤ randProb pStar [] t (List.ofFn x) := hex.choose_spec.2
        have hp_len_ge : iStar ≤ pStar.length := by
          have h1 : (iStar : ℕ∞) ≤ (pStar.length : ℕ∞) :=
            hiStar_eq ▸ (condRKAt_le_length hp_prob)
          exact_mod_cast h1
        exact ⟨iStar, hiStar_le, hiStar_eq, ⟨pStar, le_antisymm hp_len_le hp_len_ge, hp_prob⟩⟩
      let eventX (x : BitString n) (rest : List Bool) : Bool :=
        let iStar := (witnessData x).1
        let pStar := (witnessData x).2.2.2.choose
        decide (rest.take width = Cslib.BitString.lowBits width iStar ∧
          (rest.drop width).take iStar = pStar ∧
          condRandRunFor pStar [] ((rest.drop (width + progCap)).take t) t = some (List.ofFn x))
      have heventX_disj : ∀ x₁ x₂ : BitString n, x₁ ≠ x₂ →
          ∀ rest : List Bool, ¬ (eventX x₁ rest = true ∧ eventX x₂ rest = true) := by
        intro x₁ x₂ hne rest ⟨h1, h2⟩
        simp only [eventX, decide_eq_true_eq] at h1 h2
        set i₁ := (witnessData x₁).1
        set i₂ := (witnessData x₂).1
        set p₁ := (witnessData x₁).2.2.2.choose
        set p₂ := (witnessData x₂).2.2.2.choose
        have hi1_lt : i₁ < 2 ^ width :=
          lt_of_le_of_lt (witnessData x₁).2.1 (Nat.lt_pow_succ_log_self Nat.one_lt_two (n + cL))
        have hi2_lt : i₂ < 2 ^ width :=
          lt_of_le_of_lt (witnessData x₂).2.1 (Nat.lt_pow_succ_log_self Nat.one_lt_two (n + cL))
        have hi_eq : i₁ = i₂ := by
          have hb : Cslib.BitString.lowBits width i₁ = Cslib.BitString.lowBits width i₂ :=
            h1.1.symm.trans h2.1
          have hv := congrArg (fun l => Cslib.BitString.binaryValue l.reverse) hb
          simpa [binaryValue_reverse_lowBits, Nat.mod_eq_of_lt hi1_lt,
            Nat.mod_eq_of_lt hi2_lt] using hv
        have hp_eq : p₁ = p₂ := by
          have h1' : (rest.drop width).take i₁ = p₁ := h1.2.1
          have h2' : (rest.drop width).take i₂ = p₂ := h2.2.1
          rw [← h1', hi_eq, h2']
        have hx_eq : some (List.ofFn x₁) = some (List.ofFn x₂) := by
          rw [← h1.2.2, hp_eq, h2.2.2]
        exact hne (List.ofFn_injective (Option.some.inj hx_eq))
      have heventX_impl_fail :
          ∀ x : BitString n,
            ¬ IsRKWitness (lam : ℝ) (1 / ((ell + 1 : ℕ) : ℝ)) t (List.ofFn x)
              (evalA (((List.ofFn x, t), ell), k) (rV ++ rInv)) →
            ∀ rest : List Bool, rest.length = tailLen →
              eventX x rest = true → failOn rV rInv rest = true := by
        intro x hnotW rest hrest_len hev
        simp only [eventX, decide_eq_true_eq] at hev
        set iStar := (witnessData x).1
        have hiStar_cap : iStar ≤ progCap := (witnessData x).2.1
        have hrk_eq : rkAt (lam : ℝ) t (List.ofFn x) = (iStar : ℕ∞) := (witnessData x).2.2.1
        set pStar := (witnessData x).2.2.2.choose
        have hpStar_len : pStar.length = iStar := (witnessData x).2.2.2.choose_spec.1
        have hpStar_prob : (lam : ℝ) ≤ randProb pStar [] t (List.ofFn x) :=
          (witnessData x).2.2.2.choose_spec.2
        have hxLen : (List.ofFn x).length = n := List.length_ofFn
        have hstep_f : f (stepSeed rV rest) =
            lpEncodeY rV (Cslib.BitString.lowBits width iStar) (List.ofFn x) N := by
          have hlen_seed : (stepSeed rV rest).length = N := by
            simp only [stepSeed, List.length_append, List.length_replicate, hrV_len, hrest_len]
            omega
          have hm1 : (lpMetaCode n t ell k').unpair = (Nat.pair n t, Nat.pair ell k') :=
            Nat.unpair_pair _ _
          have hm2 : (Nat.pair n t).unpair = (n, t) := Nat.unpair_pair _ _
          have hm3 : (Nat.pair ell k').unpair = (ell, k') := Nat.unpair_pair _ _
          have hw_tail : width ≤ rest.length := by rw [hrest_len]; simp [tailLen]; omega
          have hwp_tail : width + progCap ≤ rest.length := by rw [hrest_len]; simp [tailLen]
          have hdrop_w : progCap ≤ (rest.drop width).length := by
            rw [List.length_drop, hrest_len]; simp [tailLen]; omega
          have hdrop_tail : t ≤ (rest.drop (width + progCap)).length := by
            rw [List.length_drop, hrest_len]; simp [tailLen]
          have hrV_s : (stepSeed rV rest).take tV = rV := by
            dsimp only [stepSeed]
            rw [List.append_assoc, List.take_left' hrV_len]
          have hiBits_s : ((stepSeed rV rest).drop tV).take width =
              Cslib.BitString.lowBits width iStar := by
            dsimp only [stepSeed]
            rw [List.append_assoc, List.drop_left' hrV_len,
              List.take_append_of_le_length hw_tail, hev.1]
          have hprogFull_s : ((stepSeed rV rest).drop (tV + width)).take progCap =
              (rest.drop width).take progCap := by
            dsimp only [stepSeed]
            rw [List.append_assoc, ← List.drop_drop, List.drop_left' hrV_len,
              List.drop_append_of_le_length hw_tail, List.take_append_of_le_length hdrop_w]
          have hi_lt : iStar < 2 ^ width :=
            lt_of_le_of_lt hiStar_cap (Nat.lt_pow_succ_log_self Nat.one_lt_two (n + cL))
          have hiVal_s : Cslib.BitString.boundedBinaryValue progCap
              (Cslib.BitString.lowBits width iStar).reverse = iStar := by
            rw [Cslib.BitString.boundedBinaryValue_eq, binaryValue_reverse_lowBits,
              Nat.mod_eq_of_lt hi_lt, Nat.min_eq_right hiStar_cap]
          have hprog_s :
              (((stepSeed rV rest).drop (tV + width)).take progCap).take iStar = pStar := by
            rw [hprogFull_s, List.take_take, Nat.min_eq_left hiStar_cap, hev.2.1]
          have hrP_s : ((stepSeed rV rest).drop (tV + width + progCap)).take t =
              (rest.drop (width + progCap)).take t := by
            dsimp only [stepSeed]
            rw [List.append_assoc, add_assoc tV width progCap, ← List.drop_drop,
              List.drop_left' hrV_len, List.drop_append_of_le_length hwp_tail,
              List.take_append_of_le_length hdrop_tail]
          have hevalV_pStar : evalV ((List.ofFn x, pStar), ((t, ell), k')) rV = true :=
            ((decide_eq_true_iff.mp hgoodV) (List.ofFn x) hxLen pStar
              (by rw [hpStar_len]; omega)).1 hpStar_prob
          dsimp only [f]; rw [lpF_zeta_eq]
          have hmeta : N.unpair = (usedLen, lpMetaCode n t ell k') := Nat.unpair_pair _ _
          have hm_len :
              mLen n t ell k' + (Nat.log 2 (n + cL) + 1) + (n + cL) + t = usedLen := by
            simp only [usedLen, lpUsedLen_eq]
          rw [hlen_seed, hmeta, hm1, hm2, hm3]
          dsimp only
          rw [hm_len, beq_self_eq_true, Bool.true_and, decide_eq_true hused_le_N]
          simp only [↓reduceIte]
          rw [hrV_s, hiBits_s, hiVal_s, hprog_s, hrP_s, hev.2.2]
          simp [hxLen, hevalV_pStar]
        by_contra hnot_fail
        have hinv_ok :
            f (evalInv (N,
              lpEncodeY rV (Cslib.BitString.lowBits width iStar) (List.ofFn x) N) rInv) =
              lpEncodeY rV (Cslib.BitString.lowBits width iStar) (List.ofFn x) N := by
          simp only [failOn, Bool.not_eq_true, decide_eq_false_iff_not, not_not] at hnot_fail
          rwa [hstep_f] at hnot_fail
        have hfind_ne_none :
            (List.range (progCap + 1)).find? (fun i =>
              decide (f (evalInv (N, lpEncodeY rV (Cslib.BitString.lowBits width i)
                (List.ofFn x) N) rInv) ==
                lpEncodeY rV (Cslib.BitString.lowBits width i) (List.ofFn x) N)) ≠ none := by
          intro hnone
          have hmem : iStar ∈ List.range (progCap + 1) := List.mem_range.mpr (by omega)
          have hfalse := List.find?_eq_none.mp hnone iStar hmem
          simp [hinv_ok] at hfalse
        rcases Option.ne_none_iff_exists'.mp hfind_ne_none with ⟨i0, hi0⟩
        have hi0_prop := List.find?_some hi0
        simp only [decide_eq_true_eq, beq_iff_eq] at hi0_prop
        have hi0_mem : i0 ∈ List.range (progCap + 1) := List.mem_of_find?_eq_some hi0
        have hi0_cap : i0 ≤ progCap := Nat.lt_succ_iff.mp (List.mem_range.mp hi0_mem)
        have hi0_le_iStar : i0 ≤ iStar := by
          by_contra hlt
          push Not at hlt
          rw [List.find?_eq_some_iff_getElem] at hi0
          rcases hi0 with ⟨_, m, hm_len, hm_eq, hm_min⟩
          have hiStar_lt_len : iStar < (List.range (progCap + 1)).length := by
            simp only [List.length_range]; omega
          have hm_val : m = i0 := by simpa [List.getElem_range] using hm_eq
          have hbad := hm_min iStar (by rw [hm_val]; exact hlt)
          simp only [List.getElem_range, beq_iff_eq] at hbad
          exact absurd hinv_ok (of_decide_eq_false (by simpa using hbad))
        have hsound := hf_inj (List.ofFn x) i0 hxLen hi0_cap hi0_prop
        have hevalA_eq :
            evalA (((List.ofFn x, t), ell), k) (rV ++ rInv) =
              ((evalInv (N, lpEncodeY rV (Cslib.BitString.lowBits width i0) (List.ofFn x) N)
                rInv).drop (tV + width) |>.take progCap).take i0 := by
          dsimp only [evalA]; rw [lpEvalA_eq]
          have hrV_take : (rV ++ rInv).take tV = rV := List.take_left' hrV_len
          have hrInv_take : ((rV ++ rInv).drop tV).take invL = rInv := by
            rw [List.drop_left' hrV_len, List.take_of_length_le hrInv_len.le]
          simp only [hxLen] at *
          change ((List.range (progCap + 1)).find? _).elim [] _ = _
          rw [hrV_take, hrInv_take, hi0]
          rfl
        refine hnotW ⟨?_, ?_⟩
        · rw [hevalA_eq, hrk_eq]
          exact le_trans (Nat.cast_le.mpr hsound.1) (Nat.cast_le.mpr hi0_le_iStar)
        · rw [hevalA_eq]
          exact hsound.2
      have heventX_prob :
          ∀ x : BitString n,
            (lam : ℝ) / (2 * ((n + cL + 1 : ℕ) : ℝ)) *
              (2 : ℝ) ^ (-(rkAt (lam : ℝ) t (List.ofFn x)).toNat : ℤ) ≤
            (((BitString.uniformList tailLen).map (eventX x)) true).toReal := by
        intro x
        set iStar := (witnessData x).1
        have hiStar_cap : iStar ≤ progCap := (witnessData x).2.1
        have hrk_eq : rkAt (lam : ℝ) t (List.ofFn x) = (iStar : ℕ∞) := (witnessData x).2.2.1
        set pStar := (witnessData x).2.2.2.choose
        have hpStar_len : pStar.length = iStar := (witnessData x).2.2.2.choose_spec.1
        have hpStar_prob : (lam : ℝ) ≤ randProb pStar [] t (List.ofFn x) :=
          (witnessData x).2.2.2.choose_spec.2
        have htail_split :
            BitString.uniformList tailLen =
              (BitString.uniformList width).bind fun b =>
                (BitString.uniformList progCap).bind fun p =>
                  (BitString.uniformList t).map fun rP => b ++ p ++ rP := by
          dsimp only [tailLen]
          rw [BitString.uniformList_add (width +
            progCap) t, BitString.uniformList_add width progCap,
            PMF.bind_bind]
          refine PMF.bind_congr_on_support _ _ _ fun b _ => ?_
          rw [PMF.bind_map]
          rfl
        have hmap_eq :
            ((BitString.uniformList tailLen).map (eventX x)) true =
              BitString.uniformList width (Cslib.BitString.lowBits width iStar) *
              ((BitString.uniformList progCap).map fun p => decide (p.take iStar = pStar)) true *
              ((BitString.uniformList t).map fun rP =>
                decide (condRandRunFor pStar [] rP t = some (List.ofFn x))) true := by
          rw [htail_split, PMF.map_bind, PMF.bind_apply]
          have hb_single :
              ∀ b ∈ (BitString.uniformList width).support,
                ((BitString.uniformList progCap).bind fun p =>
                  (BitString.uniformList t).map fun rP =>
                    eventX x (b ++ p ++ rP)) true =
                (if b = Cslib.BitString.lowBits width iStar then
                  ((BitString.uniformList progCap).map fun p => decide (p.take iStar =
                    pStar)) true *
                  ((BitString.uniformList t).map fun rP =>
                    decide (condRandRunFor pStar [] rP t = some (List.ofFn x))) true
                else 0) := by
            intro b hb
            have hb_len := BitString.length_of_mem_support_uniformList hb
            by_cases hbe : b = Cslib.BitString.lowBits width iStar
            · subst hbe
              simp only [↓reduceIte, PMF.bind_apply]
              have hp_single :
                  ∀ p ∈ (BitString.uniformList progCap).support,
                    ((BitString.uniformList t).map fun rP =>
                      eventX x (Cslib.BitString.lowBits width iStar ++ p ++ rP)) true =
                    (if p.take iStar = pStar then
                      ((BitString.uniformList t).map fun rP =>
                        decide (condRandRunFor pStar [] rP t = some (List.ofFn x))) true
                    else 0) := by
                intro p hp
                have hp_len := BitString.length_of_mem_support_uniformList hp
                by_cases hpt : p.take iStar = pStar
                · simp only [hpt, ↓reduceIte, PMF.map_apply]
                  congr 1 with rP : 1
                  have hw_eq : ∀ r0, (Cslib.BitString.lowBits width iStar ++ p ++ r0).take width =
                      Cslib.BitString.lowBits width iStar := fun r0 => by
                    rw [List.append_assoc, List.take_left' (Cslib.BitString.length_lowBits _ _)]
                  have hd1 : ∀ r0,
                      ((Cslib.BitString.lowBits width iStar ++ p ++ r0).drop width).take iStar =
                        pStar := fun r0 => by
                    rw [List.append_assoc, List.drop_left' (Cslib.BitString.length_lowBits _ _),
                      List.take_append_of_le_length (by omega), hpt]
                  have hd2 : ∀ r0 : List Bool, r0.length = t →
                      ((Cslib.BitString.lowBits width iStar ++ p ++ r0).drop (width +
                        progCap)).take t =
                        r0 := fun r0 hr0 => by
                    rw [← List.drop_drop, List.append_assoc,
                      List.drop_left' (Cslib.BitString.length_lowBits _ _),
                      List.drop_left' hp_len, List.take_of_length_le hr0.le]
                  by_cases hr0 : rP ∈ (BitString.uniformList t).support
                  · have hr0_len := BitString.length_of_mem_support_uniformList hr0
                    have hev_eq :
                        eventX x (Cslib.BitString.lowBits width iStar ++ p ++ rP) =
                          decide (condRandRunFor pStar [] rP t = some (List.ofFn x)) := by
                      dsimp only [eventX]
                      change decide ((Cslib.BitString.lowBits width iStar ++ p ++ rP).take width =
                        Cslib.BitString.lowBits width iStar ∧
                        ((Cslib.BitString.lowBits width iStar ++ p ++ rP).drop width).take iStar =
                          pStar ∧
                        condRandRunFor pStar []
                          (((Cslib.BitString.lowBits width iStar ++ p ++ rP).drop
                            (width + progCap)).take t) t = some (List.ofFn x)) = _
                      rw [hw_eq rP, hd1 rP, hd2 rP hr0_len]
                      simp
                    rw [hev_eq]
                  · simp [(PMF.apply_eq_zero_iff _ _).mpr hr0]
                · simp only [hpt, ↓reduceIte, PMF.map_apply]
                  exact tsum_eq_zero_iff.mpr fun rP => by
                    split_ifs with hev
                    · exfalso
                      have h1 := hev.symm
                      simp only [eventX, decide_eq_true_eq] at h1
                      have h1b :
                          ((Cslib.BitString.lowBits width iStar ++ p ++ rP).drop width).take
                            iStar = pStar := h1.2.1
                      rw [List.append_assoc, List.drop_left' (Cslib.BitString.length_lowBits _ _),
                        List.take_append_of_le_length (by omega)] at h1b
                      exact hpt h1b
                    · rfl
              calc (∑' p, BitString.uniformList progCap p *
                    ((BitString.uniformList t).map fun rP =>
                      eventX x (Cslib.BitString.lowBits width iStar ++ p ++ rP)) true)
                  = ∑' p, (if p.take iStar = pStar then
                      BitString.uniformList progCap p *
                        ((BitString.uniformList t).map fun rP =>
                          decide (condRandRunFor pStar [] rP t = some (List.ofFn x))) true
                    else 0) := by
                      refine tsum_congr fun p => ?_
                      by_cases hp : p ∈ (BitString.uniformList progCap).support
                      · rw [hp_single p hp]
                        split_ifs <;> simp
                      · simp [(PMF.apply_eq_zero_iff _ _).mpr hp]
                _ = ((BitString.uniformList progCap).map fun p =>
                      decide (p.take iStar = pStar)) true *
                    ((BitString.uniformList t).map fun rP =>
                      decide (condRandRunFor pStar [] rP t = some (List.ofFn x))) true := by
                    conv_rhs => rw [PMF.map_apply]
                    rw [← ENNReal.tsum_mul_right]
                    refine tsum_congr fun p => ?_
                    by_cases hp_eq : p.take iStar = pStar <;> simp [hp_eq]
            · simp only [hbe, ↓reduceIte, PMF.bind_apply]
              exact tsum_eq_zero_iff.mpr fun p => by
                have hzero : ((BitString.uniformList t).map fun rP =>
                    eventX x (b ++ p ++ rP)) true = 0 := by
                  rw [PMF.map_apply]
                  exact tsum_eq_zero_iff.mpr fun rP => by
                    split_ifs with hev
                    · exfalso
                      have h1 := hev.symm
                      simp only [eventX, decide_eq_true_eq] at h1
                      rw [List.append_assoc, List.take_left' hb_len] at h1
                      exact hbe h1.1
                    · rfl
                exact mul_eq_zero_of_right _ hzero
          simp_rw [PMF.map_bind, PMF.map_comp, Function.comp_def]
          rw [tsum_congr fun b => by
            by_cases hb : b ∈ (BitString.uniformList width).support
            · exact congrArg (BitString.uniformList width b * ·) (hb_single b hb)
            · simp [(PMF.apply_eq_zero_iff _ _).mpr hb]]
          simp_rw [mul_ite, mul_zero]
          rw [tsum_ite_eq, mul_assoc]
        have hwidth_prob :
            (BitString.uniformList width (Cslib.BitString.lowBits width iStar)).toReal =
              1 / (2 : ℝ) ^ width := by
          have hw_len : (Cslib.BitString.lowBits width iStar).length = width :=
            Cslib.BitString.length_lowBits _ _
          rw [BitString.uniformList, PMF.map_apply]
          let v0 : BitString width := BitString.ofList width (Cslib.BitString.lowBits width iStar)
          have hv0 : List.ofFn v0 = Cslib.BitString.lowBits width iStar :=
            BitString.ofFn_ofList hw_len
          rw [tsum_eq_single v0 (fun v hv => by
            split_ifs with heq
            · exact absurd (List.ofFn_injective (hv0.trans heq)).symm hv
            · rfl)]
          rw [hv0]
          simp [PMF.uniformOfFintype_apply]
        have hpStar_take_prob :
            (((BitString.uniformList progCap).map fun p =>
              decide (p.take iStar = pStar)) true).toReal =
              (2 : ℝ) ^ (-(iStar : ℤ)) := by
          have hsplit : BitString.uniformList progCap =
              (BitString.uniformList iStar).bind fun p0 =>
                (BitString.uniformList (progCap - iStar)).map (p0 ++ ·) := by
            conv_lhs => rw [show progCap = iStar + (progCap - iStar) by omega]
            exact BitString.uniformList_add iStar (progCap - iStar)
          rw [hsplit, PMF.map_bind]
          have hbind_p :
              ((BitString.uniformList iStar).bind fun p0 =>
                ((BitString.uniformList (progCap - iStar)).map (p0 ++ ·)).map
                  fun p => decide (p.take iStar = pStar)) =
              (BitString.uniformList iStar).map fun p0 => decide (p0 = pStar) := by
            refine PMF.bind_congr_on_support _ _ _ fun p0 hp0 => ?_
            have hp0_len := BitString.length_of_mem_support_uniformList hp0
            simp only [PMF.map_comp, Function.comp_def, List.take_left' hp0_len]
            rw [show (fun _ : List Bool => decide (p0 = pStar)) =
              Function.const _ (decide (p0 = pStar)) from rfl, PMF.map_const]
          rw [hbind_p, PMF.map_apply]
          let u0 : BitString iStar := BitString.ofList iStar pStar
          have hu0 : List.ofFn u0 = pStar := BitString.ofFn_ofList hpStar_len
          rw [tsum_eq_single pStar (fun p0 hp0 => by
            split_ifs with heq
            · exact absurd (decide_eq_true_iff.mp heq.symm) hp0
            · rfl)]
          rw [BitString.uniformList, PMF.map_apply,
            tsum_eq_single u0 (fun v hv => by
              split_ifs with heq
              · exact absurd (List.ofFn_injective (hu0.trans heq)).symm hv
              · rfl)]
          rw [hu0]
          simp [PMF.uniformOfFintype_apply, zpow_neg, zpow_natCast]
        have hrP_prob :
            (((BitString.uniformList t).map fun rP =>
              decide (condRandRunFor pStar [] rP t = some (List.ofFn x))) true).toReal =
              randProb pStar [] t (List.ofFn x) := rfl
        have hto_eq :
            (((BitString.uniformList tailLen).map (eventX x)) true).toReal =
              (1 / (2 : ℝ) ^ width) * (2 : ℝ) ^ (-(iStar : ℤ)) *
                randProb pStar [] t (List.ofFn x) := by
          rw [hmap_eq, ENNReal.toReal_mul, ENNReal.toReal_mul, hwidth_prob,
            hpStar_take_prob, hrP_prob]
        rw [hto_eq, hrk_eq]
        have h2w_le : (2 : ℝ) ^ width ≤ 2 * ((n + cL + 1 : ℕ) : ℝ) := by
          have hnat : 2 ^ width ≤ 2 * (n + cL + 1) := by
            dsimp only [width]
            rw [pow_succ']
            rcases Nat.eq_zero_or_pos (n + cL) with h0 | hpos
            · simp [h0]
            · exact Nat.mul_le_mul_left 2
                (le_trans (Nat.pow_log_le_self 2 hpos.ne') (Nat.le_succ _))
          exact_mod_cast hnat
        have hw_ge : 1 / (2 * ((n + cL + 1 : ℕ) : ℝ)) ≤ 1 / (2 : ℝ) ^ width :=
          one_div_le_one_div_of_le (by positivity) h2w_le
        calc (lam : ℝ) / (2 * ((n + cL + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (-(iStar : ℤ))
            = (1 / (2 * ((n + cL + 1 : ℕ) : ℝ))) * (2 : ℝ) ^ (-(iStar : ℤ)) * (lam : ℝ) := by ring
          _ ≤ (1 / (2 : ℝ) ^ width) * (2 : ℝ) ^ (-(iStar : ℤ)) *
                randProb pStar [] t (List.ofFn x) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right hw_ge (by positivity)) hpStar_prob
                hlam_pos.le (by positivity)
      let badFin : Finset (BitString n) := Finset.univ.filter fun x =>
        decide (¬ IsRKWitness (lam : ℝ) (1 / ((ell + 1 : ℕ) : ℝ)) t (List.ofFn x)
          (evalA (((List.ofFn x, t), ell), k) (rV ++ rInv)))
      have hsum_disj :
          (∑ x ∈ badFin, ((BitString.uniformList tailLen).map (eventX x)) true) ≤
            ((BitString.uniformList tailLen).map fun rest => failOn rV rInv rest) true := by
        simp_rw [PMF.map_apply]
        rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
        refine tsum_le_tsum fun rest => ?_
        by_cases hrest_supp : rest ∈ (BitString.uniformList tailLen).support
        · have hrest_len := BitString.length_of_mem_support_uniformList hrest_supp
          by_cases hex : ∃ x ∈ badFin, eventX x rest = true
          · rcases hex with ⟨x0, hx0, hev0⟩
            have hfail0 := heventX_impl_fail x0 (by simpa [badFin] using hx0) rest hrest_len hev0
            rw [Finset.sum_eq_single_of_mem x0 hx0]
            · split_ifs with h1 h2
              · exact le_rfl
              · exact absurd hfail0.symm h2
              · exact absurd hev0.symm h1
              · exact absurd hev0.symm h1
            · intro x _ hne
              split_ifs with hx_ev
              · exact absurd ⟨hx_ev.symm, hev0⟩ (heventX_disj x x0 hne rest)
              · rfl
          · push Not at hex
            rw [Finset.sum_eq_zero]
            · exact bot_le
            · intro x hx
              split_ifs with hx_ev
              · exact absurd hx_ev.symm (hex x hx)
              · rfl
        · have h0 : BitString.uniformList tailLen rest = 0 :=
            (PMF.apply_eq_zero_iff _ _).mpr hrest_supp
          simp [h0]
      have hsum_real_le :
          (∑ x ∈ badFin, (((BitString.uniformList tailLen).map (eventX x)) true).toReal) <
            1 / (4 * ((k' + 1 : ℕ) : ℝ)) := by
        rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
        exact (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hsum_disj).trans_lt hinv_fail_lt
      have hscale_sum :
          ((lam : ℝ) / (2 * ((n + cL + 1 : ℕ) : ℝ))) *
            (∑ x ∈ badFin, (2 : ℝ) ^ (-(rkAt (lam : ℝ) t (List.ofFn x)).toNat : ℤ)) ≤
          1 / (4 * ((k' + 1 : ℕ) : ℝ)) := by
        rw [Finset.mul_sum]
        calc ∑ x ∈ badFin,
              (lam : ℝ) / (2 * ((n + cL + 1 : ℕ) : ℝ)) *
                (2 : ℝ) ^ (-(rkAt (lam : ℝ) t (List.ofFn x)).toNat : ℤ)
            ≤ ∑ x ∈ badFin, (((BitString.uniformList tailLen).map (eventX x)) true).toReal :=
              Finset.sum_le_sum fun x _ => heventX_prob x
          _ ≤ 1 / (4 * ((k' + 1 : ℕ) : ℝ)) := hsum_real_le.le
      have hsum_eq :
          (∑ x : BitString n,
            (if ¬ IsRKWitness (lam : ℝ) (1 / ((ell + 1 : ℕ) : ℝ)) t (List.ofFn x)
                (evalA (((List.ofFn x, t), ell), k) (rV ++ rInv)) then
              (2 : ℝ) ^ (-(rkAt (lam : ℝ) t (List.ofFn x)).toNat : ℤ)
            else 0)) =
          ∑ x ∈ badFin, (2 : ℝ) ^ (-(rkAt (lam : ℝ) t (List.ofFn x)).toNat : ℤ) := by
        rw [← Finset.sum_filter]
        rfl
      rw [hsum_eq]
      have hcoef_pos : (0 : ℝ) < (lam : ℝ) / (2 * ((n + cL + 1 : ℕ) : ℝ)) := by positivity
      have hdiv := (le_div_iff₀' hcoef_pos).mpr hscale_sum
      refine hdiv.trans ?_
      have ha_ge1 : (1 : ℝ) ≤ (lam.num.natAbs : ℝ) := by
        exact_mod_cast Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hlam_pos_q.ne')
      have hlam_eq : (lam : ℝ) = (lam.num.natAbs : ℝ) / (lam.den : ℝ) := by
        have hq : (lam.num.natAbs : ℝ) = (lam.num : ℝ) := by
          simpa using congrArg (Int.cast : ℤ → ℝ)
            (Int.ofNat_natAbs_of_nonneg (Rat.num_nonneg.mpr hlam0))
        rw [Rat.cast_def, hq]
      have hqNum_eq : ((qNum.eval n : ℕ) : ℝ) = (lam.den : ℝ) * ((n + cL + 1 : ℕ) : ℝ) := by
        simp only [qNum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
          Polynomial.eval_X]
        push_cast
        ring
      have hkk' : ((k + 1 : ℕ) : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ hk'_ge_k
      rw [hlam_eq, hqNum_eq]
      have hrhs_simpl :
          (1 / (4 * ((k' + 1 : ℕ) : ℝ))) /
            ((lam.num.natAbs : ℝ) / (lam.den : ℝ) / (2 * ((n + cL + 1 : ℕ) : ℝ))) =
          (lam.den : ℝ) * ((n + cL + 1 : ℕ) : ℝ) /
            (2 * (lam.num.natAbs : ℝ) * ((k' + 1 : ℕ) : ℝ)) := by
        field_simp
        ring
      rw [hrhs_simpl]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      nlinarith [show (0 : ℝ) < ((k + 1 : ℕ) : ℝ) by positivity]
    have hseed_decomp :
        BitString.uniformList (seedLenA n t ell k) =
          joint.map fun q => q.1 ++ q.2 := by
      dsimp only [joint, seedLenA]; rw [lpSeedLenA_eq]
      rw [BitString.uniformList_add tV invL, PMF.map_bind]
      refine PMF.bind_congr_on_support _ _ _ fun rV _ => ?_
      rw [PMF.map_comp]
      rfl
    have hgoal_le :
        ((joint.map fun q => !pairBad q.1 q.2) true).toReal ≤
          (((BitString.uniformList (seedLenA n t ell k)).map fun rA =>
            decide (∑ x : BitString n,
              (if ¬ IsRKWitness (lam : ℝ) (1 / ((ell + 1 : ℕ) : ℝ)) t (List.ofFn x)
                  (evalA (((List.ofFn x, t), ell), k) rA) then
                (2 : ℝ) ^ (-(rkAt (lam : ℝ) t (List.ofFn x)).toNat : ℤ)
              else 0) ≤
              ((qNum.eval n : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) true).toReal := by
      refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
      rw [hseed_decomp, PMF.map_comp, PMF.map_apply, PMF.map_apply]
      refine tsum_le_tsum fun q => ?_
      by_cases hq : q ∈ joint.support
      · have hq_mem : q.1 ∈ (BitString.uniformList tV).support ∧
            q.2 ∈ (BitString.uniformList invL).support := by
          simp only [joint, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hq
          rcases hq with ⟨rV, hrV, rInv, hrInv, heq⟩
          rw [← heq]
          exact ⟨hrV, hrInv⟩
        by_cases hb : pairBad q.1 q.2 = false
        · have hgood := hgood_pair_impl q.1 hq_mem.1 q.2 hq_mem.2 hb
          simp only [Function.comp_apply, hb, Bool.not_false, ↓reduceIte]
          split_ifs with hdec
          · exact le_rfl
          · exfalso
            exact hdec (decide_eq_true hgood).symm
        · simp [Bool.eq_true_of_not_eq_false hb]
      · simp [(PMF.apply_eq_zero_iff _ _).mpr hq]
    have hlhs :
        1 - 1 / ((k + 1 : ℕ) : ℝ) ≤ ((joint.map fun q => !pairBad q.1 q.2) true).toReal := by
      rw [Probability.PMF.map_not_true,
        ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top, ENNReal.toReal_one]
      linarith [hpairBad_prob]
    exact hlhs.trans hgoal_le

end Papers.arxiv_2409_12744
