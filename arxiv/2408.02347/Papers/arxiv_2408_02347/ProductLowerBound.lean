module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Adar, Eldar Fischer, Amit Levi,
   "Improved Bounds for High-Dimensional Equivalence and Product Testing using Subcube Queries",
   arXiv:2408.02347, https://arxiv.org/abs/2408.02347. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02347.Defs
public import Papers.arxiv_2408_02347.BinomUniformity
public import Papers.arxiv_2408_02347.ProductHardDist

import Papers.arxiv_2408_02347.Equivalence
import Papers.arxiv_2408_02347.ProductUpperBound
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Product Testing Lower Bound in the Subcube Conditional Model (Lemmas 5.3–5.4 & Theorem 3.3)

This file completes Section 5 of `arXiv:2408.02347`:
* Lemma 5.3 (`lemma:lbnd-sqrt-N-hard`): distinguishing `π_n` from the uniform mixture over
  `hardProductDist` via unconditional samples requires at least `√n / (24 ε²)` samples.
* Lemma 5.4 (`lemma:product-lbnd-sqrt-simulation-of-a-pair`): every 2-bit subcube query to `ν_b`
  is simulated identically by 1 unconditional sample from `ν_b`, independent of `b`.
* Theorem 3.3 (`th:lbnd-independence`): every binary subcube `ε`-tester for `PRODUCT` over
  `{0, 1}^n` (`n ≥ 420`, `0 < ε ≤ 1 / 640`) requires at least `√n / (9830400 ε²)` queries,
  together with a joint-hypothesis non-vacuity witness instantiating Algorithm 4.

## Main definitions

* `Papers.arxiv_2408_02347.fin2OfPair`: equivalence `Bool × Bool ≃ (Fin 2 → Bool)`.
* `Papers.arxiv_2408_02347.simPairSubcube`, `Papers.arxiv_2408_02347.simPairedSubcube`:
  bias-oblivious 1-sample subcube query simulators.

## Main results

* `Papers.arxiv_2408_02347.lbnd_sqrt_n_hard`: Lemma 5.3 (`lemma:lbnd-sqrt-N-hard`).
* `Papers.arxiv_2408_02347.product_lbnd_sqrt_simulation_of_a_pair`:
  Lemma 5.4 (`lemma:product-lbnd-sqrt-simulation-of-a-pair`).
* `Papers.arxiv_2408_02347.lbnd_independence`: Theorem 3.3 (`th:lbnd-independence`).
* `Papers.arxiv_2408_02347.lbnd_independence_nonvacuous`: joint non-vacuity witness for
  Theorem 3.3.
-/

public section

namespace Papers.arxiv_2408_02347

open Cslib

/-! ### Lemma 5.3 (`lemma:lbnd-sqrt-N-hard`): Unconditional-sample lower bound -/

/-- Closed `ProbComp` sampler drawing a uniform string in `{0, 1}^m`. -/
def sampleUnifBits : (m : ℕ) → ProbComp (Fin m → Bool)
  | 0 => pure Fin.elim0
  | m + 1 => do
    let b ← ProbComp.unifFin 1
    let rest ← sampleUnifBits m
    pure (Fin.cons (decide (b.val = 1)) rest)

private theorem eval_sampleUnifBits : ∀ m : ℕ, ProbComp.eval (sampleUnifBits m) = unifBits m
  | 0 => by
    ext x
    rw [sampleUnifBits, ProbComp.eval_pure, Subsingleton.elim x Fin.elim0, PMF.pure_apply_self,
      unifBits_apply]
    simp
  | m + 1 => by
    let consB : Bool → (Fin m → Bool) → (Fin (m + 1) → Bool) := fun a t => Fin.cons a t
    have hcoin : (ProbComp.eval (ProbComp.unifFin 1)).map (fun b : Fin 2 => decide (b.val = 1)) =
        bernoulliPMF (1 / 2) ⟨by norm_num, by norm_num⟩ := by
      refine Cslib.Probability.PMF.ext_bool ?_
      rw [PMF.map_apply, tsum_fintype, Fin.sum_univ_two, bernoulliPMF_eq_coin,
        Cslib.Probability.PMF.coin_apply]
      simp_rw [ProbComp.eval_unifFin, Cslib.Probability.PMF.uniformOfFintype_apply,
        Fintype.card_fin]
      simp only [Fin.val_zero, Fin.val_one, Nat.zero_ne_one, decide_false, Bool.true_eq_false,
        ↓reduceIte, decide_true, zero_add]
      change ((1 + 1 : ℕ) : ENNReal)⁻¹ = ENNReal.ofReal (1 / 2)
      rw [show ((1 + 1 : ℕ) : ENNReal) = 2 by norm_num, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
        ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
    ext x
    rw [sampleUnifBits, ProbComp.eval_bind]
    have hstep : ∀ b : Fin 2,
        ProbComp.eval (do let rest ← sampleUnifBits m; pure (consB (decide (b.val = 1)) rest)) =
          (unifBits m).map (consB (decide (b.val = 1))) := by
      intro b
      rw [ProbComp.eval_bind, eval_sampleUnifBits m]
      rfl
    change ((ProbComp.eval (ProbComp.unifFin 1)).bind fun b =>
      ProbComp.eval (do let rest ← sampleUnifBits m; pure (consB (decide (b.val = 1)) rest))) x = _
    simp_rw [hstep]
    have hbind : ((ProbComp.eval (ProbComp.unifFin 1)).bind fun b =>
        (unifBits m).map (consB (decide (b.val = 1)))) =
        ((ProbComp.eval (ProbComp.unifFin 1)).map fun b : Fin 2 => decide (b.val = 1)).bind
          fun bit => (unifBits m).map (consB bit) := by
      rw [PMF.bind_map]
      rfl
    rw [hbind, hcoin, PMF.bind_apply, tsum_eq_single (x 0)]
    · rw [PMF.map_apply, tsum_eq_single (Fin.tail x)]
      · rw [show consB (x 0) (Fin.tail x) = x from Fin.cons_self_tail x, ite_eq_left rfl,
          unifBits_apply, unifBits_apply, bernoulliPMF_eq_coin, Cslib.Probability.PMF.coin_apply]
        have hhalf : (if x 0 = true then ENNReal.ofReal (1 / 2)
            else ENNReal.ofReal (1 - 1 / 2)) = (2 : ENNReal)⁻¹ := by
          cases x 0
          · rw [ite_eq_right Bool.false_ne_true, show (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
              ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
          · rw [ite_eq_left rfl, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
              ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
        rw [hhalf, pow_succ', ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)]
      · intro t ht
        exact ite_eq_right fun h => ht (by
          have h' : Fin.tail x = Fin.tail (consB (x 0) t) := congrArg Fin.tail h
          simpa [consB] using h'.symm)
    · intro bit hne
      have h0 : ((unifBits m).map (consB bit)) x = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        exact fun t => ite_eq_right fun h => hne (by
          have h' : x 0 = consB bit t 0 := congrFun h 0
          simpa [consB] using h'.symm)
      simp [h0]

/-- Handler expanding one sample `u ∈ {0, 1}^{⌊n/2⌋}` into a sample in `{0, 1}^n` by applying the
inverse pair bijection `(u_j, v_j) ↦ (u_j ⊕ v_j, v_j)` with private uniform bits `v` and trailing
bit `rem` (`main.tex:644-649`). -/
def pairExpandHandler (n : ℕ) :
    (q : Unit) → ProbOracleComp (sampleSpec (Fin (n / 2) → Bool)) (sampleSpec (Fin n → Bool) q)
  | () => do
    let u ← ProbOracleComp.query (spec := sampleSpec (Fin (n / 2) → Bool)) ()
    let v ← ProbOracleComp.sample (sampleUnifBits (n / 2))
    let rem ← ProbOracleComp.sample (sampleUnifBits (n % 2))
    pure (pairSplitEquiv n (fun j => (Bool.xor (u j) (v j), v j), rem))

private theorem eval_pairExpandHandler_biased (n : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (h2δ : 2 * δ ≤ 1 / 2) (b : Fin (n / 2) → Bool) :
    evalOracle
        (sampleOracle (biasedProductDist (n / 2) (2 * δ) (by positivity) h2δ (fun j => !(b j))))
        (pairExpandHandler n ()) =
      pairedDist n δ hδ0 hδ (fun j => if b j then 1 else -1)
        (fun j => by cases b j <;> simp) := by
  simp only [pairExpandHandler, evalOracle_bind, evalOracle_query, evalOracle_sample,
    evalOracle_pure, sampleOracle_apply, eval_sampleUnifBits]
  rw [pairedDist_eq_bind]
  have hpair_prod :
      ((biasedProductDist (n / 2) (2 * δ) (by positivity) h2δ (fun j => !(b j))).bind fun u =>
        (unifBits (n / 2)).map fun v => (fun j => (Bool.xor (u j) (v j), v j))) =
      productDist (fun j =>
        pairDist (if b j then 1 else -1) (by cases b j <;> simp) δ hδ0 hδ) := by
    ext ps
    let u0 : Fin (n / 2) → Bool := fun j => Bool.xor (ps j).1 (ps j).2
    let v0 : Fin (n / 2) → Bool := fun j => (ps j).2
    rw [PMF.bind_apply, tsum_eq_single u0]
    · rw [PMF.map_apply, tsum_eq_single v0]
      · have heq : (fun j => (Bool.xor (u0 j) (v0 j), v0 j)) = ps := by
          funext j
          dsimp only [u0, v0]
          rcases ps j with ⟨a, c⟩
          cases a <;> cases c <;> rfl
        rw [heq, ite_eq_left rfl, unifBits_apply, biasedProductDist_apply, productDist_eq_pi,
          Cslib.Probability.PMF.pi_apply]
        have h2pow : ((2 : ENNReal) ^ (n / 2))⁻¹ = ∏ _j : Fin (n / 2), (2 : ENNReal)⁻¹ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.inv_pow]
        rw [h2pow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [bernoulliPMF_eq_coin, Cslib.Probability.PMF.coin_apply, pairDist_apply]
        have h2inv : (2 : ENNReal)⁻¹ = ENNReal.ofReal (1 / 2) := by
          rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
            ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
        rw [h2inv]
        dsimp only [u0]
        rcases Bool.eq_false_or_eq_true (ps j).1 with h1 | h1 <;>
          rcases Bool.eq_false_or_eq_true (ps j).2 with h2 | h2 <;>
          rcases Bool.eq_false_or_eq_true (b j) with h3 | h3
        all_goals
          simp only [h1, h2, h3, Bool.xor_true, Bool.xor_false, Bool.not_true, Bool.not_false,
            bitSign_true, bitSign_false, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
            Int.cast_one, Int.cast_neg]
          rw [← ENNReal.ofReal_mul (by linarith)]
          congr 1; ring
      · intro v hne
        refine ite_eq_right fun h => hne ?_
        funext j; exact (Prod.mk.inj (congrFun h j)).2.symm
    · intro u hne
      have h0 : ((unifBits (n / 2)).map fun v j => (Bool.xor (u j) (v j), v j)) ps = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro v
        refine ite_eq_right fun h => hne ?_
        funext j
        have hj := congrFun h j
        have hv : v j = (ps j).2 := (Prod.mk.inj hj).2.symm
        have hx : Bool.xor (u j) (v j) = (ps j).1 := (Prod.mk.inj hj).1.symm
        dsimp only [u0]; rw [← hv, ← hx]
        cases u j <;> cases v j <;> rfl
      simp [h0]
  rw [← hpair_prod, PMF.bind_bind]
  congr 1; funext u
  rw [PMF.bind_map]
  rfl

private theorem eval_pairExpandHandler_unif (n : ℕ) :
    evalOracle (sampleOracle (unifBits (n / 2))) (pairExpandHandler n ()) = unifBits n := by
  have h0 : biasedProductDist (n / 2) (2 * (0 : ℝ)) (by norm_num) (by norm_num)
      (fun _ => !false) = unifBits (n / 2) := by
    ext x
    rw [biasedProductDist_apply, unifBits_eq_productDist, productDist_eq_pi,
      Cslib.Probability.PMF.pi_apply]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [mul_zero, add_zero]
  have h := eval_pairExpandHandler_biased n (δ := 0) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => false)
  rw [h0] at h
  rw [h]
  have hzero : pairedDist n 0 (by norm_num) (by norm_num) (fun _ => if false then 1 else -1)
      (fun _ => by simp) =
      pairedDist n 0 (by norm_num) (by norm_num) (fun _ => 0) (fun _ => Or.inl rfl) := by
    ext x
    rw [pairedDist_apply, pairedDist_apply]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [pairDist_apply]
  rw [hzero, pairedDist_zero]

/-- **Lemma 5.3** (`lemma:lbnd-sqrt-N-hard`, `main.tex:640-649`):
for `n ≥ 420` and `0 < ε ≤ 1`, any unconditional sampling algorithm distinguishing `π_n` from the
uniform mixture over `hardProductDist n ε ... b` must take at least `√n / (24 ε²)` samples. -/
theorem lbnd_sqrt_n_hard {n k : ℕ} (hn : 420 ≤ n) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1)
    {prog : ProbOracleComp (sampleSpec (Fin n → Bool)) Bool}
    (hq : prog.IsQueryBounded k)
    (hacc : (2 / 3 : ℝ) ≤ acceptProb (sampleOracle (unifBits n)) prog)
    (hrej :
      have hδ_le : ε / Real.sqrt n ≤ 1 / 4 := by
        have h400 : (400 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 400 ≤ n by omega)
        have h20 : (20 : ℝ) ≤ Real.sqrt n := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
        rw [div_le_iff₀ (by positivity)]; linarith
      (∑ b : Fin (n / 2) → Bool,
        ((unifBits (n / 2)) b).toReal *
          acceptProb (sampleOracle (hardProductDist n ε hε_pos.le hδ_le b)) prog) ≤ 1 / 3) :
    Real.sqrt n / (24 * ε ^ 2) ≤ (k : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have h20 : (20 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have h400 : (400 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 400 ≤ n by omega)
    linarith
  have hδ_le : ε / Real.sqrt n ≤ 1 / 4 := by rw [div_le_iff₀ hsqn_pos]; linarith
  have h2δ_le : 2 * (ε / Real.sqrt n) ≤ 1 / 2 := by linarith
  let prog' : ProbOracleComp (sampleSpec (Fin (n / 2) → Bool)) Bool :=
    simProg (pairExpandHandler n) prog
  have hq' : prog'.IsQueryBounded k := by
    refine isQueryBounded_simProg hq fun u => ?_
    cases u
    have h1 : (pairExpandHandler n ()).IsQueryBounded (1 + (0 + (0 + 0))) :=
      (ProbOracleComp.IsQueryBounded.query
        (spec := sampleSpec (Fin (n / 2) → Bool)) ()).bind fun _ =>
          (ProbOracleComp.IsQueryBounded.sample (spec := sampleSpec (Fin (n / 2) → Bool))
            (sampleUnifBits (n / 2))).bind fun _ =>
              (ProbOracleComp.IsQueryBounded.sample (spec := sampleSpec (Fin (n / 2) → Bool))
                (sampleUnifBits (n % 2))).bind fun _ => .pure _ 0
    exact h1.mono (by omega)
  have hacc' : (2 / 3 : ℝ) ≤ acceptProb (sampleOracle (unifBits (n / 2))) prog' := by
    dsimp only [prog']
    rw [acceptProb_eq_toReal, evalOracle_simProg]
    have hfun : (fun q => evalOracle (sampleOracle (unifBits (n / 2))) (pairExpandHandler n q)) =
        sampleOracle (unifBits n) := by
      funext u; cases u; rw [sampleOracle_apply]; exact eval_pairExpandHandler_unif n
    rw [hfun, ← acceptProb_eq_toReal]
    exact hacc
  have hrej' : (∑ b : Fin (n / 2) → Bool,
      ((unifBits (n / 2)) b).toReal *
        acceptProb (sampleOracle (biasedProductDist (n / 2) (2 * (ε / Real.sqrt n))
          (by positivity) h2δ_le b)) prog') ≤ 1 / 3 := by
    have hbij : (∑ b : Fin (n / 2) → Bool,
        ((unifBits (n / 2)) b).toReal *
          acceptProb (sampleOracle (biasedProductDist (n / 2) (2 * (ε / Real.sqrt n))
            (by positivity) h2δ_le b)) prog') =
        ∑ b : Fin (n / 2) → Bool,
          ((unifBits (n / 2)) b).toReal *
            acceptProb (sampleOracle (hardProductDist n ε hε_pos.le hδ_le b)) prog := by
      let notEquiv : (Fin (n / 2) → Bool) ≃ (Fin (n / 2) → Bool) :=
        { toFun := fun b j => !(b j)
          invFun := fun b j => !(b j)
          left_inv := fun b => funext fun j => Bool.not_not (b j)
          right_inv := fun b => funext fun j => Bool.not_not (b j) }
      refine Fintype.sum_equiv notEquiv _ _ fun b => ?_
      change ((unifBits (n / 2)) b).toReal *
          acceptProb (sampleOracle (biasedProductDist (n / 2) (2 * (ε / Real.sqrt n))
            (by positivity) h2δ_le b)) prog' =
        ((unifBits (n / 2)) (fun j => !(b j))).toReal *
          acceptProb (sampleOracle (hardProductDist n ε hε_pos.le hδ_le (fun j => !(b j)))) prog
      rw [unifBits_toReal, unifBits_toReal]
      congr 1
      dsimp only [prog']
      rw [acceptProb_eq_toReal, evalOracle_simProg]
      have hfun : (fun q => evalOracle (sampleOracle (biasedProductDist (n / 2)
          (2 * (ε / Real.sqrt n)) (by positivity) h2δ_le b)) (pairExpandHandler n q)) =
          sampleOracle (hardProductDist n ε hε_pos.le hδ_le (fun j => !(b j))) := by
        funext u; cases u
        rw [sampleOracle_apply, hardProductDist_eq_pairedDist]
        have hnot : b = fun j => !(!(b j)) := by funext j; simp
        have hstep := eval_pairExpandHandler_biased n (by positivity) hδ_le h2δ_le
          (fun j => !(b j))
        simpa only [← hnot] using hstep
      rw [hfun, ← acceptProb_eq_toReal]
    rw [hbij]
    exact hrej
  have hm1 : 1 ≤ n / 2 := by omega
  have hlb := biasedProduct_sample_lower_bound hm1 (by positivity) h2δ_le hq' hacc' hrej'
  have hcmp : Real.sqrt n / (24 * ε ^ 2) ≤
      1 / (6 * (2 * (ε / Real.sqrt n)) ^ 2 * Real.sqrt ((n / 2 : ℕ) : ℝ)) := by
    have hsq_half_pos : 0 < Real.sqrt ((n / 2 : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast hm1)
    have hsq_le : Real.sqrt ((n / 2 : ℕ) : ℝ) ≤ Real.sqrt n :=
      Real.sqrt_le_sqrt (by exact_mod_cast (show n / 2 ≤ n by omega))
    have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
    have hsimp : 1 / (6 * (2 * (ε / Real.sqrt n)) ^ 2 * Real.sqrt ((n / 2 : ℕ) : ℝ)) =
        (n : ℝ) / (24 * ε ^ 2 * Real.sqrt ((n / 2 : ℕ) : ℝ)) := by
      field_simp
      rw [hsq]; ring
    rw [hsimp, div_le_div_iff₀ (by positivity) (by positivity)]
    have hprod : Real.sqrt n * Real.sqrt ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
      calc Real.sqrt n * Real.sqrt ((n / 2 : ℕ) : ℝ)
          ≤ Real.sqrt n * Real.sqrt n := mul_le_mul_of_nonneg_left hsq_le (le_of_lt hsqn_pos)
        _ = (n : ℝ) := Real.mul_self_sqrt (le_of_lt hn_pos)
    have hpos24 : 0 < 24 * ε ^ 2 := by positivity
    nlinarith
  linarith

/-! ### Lemma 5.4 (`lemma:product-lbnd-sqrt-simulation-of-a-pair`) and Theorem 3.3 -/

/-- Equivalence between `Bool × Bool` and `Fin 2 → Bool`. -/
def fin2OfPair : Bool × Bool ≃ (Fin 2 → Bool) where
  toFun xy := ![xy.1, xy.2]
  invFun f := (f 0, f 1)
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun f => by funext i; fin_cases i <;> rfl

/-- Bias-oblivious 1-sample simulator for a 2-bit subcube query `q ∈ {0, 1, *}^2` to `ν_b`
(`main.tex:656-666`). -/
def simPairSubcube (q : BinSubcubeQuery 2) (x : Bool × Bool) : Bool × Bool :=
  let p := Bool.xor x.1 x.2
  match q 0, q 1 with
  | some a, some b => (a, b)
  | none, none => x
  | some false, none => (false, p)
  | some true, none => (true, !p)
  | none, some false => (p, false)
  | none, some true => (!p, true)

/-- **Lemma 5.4** (`lemma:product-lbnd-sqrt-simulation-of-a-pair`, `main.tex:651-674`):
for every `b ∈ {0, +1, -1}`, `0 ≤ δ < 1 / 4`, and every 2-bit subcube restriction `q`, applying
the bias-oblivious map `simPairSubcube q` to a single unconditional draw from `ν_b` produces the
exact distribution of `binSubcubeOracle (ν_b) q`. -/
theorem product_lbnd_sqrt_simulation_of_a_pair (b : ℤ) (hb : b = 0 ∨ b = 1 ∨ b = -1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 4) (q : BinSubcubeQuery 2) :
    (pairDist b hb δ hδ0 hδ.le).map (fun x => some (fin2OfPair (simPairSubcube q x))) =
      binSubcubeOracle ((pairDist b hb δ hδ0 hδ.le).map fin2OfPair) q := by
  classical
  let μ2 : PMF (Fin 2 → Bool) := (pairDist b hb δ hδ0 hδ.le).map fin2OfPair
  have hμ2_apply : ∀ y : Fin 2 → Bool,
      μ2 y = pairDist b hb δ hδ0 hδ.le (y 0, y 1) := by
    intro y
    rw [PMF.map_apply, tsum_eq_single (y 0, y 1)]
    · have hEq : fin2OfPair (y 0, y 1) = y := fin2OfPair.apply_symm_apply y
      rw [hEq, ite_eq_left rfl]
    · intro ab hne
      exact ite_eq_right fun h => hne (by
        have h' : fin2OfPair ab = fin2OfPair (y 0, y 1) :=
          h.symm.trans (fin2OfPair.apply_symm_apply y).symm
        exact fin2OfPair.injective h')
  have hμ2_supp : ∀ y : Fin 2 → Bool, y ∈ μ2.support := by
    intro y; rw [PMF.mem_support_iff, hμ2_apply]
    exact (PMF.mem_support_iff _ _).mp (pairDist_mem_support b hb hδ0 hδ (y 0, y 1))
  let yWit : Fin 2 → Bool := ![((q 0).getD false), ((q 1).getD false)]
  have hyWit : yWit ∈ binSubcubeEvent q := by
    rw [mem_binSubcubeEvent_iff]
    intro i c hi
    fin_cases i
    · have hi' : q 0 = some c := hi; simp [yWit, hi']
    · have hi' : q 1 = some c := hi; simp [yWit, hi']
  have hex : ∃ y ∈ binSubcubeEvent q, y ∈ μ2.support := ⟨yWit, hyWit, hμ2_supp yWit⟩
  rw [binSubcubeOracle_of_exists μ2 q hex]
  have hmap_some : (pairDist b hb δ hδ0 hδ.le).map
      (fun x => some (fin2OfPair (simPairSubcube q x))) =
      ((pairDist b hb δ hδ0 hδ.le).map (fun x => fin2OfPair (simPairSubcube q x))).map some := by
    rw [PMF.map_comp]; rfl
  rw [hmap_some]
  congr 1
  ext y
  rw [PMF.map_apply, tsum_fintype, condDist_eq_filter, PMF.filter_apply, tsum_fintype]
  simp_rw [Set.indicator_apply]
  have hsum_y : (∑ z : Fin 2 → Bool, if z ∈ binSubcubeEvent q then μ2 z else 0) =
      ∑ ab : Bool × Bool, if fin2OfPair ab ∈ binSubcubeEvent q then
        pairDist b hb δ hδ0 hδ.le ab else 0 := by
    refine Fintype.sum_equiv fin2OfPair.symm _ _ fun z => ?_
    have hEq : fin2OfPair (fin2OfPair.symm z) = z := fin2OfPair.apply_symm_apply z
    rw [hEq, hμ2_apply]
    rfl
  rw [hsum_y, hμ2_apply]
  have hmem_pair : ∀ ab : Bool × Bool,
      fin2OfPair ab ∈ binSubcubeEvent q ↔
        (∀ c, q 0 = some c → ab.1 = c) ∧ (∀ c, q 1 = some c → ab.2 = c) := by
    intro ab
    rw [mem_binSubcubeEvent_iff]
    constructor
    · intro h; exact ⟨fun c hc => h 0 c hc, fun c hc => h 1 c hc⟩
    · rintro ⟨h0, h1⟩ i c hi
      fin_cases i
      · exact h0 c hi
      · exact h1 c hi
  have hhalf_inv : (ENNReal.ofReal (1 / 2))⁻¹ = ENNReal.ofReal 2 := by
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  have hhalf_sum : ENNReal.ofReal (1 / 4 + (b : ℝ) * δ) +
      ENNReal.ofReal (1 / 4 - (b : ℝ) * δ) = ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_add (by rcases hb with rfl | rfl | rfl <;> push_cast <;> linarith)
      (by rcases hb with rfl | rfl | rfl <;> push_cast <;> linarith)]
    congr 1; ring
  have hhalf_sum' : ENNReal.ofReal (1 / 4 - (b : ℝ) * δ) +
      ENNReal.ofReal (1 / 4 + (b : ℝ) * δ) = ENNReal.ofReal (1 / 2) := by
    rw [add_comm]; exact hhalf_sum
  have h1_sum : ENNReal.ofReal (1 / 4 + (b : ℝ) * δ) + ENNReal.ofReal (1 / 4 - (b : ℝ) * δ) +
      (ENNReal.ofReal (1 / 4 - (b : ℝ) * δ) + ENNReal.ofReal (1 / 4 + (b : ℝ) * δ)) = 1 := by
    rw [hhalf_sum, add_comm (ENNReal.ofReal (1 / 4 - (b : ℝ) * δ)), hhalf_sum,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have h2_plus : ENNReal.ofReal (1 / 4 + (b : ℝ) * δ) + ENNReal.ofReal (1 / 4 + (b : ℝ) * δ) =
      ENNReal.ofReal (1 / 4 + (b : ℝ) * δ) * ENNReal.ofReal 2 := by
    rw [← ENNReal.ofReal_add (by rcases hb with rfl | rfl | rfl <;> push_cast <;> linarith)
      (by rcases hb with rfl | rfl | rfl <;> push_cast <;> linarith),
      ← ENNReal.ofReal_mul (by rcases hb with rfl | rfl | rfl <;> push_cast <;> linarith)]
    congr 1; ring
  have h2_minus : ENNReal.ofReal (1 / 4 - (b : ℝ) * δ) + ENNReal.ofReal (1 / 4 - (b : ℝ) * δ) =
      ENNReal.ofReal (1 / 4 - (b : ℝ) * δ) * ENNReal.ofReal 2 := by
    rw [← ENNReal.ofReal_add (by rcases hb with rfl | rfl | rfl <;> push_cast <;> linarith)
      (by rcases hb with rfl | rfl | rfl <;> push_cast <;> linarith),
      ← ENNReal.ofReal_mul (by rcases hb with rfl | rfl | rfl <;> push_cast <;> linarith)]
    congr 1; ring
  have hpos_p : ENNReal.ofReal (1 / 4 + (b : ℝ) * δ) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by rcases hb with rfl | rfl | rfl <;> push_cast <;> linarith)).ne'
  have hpos_m : ENNReal.ofReal (1 / 4 - (b : ℝ) * δ) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by rcases hb with rfl | rfl | rfl <;> push_cast <;> linarith)).ne'
  have hne_top_p : ENNReal.ofReal (1 / 4 + (b : ℝ) * δ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hne_top_m : ENNReal.ofReal (1 / 4 - (b : ℝ) * δ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hy_eq : ∀ a₁ a₂ : Bool, (y = fin2OfPair (a₁, a₂)) ↔ (y 0 = a₁ ∧ y 1 = a₂) := by
    intro a₁ a₂
    constructor
    · intro h; subst h; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩
      funext i
      fin_cases i
      · exact h0
      · exact h1
  have hy_mem : y ∈ binSubcubeEvent q ↔
      (∀ c, q 0 = some c → y 0 = c) ∧ (∀ c, q 1 = some c → y 1 = c) := by
    have h := hmem_pair (y 0, y 1)
    rwa [show fin2OfPair (y 0, y 1) = y from fin2OfPair.apply_symm_apply y] at h
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  rcases hq0 : q 0 with _ | a0 <;> rcases hq1 : q 1 with _ | a1 <;>
    cases hy0 : y 0 <;> cases hy1 : y 1
  all_goals try cases a0
  all_goals try cases a1
  all_goals
    simp only [simPairSubcube, hy_eq, hy_mem, hmem_pair, pairDist_apply, hq0, hq1, hy0, hy1,
      Bool.xor_true, Bool.xor_false, Bool.not_true, Bool.not_false,
      Bool.true_eq_false, Bool.false_eq_true, Option.some.injEq,
      ↓reduceIte, and_true, and_false, forall_const, forall_eq', imp_self,
      IsEmpty.forall_iff, reduceCtorEq, add_zero, zero_add, zero_mul]
  all_goals
    first
    | rw [h1_sum, inv_one, mul_one]
    | rw [hhalf_sum, hhalf_inv, h2_plus]
    | rw [hhalf_sum, hhalf_inv, h2_minus]
    | rw [hhalf_sum', hhalf_inv, h2_plus]
    | rw [hhalf_sum', hhalf_inv, h2_minus]
    | (rw [ENNReal.mul_inv_cancel hpos_p hne_top_p]; exact h1_sum)
    | (rw [ENNReal.mul_inv_cancel hpos_m hne_top_m]; exact h1_sum)

/-- Lift `simPairSubcube` coordinate-pair-wise to simulate any `n`-bit binary subcube query `q`
using 1 unconditional sample `x ∈ {0, 1}^n` (`main.tex:678`). -/
def simPairedSubcube (n : ℕ) (q : BinSubcubeQuery n) (x : Fin n → Bool) : Fin n → Bool :=
  pairSplitEquiv n
    (fun j =>
      simPairSubcube ![q ⟨2 * j.val, by omega⟩, q ⟨2 * j.val + 1, by omega⟩]
        (x ⟨2 * j.val, by omega⟩, x ⟨2 * j.val + 1, by omega⟩),
     fun r => (q ⟨2 * (n / 2) + r.val, by omega⟩).getD (x ⟨2 * (n / 2) + r.val, by omega⟩))

private theorem eval_simPairedSubcube (n : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 4)
    (bs : Fin (n / 2) → ℤ) (hbs : ∀ j, bs j = 0 ∨ bs j = 1 ∨ bs j = -1)
    (q : BinSubcubeQuery n) :
    (pairedDist n δ hδ0 hδ.le bs hbs).map (fun x => some (simPairedSubcube n q x)) =
      binSubcubeOracle (pairedDist n δ hδ0 hδ.le bs hbs) q := by
  classical
  let μ := pairedDist n δ hδ0 hδ.le bs hbs
  have hμ_supp : ∀ x : Fin n → Bool, x ∈ μ.support := by
    intro x
    rw [PMF.mem_support_iff, pairedDist_apply]
    refine mul_ne_zero ?_ (ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
    rw [Finset.prod_ne_zero_iff]
    exact fun j _ => (PMF.mem_support_iff _ _).mp (pairDist_mem_support _ _ hδ0 hδ _)
  let xWit : Fin n → Bool := fun i => (q i).getD false
  have hxWit : xWit ∈ binSubcubeEvent q := by
    rw [mem_binSubcubeEvent_iff]; intro i c hi; simp [xWit, hi]
  have hex : ∃ x ∈ binSubcubeEvent q, x ∈ μ.support := ⟨xWit, hxWit, hμ_supp xWit⟩
  rw [binSubcubeOracle_of_exists μ q hex]
  have hmap_some : μ.map (fun x => some (simPairedSubcube n q x)) =
      (μ.map (simPairedSubcube n q)).map some := by rw [PMF.map_comp]; rfl
  rw [hmap_some]
  congr 1
  let qPair : Fin (n / 2) → BinSubcubeQuery 2 :=
    fun j => ![q ⟨2 * j.val, by omega⟩, q ⟨2 * j.val + 1, by omega⟩]
  let pairCond : Fin (n / 2) → PMF (Bool × Bool) := fun j =>
    (pairDist (bs j) (hbs j) δ hδ0 hδ.le).map (simPairSubcube (qPair j))
  let remCond : Fin (n % 2) → PMF Bool := fun r =>
    (bernoulliPMF (1 / 2) ⟨by norm_num, by norm_num⟩).map
      (fun bit => (q ⟨2 * (n / 2) + r.val, by omega⟩).getD bit)
  have hlhs : μ.map (simPairedSubcube n q) =
      (productDist pairCond).bind fun ps =>
        (productDist remCond).map fun rem => pairSplitEquiv n (ps, rem) := by
    dsimp only [μ]
    rw [pairedDist_eq_bind, PMF.map_bind]
    have hstep1 : ∀ ps : Fin (n / 2) → Bool × Bool,
        ((unifBits (n % 2)).map (fun rem => pairSplitEquiv n (ps, rem))).map
          (simPairedSubcube n q) =
        (productDist remCond).map
          (fun rem => pairSplitEquiv n (fun j => simPairSubcube (qPair j) (ps j), rem)) := by
      intro ps
      rw [PMF.map_comp]
      have hcomp_rem : (simPairedSubcube n q ∘ fun rem => pairSplitEquiv n (ps, rem)) =
          (fun rem => pairSplitEquiv n (fun j => simPairSubcube (qPair j) (ps j), rem)) ∘
            (fun rem r => (q ⟨2 * (n / 2) + r.val, by omega⟩).getD (rem r)) := by
        funext rem
        dsimp only [Function.comp_apply, simPairedSubcube]
        congr 1; apply Prod.ext
        · funext j
          simp [pairSplitEquiv_apply_even, pairSplitEquiv_apply_odd, qPair]
        · funext r
          simp [pairSplitEquiv_apply_rem]
      rw [hcomp_rem, ← PMF.map_comp]
      congr 1
      rw [unifBits_eq_productDist]
      ext rem
      rw [PMF.map_apply, tsum_fintype]
      simp_rw [productDist_eq_pi, Cslib.Probability.PMF.pi_apply]
      trans (∏ r : Fin (n % 2),
        ∑ bit : Bool,
          if rem r = (q ⟨2 * (n / 2) + r.val, by omega⟩).getD bit then
            bernoulliPMF (1 / 2) ⟨by norm_num, by norm_num⟩ bit
          else 0)
      · rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun rem' _ => ?_
        by_cases h : rem = fun r => (q ⟨2 * (n / 2) + r.val, by omega⟩).getD (rem' r)
        · rw [ite_eq_left h]
          refine Finset.prod_congr rfl fun r _ => by rw [ite_eq_left (congrFun h r)]
        · rw [ite_eq_right h]
          have hne : ∃ r : Fin (n % 2),
              rem r ≠ (q ⟨2 * (n / 2) + r.val, by omega⟩).getD (rem' r) := by
            by_contra hall; push Not at hall; exact h (funext hall)
          obtain ⟨r, hr⟩ := hne
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right hr)
      · refine Finset.prod_congr rfl fun r _ => ?_
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_congr rfl fun bit _ => ?_
        by_cases h : rem r = (q ⟨2 * (n / 2) + r.val, by omega⟩).getD bit <;> simp [h]
    simp_rw [hstep1]
    have hmap_pair : (productDist fun j => pairDist (bs j) (hbs j) δ hδ0 hδ.le).map
        (fun ps j => simPairSubcube (qPair j) (ps j)) = productDist pairCond := by
      ext ps
      rw [PMF.map_apply, tsum_fintype]
      simp_rw [productDist_eq_pi, Cslib.Probability.PMF.pi_apply]
      trans (∏ j : Fin (n / 2),
        ∑ ab : Bool × Bool,
          if ps j = simPairSubcube (qPair j) ab then
            pairDist (bs j) (hbs j) δ hδ0 hδ.le ab
          else 0)
      · rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun ps' _ => ?_
        by_cases h : ps = fun j => simPairSubcube (qPair j) (ps' j)
        · rw [ite_eq_left h]
          refine Finset.prod_congr rfl fun j _ => by rw [ite_eq_left (congrFun h j)]
        · rw [ite_eq_right h]
          have hne : ∃ j : Fin (n / 2), ps j ≠ simPairSubcube (qPair j) (ps' j) := by
            by_contra hall; push Not at hall; exact h (funext hall)
          obtain ⟨j, hj⟩ := hne
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
      · refine Finset.prod_congr rfl fun j _ => ?_
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_congr rfl fun ab _ => ?_
        by_cases h : ps j = simPairSubcube (qPair j) ab <;> simp [h]
    rw [← hmap_pair, PMF.bind_map]
    rfl
  rw [hlhs]
  ext y
  set ps0 := ((pairSplitEquiv n).symm y).1
  set rem0 := ((pairSplitEquiv n).symm y).2
  have hlhs_y :
      ((productDist pairCond).bind fun ps =>
        (productDist remCond).map fun rem => pairSplitEquiv n (ps, rem)) y =
      (∏ j : Fin (n / 2), pairCond j (ps0 j)) * ∏ r : Fin (n % 2), remCond r (rem0 r) := by
    rw [PMF.bind_apply, tsum_eq_single ps0]
    · rw [PMF.map_apply, tsum_eq_single rem0]
      · rw [(pairSplitEquiv n).apply_symm_apply y, ite_eq_left rfl, productDist_eq_pi,
          productDist_eq_pi, Cslib.Probability.PMF.pi_apply, Cslib.Probability.PMF.pi_apply]
      · intro rem hne
        refine ite_eq_right fun h => hne ?_
        have h2 := (pairSplitEquiv n).injective
          (h.symm.trans ((pairSplitEquiv n).apply_symm_apply y).symm)
        exact (Prod.mk.inj h2).2
    · intro ps hne
      have h0 : ((productDist remCond).map fun rem => pairSplitEquiv n (ps, rem)) y = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro rem
        refine ite_eq_right fun h => hne ?_
        have h2 := (pairSplitEquiv n).injective
          (h.symm.trans ((pairSplitEquiv n).apply_symm_apply y).symm)
        exact (Prod.mk.inj h2).1
      simp [h0]
  rw [hlhs_y]
  let Zpair : Fin (n / 2) → ENNReal := fun j =>
    ∑ ab : Bool × Bool,
      if fin2OfPair ab ∈ binSubcubeEvent (qPair j) then
        pairDist (bs j) (hbs j) δ hδ0 hδ.le ab
      else 0
  let Zrem : Fin (n % 2) → ENNReal := fun r =>
    ∑ bit : Bool,
      if ∀ c, q ⟨2 * (n / 2) + r.val, by omega⟩ = some c → bit = c then
        bernoulliPMF (1 / 2) ⟨by norm_num, by norm_num⟩ bit
      else 0
  have hpairCond_eq : ∀ j : Fin (n / 2),
      pairCond j (ps0 j) =
        (if fin2OfPair (ps0 j) ∈ binSubcubeEvent (qPair j) then
          pairDist (bs j) (hbs j) δ hδ0 hδ.le (ps0 j)
        else 0) * (Zpair j)⁻¹ := by
    intro j
    have hlem := product_lbnd_sqrt_simulation_of_a_pair (bs j) (hbs j) hδ0 hδ (qPair j)
    let μ2 : PMF (Fin 2 → Bool) := (pairDist (bs j) (hbs j) δ hδ0 hδ.le).map fin2OfPair
    have hμ2_apply : ∀ z : Fin 2 → Bool,
        μ2 z = pairDist (bs j) (hbs j) δ hδ0 hδ.le (z 0, z 1) := by
      intro z
      rw [PMF.map_apply, tsum_eq_single (z 0, z 1)]
      · have hEq : fin2OfPair (z 0, z 1) = z := fin2OfPair.apply_symm_apply z
        rw [hEq, ite_eq_left rfl]
      · intro ab hne
        exact ite_eq_right fun h => hne (by
          have h' : fin2OfPair ab = fin2OfPair (z 0, z 1) :=
            h.symm.trans (fin2OfPair.apply_symm_apply z).symm
          exact fin2OfPair.injective h')
    let zWit : Fin 2 → Bool := ![((qPair j 0).getD false), ((qPair j 1).getD false)]
    have hex2 : ∃ z ∈ binSubcubeEvent (qPair j), z ∈ μ2.support := by
      refine ⟨zWit, ?_, ?_⟩
      · rw [mem_binSubcubeEvent_iff]; intro i c hi
        fin_cases i
        · have hi' : qPair j 0 = some c := hi; simp [zWit, hi']
        · have hi' : qPair j 1 = some c := hi; simp [zWit, hi']
      · rw [PMF.mem_support_iff, hμ2_apply]
        exact (PMF.mem_support_iff _ _).mp (pairDist_mem_support _ _ hδ0 hδ _)
    rw [binSubcubeOracle_of_exists μ2 (qPair j) hex2] at hlem
    have hval :=
      congrArg (fun p : PMF (Option (Fin 2 → Bool)) => p (some (fin2OfPair (ps0 j)))) hlem
    have hl : ((pairDist (bs j) (hbs j) δ hδ0 hδ.le).map
        (fun x => some (fin2OfPair (simPairSubcube (qPair j) x)))) (some (fin2OfPair (ps0 j))) =
        pairCond j (ps0 j) := by
      rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun ab => ?_
      have hiff : some (fin2OfPair (ps0 j)) = some (fin2OfPair (simPairSubcube (qPair j) ab)) ↔
          ps0 j = simPairSubcube (qPair j) ab := by
        constructor
        · intro h; exact fin2OfPair.injective (Option.some.inj h)
        · intro h; rw [h]
      by_cases hc : ps0 j = simPairSubcube (qPair j) ab
      · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
      · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc]
    have hr : ((condDist μ2 (binSubcubeEvent (qPair j)) hex2).map some)
        (some (fin2OfPair (ps0 j))) =
        (if fin2OfPair (ps0 j) ∈ binSubcubeEvent (qPair j) then
          pairDist (bs j) (hbs j) δ hδ0 hδ.le (ps0 j)
        else 0) * (Zpair j)⁻¹ := by
      rw [PMF.map_apply, tsum_eq_single (fin2OfPair (ps0 j))]
      · rw [ite_eq_left rfl, condDist_eq_filter, PMF.filter_apply, tsum_fintype]
        simp_rw [Set.indicator_apply]
        rw [hμ2_apply]
        have hden : (∑ z : Fin 2 → Bool, if z ∈ binSubcubeEvent (qPair j) then μ2 z else 0) =
            Zpair j := by
          dsimp only [Zpair]
          refine Fintype.sum_equiv fin2OfPair.symm _ _ fun z => ?_
          rw [fin2OfPair.apply_symm_apply z, hμ2_apply]; rfl
        rw [hden]; rfl
      · intro z hz; exact ite_eq_right fun h => hz (Option.some.inj h).symm
    rw [← hl, hval, hr]
  have hremCond_eq : ∀ r : Fin (n % 2),
      remCond r (rem0 r) =
        (if ∀ c, q ⟨2 * (n / 2) + r.val, by omega⟩ = some c → rem0 r = c then
          bernoulliPMF (1 / 2) ⟨by norm_num, by norm_num⟩ (rem0 r)
        else 0) * (Zrem r)⁻¹ := by
    intro r
    dsimp only [remCond, Zrem]
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool, Fintype.sum_bool]
    have hhalf : ∀ b : Bool,
        bernoulliPMF (1 / 2) ⟨by norm_num, by norm_num⟩ b = (2 : ENNReal)⁻¹ := by
      intro b
      cases b
      · rw [bernoulliPMF_eq_coin, Cslib.Probability.PMF.coin_apply, ite_eq_right Bool.false_ne_true,
          show (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
          ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
      · rw [bernoulliPMF_eq_coin, Cslib.Probability.PMF.coin_apply, ite_eq_left rfl]
        change ENNReal.ofReal (1 / 2) = (2 : ENNReal)⁻¹
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
          ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
    simp_rw [hhalf]
    have h1 : (2 : ENNReal)⁻¹ + (2 : ENNReal)⁻¹ = 1 := by
      simpa [one_div] using ENNReal.add_halves (1 : ENNReal)
    have hmul : (2 : ENNReal)⁻¹ * 2 = 1 :=
      ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top
    cases hqr : q ⟨2 * (n / 2) + r.val, by omega⟩ with
    | none =>
      cases hrm : rem0 r <;> simp [h1]
    | some c =>
      cases c <;> cases hrm : rem0 r <;> simp [h1, hmul]
  have hZpair_ne0 : ∀ j : Fin (n / 2), Zpair j ≠ 0 := by
    intro j h0
    let ab : Bool × Bool := ((qPair j 0).getD false, (qPair j 1).getD false)
    have hmem : fin2OfPair ab ∈ binSubcubeEvent (qPair j) := by
      rw [mem_binSubcubeEvent_iff]; intro i c hi
      fin_cases i
      · have hi' : qPair j 0 = some c := hi; simp [ab, fin2OfPair, hi']
      · have hi' : qPair j 1 = some c := hi; simp [ab, fin2OfPair, hi']
    have hle : pairDist (bs j) (hbs j) δ hδ0 hδ.le ab ≤ Zpair j := by
      have := Finset.single_le_sum (f := fun ab' : Bool × Bool =>
        if fin2OfPair ab' ∈ binSubcubeEvent (qPair j) then
          pairDist (bs j) (hbs j) δ hδ0 hδ.le ab' else 0) (fun _ _ => zero_le) (Finset.mem_univ ab)
      simpa [hmem] using this
    rw [h0, le_zero_iff] at hle
    exact (PMF.mem_support_iff _ _).mp (pairDist_mem_support _ _ hδ0 hδ ab) hle
  have hZpair_nt : ∀ j : Fin (n / 2), Zpair j ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (by
      calc Zpair j ≤ ∑ ab : Bool × Bool, pairDist (bs j) (hbs j) δ hδ0 hδ.le ab :=
            Finset.sum_le_sum fun ab _ => by split_ifs <;> simp
        _ = 1 := by
            have hts := PMF.tsum_coe (pairDist (bs j) (hbs j) δ hδ0 hδ.le)
            rwa [tsum_fintype] at hts)
  have hZrem_ne0 : ∀ r : Fin (n % 2), Zrem r ≠ 0 := by
    intro r h0
    let bit : Bool := (q ⟨2 * (n / 2) + r.val, by omega⟩).getD false
    have hmem : ∀ c, q ⟨2 * (n / 2) + r.val, by omega⟩ = some c → bit = c := fun c hc => by
      simp [bit, hc]
    have hle : bernoulliPMF (1 / 2) ⟨by norm_num, by norm_num⟩ bit ≤ Zrem r := by
      have h1 := Finset.single_le_sum (f := fun b : Bool =>
        if ∀ c, q ⟨2 * (n / 2) + r.val, by omega⟩ = some c → b = c then
          bernoulliPMF (1 / 2) ⟨by norm_num, by norm_num⟩ b else 0)
        (fun _ _ => zero_le) (Finset.mem_univ bit)
      rw [ite_eq_left hmem] at h1
      exact h1
    rw [h0, le_zero_iff, bernoulliPMF_eq_coin, Cslib.Probability.PMF.coin_apply] at hle
    cases bit <;> norm_num at hle
  have hZrem_nt : ∀ r : Fin (n % 2), Zrem r ≠ ⊤ := fun r =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (by
      calc Zrem r ≤ ∑ b : Bool, bernoulliPMF (1 / 2) ⟨by norm_num, by norm_num⟩ b :=
            Finset.sum_le_sum fun b _ => by split_ifs <;> simp
        _ = 1 := by
            have hts := PMF.tsum_coe (bernoulliPMF (1 / 2) ⟨by norm_num, by norm_num⟩)
            rwa [tsum_fintype] at hts)
  have hev_iff : ∀ x : Fin n → Bool,
      x ∈ binSubcubeEvent q ↔
        (∀ j : Fin (n / 2), fin2OfPair (((pairSplitEquiv n).symm x).1 j) ∈
          binSubcubeEvent (qPair j)) ∧
        (∀ r : Fin (n % 2), ∀ c, q ⟨2 * (n / 2) + r.val, by omega⟩ = some c →
          ((pairSplitEquiv n).symm x).2 r = c) := by
    intro x
    rw [mem_binSubcubeEvent_iff]
    constructor
    · intro hx
      refine ⟨fun j => ?_, fun r c hc => by rw [pairSplitEquiv_symm_snd]; exact hx _ c hc⟩
      rw [mem_binSubcubeEvent_iff]
      intro i c hi
      fin_cases i
      · have hi' : q ⟨2 * j.val, by omega⟩ = some c := hi
        simpa [fin2OfPair, pairSplitEquiv_symm_fst] using hx ⟨2 * j.val, by omega⟩ c hi'
      · have hi' : q ⟨2 * j.val + 1, by omega⟩ = some c := hi
        simpa [fin2OfPair, pairSplitEquiv_symm_fst] using hx ⟨2 * j.val + 1, by omega⟩ c hi'
    · rintro ⟨hp, hr⟩ i c hi
      by_cases hlt : i.val / 2 < n / 2
      · let j : Fin (n / 2) := ⟨i.val / 2, hlt⟩
        have hj := (mem_binSubcubeEvent_iff _ _).mp (hp j)
        by_cases he : i.val % 2 = 0
        · have hi_eq : i = ⟨2 * j.val, by omega⟩ := by ext; dsimp only [j]; omega
          rw [hi_eq] at hi ⊢
          simpa [fin2OfPair, pairSplitEquiv_symm_fst] using hj 0 c hi
        · have hi_eq : i = ⟨2 * j.val + 1, by omega⟩ := by ext; dsimp only [j]; omega
          rw [hi_eq] at hi ⊢
          simpa [fin2OfPair, pairSplitEquiv_symm_fst] using hj 1 c hi
      · have hi_eq : i = ⟨2 * (n / 2) + 0, by omega⟩ := by ext; dsimp only; omega
        rw [hi_eq] at hi ⊢
        simpa [pairSplitEquiv_symm_snd] using hr ⟨0, by omega⟩ c hi
  have hμ_factor : ∀ x : Fin n → Bool,
      μ x = (∏ j : Fin (n / 2), pairDist (bs j) (hbs j) δ hδ0 hδ.le
          (((pairSplitEquiv n).symm x).1 j)) *
        ∏ r : Fin (n % 2), bernoulliPMF (1 / 2) ⟨by norm_num, by norm_num⟩
          (((pairSplitEquiv n).symm x).2 r) := by
    intro x
    dsimp only [μ]
    rw [pairedDist_apply]
    simp_rw [pairSplitEquiv_symm_fst]
    congr 1
    have hbit : ∀ b : Bool,
        bernoulliPMF (1 / 2) ⟨by norm_num, by norm_num⟩ b = (2 : ENNReal)⁻¹ := by
      intro b
      cases b
      · rw [bernoulliPMF_eq_coin, Cslib.Probability.PMF.coin_apply, ite_eq_right Bool.false_ne_true,
          show (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
          ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
      · rw [bernoulliPMF_eq_coin, Cslib.Probability.PMF.coin_apply, ite_eq_left rfl]
        change ENNReal.ofReal (1 / 2) = (2 : ENNReal)⁻¹
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
          ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
    simp_rw [hbit]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.inv_pow]
  have hden : (∑' x : Fin n → Bool, if x ∈ binSubcubeEvent q then μ x else 0) =
      (∏ j : Fin (n / 2), Zpair j) * (∏ r : Fin (n % 2), Zrem r) := by
    rw [tsum_fintype]
    have heq := Fintype.sum_equiv (pairSplitEquiv n).symm
      (fun x : Fin n → Bool => if x ∈ binSubcubeEvent q then μ x else 0)
      (fun pr =>
        (∏ j : Fin (n / 2),
          if fin2OfPair (pr.1 j) ∈ binSubcubeEvent (qPair j) then
            pairDist (bs j) (hbs j) δ hδ0 hδ.le (pr.1 j) else 0) *
        (∏ r : Fin (n % 2),
          if ∀ c, q ⟨2 * (n / 2) + r.val, by omega⟩ = some c → pr.2 r = c then
            bernoulliPMF (1 / 2) ⟨by norm_num, by norm_num⟩ (pr.2 r) else 0))
      (fun x => by
        by_cases hx : x ∈ binSubcubeEvent q
        · rw [ite_eq_left hx, hμ_factor x]
          obtain ⟨hp, hr⟩ := (hev_iff x).mp hx
          congr 1
          · refine Finset.prod_congr rfl fun j _ => (ite_eq_left (hp j)).symm
          · refine Finset.prod_congr rfl fun r _ => (ite_eq_left (hr r)).symm
        · rw [ite_eq_right hx]
          have hnot := mt (hev_iff x).mpr hx
          rw [not_and_or] at hnot
          symm
          rcases hnot with hnp | hnr
          · push Not at hnp; obtain ⟨j, hj⟩ := hnp
            rw [Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj), zero_mul]
          · have hnr' : ∃ r : Fin (n % 2),
                ¬∀ c, q ⟨2 * (n / 2) + r.val, by omega⟩ = some c →
                  ((pairSplitEquiv n).symm x).2 r = c := by
              by_contra hall; push Not at hall; exact hnr hall
            obtain ⟨r, hr⟩ := hnr'
            rw [Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right hr), mul_zero])
    rw [heq, Fintype.sum_prod_type]
    have hpull1 :
        (∑ pr1 : Fin (n / 2) → Bool × Bool, ∑ pr2 : Fin (n % 2) → Bool,
          (∏ j : Fin (n / 2),
            if fin2OfPair (pr1 j) ∈ binSubcubeEvent (qPair j) then
              pairDist (bs j) (hbs j) δ hδ0 hδ.le (pr1 j) else 0) *
          (∏ r : Fin (n % 2),
            if ∀ c, q ⟨2 * (n / 2) + r.val, by omega⟩ = some c → pr2 r = c then
              bernoulliPMF (1 / 2) ⟨by norm_num, by norm_num⟩ (pr2 r) else 0)) =
        (∑ pr1 : Fin (n / 2) → Bool × Bool,
          ∏ j : Fin (n / 2),
            if fin2OfPair (pr1 j) ∈ binSubcubeEvent (qPair j) then
              pairDist (bs j) (hbs j) δ hδ0 hδ.le (pr1 j) else 0) *
        (∑ pr2 : Fin (n % 2) → Bool,
          ∏ r : Fin (n % 2),
            if ∀ c, q ⟨2 * (n / 2) + r.val, by omega⟩ = some c → pr2 r = c then
              bernoulliPMF (1 / 2) ⟨by norm_num, by norm_num⟩ (pr2 r) else 0) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hpull1,
      ← Fintype.prod_sum (fun (j : Fin (n / 2)) (ab : Bool × Bool) =>
        if fin2OfPair ab ∈ binSubcubeEvent (qPair j) then
          pairDist (bs j) (hbs j) δ hδ0 hδ.le ab else 0),
      ← Fintype.prod_sum (fun (r : Fin (n % 2)) (bit : Bool) =>
        if ∀ c, q ⟨2 * (n / 2) + r.val, by omega⟩ = some c → bit = c then
          bernoulliPMF (1 / 2) ⟨by norm_num, by norm_num⟩ bit else 0)]
  rw [condDist_eq_filter, PMF.filter_apply]
  simp_rw [Set.indicator_apply]
  rw [hden]
  simp_rw [hpairCond_eq, hremCond_eq, Finset.prod_mul_distrib]
  have hinv_pair : (∏ j : Fin (n / 2), (Zpair j)⁻¹) = (∏ j : Fin (n / 2), Zpair j)⁻¹ := by
    clear * - hZpair_ne0 hZpair_nt
    induction (Finset.univ : Finset (Fin (n / 2))) using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj, ih,
        ENNReal.mul_inv (Or.inl (hZpair_ne0 j)) (Or.inl (hZpair_nt j))]
  have hinv_rem : (∏ r : Fin (n % 2), (Zrem r)⁻¹) = (∏ r : Fin (n % 2), Zrem r)⁻¹ := by
    clear * - hZrem_ne0 hZrem_nt
    induction (Finset.univ : Finset (Fin (n % 2))) using Finset.induction_on with
    | empty => simp
    | insert r s hr ih =>
      rw [Finset.prod_insert hr, Finset.prod_insert hr, ih,
        ENNReal.mul_inv (Or.inl (hZrem_ne0 r)) (Or.inl (hZrem_nt r))]
  rw [hinv_pair, hinv_rem,
    ENNReal.mul_inv
      (Or.inl (Finset.prod_ne_zero_iff.mpr fun j _ => hZpair_ne0 j))
      (Or.inl (ENNReal.prod_ne_top fun j _ => hZpair_nt j))]
  have hnum :
      (∏ j : Fin (n / 2),
        if fin2OfPair (ps0 j) ∈ binSubcubeEvent (qPair j) then
          pairDist (bs j) (hbs j) δ hδ0 hδ.le (ps0 j) else 0) *
      (∏ r : Fin (n % 2),
        if ∀ c, q ⟨2 * (n / 2) + r.val, by omega⟩ = some c → rem0 r = c then
          bernoulliPMF (1 / 2) ⟨by norm_num, by norm_num⟩ (rem0 r) else 0) =
      if y ∈ binSubcubeEvent q then μ y else 0 := by
    by_cases hy : y ∈ binSubcubeEvent q
    · rw [ite_eq_left hy, hμ_factor y]
      obtain ⟨hp, hr⟩ := (hev_iff y).mp hy
      congr 1
      · refine Finset.prod_congr rfl fun j _ => ite_eq_left (hp j)
      · refine Finset.prod_congr rfl fun r _ => ite_eq_left (hr r)
    · rw [ite_eq_right hy]
      have hnot := mt (hev_iff y).mpr hy
      rw [not_and_or] at hnot
      rcases hnot with hnp | hnr
      · push Not at hnp; obtain ⟨j, hj⟩ := hnp
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj), zero_mul]
      · have hnr' : ∃ r : Fin (n % 2),
            ¬∀ c, q ⟨2 * (n / 2) + r.val, by omega⟩ = some c → rem0 r = c := by
          by_contra hall; push Not at hall; exact hnr hall
        obtain ⟨r, hr⟩ := hnr'
        rw [Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right hr), mul_zero]
  rw [← hnum]
  ring

/-- **Theorem 3.3** (`th:lbnd-independence`, `main.tex:254, 675-681`):
every binary subcube `ε`-tester for `ProductProperty n (fun _ => Bool)` (with `n ≥ 420` and
`0 < ε ≤ 1 / 640`) must make at least `√n / (9830400 ε²)` queries (`Ω(√n / ε²)`). -/
theorem lbnd_independence {n k : ℕ} (hn : 420 ≤ n) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 640)
    {prog : ProbOracleComp (binSubcubeSpec n) Bool}
    (htest : IsEpsTester (binSubcubeOracle (n := n)) (ProductProperty n (fun _ => Bool)) ε prog)
    (hq : prog.IsQueryBounded k) :
    Real.sqrt n / (9830400 * ε ^ 2) ≤ (k : ℝ) := by
  let ε' : ℝ := 640 * ε
  have hε'_pos : 0 < ε' := by positivity
  have hε'_le1 : ε' ≤ 1 := by dsimp only [ε']; linarith
  have h20 : (20 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have h400 : (400 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 400 ≤ n by omega)
    linarith
  have hδ_lt : ε' / Real.sqrt n < 1 / 4 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  let simHandler : (q : BinSubcubeQuery n) →
      ProbOracleComp (sampleSpec (Fin n → Bool)) (binSubcubeSpec n q) := fun q => do
    let x ← ProbOracleComp.query (spec := sampleSpec (Fin n → Bool)) ()
    pure (some (simPairedSubcube n q x))
  let progSample : ProbOracleComp (sampleSpec (Fin n → Bool)) Bool := simProg simHandler prog
  have hqSample : progSample.IsQueryBounded k :=
    isQueryBounded_simProg hq fun q =>
      (ProbOracleComp.IsQueryBounded.query ()).bind fun _ => .pure _ 0
  have hsim_eval : ∀ (bs : Fin (n / 2) → ℤ) (hbs : ∀ j, bs j = 0 ∨ bs j = 1 ∨ bs j = -1),
      acceptProb (sampleOracle (pairedDist n (ε' / Real.sqrt n) (by positivity) hδ_lt.le bs hbs))
          progSample =
        acceptProb (binSubcubeOracle
          (pairedDist n (ε' / Real.sqrt n) (by positivity) hδ_lt.le bs hbs)) prog := by
    intro bs hbs
    dsimp only [progSample]
    rw [acceptProb_eq_toReal, evalOracle_simProg, acceptProb_eq_toReal]
    refine congrArg (fun p : PMF Bool => (p true).toReal) (evalOracle_congr (fun q => ?_) prog)
    simp only [simHandler, evalOracle_bind, evalOracle_query, evalOracle_pure, sampleOracle_apply]
    exact eval_simPairedSubcube n (by positivity) hδ_lt bs hbs q
  have hacc : (2 / 3 : ℝ) ≤ acceptProb (sampleOracle (unifBits n)) progSample := by
    have h0 := hsim_eval (fun _ => 0) (fun _ => Or.inl rfl)
    rw [pairedDist_zero] at h0
    rw [h0]
    exact htest.complete (unifBits n) (unifBits_mem_productProperty n)
  have hrej : (∑ b : Fin (n / 2) → Bool,
      ((unifBits (n / 2)) b).toReal *
        acceptProb (sampleOracle (hardProductDist n ε' hε'_pos.le hδ_lt.le b)) progSample) ≤
      1 / 3 := by
    calc ∑ b : Fin (n / 2) → Bool,
          ((unifBits (n / 2)) b).toReal *
            acceptProb (sampleOracle (hardProductDist n ε' hε'_pos.le hδ_lt.le b)) progSample
        ≤ ∑ b : Fin (n / 2) → Bool, ((unifBits (n / 2)) b).toReal * (1 / 3 : ℝ) := by
          refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          rw [hardProductDist_eq_pairedDist, hsim_eval]
          refine htest.sound _ fun τ hτ => ?_
          have hfar := sqrt_n_far_from_product hn hε'_pos hε'_le1 b hτ
          have hfar' : ε' / 640 < tvDist
              (pairedDist n (ε' / Real.sqrt n) (by positivity) hδ_lt.le
                (fun j => if b j then 1 else -1) (fun j => by cases b j <;> simp)) τ := by
            simpa only [hardProductDist_eq_pairedDist] using hfar
          dsimp only [ε'] at hfar'
          linarith
      _ = (∑ b : Fin (n / 2) → Bool, ((unifBits (n / 2)) b).toReal) * (1 / 3 : ℝ) := by
          rw [Finset.sum_mul]
      _ = 1 / 3 := by rw [Cslib.Probability.PMF.sum_toReal, one_mul]
  have hlb := lbnd_sqrt_n_hard hn hε'_pos hε'_le1 hqSample hacc hrej
  have hconst : Real.sqrt n / (24 * ε' ^ 2) = Real.sqrt n / (9830400 * ε ^ 2) := by
    dsimp only [ε']; ring
  rwa [hconst] at hlb

/-- Joint-hypothesis non-vacuity witness for Theorem 3.3 (`lbnd_independence`):
at `n = 420` and `ε = 1 / 640`, lifting Appendix Algorithm 4 (`binProductAlg4`) from binary prefix
queries to binary subcube queries yields a concrete `k`-query binary subcube `(1 / 640)`-tester for
`ProductProperty 420 (fun _ => Bool)` satisfying all hypotheses of `lbnd_independence`. -/
theorem lbnd_independence_nonvacuous :
    ∃ (k : ℕ) (prog : ProbOracleComp (binSubcubeSpec 420) Bool),
      IsEpsTester (binSubcubeOracle (n := 420)) (ProductProperty 420 (fun _ => Bool))
          (1 / 640) prog ∧
        prog.IsQueryBounded k := by
  have h4 := binProductAlg4_correct 420 (ε := 1 / 640) (by norm_num)
  let lift : ProbOracleComp (binSubcubeSpec 420) Bool :=
    simProg (fun q : BinPrefixQuery 420 =>
      ProbOracleComp.query (spec := binSubcubeSpec 420) q.toSubcube)
      (binProductAlg4 420 (1 / 640))
  have heval : ∀ μ : PMF (Fin 420 → Bool),
      acceptProb (binSubcubeOracle μ) lift =
        acceptProb (binPrefixOracle μ) (binProductAlg4 420 (1 / 640)) := by
    intro μ
    dsimp only [lift]
    rw [acceptProb_eq_toReal, evalOracle_simProg, acceptProb_eq_toReal]
    refine congrArg (fun p : PMF Bool => (p true).toReal)
      (evalOracle_congr (fun q => ?_) (binProductAlg4 420 (1 / 640)))
    rw [evalOracle_query, ← binPrefixOracle_eq_subcube]
  refine ⟨binProductAlg4Budget 420 (1 / 640), lift, ⟨?_, ?_⟩, ?_⟩
  · intro μ hprod; rw [heval μ]; exact h4.1.1 μ hprod
  · intro μ hfar; rw [heval μ]; exact h4.1.2 μ hfar
  · exact isQueryBounded_simProg h4.2.1 fun q => ProbOracleComp.IsQueryBounded.query q.toSubcube

end Papers.arxiv_2408_02347
