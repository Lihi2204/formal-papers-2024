module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Suruga, "Direct sum theorems beyond
   query complexity", arXiv:2408.15570v1, https://arxiv.org/abs/2408.15570, DOI:
   https://doi.org/10.1109/ISIT63088.2025.11195428. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15570.QueryBridges
import Mathlib.Data.Fintype.Powerset

/-!
# FKNN-Style Query Direct-Sum Separations and Negative Resolution of Blais–Brody

This module formalizes Section 1 Corollary 1 (`Cor_separation_FKNN`, `Introduction.tex:171–177`)
and the negative resolution of Blais and Brody's open question (`Introduction.tex:205`) of Daiki
Suruga, *Direct sum theorems beyond query complexity* (`arXiv:2408.15570v1`), both for total Boolean
functions via the upstream `Cslib.QueryComplexity.andOrTree` (`O(Det(f)^{0.7537})` vs `Det(f)`) and
for promise Boolean functions (`Preliminaries.tex:131, 134`) achieving the exact quadratic
`Θ(√Det(f))` vs `Det(f)` separation.

## Main definitions

* `Papers.arxiv_2408_15570.HalfSet`, `Papers.arxiv_2408_15570.PromiseWitnessParam`,
  `Papers.arxiv_2408_15570.promiseWitnessBit`,
  `Papers.arxiv_2408_15570.promiseWitnessOracle`,
  `Papers.arxiv_2408_15570.promiseWitnessRandProblem`: promise Boolean query problem on
  `(m + 1)` blocks of `2 m` witness bits and `m` parity bits (`Preliminaries.tex:131, 134`).

## Main results

* `Papers.arxiv_2408_15570.cor_separation_fknn_total` (`Introduction.tex:171–177`, Corollary 1
  for total Boolean functions via `Cslib.QueryComplexity.andOrTree`).
* `Papers.arxiv_2408_15570.not_blais_brody_question` (`Introduction.tex:205`): negative
  resolution of Blais–Brody's open problem even at fixed constant error `ε = 1 / 3`.
* `Papers.arxiv_2408_15570.cor_separation_fknn_promise` (`Introduction.tex:171–175`,
  `Preliminaries.tex:131, 134`): promise Boolean query separation achieving `R([P_m, ε_m]) =
  Det(f_m) = Θ(m ^ 2)` and `R([P_m^n, ε_m]) / n = Θ(R̄([P_m, 0])) = Θ(m) = Θ(√Det(f_m))`.
-/

public section

namespace Papers.arxiv_2408_15570

open Finset Filter MeasureTheory Topology
open scoped ENNReal NNReal

/-! ### Part 1: Section 1 Corollary 1 for Total Boolean Functions & Blais–Brody Refutation -/

/-- **Corollary 1 (Total Boolean Functions)** (`Introduction.tex:171–177`, `Cor_separation_FKNN`):
for every `k : ℕ`, the `4^k`-variable complete AND–OR tree
`f_k := Cslib.QueryComplexity.andOrTree k`
and small error `ε_k := 1 / (128 * 2 ^ (2 * 4 ^ k)) > 0` satisfy:
1. `R([f_k, ε_k]) = Det(f_k) = 4 ^ k`, while
2. `(1 / 2) · R̄([f_k, 0]) ≤ R([f_k^n, ε_k]) / n ≤ R̄([f_k, 0]) + o(1)` as `n → ∞`, where
   `R̄([f_k, 0]) ≤ (α - 1/2) · Det(f_k)^{log_2 α}` (`α = (1 + √33) / 4`, `log_2 α ≈ 0.7537`) and
   `R̄([f_k, 0]) ≤ 3 ^ k = Det(f_k)^{log_4 3}`. -/
theorem cor_separation_fknn_total (k : ℕ) :
    let f := Cslib.QueryComplexity.andOrTree k
    let P := queryRandProblem f
    let ε : ℝ := 1 / (128 * (2 : ℝ) ^ (2 * 4 ^ k))
    0 < ε ∧
      P.worst 0 = 4 ^ k ∧
      P.worst ε = P.worst 0 ∧
      P.exp 0 ≤ 3 ^ k ∧
      P.exp 0 ≤ (Cslib.QueryComplexity.NandTree.directionalRate - 1 / 2) *
        ((4 : ℝ) ^ k) ^ Real.logb 2 Cslib.QueryComplexity.NandTree.directionalRate ∧
      (∀ n : ℕ, 1 ≤ n → (1 / 2 : ℝ) * P.exp 0 ≤ (P.worstJoint n ε : ℝ) / n) ∧
      (∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
        ∀ n : ℕ, 1 ≤ n → (P.worstJoint n ε : ℝ) / n ≤ P.exp 0 + err n) := by
  dsimp only
  let f := Cslib.QueryComplexity.andOrTree k
  let P := queryRandProblem f
  let ε : ℝ := 1 / (128 * (2 : ℝ) ^ (2 * 4 ^ k))
  have hcard_var : Fintype.card (Fin (2 * k) → Bool) = 4 ^ k := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_mul]
    norm_num
  have hcard_Θ : (Fintype.card ((Fin (2 * k) → Bool) → DFin 2) : ℝ) = (2 : ℝ) ^ (4 ^ k) := by
    rw [Fintype.card_fun, card_dFin, hcard_var, Nat.cast_pow, Nat.cast_ofNat]
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (4 ^ k) := one_le_pow₀ (by norm_num)
  have hε_app : ε < 1 / (2 : ℝ) ^ Fintype.card (Fin (2 * k) → Bool) := by
    rw [hcard_var]
    dsimp only [ε]
    have hp : (0 : ℝ) < (2 : ℝ) ^ (4 ^ k) := by positivity
    have h2 : (2 : ℝ) ^ (2 * 4 ^ k) = (2 : ℝ) ^ (4 ^ k) * (2 : ℝ) ^ (4 ^ k) := by
      rw [← pow_add, two_mul]
    rw [div_lt_div_iff₀ (by positivity) hp, one_mul, one_mul, h2]
    nlinarith
  have hdet_eq : P.worst 0 = 4 ^ k := by
    rw [worst_zero_queryRandProblem_eq_complexity, Cslib.QueryComplexity.complexity_andOrTree]
  have hw_eq : P.worst ε = P.worst 0 := (prop_appendix_cont f hε_pos.le hε_app).1
  have hexp0_eq : P.exp 0 = Cslib.QueryComplexity.zeroErrorComplexity f :=
    exp_zero_queryRandProblem_eq_zeroErrorComplexity f
  have hfeas0 : (P.feasible 0).Nonempty := by
    obtain ⟨t, ht, _⟩ := Cslib.DecisionTree.exists_computes f
    refine ⟨ClassicalAlg.ofTree (ofDecisionTree t), fun θ ↦ ?_⟩
    have htarget : P.target = fun θ' ↦ ({boolOutVec (f (boolAssignmentEquiv _ θ'))} : Set _) :=
      funext (queryRandProblem_target f)
    rw [show P.oracle = boolQueryOracle _ from queryRandProblem_oracle f, htarget,
      errorProbAt_ofTree, errorProb_ofDecisionTree, ht (boolAssignmentEquiv _ θ)]
    simp
  have hε_cr : ε < ((1 / 2 : ℝ) / (4 * (Fintype.card ((Fin (2 * k) → Bool) → DFin 2) : ℝ))) ^ 2 :=
    by
      rw [hcard_Θ]
      dsimp only [ε]
      have hsq : ((1 / 2 : ℝ) / (4 * (2 : ℝ) ^ (4 ^ k))) ^ 2 =
          1 / (64 * (2 : ℝ) ^ (2 * 4 ^ k)) := by
        rw [div_pow, mul_pow, ← pow_mul, mul_comm (4 ^ k) 2]
        ring
      rw [hsq]
      have hp : (0 : ℝ) < (2 : ℝ) ^ (2 * 4 ^ k) := by positivity
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
  have hlb0 := lem_conti_0_cr_deterministic P (isDeterministic_boolQueryOracle _) hfeas0
    (δ := 1 / 2) (by norm_num) (by norm_num) hε_pos hε_cr
  obtain ⟨πs, err, hπs_feas, hπs_cost, herr_lim⟩ := lem_algo_cr_zero P hfeas0 hε_pos
  refine ⟨hε_pos, hdet_eq, hw_eq,
    hexp0_eq ▸ Cslib.QueryComplexity.zeroErrorComplexity_andOrTree_le k,
    hexp0_eq ▸ Cslib.QueryComplexity.zeroErrorComplexity_andOrTree_le_rpow_rate k,
    fun n hn ↦ ?_, err, herr_lim, fun n hn ↦ ?_⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [le_div_iff₀ hn_pos]
    calc (1 / 2 : ℝ) * P.exp 0 * (n : ℝ)
        ≤ P.exp ε * (n : ℝ) := by
          have : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
          rw [← this]
          exact mul_le_mul_of_nonneg_right hlb0 hn_pos.le
      _ = (n : ℝ) * P.exp ε := mul_comm _ _
      _ ≤ P.expCoord n ε := lem_nE_randomized_go P n (P.feasible_pos ε hε_pos)
      _ ≤ P.expJoint n ε := by
          have : Nonempty (P.feasibleJoint n ε) :=
            Set.Nonempty.to_subtype (P.feasibleJoint_nonempty_pos n hε_pos)
          refine le_ciInf fun ⟨σ, hσ⟩ ↦ ciInf_le ⟨0, by
            rintro _ ⟨τ, rfl⟩; exact Real.iSup_nonneg fun _ ↦ τ.1.expectedCost_nonneg _ _⟩
            (⟨σ, P.feasibleJoint_subset_feasibleCoord n ε hσ⟩ : P.feasibleCoord n ε)
      _ ≤ (P.worstJoint n ε : ℝ) :=
          P.expJoint_le_worstJoint n (P.feasibleJoint_nonempty_pos n hε_pos)
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have : Nonempty (P.feasibleJoint n ε) := ⟨⟨πs n, hπs_feas n⟩⟩
    have hwc_le : P.worstJoint n ε ≤ (πs n).worstCost :=
      Nat.sInf_le (Set.mem_range_self (⟨πs n, hπs_feas n⟩ : P.feasibleJoint n ε))
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hwc_le) hn_pos.le).trans (hπs_cost n hn)

/-- **Negative Resolution of Blais–Brody's Open Question** (`Introduction.tex:205`): even at fixed
constant error `ε = 1 / 3`, there is NO universal constant `c > 0` such that
`c · n · R([f, ε / n]) ≤ R([f^n, ε])` holds for all total Boolean functions `f` and all `n ≥ 1`. -/
theorem not_blais_brody_question :
    ¬∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ) (f : ((Fin (2 * k) → Bool) → Bool) → Bool) (n : ℕ),
      1 ≤ n →
      c * (n : ℝ) * ((queryRandProblem f).worst ((1 / 3 : ℝ) / n) : ℝ) ≤
        ((queryRandProblem f).worstJoint n (1 / 3) : ℝ) := by
  rintro ⟨c, hc, hall⟩
  have hlim_pow : Tendsto (fun k : ℕ ↦ (4 / 3 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨k, hk⟩ := (hlim_pow.eventually_gt_atTop (2 / c)).exists
  let f := Cslib.QueryComplexity.andOrTree k
  let P := queryRandProblem f
  have hfeas0 : (P.feasible 0).Nonempty := by
    obtain ⟨t, ht, _⟩ := Cslib.DecisionTree.exists_computes f
    refine ⟨ClassicalAlg.ofTree (ofDecisionTree t), fun θ ↦ ?_⟩
    have htarget : P.target = fun θ' ↦ ({boolOutVec (f (boolAssignmentEquiv _ θ'))} : Set _) :=
      funext (queryRandProblem_target f)
    rw [show P.oracle = boolQueryOracle _ from queryRandProblem_oracle f, htarget,
      errorProbAt_ofTree, errorProb_ofDecisionTree, ht (boolAssignmentEquiv _ θ)]
    simp
  obtain ⟨πs, err, hπs_feas, hπs_cost, herr_lim⟩ :=
    lem_algo_cr_zero P hfeas0 (α := 1 / 3) (by norm_num)
  have herr_ev : ∀ᶠ n : ℕ in atTop, err n < 1 :=
    herr_lim.eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp herr_ev
  let n : ℕ := max (max N₀ 1) (2 ^ (4 ^ k))
  have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) (le_max_left _ _)
  have hn_N₀ : N₀ ≤ n := le_trans (le_max_left N₀ 1) (le_max_left _ _)
  have hn_pow : (2 ^ (4 ^ k) : ℕ) ≤ n := le_max_right _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hcard_var : Fintype.card (Fin (2 * k) → Bool) = 4 ^ k := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_mul]; norm_num
  have hεn_lt : (1 / 3 : ℝ) / (n : ℝ) < 1 / (2 : ℝ) ^ Fintype.card (Fin (2 * k) → Bool) := by
    rw [hcard_var, div_div]
    have hp : (0 : ℝ) < (2 : ℝ) ^ (4 ^ k) := by positivity
    have hle_r : (2 : ℝ) ^ (4 ^ k) ≤ (n : ℝ) := by exact_mod_cast hn_pow
    rw [div_lt_div_iff₀ (by positivity) hp, one_mul, one_mul]
    linarith
  have hw_div : P.worst ((1 / 3 : ℝ) / n) = 4 ^ k := by
    rw [(prop_appendix_cont f (by positivity) hεn_lt).2,
      Cslib.QueryComplexity.complexity_andOrTree]
  have : Nonempty (P.feasibleJoint n (1 / 3)) := ⟨⟨πs n, hπs_feas n⟩⟩
  have hwc_ub : (P.worstJoint n (1 / 3) : ℝ) / n ≤ (3 : ℝ) ^ k + 1 := by
    have h1 : P.worstJoint n (1 / 3) ≤ (πs n).worstCost :=
      Nat.sInf_le (Set.mem_range_self (⟨πs n, hπs_feas n⟩ : P.feasibleJoint n (1 / 3)))
    have h2 := (div_le_div_of_nonneg_right (Nat.cast_le.mpr h1) hn_pos.le).trans (hπs_cost n hn1)
    have h3 : P.exp 0 ≤ (3 : ℝ) ^ k := by
      rw [exp_zero_queryRandProblem_eq_zeroErrorComplexity]
      exact Cslib.QueryComplexity.zeroErrorComplexity_andOrTree_le k
    linarith [hN₀ n hn_N₀]
  have hub_mul : (P.worstJoint n (1 / 3) : ℝ) ≤ (n : ℝ) * (2 * (3 : ℝ) ^ k) := by
    have h1_le : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hmul := (div_le_iff₀ hn_pos).mp hwc_ub
    nlinarith
  have hlb_mul := hall k f n hn1
  rw [hw_div, Nat.cast_pow, Nat.cast_ofNat] at hlb_mul
  have hcancel : c * (4 : ℝ) ^ k ≤ 2 * (3 : ℝ) ^ k := by
    have : (n : ℝ) * (c * (4 : ℝ) ^ k) ≤ (n : ℝ) * (2 * (3 : ℝ) ^ k) := by
      linarith [hlb_mul, hub_mul]
    exact le_of_mul_le_mul_left this hn_pos
  have hpow_gt : 2 * (3 : ℝ) ^ k < c * (4 : ℝ) ^ k := by
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
    have hdiv : 2 < c * ((4 : ℝ) ^ k / (3 : ℝ) ^ k) := by
      rw [← div_pow, mul_comm]
      exact (div_lt_iff₀ hc).mp hk
    have := mul_lt_mul_of_pos_right hdiv h3pos
    rwa [mul_assoc, div_mul_cancel₀ _ h3pos.ne'] at this
  linarith

/-! ### Part 2: Promise Boolean Problem with Exact Quadratic `Θ(√Det(f))` Separation -/

/-- Subsets of `Fin (2 * m)` of cardinality `m`. -/
@[expose] def HalfSet (m : ℕ) : Type := {T : Finset (Fin (2 * m)) // T.card = m}

/-- Finite enumeration of `HalfSet m`. -/
instance instFintypeHalfSet (m : ℕ) : Fintype (HalfSet m) :=
  Subtype.fintype fun T : Finset (Fin (2 * m)) ↦ T.card = m

/-- Decidable equality on `HalfSet m`. -/
instance instDecidableEqHalfSet (m : ℕ) : DecidableEq (HalfSet m) :=
  inferInstanceAs (DecidableEq {T : Finset (Fin (2 * m)) // T.card = m})

private theorem exists_subset_card_eq_aux {α : Type*} :
    ∀ {k : ℕ} {S : Finset α}, k ≤ S.card → ∃ T ⊆ S, T.card = k
  | 0, _, _ => ⟨∅, empty_subset _, card_empty⟩
  | k + 1, S, hk => by
      classical
      obtain ⟨a, ha⟩ := card_pos.mp (Nat.lt_of_lt_of_le (Nat.zero_lt_succ k) hk)
      have hcard_er : k ≤ (S.erase a).card := by
        rw [card_erase_of_mem ha]; omega
      obtain ⟨T, hTS, hTcard⟩ := exists_subset_card_eq_aux hcard_er
      have haT : a ∉ T := fun hm ↦ (mem_erase.mp (hTS hm)).1 rfl
      exact ⟨insert a T, insert_subset_iff.mpr ⟨ha, hTS.trans (erase_subset a S)⟩,
        by rw [card_insert_of_notMem haT, hTcard]⟩

/-- `HalfSet m` is nonempty since `m ≤ 2 * m`. -/
instance instNonemptyHalfSet (m : ℕ) : Nonempty (HalfSet m) := by
  have hm : m ≤ (univ : Finset (Fin (2 * m))).card := by
    rw [card_univ, Fintype.card_fin]; omega
  obtain ⟨T, _, hcard⟩ := exists_subset_card_eq_aux hm
  exact ⟨⟨T, hcard⟩⟩

/-- Promise input parameter `(b*, T, z)` for the `(m + 1)`-block witness-and-parity Boolean
problem (`m ≥ 1`). -/
abbrev PromiseWitnessParam (m : ℕ) : Type :=
  Fin (m + 1) × HalfSet m × (Fin m → Bool)

private def xorFin : ∀ {m : ℕ}, (Fin m → Bool) → Bool
  | 0, _ => false
  | _ + 1, z => xor (z 0) (xorFin (Fin.tail z))

private theorem xorFin_update_not : ∀ {m : ℕ} (z : Fin m → Bool) (k : Fin m),
    xorFin (Function.update z k (!z k)) = !xorFin z
  | 0, _, k => Fin.elim0 k
  | _ + 1, z, k => by
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · dsimp only [xorFin]
        rw [Function.update_self]
        have htail : Fin.tail (Function.update z 0 (!z 0)) = Fin.tail z := by
          ext i; simp [Fin.tail]
        rw [htail]
        cases z 0 <;> cases xorFin (Fin.tail z) <;> rfl
      · dsimp only [xorFin]
        have h0 : Function.update z j.succ (!z j.succ) 0 = z 0 :=
          Function.update_of_ne (Fin.succ_ne_zero j).symm (!z j.succ) z
        have htail : Fin.tail (Function.update z j.succ (!z j.succ)) =
            Function.update (Fin.tail z) j (!(Fin.tail z j)) := by
          ext i
          by_cases hij : i = j
          · subst hij; simp [Fin.tail]
          · simp [Fin.tail, hij, Fin.succ_inj.not.mpr hij]
        rw [h0, htail, xorFin_update_not (Fin.tail z) j]
        cases z 0 <;> cases xorFin (Fin.tail z) <;> rfl

/-- Bit-query response of `PromiseWitnessParam m` at `(b, Sum.inl j)` (witness bit) or
`(b, Sum.inr k)` (parity bit). -/
def promiseWitnessBit {m : ℕ} (p : PromiseWitnessParam m)
    (q : Fin (m + 1) × (Fin (2 * m) ⊕ Fin m)) : Bool :=
  match q.2 with
  | Sum.inl j => decide (q.1 = p.1 ∧ j ∈ p.2.1.1)
  | Sum.inr k => if q.1 = p.1 then p.2.2 k else false

/-- Canonical bijection between `PromiseWitnessParam m` and `DFin (Fintype.card _)`. -/
@[expose] noncomputable def promiseWitnessParamEquiv (m : ℕ) :
    PromiseWitnessParam m ≃ DFin (Fintype.card (PromiseWitnessParam m)) where
  toFun p := ⟨Fintype.equivFin (PromiseWitnessParam m) p⟩
  invFun θ := (Fintype.equivFin (PromiseWitnessParam m)).symm θ.ofDFin
  left_inv p := (Fintype.equivFin (PromiseWitnessParam m)).symm_apply_apply p
  right_inv := fun ⟨i⟩ ↦
    congrArg DFin.mk ((Fintype.equivFin (PromiseWitnessParam m)).apply_symm_apply i)

/-- Deterministic classical oracle for `promiseWitnessRandProblem m`. -/
noncomputable def promiseWitnessOracle (m : ℕ) :
    ClassicalOracle (DFin (Fintype.card (PromiseWitnessParam m)))
      (Fin (m + 1) × (Fin (2 * m) ⊕ Fin m)) Bool where
  prob θ q y := if promiseWitnessBit ((promiseWitnessParamEquiv m).symm θ) q = y then 1 else 0
  prob_nonneg _ _ _ := by split_ifs <;> norm_num
  sum_prob _ _ := by simp
  continuous_prob _ _ := continuous_of_discreteTopology

/-- `promiseWitnessOracle m` is deterministic. -/
theorem isDeterministic_promiseWitnessOracle (m : ℕ) :
    (promiseWitnessOracle m).IsDeterministic := by
  intro θ q y
  simp only [promiseWitnessOracle]
  split_ifs <;> simp

/-- Promise Boolean query problem `promiseWitnessRandProblem m` (`Preliminaries.tex:131, 134`):
identifying `xorFin z` on the unique block `b*` containing `m` ones out of `2 m` witness bits. -/
noncomputable def promiseWitnessRandProblem (m : ℕ) :
    have : NeZero (Fintype.card (PromiseWitnessParam m)) := ⟨Fintype.card_ne_zero⟩
    RandProblem (DFin (Fintype.card (PromiseWitnessParam m)))
      (Fin (m + 1) × (Fin (2 * m) ⊕ Fin m)) Bool 1 := by
  have : NeZero (Fintype.card (PromiseWitnessParam m)) := ⟨Fintype.card_ne_zero⟩
  let decParam := (promiseWitnessParamEquiv m).symm
  refine
    { target := fun θ ↦ {boolOutVec (xorFin (decParam θ).2.2)}
      measurableSet_target := ?_
      oracle := promiseWitnessOracle m
      feasible_pos := fun ε hε ↦ ?_ }
  · have heq : {r : DFin (Fintype.card (PromiseWitnessParam m)) × EuclideanSpace ℝ (Fin 1) |
        r.2 ∈ ({boolOutVec (xorFin (decParam r.1).2.2)} : Set _)} =
        ⋃ θ : DFin (Fintype.card (PromiseWitnessParam m)), ({θ} : Set _) ×ˢ
          ({boolOutVec (xorFin (decParam θ).2.2)} : Set _) := by
      ext ⟨θ, v⟩; simp [eq_comm]
    rw [heq]
    exact MeasurableSet.iUnion fun θ ↦
      (measurableSet_singleton θ).prod (measurableSet_singleton _)
  · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · refine ⟨ClassicalAlg.const (boolOutVec false), fun θ ↦ ?_⟩
      classical
      rw [ClassicalAlg.errorProbAt_const]
      simp [xorFin, hε.le]
    · let fTotal : ((Fin (m + 1) × (Fin (2 * m) ⊕ Fin m)) → Bool) → Bool := fun x ↦
        let bFound : Fin (m + 1) :=
          if h : ∃ b : Fin (m + 1), ∃ j : Fin (2 * m), x (b, Sum.inl j) = true
          then Classical.choose h else 0
        xorFin fun k ↦ x (bFound, Sum.inr k)
      obtain ⟨t, ht, _⟩ := Cslib.DecisionTree.exists_computes fTotal
      refine ⟨ClassicalAlg.ofTree (ofDecisionTree t), fun θ ↦ ?_⟩
      rw [errorProbAt_ofTree,
        errorProb_ofDecisionTree_gen (fun _ _ _ ↦ rfl) t (fun θ' ↦ xorFin (decParam θ').2.2) θ,
        ht (promiseWitnessBit (decParam θ))]
      have hex : ∃ b : Fin (m + 1), ∃ j : Fin (2 * m),
          promiseWitnessBit (decParam θ) (b, Sum.inl j) = true := by
        obtain ⟨j₀, hj₀⟩ := card_pos.mp ((decParam θ).2.1.2.symm ▸ hm_pos)
        exact ⟨(decParam θ).1, j₀, by simp [promiseWitnessBit, hj₀]⟩
      have hb_eq : Classical.choose hex = (decParam θ).1 := by
        set b₀ := Classical.choose hex
        have hj0 : ∃ j, promiseWitnessBit (decParam θ) (b₀, Sum.inl j) = true :=
          Classical.choose_spec hex
        obtain ⟨j, hj⟩ := hj0
        simp only [promiseWitnessBit, decide_eq_true_eq] at hj
        exact hj.1
      have hf_eq : fTotal (promiseWitnessBit (decParam θ)) = xorFin (decParam θ).2.2 := by
        dsimp only [fTotal]
        rw [dite_eq_left_of_eq_true (eq_true hex), hb_eq]
        congr 1; ext k; simp [promiseWitnessBit]
      simp [hf_eq, hε.le]

private theorem tree_errorProb_zero_or_one {Θ X Y Out : Type*}
    [TopologicalSpace Θ] [Fintype Y] {N : ClassicalOracle Θ X Y} (hN : N.IsDeterministic)
    (F : Θ → Set Out) (θ : Θ) (t : OracleTree X Y Out) :
    t.errorProb N F θ = 0 ∨ t.errorProb N F θ = 1 := by
  classical
  induction t with
  | leaf o =>
    rw [OracleTree.errorProb_leaf]
    by_cases ho : o ∈ F θ <;> simp [ho]
  | query q next ih =>
    obtain ⟨y₀, hy₀⟩ := hN.exists_prob_eq_one θ q
    have hother : ∀ y ≠ y₀, N.prob θ q y = 0 := fun y hy ↦ by
      rcases hN θ q y with h0 | h1
      · exact h0
      · exfalso
        have hsum := N.sum_prob θ q
        have hge : (2 : ℝ) ≤ ∑ z : Y, N.prob θ q z := by
          calc (2 : ℝ) = N.prob θ q y₀ + N.prob θ q y := by rw [hy₀, h1]; norm_num
            _ ≤ ∑ z : Y, N.prob θ q z :=
              add_le_sum (fun z _ ↦ N.prob_nonneg θ q z) (mem_univ y₀) (mem_univ y) hy.symm
        linarith
    rw [OracleTree.errorProb_query, sum_eq_single y₀
      (fun y _ hy ↦ by simp [hother y hy]) (by simp), hy₀, one_mul]
    exact ih y₀

private def falsePathQueries {X Out : Type*} [DecidableEq X] :
    OracleTree X Bool Out → Finset X
  | .leaf _ => ∅
  | .query q next => insert q (falsePathQueries (next false))

private def falsePathLeaf {X Out : Type*} : OracleTree X Bool Out → Out
  | .leaf o => o
  | .query _ next => falsePathLeaf (next false)

private theorem card_falsePathQueries_le_depth {X Out : Type*} [DecidableEq X]
    (t : OracleTree X Bool Out) : (falsePathQueries t).card ≤ t.depth := by
  induction t with
  | leaf _ => simp [falsePathQueries]
  | query q next ih =>
    simp only [falsePathQueries, OracleTree.depth_query]
    have hle : (next false).depth ≤ univ.sup fun y : Bool ↦ (next y).depth :=
      le_sup (f := fun y : Bool ↦ (next y).depth) (mem_univ false)
    exact (card_insert_le _ _).trans (Nat.add_le_add_right ((ih false).trans hle) 1)

private theorem errorProb_eq_along_falsePath {Θ X Out : Type*} [TopologicalSpace Θ] [DecidableEq X]
    {N : ClassicalOracle Θ X Bool} {g : Θ → X → Bool}
    (hN : ∀ θ x y, N.prob θ x y = if g θ x = y then 1 else 0)
    (F : Θ → Set Out) (θ : Θ) (t : OracleTree X Bool Out)
    (hfalse : ∀ q ∈ falsePathQueries t, g θ q = false) :
    t.errorProb N F θ =
      by classical exact if falsePathLeaf t ∈ F θ then 0 else 1 := by
  classical
  induction t with
  | leaf _ =>
    rw [OracleTree.errorProb_leaf]; rfl
  | query q next ih =>
    have hq : g θ q = false := hfalse q (mem_insert_self q _)
    simp only [OracleTree.errorProb_query, Fintype.sum_bool, hN, hq,
      Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul, zero_add, falsePathLeaf]
    exact ih false (fun q' hq' ↦ hfalse q' (mem_insert_of_mem hq'))

private theorem errorProb_congr_target {Θ X Y Out : Type*} [TopologicalSpace Θ] [Fintype Y]
    (N : ClassicalOracle Θ X Y) {F₁ F₂ : Θ → Set Out} {θ : Θ} (hF : F₁ θ = F₂ θ)
    (t : OracleTree X Y Out) :
    t.errorProb N F₁ θ = t.errorProb N F₂ θ := by
  classical
  induction t with
  | leaf o => simp [OracleTree.errorProb_leaf, hF]
  | query x next ih => simp [OracleTree.errorProb_query, ih]

private noncomputable def readParityTree (m : ℕ) (b : Fin (m + 1)) :
    ∀ (r : ℕ), (Fin r → Fin m) → Bool →
      OracleTree (Fin (m + 1) × (Fin (2 * m) ⊕ Fin m)) Bool (EuclideanSpace ℝ (Fin 1))
  | 0, _, acc => .leaf (boolOutVec acc)
  | r + 1, ks, acc =>
      .query (b, Sum.inr (ks 0)) fun y ↦
        readParityTree m b r (Fin.tail ks) (xor acc y)

private theorem depth_readParityTree :
    ∀ {m : ℕ} (b : Fin (m + 1)) (r : ℕ) (ks : Fin r → Fin m) (acc : Bool),
      (readParityTree m b r ks acc).depth = r
  | _, _, 0, _, _ => rfl
  | m, b, r + 1, ks, acc => by
      simp only [readParityTree, OracleTree.depth_query]
      have hu : (univ : Finset Bool) = {false, true} := by ext y; cases y <;> simp
      rw [hu, sup_insert, sup_singleton, depth_readParityTree, depth_readParityTree, max_self]

private theorem expectedCost_readParityTree {m : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    (N : ClassicalOracle Θ (Fin (m + 1) × (Fin (2 * m) ⊕ Fin m)) Bool) (θ : Θ) (b : Fin (m + 1)) :
    ∀ (r : ℕ) (ks : Fin r → Fin m) (acc : Bool),
      (readParityTree m b r ks acc).expectedCost N θ = r
  | 0, _, _ => by simp [readParityTree]
  | r + 1, ks, acc => by
      simp only [readParityTree, OracleTree.expectedCost_query, expectedCost_readParityTree]
      rw [← sum_mul, N.sum_prob, one_mul]
      push_cast; ring

private theorem errorProb_readParityTree_eq_zero {m : ℕ}
    (θ : DFin (Fintype.card (PromiseWitnessParam m))) :
    ∀ (r : ℕ) (ks : Fin r → Fin m) (acc : Bool),
      (readParityTree m ((promiseWitnessParamEquiv m).symm θ).1 r ks acc).errorProb
        (promiseWitnessOracle m)
        (fun θ' ↦ ({boolOutVec (Bool.xor acc
          (xorFin fun i ↦ ((promiseWitnessParamEquiv m).symm θ').2.2 (ks i)))} : Set _))
        θ = 0
  | 0, _, acc => by
      classical
      rw [readParityTree, OracleTree.errorProb_leaf]
      simp [xorFin]
  | r + 1, ks, acc => by
      let decParam := (promiseWitnessParamEquiv m).symm
      have hprob : ∀ y : Bool,
          (promiseWitnessOracle m).prob θ (((promiseWitnessParamEquiv m).symm θ).1, Sum.inr (ks 0))
              y =
            if ((promiseWitnessParamEquiv m).symm θ).2.2 (ks 0) = y then 1 else 0 := fun y ↦ by
        change (if promiseWitnessBit ((promiseWitnessParamEquiv m).symm θ)
          (((promiseWitnessParamEquiv m).symm θ).1, Sum.inr (ks 0)) = y then (1 : ℝ) else 0) = _
        simp [promiseWitnessBit]
      simp only [readParityTree, OracleTree.errorProb_query, Fintype.sum_bool, hprob]
      have hxor : ∀ y : Bool,
          y = (decParam θ).2.2 (ks 0) →
            Bool.xor (Bool.xor acc y) (xorFin fun i : Fin r ↦ (decParam θ).2.2 (Fin.tail ks i)) =
              Bool.xor acc (xorFin fun i : Fin (r + 1) ↦ (decParam θ).2.2 (ks i)) := by
        intro y hy
        subst hy
        change Bool.xor (Bool.xor acc ((decParam θ).2.2 (ks 0)))
          (xorFin (Fin.tail (fun i ↦ (decParam θ).2.2 (ks i)))) =
          Bool.xor acc (Bool.xor ((decParam θ).2.2 (ks 0))
            (xorFin (Fin.tail (fun i ↦ (decParam θ).2.2 (ks i)))))
        cases acc <;> cases (decParam θ).2.2 (ks 0) <;>
          cases xorFin (Fin.tail (fun i ↦ (decParam θ).2.2 (ks i))) <;> rfl
      cases hb : ((promiseWitnessParamEquiv m).symm θ).2.2 (ks 0)
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul, zero_add]
        rw [errorProb_congr_target (promiseWitnessOracle m)
          (F₂ := fun θ' ↦ ({boolOutVec (Bool.xor (Bool.xor acc false)
            (xorFin fun i ↦ ((promiseWitnessParamEquiv m).symm θ').2.2 (Fin.tail ks i)))} : Set _))
          (by dsimp only [decParam] at hxor; rw [hxor false hb.symm])]
        exact errorProb_readParityTree_eq_zero θ r (Fin.tail ks) (Bool.xor acc false)
      · simp only [↓reduceIte, Bool.true_eq_false, one_mul, zero_mul, add_zero]
        rw [errorProb_congr_target (promiseWitnessOracle m)
          (F₂ := fun θ' ↦ ({boolOutVec (Bool.xor (Bool.xor acc true)
            (xorFin fun i ↦ ((promiseWitnessParamEquiv m).symm θ').2.2 (Fin.tail ks i)))} : Set _))
          (by dsimp only [decParam] at hxor; rw [hxor true hb.symm])]
        exact errorProb_readParityTree_eq_zero θ r (Fin.tail ks) (Bool.xor acc true)

private def witnessPathQueries {m : ℕ} (p₀ : PromiseWitnessParam m) :
    OracleTree (Fin (m + 1) × (Fin (2 * m) ⊕ Fin m)) Bool (EuclideanSpace ℝ (Fin 1)) →
      Finset (Fin (m + 1) × (Fin (2 * m) ⊕ Fin m))
  | .leaf _ => ∅
  | .query q next => insert q (witnessPathQueries p₀ (next (promiseWitnessBit p₀ q)))

private def witnessPathLeaf {m : ℕ} (p₀ : PromiseWitnessParam m) :
    OracleTree (Fin (m + 1) × (Fin (2 * m) ⊕ Fin m)) Bool (EuclideanSpace ℝ (Fin 1)) →
      EuclideanSpace ℝ (Fin 1)
  | .leaf v => v
  | .query q next => witnessPathLeaf p₀ (next (promiseWitnessBit p₀ q))

private noncomputable def witnessStepBranch {m : ℕ}
    (sub : OracleAlg (DFin (Fintype.card (PromiseWitnessParam m)))
      (Fin (m + 1) × (Fin (2 * m) ⊕ Fin m)) Bool (EuclideanSpace ℝ (Fin 1)))
    (bj : Fin (m + 1) × Fin (2 * m)) :
    OracleAlg (DFin (Fintype.card (PromiseWitnessParam m)))
      (Fin (m + 1) × (Fin (2 * m) ⊕ Fin m)) Bool (EuclideanSpace ℝ (Fin 1)) where
  bound := max m sub.bound + 1
  Seed := sub.Seed
  instMeas := sub.instMeas
  law := sub.law
  tree s := .query (bj.1, Sum.inl bj.2) fun y ↦
    if y then readParityTree m bj.1 m id false else sub.tree s
  depth_le s := by
    simp only [OracleTree.depth_query]
    have hd1 : (readParityTree m bj.1 m id false).depth = m :=
      depth_readParityTree bj.1 m id false
    have hs := sub.depth_le s
    refine Nat.add_le_add_right (Finset.sup_le fun y _ ↦ ?_) 1
    cases y
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte, hd1]; omega
  measurableSet_skeleton sk := by
    cases sk with
    | leaf _ => simp
    | query q nextSk =>
      by_cases hq : (bj.1, Sum.inl bj.2) = q
      · subst hq
        by_cases htr : (readParityTree m bj.1 m id false).skeleton = nextSk true
        · have heq : {s : sub.Seed |
              (OracleTree.query (bj.1, Sum.inl bj.2) fun y ↦
                if y then readParityTree m bj.1 m id false else sub.tree s).skeleton =
                OracleTree.query (bj.1, Sum.inl bj.2) nextSk} =
              {s : sub.Seed | (sub.tree s).skeleton = nextSk false} := by
            ext s
            simp only [OracleTree.skeleton_query, OracleTree.query.injEq,
              true_and, funext_iff]
            refine ⟨fun h ↦ h false, fun hf y ↦ ?_⟩
            cases y
            · exact hf
            · exact htr
          rw [heq]
          exact sub.measurableSet_skeleton (nextSk false)
        · have hempty : {s : sub.Seed |
              (OracleTree.query (bj.1, Sum.inl bj.2) fun y ↦
                if y then readParityTree m bj.1 m id false else sub.tree s).skeleton =
                OracleTree.query (bj.1, Sum.inl bj.2) nextSk} = ∅ := by
            ext s
            simp only [Set.mem_empty_iff_false, iff_false]
            intro h
            exact htr (congrFun (OracleTree.query.inj h).2 true)
          rw [hempty]; exact MeasurableSet.empty
      · have hempty : {s : sub.Seed |
            (OracleTree.query (bj.1, Sum.inl bj.2) fun y ↦
              if y then readParityTree m bj.1 m id false else sub.tree s).skeleton =
              OracleTree.query q nextSk} = ∅ := by
          ext s; simp [hq]
        rw [hempty]; exact MeasurableSet.empty
  measurable_outputOr o₀ ys := by
    cases ys with
    | nil => simp only [OracleTree.outputOr_query_nil]; exact measurable_const
    | cons y rest =>
      cases y
      · simpa using sub.measurable_outputOr o₀ rest
      · simp

private theorem errorProbAt_witnessStepBranch {m : ℕ}
    (sub : OracleAlg (DFin (Fintype.card (PromiseWitnessParam m)))
      (Fin (m + 1) × (Fin (2 * m) ⊕ Fin m)) Bool (EuclideanSpace ℝ (Fin 1)))
    (bj : Fin (m + 1) × Fin (2 * m))
    (θ : DFin (Fintype.card (PromiseWitnessParam m))) :
    (witnessStepBranch sub bj).errorProbAt (promiseWitnessRandProblem m).oracle
      (promiseWitnessRandProblem m).target θ =
      if promiseWitnessBit ((promiseWitnessParamEquiv m).symm θ) (bj.1, Sum.inl bj.2) = true
      then 0
      else sub.errorProbAt (promiseWitnessRandProblem m).oracle
        (promiseWitnessRandProblem m).target θ := by
  rcases sub with ⟨bound, Seed, instMeas, law, tree, depth_le, mSk, mOut⟩
  let _ : MeasurableSpace Seed := instMeas
  rw [ClassicalAlg.errorProbAt_eq_integral, ClassicalAlg.errorProbAt_eq_integral]
  dsimp only [witnessStepBranch]
  have hbr : ∀ s : Seed,
      (OracleTree.query (bj.1, Sum.inl bj.2) fun y ↦
        if y then readParityTree m bj.1 m id false else tree s).errorProb
        (promiseWitnessRandProblem m).oracle (promiseWitnessRandProblem m).target θ =
        if promiseWitnessBit ((promiseWitnessParamEquiv m).symm θ) (bj.1, Sum.inl bj.2) = true
        then 0
        else (tree s).errorProb (promiseWitnessRandProblem m).oracle
          (promiseWitnessRandProblem m).target θ := fun s ↦ by
    have hprob : ∀ y : Bool,
        (promiseWitnessRandProblem m).oracle.prob θ (bj.1, Sum.inl bj.2) y =
          if promiseWitnessBit ((promiseWitnessParamEquiv m).symm θ) (bj.1, Sum.inl bj.2) = y
          then 1 else 0 := fun _ ↦ rfl
    simp only [OracleTree.errorProb_query, Fintype.sum_bool, hprob]
    cases hbit : promiseWitnessBit ((promiseWitnessParamEquiv m).symm θ) (bj.1, Sum.inl bj.2)
    · simp
    · simp only [↓reduceIte, Bool.true_eq_false, one_mul, zero_mul, add_zero]
      simp only [promiseWitnessBit, decide_eq_true_eq] at hbit
      rw [hbit.1]
      dsimp only [promiseWitnessRandProblem]
      rw [errorProb_congr_target (promiseWitnessOracle m)
        (F₂ := fun θ' ↦ ({boolOutVec (Bool.xor false
          (xorFin fun i ↦ ((promiseWitnessParamEquiv m).symm θ').2.2 (id i)))} : Set _))
        (by simp)]
      exact errorProb_readParityTree_eq_zero θ m id false
  simp_rw [hbr]
  by_cases hb : promiseWitnessBit ((promiseWitnessParamEquiv m).symm θ) (bj.1, Sum.inl bj.2) = true
  · simp only [hb, ↓reduceIte]; exact integral_zero _ _
  · simp only [hb]; rfl

private theorem expectedCostAt_witnessStepBranch {m : ℕ}
    (sub : OracleAlg (DFin (Fintype.card (PromiseWitnessParam m)))
      (Fin (m + 1) × (Fin (2 * m) ⊕ Fin m)) Bool (EuclideanSpace ℝ (Fin 1)))
    (bj : Fin (m + 1) × Fin (2 * m))
    (θ : DFin (Fintype.card (PromiseWitnessParam m))) :
    (witnessStepBranch sub bj).expectedCostAt (promiseWitnessRandProblem m).oracle θ =
      1 + if promiseWitnessBit ((promiseWitnessParamEquiv m).symm θ) (bj.1, Sum.inl bj.2) = true
          then (m : ℝ)
          else sub.expectedCostAt (promiseWitnessRandProblem m).oracle θ := by
  rcases sub with ⟨bound, Seed, instMeas, law, tree, depth_le, mSk, mOut⟩
  let alg : OracleAlg (DFin (Fintype.card (PromiseWitnessParam m)))
      (Fin (m + 1) × (Fin (2 * m) ⊕ Fin m)) Bool (EuclideanSpace ℝ (Fin 1)) :=
    ⟨bound, Seed, instMeas, law, tree, depth_le, mSk, mOut⟩
  let _ : MeasurableSpace Seed := instMeas
  rw [← ClassicalAlg.integral_expectedCost_eq (witnessStepBranch alg bj)]
  change ∫ s : Seed,
      ((witnessStepBranch alg bj).tree s).expectedCost (promiseWitnessRandProblem m).oracle θ
      ∂(law : Measure Seed) = _
  have hpt : ∀ s : Seed,
      ((witnessStepBranch alg bj).tree s).expectedCost (promiseWitnessRandProblem m).oracle θ =
        1 + if promiseWitnessBit ((promiseWitnessParamEquiv m).symm θ) (bj.1, Sum.inl bj.2) = true
            then (m : ℝ)
            else (tree s).expectedCost (promiseWitnessRandProblem m).oracle θ := fun s ↦ by
    have hprob : ∀ y : Bool,
        (promiseWitnessRandProblem m).oracle.prob θ (bj.1, Sum.inl bj.2) y =
          if promiseWitnessBit ((promiseWitnessParamEquiv m).symm θ) (bj.1, Sum.inl bj.2) = y
          then 1 else 0 := fun _ ↦ rfl
    simp only [alg, witnessStepBranch, OracleTree.expectedCost_query, Fintype.sum_bool, hprob]
    cases hb : promiseWitnessBit ((promiseWitnessParamEquiv m).symm θ) (bj.1, Sum.inl bj.2)
    · simp
    · simp [expectedCost_readParityTree]
  simp_rw [hpt]
  cases hb : promiseWitnessBit ((promiseWitnessParamEquiv m).symm θ) (bj.1, Sum.inl bj.2)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hint : Integrable
        (fun s : Seed ↦ (tree s).expectedCost (promiseWitnessRandProblem m).oracle θ)
        (law : Measure Seed) := by
      classical
      have heq : (fun s : Seed ↦ (tree s).expectedCost (promiseWitnessRandProblem m).oracle θ) =
          fun s ↦ ∑ sk ∈ OracleTree.skeletonsLe bound,
            ({s' : Seed | (tree s').skeleton = sk}).indicator
              (fun _ ↦ sk.expectedCost (promiseWitnessRandProblem m).oracle θ) s := by
        ext s
        rw [Finset.sum_eq_single (tree s).skeleton]
        · rw [Set.indicator_of_mem (by simp), OracleTree.expectedCost_skeleton]
        · intro sk _ hsk; exact Set.indicator_of_notMem (Ne.symm hsk) _
        · intro hn; exact absurd ((OracleTree.mem_skeletonsLe_iff _ _).mpr
            (by simpa using depth_le s)) hn
      rw [heq]
      exact integrable_finsetSum _ fun sk _ ↦ (integrable_const _).indicator (mSk sk)
    rw [integral_add (integrable_const 1) hint]
    have halg_int :=
      ClassicalAlg.integral_expectedCost_eq alg (promiseWitnessRandProblem m).oracle θ
    change ∫ s : Seed, (tree s).expectedCost (promiseWitnessRandProblem m).oracle θ
      ∂(law : Measure Seed) = alg.expectedCostAt (promiseWitnessRandProblem m).oracle θ at halg_int
    rw [halg_int]
    simp [alg]
  · simp

private noncomputable def promiseLasVegas (m : ℕ) [NeZero m]
    (tAll : OracleTree (Fin (m + 1) × (Fin (2 * m) ⊕ Fin m)) Bool (EuclideanSpace ℝ (Fin 1))) :
    ℕ → OracleAlg (DFin (Fintype.card (PromiseWitnessParam m)))
      (Fin (m + 1) × (Fin (2 * m) ⊕ Fin m)) Bool (EuclideanSpace ℝ (Fin 1))
  | 0 => ClassicalAlg.ofTree tAll
  | r + 1 =>
      let W := Fin (m + 1) × Fin (2 * m)
      have hW_pos : 0 < Fintype.card W := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        exact Nat.mul_pos (Nat.succ_pos m) (Nat.mul_pos (by norm_num) (NeZero.pos m))
      have : NeZero (Fintype.card W) := ⟨hW_pos.ne'⟩
      let eW : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
      ClassicalAlg.mixFin (fun i ↦ witnessStepBranch (promiseLasVegas m tAll r) (eW i))
        (fun _ ↦ 1 / (Fintype.card W : ℝ))
        (fun _ ↦ by positivity)
        (by simp [Nat.cast_ne_zero.mpr hW_pos.ne'])

/-- **Corollary 1 (Promise Boolean Functions — Exact Quadratic `Θ(√Det(f))` Separation)**
(`Introduction.tex:171–175`, `Preliminaries.tex:131, 134`): for every `m ≥ 1`, let
`P_m := promiseWitnessRandProblem m` and `ε_m := 1 / (128 * |Θ_m| ^ 2)`. Then:
1. `m ^ 2 + 1 ≤ R([P_m, 0]) ≤ 3 * m * (m + 1)` (`Det(f_m) = Θ(m ^ 2)`),
2. `R([P_m, ε_m]) = R([P_m, 0])` (`R([f_m, ε_m]) = Det(f_m)`),
3. `m ≤ R̄([P_m, 0]) ≤ 3 * m + 4` (`R̄([f_m, 0]) = Θ(m) = Θ(√Det(f_m))`), and
4. `(1 / 2) * R̄([P_m, 0]) ≤ R([P_m^n, ε_m]) / n ≤ R̄([P_m, 0]) + o(1)` as `n → ∞`
   (`lim_{n → ∞} R([f_m^n, ε_m]) / n = Θ(√Det(f_m))` up to universal constants). -/
theorem cor_separation_fknn_promise (m : ℕ) [NeZero m] :
    have : NeZero (Fintype.card (PromiseWitnessParam m)) := ⟨Fintype.card_ne_zero⟩
    let P := promiseWitnessRandProblem m
    let ε : ℝ := 1 / (128 * (Fintype.card (PromiseWitnessParam m) : ℝ) ^ 2)
    0 < ε ∧
      m ^ 2 + 1 ≤ P.worst 0 ∧
      P.worst 0 ≤ 3 * m * (m + 1) ∧
      P.worst ε = P.worst 0 ∧
      (m : ℝ) ≤ P.exp 0 ∧
      P.exp 0 ≤ 3 * (m : ℝ) + 4 ∧
      (∀ n : ℕ, 1 ≤ n → (1 / 2 : ℝ) * P.exp 0 ≤ (P.worstJoint n ε : ℝ) / n) ∧
      (∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
        ∀ n : ℕ, 1 ≤ n → (P.worstJoint n ε : ℝ) / n ≤ P.exp 0 + err n) := by
  have hm_pos : 0 < m := NeZero.pos m
  have : NeZero (Fintype.card (PromiseWitnessParam m)) := ⟨Fintype.card_ne_zero⟩
  dsimp only
  let QType := Fin (m + 1) × (Fin (2 * m) ⊕ Fin m)
  let Θm := DFin (Fintype.card (PromiseWitnessParam m))
  let eΘ : PromiseWitnessParam m ≃ Θm := promiseWitnessParamEquiv m
  let decParam : Θm → PromiseWitnessParam m := eΘ.symm
  have hdec_eΘ : ∀ p : PromiseWitnessParam m, decParam (eΘ p) = p := eΘ.symm_apply_apply
  let P := promiseWitnessRandProblem m
  let ε : ℝ := 1 / (128 * (Fintype.card (PromiseWitnessParam m) : ℝ) ^ 2)
  have hcard_pos : (0 : ℝ) < Fintype.card (PromiseWitnessParam m) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ge1 : (1 : ℝ) ≤ Fintype.card (PromiseWitnessParam m) := by
    exact_mod_cast Fintype.card_pos (α := PromiseWitnessParam m)
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  -- Zero-error deterministic tree querying all `(m + 1) * (3 * m)` coordinates
  let fTotal : (QType → Bool) → Bool := fun x ↦
    let bFound : Fin (m + 1) :=
      if h : ∃ b : Fin (m + 1), ∃ j : Fin (2 * m), x (b, Sum.inl j) = true
      then Classical.choose h else 0
    xorFin fun k ↦ x (bFound, Sum.inr k)
  obtain ⟨tAllDT, htAll_comp, htAll_depth⟩ := Cslib.DecisionTree.exists_computes fTotal
  let tAll := ofDecisionTree tAllDT
  have htAll_err0 : ∀ θ : Θm, tAll.errorProb P.oracle P.target θ = 0 := fun θ ↦ by
    have herr := errorProb_ofDecisionTree_gen (N := P.oracle)
      (x := fun θ' q ↦ promiseWitnessBit (decParam θ') q) (fun _ _ _ ↦ rfl)
      tAllDT (fun θ' ↦ xorFin (decParam θ').2.2) θ
    change tAll.errorProb P.oracle P.target θ = _ at herr
    rw [herr, htAll_comp (promiseWitnessBit (decParam θ))]
    have hex : ∃ b : Fin (m + 1), ∃ j : Fin (2 * m),
        promiseWitnessBit (decParam θ) (b, Sum.inl j) = true := by
      obtain ⟨j₀, hj₀⟩ := card_pos.mp ((decParam θ).2.1.2.symm ▸ hm_pos)
      exact ⟨(decParam θ).1, j₀, by simp [promiseWitnessBit, hj₀]⟩
    have hb_eq : Classical.choose hex = (decParam θ).1 := by
      set b₀ := Classical.choose hex
      have hj0 : ∃ j, promiseWitnessBit (decParam θ) (b₀, Sum.inl j) = true :=
        Classical.choose_spec hex
      obtain ⟨j, hj⟩ := hj0
      simp only [promiseWitnessBit, decide_eq_true_eq] at hj
      exact hj.1
    have hf_eq : fTotal (promiseWitnessBit (decParam θ)) = xorFin (decParam θ).2.2 := by
      dsimp only [fTotal]
      rw [dite_eq_left_of_eq_true (eq_true hex), hb_eq]
      congr 1; ext k; simp [promiseWitnessBit]
    simp [hf_eq]
  have htAll_d : tAll.depth ≤ 3 * m * (m + 1) := by
    rw [depth_ofDecisionTree]
    refine htAll_depth.trans ?_
    have hcardQ : Fintype.card QType = (m + 1) * (2 * m + m) := by
      simp [QType, Fintype.card_prod, Fintype.card_sum]
    rw [hcardQ]
    exact le_of_eq (by ring)
  have hfeas0 : (P.feasible 0).Nonempty :=
    ⟨ClassicalAlg.ofTree tAll, fun θ ↦ by simp [htAll_err0 θ]⟩
  -- 1a. Deterministic upper bound `P.worst 0 ≤ 3 * m * (m + 1)`
  have hw0_ub : P.worst 0 ≤ 3 * m * (m + 1) := by
    have hmem : ClassicalAlg.ofTree tAll ∈ P.feasible 0 := fun θ ↦ by simp [htAll_err0 θ]
    have : Nonempty (P.feasible 0) := ⟨⟨_, hmem⟩⟩
    exact (Nat.sInf_le (Set.mem_range_self (⟨_, hmem⟩ : P.feasible 0))).trans
      ((ClassicalAlg.worstCost_ofTree tAll).trans_le htAll_d)
  -- Key deterministic tree lower bound: any zero-error `OracleTree` has depth `≥ m ^ 2 + 1`
  have htree_det_lb : ∀ u : OracleTree QType Bool (EuclideanSpace ℝ (Fin 1)),
      (∀ θ : Θm, u.errorProb P.oracle P.target θ = 0) → m ^ 2 + 1 ≤ u.depth := fun u hu0 ↦ by
    by_contra hlt
    have hcard_Q : (falsePathQueries u).card ≤ m ^ 2 :=
      (card_falsePathQueries_le_depth u).trans (by omega)
    let Q := falsePathQueries u
    have hex_b : ∃ b : Fin (m + 1), (Q.filter fun q ↦ q.1 = b).card < m := by
      by_contra! hall
      have hsum : (m + 1) * m ≤ Q.card := by
        calc (m + 1) * m
            = ∑ _b : Fin (m + 1), m := by simp
          _ ≤ ∑ b : Fin (m + 1), (Q.filter fun q ↦ q.1 = b).card := sum_le_sum fun b _ ↦ hall b
          _ = Q.card := by
              rw [← card_biUnion (fun b₁ _ b₂ _ hne ↦ disjoint_left.mpr fun q h1 h2 ↦
                hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
              congr 1; ext q; simp
      have : (m + 1) * m ≤ m * m := by simpa [sq] using hsum.trans hcard_Q
      nlinarith
    obtain ⟨bStar, hbStar⟩ := hex_b
    let Qwit : Finset (Fin (2 * m)) :=
      (Q.filter fun q ↦ q.1 = bStar).biUnion fun q ↦
        match q.2 with | Sum.inl j => {j} | Sum.inr _ => ∅
    have hQwit_lt : Qwit.card < m := by
      refine lt_of_le_of_lt (card_biUnion_le.trans ?_) hbStar
      have h1 : ∑ q ∈ Q.filter (fun q ↦ q.1 = bStar),
          (match q.2 with | Sum.inl j => ({j} : Finset (Fin (2 * m))) | Sum.inr _ => ∅).card ≤
          ∑ _q ∈ Q.filter (fun q ↦ q.1 = bStar), 1 :=
        sum_le_sum fun q _ ↦ by cases q.2 <;> simp
      simpa using h1
    have hsdiff : m ≤ ((univ : Finset (Fin (2 * m))) \ Qwit).card := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
      omega
    obtain ⟨T, hT_sub, hT_card⟩ := exists_subset_card_eq_aux hsdiff
    let Qpar : Finset (Fin m) :=
      (Q.filter fun q ↦ q.1 = bStar).biUnion fun q ↦
        match q.2 with | Sum.inl _ => ∅ | Sum.inr k => {k}
    have hQpar_lt : Qpar.card < m := by
      refine lt_of_le_of_lt (card_biUnion_le.trans ?_) hbStar
      have h1 : ∑ q ∈ Q.filter (fun q ↦ q.1 = bStar),
          (match q.2 with | Sum.inl _ => (∅ : Finset (Fin m)) | Sum.inr k => {k}).card ≤
          ∑ _q ∈ Q.filter (fun q ↦ q.1 = bStar), 1 :=
        sum_le_sum fun q _ ↦ by cases q.2 <;> simp
      simpa using h1
    have hpar_ne : ((univ : Finset (Fin m)) \ Qpar).Nonempty := by
      rw [← card_pos, card_sdiff, inter_univ, card_univ, Fintype.card_fin]
      omega
    obtain ⟨k₀, hk₀⟩ := hpar_ne
    have hk₀_not : k₀ ∉ Qpar := (mem_sdiff.mp hk₀).2
    let z₀ : Fin m → Bool := fun _ ↦ false
    let z₁ : Fin m → Bool := Function.update z₀ k₀ true
    let θ₀ : Θm := eΘ (bStar, ⟨T, hT_card⟩, z₀)
    let θ₁ : Θm := eΘ (bStar, ⟨T, hT_card⟩, z₁)
    have hfalse₀ : ∀ q ∈ Q, promiseWitnessBit (decParam θ₀) q = false := fun q hq ↦ by
      rw [hdec_eΘ]
      rcases q with ⟨b, j | k⟩
      · simp only [promiseWitnessBit, decide_eq_false_iff_not, not_and]
        intro hbb; subst hbb
        intro hjT
        have hjQ : j ∈ Qwit := mem_biUnion.mpr ⟨(b, Sum.inl j), mem_filter.mpr ⟨hq, rfl⟩, by simp⟩
        exact (mem_sdiff.mp (hT_sub hjT)).2 hjQ
      · simp only [promiseWitnessBit, z₀, ite_self]
    have hfalse₁ : ∀ q ∈ Q, promiseWitnessBit (decParam θ₁) q = false := fun q hq ↦ by
      rw [hdec_eΘ]
      rcases q with ⟨b, j | k⟩
      · simp only [promiseWitnessBit, decide_eq_false_iff_not, not_and]
        intro hbb; subst hbb
        intro hjT
        have hjQ : j ∈ Qwit := mem_biUnion.mpr ⟨(b, Sum.inl j), mem_filter.mpr ⟨hq, rfl⟩, by simp⟩
        exact (mem_sdiff.mp (hT_sub hjT)).2 hjQ
      · simp only [promiseWitnessBit]
        by_cases hbb : b = bStar
        · subst hbb
          have hkQ : k ∈ Qpar :=
            mem_biUnion.mpr ⟨(b, Sum.inr k), mem_filter.mpr ⟨hq, rfl⟩, by simp⟩
          have hkne : k ≠ k₀ := fun heq ↦ hk₀_not (heq ▸ hkQ)
          simp [z₁, z₀, Function.update_of_ne hkne]
        · simp [hbb]
    have he0 := errorProb_eq_along_falsePath (N := P.oracle)
      (g := fun θ q ↦ promiseWitnessBit (decParam θ) q) (fun _ _ _ ↦ rfl) P.target θ₀ u hfalse₀
    have he1 := errorProb_eq_along_falsePath (N := P.oracle)
      (g := fun θ q ↦ promiseWitnessBit (decParam θ) q) (fun _ _ _ ↦ rfl) P.target θ₁ u hfalse₁
    rw [hu0 θ₀] at he0
    rw [hu0 θ₁] at he1
    classical
    have hm0 : falsePathLeaf u ∈ P.target θ₀ := by
      by_contra hn; simp [hn] at he0
    have hm1 : falsePathLeaf u ∈ P.target θ₁ := by
      by_contra hn; simp [hn] at he1
    have hv0 : falsePathLeaf u = boolOutVec (xorFin z₀) := by
      have : falsePathLeaf u = boolOutVec (xorFin (decParam θ₀).2.2) := hm0
      rwa [hdec_eΘ] at this
    have hv1 : falsePathLeaf u = boolOutVec (xorFin z₁) := by
      have : falsePathLeaf u = boolOutVec (xorFin (decParam θ₁).2.2) := hm1
      rwa [hdec_eΘ] at this
    have hxor_eq : xorFin z₀ = xorFin z₁ := by
      simpa using congrArg vecToBool (hv0.symm.trans hv1)
    have hxor_ne : xorFin z₁ = !xorFin z₀ := by
      simpa [z₁, z₀] using xorFin_update_not z₀ k₀
    rw [hxor_ne] at hxor_eq
    cases xorFin z₀ <;> simp at hxor_eq
  -- Union-bound derandomization for `0 ≤ δ < 1 / |Θ_m|`: `P.worst δ ≥ m ^ 2 + 1` and `= P.worst 0`
  have hderand : ∀ {δ : ℝ}, 0 ≤ δ →
      δ < 1 / (Fintype.card (PromiseWitnessParam m) : ℝ) →
      ∀ π ∈ P.feasible δ, ∃ r : π.Seed, ∀ θ : Θm, (π.tree r).errorProb P.oracle P.target θ = 0 :=
    fun {δ} _ hδ π hπ ↦ by
      let g : π.Seed → ℝ := fun r ↦ ∑ θ : Θm, (π.tree r).errorProb P.oracle P.target θ
      have hg_int : Integrable g (π.law : Measure π.Seed) :=
        integrable_finsetSum _ fun θ _ ↦
          π.integrable_tree_errorProb_seed P.oracle P.measurableSet_target θ
      have hint_lt1 : ∫ r, g r ∂(π.law : Measure π.Seed) < 1 := by
        dsimp only [g]
        rw [integral_finsetSum _ fun θ _ ↦
          π.integrable_tree_errorProb_seed P.oracle P.measurableSet_target θ]
        calc ∑ θ : Θm, π.errorProbAt P.oracle P.target θ
            ≤ ∑ _θ : Θm, δ := sum_le_sum fun θ _ ↦ hπ θ
          _ = (Fintype.card (PromiseWitnessParam m) : ℝ) * δ := by
              simp [Θm]
          _ < 1 := by
              have := (lt_div_iff₀ hcard_pos).mp hδ
              linarith
      have hex_lt1 : ∃ r : π.Seed, g r < 1 := by
        by_contra! hall
        have h1 : (1 : ℝ) ≤ ∫ r, g r ∂(π.law : Measure π.Seed) := by
          calc (1 : ℝ) = ∫ _r, (1 : ℝ) ∂(π.law : Measure π.Seed) := by simp
            _ ≤ ∫ r, g r ∂(π.law : Measure π.Seed) :=
                integral_mono (integrable_const 1) hg_int hall
        linarith
      obtain ⟨r, hr⟩ := hex_lt1
      refine ⟨r, fun θ ↦ ?_⟩
      rcases tree_errorProb_zero_or_one (isDeterministic_promiseWitnessOracle m)
        P.target θ (π.tree r) with h0 | h1
      · exact h0
      · exfalso
        have hge : (1 : ℝ) ≤ g r := by
          rw [← h1]
          exact single_le_sum (fun θ' _ ↦ (π.tree r).errorProb_nonneg P.oracle P.target θ')
            (mem_univ θ)
        linarith
  have hw0_lb : m ^ 2 + 1 ≤ P.worst 0 := by
    have : Nonempty (P.feasible 0) := Set.Nonempty.to_subtype hfeas0
    obtain ⟨⟨π, hπ⟩, hwc⟩ :=
      Nat.sInf_mem (Set.range_nonempty fun σ : P.feasible 0 ↦ σ.1.worstCost)
    obtain ⟨r, hr0⟩ := hderand le_rfl (div_pos zero_lt_one hcard_pos) π hπ
    have hwc' : π.worstCost = P.worst 0 := hwc
    rw [← hwc']
    exact (htree_det_lb (π.tree r) hr0).trans (π.depth_le_worstCost r)
  have hε_lt_inv : ε < 1 / (Fintype.card (PromiseWitnessParam m) : ℝ) := by
    dsimp only [ε]
    rw [div_lt_div_iff₀ (by positivity) hcard_pos, one_mul, one_mul]
    nlinarith
  have hw_ε_eq : P.worst ε = P.worst 0 := by
    have : Nonempty (P.feasible 0) := Set.Nonempty.to_subtype hfeas0
    have : Nonempty (P.feasible ε) := Set.Nonempty.to_subtype (P.feasible_pos ε hε_pos)
    refine le_antisymm ?_ ?_
    · obtain ⟨⟨π, hπ⟩, hwc⟩ :=
        Nat.sInf_mem (Set.range_nonempty fun σ : P.feasible 0 ↦ σ.1.worstCost)
      have hwc' : π.worstCost = P.worst 0 := hwc
      rw [← hwc']
      exact Nat.sInf_le (Set.mem_range_self (⟨π, P.feasible_mono hε_pos.le hπ⟩ : P.feasible ε))
    · obtain ⟨⟨π, hπ⟩, hwc⟩ :=
        Nat.sInf_mem (Set.range_nonempty fun σ : P.feasible ε ↦ σ.1.worstCost)
      obtain ⟨r, hr0⟩ := hderand hε_pos.le hε_lt_inv π hπ
      have hmem0 : ClassicalAlg.ofTree (π.tree r) ∈ P.feasible 0 := fun θ ↦ by simp [hr0 θ]
      have hwc' : π.worstCost = P.worst ε := hwc
      rw [← hwc']
      exact (Nat.sInf_le (Set.mem_range_self (⟨_, hmem0⟩ : P.feasible 0))).trans
        ((ClassicalAlg.worstCost_ofTree _).trans_le (π.depth_le_worstCost r))
  -- 3a. Zero-error expected lower bound `m ≤ P.exp 0` via `m`-bit parity sensitivity on block `0`
  have hexp0_lb : (m : ℝ) ≤ P.exp 0 := by
    have : Nonempty (P.feasible 0) := Set.Nonempty.to_subtype hfeas0
    have : Nonempty (ProbabilityMeasure Θm) := ⟨diracProb (Classical.arbitrary Θm)⟩
    let T₀ : HalfSet m := Classical.arbitrary (HalfSet m)
    let z₀ : Fin m → Bool := fun _ ↦ false
    let θ_base : Θm := eΘ (0, T₀, z₀)
    have htree_m : ∀ u : OracleTree QType Bool (EuclideanSpace ℝ (Fin 1)),
        (∀ z : Fin m → Bool, u.errorProb P.oracle P.target (eΘ (0, T₀, z)) = 0) →
        (m : ℝ) ≤ u.expectedCost P.oracle θ_base := fun u hu_all ↦ by
      have hcost_ge_card : ∀ w : OracleTree QType Bool (EuclideanSpace ℝ (Fin 1)),
          ((witnessPathQueries (0, T₀, z₀) w).card : ℝ) ≤ w.expectedCost P.oracle θ_base := by
        intro w
        induction w with
        | leaf _ => simp [witnessPathQueries]
        | query q next ih =>
          have hprob : ∀ y : Bool,
              P.oracle.prob θ_base q y =
                if promiseWitnessBit (0, T₀, z₀) q = y then 1 else 0 := fun y ↦ by
            change (if promiseWitnessBit (decParam θ_base) q = y then (1 : ℝ) else 0) = _
            rw [hdec_eΘ]
          simp only [witnessPathQueries, OracleTree.expectedCost_query, Fintype.sum_bool, hprob]
          have hcard : ((insert q
              (witnessPathQueries (0, T₀, z₀) (next (promiseWitnessBit (0, T₀, z₀) q)))).card :
              ℝ) ≤ 1 + ((witnessPathQueries (0, T₀, z₀)
                (next (promiseWitnessBit (0, T₀, z₀) q))).card : ℝ) := by
            exact_mod_cast (card_insert_le q _).trans_eq (Nat.add_comm _ 1)
          refine hcard.trans ?_
          cases hq : promiseWitnessBit (0, T₀, z₀) q
          · simpa [hq] using ih false
          · simpa [hq] using ih true
      have hpath_err : ∀ (w : OracleTree QType Bool (EuclideanSpace ℝ (Fin 1))) (z : Fin m → Bool),
          (∀ q ∈ witnessPathQueries (0, T₀, z₀) w, promiseWitnessBit (0, T₀, z) q =
            promiseWitnessBit (0, T₀, z₀) q) →
          w.errorProb P.oracle P.target (eΘ (0, T₀, z)) =
            by classical
               exact if witnessPathLeaf (0, T₀, z₀) w ∈ P.target (eΘ (0, T₀, z)) then 0 else 1 := by
        intro w z hz
        classical
        induction w with
        | leaf _ => rw [OracleTree.errorProb_leaf]; rfl
        | query q next ih =>
          have hq : promiseWitnessBit (0, T₀, z) q = promiseWitnessBit (0, T₀, z₀) q :=
            hz q (mem_insert_self q _)
          have hprob : ∀ y : Bool,
              P.oracle.prob (eΘ (0, T₀, z)) q y =
                if promiseWitnessBit (0, T₀, z₀) q = y then 1 else 0 := fun y ↦ by
            change (if promiseWitnessBit (decParam (eΘ (0, T₀, z))) q = y then (1 : ℝ) else 0) = _
            rw [hdec_eΘ, hq]
          simp only [OracleTree.errorProb_query, Fintype.sum_bool, hprob]
          by_cases hq₀ : promiseWitnessBit (0, T₀, z₀) q = true
          · simp only [hq₀, ↓reduceIte, Bool.true_eq_false, one_mul, zero_mul, add_zero]
            refine (ih true fun q' hq' ↦ hz q' (by simp [witnessPathQueries, hq₀, hq'])).trans ?_
            have hl : witnessPathLeaf (0, T₀, z₀) (OracleTree.query q next) =
                witnessPathLeaf (0, T₀, z₀) (next true) := by simp [witnessPathLeaf, hq₀]
            rw [hl]
          · have hq₀' : promiseWitnessBit (0, T₀, z₀) q = false := Bool.eq_false_iff.mpr hq₀
            simp only [hq₀', Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul, zero_add]
            refine (ih false fun q' hq' ↦ hz q' (by simp [witnessPathQueries, hq₀', hq'])).trans ?_
            have hl : witnessPathLeaf (0, T₀, z₀) (OracleTree.query q next) =
                witnessPathLeaf (0, T₀, z₀) (next false) := by simp [witnessPathLeaf, hq₀']
            rw [hl]
      have hall_par : ∀ k : Fin m,
          ((0 : Fin (m + 1)), Sum.inr k) ∈ witnessPathQueries (0, T₀, z₀) u := fun k ↦ by
        by_contra hnot
        let z₁ := Function.update z₀ k true
        have hagree : ∀ q ∈ witnessPathQueries (0, T₀, z₀) u,
            promiseWitnessBit (0, T₀, z₁) q = promiseWitnessBit (0, T₀, z₀) q := fun q hq ↦ by
          rcases q with ⟨b, j | k'⟩
          · rfl
          · by_cases hb0 : b = 0
            · subst hb0
              have hkne : k' ≠ k := fun heq ↦ hnot (heq ▸ hq)
              simp [promiseWitnessBit, z₁, z₀, Function.update_of_ne hkne]
            · simp [promiseWitnessBit, hb0]
        have he0 := hpath_err u z₀ (fun _ _ ↦ rfl)
        have he1 := hpath_err u z₁ hagree
        rw [hu_all z₀] at he0
        rw [hu_all z₁] at he1
        classical
        have hm0 : witnessPathLeaf (0, T₀, z₀) u ∈ P.target (eΘ (0, T₀, z₀)) := by
          by_contra hn; simp [hn] at he0
        have hm1 : witnessPathLeaf (0, T₀, z₀) u ∈ P.target (eΘ (0, T₀, z₁)) := by
          by_contra hn; simp [hn] at he1
        have hv0 : witnessPathLeaf (0, T₀, z₀) u = boolOutVec (xorFin z₀) := by
          have : witnessPathLeaf (0, T₀, z₀) u =
              boolOutVec (xorFin (decParam (eΘ (0, T₀, z₀))).2.2) := hm0
          rwa [hdec_eΘ] at this
        have hv1 : witnessPathLeaf (0, T₀, z₀) u = boolOutVec (xorFin z₁) := by
          have : witnessPathLeaf (0, T₀, z₀) u =
              boolOutVec (xorFin (decParam (eΘ (0, T₀, z₁))).2.2) := hm1
          rwa [hdec_eΘ] at this
        have hxeq : xorFin z₀ = xorFin z₁ := by
          simpa using congrArg vecToBool (hv0.symm.trans hv1)
        have hxne : xorFin z₁ = !xorFin z₀ := by simpa [z₁, z₀] using xorFin_update_not z₀ k
        rw [hxne] at hxeq
        cases xorFin z₀ <;> simp at hxeq
      have hcard_ge_m : m ≤ (witnessPathQueries (0, T₀, z₀) u).card := by
        have hsub : (univ.image fun k : Fin m ↦ ((0 : Fin (m + 1)), (Sum.inr k : Fin (2 * m) ⊕
            Fin m))) ⊆ witnessPathQueries (0, T₀, z₀) u := by
          intro q hq
          obtain ⟨k, -, rfl⟩ := mem_image.mp hq
          exact hall_par k
        calc m = (univ : Finset (Fin m)).card := by simp
          _ = (univ.image fun k : Fin m ↦ ((0 : Fin (m + 1)), (Sum.inr k : Fin (2 * m) ⊕
                Fin m))).card :=
              (card_image_of_injective _ fun k₁ k₂ h ↦ by injection h with _ h2; injection h2).symm
          _ ≤ (witnessPathQueries (0, T₀, z₀) u).card := card_le_card hsub
      exact (Nat.cast_le.mpr hcard_ge_m).trans (hcost_ge_card u)
    refine le_ciInf fun ⟨π, hπ⟩ ↦ ?_
    have hae_all : ∀ᵐ r ∂(π.law : Measure π.Seed),
        ∀ z : Fin m → Bool, (π.tree r).errorProb P.oracle P.target (eΘ (0, T₀, z)) = 0 := by
      rw [eventually_all]
      intro z
      have hint := π.integrable_tree_errorProb_seed P.oracle P.measurableSet_target (eΘ (0, T₀, z))
      have he0 : ∫ r, (π.tree r).errorProb P.oracle P.target (eΘ (0, T₀, z))
          ∂(π.law : Measure π.Seed) = 0 :=
        le_antisymm (hπ (eΘ (0, T₀, z))) (integral_nonneg fun r ↦
          (π.tree r).errorProb_nonneg _ _ _)
      exact (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun r ↦ (π.tree r).errorProb_nonneg _ _ _) hint).mp he0
    have hae_cost : ∀ᵐ r ∂(π.law : Measure π.Seed),
        (m : ℝ) ≤ (π.tree r).expectedCost P.oracle θ_base := by
      filter_upwards [hae_all] with r hr using htree_m (π.tree r) hr
    have hint_c : Integrable (fun r ↦ (π.tree r).expectedCost P.oracle θ_base)
        (π.law : Measure π.Seed) := by
      classical
      have heq : (fun r ↦ (π.tree r).expectedCost P.oracle θ_base) = fun r ↦
          ∑ s ∈ OracleTree.skeletonsLe π.bound,
            ({r' | (π.tree r').skeleton = s}).indicator
              (fun _ ↦ s.expectedCost P.oracle θ_base) r := by
        ext r
        rw [Finset.sum_eq_single (π.tree r).skeleton]
        · rw [Set.indicator_of_mem (by simp), OracleTree.expectedCost_skeleton]
        · intro s _ hs; exact Set.indicator_of_notMem (Ne.symm hs) _
        · intro hn
          exact absurd ((OracleTree.mem_skeletonsLe_iff _ _).mpr (by simpa using π.depth_le r)) hn
      rw [heq]
      exact integrable_finsetSum _ fun s _ ↦
        (integrable_const _).indicator (π.measurableSet_skeleton s)
    have hcost_base : (m : ℝ) ≤ π.expectedCost P.oracle (diracProb θ_base) := by
      simp only [ClassicalAlg.expectedCost_dirac, ← π.integral_expectedCost_eq]
      calc (m : ℝ) = ∫ _r, (m : ℝ) ∂(π.law : Measure π.Seed) := by simp
        _ ≤ ∫ r, (π.tree r).expectedCost P.oracle θ_base ∂(π.law : Measure π.Seed) :=
            integral_mono_ae (integrable_const _) hint_c hae_cost
    exact hcost_base.trans (le_ciSup ⟨(π.worstCost : ℝ), by
      rintro _ ⟨ν, rfl⟩; exact π.expectedCost_le_worstCost _ _⟩ (diracProb θ_base))
  -- 3b. Zero-error Las Vegas upper bound `P.exp 0 ≤ 3 * m + 4` via `L`-round witness sampling
  have hexp0_ub : P.exp 0 ≤ 3 * (m : ℝ) + 4 := by
    let W := Fin (m + 1) × Fin (2 * m)
    have hW_card : Fintype.card W = (m + 1) * (2 * m) := by simp [W, Fintype.card_prod]
    have hW_pos : 0 < Fintype.card W := by rw [hW_card]; positivity
    let eW : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
    have : NeZero (Fintype.card W) := ⟨hW_pos.ne'⟩
    let lasVegas := promiseLasVegas m tAll
    have hlv_err0 : ∀ (r : ℕ) (θ : Θm),
        (lasVegas r).errorProbAt P.oracle P.target θ = 0 := by
      intro r
      induction r with
      | zero => intro θ; simp [lasVegas, promiseLasVegas, htAll_err0 θ]
      | succ r ih =>
        intro θ
        dsimp only [lasVegas, promiseLasVegas]
        rw [ClassicalAlg.errorProbAt_mixFin _ _ _ _ _ P.measurableSet_target]
        refine sum_eq_zero fun i _ ↦ ?_
        have hbr_err :
            (witnessStepBranch (lasVegas r) (eW i)).errorProbAt P.oracle P.target θ = 0 := by
          rw [errorProbAt_witnessStepBranch (lasVegas r) (eW i) θ]
          split_ifs
          · rfl
          · exact ih θ
        exact mul_eq_zero_of_right _ hbr_err
    let qRate : ℝ := 1 - 1 / (2 * ((m : ℝ) + 1))
    have hq_nn : 0 ≤ qRate := by
      dsimp only [qRate]
      have : 1 / (2 * ((m : ℝ) + 1)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
    have hq_lt1 : qRate < 1 := by
      dsimp only [qRate]
      have : 0 < 1 / (2 * ((m : ℝ) + 1)) := by positivity
      linarith
    have hlv_cost : ∀ (r : ℕ) (θ : Θm),
        (lasVegas r).expectedCostAt P.oracle θ ≤
          (2 * ((m : ℝ) + 1) + (m : ℝ)) + qRate ^ r * (3 * (m : ℝ) * ((m : ℝ) + 1)) := by
      intro r
      induction r with
      | zero =>
        intro θ
        simp only [lasVegas, promiseLasVegas, expectedCostAt_ofTree, pow_zero, one_mul]
        have h1 : tAll.expectedCost P.oracle θ ≤ (tAll.depth : ℝ) :=
          tAll.expectedCost_le_depth P.oracle θ
        have h2 : (tAll.depth : ℝ) ≤ 3 * (m : ℝ) * ((m : ℝ) + 1) := by exact_mod_cast htAll_d
        linarith
      | succ r ih =>
        intro θ
        dsimp only [lasVegas, promiseLasVegas]
        rw [ClassicalAlg.expectedCostAt_mixFin]
        have hbr_cost : ∀ i : Fin (Fintype.card W),
            (witnessStepBranch (lasVegas r) (eW i)).expectedCostAt P.oracle θ =
            1 + if promiseWitnessBit (decParam θ) ((eW i).1, Sum.inl (eW i).2) = true
                then (m : ℝ) else (lasVegas r).expectedCostAt P.oracle θ :=
          fun i ↦ expectedCostAt_witnessStepBranch (lasVegas r) (eW i) θ
        change (∑ i : Fin (Fintype.card W), (1 / (Fintype.card W : ℝ)) *
          (witnessStepBranch (lasVegas r) (eW i)).expectedCostAt P.oracle θ) ≤ _
        simp_rw [hbr_cost]
        have hhit_sum : (∑ i : Fin (Fintype.card W), (1 / (Fintype.card W : ℝ)) *
            (1 + if promiseWitnessBit (decParam θ) ((eW i).1, Sum.inl (eW i).2) = true
              then (m : ℝ) else (lasVegas r).expectedCostAt P.oracle θ)) =
            1 + (1 / (2 * ((m : ℝ) + 1))) * (m : ℝ) +
              qRate * (lasVegas r).expectedCostAt P.oracle θ := by
          rw [← mul_sum, Equiv.sum_comp eW (fun w : W ↦
            (1 : ℝ) + if promiseWitnessBit (decParam θ) (w.1, Sum.inl w.2) = true
              then (m : ℝ) else (lasVegas r).expectedCostAt P.oracle θ)]
          have hcard_true : (univ.filter fun w : W ↦
              promiseWitnessBit (decParam θ) (w.1, Sum.inl w.2) = true).card = m := by
            have heq : (univ.filter fun w : W ↦
                promiseWitnessBit (decParam θ) (w.1, Sum.inl w.2) = true) =
                (decParam θ).2.1.1.image (fun j ↦ ((decParam θ).1, j)) := by
              ext ⟨b, j⟩
              dsimp only [W]
              simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq,
                promiseWitnessBit, decide_eq_true_eq]
              constructor
              · rintro ⟨rfl, hj⟩; exact ⟨j, hj, rfl, rfl⟩
              · rintro ⟨j', hj', hb, rfl⟩; exact ⟨hb.symm, hj'⟩
            rw [heq, card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
              (decParam θ).2.1.2]
          have hcard_false : (univ.filter fun w : W ↦
              ¬(promiseWitnessBit (decParam θ) (w.1, Sum.inl w.2) = true)).card =
              (m + 1) * (2 * m) - m := by
            have htot := card_filter_add_card_filter_not
              (s := (univ : Finset W))
              (p := fun w : W ↦ promiseWitnessBit (decParam θ) (w.1, Sum.inl w.2) = true)
            rw [card_univ, hW_card, hcard_true] at htot
            omega
          have hsum_ite : (∑ w : W,
              ((1 : ℝ) + if promiseWitnessBit (decParam θ) (w.1, Sum.inl w.2) = true
                then (m : ℝ) else (lasVegas r).expectedCostAt P.oracle θ)) =
              (Fintype.card W : ℝ) + (m : ℝ) * (m : ℝ) +
                (((m + 1) * (2 * m) - m : ℕ) : ℝ) *
                  (lasVegas r).expectedCostAt P.oracle θ := by
            rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
              ← sum_filter_add_sum_filter_not univ
                (fun w : W ↦ promiseWitnessBit (decParam θ) (w.1, Sum.inl w.2) = true)]
            have h1 : (∑ x ∈ univ.filter (fun w : W ↦
                promiseWitnessBit (decParam θ) (w.1, Sum.inl w.2) = true),
                if promiseWitnessBit (decParam θ) (x.1, Sum.inl x.2) = true then (m : ℝ)
                else (lasVegas r).expectedCostAt P.oracle θ) = (m : ℝ) * (m : ℝ) := by
              rw [sum_congr (g := fun _ ↦ (m : ℝ)) rfl fun x hx ↦ by simp [(mem_filter.mp hx).2],
                sum_const, hcard_true, nsmul_eq_mul]
            have h2 : (∑ x ∈ univ.filter (fun w : W ↦
                ¬(promiseWitnessBit (decParam θ) (w.1, Sum.inl w.2) = true)),
                if promiseWitnessBit (decParam θ) (x.1, Sum.inl x.2) = true then (m : ℝ)
                else (lasVegas r).expectedCostAt P.oracle θ) =
                (((m + 1) * (2 * m) - m : ℕ) : ℝ) *
                  (lasVegas r).expectedCostAt P.oracle θ := by
              rw [sum_congr (g := fun _ ↦ (lasVegas r).expectedCostAt P.oracle θ) rfl
                  fun x hx ↦ by simp [(mem_filter.mp hx).2],
                sum_const, hcard_false, nsmul_eq_mul]
            rw [h1, h2, add_assoc]
          have hm_le : m ≤ (m + 1) * (2 * m) := by nlinarith
          rw [hsum_ite, hW_card, Nat.cast_sub hm_le]
          push_cast
          dsimp only [qRate]
          have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
          have hm1_0 : ((m : ℝ) + 1) ≠ 0 := by positivity
          field_simp
        rw [hhit_sum]
        have hstep := mul_le_mul_of_nonneg_left (ih θ) hq_nn
        dsimp only [qRate] at hstep ⊢
        have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have halg : 1 + 1 / (2 * ((m : ℝ) + 1)) * (m : ℝ) +
            (1 - 1 / (2 * ((m : ℝ) + 1))) * (2 * ((m : ℝ) + 1) + (m : ℝ)) =
            2 * ((m : ℝ) + 1) + (m : ℝ) := by
          field_simp
          ring
        calc 1 + 1 / (2 * ((m : ℝ) + 1)) * (m : ℝ) +
              (1 - 1 / (2 * ((m : ℝ) + 1))) * (lasVegas r).expectedCostAt P.oracle θ
            ≤ 1 + 1 / (2 * ((m : ℝ) + 1)) * (m : ℝ) +
                (1 - 1 / (2 * ((m : ℝ) + 1))) *
                  ((2 * ((m : ℝ) + 1) + (m : ℝ)) +
                    (1 - 1 / (2 * ((m : ℝ) + 1))) ^ r * (3 * (m : ℝ) * ((m : ℝ) + 1))) := by
              linarith
          _ = (2 * ((m : ℝ) + 1) + (m : ℝ)) +
                (1 - 1 / (2 * ((m : ℝ) + 1))) ^ (r + 1) * (3 * (m : ℝ) * ((m : ℝ) + 1)) := by
              rw [pow_succ']
              linear_combination halg
    have hpow_lim : Tendsto (fun r : ℕ ↦ qRate ^ r * (3 * (m : ℝ) * ((m : ℝ) + 1)))
        atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt1).mul_const
        (3 * (m : ℝ) * ((m : ℝ) + 1))
    obtain ⟨L, hL⟩ := (hpow_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 2))).exists
    have hL_lt : qRate ^ L * (3 * (m : ℝ) * ((m : ℝ) + 1)) < 2 := hL
    have : Nonempty (P.feasible 0) := Set.Nonempty.to_subtype hfeas0
    have : Nonempty (ProbabilityMeasure Θm) := ⟨diracProb (Classical.arbitrary Θm)⟩
    have hlv_feas : lasVegas L ∈ P.feasible 0 := fun θ ↦ (hlv_err0 L θ).le
    refine (ciInf_le ⟨0, by rintro _ ⟨σ, rfl⟩; exact Real.iSup_nonneg fun _ ↦
      σ.1.expectedCost_nonneg _ _⟩ (⟨lasVegas L, hlv_feas⟩ : P.feasible 0)).trans ?_
    refine ciSup_le fun ν ↦ ?_
    rw [ClassicalAlg.expectedCost_eq_integral, integral_fintype_prob ν]
    calc ∑ θ : Θm, (ν : Measure _).real {θ} * (lasVegas L).expectedCostAt P.oracle θ
        ≤ ∑ θ : Θm, (ν : Measure _).real {θ} * (3 * (m : ℝ) + 4) :=
          sum_le_sum fun θ _ ↦ mul_le_mul_of_nonneg_left
            ((hlv_cost L θ).trans (by linarith)) measureReal_nonneg
      _ = 3 * (m : ℝ) + 4 := by rw [← sum_mul, sum_measureReal_singleton, one_mul]
  -- 4. Asymptotic direct-sum bounds at `ε_m`
  have hε_cr : ε < ((1 / 2 : ℝ) / (4 * (Fintype.card Θm : ℝ))) ^ 2 := by
    have hc : (Fintype.card Θm : ℝ) = Fintype.card (PromiseWitnessParam m) := by simp [Θm]
    rw [hc]
    dsimp only [ε]
    have hsq : ((1 / 2 : ℝ) / (4 * (Fintype.card (PromiseWitnessParam m) : ℝ))) ^ 2 =
        1 / (64 * (Fintype.card (PromiseWitnessParam m) : ℝ) ^ 2) := by ring
    rw [hsq, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos hcard_pos]
  have hlb0 := lem_conti_0_cr_deterministic P (isDeterministic_promiseWitnessOracle m) hfeas0
    (δ := 1 / 2) (by norm_num) (by norm_num) hε_pos hε_cr
  obtain ⟨πs, err, hπs_feas, hπs_cost, herr_lim⟩ := lem_algo_cr_zero P hfeas0 hε_pos
  refine ⟨hε_pos, hw0_lb, hw0_ub, hw_ε_eq, hexp0_lb, hexp0_ub,
    fun n hn ↦ ?_, err, herr_lim, fun n hn ↦ ?_⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [le_div_iff₀ hn_pos]
    calc (1 / 2 : ℝ) * P.exp 0 * (n : ℝ)
        ≤ P.exp ε * (n : ℝ) := by
          have : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
          rw [← this]
          exact mul_le_mul_of_nonneg_right hlb0 hn_pos.le
      _ = (n : ℝ) * P.exp ε := mul_comm _ _
      _ ≤ P.expCoord n ε := lem_nE_randomized_go P n (P.feasible_pos ε hε_pos)
      _ ≤ P.expJoint n ε := by
          have : Nonempty (P.feasibleJoint n ε) :=
            Set.Nonempty.to_subtype (P.feasibleJoint_nonempty_pos n hε_pos)
          refine le_ciInf fun ⟨σ, hσ⟩ ↦ ciInf_le ⟨0, by
            rintro _ ⟨τ, rfl⟩; exact Real.iSup_nonneg fun _ ↦ τ.1.expectedCost_nonneg _ _⟩
            (⟨σ, P.feasibleJoint_subset_feasibleCoord n ε hσ⟩ : P.feasibleCoord n ε)
      _ ≤ (P.worstJoint n ε : ℝ) :=
          P.expJoint_le_worstJoint n (P.feasibleJoint_nonempty_pos n hε_pos)
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have : Nonempty (P.feasibleJoint n ε) := ⟨⟨πs n, hπs_feas n⟩⟩
    have hwc_le : P.worstJoint n ε ≤ (πs n).worstCost :=
      Nat.sInf_le (Set.mem_range_self (⟨πs n, hπs_feas n⟩ : P.feasibleJoint n ε))
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hwc_le) hn_pos.le).trans (hπs_cost n hn)

end Papers.arxiv_2408_15570
