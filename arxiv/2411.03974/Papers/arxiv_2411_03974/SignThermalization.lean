module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wonjun Lee, Hyukjoon Kwon, Gil Young Cho,
   "Fast pseudothermalization", arXiv:2411.03974, https://arxiv.org/abs/2411.03974. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Papers.arxiv_2411_03974.CircuitCoupling
public import Papers.arxiv_2411_03974.ConjunctionMGF
public import Papers.arxiv_2411_03974.ConjunctionRank
public import Papers.arxiv_2411_03974.Defs
public import Papers.arxiv_2411_03974.RandomMatrixRank
public import Papers.arxiv_2411_03974.RankNegligibility
public import Papers.arxiv_2411_03974.SubsetThermalization
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sign Thermalization: Algorithm 5, Counterexamples, and Theorems 5–6 (`arXiv:2411.03974`, Sec. IV)

This module formalizes Section IV of *Fast pseudothermalization*:

* **Exact Depth-1 Pauli-Z Rank Bound**: `prmc_rank_fail_prob_iid_pauliZ_le` and
  `negligible_prmc_pauliZ_rank_failure` for `m = 1, p = n, L = 1` when `n - t(n) = \omega(\log n)`.
* **Algorithm 5 (`\label{alg:depth_opt_sign}`, `main.tex:354-377`)**: `depthOptSignLayer`,
  `depthOptSignCircuit`, `depthOptSignPhase`, exact unitary phase action on `subsetPhaseState`,
  exact depth `L`, CCX depth `\le L \max(1, m - 2)`, and coupling
  `depthOptSignTCopyPMF_closeTo_uniform`.
* **Sharp Repaired Theorems 5 and 6** (counterexamples to the literal boundary regimes live in
  `Papers.arxiv_2411_03974.SignCounterexamples`):
  - `thm_low_depth_sign_randomization_small_t` (Theorem 5, `n - t(n) = \omega(\log n)`, depth `1`).
  - `thm_low_depth_sign_randomization_large_t` (Theorem 6 in exact Algorithm 5 with
    `m = \lceil \log_2 t \rceil` for all `2 \le t = \mathrm{poly}(n)`).
  - `thm_low_depth_sign_randomization_logn` (Theorem 6 with literal `m = \lceil \log_2 n \rceil`
    in exact Algorithm 5 for `n \le t \le n^2 / (400 \lceil \log_2 n \rceil)`).
  - `thm_low_depth_sign_randomization_iid_model` (Theorem 6 with literal
    `m = \lceil \log_2 n \rceil` in the paper's i.i.d. model via Lemma 1 for all
    `n \le t = \mathrm{poly}(n)`).
-/

public section

namespace Papers.arxiv_2411_03974

open scoped BigOperators NNReal ENNReal
open Filter Cslib.Probability Matrix

private theorem rank_submatrix_col_equiv {α β : Type*} [Fintype α] [Fintype β] {t : ℕ}
    (M : Matrix (Fin t) α (ZMod 2)) (e : β ≃ α) : (M.submatrix id e).rank = M.rank := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  change Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin (M.submatrix id e))) =
    Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin M))
  refine congrArg (fun S : Submodule (ZMod 2) (Fin t → ZMod 2) => Module.finrank (ZMod 2) S) ?_
  ext v; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨w ∘ e.symm, funext fun i => ?_⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
    exact (Fintype.sum_equiv e _ _ fun b => by simp).symm
  · rintro ⟨w, rfl⟩
    refine ⟨w ∘ e, funext fun i => ?_⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
    exact Fintype.sum_equiv e _ _ fun b => rfl

private theorem two_le_clog_two {n : ℕ} (hn : 4 ≤ n) : 2 ≤ Nat.clog 2 n := by
  by_contra h
  have h1 : Nat.clog 2 n ≤ 1 := by omega
  have h2 := Nat.le_pow_clog (by norm_num : 1 < 2) n
  have h3 : 2 ^ Nat.clog 2 n ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) h1
  omega

private theorem clog_two_le_self {n : ℕ} (hn : 4 ≤ n) : Nat.clog 2 n ≤ n := by
  have hpred : 2 ^ (Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self (b := 2) (by omega)
  have hlt : Nat.clog 2 n - 1 < 2 ^ (Nat.clog 2 n - 1) := Nat.lt_two_pow_self
  omega

private theorem two_pow_clog_two_lt_two_mul {n : ℕ} (hn : 4 ≤ n) : 2 ^ Nat.clog 2 n < 2 * n := by
  have hm1 : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
  have hpred : 2 ^ (Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self (b := 2) (by omega)
  have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ']
  omega

private theorem prmcRankFailProbDistinct_nonneg (n p m t L : ℕ) (hpm : p * m ≤ n) :
    0 ≤ prmcRankFailProbDistinct n p m t L hpm := by
  rw [prmcRankFailProbDistinct_eq_sum]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])

/-! ### Exact Depth-1 Pauli-Z (`m = 1, p = s, L = 1`) Bound -/

/-- **Exact Depth-1 Pauli-Z (`m = 1, p = s, L = 1`) Rank Bound** (for Theorem 5):
`\Pr_{xs, Ls}[\mathrm{rank}(X_{\mathrm{par}}) < t] \le 2^t / 2^s`. -/
theorem prmc_rank_fail_prob_iid_pauliZ_le {s t : ℕ} :
    prmcRankFailProbIID s s 1 t 1 (by omega) ≤ (2 : ℝ) ^ t / (2 : ℝ) ^ s := by
  classical
  have hpm : s * 1 ≤ s := by omega
  have hmean_half : ∀ {w : ℕ}, 1 ≤ w →
      (∑ y : Fin w → Fin 1 → Bool,
        (PMF.uniformOfFintype (Fin w → Fin 1 → Bool) y).toReal *
          (1 - (oddBinCount y : ℝ) / 2)) = 1 / 2 := by
    intro w hw
    let i0 : Fin w := ⟨0, by omega⟩
    let flip : Equiv.Perm (Fin w → Fin 1 → Bool) :=
      { toFun := fun y => Function.update y i0 (fun _ => !(y i0 0))
        invFun := fun y => Function.update y i0 (fun _ => !(y i0 0))
        left_inv := fun y => by
          funext i k
          by_cases h : i = i0
          · subst h; have hk : k = 0 := Subsingleton.elim k 0; subst hk; simp
          · simp [Function.update_of_ne h]
        right_inv := fun y => by
          funext i k
          by_cases h : i = i0
          · subst h; have hk : k = 0 := Subsingleton.elim k 0; subst hk; simp
          · simp [Function.update_of_ne h] }
    have hflip_sum : ∀ y : Fin w → Fin 1 → Bool, oddBinCount y + oddBinCount (flip y) = 2 := by
      intro y
      let b0 : Fin 1 → Bool := fun _ => false
      let b1 : Fin 1 → Bool := fun _ => true
      have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {b0, b1} := by
        ext b
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        cases hb : b 0
        · left; funext k; rw [Subsingleton.elim k 0, hb]
        · right; funext k; rw [Subsingleton.elim k 0, hb]
      have hne01 : b0 ≠ b1 := fun h => by
        have := congrFun h 0; simp [b0, b1] at this
      have hparity_flip : ∀ a : Fin 1 → Bool,
          (∑ i : Fin w, if flip y i = a then (1 : ZMod 2) else 0) =
            (∑ i : Fin w, if y i = a then (1 : ZMod 2) else 0) + 1 := by
        intro a
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        have hrest : (∑ i ∈ Finset.univ.erase i0, if flip y i = a then (1 : ZMod 2) else 0) =
            ∑ i ∈ Finset.univ.erase i0, if y i = a then (1 : ZMod 2) else 0 :=
          Finset.sum_congr rfl fun i hi => by
            simp [flip, Function.update_of_ne (Finset.mem_erase.mp hi).1]
        rw [hrest]
        have h0 : (if flip y i0 = a then (1 : ZMod 2) else 0) =
            (if y i0 = a then (1 : ZMod 2) else 0) + 1 := by
          have h11 : (1 : ZMod 2) + 1 = 0 := rfl
          have hiff1 : (y i0 = a) ↔ (y i0 0 = a 0) :=
            ⟨fun h => congrFun h 0, fun h => funext fun k => by rw [Subsingleton.elim k 0, h]⟩
          have hiff2 : (flip y i0 = a) ↔ ((!y i0 0) = a 0) := by
            constructor
            · intro h; simpa [flip] using congrFun h 0
            · intro h; funext k; rw [Subsingleton.elim k 0]; simpa [flip] using h
          by_cases hya : y i0 0 = a 0
          · have hny : (!y i0 0) ≠ a 0 := by cases h1 : y i0 0 <;> cases h2 : a 0 <;> simp_all
            simp [hiff1.mpr hya, mt hiff2.mp hny, h11]
          · have hny : (!y i0 0) = a 0 := by cases h1 : y i0 0 <;> cases h2 : a 0 <;> simp_all
            simp [mt hiff1.mp hya, hiff2.mpr hny]
        rw [h0]; ring
      have hcard_eq : ∀ z : Fin w → Fin 1 → Bool,
          oddBinCount z =
            (if (∑ i : Fin w, if z i = b0 then (1 : ZMod 2) else 0) ≠ 0 then 1 else 0) +
            (if (∑ i : Fin w, if z i = b1 then (1 : ZMod 2) else 0) ≠ 0 then 1 else 0) := by
        intro z
        rw [oddBinCount_eq, Finset.card_filter, huniv, Finset.sum_pair hne01]
      rw [hcard_eq y, hcard_eq (flip y), hparity_flip b0, hparity_flip b1]
      have hz2 : ∀ z : ZMod 2,
          (if z ≠ 0 then (1 : ℕ) else 0) + (if z + 1 ≠ 0 then 1 else 0) = 1 := by
        intro z
        fin_cases z
        · change (if (0 : ZMod 2) ≠ 0 then 1 else 0) + (if (0 : ZMod 2) + 1 ≠ 0 then 1 else 0) = 1
          simp
        · have h11 : (1 : ZMod 2) + 1 = 0 := rfl
          change (if (1 : ZMod 2) ≠ 0 then 1 else 0) + (if (1 : ZMod 2) + 1 ≠ 0 then 1 else 0) = 1
          simp [h11]
      have hb0 := hz2 (∑ i : Fin w, if y i = b0 then (1 : ZMod 2) else 0)
      have hb1 := hz2 (∑ i : Fin w, if y i = b1 then (1 : ZMod 2) else 0)
      omega
    have hsum1 : ∑ y : Fin w → Fin 1 → Bool,
        (PMF.uniformOfFintype (Fin w → Fin 1 → Bool) y).toReal = 1 := by
      have hne : ∀ y ∈ (Finset.univ : Finset (Fin w → Fin 1 → Bool)),
          PMF.uniformOfFintype (Fin w → Fin 1 → Bool) y ≠ ⊤ := fun y _ => PMF.apply_ne_top _ y
      rw [← ENNReal.toReal_sum hne, ← tsum_fintype (L := SummationFilter.unconditional _),
        PMF.tsum_coe, ENNReal.toReal_one]
    let E := ∑ y : Fin w → Fin 1 → Bool,
      (PMF.uniformOfFintype (Fin w → Fin 1 → Bool) y).toReal * (1 - (oddBinCount y : ℝ) / 2)
    have hEflip : E = ∑ y : Fin w → Fin 1 → Bool,
        (PMF.uniformOfFintype (Fin w → Fin 1 → Bool) y).toReal *
          (1 - (oddBinCount (flip y) : ℝ) / 2) := by
      exact (Fintype.sum_equiv flip
        (fun y => (PMF.uniformOfFintype (Fin w → Fin 1 → Bool) y).toReal *
          (1 - (oddBinCount (flip y) : ℝ) / 2))
        (fun y => (PMF.uniformOfFintype (Fin w → Fin 1 → Bool) y).toReal *
          (1 - (oddBinCount y : ℝ) / 2))
        (fun y => by simp [PMF.uniformOfFintype_apply])).symm
    have h2E : E + E = 1 := by
      conv_rhs => rw [← hsum1]
      conv_lhs => arg 2; rw [hEflip]
      change (∑ y : Fin w → Fin 1 → Bool,
        (PMF.uniformOfFintype (Fin w → Fin 1 → Bool) y).toReal *
          (1 - (oddBinCount y : ℝ) / 2)) + _ = _
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have h2 : (oddBinCount y : ℝ) + (oddBinCount (flip y) : ℝ) = 2 := by
        exact_mod_cast hflip_sum y
      rw [← mul_add]
      have h1 : (1 - (oddBinCount y : ℝ) / 2) + (1 - (oddBinCount (flip y) : ℝ) / 2) = 1 := by
        linarith
      rw [h1, mul_one]
    linarith
  have hneEmb : Nonempty (Fin s × Fin 1 ↪ Fin s) :=
    ⟨finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hpm)⟩
  have hEmb_pos : (0 : ℝ) < (Fintype.card (Fin s × Fin 1 ↪ Fin s) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin s × Fin 1 ↪ Fin s)
  have hsubset_exact : ∀ S : Finset (Fin t), S.Nonempty →
      (∑ xs : Fin t → Fin s → Bool,
        (PMF.uniformOfFintype (Fin t → Fin s → Bool) xs).toReal *
          ∑ L : ParallelControlLayer s s 1,
            if ∀ j : Fin s,
              (∑ i ∈ S, if (L.cond j).matches (xs i) then (1 : ZMod 2) else 0) = 0 then
              (parallelLayerPMF hpm L).toReal
            else 0) =
        ((2 : ℝ) ^ s)⁻¹ := by
    intro S hSne
    have hw1 : 1 ≤ S.card := Finset.card_pos.mpr hSne
    simp_rw [single_parallel_layer_parity_zero_prob hpm _ S]
    simp_rw [← mul_assoc, mul_comm _ (((Fintype.card (Fin s × Fin 1 ↪ Fin s) : ℝ))⁻¹),
      mul_assoc, ← Finset.mul_sum]
    have hper_pi : ∀ π : Fin s × Fin 1 ↪ Fin s,
        (∑ xs : Fin t → Fin s → Bool,
          (PMF.uniformOfFintype (Fin t → Fin s → Bool) xs).toReal *
            ∏ j : Fin s, (1 - (oddBinCount (fun r : Fin S.card => fun k : Fin 1 =>
              xs ((S.equivFin.symm r).1) (π (j, k))) : ℝ) / (2 : ℝ) ^ 1)) =
          ((2 : ℝ) ^ s)⁻¹ := by
      intro π
      have hfac := expect_prod_block_eq_pow π S (fun y => 1 - (oddBinCount y : ℝ) / (2 : ℝ) ^ 1)
      rw [hfac]
      simp only [pow_one, hmean_half hw1, one_div, inv_pow]
    calc
      ((Fintype.card (Fin s × Fin 1 ↪ Fin s) : ℝ))⁻¹ *
          ∑ xs : Fin t → Fin s → Bool,
            (PMF.uniformOfFintype (Fin t → Fin s → Bool) xs).toReal *
              ∑ π : Fin s × Fin 1 ↪ Fin s,
                ∏ j : Fin s, (1 - (oddBinCount (fun r : Fin S.card => fun k : Fin 1 =>
                  xs ((S.equivFin.symm r).1) (π (j, k))) : ℝ) / (2 : ℝ) ^ 1)
        = ((Fintype.card (Fin s × Fin 1 ↪ Fin s) : ℝ))⁻¹ *
            ∑ π : Fin s × Fin 1 ↪ Fin s,
              ∑ xs : Fin t → Fin s → Bool,
                (PMF.uniformOfFintype (Fin t → Fin s → Bool) xs).toReal *
                  ∏ j : Fin s, (1 - (oddBinCount (fun r : Fin S.card => fun k : Fin 1 =>
                    xs ((S.equivFin.symm r).1) (π (j, k))) : ℝ) / (2 : ℝ) ^ 1) := by
          congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      _ = ((Fintype.card (Fin s × Fin 1 ↪ Fin s) : ℝ))⁻¹ *
            ∑ _π : Fin s × Fin 1 ↪ Fin s, ((2 : ℝ) ^ s)⁻¹ := by
          congr 1; exact Finset.sum_congr rfl fun π _ => hper_pi π
      _ = ((2 : ℝ) ^ s)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hEmb_pos.ne']
  have hL1 : ∀ (xs : Fin t → Fin s → Bool) (Ls : Fin 1 → ParallelControlLayer s s 1),
      (if (parallelActivationMatrix xs Ls).rank ≠ t then (1 : ℝ) else 0) ≤
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin t))).filter Finset.Nonempty,
          if ∀ j : Fin s,
            (∑ i ∈ S, if ((Ls 0).cond j).matches (xs i) then (1 : ZMod 2) else 0) = 0 then
            (1 : ℝ) else 0 := by
    intro xs Ls
    refine (parallel_rank_union_bound xs Ls).trans (Finset.sum_le_sum fun S _ => ?_)
    have hiff : (∀ r : Fin 1, ∀ j : Fin s,
        (∑ i ∈ S, if ((Ls r).cond j).matches (xs i) then (1 : ZMod 2) else 0) = 0) ↔
        (∀ j : Fin s, (∑ i ∈ S, if ((Ls 0).cond j).matches (xs i) then (1 : ZMod 2) else 0) = 0) :=
      ⟨fun h j => h 0 j, fun h r j => by rw [Subsingleton.elim r 0]; exact h j⟩
    simp only [hiff, le_refl]
  let e1 : (Fin 1 → ParallelControlLayer s s 1) ≃ ParallelControlLayer s s 1 :=
    Equiv.funUnique (Fin 1) (ParallelControlLayer s s 1)
  have hstep : prmcRankFailProbIID s s 1 t 1 hpm ≤
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin t))).filter Finset.Nonempty, ((2 : ℝ) ^ s)⁻¹ := by
    rw [prmcRankFailProbIID_eq_sum]
    calc
      (∑ xs : Fin t → Fin s → Bool,
          (PMF.uniformOfFintype (Fin t → Fin s → Bool) xs).toReal *
            ∑ Ls : Fin 1 → ParallelControlLayer s s 1,
              if (parallelActivationMatrix xs Ls).rank ≠ t then
                (prmcLayersPMF hpm 1 Ls).toReal else 0)
        ≤ ∑ xs : Fin t → Fin s → Bool,
            (PMF.uniformOfFintype (Fin t → Fin s → Bool) xs).toReal *
              ∑ Ls : Fin 1 → ParallelControlLayer s s 1,
                (prmcLayersPMF hpm 1 Ls).toReal *
                  ∑ S ∈ (Finset.univ : Finset (Finset (Fin t))).filter Finset.Nonempty,
                    if ∀ j : Fin s,
                      (∑ i ∈ S, if ((Ls 0).cond j).matches (xs i) then (1 : ZMod 2) else 0) = 0
                    then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun xs _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          refine Finset.sum_le_sum fun Ls _ => ?_
          have h1 := mul_le_mul_of_nonneg_left (hL1 xs Ls)
            (ENNReal.toReal_nonneg (a := prmcLayersPMF hpm 1 Ls))
          by_cases h : (parallelActivationMatrix xs Ls).rank ≠ t <;> simpa [h] using h1
      _ = ∑ S ∈ (Finset.univ : Finset (Finset (Fin t))).filter Finset.Nonempty,
            ∑ xs : Fin t → Fin s → Bool,
              (PMF.uniformOfFintype (Fin t → Fin s → Bool) xs).toReal *
                ∑ L : ParallelControlLayer s s 1,
                  if ∀ j : Fin s,
                    (∑ i ∈ S, if (L.cond j).matches (xs i) then (1 : ZMod 2) else 0) = 0 then
                    (parallelLayerPMF hpm L).toReal
                  else 0 := by
          have hinner : ∀ xs : Fin t → Fin s → Bool,
              (∑ Ls : Fin 1 → ParallelControlLayer s s 1,
                (prmcLayersPMF hpm 1 Ls).toReal *
                  ∑ S ∈ (Finset.univ : Finset (Finset (Fin t))).filter Finset.Nonempty,
                    if ∀ j : Fin s,
                      (∑ i ∈ S, if ((Ls 0).cond j).matches (xs i) then (1 : ZMod 2) else 0) = 0
                    then (1 : ℝ) else 0) =
              ∑ S ∈ (Finset.univ : Finset (Finset (Fin t))).filter Finset.Nonempty,
                ∑ L : ParallelControlLayer s s 1,
                  if ∀ j : Fin s,
                    (∑ i ∈ S, if (L.cond j).matches (xs i) then (1 : ZMod 2) else 0) = 0 then
                    (parallelLayerPMF hpm L).toReal
                  else 0 := by
            intro xs
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [← Fintype.sum_equiv e1.symm _ _ (fun _ => rfl)]
            refine Finset.sum_congr rfl fun L _ => ?_
            have hpmf1 : (prmcLayersPMF hpm 1 (e1.symm L)).toReal =
                (parallelLayerPMF hpm L).toReal := by
              simp [prmcLayersPMF_apply, e1]
            have h0 : e1.symm L 0 = L := rfl
            rw [hpmf1, h0]
            split_ifs <;> simp
          simp_rw [hinner, Finset.mul_sum]
          rw [Finset.sum_comm]
      _ = ∑ S ∈ (Finset.univ : Finset (Finset (Fin t))).filter Finset.Nonempty,
            ((2 : ℝ) ^ s)⁻¹ :=
          Finset.sum_congr rfl fun S hS => hsubset_exact S (Finset.mem_filter.mp hS).2
  have hcard_le : (((Finset.univ : Finset (Finset (Fin t))).filter Finset.Nonempty).card : ℝ) ≤
      (2 : ℝ) ^ t := by
    have hle : ((Finset.univ : Finset (Finset (Fin t))).filter Finset.Nonempty).card ≤ 2 ^ t := by
      calc
        ((Finset.univ : Finset (Finset (Fin t))).filter Finset.Nonempty).card
          ≤ (Finset.univ : Finset (Finset (Fin t))).card := Finset.card_filter_le _ _
        _ = 2 ^ t := by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    exact_mod_cast hle
  calc
    prmcRankFailProbIID s s 1 t 1 hpm
      ≤ ∑ _S ∈ (Finset.univ : Finset (Finset (Fin t))).filter Finset.Nonempty, ((2 : ℝ) ^ s)⁻¹ :=
        hstep
    _ = (((Finset.univ : Finset (Finset (Fin t))).filter Finset.Nonempty).card : ℝ) *
          ((2 : ℝ) ^ s)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ t * ((2 : ℝ) ^ s)⁻¹ := mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = (2 : ℝ) ^ t / (2 : ℝ) ^ s := by rw [div_eq_mul_inv]

/-- **Asymptotic `Negligible` Depth-1 Pauli-Z Rank Failure (`m = 1, p = n, L = 1`)** (Theorem 5):
holds whenever `n - t n = ω(log n)`. -/
theorem negligible_prmc_pauliZ_rank_failure {t : ℕ → ℕ}
    (hgap : SuperLog (fun n => n - t n)) :
    Cslib.Crypto.Negligible (fun n =>
      Real.toNNReal (prmcRankFailProbDistinct n n 1 (t n) 1 (by omega))) := by
  have hneg_pow := negligible_two_pow_neg_of_superLog hgap
  have hneg2 : Cslib.Crypto.Negligible (fun n => (2 : ℝ≥0) * ((2 : ℝ≥0) ^ (n - t n))⁻¹) := by
    have hpoly : Cslib.PolynomiallyBounded (fun _ => 2) := by
      rw [Cslib.polynomiallyBounded_iff_le]; exact ⟨2, 0, fun _ => by simp⟩
    exact hneg_pow.polynomiallyBounded_mul hpoly
  refine negligible_toNNReal_of_eventually_le hneg2 ?_
  filter_upwards [hgap.tendsto_atTop.eventually_ge_atTop 1, eventually_ge_atTop 16] with
    n hgapn hn16
  have htn_le : t n ≤ n := by omega
  have ht_inj : 2 * (t n) ^ 2 ≤ 2 ^ n := by
    have hind : ∀ k, 16 ≤ k → 2 * k ^ 2 ≤ 2 ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ j ih =>
        by_cases hj : j = 15
        · subst hj; norm_num
        · have hih := ih (by omega)
          rw [pow_succ' 2 j]; nlinarith
    have h2 : 2 * n ^ 2 ≤ 2 ^ n := hind n hn16
    nlinarith
  have hdiv : (2 : ℝ) ^ (t n) / (2 : ℝ) ^ n = ((2 : ℝ) ^ (n - t n))⁻¹ := by
    have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (t n) * (2 : ℝ) ^ (n - t n) := by
      rw [← pow_add, Nat.add_sub_of_le htn_le]
    rw [hpow]
    have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (t n) := by positivity
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (n - t n) := by positivity
    field_simp [hpos1.ne', hpos2.ne']
  have hbound : prmcRankFailProbDistinct n n 1 (t n) 1 (by omega) ≤
      2 * ((2 : ℝ) ^ (n - t n))⁻¹ := by
    calc
      prmcRankFailProbDistinct n n 1 (t n) 1 (by omega)
        ≤ 2 * prmcRankFailProbIID n n 1 (t n) 1 (by omega) :=
          prmcRankFailProbDistinct_le_two_mul_iid (by omega) ht_inj
      _ ≤ 2 * ((2 : ℝ) ^ (t n) / (2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left prmc_rank_fail_prob_iid_pauliZ_le (by norm_num)
      _ = 2 * ((2 : ℝ) ^ (n - t n))⁻¹ := by rw [hdiv]
  push_cast
  exact hbound

/-! ### Algorithm 5 (`\label{alg:depth_opt_sign}`, `main.tex:354-377`) -/

/-- Single depth-1 parallel layer of up to `p` disjoint signed `m`-MCZ gates for **Algorithm 5**. -/
noncomputable def depthOptSignLayer {n p m : ℕ} (L : ParallelControlLayer n p m)
    (T : Fin p → Bool) : DisjointLayer n where
  gates := (List.finRange p).filterMap fun j => if T j then some (placedMCZ (L.cond j)) else none
  pairwise_disjoint := by
    have hfm : ∀ (f : Fin p → Option (Cslib.Quantum.PlacedGate n)) (l : List (Fin p)),
        (∀ a₁ a₂, a₁ ≠ a₂ → ∀ b₁ b₂, f a₁ = some b₁ → f a₂ = some b₂ →
          Disjoint (placedGateWires b₁) (placedGateWires b₂)) →
        l.Pairwise (· ≠ ·) →
        (l.filterMap f).Pairwise fun g₁ g₂ =>
          Disjoint (placedGateWires g₁) (placedGateWires g₂) := by
      intro f l hRS hP
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.pairwise_cons] at hP
        rw [List.filterMap_cons]
        cases hfa : f a with
        | none => exact ih hP.2
        | some b =>
          rw [List.pairwise_cons]
          refine ⟨fun b' hb' => ?_, ih hP.2⟩
          rcases List.mem_filterMap.mp hb' with ⟨a', ha', hfa'⟩
          exact hRS a a' (hP.1 a' ha') b b' hfa hfa'
    refine hfm _ (List.finRange p) (fun j₁ j₂ hj g₁ g₂ hg₁ hg₂ => ?_) (List.nodup_finRange p)
    split_ifs at hg₁ with hT₁
    injection hg₁ with hg₁'
    split_ifs at hg₂ with hT₂
    injection hg₂ with hg₂'
    rw [← hg₁', ← hg₂', Finset.disjoint_left]
    intro q hq₁ hq₂
    rw [mem_placedGateWires_placedMCZ] at hq₁ hq₂
    rcases hq₁ with ⟨i₁, hi₁⟩
    rcases hq₂ with ⟨i₂, hi₂⟩
    rw [ParallelControlLayer.cond_wires] at hi₁ hi₂
    have hprod := L.wires.injective (hi₁.trans hi₂.symm)
    exact hj (Prod.mk.inj hprod).1

/-- **Algorithm 5 (`\label{alg:depth_opt_sign}`, `main.tex:354-377`)** as a `LayeredCircuit n` of
exact depth `L`. -/
noncomputable def depthOptSignCircuit {n p m L : ℕ} (Ls : Fin L → ParallelControlLayer n p m)
    (Ts : Fin L → Fin p → Bool) : LayeredCircuit n :=
  (List.finRange L).map fun r => depthOptSignLayer (Ls r) (Ts r)

/-- Exact Boolean phase function induced by **Algorithm 5** on computational basis state `|x⟩`. -/
def depthOptSignPhase {n p m L : ℕ} (Ls : Fin L → ParallelControlLayer n p m)
    (Ts : Fin L → Fin p → Bool) (x : Fin n → Bool) : Bool :=
  zmod2ToBool (∑ q : Fin L × Fin p, boolToZMod2 (((Ls q.1).cond q.2).matches x && Ts q.1 q.2))

theorem depthOptSignCircuit_depth {n p m L : ℕ} (Ls : Fin L → ParallelControlLayer n p m)
    (Ts : Fin L → Fin p → Bool) :
    (depthOptSignCircuit Ls Ts).depth = L := by
  rw [LayeredCircuit.depth_eq_length, depthOptSignCircuit]
  simp

theorem depthOptSignCircuit_ccxDepth_le {n p m L : ℕ} (Ls : Fin L → ParallelControlLayer n p m)
    (Ts : Fin L → Fin p → Bool) :
    (depthOptSignCircuit Ls Ts).ccxDepth ≤ L * max 1 (m - 2) := by
  have hlayer : ∀ r : Fin L,
      (((depthOptSignLayer (Ls r) (Ts r)).gates.map
        fun g => max 1 (g.arity - 2)).foldr max 0) ≤ max 1 (m - 2) := by
    intro r
    have hfold : ∀ l : List (Cslib.Quantum.PlacedGate n),
        (∀ g ∈ l, max 1 (g.arity - 2) ≤ max 1 (m - 2)) →
        (l.map fun g => max 1 (g.arity - 2)).foldr max 0 ≤ max 1 (m - 2) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons g l ih =>
        intro hall
        simp only [List.map_cons, List.foldr_cons]
        exact max_le (hall g (by simp)) (ih fun g' hg' => hall g' (List.mem_cons_of_mem _ hg'))
    refine hfold _ fun g hg => ?_
    simp only [depthOptSignLayer, List.mem_filterMap] at hg
    rcases hg with ⟨j, _, hj⟩
    split_ifs at hj
    injection hj with hgj
    rw [← hgj, placedMCZ_arity]
  rw [LayeredCircuit.ccxDepth_eq_sum, depthOptSignCircuit, List.map_map]
  calc
    ((List.finRange L).map fun r =>
        ((depthOptSignLayer (Ls r) (Ts r)).gates.map
          fun g => max 1 (g.arity - 2)).foldr max 0).sum
      ≤ ((List.finRange L).map fun _ => max 1 (m - 2)).sum :=
        List.sum_le_sum fun r _ => hlayer r
    _ = L * max 1 (m - 2) := by simp [List.sum_replicate]

private theorem eval_placedMCZ_list_ket {n m : ℕ} (cs : List (ControlCond n m)) (x : Fin n → Bool) :
    Cslib.Quantum.Circuit.eval (cs.map placedMCZ) (Cslib.Quantum.ket x) =
      boolSign (zmod2ToBool (cs.map fun c => boolToZMod2 (c.matches x)).sum) •
        Cslib.Quantum.ket x := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons, Cslib.Quantum.Circuit.eval_cons, placedMCZ_eval_ket, map_smul, ih,
      smul_smul, List.map_cons, List.sum_cons, zmod2ToBool_add, boolSign_xor,
      zmod2ToBool_boolToZMod2, mul_comm]

/-- Exact diagonal unitary action of **Algorithm 5** on every computational basis state `|x⟩`. -/
theorem depthOptSignCircuit_eval_ket {n p m L : ℕ} (Ls : Fin L → ParallelControlLayer n p m)
    (Ts : Fin L → Fin p → Bool) (x : Fin n → Bool) :
    (depthOptSignCircuit Ls Ts).toCircuit.eval (Cslib.Quantum.ket x) =
      boolSign (depthOptSignPhase Ls Ts x) • Cslib.Quantum.ket x := by
  let roundConds : Fin L → List (ControlCond n m) := fun r =>
    (List.finRange p).filterMap fun j => if Ts r j then some ((Ls r).cond j) else none
  have hflat : (depthOptSignCircuit Ls Ts).toCircuit =
      ((List.finRange L).flatMap roundConds).map placedMCZ := by
    rw [LayeredCircuit.toCircuit_eq_flatMap, depthOptSignCircuit, List.flatMap_map,
      List.map_flatMap]
    refine congrArg (fun f => (List.finRange L).flatMap f) (funext fun r => ?_)
    change (List.finRange p).filterMap (fun j => if Ts r j then some (placedMCZ ((Ls r).cond j))
      else none) = (roundConds r).map placedMCZ
    dsimp only [roundConds]
    rw [List.map_filterMap]
    refine congrArg (fun f => (List.finRange p).filterMap f) (funext fun j => ?_)
    by_cases h : Ts r j <;> simp [h]
  rw [hflat, eval_placedMCZ_list_ket]
  congr 2
  rw [depthOptSignPhase]
  congr 1
  have hsum_fm : ∀ (l : List (Fin L)) (f : Fin L → List (ZMod 2)),
      (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := fun l f => by
    induction l with
    | nil => simp
    | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]
  have hround : ∀ (r : Fin L) (l : List (Fin p)),
      ((l.filterMap fun j => if Ts r j then some ((Ls r).cond j) else none).map
        fun c => boolToZMod2 (c.matches x)).sum =
      (l.map fun j => boolToZMod2 (((Ls r).cond j).matches x && Ts r j)).sum := by
    intro r l
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.filterMap_cons, List.map_cons, List.sum_cons]
      cases Ts r j <;> simp [ih]
  rw [List.map_flatMap, hsum_fm, Fintype.sum_prod_type]
  trans (∑ r : Fin L, (roundConds r |>.map fun c => boolToZMod2 (c.matches x)).sum)
  · exact (Fin.sum_univ_def _).symm
  · refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [roundConds]
    rw [hround r (List.finRange p)]
    exact (Fin.sum_univ_def _).symm

/-- Exact unitary action of **Algorithm 5** on any `subsetPhaseState S f`. -/
theorem depthOptSignCircuit_eval_subsetPhaseState {n p m L : ℕ}
    (Ls : Fin L → ParallelControlLayer n p m) (Ts : Fin L → Fin p → Bool)
    (S : Finset (Fin n → Bool)) (f : (Fin n → Bool) → Bool) :
    (depthOptSignCircuit Ls Ts).toCircuit.eval (subsetPhaseState S f) =
      subsetPhaseState S (fun x => f x ^^ depthOptSignPhase Ls Ts x) :=
  circuit_eval_subsetPhaseState_of_phase _ (depthOptSignPhase Ls Ts)
    (depthOptSignCircuit_eval_ket Ls Ts) S f

/-- Parameter distribution of **Algorithm 5** (`L` i.i.d. calls to `pRMC` with independent uniform
target activation masks `Ts : Fin L → Fin p → Bool`). -/
noncomputable def depthOptSignParamsPMF {n p m : ℕ} (L : ℕ) (hpm : p * m ≤ n) :
    PMF ((Fin L → ParallelControlLayer n p m) × (Fin L → Fin p → Bool)) :=
  (prmcLayersPMF hpm L).bind fun Ls =>
    (PMF.uniformOfFintype (Fin L → Fin p → Bool)).map fun Ts => (Ls, Ts)

/-- Joint `t`-copy `(basis strings, signs)` output distribution of **Algorithm 5** acting on `t`
uniform distinct copies of `{0,1}^n` with initial phase `f₀`. -/
noncomputable def depthOptSignTCopyPMF {n p m t : ℕ} (L : ℕ) (hpm : p * m ≤ n) (htn : t ≤ 2 ^ n)
    (f₀ : (Fin n → Bool) → Bool) : PMF ((Fin t → Fin n → Bool) × (Fin t → Bool)) :=
  (uniformDistinctTCopyPMF htn).bind fun xs =>
    (depthOptSignParamsPMF L hpm).map fun q =>
      (xs, fun i => f₀ (xs i) ^^ depthOptSignPhase q.1 q.2 (xs i))

theorem depthOptSignTCopyPMF_eq {n p m t : ℕ} (L : ℕ) (hpm : p * m ≤ n) (htn : t ≤ 2 ^ n)
    (f₀ : (Fin n → Bool) → Bool) :
    depthOptSignTCopyPMF L hpm htn f₀ =
      (uniformDistinctTCopyPMF htn).bind fun xs =>
        (depthOptSignParamsPMF L hpm).map fun q =>
          (xs, fun i => f₀ (xs i) ^^ depthOptSignPhase q.1 q.2 (xs i)) := by rfl

/-- Full-rank activation matrix implies exact uniform output signs on the `t` copies. -/
theorem depthOptSign_eq_uniform_of_full_rank {n p m t L : ℕ}
    (xs : Fin t → Fin n → Bool) (Ls : Fin L → ParallelControlLayer n p m)
    (f₀ : (Fin n → Bool) → Bool) (hrank : (parallelActivationMatrix xs Ls).rank = t) :
    (PMF.uniformOfFintype (Fin L → Fin p → Bool)).map
      (fun Ts i => f₀ (xs i) ^^ depthOptSignPhase Ls Ts (xs i)) =
      PMF.uniformOfFintype (Fin t → Bool) := by
  let Xflat : Matrix (Fin t) (Fin (L * p)) (ZMod 2) :=
    (parallelActivationMatrix xs Ls).submatrix id finProdFinEquiv.symm
  have hflat_rank : Xflat.rank = t := by
    rw [rank_submatrix_col_equiv, hrank]
  let eIn : (Fin L → Fin p → Bool) ≃ (Fin (L * p) → ZMod 2) :=
    { toFun := fun Ts k => boolToZMod2 (Ts (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
      invFun := fun v r j => zmod2ToBool (v (finProdFinEquiv (r, j)))
      left_inv := fun Ts => by funext r j; simp
      right_inv := fun v => by
        funext k
        simp only [boolToZMod2_zmod2ToBool]
        exact congrArg v (finProdFinEquiv.apply_symm_apply k) }
  let eOut : (Fin t → ZMod 2) ≃ (Fin t → Bool) :=
    { toFun := fun v i => zmod2ToBool (v i)
      invFun := fun b i => boolToZMod2 (b i)
      left_inv := fun v => by funext i; simp
      right_inv := fun b => by funext i; simp }
  let aff : (Fin (L * p) → ZMod 2) → (Fin t → ZMod 2) :=
    fun v => (fun i => boolToZMod2 (f₀ (xs i))) + Xflat.mulVec v
  have hcomp : (fun Ts i => f₀ (xs i) ^^ depthOptSignPhase Ls Ts (xs i)) = eOut ∘ (aff ∘ eIn) := by
    funext Ts i
    simp only [Function.comp_apply, eOut, aff, eIn, Xflat, Equiv.coe_fn_mk, Pi.add_apply,
      Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, parallelActivationMatrix_apply,
      zmod2ToBool_add, zmod2ToBool_boolToZMod2, depthOptSignPhase]
    congr 2
    refine Fintype.sum_equiv finProdFinEquiv _ _ fun q => ?_
    simp only [Equiv.symm_apply_apply]
    cases ((Ls q.1).cond q.2).matches (xs i) <;> cases Ts q.1 q.2 <;> simp
  have haff : (PMF.uniformOfFintype (Fin (L * p) → ZMod 2)).map aff =
      PMF.uniformOfFintype (Fin t → ZMod 2) :=
    uniform_mulVec_of_rank_eq hflat_rank (fun i => boolToZMod2 (f₀ (xs i)))
  rw [hcomp, ← PMF.map_comp, ← PMF.map_comp,
    Cslib.Probability.PMF.uniformOfFintype_map_equiv eIn, haff,
    Cslib.Probability.PMF.uniformOfFintype_map_equiv eOut]

/-- **General Sign Coupling**: for any input `t`-copy distribution `μ_in`, applying Algorithm 5
is `CloseTo` attaching fresh uniform signs within the expected rank-failure probability. -/
theorem depthOptSign_closeTo_uniform_signs {n p m t : ℕ} (L : ℕ) (hpm : p * m ≤ n)
    (μ_in : PMF (Fin t → Fin n → Bool)) (f₀ : (Fin n → Bool) → Bool) :
    CloseTo
      (μ_in.bind fun xs => (depthOptSignParamsPMF L hpm).map fun q =>
        (xs, fun i => f₀ (xs i) ^^ depthOptSignPhase q.1 q.2 (xs i)))
      (μ_in.bind fun xs => (PMF.uniformOfFintype (Fin t → Bool)).map fun bs => (xs, bs))
      ((μ_in.bind fun xs => (prmcLayersPMF hpm L).map fun Ls => (xs, Ls)).toOuterMeasure
        { q | (parallelActivationMatrix q.1 q.2).rank ≠ t }) := by
  let μ_pair := μ_in.bind fun xs => (prmcLayersPMF hpm L).map fun Ls => (xs, Ls)
  have hLHS : (μ_in.bind fun xs => (depthOptSignParamsPMF L hpm).map fun q =>
      (xs, fun i => f₀ (xs i) ^^ depthOptSignPhase q.1 q.2 (xs i))) =
      μ_pair.bind fun q =>
        (PMF.uniformOfFintype (Fin L → Fin p → Bool)).map fun Ts =>
          (q.1, fun i => f₀ (q.1 i) ^^ depthOptSignPhase q.2 Ts (q.1 i)) := by
    simp only [μ_pair, depthOptSignParamsPMF, PMF.map_bind, PMF.map_comp, PMF.bind_bind,
      PMF.bind_map, Function.comp_def]
  have hRHS : (μ_in.bind fun xs =>
      (PMF.uniformOfFintype (Fin t → Bool)).map fun bs => (xs, bs)) =
      μ_pair.bind fun q => (PMF.uniformOfFintype (Fin t → Bool)).map fun bs => (q.1, bs) := by
    simp [μ_pair, PMF.bind_bind, Function.comp_def, PMF.bind_const]
  rw [hLHS, hRHS]
  refine (closeTo_bind_of_good_event μ_pair
    (fun q => (parallelActivationMatrix q.1 q.2).rank = t) _ _ fun q hq => ?_).mono (le_refl _)
  have hpair : (fun Ts : Fin L → Fin p → Bool =>
      (q.1, fun i => f₀ (q.1 i) ^^ depthOptSignPhase q.2 Ts (q.1 i))) =
      (fun bs => (q.1, bs)) ∘ (fun Ts i => f₀ (q.1 i) ^^ depthOptSignPhase q.2 Ts (q.1 i)) := rfl
  rw [hpair, ← PMF.map_comp, depthOptSign_eq_uniform_of_full_rank q.1 q.2 f₀ hq]

/-- **Master Finite-Sample Coupling for Algorithm 5** on `t` uniform distinct copies of
`{0,1}^n`. -/
theorem depthOptSignTCopyPMF_closeTo_uniform {n p m t : ℕ} (L : ℕ) (hpm : p * m ≤ n)
    (htn : t ≤ 2 ^ n) (f₀ : (Fin n → Bool) → Bool) :
    CloseTo (depthOptSignTCopyPMF L hpm htn f₀)
      ((uniformDistinctTCopyPMF htn).bind fun xs =>
        (PMF.uniformOfFintype (Fin t → Bool)).map fun bs => (xs, bs))
      (ENNReal.ofReal (prmcRankFailProbDistinct n p m t L hpm)) := by
  let _ : Nonempty (Fin t ↪ (Fin n → Bool)) := nonempty_emb_bitStrings htn
  have hclose := depthOptSign_closeTo_uniform_signs L hpm (uniformDistinctTCopyPMF htn) f₀
  have hfail : ((uniformDistinctTCopyPMF htn).bind fun xs =>
      (prmcLayersPMF hpm L).map fun Ls => (xs, Ls)).toOuterMeasure
        { q | (parallelActivationMatrix q.1 q.2).rank ≠ t } =
      ENNReal.ofReal (prmcRankFailProbDistinct n p m t L hpm) := by
    rw [uniformDistinctTCopyPMF_eq htn, PMF.bind_map, PMF.toOuterMeasure_bind_apply, tsum_fintype,
      prmcRankFailProbDistinct_eq_sum]
    dsimp only [Function.comp_apply]
    have hterm : ∀ xs : Fin t ↪ (Fin n → Bool),
        (PMF.uniformOfFintype (Fin t ↪ (Fin n → Bool)) xs) *
          ((prmcLayersPMF hpm L).map fun Ls => ((xs : Fin t → Fin n → Bool), Ls)).toOuterMeasure
            { q | (parallelActivationMatrix q.1 q.2).rank ≠ t } =
        ENNReal.ofReal (((Fintype.card (Fin t ↪ (Fin n → Bool)) : ℝ))⁻¹ *
          ∑ Ls : Fin L → ParallelControlLayer n p m,
            if (parallelActivationMatrix xs Ls).rank ≠ t then
              (prmcLayersPMF hpm L Ls).toReal else 0) := by
      intro xs
      rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, tsum_fintype,
        PMF.uniformOfFintype_apply, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos),
        ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun Ls _ => by
          split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])]
      congr 1
      refine Finset.sum_congr rfl fun Ls _ => ?_
      simp only [Set.preimage_ofPred_eq]
      by_cases h : (parallelActivationMatrix xs Ls).rank ≠ t
      · simp [Set.indicator, h, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
      · simp [Set.indicator, h]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun xs _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun Ls _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])),
      Finset.mul_sum]
  rwa [hfail] at hclose

/-! ### Sharp Repaired Theorems 5 and 6 (`main.tex:379-393`) -/

/-- **Sharp Repaired Theorem 5 (`\label{thm:low-depth-sign-randomization}`, `main.tex:379-384`)**:
For `t(n)` satisfying `n - t(n) = \omega(\log n)` (repairing the literal `t \le n` boundary
refuted by `thm5_literal_counterexample`), Algorithm 5 with `m = 1, p = n, L = 1`:
1. Has exact depth `1`, CCX depth `\le 1`, and applies a unitary diagonal sign operator to every
   `subsetPhaseState S f`.
2. Thermalizes the signs of `t(n)` uniform distinct random copies of `{0,1}^n` within `Negligible`
   `CloseTo` distance. -/
theorem thm_low_depth_sign_randomization_small_t {t : ℕ → ℕ}
    (hgap : SuperLog (fun n => n - t n)) :
    (∀ n (Ls : Fin 1 → ParallelControlLayer n n 1) (Ts : Fin 1 → Fin n → Bool)
      (S : Finset (Fin n → Bool)) (f : (Fin n → Bool) → Bool),
      (depthOptSignCircuit Ls Ts).depth = 1 ∧
      (depthOptSignCircuit Ls Ts).ccxDepth ≤ 1 ∧
      (depthOptSignCircuit Ls Ts).toCircuit.eval (subsetPhaseState S f) =
        subsetPhaseState S (fun x => f x ^^ depthOptSignPhase Ls Ts x)) ∧
    ∃ ε : ℕ → ℝ≥0, Cslib.Crypto.Negligible ε ∧
      ∀ᶠ n in atTop, ∃ (htn : t n ≤ 2 ^ n),
        ∀ f₀ : (Fin n → Bool) → Bool,
          CloseTo (depthOptSignTCopyPMF (p := n) (m := 1) 1 (by omega) htn f₀)
            ((uniformDistinctTCopyPMF htn).bind fun xs =>
              (PMF.uniformOfFintype (Fin (t n) → Bool)).map fun bs => (xs, bs)) (ε n) := by
  refine ⟨fun n Ls Ts S f => ⟨depthOptSignCircuit_depth Ls Ts,
    by simpa using depthOptSignCircuit_ccxDepth_le Ls Ts,
    depthOptSignCircuit_eval_subsetPhaseState Ls Ts S f⟩, ?_⟩
  refine ⟨fun n => Real.toNNReal (prmcRankFailProbDistinct n n 1 (t n) 1 (by omega)),
    negligible_prmc_pauliZ_rank_failure hgap, ?_⟩
  filter_upwards [hgap.tendsto_atTop.eventually_ge_atTop 1] with n hgn
  have htn : t n ≤ 2 ^ n := (by omega : t n ≤ n).trans (Nat.lt_two_pow_self (n := n)).le
  refine ⟨htn, fun f₀ => ?_⟩
  have hclose := depthOptSignTCopyPMF_closeTo_uniform (p := n) (m := 1) 1 (by omega) htn f₀
  have hnn : 0 ≤ prmcRankFailProbDistinct n n 1 (t n) 1 (by omega) := by
    rw [prmcRankFailProbDistinct_eq_sum]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
  rwa [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hnn]

/-- Ceiling layer count `L(n, p, α, t) = (α * t + p - 1) / p = ⌈α * t / p⌉` for Algorithm 5. -/
def signLayerCount (p α t : ℕ) : ℕ :=
  (α * t + p - 1) / p

theorem mul_signLayerCount_ge {p α t : ℕ} (hp : 0 < p) :
    α * t ≤ p * signLayerCount p α t := by
  rw [signLayerCount]
  have hdiv := Nat.div_add_mod (α * t + p - 1) p
  have hmod := Nat.mod_lt (α * t + p - 1) hp
  omega

/-- **Sharp Repaired Theorem 6 (Exact Algorithm 5, `m = \lceil \log_2 t \rceil`)**:
For every `2 \le t(n) = \mathrm{poly}(n)` and `\alpha(n) = \omega(\log n)`, Algorithm 5 with
`m(n) = \lceil \log_2 t(n) \rceil`, `p(n) = \lfloor n / m(n) \rfloor`, and
`L(n) = \lceil \alpha(n) t(n) / p(n) \rceil` has exact depth `L(n)`, CCX depth
`\le L(n) \max(1, m(n) - 2)`, exact unitary phase action on `subsetPhaseState`, and `Negligible`
`CloseTo` distance to uniform signs on `t(n)` uniform distinct copies of `{0,1}^n`. -/
theorem thm_low_depth_sign_randomization_large_t {t α : ℕ → ℕ}
    (ht : Cslib.PolynomiallyBounded t) (ht2 : ∀ᶠ n in atTop, 2 ≤ t n) (hα : SuperLog α) :
    (∀ n (Ls : Fin (signLayerCount (n / Nat.clog 2 (t n)) (α n) (t n)) →
        ParallelControlLayer n (n / Nat.clog 2 (t n)) (Nat.clog 2 (t n)))
      (Ts : Fin (signLayerCount (n / Nat.clog 2 (t n)) (α n) (t n)) →
        Fin (n / Nat.clog 2 (t n)) → Bool)
      (S : Finset (Fin n → Bool)) (f : (Fin n → Bool) → Bool),
      (depthOptSignCircuit Ls Ts).depth = signLayerCount (n / Nat.clog 2 (t n)) (α n) (t n) ∧
      (depthOptSignCircuit Ls Ts).ccxDepth ≤
        signLayerCount (n / Nat.clog 2 (t n)) (α n) (t n) * max 1 (Nat.clog 2 (t n) - 2) ∧
      (depthOptSignCircuit Ls Ts).toCircuit.eval (subsetPhaseState S f) =
        subsetPhaseState S (fun x => f x ^^ depthOptSignPhase Ls Ts x)) ∧
    ∃ ε : ℕ → ℝ≥0, Cslib.Crypto.Negligible ε ∧
      ∀ᶠ n in atTop, ∃ (htn : t n ≤ 2 ^ n),
        ∀ f₀ : (Fin n → Bool) → Bool,
          CloseTo (depthOptSignTCopyPMF (p := n / Nat.clog 2 (t n)) (m := Nat.clog 2 (t n))
              (signLayerCount (n / Nat.clog 2 (t n)) (α n) (t n))
              (Nat.div_mul_le_self n (Nat.clog 2 (t n))) htn f₀)
            ((uniformDistinctTCopyPMF htn).bind fun xs =>
              (PMF.uniformOfFintype (Fin (t n) → Bool)).map fun bs => (xs, bs)) (ε n) := by
  refine ⟨fun n Ls Ts S f => ⟨depthOptSignCircuit_depth Ls Ts,
    depthOptSignCircuit_ccxDepth_le Ls Ts,
    depthOptSignCircuit_eval_subsetPhaseState Ls Ts S f⟩, ?_⟩
  let L : ℕ → ℕ := fun n => signLayerCount (n / Nat.clog 2 (t n)) (α n) (t n)
  rcases eventually_clog_two_le_mul_log ht with ⟨C, hC, hcl⟩
  have hp_pos : ∀ᶠ n in atTop, 0 < n / Nat.clog 2 (t n) := by
    filter_upwards [ht2, SuperLog.id.eventually_mul_log_le (C + 1), hcl, eventually_ge_atTop 4] with
      n htn hns hcln hn4
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have h4 : Real.exp 1 ≤ (n : ℝ) := by
        have := Real.exp_one_lt_d9
        have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
        linarith
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) h4
    have hm_le : Nat.clog 2 (t n) ≤ n := by
      have : (Nat.clog 2 (t n) : ℝ) ≤ (n : ℝ) := by nlinarith
      exact_mod_cast this
    exact Nat.div_pos hm_le (Nat.clog_pos (by norm_num) (by omega))
  have hpL : ∀ᶠ n in atTop, α n * t n ≤ (n / Nat.clog 2 (t n)) * L n := by
    filter_upwards [hp_pos] with n hp
    exact mul_signLayerCount_ge hp
  refine ⟨fun n => Real.toNNReal (prmcRankFailProbDistinct n (n / Nat.clog 2 (t n))
      (Nat.clog 2 (t n)) (t n) (L n) (Nat.div_mul_le_self n (Nat.clog 2 (t n)))),
    negligible_prmc_mcx_rank_failure SuperLog.id hα ht ht2 hpL, ?_⟩
  filter_upwards [eventually_two_mul_sq_le_two_pow SuperLog.id ht] with n htinj
  have htn : t n ≤ 2 ^ n := by nlinarith
  refine ⟨htn, fun f₀ => ?_⟩
  have hclose := depthOptSignTCopyPMF_closeTo_uniform (p := n / Nat.clog 2 (t n))
    (m := Nat.clog 2 (t n)) (L n) (Nat.div_mul_le_self n (Nat.clog 2 (t n))) htn f₀
  have hnn : 0 ≤ prmcRankFailProbDistinct n (n / Nat.clog 2 (t n)) (Nat.clog 2 (t n)) (t n) (L n)
      (Nat.div_mul_le_self n (Nat.clog 2 (t n))) := by
    rw [prmcRankFailProbDistinct_eq_sum]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
  rwa [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hnn]

/-- **Sharp Repaired Theorem 6 (Literal `m = \lceil \log_2 n \rceil` in Exact Algorithm 5)**:
In the actual dependent `pRMC` circuit with literal `m = \lceil \log_2 n \rceil`,
`p = \lfloor n / m \rfloor`, and `L = \lceil \alpha t / p \rceil`, sign thermalization succeeds
with `Negligible` `CloseTo` error for all `n \le t(n) \le n^2 / (400 \lceil \log_2 n \rceil)`. -/
theorem thm_low_depth_sign_randomization_logn {t α : ℕ → ℕ}
    (ht : Cslib.PolynomiallyBounded t) (hα : SuperLog α)
    (hnt : ∀ᶠ n in atTop, n ≤ t n)
    (ht_ub : ∀ᶠ n in atTop, 400 * t n * Nat.clog 2 n ≤ n ^ 2) :
    ∃ ε : ℕ → ℝ≥0, Cslib.Crypto.Negligible ε ∧
      ∀ᶠ n in atTop, ∃ (htn : t n ≤ 2 ^ n),
        ∀ f₀ : (Fin n → Bool) → Bool,
          CloseTo (depthOptSignTCopyPMF (p := n / Nat.clog 2 n) (m := Nat.clog 2 n)
              (signLayerCount (n / Nat.clog 2 n) (α n) (t n))
              (Nat.div_mul_le_self n (Nat.clog 2 n)) htn f₀)
            ((uniformDistinctTCopyPMF htn).bind fun xs =>
              (PMF.uniformOfFintype (Fin (t n) → Bool)).map fun bs => (xs, bs)) (ε n) := by
  let L : ℕ → ℕ := fun n => signLayerCount (n / Nat.clog 2 n) (α n) (t n)
  have hpL : ∀ᶠ n in atTop, α n * t n ≤ (n / Nat.clog 2 n) * L n := by
    filter_upwards [eventually_ge_atTop 4] with n hn4
    have hm_pos : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
    have hm_le : Nat.clog 2 n ≤ n := by
      have hpred : 2 ^ (Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self (b := 2) (by omega)
      have : Nat.clog 2 n - 1 < 2 ^ (Nat.clog 2 n - 1) := Nat.lt_two_pow_self
      omega
    exact mul_signLayerCount_ge (Nat.div_pos hm_le hm_pos)
  refine ⟨fun n => Real.toNNReal (prmcRankFailProbDistinct n (n / Nat.clog 2 n)
      (Nat.clog 2 n) (t n) (L n) (Nat.div_mul_le_self n (Nat.clog 2 n))),
    negligible_prmc_logn_rank_failure hα ht hnt ht_ub hpL, ?_⟩
  filter_upwards [eventually_two_mul_sq_le_two_pow SuperLog.id ht] with n htinj
  have htn : t n ≤ 2 ^ n := by nlinarith
  refine ⟨htn, fun f₀ => ?_⟩
  have hclose := depthOptSignTCopyPMF_closeTo_uniform (p := n / Nat.clog 2 n)
    (m := Nat.clog 2 n) (L n) (Nat.div_mul_le_self n (Nat.clog 2 n)) htn f₀
  have hnn : 0 ≤ prmcRankFailProbDistinct n (n / Nat.clog 2 n) (Nat.clog 2 n) (t n) (L n)
      (Nat.div_mul_le_self n (Nat.clog 2 n)) := by
    rw [prmcRankFailProbDistinct_eq_sum]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
  rwa [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hnn]

/-- **Sharp Repaired Theorem 6 (Paper's i.i.d. Matrix Model via Lemma 1,
Literal `m = \lceil \log_2 n \rceil`)**:
Under the paper's i.i.d. `Bernoulli(2^{-\lceil \log_2 n \rceil})` activation-matrix approximation,
`p = \lfloor n / \lceil \log_2 n \rceil \rfloor`, `L = \lceil \alpha t / p \rceil`, and
`n \le t(n) = \mathrm{poly}(n)`, `\alpha(n) = \omega(\log n)`, the rank-deficiency probability
`1 - \mathrm{fullRankProb}(t(n), p(n) L(n), 2^{-\lceil \log_2 n \rceil})` is `Negligible` by
**Lemma 1** (`lemma1_fullRankProb_ge_exp`). -/
theorem thm_low_depth_sign_randomization_iid_model {t α : ℕ → ℕ}
    (ht : Cslib.PolynomiallyBounded t) (hα : SuperLog α)
    (hnt : ∀ᶠ n in atTop, n ≤ t n) :
    Cslib.Crypto.Negligible (fun n =>
      let m_cols := (n / Nat.clog 2 n) * signLayerCount (n / Nat.clog 2 n) (α n) (t n)
      let p_ent : ℝ≥0 := ((2 : ℝ≥0) ^ max 2 (Nat.clog 2 n))⁻¹
      Real.toNNReal (1 - fullRankProb (t n) m_cols p_ent (by
        have h1 : (1 : ℝ≥0) ≤ (2 : ℝ≥0) ^ max 2 (Nat.clog 2 n) := one_le_pow₀ (by norm_num)
        exact inv_le_one_of_one_le₀ h1))) := by
  let m_cols : ℕ → ℕ := fun n =>
    (n / Nat.clog 2 n) * signLayerCount (n / Nat.clog 2 n) (α n) (t n)
  let p_ent : ℕ → ℝ≥0 := fun n => ((2 : ℝ≥0) ^ max 2 (Nat.clog 2 n))⁻¹
  have hp_pos : ∀ n, 0 < (p_ent n : ℝ) := fun n => by
    simp only [p_ent, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat]; positivity
  have hp_le : ∀ n, (p_ent n : ℝ) ≤ 1 / 4 := fun n => by
    simp only [p_ent, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat, one_div]
    refine inv_anti₀ (by norm_num : (0 : ℝ) < 4) ?_
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ max 2 (Nat.clog 2 n) := pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
  have hp_invPoly : ∃ d : ℕ, ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1)⁻¹ ^ d ≤ (p_ent n : ℝ) := by
    refine ⟨2, ?_⟩
    filter_upwards [eventually_ge_atTop 4] with n hn4
    have hmax : max 2 (Nat.clog 2 n) = Nat.clog 2 n := max_eq_right (two_le_clog_two hn4)
    simp only [p_ent, hmax, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat, inv_pow]
    refine inv_anti₀ (by positivity) ?_
    have h2n : (2 : ℝ) ^ Nat.clog 2 n ≤ 2 * (n : ℝ) := by
      exact_mod_cast (two_pow_clog_two_lt_two_mul hn4).le
    have hn4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    nlinarith
  have hl_ge2 : ∀ᶠ n : ℕ in atTop, 2 ≤ t n := by
    filter_upwards [hnt, eventually_ge_atTop 2] with n h1 h2; omega
  have hpL : ∀ᶠ n in atTop, α n * t n ≤ m_cols n := by
    filter_upwards [eventually_ge_atTop 4] with n hn4
    exact mul_signLayerCount_ge
      (Nat.div_pos (clog_two_le_self hn4) (Nat.clog_pos (by norm_num) (by omega)))
  have hm_gg_l : ∀ᶠ n : ℕ in atTop, 20 * t n ≤ m_cols n := by
    filter_upwards [hα.tendsto_atTop.eventually_ge_atTop 20, hpL] with n hα20 h1
    exact (Nat.mul_le_mul_right (t n) hα20).trans h1
  have hmp : SuperLogReal (fun n => (m_cols n : ℝ) * (p_ent n : ℝ)) := by
    refine (hα.toSuperLogReal.const_mul (by norm_num : (0 : ℝ) < 1 / 2)).mono ?_
    filter_upwards [hnt, hpL, eventually_ge_atTop 4] with n hntn h1 hn4
    have hmax : max 2 (Nat.clog 2 n) = Nat.clog 2 n := max_eq_right (two_le_clog_two hn4)
    simp only [p_ent, hmax, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat]
    have h2n : (2 : ℝ) ^ Nat.clog 2 n ≤ 2 * (n : ℝ) := by
      exact_mod_cast (two_pow_clog_two_lt_two_mul hn4).le
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ Nat.clog 2 n := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ h2pos]
    have hαt : (α n : ℝ) * (t n : ℝ) ≤ (m_cols n : ℝ) := by exact_mod_cast h1
    have hnt_r : (n : ℝ) ≤ (t n : ℝ) := by exact_mod_cast hntn
    have hα_nn : (0 : ℝ) ≤ (α n : ℝ) := Nat.cast_nonneg _
    nlinarith
  exact (lemma1_fullRankProb_ge_exp hp_pos hp_le hp_invPoly hl_ge2 ht hm_gg_l hmp
    (ε := 1 / 2) (by norm_num)).2

end Papers.arxiv_2411_03974

end
