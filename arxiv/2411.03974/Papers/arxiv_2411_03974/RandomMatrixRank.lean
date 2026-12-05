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
public import CslibFrontier.Probability.Product
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2411_03974.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full-Rank Probability of Random Binary Matrices (Lemma 1 of `arXiv:2411.03974`)

This module formalizes **Lemma 1** (`\label{thm:full-rank-prob}`,
`main.tex:110-148`) on the full-row-rank probability `p_l` of an `l × m` i.i.d. `Bernoulli(p)`
random matrix over `\mathbb{F}_2 = \mathrm{ZMod}\, 2`:

* Exact deterministic subspace lower bound `fullRankProb_ge_prod`:
  `p_l ≥ \prod_{r=0}^{l-1} (1 - q^{m-r})` for all `l ≤ m` and `0 ≤ p ≤ 1/2`.
* Exact Fourier parity union bound `fullRankProb_ge_one_sub_parity_sum`:
  `p_l ≥ 1 - \sum_{w=1}^l \binom{l}{w} ((1 + (1 - 2p)^w) / 2)^m`.
* Compiling counterexamples `lemma1_eq_le_counterexample` (to the printed `≤` typo in Eq. (113))
  and `lemma1_ge_l_eq_one_counterexample` (to the `≥` bound of Eq. (146) at `l = 1`).
* Sharp repaired asymptotic **Lemma 1** `lemma1_fullRankProb_ge_exp` proving the exact exponential
  lower bound of Eq. (146) for `l ≥ 2` under `l = poly(n)`, `p ∈ (0, 1/4]` inverse-polynomially
  lower bounded, `m ≥ 20 l`, and `m p = ω(log n)`, together with negligibility of `1 - p_l`.
-/

public section

namespace Papers.arxiv_2411_03974

open Matrix Finset Filter
open scoped NNReal ENNReal BigOperators

private theorem zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem zmod2_sum_univ {α : Type*} [AddCommMonoid α] (f : ZMod 2 → α) :
    ∑ z : ZMod 2, f z = f 0 + f 1 := by
  have h : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [h, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]

/-! ### Random Binary Matrix Distribution over `ZMod 2` -/

/-- Single i.i.d. `Bernoulli(p)` entry over `\mathbb{F}_2 = \mathrm{ZMod}\, 2`, taking value `1`
with probability `p` and `0` with probability `1 - p`. -/
noncomputable def bernoulliZMod2PMF (p : ℝ≥0) (hp : p ≤ 1) : PMF (ZMod 2) :=
  ⟨fun z => if z = 1 then (p : ℝ≥0∞) else ((1 - p : ℝ≥0) : ℝ≥0∞), by
    have h := hasSum_fintype (fun z : ZMod 2 =>
      if z = 1 then (p : ℝ≥0∞) else ((1 - p : ℝ≥0) : ℝ≥0∞))
    have hsum : (∑ z : ZMod 2, if z = 1 then (p : ℝ≥0∞) else ((1 - p : ℝ≥0) : ℝ≥0∞)) = 1 := by
      rw [zmod2_sum_univ]
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      simp only [h01, ↓reduceIte]
      rw [← ENNReal.coe_add, tsub_add_cancel_of_le hp, ENNReal.coe_one]
    rwa [hsum] at h⟩

theorem bernoulliZMod2PMF_one (p : ℝ≥0) (hp : p ≤ 1) :
    bernoulliZMod2PMF p hp 1 = (p : ℝ≥0∞) := by
  change (if (1 : ZMod 2) = 1 then (p : ℝ≥0∞) else ((1 - p : ℝ≥0) : ℝ≥0∞)) = (p : ℝ≥0∞)
  simp

theorem bernoulliZMod2PMF_zero (p : ℝ≥0) (hp : p ≤ 1) :
    bernoulliZMod2PMF p hp 0 = ((1 - p : ℝ≥0) : ℝ≥0∞) := by
  change (if (0 : ZMod 2) = 1 then (p : ℝ≥0∞) else ((1 - p : ℝ≥0) : ℝ≥0∞)) =
    ((1 - p : ℝ≥0) : ℝ≥0∞)
  rw [ite_eq_right_iff]
  intro h
  exact absurd h (by decide)

theorem bernoulliZMod2PMF_toReal_one (p : ℝ≥0) (hp : p ≤ 1) :
    (bernoulliZMod2PMF p hp 1).toReal = (p : ℝ) := by
  rw [bernoulliZMod2PMF_one, ENNReal.coe_toReal]

theorem bernoulliZMod2PMF_toReal_zero (p : ℝ≥0) (hp : p ≤ 1) :
    (bernoulliZMod2PMF p hp 0).toReal = 1 - (p : ℝ) := by
  rw [bernoulliZMod2PMF_zero, ENNReal.coe_toReal, NNReal.coe_sub hp, NNReal.coe_one]

/-- Product `Bernoulli(p)` distribution on binary vectors `Fin m → ZMod 2`. -/
noncomputable def bernoulliVecPMF (m : ℕ) (p : ℝ≥0) (hp : p ≤ 1) : PMF (Fin m → ZMod 2) :=
  Cslib.Probability.PMF.pi fun _ : Fin m => bernoulliZMod2PMF p hp

theorem bernoulliVecPMF_toReal (m : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (v : Fin m → ZMod 2) :
    (bernoulliVecPMF m p hp v).toReal =
      ∏ j : Fin m, (bernoulliZMod2PMF p hp (v j)).toReal := by
  rw [bernoulliVecPMF, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]

/-- Distribution of an `l × m` random matrix over `\mathbb{F}_2` with i.i.d. `Bernoulli(p)`
entries. -/
noncomputable def randomBinaryMatrixPMF (l m : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    PMF (Matrix (Fin l) (Fin m) (ZMod 2)) :=
  Cslib.Probability.PMF.pi fun _ : Fin l => bernoulliVecPMF m p hp

theorem randomBinaryMatrixPMF_toReal (l m : ℕ) (p : ℝ≥0) (hp : p ≤ 1)
    (M : Matrix (Fin l) (Fin m) (ZMod 2)) :
    (randomBinaryMatrixPMF l m p hp M).toReal =
      ∏ i : Fin l, ∏ j : Fin m, (bernoulliZMod2PMF p hp (M i j)).toReal := by
  change ((Cslib.Probability.PMF.pi fun _ : Fin l => bernoulliVecPMF m p hp)
    (fun i => M i)).toReal = _
  rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => bernoulliVecPMF_toReal m p hp (M i)

/-- The exact probability `p_l` that an `l × m` i.i.d. `Bernoulli(p)` random matrix over
`\mathbb{F}_2` has full row rank `l`. -/
noncomputable def fullRankProb (l m : ℕ) (p : ℝ≥0) (hp : p ≤ 1) : ℝ :=
  ∑ M : Matrix (Fin l) (Fin m) (ZMod 2),
    if M.rank = l then (randomBinaryMatrixPMF l m p hp M).toReal else 0

theorem fullRankProb_nonneg (l m : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    0 ≤ fullRankProb l m p hp :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

theorem sum_randomBinaryMatrixPMF_toReal (l m : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    ∑ M : Matrix (Fin l) (Fin m) (ZMod 2), (randomBinaryMatrixPMF l m p hp M).toReal = 1 := by
  have hne : ∀ M ∈ (Finset.univ : Finset (Matrix (Fin l) (Fin m) (ZMod 2))),
      randomBinaryMatrixPMF l m p hp M ≠ ⊤ := fun M _ => PMF.apply_ne_top _ M
  rw [← ENNReal.toReal_sum hne, ← tsum_fintype (L := SummationFilter.unconditional _),
    PMF.tsum_coe, ENNReal.toReal_one]

theorem fullRankProb_le_one (l m : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    fullRankProb l m p hp ≤ 1 := by
  calc
    fullRankProb l m p hp ≤
        ∑ M : Matrix (Fin l) (Fin m) (ZMod 2), (randomBinaryMatrixPMF l m p hp M).toReal :=
      Finset.sum_le_sum fun _ _ => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
    _ = 1 := sum_randomBinaryMatrixPMF_toReal l m p hp

theorem one_sub_fullRankProb_eq (l m : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    1 - fullRankProb l m p hp =
      ∑ M : Matrix (Fin l) (Fin m) (ZMod 2),
        if M.rank ≠ l then (randomBinaryMatrixPMF l m p hp M).toReal else 0 := by
  rw [← sum_randomBinaryMatrixPMF_toReal l m p hp, fullRankProb, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun M _ => ?_
  by_cases h : M.rank = l <;> simp [h]

/-! ### Linear-Algebraic Characterizations of Full Row Rank -/

/-- An `l × m` matrix over `\mathbb{F}_2` has rank `l` iff its rows have no nontrivial linear
relation `c ᵥ* M = 0`. -/
theorem rank_eq_row_card_iff_vecMul_eq_zero {l m : ℕ}
    (M : Matrix (Fin l) (Fin m) (ZMod 2)) :
    M.rank = l ↔ ∀ c : Fin l → ZMod 2, c ᵥ* M = 0 → c = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have htrans : M.rank = Mᵀ.rank := (Matrix.rank_transpose M).symm
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin Mᵀ)
  have hdom : Module.finrank (ZMod 2) (Fin l → ZMod 2) = l := Module.finrank_fin_fun (ZMod 2)
  rw [hdom] at hrn
  have hrank_def : Mᵀ.rank = Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin Mᵀ)) := rfl
  rw [htrans, hrank_def]
  constructor
  · intro hr c hc
    have hker0 : Module.finrank (ZMod 2) (LinearMap.ker (Matrix.mulVecLin Mᵀ)) = 0 := by omega
    have hker_bot : LinearMap.ker (Matrix.mulVecLin Mᵀ) = ⊥ :=
      Submodule.finrank_eq_zero.mp hker0
    have hmem : c ∈ LinearMap.ker (Matrix.mulVecLin Mᵀ) := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose, hc]
    rw [hker_bot, Submodule.mem_bot] at hmem
    exact hmem
  · intro hinj
    have hker_bot : LinearMap.ker (Matrix.mulVecLin Mᵀ) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro c hc
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose] at hc
      exact hinj c hc
    have hker0 : Module.finrank (ZMod 2) (LinearMap.ker (Matrix.mulVecLin Mᵀ)) = 0 := by
      rw [hker_bot, finrank_bot]
    omega

/-- An `l × m` matrix over `\mathbb{F}_2` has rank `l` iff its rows are linearly independent. -/
theorem rank_eq_row_card_iff_linearIndependent {l m : ℕ}
    (M : Matrix (Fin l) (Fin m) (ZMod 2)) :
    M.rank = l ↔ LinearIndependent (ZMod 2) (fun i : Fin l => M i) := by
  rw [rank_eq_row_card_iff_vecMul_eq_zero, Fintype.linearIndependent_iff]
  constructor
  · intro h c hc i
    have hvm : c ᵥ* M = 0 := by
      funext j
      have hj := congrFun hc j
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
    exact congrFun (h c hvm) i
  · intro h c hc
    funext i
    refine h c ?_ i
    funext j
    have hj := congrFun hc j
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj

/-- Exact full-rank probability at `l = 1`: `p_1 = 1 - (1 - p)^m`. -/
theorem fullRankProb_one (m : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    fullRankProb 1 m p hp = 1 - (1 - (p : ℝ)) ^ m := by
  have h1 := one_sub_fullRankProb_eq 1 m p hp
  have hzero_only : ∀ M : Matrix (Fin 1) (Fin m) (ZMod 2), M.rank ≠ 1 ↔ M = 0 := by
    intro M
    rw [ne_eq, rank_eq_row_card_iff_vecMul_eq_zero]
    constructor
    · intro h
      push Not at h
      rcases h with ⟨c, hc0, hcne⟩
      have hc0_eq : c 0 = 1 := by
        have hne0 : c 0 ≠ 0 := by
          intro h0
          apply hcne
          funext i
          fin_cases i
          exact h0
        exact (zmod2_eq_zero_or_one (c 0)).resolve_left hne0
      ext i j
      fin_cases i
      have hj := congrFun hc0 j
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_one, Fin.isValue,
        hc0_eq, one_mul, Pi.zero_apply] at hj
      exact hj
    · intro hM h
      subst hM
      have := h (fun _ => 1) (by ext j; simp [Matrix.vecMul, dotProduct])
      have h10 : (1 : ZMod 2) = 0 := congrFun this 0
      exact absurd h10 (by decide)
  have hsum_zero : (∑ M : Matrix (Fin 1) (Fin m) (ZMod 2),
      if M.rank ≠ 1 then (randomBinaryMatrixPMF 1 m p hp M).toReal else 0) =
      (1 - (p : ℝ)) ^ m := by
    simp_rw [hzero_only]
    rw [Finset.sum_ite_eq' Finset.univ (0 : Matrix (Fin 1) (Fin m) (ZMod 2))]
    simp only [Finset.mem_univ, ↓reduceIte, randomBinaryMatrixPMF_toReal, Matrix.zero_apply,
      bernoulliZMod2PMF_toReal_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      pow_one]
  linarith

/-! ### Exact Fourier Parity Union Bound -/

private def zmod2Char (z : ZMod 2) : ℝ :=
  if z = 0 then 1 else -1

private theorem zmod2Char_add (a b : ZMod 2) :
    zmod2Char (a + b) = zmod2Char a * zmod2Char b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp [zmod2Char]
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp [zmod2Char, h10]
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp [zmod2Char, h10]
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [zmod2Char, h10, h11]

private theorem zmod2Char_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    zmod2Char (∑ i ∈ s, f i) = ∏ i ∈ s, zmod2Char (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zmod2Char]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, zmod2Char_add, ih]

private theorem indicator_zero_eq_zmod2Char (z : ZMod 2) :
    (if z = 0 then (1 : ℝ) else 0) = (1 + zmod2Char z) / 2 := by
  rcases zmod2_eq_zero_or_one z with rfl | rfl
  · norm_num [zmod2Char]
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp [zmod2Char, h10]

/-- Exact parity-zero probability for a single `Bernoulli(p)` column vector `v ∈ \mathbb{F}_2^l`:
`\Pr[\sum_{i \in s} v_i = 0] = (1 + (1 - 2p)^{|s|}) / 2`. -/
theorem bernoulliVec_sum_zero_prob {l : ℕ} (s : Finset (Fin l)) (p : ℝ≥0) (hp : p ≤ 1) :
    (∑ v : Fin l → ZMod 2,
      if (∑ i ∈ s, v i) = 0 then (bernoulliVecPMF l p hp v).toReal else 0) =
      (1 + (1 - 2 * (p : ℝ)) ^ s.card) / 2 := by
  have hrew : (∑ v : Fin l → ZMod 2,
      if (∑ i ∈ s, v i) = 0 then (bernoulliVecPMF l p hp v).toReal else 0) =
      (1 / 2 : ℝ) * (∑ v : Fin l → ZMod 2, (bernoulliVecPMF l p hp v).toReal) +
      (1 / 2 : ℝ) * (∑ v : Fin l → ZMod 2,
        (bernoulliVecPMF l p hp v).toReal * zmod2Char (∑ i ∈ s, v i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h1 := indicator_zero_eq_zmod2Char (∑ i ∈ s, v i)
    by_cases hz : (∑ i ∈ s, v i) = 0
    · simp only [hz, ↓reduceIte]
      have hch : zmod2Char 0 = 1 := rfl
      rw [hch]; ring
    · simp only [hz, ↓reduceIte]
      have hch : zmod2Char (∑ i ∈ s, v i) = -1 := by simp [zmod2Char, hz]
      rw [hch]; ring
  have hsum1 : ∑ v : Fin l → ZMod 2, (bernoulliVecPMF l p hp v).toReal = 1 := by
    have hne : ∀ v ∈ (Finset.univ : Finset (Fin l → ZMod 2)),
        bernoulliVecPMF l p hp v ≠ ⊤ := fun v _ => PMF.apply_ne_top _ v
    rw [← ENNReal.toReal_sum hne, ← tsum_fintype (L := SummationFilter.unconditional _),
      PMF.tsum_coe, ENNReal.toReal_one]
  have hchar : ∑ v : Fin l → ZMod 2,
      (bernoulliVecPMF l p hp v).toReal * zmod2Char (∑ i ∈ s, v i) =
      (1 - 2 * (p : ℝ)) ^ s.card := by
    have hfactor : ∀ v : Fin l → ZMod 2,
        (bernoulliVecPMF l p hp v).toReal * zmod2Char (∑ i ∈ s, v i) =
          ∏ i : Fin l, (bernoulliZMod2PMF p hp (v i)).toReal *
            (if i ∈ s then zmod2Char (v i) else 1) := by
      intro v
      rw [bernoulliVecPMF_toReal, zmod2Char_sum, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext i; simp
    simp_rw [hfactor]
    rw [← Fintype.prod_sum (fun (i : Fin l) (b : ZMod 2) =>
      (bernoulliZMod2PMF p hp b).toReal * (if i ∈ s then zmod2Char b else 1))]
    have hcoord : ∀ i : Fin l,
        (∑ b : ZMod 2, (bernoulliZMod2PMF p hp b).toReal *
          (if i ∈ s then zmod2Char b else 1)) = if i ∈ s then 1 - 2 * (p : ℝ) else 1 := by
      intro i
      rw [zmod2_sum_univ, bernoulliZMod2PMF_toReal_zero, bernoulliZMod2PMF_toReal_one]
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      by_cases hi : i ∈ s
      · simp [hi, zmod2Char, h10]; ring
      · simp [hi]
    simp_rw [hcoord]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 1; simp
  rw [hrew, hsum1, hchar]
  ring

/-- Exact probability that a fixed nonzero vector `c : Fin l → ZMod 2` of Hamming weight `w`
satisfies `c ᵥ* M = 0` for an `l × m` i.i.d. `Bernoulli(p)` matrix `M`. -/
theorem randomBinaryMatrix_vecMul_eq_zero_prob {l m : ℕ} (c : Fin l → ZMod 2)
    (p : ℝ≥0) (hp : p ≤ 1) :
    (∑ M : Matrix (Fin l) (Fin m) (ZMod 2),
      if c ᵥ* M = 0 then (randomBinaryMatrixPMF l m p hp M).toReal else 0) =
      ((1 + (1 - 2 * (p : ℝ)) ^ (Finset.univ.filter fun i => c i ≠ 0).card) / 2) ^ m := by
  let s : Finset (Fin l) := Finset.univ.filter fun i => c i ≠ 0
  have hcol : ∀ M : Matrix (Fin l) (Fin m) (ZMod 2),
      (c ᵥ* M = 0) ↔ ∀ j : Fin m, (∑ i ∈ s, M i j) = 0 := by
    intro M
    rw [funext_iff]
    refine forall_congr' fun j => ?_
    have hdot : (c ᵥ* M) j = ∑ i ∈ s, M i j := by
      simp only [Matrix.vecMul, dotProduct, s, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases zmod2_eq_zero_or_one (c i) with h0 | h1
      · simp [h0]
      · have h10 : (1 : ZMod 2) ≠ 0 := by decide
        simp [h1, h10]
    simp [hdot]
  have hrew : (∑ M : Matrix (Fin l) (Fin m) (ZMod 2),
      if c ᵥ* M = 0 then (randomBinaryMatrixPMF l m p hp M).toReal else 0) =
      ∑ N : Fin m → (Fin l → ZMod 2),
        ∏ j : Fin m,
          (if (∑ i ∈ s, N j i) = 0 then (bernoulliVecPMF l p hp (N j)).toReal else 0) := by
    let eT : Matrix (Fin l) (Fin m) (ZMod 2) ≃ (Fin m → Fin l → ZMod 2) :=
      { toFun := fun M j i => M i j
        invFun := fun N => Matrix.of fun i j => N j i
        left_inv := fun M => by ext i j; rfl
        right_inv := fun N => by funext j i; rfl }
    refine Fintype.sum_equiv eT _ _ fun M => ?_
    change (if c ᵥ* M = 0 then (randomBinaryMatrixPMF l m p hp M).toReal else 0) =
      ∏ j : Fin m, (if (∑ i ∈ s, M i j) = 0 then
        (bernoulliVecPMF l p hp (fun i => M i j)).toReal else 0)
    by_cases hM : c ᵥ* M = 0
    · have hall := (hcol M).mp hM
      simp only [hM, ↓reduceIte, hall]
      rw [randomBinaryMatrixPMF_toReal, Finset.prod_comm]
      exact Finset.prod_congr rfl fun j _ => (bernoulliVecPMF_toReal l p hp (fun i => M i j)).symm
    · have hex : ∃ j : Fin m, (∑ i ∈ s, M i j) ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hM ((hcol M).mpr hall)
      rcases hex with ⟨j0, hj0⟩
      simp only [hM, ↓reduceIte]
      exact (Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [hj0])).symm
  rw [hrew, ← Fintype.prod_sum (fun (_ : Fin m) (v : Fin l → ZMod 2) =>
    if (∑ i ∈ s, v i) = 0 then (bernoulliVecPMF l p hp v).toReal else 0)]
  simp only [bernoulliVec_sum_zero_prob s p hp, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rfl

/-- **Exact Fourier parity union lower bound** on the full-row-rank probability `p_l`:
`p_l ≥ 1 - \sum_{w=1}^l \binom{l}{w} ((1 + (1 - 2p)^w) / 2)^m`, valid for all `l, m` and
`0 ≤ p ≤ 1`. -/
theorem fullRankProb_ge_one_sub_parity_sum (l m : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    1 - ∑ w ∈ Finset.Icc 1 l,
        (Nat.choose l w : ℝ) * ((1 + (1 - 2 * (p : ℝ)) ^ w) / 2) ^ m ≤
      fullRankProb l m p hp := by
  have hfail : 1 - fullRankProb l m p hp ≤
      ∑ w ∈ Finset.Icc 1 l,
        (Nat.choose l w : ℝ) * ((1 + (1 - 2 * (p : ℝ)) ^ w) / 2) ^ m := by
    rw [one_sub_fullRankProb_eq]
    have hpoint : ∀ M : Matrix (Fin l) (Fin m) (ZMod 2),
        (if M.rank ≠ l then (randomBinaryMatrixPMF l m p hp M).toReal else 0) ≤
          ∑ c ∈ (Finset.univ.filter fun c : Fin l → ZMod 2 => c ≠ 0),
            if c ᵥ* M = 0 then (randomBinaryMatrixPMF l m p hp M).toReal else 0 := by
      intro M
      by_cases h : M.rank = l
      · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte]
        exact Finset.sum_nonneg fun _ _ => by
          split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
      · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
        have hex : ∃ c : Fin l → ZMod 2, c ≠ 0 ∧ c ᵥ* M = 0 := by
          by_contra hall
          push Not at hall
          exact h ((rank_eq_row_card_iff_vecMul_eq_zero M).mpr fun c hc => by
            by_contra hc0; exact hall c hc0 hc)
        rcases hex with ⟨c0, hc0_ne, hc0_mul⟩
        have hmem : c0 ∈ Finset.univ.filter fun c : Fin l → ZMod 2 => c ≠ 0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0_ne⟩
        have hle := Finset.single_le_sum
          (f := fun c : Fin l → ZMod 2 =>
            if c ᵥ* M = 0 then (randomBinaryMatrixPMF l m p hp M).toReal else 0)
          (fun _ _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) hmem
        simpa [hc0_mul] using hle
    calc
      (∑ M : Matrix (Fin l) (Fin m) (ZMod 2),
          if M.rank ≠ l then (randomBinaryMatrixPMF l m p hp M).toReal else 0)
        ≤ ∑ M : Matrix (Fin l) (Fin m) (ZMod 2),
            ∑ c ∈ (Finset.univ.filter fun c : Fin l → ZMod 2 => c ≠ 0),
              if c ᵥ* M = 0 then (randomBinaryMatrixPMF l m p hp M).toReal else 0 :=
          Finset.sum_le_sum fun M _ => hpoint M
      _ = ∑ c ∈ (Finset.univ.filter fun c : Fin l → ZMod 2 => c ≠ 0),
            ∑ M : Matrix (Fin l) (Fin m) (ZMod 2),
              if c ᵥ* M = 0 then (randomBinaryMatrixPMF l m p hp M).toReal else 0 :=
          Finset.sum_comm
      _ = ∑ c ∈ (Finset.univ.filter fun c : Fin l → ZMod 2 => c ≠ 0),
            ((1 + (1 - 2 * (p : ℝ)) ^ (Finset.univ.filter fun i => c i ≠ 0).card) / 2) ^ m :=
          Finset.sum_congr rfl fun c _ => randomBinaryMatrix_vecMul_eq_zero_prob c p hp
      _ = ∑ w ∈ Finset.Icc 1 l,
            (Nat.choose l w : ℝ) * ((1 + (1 - 2 * (p : ℝ)) ^ w) / 2) ^ m := by
          let wt : (Fin l → ZMod 2) → ℕ := fun c => (Finset.univ.filter fun i => c i ≠ 0).card
          have hmaps : ∀ c ∈ Finset.univ.filter (fun c : Fin l → ZMod 2 => c ≠ 0),
              wt c ∈ Finset.Icc 1 l := by
            intro c hc
            rw [Finset.mem_Icc]
            refine ⟨?_, (Finset.card_filter_le _ _).trans (by simp)⟩
            have hne : c ≠ 0 := (Finset.mem_filter.mp hc).2
            have hex : ∃ i : Fin l, c i ≠ 0 := by
              by_contra h0; push Not at h0; exact hne (funext h0)
            rcases hex with ⟨i, hi⟩
            exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          refine Finset.sum_congr rfl fun w hw => ?_
          have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hw).1
          have hfiber_val : ∀ c ∈ (Finset.univ.filter fun c : Fin l → ZMod 2 => c ≠ 0).filter
              (fun c => wt c = w),
              ((1 + (1 - 2 * (p : ℝ)) ^ wt c) / 2) ^ m =
                ((1 + (1 - 2 * (p : ℝ)) ^ w) / 2) ^ m := fun c hc => by
            rw [(Finset.mem_filter.mp hc).2]
          rw [Finset.sum_congr rfl hfiber_val, Finset.sum_const, nsmul_eq_mul]
          congr 1
          norm_cast
          have hcard : ((Finset.univ.filter fun c : Fin l → ZMod 2 => c ≠ 0).filter
              (fun c => wt c = w)).card =
              (Finset.powersetCard w (Finset.univ : Finset (Fin l))).card := by
            refine Finset.card_bij (fun c _ => Finset.univ.filter fun i => c i ≠ 0) ?_ ?_ ?_
            · intro c hc
              exact Finset.mem_powersetCard.mpr
                ⟨Finset.subset_univ _, (Finset.mem_filter.mp hc).2⟩
            · intro c₁ _ c₂ _ hEq
              funext i
              have hi : (c₁ i ≠ 0) ↔ (c₂ i ≠ 0) := by
                have hmem := Finset.ext_iff.mp hEq i
                simpa using hmem
              rcases zmod2_eq_zero_or_one (c₁ i) with h1 | h1 <;>
                rcases zmod2_eq_zero_or_one (c₂ i) with h2 | h2 <;>
                simp_all
            · intro s hs
              rcases Finset.mem_powersetCard.mp hs with ⟨_, hscard⟩
              let c : Fin l → ZMod 2 := fun i => if i ∈ s then 1 else 0
              have hsupp : (Finset.univ.filter fun i => c i ≠ 0) = s := by
                ext i
                have h10 : (1 : ZMod 2) ≠ 0 := by decide
                by_cases hi : i ∈ s <;> simp [c, hi, h10]
              have hcne : c ≠ 0 := by
                intro h0
                have hemp : s = ∅ := by rw [← hsupp]; ext i; simp [h0]
                rw [hemp, Finset.card_empty] at hscard
                omega
              refine ⟨c, Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcne⟩, by simp [wt, hsupp, hscard]⟩,
                hsupp⟩
          rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  linarith

/-! ### Exact Deterministic Subspace Lower Bound (`0 ≤ p ≤ 1/2`) -/

/-- For any `r`-dimensional subspace `V ⊆ \mathbb{F}_2^m` and any `0 ≤ p ≤ 1/2`, the probability
that a `Bernoulli(p)^m` vector lands in `V` is at most `(1 - p)^{m - r}`. -/
theorem bernoulliVec_mem_submodule_le {m : ℕ} (V : Submodule (ZMod 2) (Fin m → ZMod 2))
    [DecidablePred (· ∈ V)] (p : ℝ≥0) (hp : p ≤ 1 / 2) :
    (∑ v : Fin m → ZMod 2,
      if v ∈ V then (bernoulliVecPMF m p (hp.trans (by norm_num)) v).toReal else 0) ≤
      (1 - (p : ℝ)) ^ (m - Module.finrank (ZMod 2) V) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp1 : p ≤ 1 := hp.trans (by norm_num)
  have hpq : (p : ℝ) ≤ 1 - (p : ℝ) := by
    have : (p : ℝ) ≤ 1 / 2 := by exact_mod_cast hp
    linarith
  have hq0 : 0 ≤ 1 - (p : ℝ) := by
    have : (p : ℝ) ≤ 1 := by exact_mod_cast hp1
    linarith
  let r := Module.finrank (ZMod 2) V
  let bV : Module.Basis (Fin r) (ZMod 2) V := Module.finBasis (ZMod 2) V
  let B : Matrix (Fin r) (Fin m) (ZMod 2) := Matrix.of fun i j => (bV i).1 j
  have hBrank : B.rank = r := by
    rw [rank_eq_row_card_iff_vecMul_eq_zero]
    intro c hc
    have hlin : ∑ i : Fin r, c i • bV i = 0 := by
      apply Subtype.ext
      funext j
      have hj := congrFun hc j
      simpa [Matrix.vecMul, dotProduct, B, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
    exact funext ((Fintype.linearIndependent_iff.mp bV.linearIndependent) c hlin)
  have hcol_span : Submodule.span (ZMod 2) (Set.range fun j : Fin m => fun i : Fin r => B i j) =
      ⊤ := by
    have hrange : LinearMap.range (Matrix.mulVecLin B) =
        Submodule.span (ZMod 2) (Set.range fun j : Fin m => fun i : Fin r => B i j) := by
      ext u
      simp only [LinearMap.mem_range, Matrix.mulVecLin_apply,
        Submodule.mem_span_range_iff_exists_fun]
      constructor
      · rintro ⟨w, rfl⟩
        refine ⟨w, ?_⟩
        funext i
        simp [Matrix.mulVec, dotProduct, mul_comm]
      · rintro ⟨w, rfl⟩
        refine ⟨w, ?_⟩
        funext i
        simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [← hrange]
    exact Submodule.eq_top_of_finrank_eq (by
      change B.rank = Module.finrank (ZMod 2) (Fin r → ZMod 2)
      rw [hBrank, Module.finrank_fin_fun])
  obtain ⟨I_set, hI_sub, hI_span, hI_li⟩ := exists_linearIndependent (ZMod 2)
    (Set.range fun j : Fin m => fun i : Fin r => B i j)
  have hI_top : Submodule.span (ZMod 2) I_set = ⊤ := hI_span.trans hcol_span
  have hI_fin : I_set.Finite := Set.toFinite I_set
  let pick : I_set → Fin m := fun u => (hI_sub u.2).choose
  have hpick_spec : ∀ u : I_set, (fun i : Fin r => B i (pick u)) = u.1 := fun u =>
    (hI_sub u.2).choose_spec
  have hpick_inj : Function.Injective pick := fun u₁ u₂ h =>
    Subtype.ext (by rw [← hpick_spec u₁, ← hpick_spec u₂, h])
  let s_coords : Finset (Fin m) :=
    (hI_fin.toFinset.attach).image fun u => pick ⟨u.1, (Set.Finite.mem_toFinset hI_fin).mp u.2⟩
  have hs_card : s_coords.card = r := by
    have hcard_img : s_coords.card = hI_fin.toFinset.card := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        have hsub : (⟨a.1, (Set.Finite.mem_toFinset hI_fin).mp a.2⟩ : I_set) =
            ⟨b.1, (Set.Finite.mem_toFinset hI_fin).mp b.2⟩ := hpick_inj hab
        exact Subtype.ext (congrArg (Subtype.val : I_set → _) hsub)
    rw [hcard_img]
    let : Fintype I_set := hI_fin.fintype
    have hbasis_I : Module.Basis I_set (ZMod 2) (Fin r → ZMod 2) :=
      Module.Basis.mk hI_li (by rw [Subtype.range_coe, hI_top])
    have hfin := Module.finrank_eq_card_basis hbasis_I
    rw [Module.finrank_fin_fun] at hfin
    rw [← Fintype.card_of_subtype hI_fin.toFinset (fun _ => Set.Finite.mem_toFinset hI_fin),
      ← hfin]
  have hrest_inj : ∀ v₁ ∈ V, ∀ v₂ ∈ V, (∀ j ∈ s_coords, v₁ j = v₂ j) → v₁ = v₂ := by
    intro v₁ hv₁ v₂ hv₂ heq
    suffices h0 : v₁ - v₂ = 0 from sub_eq_zero.mp h0
    let w : V := ⟨v₁ - v₂, V.sub_mem hv₁ hv₂⟩
    let c : Fin r → ZMod 2 := bV.repr w
    have hw_eq : v₁ - v₂ = ∑ i : Fin r, c i • (bV i).1 := by
      have h2 := congrArg Subtype.val (bV.sum_repr w)
      rw [Submodule.coe_sum] at h2
      simpa only [SetLike.val_smul] using h2.symm
    have hcv : ∀ j ∈ s_coords, (∑ i : Fin r, c i * B i j) = 0 := by
      intro j hj
      have hv0 : (v₁ - v₂) j = 0 := by simp [heq j hj]
      rw [hw_eq] at hv0
      simpa [B, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hv0
    have hc_zero : ∀ u : Fin r → ZMod 2, dotProduct c u = 0 := by
      intro u
      have hu : u ∈ Submodule.span (ZMod 2) I_set := by rw [hI_top]; trivial
      refine Submodule.span_induction ?_ (by simp [dotProduct])
        (fun x y _ _ hx hy => by simp [dotProduct_add, hx, hy])
        (fun a x _ hx => by simp [dotProduct_smul, hx]) hu
      intro x hx
      let j0 : Fin m := pick ⟨x, hx⟩
      have hj0_mem : j0 ∈ s_coords := Finset.mem_image.mpr
        ⟨⟨x, (Set.Finite.mem_toFinset hI_fin).mpr hx⟩, Finset.mem_attach _ _, rfl⟩
      have hx_eq : x = fun i : Fin r => B i j0 := (hpick_spec ⟨x, hx⟩).symm
      rw [hx_eq]
      exact hcv j0 hj0_mem
    have hc0 : c = 0 := funext fun i => by simpa [dotProduct_single] using hc_zero (Pi.single i 1)
    rw [hw_eq, hc0]
    simp
  have hterm : ∀ v : Fin m → ZMod 2,
      (bernoulliVecPMF m p hp1 v).toReal ≤
        (∏ j ∈ s_coords, (bernoulliZMod2PMF p hp1 (v j)).toReal) * (1 - (p : ℝ)) ^ (m - r) := by
    intro v
    rw [bernoulliVecPMF_toReal, ← Finset.prod_mul_prod_compl s_coords]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
    have hcompl_card : s_coordsᶜ.card = m - r := by
      rw [Finset.card_compl, Fintype.card_fin, hs_card]
    rw [← hcompl_card, ← Finset.prod_const]
    gcongr with j _
    rcases zmod2_eq_zero_or_one (v j) with h0 | h1
    · rw [h0, bernoulliZMod2PMF_toReal_zero]
    · rw [h1, bernoulliZMod2PMF_toReal_one]; exact hpq
  let Vfin : Finset (Fin m → ZMod 2) := Finset.univ.filter fun v => v ∈ V
  rw [show (∑ v : Fin m → ZMod 2, if v ∈ V then (bernoulliVecPMF m p hp1 v).toReal else 0) =
      ∑ v ∈ Vfin, (bernoulliVecPMF m p hp1 v).toReal by rw [Finset.sum_filter]]
  calc
    ∑ v ∈ Vfin, (bernoulliVecPMF m p hp1 v).toReal
      ≤ ∑ v ∈ Vfin, (∏ j ∈ s_coords, (bernoulliZMod2PMF p hp1 (v j)).toReal) *
          (1 - (p : ℝ)) ^ (m - r) := Finset.sum_le_sum fun v _ => hterm v
    _ = (∑ v ∈ Vfin, ∏ j ∈ s_coords, (bernoulliZMod2PMF p hp1 (v j)).toReal) *
          (1 - (p : ℝ)) ^ (m - r) := by rw [Finset.sum_mul]
    _ ≤ (∑ u : s_coords → ZMod 2, ∏ j : s_coords, (bernoulliZMod2PMF p hp1 (u j)).toReal) *
          (1 - (p : ℝ)) ^ (m - r) := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0 _)
        let restrict : (Fin m → ZMod 2) → (s_coords → ZMod 2) := fun v j => v j.1
        have hsum_img : (∑ v ∈ Vfin, ∏ j ∈ s_coords, (bernoulliZMod2PMF p hp1 (v j)).toReal) =
            ∑ u ∈ Vfin.image restrict, ∏ j : s_coords, (bernoulliZMod2PMF p hp1 (u j)).toReal := by
          rw [Finset.sum_image]
          · exact Finset.sum_congr rfl fun v _ =>
              (Finset.prod_coe_sort s_coords fun j => (bernoulliZMod2PMF p hp1 (v j)).toReal).symm
          · intro v₁ hv₁ v₂ hv₂ hEq
            exact hrest_inj v₁ (Finset.mem_filter.mp hv₁).2 v₂ (Finset.mem_filter.mp hv₂).2
              fun j hj => congrFun hEq ⟨j, hj⟩
        rw [hsum_img]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ =>
          Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg
    _ = (1 - (p : ℝ)) ^ (m - r) := by
        have htot : (∑ u : s_coords → ZMod 2,
            ∏ j : s_coords, (bernoulliZMod2PMF p hp1 (u j)).toReal) = 1 := by
          rw [← Fintype.prod_sum (fun (_ : s_coords) (b : ZMod 2) =>
            (bernoulliZMod2PMF p hp1 b).toReal)]
          have h1 : (∑ b : ZMod 2, (bernoulliZMod2PMF p hp1 b).toReal) = 1 := by
            rw [zmod2_sum_univ, bernoulliZMod2PMF_toReal_zero, bernoulliZMod2PMF_toReal_one]
            ring
          simp [h1]
        rw [htot, one_mul]

/-- **Exact deterministic sequential subspace lower bound** on `p_l`:
`p_l ≥ ∏_{r=0}^{l-1} (1 - (1 - p)^{m - r})` for all `l ≤ m` and `0 ≤ p ≤ 1/2`. -/
theorem fullRankProb_ge_prod {l m : ℕ} (hlm : l ≤ m) (p : ℝ≥0) (hp : p ≤ 1 / 2) :
    ∏ r ∈ Finset.range l, (1 - (1 - (p : ℝ)) ^ (m - r)) ≤
      fullRankProb l m p (hp.trans (by norm_num)) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp1 : p ≤ 1 := hp.trans (by norm_num)
  have hq0 : 0 ≤ 1 - (p : ℝ) := by
    have : (p : ℝ) ≤ 1 := by exact_mod_cast hp1
    linarith
  have hq1 : 1 - (p : ℝ) ≤ 1 := by linarith [NNReal.coe_nonneg p]
  induction l with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, fullRankProb]
    have h0 : ∀ M : Matrix (Fin 0) (Fin m) (ZMod 2), M.rank = 0 := fun M => by
      rw [rank_eq_row_card_iff_vecMul_eq_zero]
      intro c _; funext i; exact Fin.elim0 i
    simp only [h0, ↓reduceIte]
    exact (sum_randomBinaryMatrixPMF_toReal 0 m p hp1).ge
  | succ l ih =>
    rw [Finset.prod_range_succ]
    have hih := ih (Nat.le_of_succ_le hlm)
    let consRows : (Fin m → ZMod 2) → Matrix (Fin l) (Fin m) (ZMod 2) →
        Matrix (Fin (l + 1)) (Fin m) (ZMod 2) :=
      fun v N => Matrix.of (Fin.cons (α := fun _ => Fin m → ZMod 2) v (fun i => N i))
    let splitEquiv : Matrix (Fin (l + 1)) (Fin m) (ZMod 2) ≃
        (Fin m → ZMod 2) × Matrix (Fin l) (Fin m) (ZMod 2) :=
      { toFun := fun M => (M 0, Matrix.of fun i j => M i.succ j)
        invFun := fun q => consRows q.1 q.2
        left_inv := fun M => by
          ext i j
          refine Fin.cases ?_ (fun k => ?_) i
          · rfl
          · rfl
        right_inv := fun ⟨v, N⟩ => by
          apply Prod.ext
          · funext j; rfl
          · ext i j; rfl }
    have hfull_iff : ∀ (v : Fin m → ZMod 2) (N : Matrix (Fin l) (Fin m) (ZMod 2)),
        (consRows v N).rank = l + 1 ↔
          N.rank = l ∧ v ∉ Submodule.span (ZMod 2) (Set.range fun i => N i) := by
      intro v N
      rw [rank_eq_row_card_iff_linearIndependent, rank_eq_row_card_iff_linearIndependent]
      constructor
      · intro hli
        have hli' : LinearIndependent (ZMod 2)
            (Fin.cons (α := fun _ => Fin m → ZMod 2) v (fun i => N i)) := hli
        refine ⟨hli'.comp Fin.succ (Fin.succ_injective l), fun hv => ?_⟩
        rw [Submodule.mem_span_range_iff_exists_fun] at hv
        rcases hv with ⟨c, hc⟩
        let d : Fin (l + 1) → ZMod 2 := Fin.cons 1 c
        have hsum : ∑ i : Fin (l + 1),
            d i • Fin.cons (α := fun _ => Fin m → ZMod 2) v (fun i => N i) i = 0 := by
          rw [Fin.sum_univ_succ]
          simp only [d, Fin.cons_zero, Fin.cons_succ, one_smul]
          rw [hc]
          funext j
          rcases zmod2_eq_zero_or_one (v j) with h0 | h1
          · simp [h0]
          · simp only [Pi.add_apply, Pi.zero_apply, h1]
            rfl
        have hd0 := (Fintype.linearIndependent_iff.mp hli') d hsum 0
        simp [d] at hd0
      · rintro ⟨hN, hv⟩
        rw [Fintype.linearIndependent_iff]
        intro d hd
        change ∑ i : Fin (l + 1),
          d i • Fin.cons (α := fun _ => Fin m → ZMod 2) v (fun i => N i) i = 0 at hd
        rw [Fin.sum_univ_succ] at hd
        simp only [Fin.cons_zero, Fin.cons_succ] at hd
        have hd0 : d 0 = 0 := by
          by_contra hne
          have hd01 : d 0 = 1 := (zmod2_eq_zero_or_one (d 0)).resolve_left hne
          apply hv
          rw [Submodule.mem_span_range_iff_exists_fun]
          refine ⟨fun i => d i.succ, ?_⟩
          have hadd : v + ∑ i : Fin l, d i.succ • N i = 0 := by simpa [hd01] using hd
          funext j
          have hj := congrFun hadd j
          rcases zmod2_eq_zero_or_one (v j) with hv0 | hv1 <;>
            rcases zmod2_eq_zero_or_one ((∑ i : Fin l, d i.succ • N i) j) with hs0 | hs1
          · simp [hv0, hs0]
          · simp [hv0, hs1] at hj
          · simp [hv1, hs0] at hj
          · simp [hv1, hs1]
        simp only [hd0, zero_smul, zero_add] at hd
        have hdtail := (Fintype.linearIndependent_iff.mp hN) (fun i => d i.succ) hd
        intro i
        exact Fin.cases hd0 (fun k => hdtail k) i
    have hsplit_prob : fullRankProb (l + 1) m p hp1 =
        ∑ N : Matrix (Fin l) (Fin m) (ZMod 2),
          if N.rank = l then
            (randomBinaryMatrixPMF l m p hp1 N).toReal *
              (∑ v : Fin m → ZMod 2,
                if v ∉ Submodule.span (ZMod 2) (Set.range fun i => N i) then
                  (bernoulliVecPMF m p hp1 v).toReal
                else 0)
          else 0 := by
      unfold fullRankProb
      rw [← Fintype.sum_equiv splitEquiv.symm
        (fun q : (Fin m → ZMod 2) × Matrix (Fin l) (Fin m) (ZMod 2) =>
          if (consRows q.1 q.2).rank = l + 1 then
            (randomBinaryMatrixPMF (l + 1) m p hp1 (consRows q.1 q.2)).toReal
          else 0)
        (fun M => if M.rank = l + 1 then (randomBinaryMatrixPMF (l + 1) m p hp1 M).toReal else 0)
        (fun _ => rfl)]
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun N _ => ?_
      by_cases hN : N.rank = l
      · simp only [hN, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hv : v ∉ Submodule.span (ZMod 2) (Set.range fun i => N i)
        · have hrank : (consRows v N).rank = l + 1 := (hfull_iff v N).mpr ⟨hN, hv⟩
          simp only [hrank, hv, not_false_eq_true, ↓reduceIte]
          rw [randomBinaryMatrixPMF_toReal, randomBinaryMatrixPMF_toReal,
            bernoulliVecPMF_toReal, Fin.prod_univ_succ]
          simp only [consRows, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]
          ring
        · have hrank : (consRows v N).rank ≠ l + 1 := fun h => hv ((hfull_iff v N).mp h).2
          simp only [hrank, hv, ↓reduceIte, mul_zero]
      · simp only [hN, ↓reduceIte]
        refine Finset.sum_eq_zero fun v _ => ?_
        have hrank : (consRows v N).rank ≠ l + 1 := fun h => hN ((hfull_iff v N).mp h).1
        simp only [hrank, ↓reduceIte]
    rw [hsplit_prob]
    have hrow_ge : ∀ N : Matrix (Fin l) (Fin m) (ZMod 2), N.rank = l →
        1 - (1 - (p : ℝ)) ^ (m - l) ≤
          ∑ v : Fin m → ZMod 2,
            if v ∉ Submodule.span (ZMod 2) (Set.range fun i => N i) then
              (bernoulliVecPMF m p hp1 v).toReal
            else 0 := by
      intro N hN
      let V := Submodule.span (ZMod 2) (Set.range fun i => N i)
      have hVdim : Module.finrank (ZMod 2) V = l := by
        rw [finrank_span_eq_card ((rank_eq_row_card_iff_linearIndependent N).mp hN),
          Fintype.card_fin]
      have htot : ∑ v : Fin m → ZMod 2, (bernoulliVecPMF m p hp1 v).toReal = 1 := by
        have hne : ∀ v ∈ (Finset.univ : Finset (Fin m → ZMod 2)), bernoulliVecPMF m p hp1 v ≠ ⊤ :=
          fun v _ => PMF.apply_ne_top _ v
        rw [← ENNReal.toReal_sum hne, ← tsum_fintype (L := SummationFilter.unconditional _),
          PMF.tsum_coe, ENNReal.toReal_one]
      have hcompl : (∑ v : Fin m → ZMod 2,
          if v ∉ V then (bernoulliVecPMF m p hp1 v).toReal else 0) =
          1 - ∑ v : Fin m → ZMod 2, if v ∈ V then (bernoulliVecPMF m p hp1 v).toReal else 0 := by
        rw [← htot, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ => by
          by_cases hv : v ∈ V <;> simp [hv]
      rw [hcompl]
      have hle := bernoulliVec_mem_submodule_le V p hp
      rw [hVdim] at hle
      linarith
    calc
      (∏ r ∈ Finset.range l, (1 - (1 - (p : ℝ)) ^ (m - r))) * (1 - (1 - (p : ℝ)) ^ (m - l))
        ≤ fullRankProb l m p hp1 * (1 - (1 - (p : ℝ)) ^ (m - l)) :=
          mul_le_mul_of_nonneg_right hih (by linarith [pow_le_one₀ hq0 hq1 (n := m - l)])
      _ = ∑ N : Matrix (Fin l) (Fin m) (ZMod 2),
            (if N.rank = l then (randomBinaryMatrixPMF l m p hp1 N).toReal else 0) *
              (1 - (1 - (p : ℝ)) ^ (m - l)) := by rw [fullRankProb, Finset.sum_mul]
      _ ≤ _ := Finset.sum_le_sum fun N _ => by
            by_cases hN : N.rank = l
            · simp only [hN, ↓reduceIte]
              exact mul_le_mul_of_nonneg_left (hrow_ge N hN) ENNReal.toReal_nonneg
            · simp [hN]

/-! ### Lemma 1 Formula, Counterexamples, and Sharp Repair -/

/-- The exponential expression appearing in Equation (113) / Equation (146) of `arXiv:2411.03974`:
`\exp(-q^{m+1}(q^{-l}-1)/p - s p^{\tilde{q} m + 1} q^{\tilde{p} m - 1} / (1 - s)^2)`
with `q = 1 - p`, `\tilde{p} = (1 + ε) p`, `\tilde{q} = 1 - \tilde{p}`, and
`s = (p q)^{\tilde{q}}`. -/
noncomputable def lemma1ExpBound (l m : ℕ) (p ε : ℝ) : ℝ :=
  let q := 1 - p
  let pt := (1 + ε) * p
  let qt := 1 - pt
  let s := (p * q) ^ qt
  Real.exp (-(q ^ (m + 1) * (q ^ (-(l : ℤ)) - 1) / p) -
    s * p ^ (qt * (m : ℝ) + 1) * q ^ (pt * (m : ℝ) - 1) / (1 - s) ^ 2)

/-- Elementary geometric-sum identity:
`\sum_{r=0}^{l-1} q^{m-r} = q^{m+1}(q^{-l} - 1) / p` for `q = 1 - p`, `p ≠ 0`, `q ≠ 0`, `l ≤ m`. -/
theorem sum_geom_pow_sub_eq {l m : ℕ} (hlm : l ≤ m) {p : ℝ} (hp0 : p ≠ 0) (hq0 : 1 - p ≠ 0) :
    ∑ r ∈ Finset.range l, (1 - p) ^ (m - r) =
      (1 - p) ^ (m + 1) * ((1 - p) ^ (-(l : ℤ)) - 1) / p := by
  set q : ℝ := 1 - p
  have hterm : ∀ r ∈ Finset.range l, q ^ (m - r) = q ^ m * (q⁻¹) ^ r := by
    intro r hr
    have hrm : r ≤ m := (Finset.mem_range.mp hr).le.trans hlm
    rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero r hq0), ← pow_add,
      Nat.sub_add_cancel hrm]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, geom_sum_eq]
  · have hqinv : q⁻¹ - 1 = p / q := by field_simp [hq0]; ring
    rw [inv_pow, ← zpow_natCast q l, ← _root_.zpow_neg, hqinv]
    field_simp [hp0, hq0]
    rw [pow_succ]; ring
  · intro h
    have hq1 : q = 1 := inv_eq_one.mp h
    exact hp0 (by linarith [show 1 - p = 1 from hq1])

/-- Algebraic quadratic upper bound on `exp(-x)` for all `x ≥ 0`: `exp(-x) ≤ 1 - x + x^2 / 2`. -/
theorem exp_neg_le_one_sub_add_half_sq {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have hsum : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    have h := Real.sum_le_exp_of_nonneg hx 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hpos : 0 < 1 + x + x ^ 2 / 2 := by positivity
  have hinv : Real.exp (-x) ≤ (1 + x + x ^ 2 / 2)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hpos hsum
  have hprod : (1 + x + x ^ 2 / 2)⁻¹ ≤ 1 - x + x ^ 2 / 2 := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith [sq_nonneg (x ^ 2)]
  exact hinv.trans hprod

/-- Auxiliary bound `1 / 4 ≤ 1` in `ℝ≥0` used in the Lemma 1 counterexamples. -/
private theorem quarter_le_one : (1 / 4 : ℝ≥0) ≤ 1 := by
  rw [← NNReal.coe_le_coe]
  norm_num

/-- **Counterexample 1 to literal Lemma 1 (Equation 113 `≤` sign typo)**:
Equation (113) prints `p_l ≤ lemma1ExpBound l m p ε` despite the prose saying "lower bounded by".
At `l = 2, m = 20, p = 1/4, ε = 1/2`, the exact full-rank probability strictly exceeds
`lemma1ExpBound 2 20 (1/4) (1/2)`. -/
theorem lemma1_eq_le_counterexample :
    ∃ (l m : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (ε : ℝ),
      l = 2 ∧ m = 20 ∧ p = 1 / 4 ∧ ε = 1 / 2 ∧
      lemma1ExpBound l m p ε < fullRankProb l m p hp := by
  refine ⟨2, 20, 1 / 4, quarter_le_one, 1 / 2, rfl, rfl, rfl, rfl, ?_⟩
  rw [show ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 by norm_num]
  have hlb := fullRankProb_ge_one_sub_parity_sum 2 20 (1 / 4 : ℝ≥0) quarter_le_one
  have hsum_eval : ∑ w ∈ Finset.Icc 1 2,
      (Nat.choose 2 w : ℝ) * ((1 + (1 - 2 * ((1 / 4 : ℝ≥0) : ℝ)) ^ w) / 2) ^ 20 =
      2 * (3 / 4 : ℝ) ^ 20 + (5 / 8 : ℝ) ^ 20 := by
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    norm_num [Nat.choose]
  rw [hsum_eval] at hlb
  have hA : (1 - (1 / 4 : ℝ)) ^ (20 + 1) * ((1 - (1 / 4 : ℝ)) ^ (-((2 : ℕ) : ℤ)) - 1) /
      (1 / 4 : ℝ) = (7 / 3 : ℝ) * (3 / 4 : ℝ) ^ 20 := by
    norm_num
  have hterm2_nonneg : 0 ≤
      ((1 / 4 * (1 - 1 / 4 : ℝ)) ^ (1 - (1 + 1 / 2 : ℝ) * (1 / 4))) *
        (1 / 4 : ℝ) ^ ((1 - (1 + 1 / 2 : ℝ) * (1 / 4)) * ((20 : ℕ) : ℝ) + 1) *
        (1 - 1 / 4 : ℝ) ^ ((1 + 1 / 2 : ℝ) * (1 / 4) * ((20 : ℕ) : ℝ) - 1) /
        (1 - ((1 / 4 * (1 - 1 / 4 : ℝ)) ^ (1 - (1 + 1 / 2 : ℝ) * (1 / 4)))) ^ 2 := by
    positivity
  have hle_expA : lemma1ExpBound 2 20 (1 / 4) (1 / 2) ≤
      Real.exp (-((7 / 3 : ℝ) * (3 / 4 : ℝ) ^ 20)) := by
    unfold lemma1ExpBound
    dsimp only
    rw [hA]
    exact Real.exp_le_exp.mpr (by linarith)
  have hexp_ub :=
    exp_neg_le_one_sub_add_half_sq (x := (7 / 3 : ℝ) * (3 / 4 : ℝ) ^ 20) (by positivity)
  have hnum : 1 - (7 / 3 : ℝ) * (3 / 4 : ℝ) ^ 20 + ((7 / 3 : ℝ) * (3 / 4 : ℝ) ^ 20) ^ 2 / 2 <
      1 - (2 * (3 / 4 : ℝ) ^ 20 + (5 / 8 : ℝ) ^ 20) := by
    norm_num
  linarith

/-- **Counterexample 2 to Lemma 1 (Equation 146 `≥` lower bound fails at `l = 1`)**:
At `l = 1, m = 20, p = 1/4, ε = 1/2`, the exact full-rank probability is `1 - (3/4)^20`, which is
strictly smaller than `lemma1ExpBound 1 20 (1/4) (1/2)`. -/
theorem lemma1_ge_l_eq_one_counterexample :
    ∃ (l m : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (ε : ℝ),
      l = 1 ∧ m = 20 ∧ p = 1 / 4 ∧ ε = 1 / 2 ∧
      fullRankProb l m p hp < lemma1ExpBound l m p ε := by
  refine ⟨1, 20, 1 / 4, quarter_le_one, 1 / 2, rfl, rfl, rfl, rfl, ?_⟩
  rw [show ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 by norm_num]
  rw [fullRankProb_one]
  set x : ℝ := (3 / 4 : ℝ) ^ 20
  have hA : (1 - (1 / 4 : ℝ)) ^ (20 + 1) * ((1 - (1 / 4 : ℝ)) ^ (-((1 : ℕ) : ℤ)) - 1) /
      (1 / 4 : ℝ) = x := by
    simp only [x]; norm_num
  set u : ℝ := x + x ^ 2 / 3
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := by simp only [u, x]; norm_num
  have hexp_u := Real.exp_bound' hu0 hu1 (n := 3) (by norm_num)
  have hmul_lt : (1 - x) * Real.exp u < 1 := by
    have hpoly : (1 - x) * ((∑ k ∈ Finset.range 3, u ^ k / k.factorial) +
        u ^ 3 * (3 + 1) / (Nat.factorial 3 * 3)) < 1 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        u, x]
      norm_num
    have h1x : 0 ≤ 1 - x := by simp only [x]; norm_num
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hexp_u h1x) hpoly
  have hlt : 1 - x < Real.exp (-x - x ^ 2 / 3) := by
    have hneg : -x - x ^ 2 / 3 = -u := by ring
    rw [hneg, Real.exp_neg, inv_eq_one_div, lt_div_iff₀ (Real.exp_pos u)]
    exact hmul_lt
  set s : ℝ := (1 / 4 * (1 - 1 / 4 : ℝ)) ^ (1 - (1 + 1 / 2 : ℝ) * (1 / 4))
  have hs_eq : s = (3 / 16 : ℝ) ^ (5 / 8 : ℝ) := by simp only [s]; norm_num
  have hs_pos : 0 < s := by rw [hs_eq]; positivity
  have hs_le : s ≤ (1 / 2 : ℝ) := by
    rw [hs_eq]
    have hpow : ((3 / 16 : ℝ) ^ (5 / 8 : ℝ)) ^ (8 : ℕ) ≤ (1 / 2 : ℝ) ^ (8 : ℕ) := by
      rw [← Real.rpow_natCast ((3 / 16 : ℝ) ^ (5 / 8 : ℝ)) 8,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 16)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : (8 : ℕ) ≠ 0) (by norm_num) hpow
  have h1s : (1 / 4 : ℝ) ≤ (1 - s) ^ 2 := by nlinarith
  have hp_pow : (1 / 4 : ℝ) ^ ((1 - (1 + 1 / 2 : ℝ) * (1 / 4)) * ((20 : ℕ) : ℝ) + 1) ≤
      (1 / 4 : ℝ) ^ 13 := by
    have hexp : (1 - (1 + 1 / 2 : ℝ) * (1 / 4)) * ((20 : ℕ) : ℝ) + 1 = (13.5 : ℝ) := by norm_num
    rw [hexp, ← Real.rpow_natCast (1 / 4 : ℝ) 13]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
  have hq_pow : (1 - 1 / 4 : ℝ) ^ ((1 + 1 / 2 : ℝ) * (1 / 4) * ((20 : ℕ) : ℝ) - 1) ≤
      (3 / 4 : ℝ) ^ 6 := by
    have hexp : (1 + 1 / 2 : ℝ) * (1 / 4) * ((20 : ℕ) : ℝ) - 1 = (6.5 : ℝ) := by norm_num
    rw [show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num, hexp, ← Real.rpow_natCast (3 / 4 : ℝ) 6]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
  have hterm2_le :
      s * (1 / 4 : ℝ) ^ ((1 - (1 + 1 / 2 : ℝ) * (1 / 4)) * ((20 : ℕ) : ℝ) + 1) *
        (1 - 1 / 4 : ℝ) ^ ((1 + 1 / 2 : ℝ) * (1 / 4) * ((20 : ℕ) : ℝ) - 1) / (1 - s) ^ 2 ≤
      x ^ 2 / 3 := by
    have hnum_le : s * (1 / 4 : ℝ) ^ ((1 - (1 + 1 / 2 : ℝ) * (1 / 4)) * ((20 : ℕ) : ℝ) + 1) *
        (1 - 1 / 4 : ℝ) ^ ((1 + 1 / 2 : ℝ) * (1 / 4) * ((20 : ℕ) : ℝ) - 1) ≤
        (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ 13 * (3 / 4 : ℝ) ^ 6 := by
      gcongr
    calc
      s * (1 / 4 : ℝ) ^ ((1 - (1 + 1 / 2 : ℝ) * (1 / 4)) * ((20 : ℕ) : ℝ) + 1) *
          (1 - 1 / 4 : ℝ) ^ ((1 + 1 / 2 : ℝ) * (1 / 4) * ((20 : ℕ) : ℝ) - 1) / (1 - s) ^ 2
        ≤ ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ 13 * (3 / 4 : ℝ) ^ 6) / (1 / 4 : ℝ) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) h1s
      _ ≤ x ^ 2 / 3 := by simp only [x]; norm_num
  have hlhs : 1 - (1 - ((1 / 4 : ℝ≥0) : ℝ)) ^ 20 = 1 - x := by simp only [x]; norm_num
  rw [hlhs]
  refine lt_of_lt_of_le hlt ?_
  unfold lemma1ExpBound
  dsimp only
  rw [hA]
  refine Real.exp_le_exp.mpr ?_
  change -x - x ^ 2 / 3 ≤ -x - s * _ * _ / (1 - s) ^ 2
  linarith [hterm2_le]

private theorem exp_neg_one_le_two_fifths : Real.exp (-1) ≤ 2 / 5 := by
  have hexp1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    exact h
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
  linarith

private theorem parity_ratio_le_exp_small_w {p : ℝ} (hp0 : 0 < p) (hp14 : p ≤ 1 / 4)
    {w : ℕ} (hw2 : 2 ≤ w) (hwp : (w : ℝ) * p ≤ 1 / 2) :
    ((1 + (1 - 2 * p) ^ w) / 2) / (1 - p) ≤ Real.exp (-(1 / 10 : ℝ) * (w : ℝ) * p) := by
  have hq_pos : 0 < 1 - p := by linarith
  have h12p : 0 ≤ 1 - 2 * p := by linarith
  have hw_real : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw2
  have h12p_pow : (1 - 2 * p) ^ w ≤ Real.exp (-(2 * (w : ℝ) * p)) := by
    have hbase : 1 - 2 * p ≤ Real.exp (-(2 * p)) := by
      have := Real.add_one_le_exp (-(2 * p)); linarith
    calc
      (1 - 2 * p) ^ w ≤ (Real.exp (-(2 * p))) ^ w := pow_le_pow_left₀ h12p hbase w
      _ = Real.exp (-(2 * (w : ℝ) * p)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hconv : Real.exp (-(2 * (w : ℝ) * p)) ≤ 1 - (3 / 5 : ℝ) * (2 * (w : ℝ) * p) := by
    set x : ℝ := 2 * (w : ℝ) * p
    have hx0 : 0 ≤ x := by positivity
    have hcx := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
      (show 0 ≤ 1 - x by linarith) hx0 (by ring : (1 - x) + x = 1)
    simp only [smul_eq_mul, mul_zero, mul_neg_one, zero_add, Real.exp_zero, mul_one] at hcx
    have hmul : x * Real.exp (-1) ≤ x * (2 / 5) :=
      mul_le_mul_of_nonneg_left exp_neg_one_le_two_fifths hx0
    linarith
  have hnum : (1 + (1 - 2 * p) ^ w) / 2 ≤ 1 - (3 / 5 : ℝ) * (w : ℝ) * p := by linarith
  have hlin : (1 - (3 / 5 : ℝ) * (w : ℝ) * p) / (1 - p) ≤ 1 - (1 / 10 : ℝ) * (w : ℝ) * p := by
    rw [div_le_iff₀ hq_pos]
    have h2p : p ≤ (1 / 2 : ℝ) * (w : ℝ) * p := by nlinarith
    have hsq : 0 ≤ (1 / 10 : ℝ) * (w : ℝ) * p ^ 2 := by positivity
    nlinarith
  calc
    ((1 + (1 - 2 * p) ^ w) / 2) / (1 - p)
      ≤ (1 - (3 / 5 : ℝ) * (w : ℝ) * p) / (1 - p) := div_le_div_of_nonneg_right hnum hq_pos.le
    _ ≤ 1 - (1 / 10 : ℝ) * (w : ℝ) * p := hlin
    _ ≤ Real.exp (-(1 / 10 : ℝ) * (w : ℝ) * p) := by
      have := Real.add_one_le_exp (-(1 / 10 : ℝ) * (w : ℝ) * p); linarith

private theorem parity_ratio_le_const_large_w {p : ℝ} (hp0 : 0 < p) (hp14 : p ≤ 1 / 4)
    {w : ℕ} (hwp : 1 / 2 < (w : ℝ) * p) :
    ((1 + (1 - 2 * p) ^ w) / 2) / (1 - p) ≤ 14 / 15 := by
  have hq_ge : (3 / 4 : ℝ) ≤ 1 - p := by linarith
  have h12p : 0 ≤ 1 - 2 * p := by linarith
  have hpow : (1 - 2 * p) ^ w ≤ 2 / 5 := by
    have hbase : 1 - 2 * p ≤ Real.exp (-(2 * p)) := by
      have := Real.add_one_le_exp (-(2 * p)); linarith
    calc
      (1 - 2 * p) ^ w ≤ (Real.exp (-(2 * p))) ^ w := pow_le_pow_left₀ h12p hbase w
      _ = Real.exp (-(2 * (w : ℝ) * p)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 2 / 5 := exp_neg_one_le_two_fifths
  calc
    ((1 + (1 - 2 * p) ^ w) / 2) / (1 - p) ≤ (7 / 10 : ℝ) / (3 / 4 : ℝ) :=
      div_le_div₀ (by norm_num) (by linarith) (by norm_num) hq_ge
    _ = 14 / 15 := by norm_num

private theorem two_pow_mul_ratio_le_exp {l m : ℕ} (hml : 20 * l ≤ m) :
    (2 : ℝ) ^ l * (14 / 15 : ℝ) ^ m ≤ Real.exp (-(1 / 40 : ℝ) * (m : ℝ)) := by
  have hconst : (2 : ℝ) * (14 / 15 : ℝ) ^ 20 ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have he1 : Real.exp 1 < 2.89 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 17 / 10 := by
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hinv : (10 / 17 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
      linarith
    have hnum : (2 : ℝ) * (14 / 15 : ℝ) ^ 20 ≤ 10 / 17 := by norm_num
    linarith
  have h1415_le : (14 / 15 : ℝ) ≤ Real.exp (-(1 / 40 : ℝ)) := by
    have h := Real.add_one_le_exp (-(1 / 40 : ℝ))
    rw [Real.exp_neg] at h
    have hinv : (39 / 40 : ℝ) ≤ (Real.exp (1 / 40 : ℝ))⁻¹ := by linarith
    rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at hinv
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    linarith
  have hsplit_m : m = 20 * l + (m - 20 * l) := (Nat.add_sub_of_le hml).symm
  calc
    (2 : ℝ) ^ l * (14 / 15 : ℝ) ^ m
      = ((2 : ℝ) * (14 / 15 : ℝ) ^ 20) ^ l * (14 / 15 : ℝ) ^ (m - 20 * l) := by
        conv_lhs => rw [hsplit_m]
        rw [pow_add, pow_mul, mul_pow, mul_assoc]
    _ ≤ (Real.exp (-(1 / 2 : ℝ))) ^ l * (Real.exp (-(1 / 40 : ℝ))) ^ (m - 20 * l) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hconst _)
          (pow_le_pow_left₀ (by norm_num) h1415_le _) (by positivity) (by positivity)
    _ = Real.exp (-(1 / 40 : ℝ) * (m : ℝ)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        have hcast : ((m - 20 * l : ℕ) : ℝ) = (m : ℝ) - 20 * (l : ℝ) := by
          rw [Nat.cast_sub hml]; push_cast; ring
        rw [hcast]; ring

private theorem parity_tail_bound {l m : ℕ} {p : ℝ} (hl2 : 2 ≤ l) (hml : 20 * l ≤ m)
    (hp0 : 0 < p) (hp14 : p ≤ 1 / 4)
    (hsm1 : (l : ℝ) * Real.exp (-(1 / 10 : ℝ) * ((m : ℝ) * p)) ≤ 1 / 2)
    (hsm2 : 2 * ((l : ℝ) * Real.exp (-(1 / 10 : ℝ) * ((m : ℝ) * p))) ^ 2 ≤ p / 4)
    (hlg : Real.exp (-(1 / 40 : ℝ) * (m : ℝ)) ≤ p / 4) :
    ∑ w ∈ Finset.Icc 2 l,
        (Nat.choose l w : ℝ) * ((1 + (1 - 2 * p) ^ w) / 2) ^ m ≤
      (p / 2) * (1 - p) ^ m := by
  classical
  set q : ℝ := 1 - p
  have hq_pos : 0 < q := by linarith
  have hqpow_pos : 0 < q ^ m := pow_pos hq_pos _
  rw [← div_le_iff₀ hqpow_pos, Finset.sum_div]
  let S1 : Finset ℕ := (Finset.Icc 2 l).filter fun w : ℕ => (w : ℝ) * p ≤ 1 / 2
  let S2 : Finset ℕ := (Finset.Icc 2 l).filter fun w : ℕ => ¬((w : ℝ) * p ≤ 1 / 2)
  have hsplit_sum : (∑ w ∈ Finset.Icc 2 l,
      (Nat.choose l w : ℝ) * ((1 + (1 - 2 * p) ^ w) / 2) ^ m / q ^ m) =
      (∑ w ∈ S1, (Nat.choose l w : ℝ) * (((1 + (1 - 2 * p) ^ w) / 2) / q) ^ m) +
      (∑ w ∈ S2, (Nat.choose l w : ℝ) * (((1 + (1 - 2 * p) ^ w) / 2) / q) ^ m) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 l)
      (fun w : ℕ => (w : ℝ) * p ≤ 1 / 2)]
    congr 1 <;> refine Finset.sum_congr rfl fun w _ => by rw [mul_div_assoc, ← div_pow]
  rw [hsplit_sum]
  set r : ℝ := (l : ℝ) * Real.exp (-(1 / 10 : ℝ) * ((m : ℝ) * p))
  have hr0 : 0 ≤ r := by positivity
  have hS1 : ∑ w ∈ S1, (Nat.choose l w : ℝ) * (((1 + (1 - 2 * p) ^ w) / 2) / q) ^ m ≤ p / 4 := by
    have hterm1 : ∀ w ∈ S1,
        (Nat.choose l w : ℝ) * (((1 + (1 - 2 * p) ^ w) / 2) / q) ^ m ≤ r ^ w := by
      intro w hw
      have hw2 : 2 ≤ w := (Finset.mem_Icc.mp (Finset.mem_filter.mp hw).1).1
      have hwp := (Finset.mem_filter.mp hw).2
      have hch : (Nat.choose l w : ℝ) ≤ (l : ℝ) ^ w := by exact_mod_cast Nat.choose_le_pow l w
      have hrat := parity_ratio_le_exp_small_w hp0 hp14 hw2 hwp
      have hrat0 : 0 ≤ ((1 + (1 - 2 * p) ^ w) / 2) / q := by
        have : 0 ≤ 1 - 2 * p := by linarith
        positivity
      have hpow_rat : (((1 + (1 - 2 * p) ^ w) / 2) / q) ^ m ≤
          (Real.exp (-(1 / 10 : ℝ) * ((m : ℝ) * p))) ^ w := by
        calc
          (((1 + (1 - 2 * p) ^ w) / 2) / q) ^ m
            ≤ (Real.exp (-(1 / 10 : ℝ) * (w : ℝ) * p)) ^ m := pow_le_pow_left₀ hrat0 hrat _
          _ = (Real.exp (-(1 / 10 : ℝ) * ((m : ℝ) * p))) ^ w := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; ring
      calc
        (Nat.choose l w : ℝ) * (((1 + (1 - 2 * p) ^ w) / 2) / q) ^ m
          ≤ (l : ℝ) ^ w * (Real.exp (-(1 / 10 : ℝ) * ((m : ℝ) * p))) ^ w :=
            mul_le_mul hch hpow_rat (pow_nonneg hrat0 _) (by positivity)
        _ = r ^ w := by rw [← mul_pow]
    have hgeom : ∑ w ∈ S1, r ^ w ≤ 2 * r ^ 2 := by
      have h1 : ∑ w ∈ S1, r ^ w ≤ ∑ w ∈ Finset.Icc 2 l, r ^ w :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          pow_nonneg hr0 _
      have h2 : ∑ w ∈ Finset.Icc 2 l, r ^ w = r ^ 2 * ∑ k ∈ Finset.range (l - 1), r ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun w => w - 2) ?_ ?_ ?_ ?_
        · intro w hw; rw [Finset.mem_range]; have := Finset.mem_Icc.mp hw; omega
        · intro a ha b hb hab
          dsimp only at hab
          have ha' := (Finset.mem_Icc.mp ha).1; have hb' := (Finset.mem_Icc.mp hb).1; omega
        · intro k hk; have hk' := Finset.mem_range.mp hk
          refine ⟨k + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          dsimp only; omega
        · intro w hw; have hw2 := (Finset.mem_Icc.mp hw).1
          rw [← pow_add, show 2 + (w - 2) = w by omega]
      have h3 : ∑ k ∈ Finset.range (l - 1), r ^ k ≤ 2 := by
        rw [geom_sum_eq (by linarith : r ≠ 1)]
        have hneg : (r ^ (l - 1) - 1) / (r - 1) = (1 - r ^ (l - 1)) / (1 - r) := by
          have h1' : r - 1 ≠ 0 := by linarith
          have h2' : 1 - r ≠ 0 := by linarith
          field_simp [h1', h2']; ring
        rw [hneg, div_le_iff₀ (by linarith : 0 < 1 - r)]
        linarith [pow_nonneg hr0 (l - 1)]
      nlinarith [sq_nonneg r]
    exact (Finset.sum_le_sum hterm1).trans (hgeom.trans hsm2)
  have hS2 : ∑ w ∈ S2, (Nat.choose l w : ℝ) * (((1 + (1 - 2 * p) ^ w) / 2) / q) ^ m ≤ p / 4 := by
    have hterm2 : ∀ w ∈ S2, (Nat.choose l w : ℝ) * (((1 + (1 - 2 * p) ^ w) / 2) / q) ^ m ≤
        (Nat.choose l w : ℝ) * (14 / 15 : ℝ) ^ m := by
      intro w hw
      have hwp : 1 / 2 < (w : ℝ) * p := lt_of_not_ge (Finset.mem_filter.mp hw).2
      have hrat0 : 0 ≤ ((1 + (1 - 2 * p) ^ w) / 2) / q := by
        have : 0 ≤ 1 - 2 * p := by linarith
        positivity
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hrat0 (parity_ratio_le_const_large_w hp0 hp14 hwp) _) (Nat.cast_nonneg _)
    have hsum_ch : ∑ w ∈ S2, (Nat.choose l w : ℝ) ≤ (2 : ℝ) ^ l := by
      have hsub : S2 ⊆ Finset.range (l + 1) := fun w hw => by
        rw [Finset.mem_range]
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hw).1).2
        omega
      calc
        ∑ w ∈ S2, (Nat.choose l w : ℝ)
          ≤ ∑ w ∈ Finset.range (l + 1), (Nat.choose l w : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
        _ = (2 : ℝ) ^ l := by exact_mod_cast Nat.sum_range_choose l
    calc
      ∑ w ∈ S2, (Nat.choose l w : ℝ) * (((1 + (1 - 2 * p) ^ w) / 2) / q) ^ m
        ≤ (∑ w ∈ S2, (Nat.choose l w : ℝ)) * (14 / 15 : ℝ) ^ m := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm2
      _ ≤ (2 : ℝ) ^ l * (14 / 15 : ℝ) ^ m := mul_le_mul_of_nonneg_right hsum_ch (by positivity)
      _ ≤ Real.exp (-(1 / 40 : ℝ) * (m : ℝ)) := two_pow_mul_ratio_le_exp hml
      _ ≤ p / 4 := hlg
  linarith

private theorem eventually_mul_exp_neg_le {f : ℕ → ℝ} (hf : SuperLogReal f) (K : ℕ) (d : ℕ)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ((K : ℝ) * ((n : ℝ) + 1) ^ d) * Real.exp (-f n) ≤ c := by
  have hpoly : Cslib.PolynomiallyBounded (fun n => K * (n + 1) ^ d) := by
    rw [Cslib.polynomiallyBounded_iff_le]
    exact ⟨K, d, fun _ => le_rfl⟩
  have hneg := negligible_poly_mul_exp_neg hpoly hf
  rcases (Cslib.Crypto.negligible_iff _).mp hneg 0 (Real.toNNReal c)
    (Real.toNNReal_pos.mpr hc) with ⟨N, hN⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  have hlt := hN n hn
  simp only [pow_zero, one_mul] at hlt
  have hcoe : (((K * (n + 1) ^ d : ℕ) : ℝ≥0) * Real.toNNReal (Real.exp (-f n)) : ℝ) <
      (Real.toNNReal c : ℝ) := by exact_mod_cast hlt
  rw [Real.coe_toNNReal c hc.le] at hcoe
  simpa [Real.coe_toNNReal _ (Real.exp_pos _).le] using hcoe.le

/-- **Sharp Repaired Lemma 1 (`\label{thm:full-rank-prob}`, Eq. (146))**:
For an `l(n) × m(n)` random binary matrix over `\mathbb{F}_2` with i.i.d. `Bernoulli(p(n))`
entries where `l(n) ≥ 2` is polynomially bounded, `p(n) ∈ (0, 1/4]` is inverse-polynomially lower
bounded, `m(n) ≥ 20 * l(n)` (capturing `m ≫ l`), `m(n) * p(n) = ω(log n)`, and `0 < ε < 1`:
1. The exact exponential lower bound of Equation (146) holds unconditionally for all sufficiently
   large `n` (with zero failure probability).
2. The rank-deficiency probability `1 - p_{l(n)}` is `Cslib.Crypto.Negligible` in `n`. -/
theorem lemma1_fullRankProb_ge_exp {l m : ℕ → ℕ} {p : ℕ → ℝ≥0} {ε : ℝ}
    (hp_pos : ∀ n, 0 < (p n : ℝ))
    (hp_le : ∀ n, (p n : ℝ) ≤ 1 / 4)
    (hp_invPoly : ∃ d : ℕ, ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1)⁻¹ ^ d ≤ (p n : ℝ))
    (hl_ge2 : ∀ᶠ n : ℕ in atTop, 2 ≤ l n)
    (hl_poly : Cslib.PolynomiallyBounded l)
    (hm_gg_l : ∀ᶠ n : ℕ in atTop, 20 * l n ≤ m n)
    (hmp : SuperLogReal (fun n => (m n : ℝ) * (p n : ℝ)))
    (hε : 0 < ε ∧ ε < 1) :
    (∀ᶠ n : ℕ in atTop,
      lemma1ExpBound (l n) (m n) (p n) ε ≤
        fullRankProb (l n) (m n) (p n) (by exact_mod_cast (hp_le n).trans (by norm_num))) ∧
    Cslib.Crypto.Negligible (fun n =>
      Real.toNNReal (1 - fullRankProb (l n) (m n) (p n)
        (by exact_mod_cast (hp_le n).trans (by norm_num)))) := by
  have hp1 : ∀ n, p n ≤ 1 := fun n => by exact_mod_cast (hp_le n).trans (by norm_num)
  rcases hp_invPoly with ⟨dp, hdp⟩
  rcases (Cslib.polynomiallyBounded_iff_le.mp hl_poly) with ⟨cl, dl, hcl⟩
  have hm_super : SuperLogReal (fun n => (m n : ℝ)) :=
    (hmp.const_mul (by norm_num : (0 : ℝ) < 4)).mono (Eventually.of_forall fun n => by
      have := hp_le n; nlinarith)
  have h1 := eventually_mul_exp_neg_le (hmp.const_mul (by norm_num : (0 : ℝ) < 1 / 10))
    cl dl (by norm_num : (0 : ℝ) < 1 / 2)
  have h2 := eventually_mul_exp_neg_le (hmp.const_mul (by norm_num : (0 : ℝ) < 1 / 5))
    (cl ^ 2) (2 * dl + dp) (by norm_num : (0 : ℝ) < 1 / 8)
  have h3 := eventually_mul_exp_neg_le (hm_super.const_mul (by norm_num : (0 : ℝ) < 1 / 40))
    1 dp (by norm_num : (0 : ℝ) < 1 / 4)
  have h4 := eventually_mul_exp_neg_le (hmp.const_mul (by norm_num : (0 : ℝ) < 3 / 4))
    1 dp (by norm_num : (0 : ℝ) < 1 / 2)
  have h5 := eventually_mul_exp_neg_le (hmp.const_mul (by norm_num : (0 : ℝ) < 3 / 4))
    (4 * cl ^ 2) (2 * dl + dp) (by norm_num : (0 : ℝ) < 1)
  have hmain : ∀ᶠ n : ℕ in atTop,
      lemma1ExpBound (l n) (m n) (p n) ε ≤ fullRankProb (l n) (m n) (p n) (hp1 n) ∧
      1 - fullRankProb (l n) (m n) (p n) (hp1 n) ≤
        Real.exp (-(3 / 4 : ℝ) * ((m n : ℝ) * (p n : ℝ))) / (p n : ℝ) := by
    filter_upwards [hl_ge2, hm_gg_l, hdp, h1, h2, h3, h4, h5]
      with n hl2 hml hp_lb he1 he2 he3 he4 he5
    set pn : ℝ := (p n : ℝ)
    set qn : ℝ := 1 - pn
    have hpn0 : 0 < pn := hp_pos n
    have hpn14 : pn ≤ 1 / 4 := hp_le n
    have hqn_pos : 0 < qn := by linarith
    have hlm : l n ≤ m n := by omega
    have hpos_d : (0 : ℝ) < ((n : ℝ) + 1) ^ dp := by positivity
    have hl_le : (l n : ℝ) ≤ (cl : ℝ) * ((n : ℝ) + 1) ^ dl := by exact_mod_cast hcl n
    have hsm1 : (l n : ℝ) * Real.exp (-(1 / 10 : ℝ) * ((m n : ℝ) * pn)) ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_right hl_le
        (Real.exp_pos (-(1 / 10 : ℝ) * ((m n : ℝ) * pn))).le
      have he1' : (cl : ℝ) * ((n : ℝ) + 1) ^ dl *
          Real.exp (-(1 / 10 : ℝ) * ((m n : ℝ) * pn)) ≤ 1 / 2 := by
        simpa [neg_mul] using he1
      exact this.trans he1'
    have hsm2 : 2 * ((l n : ℝ) * Real.exp (-(1 / 10 : ℝ) * ((m n : ℝ) * pn))) ^ 2 ≤ pn / 4 := by
      have hsq : ((l n : ℝ) * Real.exp (-(1 / 10 : ℝ) * ((m n : ℝ) * pn))) ^ 2 *
          ((n : ℝ) + 1) ^ dp ≤ 1 / 8 := by
        have hlexp : (Real.exp (-(1 / 10 : ℝ) * ((m n : ℝ) * pn))) ^ 2 =
            Real.exp (-(1 / 5 : ℝ) * ((m n : ℝ) * pn)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        have hle2 : ((l n : ℝ) * Real.exp (-(1 / 10 : ℝ) * ((m n : ℝ) * pn))) ^ 2 *
            ((n : ℝ) + 1) ^ dp ≤
            ((cl ^ 2 : ℕ) : ℝ) * ((n : ℝ) + 1) ^ (2 * dl + dp) *
              Real.exp (-(1 / 5 : ℝ) * ((m n : ℝ) * pn)) := by
          rw [mul_pow, hlexp, pow_add, pow_mul', Nat.cast_pow]
          have hlsq : (l n : ℝ) ^ 2 ≤ (cl : ℝ) ^ 2 * (((n : ℝ) + 1) ^ dl) ^ 2 := by
            have := pow_le_pow_left₀ (Nat.cast_nonneg _) hl_le 2
            rwa [mul_pow] at this
          have hmul := mul_le_mul_of_nonneg_right hlsq (by positivity :
            0 ≤ Real.exp (-(1 / 5 : ℝ) * ((m n : ℝ) * pn)) * ((n : ℝ) + 1) ^ dp)
          linarith
        exact hle2.trans (by simpa [neg_mul] using he2)
      have hdiv : ((l n : ℝ) * Real.exp (-(1 / 10 : ℝ) * ((m n : ℝ) * pn))) ^ 2 ≤
          (1 / 8 : ℝ) * ((n : ℝ) + 1)⁻¹ ^ dp := by
        rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpos_d]
        exact hsq
      linarith only [hdiv, hp_lb]
    have hlg : Real.exp (-(1 / 40 : ℝ) * (m n : ℝ)) ≤ pn / 4 := by
      have he3' : ((n : ℝ) + 1) ^ dp * Real.exp (-(1 / 40 : ℝ) * (m n : ℝ)) ≤ 1 / 4 := by
        simpa [neg_mul] using he3
      have hdiv : Real.exp (-(1 / 40 : ℝ) * (m n : ℝ)) ≤ (1 / 4 : ℝ) * ((n : ℝ) + 1)⁻¹ ^ dp := by
        rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpos_d]
        linarith only [he3']
      linarith only [hdiv, hp_lb]
    have hA_half : Real.exp (-(3 / 4 : ℝ) * ((m n : ℝ) * pn)) / pn ≤ 1 / 2 := by
      have he4' : ((n : ℝ) + 1) ^ dp * Real.exp (-(3 / 4 : ℝ) * ((m n : ℝ) * pn)) ≤ 1 / 2 := by
        simpa [neg_mul] using he4
      rw [div_le_iff₀ hpn0]
      have hdiv : Real.exp (-(3 / 4 : ℝ) * ((m n : ℝ) * pn)) ≤
          (1 / 2 : ℝ) * ((n : ℝ) + 1)⁻¹ ^ dp := by
        rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpos_d]
        linarith only [he4']
      linarith only [hdiv, hp_lb]
    have hl2q : 4 * (l n : ℝ) ^ 2 * Real.exp (-(3 / 4 : ℝ) * ((m n : ℝ) * pn)) ≤ pn := by
      have hprod : 4 * (l n : ℝ) ^ 2 * Real.exp (-(3 / 4 : ℝ) * ((m n : ℝ) * pn)) *
          ((n : ℝ) + 1) ^ dp ≤ 1 := by
        have hlsq : (l n : ℝ) ^ 2 ≤ (cl : ℝ) ^ 2 * (((n : ℝ) + 1) ^ dl) ^ 2 := by
          have := pow_le_pow_left₀ (Nat.cast_nonneg _) hl_le 2
          rwa [mul_pow] at this
        have hle5 : 4 * (l n : ℝ) ^ 2 * Real.exp (-(3 / 4 : ℝ) * ((m n : ℝ) * pn)) *
            ((n : ℝ) + 1) ^ dp ≤
            ((4 * cl ^ 2 : ℕ) : ℝ) * ((n : ℝ) + 1) ^ (2 * dl + dp) *
              Real.exp (-(3 / 4 : ℝ) * ((m n : ℝ) * pn)) := by
          rw [pow_add, pow_mul']
          push_cast
          have hmul := mul_le_mul_of_nonneg_right hlsq (by positivity :
            0 ≤ 4 * Real.exp (-(3 / 4 : ℝ) * ((m n : ℝ) * pn)) * ((n : ℝ) + 1) ^ dp)
          linarith only [hmul]
        exact hle5.trans (by simpa [neg_mul] using he5)
      have hdiv : 4 * (l n : ℝ) ^ 2 * Real.exp (-(3 / 4 : ℝ) * ((m n : ℝ) * pn)) ≤
          ((n : ℝ) + 1)⁻¹ ^ dp := by
        rw [inv_pow, inv_eq_one_div, le_div_iff₀ hpos_d]; linarith only [hprod]
      exact hdiv.trans hp_lb
    -- Geometric sum `A` and its bounds.
    set A : ℝ := ∑ r ∈ Finset.range (l n), qn ^ (m n - r)
    have hA_eq : A = qn ^ (m n + 1) * (qn ^ (-(l n : ℤ)) - 1) / pn :=
      sum_geom_pow_sub_eq hlm hpn0.ne' hqn_pos.ne'
    have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun _ _ => pow_nonneg hqn_pos.le _
    have hA_ub : A ≤ Real.exp (-(3 / 4 : ℝ) * ((m n : ℝ) * pn)) / pn := by
      rw [hA_eq]
      have hnum_le : qn ^ (m n + 1) * (qn ^ (-(l n : ℤ)) - 1) ≤ qn ^ (m n + 1 - l n) := by
        have h1' : qn ^ (m n + 1) * qn ^ (-(l n : ℤ)) = qn ^ (m n + 1 - l n) := by
          rw [← zpow_natCast qn (m n + 1), ← zpow_add₀ hqn_pos.ne',
            ← zpow_natCast qn (m n + 1 - l n)]
          congr 1; omega
        nlinarith only [h1', pow_nonneg hqn_pos.le (m n + 1)]
      have hq_exp : qn ^ (m n + 1 - l n) ≤ Real.exp (-(3 / 4 : ℝ) * ((m n : ℝ) * pn)) := by
        have hbase : qn ≤ Real.exp (-pn) := by
          have := Real.add_one_le_exp (-pn); linarith only [this]
        have hexp_ge : (3 / 4 : ℝ) * (m n : ℝ) ≤ ((m n + 1 - l n : ℕ) : ℝ) := by
          have hnat : 3 * m n ≤ 4 * (m n + 1 - l n) := by omega
          have hreal : ((3 * m n : ℕ) : ℝ) ≤ ((4 * (m n + 1 - l n) : ℕ) : ℝ) := by
            exact_mod_cast hnat
          push_cast at hreal
          linarith only [hreal]
        calc
          qn ^ (m n + 1 - l n) ≤ (Real.exp (-pn)) ^ (m n + 1 - l n) :=
            pow_le_pow_left₀ hqn_pos.le hbase _
          _ = Real.exp (-(((m n + 1 - l n : ℕ) : ℝ) * pn)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-(3 / 4 : ℝ) * ((m n : ℝ) * pn)) :=
            Real.exp_le_exp.mpr (by nlinarith only [hexp_ge, hpn0])
      exact div_le_div_of_nonneg_right (hnum_le.trans hq_exp) hpn0.le
    have hA_le_half : A ≤ 1 / 2 := hA_ub.trans hA_half
    have hA_gap : pn * qn ^ (m n) ≤ A - (l n : ℝ) * qn ^ (m n) := by
      have hsplit : A = ∑ r ∈ Finset.range (l n), qn ^ (m n) * (qn⁻¹) ^ r := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrm : r ≤ m n := (Finset.mem_range.mp hr).le.trans hlm
        rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero r hqn_pos.ne'), ← pow_add,
          Nat.sub_add_cancel hrm]
      have hterm_ge : ∀ r ∈ Finset.range (l n), (if r = 1 then 1 + pn else 1) ≤ (qn⁻¹) ^ r := by
        intro r _
        by_cases hr1 : r = 1
        · subst hr1
          simp only [↓reduceIte, pow_one]
          rw [le_inv_comm₀ (by positivity : (0 : ℝ) < 1 + pn) hqn_pos, inv_eq_one_div,
            le_div_iff₀ (by positivity : (0 : ℝ) < 1 + pn)]
          nlinarith only [hpn0]
        · simp only [hr1, ↓reduceIte]
          exact one_le_pow₀ ((one_le_inv₀ hqn_pos).mpr (by linarith only [hpn0]))
      have hsum_ge : (l n : ℝ) + pn ≤ ∑ r ∈ Finset.range (l n), (qn⁻¹) ^ r := by
        have h1' : ∑ r ∈ Finset.range (l n), (if r = 1 then (1 : ℝ) + pn else 1) =
            (l n : ℝ) + pn := by
          have hmem1 : 1 ∈ Finset.range (l n) := Finset.mem_range.mpr (by omega)
          have hrew : ∀ r : ℕ, (if r = 1 then (1 : ℝ) + pn else 1) =
              1 + if r = 1 then pn else 0 := fun r => by split_ifs <;> ring
          simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            mul_one, Finset.sum_ite_eq']
          simp [hmem1]
        rw [← h1']; exact Finset.sum_le_sum hterm_ge
      rw [hsplit, ← Finset.mul_sum]
      nlinarith only [hsum_ge, pow_nonneg hqn_pos.le (m n)]
    have hA_sq_le : A ^ 2 / 2 ≤ (A - (l n : ℝ) * qn ^ (m n)) / 2 := by
      by_cases hcase : A ≤ 2 * (l n : ℝ) * qn ^ (m n)
      · have hqm_exp : qn ^ (m n) ≤ Real.exp (-(3 / 4 : ℝ) * ((m n : ℝ) * pn)) := by
          have hbase : qn ≤ Real.exp (-pn) := by
            have := Real.add_one_le_exp (-pn); linarith only [this]
          calc
            qn ^ (m n) ≤ (Real.exp (-pn)) ^ (m n) := pow_le_pow_left₀ hqn_pos.le hbase _
            _ = Real.exp (-((m n : ℝ) * pn)) := by rw [← Real.exp_nat_mul]; congr 1; ring
            _ ≤ Real.exp (-(3 / 4 : ℝ) * ((m n : ℝ) * pn)) :=
              Real.exp_le_exp.mpr (by nlinarith only [hpn0, Nat.cast_nonneg (α := ℝ) (m n)])
        have hsq : A ^ 2 ≤ 4 * (l n : ℝ) ^ 2 * qn ^ (m n) * qn ^ (m n) := by
          have := pow_le_pow_left₀ hA_nonneg hcase 2
          linarith only [this, show (2 * (l n : ℝ) * qn ^ (m n)) ^ 2 =
            4 * (l n : ℝ) ^ 2 * qn ^ (m n) * qn ^ (m n) by ring]
        have hbound : 4 * (l n : ℝ) ^ 2 * qn ^ (m n) ≤ pn :=
          (mul_le_mul_of_nonneg_left hqm_exp (by positivity)).trans hl2q
        have hA2 : A ^ 2 ≤ pn * qn ^ (m n) :=
          hsq.trans (mul_le_mul_of_nonneg_right hbound (pow_nonneg hqn_pos.le (m n)))
        linarith only [hA2, hA_gap]
      · push Not at hcase
        nlinarith only [hcase, hA_nonneg, hA_le_half]
    have htail : ∑ w ∈ Finset.Icc 2 (l n),
        (Nat.choose (l n) w : ℝ) * ((1 + (1 - 2 * pn) ^ w) / 2) ^ (m n) ≤
        (pn / 2) * qn ^ (m n) :=
      parity_tail_bound hl2 hml hpn0 hpn14 hsm1 hsm2 hlg
    have hpar := fullRankProb_ge_one_sub_parity_sum (l n) (m n) (p n) (hp1 n)
    have hIcc_split : ∑ w ∈ Finset.Icc 1 (l n),
        (Nat.choose (l n) w : ℝ) * ((1 + (1 - 2 * pn) ^ w) / 2) ^ (m n) =
        (l n : ℝ) * qn ^ (m n) +
        ∑ w ∈ Finset.Icc 2 (l n),
          (Nat.choose (l n) w : ℝ) * ((1 + (1 - 2 * pn) ^ w) / 2) ^ (m n) := by
      have h1_mem : 1 ∈ Finset.Icc 1 (l n) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have herase : (Finset.Icc 1 (l n)).erase 1 = Finset.Icc 2 (l n) := by
        ext w; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      rw [← Finset.add_sum_erase _ _ h1_mem, herase]
      congr 1
      simp only [Nat.choose_one_right, pow_one]
      rw [show (1 + (1 - 2 * pn)) / 2 = qn by ring]
    rw [hIcc_split] at hpar
    have hdenom_pos : 0 < 1 - ((pn * qn) ^ (1 - (1 + ε) * pn)) := by
      have hexp_pos : 0 < 1 - (1 + ε) * pn := by nlinarith [hε.1, hε.2, hpn0, hpn14]
      have hbase_lt : pn * qn < 1 := by nlinarith [hpn0, hpn14]
      have hpow_lt : (pn * qn) ^ (1 - (1 + ε) * pn) < 1 :=
        Real.rpow_lt_one (by positivity) hbase_lt hexp_pos
      linarith
    have hterm2_nonneg : 0 ≤
        ((pn * qn) ^ (1 - (1 + ε) * pn)) *
          pn ^ ((1 - (1 + ε) * pn) * (m n : ℝ) + 1) *
          qn ^ ((1 + ε) * pn * (m n : ℝ) - 1) /
          (1 - ((pn * qn) ^ (1 - (1 + ε) * pn))) ^ 2 :=
      div_nonneg (by positivity) (sq_pos_of_pos hdenom_pos).le
    have hlem_ub : lemma1ExpBound (l n) (m n) pn ε ≤ Real.exp (-A) := by
      unfold lemma1ExpBound; dsimp only; rw [← hA_eq]
      exact Real.exp_le_exp.mpr (by linarith only [hterm2_nonneg])
    have hexp_ub := exp_neg_le_one_sub_add_half_sq hA_nonneg
    have hpn_qm_nonneg : 0 ≤ pn * qn ^ (m n) := mul_nonneg hpn0.le (pow_nonneg hqn_pos.le _)
    exact ⟨by linarith only [hpar, htail, hA_gap, hA_sq_le, hlem_ub, hexp_ub, hpn_qm_nonneg],
      by linarith only [hpar, htail, hA_gap, hA_ub, hpn_qm_nonneg]⟩
  refine ⟨hmain.mono fun _ h => h.1, ?_⟩
  have hpoly_p : Cslib.PolynomiallyBounded (fun n => (n + 1) ^ dp) := by
    rw [Cslib.polynomiallyBounded_iff_le]; exact ⟨1, dp, fun n => by simp⟩
  have hneg_div :=
    negligible_poly_mul_exp_neg hpoly_p (hmp.const_mul (by norm_num : (0 : ℝ) < 3 / 4))
  refine negligible_toNNReal_of_eventually_le hneg_div ?_
  filter_upwards [hmain, hdp] with n hn hp_lb
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ dp := by positivity
  have hdiv : Real.exp (-(3 / 4 : ℝ) * ((m n : ℝ) * (p n : ℝ))) / (p n : ℝ) ≤
      (((n + 1) ^ dp : ℕ) : ℝ) * Real.exp (-(3 / 4 : ℝ) * ((m n : ℝ) * (p n : ℝ))) := by
    rw [div_le_iff₀ (hp_pos n)]
    have h1' : (1 : ℝ) ≤ (((n + 1) ^ dp : ℕ) : ℝ) * (p n : ℝ) := by
      have h2' := mul_le_mul_of_nonneg_left hp_lb hpos.le
      rw [inv_pow, mul_inv_cancel₀ hpos.ne'] at h2'
      simpa using h2'
    calc
      Real.exp (-(3 / 4 : ℝ) * ((m n : ℝ) * (p n : ℝ)))
        = 1 * Real.exp (-(3 / 4 : ℝ) * ((m n : ℝ) * (p n : ℝ))) := (one_mul _).symm
      _ ≤ ((((n + 1) ^ dp : ℕ) : ℝ) * (p n : ℝ)) *
            Real.exp (-(3 / 4 : ℝ) * ((m n : ℝ) * (p n : ℝ))) :=
          mul_le_mul_of_nonneg_right h1' (Real.exp_pos _).le
      _ = (((n + 1) ^ dp : ℕ) : ℝ) *
            Real.exp (-(3 / 4 : ℝ) * ((m n : ℝ) * (p n : ℝ))) * (p n : ℝ) := by ring
  simpa [neg_mul, Real.coe_toNNReal _ (Real.exp_pos _).le] using hn.2.trans hdiv

end Papers.arxiv_2411_03974

end
