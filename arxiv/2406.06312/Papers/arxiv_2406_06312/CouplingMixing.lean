module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Berg, Or Ordentlich, Ofer Shayevitz,
   "Memory Complexity of Estimating Entropy and Mutual Information", arXiv:2406.06312,
   https://arxiv.org/abs/2406.06312, DOI: https://doi.org/10.1109/tit.2025.3547871. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_06312/README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Markovian Couplings, Coalescence Bounds, and Mixing-Time Amplification

Formalization of the Markovian coupling method, coalescent mixing-time bound (`thm:couple`),
submultiplicativity of the worst-case pairwise total-variation distance $\bar{d}(t)$, and the
mixing-time amplification inequality
$t_\delta^* \le \lceil \log_2(1/\delta) \rceil t_{\mathrm{mix}}$
(`eq:del_mix_upper`) as used in Tomer Berg, Or Ordentlich, and Ofer Shayevitz,
*Memory Complexity of Estimating Entropy and Mutual Information*
(`EntropyPaper.tex`, `arXiv:2406.06312`).

## Main declarations

- **Markovian & coalescent couplings**: `IsMarkovCoupling`, `IsMarkovCoupling.pow`,
  `IsCoalescentCoupling`, `nonCoalesceProb`, `nonCoalesceProb_antitone`,
  `tvDistVec_pow_le_nonCoalesceProb`, `expectedCoalescence`.
- **Coalescent mixing-time theorem (`thm:couple`)**:
  `tendsto_maxTvDist_zero_of_coalescent`, `exists_maxTvDist_le_of_coalescent`,
  `mixingTime_quarter_le_four_mul_of_coalescent`.
- **Pairwise TV submultiplicativity & amplification (`eq:del_mix_upper`)**:
  `pairwiseMixingDist`, `maxTvDist_le_pairwiseMixingDist`,
  `pairwiseMixingDist_le_two_mul_maxTvDist`, `pairwiseMixingDist_add_le`,
  `mixingTime_le_ceil_logb_mul_mixingTime`.

## Source correspondence

Source file: `EntropyPaper.tex`:
- Section 3.4:
  `IsMarkovCoupling`, `IsCoalescentCoupling`, `nonCoalesceProb`,
  `tvDistVec_pow_le_nonCoalesceProb`, `expectedCoalescence`,
  `mixingTime_quarter_le_four_mul_of_coalescent`, `pairwiseMixingDist`,
  `mixingTime_le_ceil_logb_mul_mixingTime`.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_06312

open scoped BigOperators Matrix Topology
open Filter Finset Matrix ProbabilityTheory

/-- A Markovian coupling of a transition matrix `P` on `V` is a stochastic matrix `Q` on `V × V`
whose row marginals recover the rows of `P`. -/
def IsMarkovCoupling {V : Type*} [Fintype V] (P : Matrix V V ℝ)
    (Q : Matrix (V × V) (V × V) ℝ) : Prop :=
  IsStochasticMatrix Q ∧
    (∀ x y x' : V, ∑ y' : V, Q (x, y) (x', y') = P x x') ∧
    (∀ x y y' : V, ∑ x' : V, Q (x, y) (x', y') = P y y')

lemma isMarkovCoupling_def {V : Type*} [Fintype V] (P : Matrix V V ℝ)
    (Q : Matrix (V × V) (V × V) ℝ) :
    IsMarkovCoupling P Q =
      (IsStochasticMatrix Q ∧
        (∀ x y x' : V, ∑ y' : V, Q (x, y) (x', y') = P x x') ∧
        (∀ x y y' : V, ∑ x' : V, Q (x, y) (x', y') = P y y')) := by
  rfl

@[simp, grind =]
lemma isMarkovCoupling_iff {V : Type*} [Fintype V] (P : Matrix V V ℝ)
    (Q : Matrix (V × V) (V × V) ℝ) :
    IsMarkovCoupling P Q ↔
      IsStochasticMatrix Q ∧
        (∀ x y x' : V, ∑ y' : V, Q (x, y) (x', y') = P x x') ∧
        (∀ x y y' : V, ∑ x' : V, Q (x, y) (x', y') = P y y') := by
  rfl

/-- If `Q` is a Markovian coupling of `P`, then `P` is row-stochastic. -/
lemma IsMarkovCoupling.isStochasticMatrix {V : Type*} [Fintype V] {P : Matrix V V ℝ}
    {Q : Matrix (V × V) (V × V) ℝ} (hQ : IsMarkovCoupling P Q) : IsStochasticMatrix P := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun x x' ↦ ?_, fun x ↦ ?_⟩
  · rw [← hQ.2.1 x x x']
    exact Finset.sum_nonneg fun y' _ ↦ hQ.1.nonneg (x, x) (x', y')
  · simp_rw [← hQ.2.1 x x]
    rw [← Fintype.sum_prod_type]
    exact hQ.1.row_sum (x, x)

/-- Every power `Q ^ t` is a Markovian coupling of `P ^ t`. -/
theorem IsMarkovCoupling.pow {V : Type*} [Fintype V] [DecidableEq V] {P : Matrix V V ℝ}
    {Q : Matrix (V × V) (V × V) ℝ} (hQ : IsMarkovCoupling P Q) (t : ℕ) :
    IsMarkovCoupling (P ^ t) (Q ^ t) := by
  induction t with
  | zero =>
    rw [pow_zero, pow_zero, isMarkovCoupling_iff]
    refine ⟨isStochasticMatrix_one, fun x y x' ↦ ?_, fun x y y' ↦ ?_⟩
    · simp only [Matrix.one_apply, Prod.mk.injEq]
      by_cases hx : x = x'
      · subst hx; simp
      · simp [hx]
    · simp only [Matrix.one_apply, Prod.mk.injEq]
      by_cases hy : y = y'
      · subst hy; simp
      · simp [hy]
  | succ t ih =>
    rw [pow_succ, pow_succ, isMarkovCoupling_iff]
    refine ⟨hQ.1.pow (t + 1), fun x y x' ↦ ?_, fun x y y' ↦ ?_⟩
    · simp only [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      calc ∑ x₁ : V, ∑ y' : V, ∑ y₁ : V, (Q ^ t) (x, y) (x₁, y₁) * Q (x₁, y₁) (x', y')
          = ∑ x₁ : V, ∑ y₁ : V, (Q ^ t) (x, y) (x₁, y₁) * ∑ y' : V, Q (x₁, y₁) (x', y') :=
              Finset.sum_congr rfl fun x₁ _ ↦ by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun y₁ _ ↦
                  (Finset.mul_sum Finset.univ (fun y' ↦ Q (x₁, y₁) (x', y')) _).symm
        _ = ∑ x₁ : V, (∑ y₁ : V, (Q ^ t) (x, y) (x₁, y₁)) * P x₁ x' :=
              Finset.sum_congr rfl fun x₁ _ ↦ by simp_rw [hQ.2.1 x₁, Finset.sum_mul]
        _ = ∑ x₁ : V, (P ^ t) x x₁ * P x₁ x' :=
              Finset.sum_congr rfl fun x₁ _ ↦ by rw [ih.2.1 x y x₁]
    · simp only [Matrix.mul_apply, Fintype.sum_prod_type]
      have hswap : ∑ x' : V, ∑ x₁ : V, ∑ y₁ : V, (Q ^ t) (x, y) (x₁, y₁) * Q (x₁, y₁) (x', y') =
          ∑ y₁ : V, ∑ x₁ : V, (Q ^ t) (x, y) (x₁, y₁) * ∑ x' : V, Q (x₁, y₁) (x', y') := by
        rw [Finset.sum_comm]
        calc ∑ x₁ : V, ∑ x' : V, ∑ y₁ : V, (Q ^ t) (x, y) (x₁, y₁) * Q (x₁, y₁) (x', y')
            = ∑ x₁ : V, ∑ y₁ : V, (Q ^ t) (x, y) (x₁, y₁) * ∑ x' : V, Q (x₁, y₁) (x', y') :=
                Finset.sum_congr rfl fun x₁ _ ↦ by
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun y₁ _ ↦
                    (Finset.mul_sum Finset.univ (fun x' ↦ Q (x₁, y₁) (x', y')) _).symm
          _ = _ := Finset.sum_comm
      rw [hswap]
      calc ∑ y₁ : V, ∑ x₁ : V, (Q ^ t) (x, y) (x₁, y₁) * ∑ x' : V, Q (x₁, y₁) (x', y')
          = ∑ y₁ : V, (∑ x₁ : V, (Q ^ t) (x, y) (x₁, y₁)) * P y₁ y' :=
              Finset.sum_congr rfl fun y₁ _ ↦ by simp_rw [hQ.2.2 _ y₁ y', Finset.sum_mul]
        _ = ∑ y₁ : V, (P ^ t) y y₁ * P y₁ y' :=
              Finset.sum_congr rfl fun y₁ _ ↦ by rw [ih.2.2 x y y₁]

/-- A coupling matrix `Q` on `V × V` is coalescent if diagonal states remain on the diagonal. -/
def IsCoalescentCoupling {V : Type*} (Q : Matrix (V × V) (V × V) ℝ) : Prop :=
  ∀ x x' y' : V, x' ≠ y' → Q (x, x) (x', y') = 0

lemma isCoalescentCoupling_def {V : Type*} (Q : Matrix (V × V) (V × V) ℝ) :
    IsCoalescentCoupling Q = ∀ x x' y' : V, x' ≠ y' → Q (x, x) (x', y') = 0 := by
  rfl

@[simp, grind =]
lemma isCoalescentCoupling_iff {V : Type*} (Q : Matrix (V × V) (V × V) ℝ) :
    IsCoalescentCoupling Q ↔ ∀ x x' y' : V, x' ≠ y' → Q (x, x) (x', y') = 0 := by
  rfl

/-- Probability that the coupled pair started at `(x, y)` has not coalesced by time `t`. -/
def nonCoalesceProb {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Matrix (V × V) (V × V) ℝ) (x y : V) (t : ℕ) : ℝ :=
  ∑ z : V × V, if z.1 = z.2 then 0 else (Q ^ t) (x, y) z

lemma nonCoalesceProb_def {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Matrix (V × V) (V × V) ℝ) (x y : V) (t : ℕ) :
    nonCoalesceProb Q x y t = ∑ z : V × V, if z.1 = z.2 then 0 else (Q ^ t) (x, y) z := by
  rfl

lemma nonCoalesceProb_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {Q : Matrix (V × V) (V × V) ℝ} (hQ : IsStochasticMatrix Q) (x y : V) (t : ℕ) :
    0 ≤ nonCoalesceProb Q x y t := by
  rw [nonCoalesceProb_def]
  exact Finset.sum_nonneg fun z _ ↦ by
    split_ifs
    · exact le_rfl
    · exact (hQ.pow t).nonneg (x, y) z

lemma nonCoalesceProb_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {Q : Matrix (V × V) (V × V) ℝ} (hQ : IsStochasticMatrix Q) (x y : V) (t : ℕ) :
    nonCoalesceProb Q x y t ≤ 1 := by
  rw [nonCoalesceProb_def, ← (hQ.pow t).row_sum (x, y)]
  exact Finset.sum_le_sum fun z _ ↦ by
    split_ifs
    · exact (hQ.pow t).nonneg (x, y) z
    · exact le_rfl

/-- Under a coalescent stochastic coupling, `nonCoalesceProb Q x y` is antitone in time `t`. -/
theorem nonCoalesceProb_antitone {V : Type*} [Fintype V] [DecidableEq V]
    {Q : Matrix (V × V) (V × V) ℝ} (hQs : IsStochasticMatrix Q)
    (hQc : IsCoalescentCoupling Q) (x y : V) : Antitone (nonCoalesceProb Q x y) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  let c : V × V → ℝ := fun z ↦ if z.1 = z.2 then 0 else 1
  have hc_step (z : V × V) : ∑ w : V × V, Q z w * c w ≤ c z := by
    by_cases hz : z.1 = z.2
    · obtain ⟨u, v⟩ := z; dsimp at hz; subst hz
      have h0 : ∑ w : V × V, Q (u, u) w * c w = 0 := Finset.sum_eq_zero fun w _ ↦ by
        by_cases hw : w.1 = w.2
        · simp [c, hw]
        · rw [hQc u w.1 w.2 hw, zero_mul]
      rw [h0]; simp [c]
    · calc ∑ w : V × V, Q z w * c w ≤ ∑ w : V × V, Q z w := Finset.sum_le_sum fun w _ ↦ by
              by_cases hw : w.1 = w.2
              · simp only [c, hw, ↓reduceIte, mul_zero]; exact hQs.nonneg z w
              · simp only [c, hw, ↓reduceIte, mul_one, le_rfl]
        _ = 1 := hQs.row_sum z
        _ = c z := by simp [c, hz]
  have hnc (s : ℕ) : nonCoalesceProb Q x y s = ∑ z : V × V, (Q ^ s) (x, y) z * c z := by
    rw [nonCoalesceProb_def]
    exact Finset.sum_congr rfl fun z _ ↦ by by_cases hz : z.1 = z.2 <;> simp [c, hz]
  rw [hnc (t + 1), hnc t]
  simp_rw [pow_succ, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc ∑ z : V × V, ∑ w : V × V, (Q ^ t) (x, y) z * Q z w * c w
      = ∑ z : V × V, (Q ^ t) (x, y) z * ∑ w : V × V, Q z w * c w :=
          Finset.sum_congr rfl fun z _ ↦ by
            simp_rw [mul_assoc]
            exact (Finset.mul_sum Finset.univ (fun w ↦ Q z w * c w) ((Q ^ t) (x, y) z)).symm
    _ ≤ ∑ z : V × V, (Q ^ t) (x, y) z * c z := Finset.sum_le_sum fun z _ ↦
          mul_le_mul_of_nonneg_left (hc_step z) ((hQs.pow t).nonneg (x, y) z)

/-- Coupling inequality: TV distance between `(P ^ t) x` and `(P ^ t) y` is at most the
non-coalescence probability `nonCoalesceProb Q x y t`. -/
theorem tvDistVec_pow_le_nonCoalesceProb {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} {Q : Matrix (V × V) (V × V) ℝ} (hQ : IsMarkovCoupling P Q)
    (x y : V) (t : ℕ) : tvDistVec ((P ^ t) x) ((P ^ t) y) ≤ nonCoalesceProb Q x y t := by
  have hQt := hQ.pow t
  have hdiff (u : V) :
      |(P ^ t) x u - (P ^ t) y u| ≤
        (∑ v : V, if u = v then 0 else (Q ^ t) (x, y) (u, v)) +
          (∑ w : V, if w = u then 0 else (Q ^ t) (x, y) (w, u)) := by
    have h1 : (P ^ t) x u =
        (Q ^ t) (x, y) (u, u) + ∑ v : V, if u = v then 0 else (Q ^ t) (x, y) (u, v) := by
      rw [← hQt.2.1 x y u, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
      congr 1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hne : u ≠ v := (Finset.ne_of_mem_erase hv).symm
      simp [hne]
    have h2 : (P ^ t) y u =
        (Q ^ t) (x, y) (u, u) + ∑ w : V, if w = u then 0 else (Q ^ t) (x, y) (w, u) := by
      rw [← hQt.2.2 x y u, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
      congr 1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hne : w ≠ u := Finset.ne_of_mem_erase hw
      simp [hne]
    rw [h1, h2, add_sub_add_left_eq_sub]
    refine (abs_sub _ _).trans_eq ?_
    rw [abs_of_nonneg (Finset.sum_nonneg fun v _ ↦ by
          split_ifs
          · exact le_rfl
          · exact hQt.1.nonneg (x, y) (u, v)),
        abs_of_nonneg (Finset.sum_nonneg fun w _ ↦ by
          split_ifs
          · exact le_rfl
          · exact hQt.1.nonneg (x, y) (w, u))]
  rw [tvDistVec_apply, nonCoalesceProb_def]
  have hsum : ∑ u : V, |(P ^ t) x u - (P ^ t) y u| ≤
      2 * ∑ z : V × V, if z.1 = z.2 then 0 else (Q ^ t) (x, y) z := by
    calc ∑ u : V, |(P ^ t) x u - (P ^ t) y u|
        ≤ ∑ u : V, ((∑ v : V, if u = v then 0 else (Q ^ t) (x, y) (u, v)) +
            (∑ w : V, if w = u then 0 else (Q ^ t) (x, y) (w, u))) :=
            Finset.sum_le_sum fun u _ ↦ hdiff u
      _ = (∑ u : V, ∑ v : V, if u = v then 0 else (Q ^ t) (x, y) (u, v)) +
            (∑ u : V, ∑ w : V, if w = u then 0 else (Q ^ t) (x, y) (w, u)) :=
            Finset.sum_add_distrib
      _ = (∑ z : V × V, if z.1 = z.2 then 0 else (Q ^ t) (x, y) z) +
            (∑ z : V × V, if z.1 = z.2 then 0 else (Q ^ t) (x, y) z) := by
            congr 1
            · exact (Fintype.sum_prod_type (fun z : V × V ↦
                if z.1 = z.2 then 0 else (Q ^ t) (x, y) z)).symm
            · rw [Finset.sum_comm]
              exact (Fintype.sum_prod_type (fun z : V × V ↦
                if z.1 = z.2 then 0 else (Q ^ t) (x, y) z)).symm
      _ = 2 * ∑ z : V × V, if z.1 = z.2 then 0 else (Q ^ t) (x, y) z := (two_mul _).symm
  linarith

/-- Expected coalescence time $\mathbb{E}[\tau_{\mathrm{couple}}] = \sum_{t = 0}^\infty
\mathbb{P}_{x, y}(X_t \neq Y_t)$. -/
def expectedCoalescence {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Matrix (V × V) (V × V) ℝ) (x y : V) : ℝ :=
  ∑' t : ℕ, nonCoalesceProb Q x y t

lemma expectedCoalescence_def {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Matrix (V × V) (V × V) ℝ) (x y : V) :
    expectedCoalescence Q x y = ∑' t : ℕ, nonCoalesceProb Q x y t := by
  rfl

private lemma tvDistVec_pow_stationary_le {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} {π : V → ℝ} (hπ : IsStationaryMeasure P π) (hπp : IsProbDist π)
    (t : ℕ) (x : V) :
    tvDistVec ((P ^ t) x) π ≤ ∑ y : V, π y * tvDistVec ((P ^ t) x) ((P ^ t) y) := by
  have hstat := hπ.pow t
  have h1 (z : V) : (P ^ t) x z - π z = ∑ y : V, π y * ((P ^ t) x z - (P ^ t) y z) := by
    have hπz : π z = ∑ y : V, π y * (P ^ t) y z := by
      have hz := congrFun ((isStationaryMeasure_iff _ _).mp hstat) z
      simpa [Matrix.vecMul, dotProduct] using hz.symm
    rw [hπz]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπp.sum_eq_one, one_mul]
  rw [tvDistVec_apply]
  calc (1 / 2 : ℝ) * ∑ z : V, |(P ^ t) x z - π z|
      = (1 / 2 : ℝ) * ∑ z : V, |∑ y : V, π y * ((P ^ t) x z - (P ^ t) y z)| := by
          congr 1; exact Finset.sum_congr rfl fun z _ ↦ by rw [h1 z]
    _ ≤ (1 / 2 : ℝ) * ∑ z : V, ∑ y : V, |π y * ((P ^ t) x z - (P ^ t) y z)| :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
            (by norm_num)
    _ = (1 / 2 : ℝ) * ∑ y : V, π y * ∑ z : V, |(P ^ t) x z - (P ^ t) y z| := by
          congr 1; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ ↦ by
              rw [abs_mul, abs_of_nonneg (hπp.nonneg y)]
    _ = ∑ y : V, π y * tvDistVec ((P ^ t) x) ((P ^ t) y) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [tvDistVec_apply]; ring

/-- Under summability of non-coalescence probabilities, `P.maxTvDist π` tends to `0`. -/
theorem tendsto_maxTvDist_zero_of_coalescent {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} {Q : Matrix (V × V) (V × V) ℝ} {π : V → ℝ}
    (hPQ : IsMarkovCoupling P Q) (hπ : IsStationaryMeasure P π) (hπp : IsProbDist π)
    (hSumm : ∀ x y : V, Summable (nonCoalesceProb Q x y)) :
    Tendsto (P.maxTvDist π) atTop (𝓝 0) := by
  have : Nonempty V := hπp.nonempty
  have hbound (t : ℕ) : P.maxTvDist π t ≤
      Finset.univ.sup' Finset.univ_nonempty (fun z : V × V ↦ nonCoalesceProb Q z.1 z.2 t) := by
    rw [maxTvDist_eq_sup']
    refine Finset.sup'_le _ _ fun x _ ↦ ?_
    calc tvDistVec ((P ^ t) x) π ≤ ∑ y : V, π y * tvDistVec ((P ^ t) x) ((P ^ t) y) :=
            tvDistVec_pow_stationary_le hπ hπp t x
      _ ≤ ∑ y : V, π y * nonCoalesceProb Q x y t := Finset.sum_le_sum fun y _ ↦
            mul_le_mul_of_nonneg_left (tvDistVec_pow_le_nonCoalesceProb hPQ x y t) (hπp.nonneg y)
      _ ≤ ∑ y : V, π y *
            Finset.univ.sup' Finset.univ_nonempty (fun z : V × V ↦ nonCoalesceProb Q z.1 z.2 t) :=
            Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun z : V × V ↦ nonCoalesceProb Q z.1 z.2 t)
                (Finset.mem_univ (x, y)))
              (hπp.nonneg y)
      _ = Finset.univ.sup' Finset.univ_nonempty (fun z : V × V ↦ nonCoalesceProb Q z.1 z.2 t) := by
            rw [← Finset.sum_mul, hπp.sum_eq_one, one_mul]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpick (z : V × V) : ∃ N : ℕ, ∀ t ≥ N, nonCoalesceProb Q z.1 z.2 t < ε := by
    have ht0 := (hSumm z.1 z.2).tendsto_atTop_zero
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht0 ε hε
    exact ⟨N, fun t ht ↦ by
      simpa [Real.dist_eq, abs_of_nonneg (nonCoalesceProb_nonneg hPQ.1 z.1 z.2 t)] using hN t ht⟩
  choose N hN using hpick
  refine ⟨Finset.univ.sup N, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (P.maxTvDist_nonneg π t)]
  exact (hbound t).trans_lt ((Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun z _ ↦
    hN z t ((Finset.le_sup (f := N) (Finset.mem_univ z)).trans ht))

/-- Existence of a time achieving `P.maxTvDist π t ≤ ε` under coalescent summability. -/
theorem exists_maxTvDist_le_of_coalescent {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} {Q : Matrix (V × V) (V × V) ℝ} {π : V → ℝ}
    (hPQ : IsMarkovCoupling P Q) (hπ : IsStationaryMeasure P π) (hπp : IsProbDist π)
    (hSumm : ∀ x y : V, Summable (nonCoalesceProb Q x y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ, P.maxTvDist π t ≤ ε := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_maxTvDist_zero_of_coalescent hPQ hπ hπp hSumm) ε hε
  exact ⟨N, by
    simpa [Real.dist_eq, abs_of_nonneg (P.maxTvDist_nonneg π N)] using (hN N le_rfl).le⟩

/-- Coalescent coupling theorem (`thm:couple`): if `Q` is a coalescent Markovian coupling of `P`
with uniform expected coalescence bound `B`, then `P.mixingTime π (1 / 4) ≤ 4 * B`. -/
theorem mixingTime_quarter_le_four_mul_of_coalescent {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} {Q : Matrix (V × V) (V × V) ℝ} {π : V → ℝ}
    (hPQ : IsMarkovCoupling P Q) (hQcoal : IsCoalescentCoupling Q)
    (hπ : IsStationaryMeasure P π) (hπp : IsProbDist π)
    (hSumm : ∀ x y : V, Summable (nonCoalesceProb Q x y))
    {B : ℝ} (hB : ∀ x y : V, expectedCoalescence Q x y ≤ B) :
    (P.mixingTime π (1 / 4 : ℝ) : ℝ) ≤ 4 * B := by
  have : Nonempty V := hπp.nonempty
  rcases htm : P.mixingTime π (1 / 4 : ℝ) with _ | t
  · obtain ⟨x₀⟩ := ‹Nonempty V›
    have hB0 : 0 ≤ B := (tsum_nonneg fun s ↦ nonCoalesceProb_nonneg hPQ.1 x₀ x₀ s).trans
      (hB x₀ x₀)
    simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hB0
  · have hlt : t < P.mixingTime π (1 / 4 : ℝ) := by rw [htm]; exact Nat.lt_succ_self t
    have hgt : (1 / 4 : ℝ) < P.maxTvDist π t := by
      by_contra! hle
      exact absurd (mixingTime_le_of_le hle) hlt.not_ge
    rw [maxTvDist_eq_sup', Finset.lt_sup'_iff] at hgt
    obtain ⟨x₀, _, hx₀⟩ := hgt
    have hsum_gt : (1 / 4 : ℝ) < ∑ y : V, π y * nonCoalesceProb Q x₀ y t :=
      hx₀.trans_le ((tvDistVec_pow_stationary_le hπ hπp t x₀).trans
        (Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
          (tvDistVec_pow_le_nonCoalesceProb hPQ x₀ y t) (hπp.nonneg y)))
    have hy₀_ex : ∃ y₀ : V, (1 / 4 : ℝ) < nonCoalesceProb Q x₀ y₀ t := by
      by_contra! hle
      have : ∑ y : V, π y * nonCoalesceProb Q x₀ y t ≤ 1 / 4 := by
        calc ∑ y : V, π y * nonCoalesceProb Q x₀ y t ≤ ∑ y : V, π y * (1 / 4 : ℝ) :=
              Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hle y) (hπp.nonneg y)
          _ = 1 / 4 := by rw [← Finset.sum_mul, hπp.sum_eq_one, one_mul]
      linarith
    obtain ⟨y₀, hy₀⟩ := hy₀_ex
    have hanti := nonCoalesceProb_antitone hPQ.1 hQcoal x₀ y₀
    have hpartial : ((t + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) <
        ∑ s ∈ Finset.range (t + 1), nonCoalesceProb Q x₀ y₀ s := by
      calc ((t + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) = ∑ _s ∈ Finset.range (t + 1), (1 / 4 : ℝ) := by
            simp
        _ < ∑ s ∈ Finset.range (t + 1), nonCoalesceProb Q x₀ y₀ s :=
            Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero t))
              fun s hs ↦ hy₀.trans_le (hanti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)))
    have htsum : ∑ s ∈ Finset.range (t + 1), nonCoalesceProb Q x₀ y₀ s ≤
        expectedCoalescence Q x₀ y₀ := by
      rw [expectedCoalescence_def]
      exact (hSumm x₀ y₀).sum_le_tsum (Finset.range (t + 1))
        fun s _ ↦ nonCoalesceProb_nonneg hPQ.1 x₀ y₀ s
    have hfinal : ((t + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) < B :=
      hpartial.trans_le (htsum.trans (hB x₀ y₀))
    push_cast at hfinal ⊢
    linarith

/-- Worst-case pairwise total-variation distance $\bar{d}(t) = \sup_{x, y} d_{\mathrm{TV}}(P^t(x),
P^t(y))$. -/
def pairwiseMixingDist {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (t : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ x y : V, r = tvDistVec ((P ^ t) x) ((P ^ t) y)}

lemma pairwiseMixingDist_def {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (t : ℕ) :
    pairwiseMixingDist P t = sSup {r : ℝ | ∃ x y : V, r = tvDistVec ((P ^ t) x) ((P ^ t) y)} := by
  rfl

lemma pairwiseMixingDist_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (t : ℕ) : 0 ≤ pairwiseMixingDist P t :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ tvDistVec_nonneg _ _

private lemma pairwiseMixingDist_bddAbove {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (t : ℕ) :
    BddAbove {r : ℝ | ∃ x y : V, r = tvDistVec ((P ^ t) x) ((P ^ t) y)} := by
  have hfin : {r : ℝ | ∃ x y : V, r = tvDistVec ((P ^ t) x) ((P ^ t) y)}.Finite :=
    ((Finset.univ : Finset (V × V)).finite_toSet.image
      fun z : V × V ↦ tvDistVec ((P ^ t) z.1) ((P ^ t) z.2)).subset
      fun _ ⟨x, y, hr⟩ ↦ ⟨(x, y), Finset.mem_coe.mpr (Finset.mem_univ _), hr.symm⟩
  exact hfin.bddAbove

private lemma tvDistVec_pow_le_pairwiseMixingDist {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (t : ℕ) (x y : V) :
    tvDistVec ((P ^ t) x) ((P ^ t) y) ≤ pairwiseMixingDist P t :=
  le_csSup (pairwiseMixingDist_bddAbove P t) ⟨x, y, rfl⟩

/-- The stationary total-variation distance $d(t)$ is at most $\bar{d}(t)$. -/
theorem maxTvDist_le_pairwiseMixingDist {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} {π : V → ℝ} (hπ : IsStationaryMeasure P π) (hπp : IsProbDist π)
    (t : ℕ) : P.maxTvDist π t ≤ pairwiseMixingDist P t := by
  have : Nonempty V := hπp.nonempty
  rw [maxTvDist_eq_sup']
  refine Finset.sup'_le _ _ fun x _ ↦ ?_
  calc tvDistVec ((P ^ t) x) π ≤ ∑ y : V, π y * tvDistVec ((P ^ t) x) ((P ^ t) y) :=
          tvDistVec_pow_stationary_le hπ hπp t x
    _ ≤ ∑ y : V, π y * pairwiseMixingDist P t := Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left (tvDistVec_pow_le_pairwiseMixingDist P t x y) (hπp.nonneg y)
    _ = pairwiseMixingDist P t := by rw [← Finset.sum_mul, hπp.sum_eq_one, one_mul]

/-- The pairwise distance $\bar{d}(t)$ is at most $2 d(t)$. -/
theorem pairwiseMixingDist_le_two_mul_maxTvDist {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (π : V → ℝ) (t : ℕ) :
    pairwiseMixingDist P t ≤ 2 * P.maxTvDist π t := by
  rw [pairwiseMixingDist_def]
  refine Real.sSup_le (fun _ ⟨x, y, hr⟩ ↦ ?_) (mul_nonneg (by norm_num) (P.maxTvDist_nonneg π t))
  rw [hr]
  have hpt (z : V) : tvDistVec ((P ^ t) z) π ≤ P.maxTvDist π t := by
    have heq : Pi.single z (1 : ℝ) ᵥ* P ^ t = (P ^ t) z := by
      ext w; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
    exact heq ▸ tvDistVec_vecMul_pow_le_maxTvDist P π t (isProbDist_pi_single z)
  calc tvDistVec ((P ^ t) x) ((P ^ t) y)
      ≤ tvDistVec ((P ^ t) x) π + tvDistVec π ((P ^ t) y) := tvDistVec_triangle _ _ _
    _ = tvDistVec ((P ^ t) x) π + tvDistVec ((P ^ t) y) π := by rw [tvDistVec_comm π]
    _ ≤ P.maxTvDist π t + P.maxTvDist π t := add_le_add (hpt x) (hpt y)
    _ = 2 * P.maxTvDist π t := (two_mul _).symm

/-- Submultiplicativity of `pairwiseMixingDist`: $\bar{d}(s + t) \le \bar{d}(s)\,\bar{d}(t)$. -/
theorem pairwiseMixingDist_add_le {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : IsStochasticMatrix P) (s t : ℕ) :
    pairwiseMixingDist P (s + t) ≤ pairwiseMixingDist P s * pairwiseMixingDist P t := by
  have hnonneg_prod := mul_nonneg (pairwiseMixingDist_nonneg P s) (pairwiseMixingDist_nonneg P t)
  rw [pairwiseMixingDist_def]
  refine Real.sSup_le (fun _ ⟨x, y, hr⟩ ↦ ?_) hnonneg_prod
  rw [hr]
  let μ := (P ^ s) x
  let ν := (P ^ s) y
  let m : V → ℝ := fun z ↦ min (μ z) (ν z)
  let a : V → ℝ := fun z ↦ μ z - m z
  let b : V → ℝ := fun z ↦ ν z - m z
  have ha0 (z : V) : 0 ≤ a z := sub_nonneg.mpr (min_le_left _ _)
  have hb0 (z : V) : 0 ≤ b z := sub_nonneg.mpr (min_le_right _ _)
  have hab_sub (z : V) : a z - b z = μ z - ν z := by dsimp [a, b]; ring
  have hab_add (z : V) : a z + b z = |μ z - ν z| := by
    dsimp [a, b, m]
    rcases le_total (μ z) (ν z) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  have hsum_eq : ∑ z : V, a z = ∑ z : V, b z := by
    have hdiff : ∑ z : V, (a z - b z) = 0 := by
      simp_rw [hab_sub]
      rw [Finset.sum_sub_distrib, (hP.pow s).row_sum x, (hP.pow s).row_sum y, sub_self]
    rw [Finset.sum_sub_distrib] at hdiff
    linarith
  have hsum_a : ∑ z : V, a z = tvDistVec μ ν := by
    have hadd : ∑ z : V, a z + ∑ z : V, b z = 2 * tvDistVec μ ν := by
      rw [← Finset.sum_add_distrib, tvDistVec_apply]
      simp_rw [hab_add]
      ring
    linarith
  have hsum_b : ∑ z : V, b z = tvDistVec μ ν := hsum_eq.symm.trans hsum_a
  have hrow_eq (z : V) : (P ^ (s + t)) z = (P ^ s) z ᵥ* P ^ t := by
    ext w; rw [pow_add, Matrix.mul_apply]; rfl
  rw [hrow_eq x, hrow_eq y]
  rcases eq_or_lt_of_le (tvDistVec_nonneg μ ν) with hα0 | hαpos
  · have hμν : μ = ν := tvDistVec_eq_zero_iff.mp hα0.symm
    change tvDistVec (μ ᵥ* P ^ t) (ν ᵥ* P ^ t) ≤ _
    rw [hμν, tvDistVec_self]
    exact hnonneg_prod
  · set α : ℝ := tvDistVec μ ν
    have hmul_sum : α * ∑ w : V, |(μ ᵥ* P ^ t) w - (ν ᵥ* P ^ t) w| ≤
        α * (α * (2 * pairwiseMixingDist P t)) := by
      have hcoord (w : V) : α * ((μ ᵥ* P ^ t) w - (ν ᵥ* P ^ t) w) =
          ∑ u : V, ∑ v : V, a u * b v * ((P ^ t) u w - (P ^ t) v w) := by
        have h1 : (μ ᵥ* P ^ t) w - (ν ᵥ* P ^ t) w =
            ∑ u : V, a u * (P ^ t) u w - ∑ v : V, b v * (P ^ t) v w := by
          simp only [Matrix.vecMul, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul, ← hab_sub]
        rw [h1, mul_sub]
        have ha1 : α * ∑ u : V, a u * (P ^ t) u w =
            ∑ u : V, ∑ v : V, a u * b v * (P ^ t) u w := by
          rw [← hsum_b, Finset.sum_mul, Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have hb1 : α * ∑ v : V, b v * (P ^ t) v w =
            ∑ u : V, ∑ v : V, a u * b v * (P ^ t) v w := by
          rw [← hsum_a, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [ha1, hb1, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      calc α * ∑ w : V, |(μ ᵥ* P ^ t) w - (ν ᵥ* P ^ t) w|
          = ∑ w : V, |α * ((μ ᵥ* P ^ t) w - (ν ᵥ* P ^ t) w)| := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun w _ ↦ by
                rw [abs_mul, abs_of_nonneg hαpos.le]
        _ = ∑ w : V, |∑ u : V, ∑ v : V, a u * b v * ((P ^ t) u w - (P ^ t) v w)| :=
              Finset.sum_congr rfl fun w _ ↦ by rw [hcoord w]
        _ ≤ ∑ w : V, ∑ u : V, ∑ v : V, |a u * b v * ((P ^ t) u w - (P ^ t) v w)| :=
              Finset.sum_le_sum fun _ _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ = ∑ u : V, ∑ v : V, a u * b v * ∑ w : V, |(P ^ t) u w - (P ^ t) v w| := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by
                rw [abs_mul, abs_of_nonneg (mul_nonneg (ha0 u) (hb0 v))]
        _ ≤ ∑ u : V, ∑ v : V, a u * b v * (2 * pairwiseMixingDist P t) :=
              Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ by
                refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (ha0 u) (hb0 v))
                have htv := tvDistVec_pow_le_pairwiseMixingDist P t u v
                rw [tvDistVec_apply] at htv
                linarith
        _ = α * (α * (2 * pairwiseMixingDist P t)) := by
              have hinner (u : V) : ∑ v : V, a u * b v * (2 * pairwiseMixingDist P t) =
                  a u * (α * (2 * pairwiseMixingDist P t)) := by
                calc ∑ v : V, a u * b v * (2 * pairwiseMixingDist P t)
                    = a u * ((∑ v : V, b v) * (2 * pairwiseMixingDist P t)) := by
                        simp_rw [mul_assoc]
                        rw [← Finset.mul_sum, ← Finset.sum_mul]
                  _ = _ := by rw [hsum_b]
              simp_rw [hinner]
              rw [← Finset.sum_mul, hsum_a]
    have htv_le : tvDistVec (μ ᵥ* P ^ t) (ν ᵥ* P ^ t) ≤ α * pairwiseMixingDist P t := by
      rw [tvDistVec_apply]; nlinarith
    exact htv_le.trans (mul_le_mul_of_nonneg_right
      (tvDistVec_pow_le_pairwiseMixingDist P s x y) (pairwiseMixingDist_nonneg P t))

private lemma pairwiseMixingDist_mul_le_pow {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : IsStochasticMatrix P) (t k : ℕ) :
    pairwiseMixingDist P (k * t) ≤ pairwiseMixingDist P t ^ k := by
  induction k with
  | zero =>
    rw [zero_mul, pow_zero, pairwiseMixingDist_def]
    refine Real.sSup_le (fun _ ⟨x, y, hr⟩ ↦ ?_) zero_le_one
    rw [hr, pow_zero]
    refine tvDistVec_le_one ?_ ?_ <;> exact isProbDist_iff.mpr
      ⟨(hP.pow 0).nonneg _, by simpa using (hP.pow 0).row_sum _⟩
  | succ k ih =>
    rw [Nat.succ_mul, pow_succ]
    exact (pairwiseMixingDist_add_le hP (k * t) t).trans
      (mul_le_mul_of_nonneg_right ih (pairwiseMixingDist_nonneg P t))

/-- Quantitative mixing-time amplification bound (`eq:del_mix_upper`):
`P.mixingTime π δ ≤ Nat.ceil (Real.logb 2 (1 / δ)) * P.mixingTime π (1 / 4)`. -/
theorem mixingTime_le_ceil_logb_mul_mixingTime {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} {π : V → ℝ} (hP : IsStochasticMatrix P)
    (hπ : IsStationaryMeasure P π) (hπp : IsProbDist π) {δ : ℝ} (hδ : 0 < δ)
    (h0 : P.maxTvDist π (P.mixingTime π (1 / 4 : ℝ)) ≤ 1 / 4) :
    P.mixingTime π δ ≤ Nat.ceil (Real.logb 2 (1 / δ)) * P.mixingTime π (1 / 4 : ℝ) := by
  set t₀ := P.mixingTime π (1 / 4 : ℝ)
  set k := Nat.ceil (Real.logb 2 (1 / δ))
  have hdbar : pairwiseMixingDist P t₀ ≤ 1 / 2 :=
    (pairwiseMixingDist_le_two_mul_maxTvDist P π t₀).trans (by linarith)
  have hpow : pairwiseMixingDist P t₀ ^ k ≤ δ := by
    calc pairwiseMixingDist P t₀ ^ k ≤ (1 / 2 : ℝ) ^ k :=
          pow_le_pow_left₀ (pairwiseMixingDist_nonneg P t₀) hdbar k
      _ = (2 : ℝ) ^ (-(k : ℝ)) := by
          rw [one_div, Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]
      _ ≤ (2 : ℝ) ^ (-Real.logb 2 (1 / δ)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (Nat.le_ceil _))
      _ = δ := by
          rw [Real.rpow_neg zero_le_two, Real.rpow_logb (by norm_num) (by norm_num)
            (one_div_pos.mpr hδ), one_div, inv_inv]
  have hmax : P.maxTvDist π (k * t₀) ≤ δ :=
    (maxTvDist_le_pairwiseMixingDist hπ hπp (k * t₀)).trans
      ((pairwiseMixingDist_mul_le_pow hP t₀ k).trans hpow)
  exact mixingTime_le_of_le hmax

end Papers.arxiv_2406_06312

end
