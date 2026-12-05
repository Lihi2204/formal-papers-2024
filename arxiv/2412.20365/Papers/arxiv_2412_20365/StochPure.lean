module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Lotidis, Angeliki Giannou,
   Panayotis Mertikopoulos, Nicholas Bambos, "Accelerated regularized learning in finite
   N-person games", arXiv:2412.20365 (v1), https://arxiv.org/abs/2412.20365. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20365.Defs
public import Papers.arxiv_2412_20365.MartingaleMaximal
public import Papers.arxiv_2412_20365.StochTraj

import Mathlib.Analysis.PSeries
import Papers.arxiv_2412_20365.Regularizers

/-!
# Realization-Based Stochastic Discrete-Time FTXL Convergence

This module proves local high-probability superlinear convergence of realization-based stochastic
discrete-time `(FTXL)` to strict Nash equilibria for Kyriakos Lotidis, Angeliki Giannou,
Panayotis Mertikopoulos, and Nicholas Bambos, *Accelerated regularized learning in finite
N-person games* (`arXiv:2412.20365v1`), under standard Lean axioms.

## Main results

- `Papers.«arxiv-2412.20365».thm_FTXL_pure`: local high-probability convergence of
  realization-based `(FTXL)` trajectories to a pure strict Nash equilibrium with superlinear
  stretched-exponential rate under the negentropy / logit regularizer (`thm:FTXL-pure`).
- `Papers.«arxiv-2412.20365».thm_FTXL_pure_of_strict`: general strict-equilibrium wrapper
  parameterized by an arbitrary mixed strict Nash equilibrium `xStar`.
- `Papers.«arxiv-2412.20365».thm_FTXL_pure_logit`: direct specialization to `logitProfile`.
-/

namespace Papers.arxiv_2412_20365

open Filter Topology MeasureTheory
open scoped BigOperators ENNReal

public section

/-! ## Payoff Identities, Bounds, and Neighborhood Helper -/

section Helpers

private lemma continuous_profileDist_right {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (x₀ : ∀ i, Convexity.StdSimplex ℝ (A i)) :
    Continuous (fun x : ∀ i, Convexity.StdSimplex ℝ (A i) ↦ profileDist x x₀) := by
  have hweights : Continuous
      (profileWeights : (∀ i, Convexity.StdSimplex ℝ (A i)) → ∀ i, A i → ℝ) := by
    refine continuous_pi fun i ↦ continuous_pi fun α ↦ ?_
    have hpt : (fun x : ∀ j, Convexity.StdSimplex ℝ (A j) ↦ profileWeights x i α) =
        fun x ↦ (x i).weights α :=
      funext fun x ↦ profileWeights_apply x i α
    rw [hpt]
    exact (Convexity.StdSimplex.continuous_weights_apply ℝ α).comp (continuous_apply i)
  have hdef : (fun x : ∀ i, Convexity.StdSimplex ℝ (A i) ↦ profileDist x x₀) =
      fun x ↦ ‖profileWeights x - profileWeights x₀‖ :=
    funext fun x ↦ profileDist_def x x₀
  rw [hdef]
  exact (hweights.sub continuous_const).norm

private lemma profileDist_lt_mem_nhds {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (x₀ : ∀ i, Convexity.StdSimplex ℝ (A i)) {δ : ℝ} (hδ : 0 < δ) :
    {x : ∀ i, Convexity.StdSimplex ℝ (A i) | profileDist x x₀ < δ} ∈ 𝓝 x₀ := by
  have hopen : IsOpen {x : ∀ i, Convexity.StdSimplex ℝ (A i) | profileDist x x₀ < δ} :=
    isOpen_lt (continuous_profileDist_right x₀) continuous_const
  refine hopen.mem_nhds ?_
  change profileDist x₀ x₀ < δ
  rw [profileDist_def, sub_self, norm_zero]
  exact hδ

private lemma payoffVector_eq_sum_pure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (u : ι → (∀ j, A j) → ℝ) (i : ι)
    (x : ∀ j, Convexity.StdSimplex ℝ (A j)) (α : A i) :
    payoffVector u i x α =
      ∑ b : ∀ j, A j, (∏ j, (x j).weights (b j)) * purePayoffVector u i b α := by
  classical
  let e := Equiv.piSplitAt i A
  have hL :
      payoffVector u i x α =
        ∑ p : A i × (∀ j : {j // j ≠ i}, A j),
          (∏ j, (Function.update x i (.single α) j).weights (e.symm p j)) * u i (e.symm p) := by
    rw [payoffVector_apply, GameTheory.mixedPayoff_apply]
    exact (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm
  have hR :
      (∑ b : ∀ j, A j, (∏ j, (x j).weights (b j)) * purePayoffVector u i b α) =
        ∑ p : A i × (∀ j : {j // j ≠ i}, A j),
          (∏ j, (x j).weights (e.symm p j)) * u i (Function.update (e.symm p) i α) := by
    simp only [purePayoffVector_apply]
    exact (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm
  have hprod_split : ∀ (w : ∀ j, A j → ℝ) (p : A i × (∀ j : {j // j ≠ i}, A j)),
      (∏ j, w j (e.symm p j)) =
        w i p.1 * ∏ j : {j // j ≠ i}, w j.1 (p.2 j) := by
    intro w p
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ w j (e.symm p j)) (Finset.mem_univ i)]
    have he1 : e.symm p i = p.1 := by simp [e]
    rw [he1]
    congr 1
    refine Finset.prod_bij (fun j hj ↦ ⟨j, (Finset.mem_erase.mp hj).1⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
      (fun j hj ↦ ?_)
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    have he2 : e.symm p j = p.2 ⟨j, hne⟩ := by simp [e, hne]
    rw [he2]
  have hupd_symm : ∀ (p : A i × (∀ j : {j // j ≠ i}, A j)),
      Function.update (e.symm p) i α = e.symm (α, p.2) := by
    intro p
    ext j
    by_cases hji : j = i
    · subst hji; simp [e]
    · simp [e, hji]
  rw [hL, hR, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun b' _ ↦ ?_
  have h1 :
      (∑ γ : A i, (∏ j, (Function.update x i (.single α) j).weights (e.symm (γ, b') j)) *
          u i (e.symm (γ, b'))) =
        (∏ j : {j // j ≠ i}, (x j.1).weights (b' j)) * u i (e.symm (α, b')) := by
    have hpt : ∀ γ : A i,
        (∏ j, (Function.update x i (.single α) j).weights (e.symm (γ, b') j)) *
            u i (e.symm (γ, b')) =
          if γ = α then (∏ j : {j // j ≠ i}, (x j.1).weights (b' j)) * u i (e.symm (α, b'))
          else 0 := by
      intro γ
      rw [hprod_split (fun j ↦ ⇑(Function.update x i (.single α) j).weights) (γ, b')]
      have hne_prod :
          (∏ j : {j // j ≠ i}, (Function.update x i (.single α) j.1).weights (b' j)) =
            ∏ j : {j // j ≠ i}, (x j.1).weights (b' j) :=
        Finset.prod_congr rfl fun j _ ↦ by rw [Function.update_of_ne j.2]
      rw [hne_prod, Function.update_self, Convexity.StdSimplex.weights_single,
        Finsupp.single_apply]
      by_cases hγα : γ = α
      · subst hγα; simp
      · have hαγ : α ≠ γ := Ne.symm hγα
        simp [hγα, hαγ]
    simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h2 :
      (∑ γ : A i, (∏ j, (x j).weights (e.symm (γ, b') j)) *
          u i (Function.update (e.symm (γ, b')) i α)) =
        (∏ j : {j // j ≠ i}, (x j.1).weights (b' j)) * u i (e.symm (α, b')) := by
    have hpt : ∀ γ : A i,
        (∏ j, (x j).weights (e.symm (γ, b') j)) * u i (Function.update (e.symm (γ, b')) i α) =
          (x i).weights γ *
            ((∏ j : {j // j ≠ i}, (x j.1).weights (b' j)) * u i (e.symm (α, b'))) := by
      intro γ
      rw [hprod_split (fun j ↦ ⇑(x j).weights) (γ, b'), hupd_symm (γ, b')]
      ring
    simp_rw [hpt, ← Finset.sum_mul, (x i).total_of_fintype, one_mul]
  rw [h1, h2]

private lemma abs_payoffVector_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (u : ι → (∀ j, A j) → ℝ) {B : ℝ} (hB : ∀ i b, |u i b| ≤ B)
    (i : ι) (x : ∀ j, Convexity.StdSimplex ℝ (A j)) (α : A i) :
    |payoffVector u i x α| ≤ B := by
  classical
  rw [payoffVector_eq_sum_pure]
  have hnn : ∀ b : ∀ j, A j, 0 ≤ ∏ j, (x j).weights (b j) := fun b ↦
    Finset.prod_nonneg fun j _ ↦ (x j).weights_nonneg (b j)
  have hsum1 : ∑ b : ∀ j, A j, ∏ j, (x j).weights (b j) = 1 := by
    rw [← Fintype.prod_sum (fun j α' ↦ (x j).weights α')]
    simp [(fun j ↦ (x j).total_of_fintype)]
  calc |∑ b : ∀ j, A j, (∏ j, (x j).weights (b j)) * purePayoffVector u i b α|
      ≤ ∑ b : ∀ j, A j, |(∏ j, (x j).weights (b j)) * purePayoffVector u i b α| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ b : ∀ j, A j, (∏ j, (x j).weights (b j)) * |u i (Function.update b i α)| := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hnn b), purePayoffVector_apply]
    _ ≤ ∑ b : ∀ j, A j, (∏ j, (x j).weights (b j)) * B :=
        Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hB i _) (hnn b)
    _ = B := by rw [← Finset.sum_mul, hsum1, one_mul]

private lemma sum_Ico_nat_cast (T : ℕ) :
    ∑ m ∈ Finset.Ico 1 T, (m : ℝ) = (T : ℝ) * ((T : ℝ) - 1) / 2 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp
    · rw [Finset.sum_Ico_succ_top hT, ih]
      push_cast
      ring

private lemma sum_Ico_drift_noise_le {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) (T : ℕ) :
    ∑ m ∈ Finset.Ico 1 T,
        (-c * γ ^ 2 * (m : ℝ) + (c / 2) * γ * (γ * (m : ℝ)) ^ ((2 : ℝ) / 3)) ≤ c / 2 := by
  classical
  let f : ℕ → ℝ := fun m ↦ -c * γ ^ 2 * (m : ℝ) + (c / 2) * γ * (γ * (m : ℝ)) ^ ((2 : ℝ) / 3)
  have hsplit : ∑ m ∈ Finset.Ico 1 T, f m =
      ∑ m ∈ Finset.filter (fun m : ℕ ↦ γ * (m : ℝ) < 1) (Finset.Ico 1 T), f m +
        ∑ m ∈ Finset.filter (fun m : ℕ ↦ ¬ γ * (m : ℝ) < 1) (Finset.Ico 1 T), f m :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 T)
      (fun m : ℕ ↦ γ * (m : ℝ) < 1) f).symm
  have hlarge :
      ∑ m ∈ Finset.filter (fun m : ℕ ↦ ¬ γ * (m : ℝ) < 1) (Finset.Ico 1 T), f m ≤ 0 := by
    refine Finset.sum_nonpos fun m hm ↦ ?_
    have hge : 1 ≤ γ * (m : ℝ) := not_lt.mp (Finset.mem_filter.mp hm).2
    have hrpow : (γ * (m : ℝ)) ^ ((2 : ℝ) / 3) ≤ γ * (m : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hge (by norm_num : (2 : ℝ) / 3 ≤ 1)
    have h1 : (c / 2) * γ * (γ * (m : ℝ)) ^ ((2 : ℝ) / 3) ≤ (c / 2) * γ * (γ * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hrpow (mul_nonneg (half_pos hc).le hγ.le)
    have h2 : 0 ≤ c * γ ^ 2 * (m : ℝ) :=
      mul_nonneg (mul_nonneg hc.le (sq_nonneg γ)) (Nat.cast_nonneg m)
    dsimp only [f]
    linarith
  have hsmall :
      ∑ m ∈ Finset.filter (fun m : ℕ ↦ γ * (m : ℝ) < 1) (Finset.Ico 1 T), f m ≤ c / 2 := by
    let S : Finset ℕ := Finset.filter (fun m : ℕ ↦ γ * (m : ℝ) < 1) (Finset.Ico 1 T)
    change ∑ m ∈ S, f m ≤ c / 2
    by_cases hS : S.Nonempty
    · let mMax : ℕ := S.max' hS
      have hmMax_mem : mMax ∈ S := Finset.max'_mem S hS
      have hmMax_lt : γ * (mMax : ℝ) < 1 := (Finset.mem_filter.mp hmMax_mem).2
      have hsub : S ⊆ Finset.Icc 1 mMax := fun m hm ↦
        Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1,
          Finset.le_max' S m hm⟩
      have hcard : (S.card : ℝ) ≤ (mMax : ℝ) := by
        have hc' : S.card ≤ (Finset.Icc 1 mMax).card := Finset.card_le_card hsub
        rw [Nat.card_Icc] at hc'
        exact Nat.cast_le.mpr (by omega)
      have hterm : ∀ m ∈ S, f m ≤ (c / 2) * γ := fun m hm ↦ by
        have hlt : γ * (m : ℝ) < 1 := (Finset.mem_filter.mp hm).2
        have hnn : 0 ≤ γ * (m : ℝ) := mul_nonneg hγ.le (Nat.cast_nonneg m)
        have hrpow : (γ * (m : ℝ)) ^ ((2 : ℝ) / 3) ≤ 1 :=
          Real.rpow_le_one hnn hlt.le (by norm_num)
        have h1 : (c / 2) * γ * (γ * (m : ℝ)) ^ ((2 : ℝ) / 3) ≤ (c / 2) * γ := by
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left hrpow (mul_nonneg (half_pos hc).le hγ.le)
        have h2 : 0 ≤ c * γ ^ 2 * (m : ℝ) :=
          mul_nonneg (mul_nonneg hc.le (sq_nonneg γ)) (Nat.cast_nonneg m)
        dsimp only [f]
        linarith
      calc ∑ m ∈ S, f m ≤ ∑ _m ∈ S, (c / 2) * γ := Finset.sum_le_sum hterm
        _ = (S.card : ℝ) * ((c / 2) * γ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (mMax : ℝ) * ((c / 2) * γ) :=
            mul_le_mul_of_nonneg_right hcard (mul_nonneg (half_pos hc).le hγ.le)
        _ = (c / 2) * (γ * (mMax : ℝ)) := by ring
        _ ≤ (c / 2) * 1 := mul_le_mul_of_nonneg_left hmMax_lt.le (half_pos hc).le
        _ = c / 2 := mul_one _
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
      exact (half_pos hc).le
  change ∑ m ∈ Finset.Ico 1 T, f m ≤ c / 2
  linarith

private lemma tendsto_quad_sub_rpow_atBot {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) (S₀ : ℝ) :
    Tendsto (fun T : ℕ ↦ S₀ - c * γ ^ 2 * ((T : ℝ) * ((T : ℝ) - 1) / 2) +
      (3 / 5 : ℝ) * c * γ ^ ((5 : ℝ) / 3) * (T : ℝ) ^ ((5 : ℝ) / 3)) atTop atBot := by
  rw [tendsto_atBot]
  intro B
  let A : ℝ := (12 / 5 : ℝ) / γ ^ ((1 : ℝ) / 3)
  have hγ13 : 0 < γ ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hγ _
  have hA : 0 < A := div_pos (by norm_num) hγ13
  let K : ℝ := (1 / 8 : ℝ) * c * γ ^ 2
  have hK : 0 < K := mul_pos (mul_pos (by norm_num) hc) (sq_pos_of_pos hγ)
  obtain ⟨N, hN⟩ := exists_nat_ge (max (max (4 : ℝ) (A ^ (3 : ℝ))) ((S₀ - B) / K))
  rw [eventually_atTop]
  refine ⟨N, fun T hT ↦ ?_⟩
  have hT_ge : max (max (4 : ℝ) (A ^ (3 : ℝ))) ((S₀ - B) / K) ≤ (T : ℝ) :=
    hN.trans (Nat.cast_le.mpr hT)
  have hT4 : (4 : ℝ) ≤ (T : ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans hT_ge)
  have hTA3 : A ^ (3 : ℝ) ≤ (T : ℝ) := (le_max_right _ _).trans ((le_max_left _ _).trans hT_ge)
  have hTB : (S₀ - B) / K ≤ (T : ℝ) := (le_max_right _ _).trans hT_ge
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  have hA_le : A ≤ (T : ℝ) ^ ((1 : ℝ) / 3) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hA.le _) hTA3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_mul hA.le, show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at h
    exact h
  have hT53 : A * (T : ℝ) ^ ((5 : ℝ) / 3) ≤ (T : ℝ) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hA_le (Real.rpow_nonneg hT_pos.le ((5 : ℝ) / 3))
    refine hmul.trans_eq ?_
    rw [← Real.rpow_add hT_pos, show (1 : ℝ) / 3 + 5 / 3 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have hγ_id : γ ^ ((5 : ℝ) / 3) * γ ^ ((1 : ℝ) / 3) = γ ^ 2 := by
    rw [← Real.rpow_add hγ, show (5 : ℝ) / 3 + 1 / 3 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have hnoise : (3 / 5 : ℝ) * c * γ ^ ((5 : ℝ) / 3) * (T : ℝ) ^ ((5 : ℝ) / 3) ≤
      (1 / 4 : ℝ) * c * γ ^ 2 * (T : ℝ) ^ 2 := by
    have heq : (3 / 5 : ℝ) * c * γ ^ ((5 : ℝ) / 3) * (T : ℝ) ^ ((5 : ℝ) / 3) =
        (1 / 4 : ℝ) * c * γ ^ 2 * (A * (T : ℝ) ^ ((5 : ℝ) / 3)) := by
      dsimp only [A]
      field_simp [hγ13.ne']
      linarith [hγ_id]
    rw [heq]
    exact mul_le_mul_of_nonneg_left hT53 (mul_nonneg (mul_nonneg (by norm_num) hc.le) (sq_nonneg γ))
  have hquad : (3 / 8 : ℝ) * (T : ℝ) ^ 2 ≤ (T : ℝ) * ((T : ℝ) - 1) / 2 := by nlinarith
  have hdrift : (3 / 8 : ℝ) * c * γ ^ 2 * (T : ℝ) ^ 2 ≤
      c * γ ^ 2 * ((T : ℝ) * ((T : ℝ) - 1) / 2) := by
    have := mul_le_mul_of_nonneg_left hquad (mul_nonneg hc.le (sq_nonneg γ))
    linarith
  have hT_le_sq : (T : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
  have hK_le : S₀ - B ≤ K * (T : ℝ) := ((div_le_iff₀ hK).mp hTB).trans_eq (mul_comm _ _)
  have hKT_le : K * (T : ℝ) ≤ (1 / 8 : ℝ) * c * γ ^ 2 * (T : ℝ) ^ 2 := by
    dsimp only [K]
    nlinarith [mul_nonneg hc.le (sq_nonneg γ)]
  linarith

end Helpers

/-! ## Conditional Expectation of Realization Noise -/

section CondExpHelpers

private lemma integrable_finset_sum_fun {Ω ι : Type*} {m₀ : MeasurableSpace Ω}
    (s : Finset ι) {μ : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | cons a s ha ih =>
    have h1 : (fun ω ↦ ∑ i ∈ Finset.cons a s ha, f i ω) =
        fun ω ↦ f a ω + ∑ i ∈ s, f i ω := funext fun ω ↦ Finset.sum_cons _
    rw [h1]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma condExp_finset_sum_fun {Ω ι : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    μ[fun ω ↦ ∑ i ∈ s, f i ω | m] =ᵐ[μ] fun ω ↦ ∑ i ∈ s, μ[f i | m] ω := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact Filter.EventuallyEq.of_eq (condExp_zero (m := m) (μ := μ))
  | cons a s ha ih =>
    have hrest : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ :=
      integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have hfun : (fun ω ↦ ∑ i ∈ Finset.cons a s ha, f i ω) =
        (fun ω ↦ f a ω) + (fun ω ↦ ∑ i ∈ s, f i ω) :=
      funext fun ω ↦ Finset.sum_cons _
    rw [hfun]
    have hadd := condExp_add (hf a (Finset.mem_cons_self a s)) hrest m
    filter_upwards [hadd, ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)] with ω hω1 hω2
    simp only [Pi.add_apply] at hω1
    rw [hω1, hω2, Finset.sum_cons]

private lemma condExp_purePayoffVector_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {u : ι → (∀ j, A j) → ℝ} {K : ι → DecomposableKernel} {γ : ℝ}
    {y₀ : ∀ i, A i → ℝ} {y p : ℕ → Ω → ∀ i, A i → ℝ}
    {x : ℕ → Ω → ∀ i, Convexity.StdSimplex ℝ (A i)} {a : ℕ → Ω → ∀ i, A i}
    (hReal : IsRealizationFtxl u K γ y₀ μ ℱ y p x a)
    {k : ℕ} (hk : 1 ≤ k) (i : ι) (α : A i) :
    μ[fun ω ↦ purePayoffVector u i (a k ω) α | ℱ k] =ᵐ[μ]
      fun ω ↦ payoffVector u i (x k ω) α := by
  classical
  obtain ⟨-, -, ha_meas, ha_law, -⟩ := (isRealizationFtxl_iff ..).mp hReal
  have hdecomp : (fun ω ↦ purePayoffVector u i (a k ω) α) =
      fun ω ↦ ∑ b : ∀ j, A j,
        purePayoffVector u i b α • {ω' | a k ω' = b}.indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    have hterm : ∀ b : ∀ j, A j,
        purePayoffVector u i b α • {ω' | a k ω' = b}.indicator (fun _ ↦ (1 : ℝ)) ω =
          if b = a k ω then purePayoffVector u i (a k ω) α else 0 := fun b ↦ by
      by_cases hb : b = a k ω
      · subst hb
        rw [Set.indicator_of_mem (rfl : a k ω = a k ω)]
        simp
      · have hnot : ω ∉ {ω' | a k ω' = b} := fun h ↦ hb h.symm
        simp [hb, Set.indicator_of_notMem hnot]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hint_ind : ∀ b : ∀ j, A j,
      Integrable (fun ω ↦ purePayoffVector u i b α •
        {ω' | a k ω' = b}.indicator (fun _ ↦ (1 : ℝ)) ω) μ := fun b ↦ by
    simpa only [smul_eq_mul] using
      ((integrable_const (1 : ℝ)).indicator
        (ℱ.le (k + 1) _ (ha_meas k hk b))).const_mul (purePayoffVector u i b α)
  rw [hdecomp]
  have hsum := condExp_finset_sum_fun (m := ℱ k) (μ := μ) Finset.univ fun b _ ↦ hint_ind b
  have hterm_ae : ∀ b : ∀ j, A j,
      μ[fun ω ↦ purePayoffVector u i b α •
        {ω' | a k ω' = b}.indicator (fun _ ↦ (1 : ℝ)) ω | ℱ k] =ᵐ[μ]
      fun ω ↦ (∏ j, (x k ω j).weights (b j)) * purePayoffVector u i b α := fun b ↦ by
    have hsmul := condExp_smul (m := ℱ k) (μ := μ) (purePayoffVector u i b α)
      ({ω' | a k ω' = b}.indicator (fun _ ↦ (1 : ℝ)))
    filter_upwards [hsmul, ha_law k hk b] with ω h1 h2
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    change μ[purePayoffVector u i b α •
      {ω' | a k ω' = b}.indicator (fun _ ↦ (1 : ℝ)) | ℱ k] ω = _
    rw [h1, h2, mul_comm]
  have hall : ∀ᵐ ω ∂μ, ∀ b : ∀ j, A j,
      μ[fun ω' ↦ purePayoffVector u i b α •
        {ω'' | a k ω'' = b}.indicator (fun _ ↦ (1 : ℝ)) ω' | ℱ k] ω =
      (∏ j, (x k ω j).weights (b j)) * purePayoffVector u i b α :=
    ae_all_iff.mpr hterm_ae
  filter_upwards [hsum, hall] with ω hω1 hω2
  rw [hω1, payoffVector_eq_sum_pure]
  exact Finset.sum_congr rfl fun b _ ↦ hω2 b

private lemma stronglyMeasurable_payoffVector_x {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {u : ι → (∀ j, A j) → ℝ} {K : ι → DecomposableKernel} {γ : ℝ}
    {y₀ : ∀ i, A i → ℝ} {y p : ℕ → Ω → ∀ i, A i → ℝ}
    {x : ℕ → Ω → ∀ i, Convexity.StdSimplex ℝ (A i)} {a : ℕ → Ω → ∀ i, A i}
    (hReal : IsRealizationFtxl u K γ y₀ μ ℱ y p x a)
    {k : ℕ} (hk : 1 ≤ k) (i : ι) (α : A i) :
    StronglyMeasurable[ℱ k] (fun ω ↦ payoffVector u i (x k ω) α) := by
  obtain ⟨-, hy_meas, -, -, hrec⟩ := (isRealizationFtxl_iff ..).mp hReal
  have hfun : (fun ω ↦ payoffVector u i (x k ω) α) =
      (fun z : ∀ j, A j → ℝ ↦ payoffField u (mirrorProfile K z) i α) ∘ y k := by
    ext ω
    have hx := ((isDiscreteFtxlRec_iff ..).mp (hrec ω)).2.2.2 k hk
    simp only [Function.comp_apply, payoffField_apply, hx]
  rw [hfun]
  have hcont : Continuous (fun z : ∀ j, A j → ℝ ↦ payoffField u (mirrorProfile K z) i α) :=
    (continuous_apply α).comp
      ((continuous_apply i).comp ((continuous_payoffField u).comp (continuous_mirrorProfile K)))
  exact hcont.comp_stronglyMeasurable (hy_meas k hk)

private lemma stronglyMeasurable_purePayoffVector_a {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {u : ι → (∀ j, A j) → ℝ} {K : ι → DecomposableKernel} {γ : ℝ}
    {y₀ : ∀ i, A i → ℝ} {y p : ℕ → Ω → ∀ i, A i → ℝ}
    {x : ℕ → Ω → ∀ i, Convexity.StdSimplex ℝ (A i)} {a : ℕ → Ω → ∀ i, A i}
    (hReal : IsRealizationFtxl u K γ y₀ μ ℱ y p x a)
    {k : ℕ} (hk : 1 ≤ k) (i : ι) (α : A i) :
    StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ purePayoffVector u i (a k ω) α) := by
  classical
  obtain ⟨-, -, ha_meas, -, -⟩ := (isRealizationFtxl_iff ..).mp hReal
  let : MeasurableSpace Ω := ℱ (k + 1)
  have hdecomp : (fun ω ↦ purePayoffVector u i (a k ω) α) =
      fun ω ↦ ∑ b : ∀ j, A j,
        {ω' | a k ω' = b}.indicator (fun _ ↦ purePayoffVector u i b α) ω := by
    ext ω
    have hterm : ∀ b : ∀ j, A j,
        {ω' | a k ω' = b}.indicator (fun _ ↦ purePayoffVector u i b α) ω =
          if b = a k ω then purePayoffVector u i (a k ω) α else 0 := fun b ↦ by
      by_cases hb : b = a k ω
      · subst hb
        rw [Set.indicator_of_mem (rfl : a k ω = a k ω)]
        simp
      · have hnot : ω ∉ {ω' | a k ω' = b} := fun h ↦ hb h.symm
        simp [hb, Set.indicator_of_notMem hnot]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hdecomp]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun b _ ↦
    stronglyMeasurable_const.indicator (ha_meas k hk b)

private lemma discrete_ftxl_score_diff_decomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {u : ι → (∀ j, A j) → ℝ} {K : ι → DecomposableKernel} {γ : ℝ}
    {y p : ℕ → ∀ i, A i → ℝ} {x : ℕ → ∀ i, Convexity.StdSimplex ℝ (A i)}
    {a : ℕ → ∀ i, A i}
    (hRec : IsDiscreteFtxlRec K γ (fun n i ↦ purePayoffVector u i (a n)) y p x)
    (aStar : ∀ i, A i) (i : ι) (β : A i) {T : ℕ} (hT : 1 ≤ T) :
    y T i β - y T i (aStar i) =
      (y 1 i β - y 1 i (aStar i)) +
        ∑ m ∈ Finset.Ico 1 T,
          γ * ((∑ j ∈ Finset.Icc 1 m,
            γ * (payoffVector u i (x j) β - payoffVector u i (x j) (aStar i))) +
            ∑ j ∈ Finset.Icc 1 m,
              γ * ((purePayoffVector u i (a j) β - purePayoffVector u i (a j) (aStar i)) -
                (payoffVector u i (x j) β - payoffVector u i (x j) (aStar i)))) := by
  obtain ⟨hp1, hp_rec, hy_rec, -⟩ := (isDiscreteFtxlRec_iff ..).mp hRec
  have hp_sum : ∀ m : ℕ, p (m + 1) i β - p (m + 1) i (aStar i) =
      (∑ j ∈ Finset.Icc 1 m, γ * (payoffVector u i (x j) β - payoffVector u i (x j) (aStar i))) +
        ∑ j ∈ Finset.Icc 1 m,
          γ * ((purePayoffVector u i (a j) β - purePayoffVector u i (a j) (aStar i)) -
            (payoffVector u i (x j) β - payoffVector u i (x j) (aStar i))) := by
    intro m
    induction m with
    | zero => simp [hp1]
    | succ m ih =>
      have hstep := hp_rec (m + 1) (by omega)
      have hβ := congrArg (fun f ↦ f i β) hstep
      have hα := congrArg (fun f ↦ f i (aStar i)) hstep
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hβ hα
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1),
        Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      linarith
  have hy_sum : ∀ n : ℕ, 1 ≤ n →
      y n i β - y n i (aStar i) =
        (y 1 i β - y 1 i (aStar i)) +
          ∑ m ∈ Finset.Ico 1 n, γ * (p (m + 1) i β - p (m + 1) i (aStar i)) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le hn with h1 | hgt
      · have hn0 : n = 0 := by omega
        subst hn0
        simp
      · have hn1 : 1 ≤ n := by omega
        have hstep := hy_rec n hn1
        have hβ := congrArg (fun f ↦ f i β) hstep
        have hα := congrArg (fun f ↦ f i (aStar i)) hstep
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hβ hα
        rw [Finset.sum_Ico_succ_top hn1]
        linarith [ih hn1]
  rw [hy_sum T hT]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ by rw [hp_sum m]

end CondExpHelpers

/-! ## Local High-Probability Convergence of Realization-Based `(FTXL)` -/

section MainTheorems

/-- Local high-probability convergence of realization-based stochastic discrete-time `(FTXL)`
around a pure strict Nash equilibrium (`thm:FTXL-pure`): for any failure tolerance `δ > 0`,
there exists `γ₀ > 0` such that for every `0 < γ < γ₀`, there is a neighborhood `U` of the pure
equilibrium profile such that any `IsRealizationFtxl` trajectory initialized with
`mirrorProfile K y₀ ∈ U` converges to equilibrium on a measurable event `E` of probability at
least `1 - δ`, and under the negentropy / logit kernel satisfies the stretched-exponential rate
`exp (C - eqDrift u aStar * γ ^ 2 * (T * (T - 1) / 2) + (3 / 5) * eqDrift u aStar *
γ ^ (5 / 3) * T ^ (5 / 3))` for all `ω ∈ E` and `T ≥ 1`. -/
theorem thm_FTXL_pure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel)
    {aStar : ∀ i, A i}
    (hStrict : IsStrictMixedNashEquilibrium u (fun i ↦ Convexity.StdSimplex.single (aStar i)))
    (hnt : ∃ i, Nontrivial (A i)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ₀ > 0, ∀ {γ : ℝ}, 0 < γ → γ < γ₀ →
      ∃ U ∈ 𝓝 (fun i ↦ Convexity.StdSimplex.single (aStar i)),
        ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
          (ℱ : Filtration ℕ mΩ) (y p : ℕ → Ω → ∀ i, A i → ℝ)
          (x : ℕ → Ω → ∀ i, Convexity.StdSimplex ℝ (A i)) (a : ℕ → Ω → ∀ i, A i)
          (y₀ : ∀ i, A i → ℝ),
          IsRealizationFtxl u K γ y₀ μ ℱ y p x a →
          mirrorProfile K y₀ ∈ U →
          ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
            E ⊆ {ω | Tendsto (fun n ↦ x n ω) atTop
              (𝓝 (fun i ↦ Convexity.StdSimplex.single (aStar i)))} ∧
            ((∀ i, K i = negEntropyKernel) →
              ∃ C > 0, ∀ ω ∈ E, ∀ T : ℕ, 1 ≤ T →
                profileDist (x T ω) (fun i ↦ Convexity.StdSimplex.single (aStar i)) ≤
                  Real.exp (C - eqDrift u aStar * γ ^ 2 * ((T : ℝ) * ((T : ℝ) - 1) / 2) +
                    (3 / 5 : ℝ) * eqDrift u aStar * γ ^ ((5 : ℝ) / 3) *
                      (T : ℝ) ^ ((5 : ℝ) / 3))) := by
  let xStar : ∀ i, Convexity.StdSimplex ℝ (A i) := fun i ↦ Convexity.StdSimplex.single (aStar i)
  set c : ℝ := eqDrift u aStar
  have hc0 : 0 < c := eqDrift_pos hStrict hnt
  have hc_lt : c < eqGap u aStar := by
    dsimp only [c]; rw [eqDrift_def]; linarith [eqGap_pos hStrict hnt]
  obtain ⟨M, hM_pos, hM⟩ := score_dom_of_strictNE u K hnt hc_lt
  obtain ⟨δU, hδU_pos, hδU⟩ := exists_delta_score_diff_lt K aStar (M + c)
  let B_u : ℝ := (∑ i : ι, ∑ b : ∀ j, A j, |u i b|) + 1
  have hBu_ge1 : 1 ≤ B_u := by
    have hnn : 0 ≤ ∑ i : ι, ∑ b : ∀ j, A j, |u i b| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp only [B_u]; linarith
  have hBu_bound : ∀ i b, |u i b| ≤ B_u := fun i b ↦ by
    have h1 : |u i b| ≤ ∑ b' : ∀ j, A j, |u i b'| :=
      Finset.single_le_sum (f := fun b' : ∀ j, A j ↦ |u i b'|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ b)
    have h2 : (∑ b' : ∀ j, A j, |u i b'|) ≤ ∑ j : ι, ∑ b' : ∀ k, A k, |u j b'| :=
      Finset.single_le_sum (f := fun j : ι ↦ ∑ b' : ∀ k, A k, |u j b'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    dsimp only [B_u]; linarith
  let σ₀ : ℝ := 4 * B_u
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; linarith
  let Kconst : ℝ := (MeasureTheory.discreteBdgConst 8 / (c / 2) ^ (8 : ℝ)) * σ₀ ^ (8 : ℝ)
  have hKconst_pos : 0 < Kconst := mul_pos
    (div_pos (MeasureTheory.discreteBdgConst_pos 8) (Real.rpow_pos_of_pos (half_pos hc0) _))
    (Real.rpow_pos_of_pos hσ₀_pos _)
  have hsumm_p : Summable (fun n : ℕ ↦ ((n : ℝ) ^ ((4 : ℝ) / 3))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hsumm : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3))⁻¹) :=
    (summable_nat_add_iff 1).mpr hsumm_p
  let Szeta : ℝ := ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3))⁻¹
  have hSzeta_nn : 0 ≤ Szeta := tsum_nonneg fun n ↦
    inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let Ctail : ℝ := ((nonEqPairs aStar).card : ℝ) * Kconst * Szeta + 1
  have hCtail_pos : 0 < Ctail := by
    have hnn : 0 ≤ ((nonEqPairs aStar).card : ℝ) * Kconst * Szeta :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hKconst_pos.le) hSzeta_nn
    dsimp only [Ctail]; linarith
  let γ₀ : ℝ := min 1 (δ / Ctail)
  have hγ₀_pos : 0 < γ₀ := lt_min zero_lt_one (div_pos hδ hCtail_pos)
  refine ⟨γ₀, hγ₀_pos, fun {γ} hγ0 hγlt ↦ ?_⟩
  have hγ1 : γ ≤ 1 := (lt_of_lt_of_le hγlt (min_le_left _ _)).le
  have hγ_tail : ((nonEqPairs aStar).card : ℝ) * Kconst * Szeta * γ ^ ((8 : ℝ) / 3) ≤ δ := by
    have hpow : γ ^ ((8 : ℝ) / 3) ≤ γ := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hγ0 hγ1 (by norm_num : (1 : ℝ) ≤ 8 / 3)
    have hlt_d : γ < δ / Ctail := lt_of_lt_of_le hγlt (min_le_right _ _)
    have hCγ : Ctail * γ ≤ δ := ((lt_div_iff₀' hCtail_pos).mp hlt_d).le
    have hle1 : ((nonEqPairs aStar).card : ℝ) * Kconst * Szeta ≤ Ctail := by
      dsimp only [Ctail]; linarith
    calc ((nonEqPairs aStar).card : ℝ) * Kconst * Szeta * γ ^ ((8 : ℝ) / 3)
        ≤ Ctail * γ ^ ((8 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right hle1 (Real.rpow_nonneg hγ0.le _)
      _ ≤ Ctail * γ := mul_le_mul_of_nonneg_left hpow hCtail_pos.le
      _ ≤ δ := hCγ
  let U : Set (∀ i, Convexity.StdSimplex ℝ (A i)) := {z | profileDist z xStar < δU}
  refine ⟨U, profileDist_lt_mem_nhds xStar hδU_pos,
    fun {Ω} {mΩ} μ _ ℱ y p x a y₀ hReal hy₀U ↦ ?_⟩
  obtain ⟨hy1, hy_meas, ha_meas, -, hrec⟩ := (isRealizationFtxl_iff ..).mp hReal
  let G : ℕ → Set Ω := fun k ↦
    {ω | ∀ m ∈ Finset.Icc 1 k, ∀ i, ∀ β ≠ aStar i, M < y m ω i (aStar i) - y m ω i β}
  have hG_meas : ∀ k ≥ 1, MeasurableSet[ℱ k] (G k) := fun k _ ↦ by
    have hGeq : G k = ⋂ m ∈ Finset.Icc 1 k, ⋂ q ∈ nonEqPairs aStar,
        {ω | M < y m ω q.1 (aStar q.1) - y m ω q.1 q.2} := by
      ext ω
      simp only [G, Set.mem_ofPred_eq, Set.mem_iInter, mem_nonEqPairs_iff, Sigma.forall]
    rw [hGeq]
    refine MeasurableSet.biInter (Finset.Icc 1 k).countable_toSet fun m hm ↦
      MeasurableSet.biInter (nonEqPairs aStar).countable_toSet fun q _ ↦ ?_
    have hcont : Continuous (fun z : ∀ j, A j → ℝ ↦ z q.1 (aStar q.1) - z q.1 q.2) := by
      fun_prop
    have hsm : StronglyMeasurable[ℱ k] (fun ω ↦ y m ω q.1 (aStar q.1) - y m ω q.1 q.2) :=
      (hcont.comp_stronglyMeasurable (hy_meas m (Finset.mem_Icc.mp hm).1)).mono
        (ℱ.mono (Finset.mem_Icc.mp hm).2)
    exact hsm.measurable measurableSet_Ioi
  let ζ : ℕ → Ω → ∀ i, A i → ℝ := fun k ω i β ↦
    (purePayoffVector u i (a k ω) β - purePayoffVector u i (a k ω) (aStar i)) -
      (payoffVector u i (x k ω) β - payoffVector u i (x k ω) (aStar i))
  let ξ' : ℕ → Ω → ∀ i, A i → ℝ := fun k ω i β ↦
    (G k).indicator (fun ω' ↦ ζ k ω' i β) ω
  have hζ_bound : ∀ k ω i β, |ζ k ω i β| ≤ σ₀ := fun k ω i β ↦ by
    have h1 : |purePayoffVector u i (a k ω) β| ≤ B_u := by
      rw [purePayoffVector_apply]; exact hBu_bound i _
    have h2 : |purePayoffVector u i (a k ω) (aStar i)| ≤ B_u := by
      rw [purePayoffVector_apply]; exact hBu_bound i _
    have h3 : |payoffVector u i (x k ω) β| ≤ B_u := abs_payoffVector_le u hBu_bound i (x k ω) β
    have h4 : |payoffVector u i (x k ω) (aStar i)| ≤ B_u :=
      abs_payoffVector_le u hBu_bound i (x k ω) (aStar i)
    have h5 : |purePayoffVector u i (a k ω) β - purePayoffVector u i (a k ω) (aStar i)| ≤
        2 * B_u := (abs_sub _ _).trans (by linarith)
    have h6 : |payoffVector u i (x k ω) β - payoffVector u i (x k ω) (aStar i)| ≤ 2 * B_u :=
      (abs_sub _ _).trans (by linarith)
    exact (abs_sub _ _).trans (by dsimp only [σ₀]; linarith)
  have hξ'_bound : ∀ k ω i β, |ξ' k ω i β| ≤ σ₀ := fun k ω i β ↦ by
    dsimp only [ξ']
    by_cases hω : ω ∈ G k
    · rw [Set.indicator_of_mem hω]; exact hζ_bound k ω i β
    · rw [Set.indicator_of_notMem hω, abs_zero]; exact hσ₀_pos.le
  have hζ_meas : ∀ k ≥ 1, ∀ i β, StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ ζ k ω i β) :=
    fun k hk i β ↦ by
      have ha1 := stronglyMeasurable_purePayoffVector_a hReal hk i β
      have ha2 := stronglyMeasurable_purePayoffVector_a hReal hk i (aStar i)
      have hx1 := (stronglyMeasurable_payoffVector_x hReal hk i β).mono (ℱ.mono (Nat.le_succ k))
      have hx2 := (stronglyMeasurable_payoffVector_x hReal hk i (aStar i)).mono
        (ℱ.mono (Nat.le_succ k))
      exact (ha1.sub ha2).sub (hx1.sub hx2)
  have hξ'_meas : ∀ k ≥ 1, ∀ i β, StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ ξ' k ω i β) :=
    fun k hk i β ↦
      (hζ_meas k hk i β).indicator (ℱ.mono (Nat.le_succ k) _ (hG_meas k hk))
  have hζ_int : ∀ k ≥ 1, ∀ i β, Integrable (fun ω ↦ ζ k ω i β) μ := fun k hk i β ↦
    (integrable_const σ₀).mono' ((hζ_meas k hk i β).mono (ℱ.le (k + 1))).aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hζ_bound k ω i β)
  have hξ'_qint : ∀ k ≥ 1, ∀ i β, Integrable (fun ω ↦ |ξ' k ω i β| ^ (8 : ℝ)) μ :=
    fun k hk i β ↦
      (integrable_const (σ₀ ^ (8 : ℝ))).mono'
        ((((hξ'_meas k hk i β).mono (ℱ.le (k + 1))).norm.measurable.pow_const
          (8 : ℝ)).aestronglyMeasurable.congr (.of_forall fun ω ↦ by simp [Real.norm_eq_abs]))
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          exact Real.rpow_le_rpow (abs_nonneg _) (hξ'_bound k ω i β) (by norm_num))
  have hξ'_qbound : ∀ k ≥ 1, ∀ i β, ∫ ω, |ξ' k ω i β| ^ (8 : ℝ) ∂μ ≤ σ₀ ^ (8 : ℝ) :=
    fun k hk i β ↦ by
      have hle := integral_mono (hξ'_qint k hk i β) (integrable_const (σ₀ ^ (8 : ℝ))) fun ω ↦
        Real.rpow_le_rpow (abs_nonneg _) (hξ'_bound k ω i β) (by norm_num)
      simpa [integral_const, probReal_univ] using hle
  have hξ'_ce : ∀ k ≥ 1, ∀ i β, μ[fun ω ↦ ξ' k ω i β | ℱ k] =ᵐ[μ] 0 := fun k hk i β ↦ by
    have ha_int : ∀ α : A i, Integrable (fun ω ↦ purePayoffVector u i (a k ω) α) μ := fun α ↦
      (integrable_const B_u).mono'
        ((stronglyMeasurable_purePayoffVector_a hReal hk i α).mono
          (ℱ.le (k + 1))).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, purePayoffVector_apply]; exact hBu_bound i _)
    have hx_int : ∀ α : A i, Integrable (fun ω ↦ payoffVector u i (x k ω) α) μ := fun α ↦
      (integrable_const B_u).mono'
        ((stronglyMeasurable_payoffVector_x hReal hk i α).mono (ℱ.le k)).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact abs_payoffVector_le u hBu_bound i (x k ω) α)
    have hce_a : μ[fun ω ↦ purePayoffVector u i (a k ω) β -
        purePayoffVector u i (a k ω) (aStar i) | ℱ k] =ᵐ[μ]
        fun ω ↦ payoffVector u i (x k ω) β - payoffVector u i (x k ω) (aStar i) := by
      change μ[(fun ω ↦ purePayoffVector u i (a k ω) β) -
          (fun ω ↦ purePayoffVector u i (a k ω) (aStar i)) | ℱ k] =ᵐ[μ]
        fun ω ↦ payoffVector u i (x k ω) β - payoffVector u i (x k ω) (aStar i)
      filter_upwards [condExp_sub (ha_int β) (ha_int (aStar i)) (ℱ k),
        condExp_purePayoffVector_eq hReal hk i β,
        condExp_purePayoffVector_eq hReal hk i (aStar i)] with ω hsub h1 h2
      simp only [Pi.sub_apply] at hsub
      rw [hsub, h1, h2]
    have hce_x : μ[fun ω ↦ payoffVector u i (x k ω) β -
        payoffVector u i (x k ω) (aStar i) | ℱ k] =
        fun ω ↦ payoffVector u i (x k ω) β - payoffVector u i (x k ω) (aStar i) :=
      condExp_of_stronglyMeasurable (ℱ.le k)
        ((stronglyMeasurable_payoffVector_x hReal hk i β).sub
          (stronglyMeasurable_payoffVector_x hReal hk i (aStar i)))
        ((hx_int β).sub (hx_int (aStar i)))
    have hce_ζ : μ[fun ω ↦ ζ k ω i β | ℱ k] =ᵐ[μ] 0 := by
      have hha : Integrable (fun ω ↦ purePayoffVector u i (a k ω) β -
          purePayoffVector u i (a k ω) (aStar i)) μ := (ha_int β).sub (ha_int (aStar i))
      have hhx : Integrable (fun ω ↦ payoffVector u i (x k ω) β -
          payoffVector u i (x k ω) (aStar i)) μ := (hx_int β).sub (hx_int (aStar i))
      change μ[(fun ω ↦ purePayoffVector u i (a k ω) β -
            purePayoffVector u i (a k ω) (aStar i)) -
          (fun ω ↦ payoffVector u i (x k ω) β -
            payoffVector u i (x k ω) (aStar i)) | ℱ k] =ᵐ[μ] 0
      filter_upwards [condExp_sub hha hhx (ℱ k), hce_a] with ω hsub ha
      simp only [Pi.sub_apply, Pi.zero_apply] at hsub ⊢
      rw [hsub, ha, hce_x, sub_self]
    have hind := condExp_indicator (hζ_int k hk i β) (hG_meas k hk)
    filter_upwards [hind, hce_ζ] with ω h1 h2
    change μ[(G k).indicator (fun ω' ↦ ζ k ω' i β) | ℱ k] ω = 0
    rw [h1]
    by_cases hω : ω ∈ G k
    · rw [Set.indicator_of_mem hω, h2]; rfl
    · rw [Set.indicator_of_notMem hω]
  let Bad : (Σ i, A i) → ℕ → Set Ω := fun q n ↦
    {ω | (c / 2) * (γ * (n : ℝ)) ^ ((2 : ℝ) / 3) <
      |∑ j ∈ Finset.Icc 1 n, γ * ξ' j ω q.1 q.2|}
  let BadAll : Set Ω := ⋃ q ∈ nonEqPairs aStar, ⋃ n : ℕ, Bad q (n + 1)
  let E : Set Ω := BadAllᶜ
  have hBad_meas : ∀ q n, MeasurableSet (Bad q (n + 1)) := fun q n ↦ by
    have hsm : StronglyMeasurable (fun ω ↦ ∑ j ∈ Finset.Icc 1 (n + 1), γ * ξ' j ω q.1 q.2) :=
      Finset.stronglyMeasurable_fun_sum (Finset.Icc 1 (n + 1)) fun j hj ↦
        ((hξ'_meas j (Finset.mem_Icc.mp hj).1 q.1 q.2).mono (ℱ.le (j + 1))).const_mul γ
    exact (continuous_abs.comp_stronglyMeasurable hsm).measurable measurableSet_Ioi
  have hBadAll_meas : MeasurableSet BadAll :=
    MeasurableSet.biUnion (Finset.countable_toSet _) fun q _ ↦
      MeasurableSet.iUnion fun n ↦ hBad_meas q n
  have hBad_prob : ∀ q ∈ nonEqPairs aStar, ∀ n : ℕ,
      μ.real (Bad q (n + 1)) ≤
        Kconst * γ ^ ((8 : ℝ) / 3) * (((n + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3))⁻¹ := fun q _ n ↦ by
    have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
    have hS_eq : ∑ _k ∈ Finset.Icc 1 (n + 1), γ = γ * ((n + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
    have hS_pos : 0 < ∑ _k ∈ Finset.Icc 1 (n + 1), γ := by
      rw [hS_eq]; exact mul_pos hγ0 (Nat.cast_pos.mpr hn1)
    have hsub : Bad q (n + 1) ⊆
        {ω | (c / 2) * (∑ _k ∈ Finset.Icc 1 (n + 1), γ) ^ ((2 : ℝ) / 3) <
          Finset.sup' (Finset.Icc 1 (n + 1)) (Finset.nonempty_Icc.mpr hn1)
            fun k ↦ |∑ j ∈ Finset.Icc 1 k, γ * ξ' j ω q.1 q.2|} := fun ω hω ↦ by
      rw [hS_eq]
      exact lt_of_lt_of_le hω (Finset.le_sup'
        (f := fun k ↦ |∑ j ∈ Finset.Icc 1 k, γ * ξ' j ω q.1 q.2|)
        (Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩))
    have hmb := martingale_maximal_bound_sum (μ := μ) (ℱ := ℱ)
      (γ := fun _ ↦ γ) (σ := fun _ ↦ σ₀) (ξ := fun k ω ↦ ξ' k ω q.1 q.2)
      (q := (8 : ℝ)) (μ_exp := (2 : ℝ) / 3) (c := c / 2)
      (by norm_num) (half_pos hc0) (n + 1) hn1
      (fun _ _ ↦ hγ0.le) hS_pos
      (fun k hk ↦ hξ'_meas k hk q.1 q.2)
      (fun k hk ↦ hξ'_ce k hk q.1 q.2)
      (fun k hk ↦ hξ'_qint k hk q.1 q.2)
      (fun k hk ↦ hξ'_qbound k (Finset.mem_Icc.mp hk).1 q.1 q.2)
    refine (measureReal_mono hsub).trans (hmb.trans_eq ?_)
    have hsum_num :
        ∑ _k ∈ Finset.Icc 1 (n + 1), γ ^ ((8 : ℝ) / 2 + 1) * σ₀ ^ (8 : ℝ) =
          ((n + 1 : ℕ) : ℝ) * (γ ^ (5 : ℝ) * σ₀ ^ (8 : ℝ)) := by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
        show (8 : ℝ) / 2 + 1 = 5 by norm_num]
    have hden_eq :
        (∑ _k ∈ Finset.Icc 1 (n + 1), γ) ^ (1 + (8 : ℝ) * ((2 : ℝ) / 3 - 1 / 2)) =
          γ ^ ((7 : ℝ) / 3) * ((n + 1 : ℕ) : ℝ) ^ ((7 : ℝ) / 3) := by
      rw [hS_eq, show (1 : ℝ) + 8 * (2 / 3 - 1 / 2) = 7 / 3 by norm_num,
        Real.mul_rpow hγ0.le (Nat.cast_nonneg _)]
    have hγ_div : γ ^ (5 : ℝ) / γ ^ ((7 : ℝ) / 3) = γ ^ ((8 : ℝ) / 3) := by
      rw [← Real.rpow_sub hγ0, show (5 : ℝ) - 7 / 3 = 8 / 3 by norm_num]
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hn1
    have hn_div : ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ ((7 : ℝ) / 3) =
        (((n + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3))⁻¹ := by
      conv_lhs => arg 1; rw [← Real.rpow_one ((n + 1 : ℕ) : ℝ)]
      rw [← Real.rpow_sub hn_pos, show (1 : ℝ) - 7 / 3 = -(4 / 3 : ℝ) by norm_num,
        Real.rpow_neg hn_pos.le]
    rw [hsum_num, hden_eq]
    calc (MeasureTheory.discreteBdgConst 8 / (c / 2) ^ (8 : ℝ)) *
            (((n + 1 : ℕ) : ℝ) * (γ ^ (5 : ℝ) * σ₀ ^ (8 : ℝ))) /
            (γ ^ ((7 : ℝ) / 3) * ((n + 1 : ℕ) : ℝ) ^ ((7 : ℝ) / 3))
        = Kconst * (γ ^ (5 : ℝ) / γ ^ ((7 : ℝ) / 3)) *
            (((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ ((7 : ℝ) / 3)) := by
          dsimp only [Kconst]; ring
      _ = Kconst * γ ^ ((8 : ℝ) / 3) * (((n + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3))⁻¹ := by
          rw [hγ_div, hn_div]
  have hE_prob : 1 - δ ≤ μ.real E := by
    have hBadAll_le : μ.real BadAll ≤ δ := by
      have hterm_nn : ∀ n : ℕ,
          0 ≤ Kconst * γ ^ ((8 : ℝ) / 3) * (((n + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3))⁻¹ := fun n ↦
        mul_nonneg (mul_nonneg hKconst_pos.le (Real.rpow_nonneg hγ0.le _))
          (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      have hμ_le : μ BadAll ≤
          ENNReal.ofReal (((nonEqPairs aStar).card : ℝ) * Kconst * Szeta * γ ^ ((8 : ℝ) / 3)) := by
        calc μ BadAll
            ≤ ∑ q ∈ nonEqPairs aStar, μ (⋃ n : ℕ, Bad q (n + 1)) :=
              measure_biUnion_finset_le _ _
          _ ≤ ∑ q ∈ nonEqPairs aStar, ∑' n : ℕ, μ (Bad q (n + 1)) :=
              Finset.sum_le_sum fun q _ ↦ measure_iUnion_le _
          _ ≤ ∑ _q ∈ nonEqPairs aStar,
                ∑' n : ℕ, ENNReal.ofReal
                  (Kconst * γ ^ ((8 : ℝ) / 3) * (((n + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3))⁻¹) := by
              refine Finset.sum_le_sum fun q hq ↦ tsum_le_tsum fun n ↦ ?_
              rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Bad q (n + 1))), ← measureReal_def]
              exact ENNReal.ofReal_le_ofReal (hBad_prob q hq n)
          _ = ∑ _q ∈ nonEqPairs aStar, ENNReal.ofReal (Kconst * γ ^ ((8 : ℝ) / 3) * Szeta) := by
              refine Finset.sum_congr rfl fun _ _ ↦ ?_
              rw [← ENNReal.ofReal_tsum_of_nonneg hterm_nn (hsumm.mul_left _), tsum_mul_left]
          _ = ENNReal.ofReal (((nonEqPairs aStar).card : ℝ) * Kconst * Szeta *
                γ ^ ((8 : ℝ) / 3)) := by
              rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦
                mul_nonneg (mul_nonneg hKconst_pos.le (Real.rpow_nonneg hγ0.le _)) hSzeta_nn),
                Finset.sum_const, nsmul_eq_mul]
              congr 1; ring
      have hreal : μ.real BadAll ≤
          ((nonEqPairs aStar).card : ℝ) * Kconst * Szeta * γ ^ ((8 : ℝ) / 3) := by
        rw [measureReal_def]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ_le).trans_eq
          (ENNReal.toReal_ofReal (mul_nonneg
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hKconst_pos.le) hSzeta_nn)
            (Real.rpow_nonneg hγ0.le _)))
      exact hreal.trans hγ_tail
    rw [show E = BadAllᶜ from rfl, probReal_compl_eq_one_sub hBadAll_meas]
    linarith
  have hy₀_margin : ∀ i, ∀ β ≠ aStar i, y₀ i β - y₀ i (aStar i) < -(M + c) :=
    hδU y₀ hy₀U
  have hscore_E : ∀ ω ∈ E, ∀ T : ℕ, 1 ≤ T → ∀ i, ∀ β ≠ aStar i,
      y T ω i β - y T ω i (aStar i) < -M ∧
      y T ω i β - y T ω i (aStar i) ≤
        (y₀ i β - y₀ i (aStar i)) - c * γ ^ 2 * ((T : ℝ) * ((T : ℝ) - 1) / 2) +
          (3 / 5 : ℝ) * c * γ ^ ((5 : ℝ) / 3) * (T : ℝ) ^ ((5 : ℝ) / 3) := by
    intro ω hω
    have hnotBad : ∀ i, ∀ β ≠ aStar i, ∀ m ≥ 1,
        |∑ j ∈ Finset.Icc 1 m, γ * ξ' j ω i β| ≤ (c / 2) * (γ * (m : ℝ)) ^ ((2 : ℝ) / 3) := by
      intro i β hβ m hm
      by_contra hgt
      rw [not_le] at hgt
      apply hω
      refine Set.mem_biUnion ((mem_nonEqPairs_iff aStar ⟨i, β⟩).mpr hβ) ?_
      refine Set.mem_iUnion.mpr ⟨m - 1, ?_⟩
      have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm
      simpa only [Bad, Set.mem_ofPred_eq, hm_eq] using hgt
    have hind : ∀ n : ℕ, 1 ≤ n →
        ∀ k, 1 ≤ k → k ≤ n → ∀ i, ∀ β ≠ aStar i, M < y k ω i (aStar i) - y k ω i β := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        rcases eq_or_lt_of_le hn with h1 | hgt
        · have hn0 : n = 0 := by omega
          subst hn0
          intro k hk1 hk2 i β hβ
          have hk_eq : k = 1 := by omega
          subst hk_eq
          rw [hy1 ω]
          linarith [hy₀_margin i β hβ]
        · have hn1 : 1 ≤ n := by omega
          have hprev := ih hn1
          intro k hk1 hk2
          rcases lt_or_eq_of_le hk2 with hlt | rfl
          · exact hprev k hk1 (Nat.lt_succ_iff.mp hlt)
          · intro i β hβ
            have hdecomp := discrete_ftxl_score_diff_decomp (hrec ω) aStar i β hn
            have hterm : ∀ m ∈ Finset.Ico 1 (n + 1),
                γ * ((∑ j ∈ Finset.Icc 1 m,
                  γ * (payoffVector u i (x j ω) β - payoffVector u i (x j ω) (aStar i))) +
                  ∑ j ∈ Finset.Icc 1 m, γ * ζ j ω i β) ≤
                  -c * γ ^ 2 * (m : ℝ) + (c / 2) * γ * (γ * (m : ℝ)) ^ ((2 : ℝ) / 3) := by
              intro m hm
              have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
              have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hm).2
              have hdrift_m : ∑ j ∈ Finset.Icc 1 m,
                  γ * (payoffVector u i (x j ω) β - payoffVector u i (x j ω) (aStar i)) ≤
                    -c * γ * (m : ℝ) := by
                calc ∑ j ∈ Finset.Icc 1 m,
                      γ * (payoffVector u i (x j ω) β - payoffVector u i (x j ω) (aStar i))
                    ≤ ∑ _j ∈ Finset.Icc 1 m, γ * (-c) := by
                      refine Finset.sum_le_sum fun j hj ↦ ?_
                      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
                      have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2.trans hmn
                      have hxj := ((isDiscreteFtxlRec_iff ..).mp (hrec ω)).2.2.2 j hj1
                      have hdom := hM (y j ω) (hprev j hj1 hjn) i β hβ
                      rw [← hxj] at hdom
                      exact mul_le_mul_of_nonneg_left (by linarith) hγ0.le
                  _ = -c * γ * (m : ℝ) := by
                      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
              have hnoise_m : ∑ j ∈ Finset.Icc 1 m, γ * ζ j ω i β ≤
                  (c / 2) * (γ * (m : ℝ)) ^ ((2 : ℝ) / 3) := by
                have heq : ∑ j ∈ Finset.Icc 1 m, γ * ζ j ω i β =
                    ∑ j ∈ Finset.Icc 1 m, γ * ξ' j ω i β := by
                  refine Finset.sum_congr rfl fun j hj ↦ ?_
                  have hωG : ω ∈ G j := fun r hr ↦
                    hprev r (Finset.mem_Icc.mp hr).1
                      ((Finset.mem_Icc.mp hr).2.trans ((Finset.mem_Icc.mp hj).2.trans hmn))
                  simp only [ξ', Set.indicator_of_mem hωG]
                rw [heq]
                exact (le_abs_self _).trans (hnotBad i β hβ m hm1)
              have hadd := add_le_add hdrift_m hnoise_m
              have hmul := mul_le_mul_of_nonneg_left hadd hγ0.le
              linarith
            have hsum_le := (Finset.sum_le_sum hterm).trans (sum_Ico_drift_noise_le hc0 hγ0 (n + 1))
            have hy_lt : y (n + 1) ω i β - y (n + 1) ω i (aStar i) < -M := by
              rw [hdecomp, hy1 ω]
              linarith [hy₀_margin i β hβ]
            linarith
    intro T hT i β hβ
    have hM_T : y T ω i β - y T ω i (aStar i) < -M := by linarith [hind T hT T hT le_rfl i β hβ]
    refine ⟨hM_T, ?_⟩
    have hdecomp := discrete_ftxl_score_diff_decomp (hrec ω) aStar i β hT
    have hterm : ∀ m ∈ Finset.Ico 1 T,
        γ * ((∑ j ∈ Finset.Icc 1 m,
          γ * (payoffVector u i (x j ω) β - payoffVector u i (x j ω) (aStar i))) +
          ∑ j ∈ Finset.Icc 1 m, γ * ζ j ω i β) ≤
          -c * γ ^ 2 * (m : ℝ) + (c / 2) * γ * (γ * (m : ℝ)) ^ ((2 : ℝ) / 3) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
      have hdrift_m : ∑ j ∈ Finset.Icc 1 m,
          γ * (payoffVector u i (x j ω) β - payoffVector u i (x j ω) (aStar i)) ≤
            -c * γ * (m : ℝ) := by
        calc ∑ j ∈ Finset.Icc 1 m,
              γ * (payoffVector u i (x j ω) β - payoffVector u i (x j ω) (aStar i))
            ≤ ∑ _j ∈ Finset.Icc 1 m, γ * (-c) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
              have hxj := ((isDiscreteFtxlRec_iff ..).mp (hrec ω)).2.2.2 j hj1
              have hdom := hM (y j ω) (hind j hj1 j hj1 le_rfl) i β hβ
              rw [← hxj] at hdom
              exact mul_le_mul_of_nonneg_left (by linarith) hγ0.le
          _ = -c * γ * (m : ℝ) := by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
      have hnoise_m : ∑ j ∈ Finset.Icc 1 m, γ * ζ j ω i β ≤
          (c / 2) * (γ * (m : ℝ)) ^ ((2 : ℝ) / 3) := by
        have heq : ∑ j ∈ Finset.Icc 1 m, γ * ζ j ω i β =
            ∑ j ∈ Finset.Icc 1 m, γ * ξ' j ω i β := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hωG : ω ∈ G j := fun r hr ↦
            hind j (Finset.mem_Icc.mp hj).1 r (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2
          simp only [ξ', Set.indicator_of_mem hωG]
        rw [heq]
        exact (le_abs_self _).trans (hnotBad i β hβ m hm1)
      have hmul := mul_le_mul_of_nonneg_left (add_le_add hdrift_m hnoise_m) hγ0.le
      linarith
    have hsum_le :
        ∑ m ∈ Finset.Ico 1 T,
          (-c * γ ^ 2 * (m : ℝ) + (c / 2) * γ * (γ * (m : ℝ)) ^ ((2 : ℝ) / 3)) ≤
          -c * γ ^ 2 * ((T : ℝ) * ((T : ℝ) - 1) / 2) +
            (3 / 5 : ℝ) * c * γ ^ ((5 : ℝ) / 3) * (T : ℝ) ^ ((5 : ℝ) / 3) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_Ico_nat_cast]
      have hnoise_sum :
          ∑ m ∈ Finset.Ico 1 T, (c / 2) * γ * (γ * (m : ℝ)) ^ ((2 : ℝ) / 3) =
            (c / 2) * γ ^ ((5 : ℝ) / 3) * ∑ m ∈ Finset.Ico 1 T, (m : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Real.mul_rpow hγ0.le (Nat.cast_nonneg m)]
        have hγ53 : γ * γ ^ ((2 : ℝ) / 3) = γ ^ ((5 : ℝ) / 3) := by
          conv_lhs => arg 1; rw [← Real.rpow_one γ]
          rw [← Real.rpow_add hγ0, show (1 : ℝ) + 2 / 3 = 5 / 3 by norm_num]
        calc (c / 2) * γ * (γ ^ ((2 : ℝ) / 3) * (m : ℝ) ^ ((2 : ℝ) / 3))
            = (c / 2) * (γ * γ ^ ((2 : ℝ) / 3)) * (m : ℝ) ^ ((2 : ℝ) / 3) := by ring
          _ = (c / 2) * γ ^ ((5 : ℝ) / 3) * (m : ℝ) ^ ((2 : ℝ) / 3) := by rw [hγ53]
      rw [hnoise_sum]
      have hcmp := sum_Ico_rpow_le_div (by norm_num : (0 : ℝ) ≤ (2 : ℝ) / 3) T
      rw [show (2 : ℝ) / 3 + 1 = 5 / 3 by norm_num] at hcmp
      have h1 : (c / 2) * γ ^ ((5 : ℝ) / 3) * ∑ m ∈ Finset.Ico 1 T, (m : ℝ) ^ ((2 : ℝ) / 3) ≤
          (3 / 10 : ℝ) * c * γ ^ ((5 : ℝ) / 3) * (T : ℝ) ^ ((5 : ℝ) / 3) := by
        have hmul := mul_le_mul_of_nonneg_left hcmp
          (mul_nonneg (half_pos hc0).le (Real.rpow_nonneg hγ0.le ((5 : ℝ) / 3)))
        linarith
      have h2 : 0 ≤ c * γ ^ ((5 : ℝ) / 3) * (T : ℝ) ^ ((5 : ℝ) / 3) :=
        mul_nonneg (mul_nonneg hc0.le (Real.rpow_nonneg hγ0.le _))
          (Real.rpow_nonneg (Nat.cast_nonneg T) _)
      linarith
    rw [hdecomp, hy1 ω]
    linarith [Finset.sum_le_sum hterm]
  refine ⟨E, hBadAll_meas.compl, hE_prob, ?_, ?_⟩
  · intro ω hω
    have hmir : Tendsto (fun n ↦ mirrorProfile K (y n ω)) atTop (𝓝 xStar) := by
      refine tendsto_mirrorProfile_pure K (fun n ↦ y n ω) aStar fun i β hβ ↦ ?_
      refine tendsto_atBot_mono' atTop ?_
        (tendsto_quad_sub_rpow_atBot hc0 hγ0 (y₀ i β - y₀ i (aStar i)))
      filter_upwards [eventually_ge_atTop 1] with T hT
      exact (hscore_E ω hω T hT i β hβ).2
    refine hmir.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (((isDiscreteFtxlRec_iff ..).mp (hrec ω)).2.2.2 n hn).symm
  · intro hK
    have hne : (nonEqPairs aStar).Nonempty := nonEqPairs_nonempty aStar hnt
    have hι : (Finset.univ : Finset ι).Nonempty := by
      obtain ⟨i, _⟩ := hnt; exact ⟨i, Finset.mem_univ i⟩
    let S : ℝ := (nonEqPairs aStar).sup' hne fun q ↦ y₀ q.1 q.2 - y₀ q.1 (aStar q.1)
    let cardMax : ℝ := Finset.univ.sup' hι fun i ↦ (Fintype.card (A i) : ℝ)
    have hcardMax_pos : 0 < cardMax := by
      obtain ⟨i, _⟩ := hnt
      exact lt_of_lt_of_le (Nat.cast_pos.mpr Fintype.card_pos)
        (Finset.le_sup' (fun j ↦ (Fintype.card (A j) : ℝ)) (Finset.mem_univ i))
    let C : ℝ := max 1 (S + Real.log cardMax)
    refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun ω hω T hT ↦ ?_⟩
    set D : ℝ := c * γ ^ 2 * ((T : ℝ) * ((T : ℝ) - 1) / 2) -
      (3 / 5 : ℝ) * c * γ ^ ((5 : ℝ) / 3) * (T : ℝ) ^ ((5 : ℝ) / 3)
    have hCD : C - D = C - c * γ ^ 2 * ((T : ℝ) * ((T : ℝ) - 1) / 2) +
        (3 / 5 : ℝ) * c * γ ^ ((5 : ℝ) / 3) * (T : ℝ) ^ ((5 : ℝ) / 3) := by
      dsimp only [D]; ring
    rw [← hCD, profileDist_pure_le_iff (x T ω) aStar (Real.exp_pos _).le]
    intro i
    have hxi : x T ω i = logitSimplex (y T ω i) := by
      have hx := ((isDiscreteFtxlRec_iff ..).mp (hrec ω)).2.2.2 T hT
      rw [hx, mirrorProfile_apply, hK i, mirrorSimplex_negEntropyKernel_eq_logitSimplex]
    rw [hxi]
    refine (one_sub_weights_logitSimplex_le (y T ω i) (aStar i)).trans ?_
    have hterm : ∀ β ∈ Finset.univ.filter (· ≠ aStar i),
        Real.exp (y T ω i β - y T ω i (aStar i)) ≤ Real.exp (S - D) := fun β hβ ↦ by
      have hβne : β ≠ aStar i := (Finset.mem_filter.mp hβ).2
      have hq : (⟨i, β⟩ : Σ j, A j) ∈ nonEqPairs aStar := (mem_nonEqPairs_iff aStar _).mpr hβne
      have hy0_le : y₀ i β - y₀ i (aStar i) ≤ S :=
        Finset.le_sup' (f := fun q : Σ j, A j ↦ y₀ q.1 q.2 - y₀ q.1 (aStar q.1)) hq
      have hsc := (hscore_E ω hω T hT i β hβne).2
      exact Real.exp_le_exp.mpr (by dsimp only [D]; linarith)
    calc ∑ β ∈ Finset.univ.filter (· ≠ aStar i), Real.exp (y T ω i β - y T ω i (aStar i))
        ≤ ∑ _β ∈ Finset.univ.filter (· ≠ aStar i), Real.exp (S - D) := Finset.sum_le_sum hterm
      _ = ((Finset.univ.filter (· ≠ aStar i)).card : ℝ) * Real.exp (S - D) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ cardMax * Real.exp (S - D) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact (Nat.cast_le.mpr (Finset.card_le_univ _)).trans
            (Finset.le_sup' (fun j ↦ (Fintype.card (A j) : ℝ)) (Finset.mem_univ i))
      _ = Real.exp (S + Real.log cardMax - D) := by
          rw [show S + Real.log cardMax - D = Real.log cardMax + (S - D) by ring,
            Real.exp_add, Real.exp_log hcardMax_pos]
      _ ≤ Real.exp (C - D) :=
          Real.exp_le_exp.mpr (by linarith [le_max_right 1 (S + Real.log cardMax)])

/-- General strict-equilibrium wrapper for `thm_FTXL_pure` parameterized by an arbitrary mixed
strategy profile `xStar`, extracting its unique pure action profile `aStar`. -/
theorem thm_FTXL_pure_of_strict {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel)
    {xStar : ∀ i, Convexity.StdSimplex ℝ (A i)}
    (hStrict : IsStrictMixedNashEquilibrium u xStar)
    (hnt : ∃ i, Nontrivial (A i)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ aStar : ∀ i, A i,
      xStar = (fun i ↦ Convexity.StdSimplex.single (aStar i)) ∧
      ∃ γ₀ > 0, ∀ {γ : ℝ}, 0 < γ → γ < γ₀ →
        ∃ U ∈ 𝓝 xStar,
          ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
            (ℱ : Filtration ℕ mΩ) (y p : ℕ → Ω → ∀ i, A i → ℝ)
            (x : ℕ → Ω → ∀ i, Convexity.StdSimplex ℝ (A i)) (a : ℕ → Ω → ∀ i, A i)
            (y₀ : ∀ i, A i → ℝ),
            IsRealizationFtxl u K γ y₀ μ ℱ y p x a →
            mirrorProfile K y₀ ∈ U →
            ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
              E ⊆ {ω | Tendsto (fun n ↦ x n ω) atTop (𝓝 xStar)} ∧
              ((∀ i, K i = negEntropyKernel) →
                ∃ C > 0, ∀ ω ∈ E, ∀ T : ℕ, 1 ≤ T →
                  profileDist (x T ω) xStar ≤
                    Real.exp (C - eqDrift u aStar * γ ^ 2 * ((T : ℝ) * ((T : ℝ) - 1) / 2) +
                      (3 / 5 : ℝ) * eqDrift u aStar * γ ^ ((5 : ℝ) / 3) *
                        (T : ℝ) ^ ((5 : ℝ) / 3))) := by
  obtain ⟨aStar, rfl, -⟩ := hStrict.exists_pure
  exact ⟨aStar, rfl, thm_FTXL_pure u K hStrict hnt hδ⟩

/-- Logit specialization of `thm_FTXL_pure`: under realization-based stochastic `(FTXL)` with
logit best responses `x n ω = logitProfile (y n ω)`, trajectories initialized near a strict Nash
equilibrium converge with high probability at the stretched-exponential rate
`exp (C - eqDrift u aStar * γ ^ 2 * (T * (T - 1) / 2) + (3 / 5) * eqDrift u aStar *
γ ^ (5 / 3) * T ^ (5 / 3))`. -/
theorem thm_FTXL_pure_logit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ)
    {aStar : ∀ i, A i}
    (hStrict : IsStrictMixedNashEquilibrium u (fun i ↦ Convexity.StdSimplex.single (aStar i)))
    (hnt : ∃ i, Nontrivial (A i)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ₀ > 0, ∀ {γ : ℝ}, 0 < γ → γ < γ₀ →
      ∃ U ∈ 𝓝 (fun i ↦ Convexity.StdSimplex.single (aStar i)),
        ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
          (ℱ : Filtration ℕ mΩ) (y p : ℕ → Ω → ∀ i, A i → ℝ)
          (a : ℕ → Ω → ∀ i, A i) (y₀ : ∀ i, A i → ℝ),
          IsRealizationFtxl u (fun _ ↦ negEntropyKernel) γ y₀ μ ℱ y p
            (fun n ω ↦ logitProfile (y n ω)) a →
          logitProfile y₀ ∈ U →
          ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
            E ⊆ {ω | Tendsto (fun n ↦ logitProfile (y n ω)) atTop
              (𝓝 (fun i ↦ Convexity.StdSimplex.single (aStar i)))} ∧
            ∃ C > 0, ∀ ω ∈ E, ∀ T : ℕ, 1 ≤ T →
              profileDist (logitProfile (y T ω))
                (fun i ↦ Convexity.StdSimplex.single (aStar i)) ≤
                Real.exp (C - eqDrift u aStar * γ ^ 2 * ((T : ℝ) * ((T : ℝ) - 1) / 2) +
                  (3 / 5 : ℝ) * eqDrift u aStar * γ ^ ((5 : ℝ) / 3) *
                    (T : ℝ) ^ ((5 : ℝ) / 3)) := by
  obtain ⟨γ₀, hγ₀, hpure⟩ := thm_FTXL_pure u (fun _ ↦ negEntropyKernel) hStrict hnt hδ
  refine ⟨γ₀, hγ₀, fun hγ0 hγlt ↦ ?_⟩
  obtain ⟨U, hU, htraj⟩ := hpure hγ0 hγlt
  refine ⟨U, hU, fun μ _ ℱ y p a y₀ hReal hy₀U ↦ ?_⟩
  have hy₀U' : mirrorProfile (fun _ ↦ negEntropyKernel) y₀ ∈ U := by
    rwa [mirrorProfile_negEntropyKernel_eq_logitProfile]
  obtain ⟨E, hEm, hEp, hEc, hEr⟩ := htraj μ ℱ y p (fun n ω ↦ logitProfile (y n ω)) a y₀ hReal hy₀U'
  exact ⟨E, hEm, hEp, hEc, hEr fun _ ↦ rfl⟩

end MainTheorems

end

end Papers.arxiv_2412_20365
