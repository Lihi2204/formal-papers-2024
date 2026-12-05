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

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Discrete-Time Friction Analysis and Sum-Product Identity

This module formalizes the discrete sum-product identity and the exact/repaired convergence rates
for discrete-time `(FTXL)` with vanishing friction $r/n$ and non-vanishing friction $r$ on the
single-player two-action benchmark game for Kyriakos Lotidis, Angeliki Giannou, Panayotis
Mertikopoulos, and Nicholas Bambos, *Accelerated regularized learning in finite N-person games*
(`arXiv:2412.20365v1`).

## Main results

- `Papers.«arxiv-2412.20365».discrete_sum_prod_eq`: closed-form evaluation of the discrete
  sum-product $\sum_{k=1}^{m-1} \prod_{\ell=0}^{k-1} (1 - a/(m - \ell))$ for $m \ge 1$.
- `Papers.«arxiv-2412.20365».singlePlayerGapGame`: single-player two-action game with unit
  payoff gap $u(\mathrm{true}) - u(\mathrm{false}) = 1$.
- `Papers.«arxiv-2412.20365».vanishingFriction_scoreDiff_eq`,
  `Papers.«arxiv-2412.20365».prop_ftxl_vanishing_friction_repaired`: closed-form score
  difference, asymptotic log-rate $-\gamma^2 / (2(\gamma r + 1))$, and two-sided exponential
  sandwich for discrete `(FTXL)` with vanishing friction $r/n$.
- `Papers.«arxiv-2412.20365».constFriction_scoreDiff_eq`,
  `Papers.«arxiv-2412.20365».prop_ftxl_const_friction_repaired`: closed-form score difference
  and sharp asymptotic rate $\exp(C - (\gamma/r) T)$ for discrete `(FTXL)` with non-vanishing
  friction $r > 0$ ($\gamma r < 1$).
-/

namespace Papers.arxiv_2412_20365

open Filter Topology
open scoped BigOperators

public section

/-! ## Discrete Sum-Product Identity and Partial-Product Bounds -/

section DiscreteSums

private noncomputable def sumProdTerm (a : ℝ) (m k : ℕ) : ℝ :=
  ∏ l ∈ Finset.range k, (1 - a / ((m : ℝ) - l))

private noncomputable def sumProd (a : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico 1 m, sumProdTerm a m k

private theorem sumProdTerm_zero (a : ℝ) (m : ℕ) : sumProdTerm a m 0 = 1 := by
  simp [sumProdTerm]

private theorem sumProdTerm_succ (a : ℝ) (m k : ℕ) :
    sumProdTerm a (m + 1) (k + 1) = (1 - a / ((m : ℝ) + 1)) * sumProdTerm a m k := by
  rw [sumProdTerm, Finset.prod_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero, add_sub_add_right_eq_sub]
  rw [mul_comm, sumProdTerm]

private theorem sumProd_succ (a : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    sumProd a (m + 1) = (1 - a / ((m : ℝ) + 1)) * (1 + sumProd a m) := by
  rw [sumProd, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  have hterm : ∑ k ∈ Finset.range m, sumProdTerm a (m + 1) (1 + k) =
      ∑ k ∈ Finset.range m, (1 - a / ((m : ℝ) + 1)) * sumProdTerm a m k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_comm 1 k, sumProdTerm_succ]
  rw [hterm, ← Finset.mul_sum, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hm,
    sumProdTerm_zero, sumProd]

/-- Discrete sum-product identity for all `m ≥ 1` and all `a : ℝ` with `1 + a ≠ 0`
(generalizing `0 < a` to include `a = 0`).

Caveat: the identity requires 1-based indexing `1 ≤ m` (as in the paper's `ℕ = {1, 2, ...}`);
at `m = 0` the left-hand side is `0` while the right-hand side is `-1`. -/
theorem discrete_sum_prod_eq_of_add_one_ne_zero (m : ℕ) (hm : 1 ≤ m) {a : ℝ} (ha : 1 + a ≠ 0) :
    ∑ k ∈ Finset.Ico 1 m, ∏ l ∈ Finset.range k, (1 - a / ((m : ℝ) - l)) =
      ((m : ℝ) - a) / (1 + a) - (1 / (1 + a)) * ∏ l ∈ Finset.Icc 1 m, (1 - a / (l : ℝ)) := by
  change sumProd a m = _
  induction m, hm using Nat.le_induction with
  | base =>
    simp [sumProd]
    field_simp [ha]
    ring
  | succ m hm ih =>
    rw [sumProd_succ a hm, ih, Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [ha, hm1]
    ring

/-- Closed-form discrete sum-product identity for `m ≥ 1` and `a > 0`.

Caveat: requires 1-based indexing `1 ≤ m`; at `m = 0` the left-hand side is `0` while the
right-hand side evaluates to `-1`. -/
theorem discrete_sum_prod_eq (m : ℕ) (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a) :
    ∑ k ∈ Finset.Ico 1 m, ∏ l ∈ Finset.range k, (1 - a / ((m : ℝ) - l)) =
      ((m : ℝ) - a) / (1 + a) - (1 / (1 + a)) * ∏ l ∈ Finset.Icc 1 m, (1 - a / (l : ℝ)) :=
  discrete_sum_prod_eq_of_add_one_ne_zero m hm (by linarith)

/-- Uniform bound on the absolute value of partial products `∏ l ∈ Icc 1 m, |1 - a / l|`
for `0 ≤ a`. -/
theorem prod_one_sub_div_abs_le {a : ℝ} (ha : 0 ≤ a) :
    ∃ B : ℝ, 0 < B ∧ ∀ m : ℕ, ∏ l ∈ Finset.Icc 1 m, |1 - a / (l : ℝ)| ≤ B := by
  let L : ℕ := Nat.ceil a
  let f : ℕ → ℝ := fun l ↦ max 1 |1 - a / (l : ℝ)|
  let Pmax : ℕ → ℝ := fun n ↦ ∏ l ∈ Finset.Icc 1 n, f l
  let B : ℝ := Pmax L
  have hPmax_ge1 : ∀ n : ℕ, 1 ≤ Pmax n := by
    intro n
    induction n with
    | zero => simp [Pmax]
    | succ k ih =>
      dsimp only [Pmax]
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1)]
      exact one_le_mul_of_one_le_of_one_le ih (le_max_left _ _)
  have hPmax_mono : Monotone Pmax := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    dsimp only [Pmax]
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)]
    exact le_mul_of_one_le_right (zero_le_one.trans (hPmax_ge1 n)) (le_max_left _ _)
  refine ⟨B, zero_lt_one.trans_le (hPmax_ge1 L), fun m ↦ ?_⟩
  have hsub : ∀ n : ℕ, ∏ l ∈ Finset.Icc 1 n, |1 - a / (l : ℝ)| ≤ Pmax n := by
    intro n
    induction n with
    | zero => simp [Pmax]
    | succ j ih =>
      dsimp only [Pmax] at ih ⊢
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ j + 1),
        Finset.prod_Icc_succ_top (by omega : 1 ≤ j + 1)]
      exact mul_le_mul ih (le_max_right _ _) (abs_nonneg _) (zero_le_one.trans (hPmax_ge1 j))
  have hleL : ∀ k ≤ L, ∏ l ∈ Finset.Icc 1 k, |1 - a / (l : ℝ)| ≤ B :=
    fun k hk ↦ (hsub k).trans (hPmax_mono hk)
  rcases le_or_gt m L with hmL | hLm
  · exact hleL m hmL
  · obtain hmL : L ≤ m := hLm.le
    clear hLm
    induction m, hmL using Nat.le_induction with
    | base => exact hleL L le_rfl
    | succ m hm ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)]
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have haL : a ≤ (m : ℝ) + 1 :=
        (Nat.le_ceil a).trans (by exact_mod_cast Nat.le_succ_of_le hm)
      have hdiv0 : 0 ≤ a / ((m : ℝ) + 1) := div_nonneg ha hm1.le
      have hdiv1 : a / ((m : ℝ) + 1) ≤ 1 := (div_le_one hm1).mpr haL
      have habs : |1 - a / (((m + 1 : ℕ) : ℝ))| ≤ 1 := by
        push_cast
        rw [abs_of_nonneg (sub_nonneg.mpr hdiv1)]
        linarith
      exact (mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) habs).trans ih

end DiscreteSums

/-! ## Single-Player Two-Action Benchmark Game -/

section SinglePlayerGame

/-- Single-player two-action benchmark game with action space `Bool`, where action `true` yields
payoff `1` and action `false` yields payoff `0`. -/
def singlePlayerGapGame : Unit → (Unit → Bool) → ℝ :=
  fun _ a ↦ if a () then 1 else 0

/-- Definitional formula for `singlePlayerGapGame`. -/
theorem singlePlayerGapGame_def :
    singlePlayerGapGame = fun (_ : Unit) (a : Unit → Bool) ↦ if a () then (1 : ℝ) else 0 :=
  by rfl

/-- Pointwise evaluation formula for `singlePlayerGapGame`. -/
@[simp, grind =]
theorem singlePlayerGapGame_apply (i : Unit) (a : Unit → Bool) :
    singlePlayerGapGame i a = if a () then 1 else 0 :=
  by rfl

/-- Evaluating `payoffVector singlePlayerGapGame` simplifies directly to the pure payoff. -/
theorem payoffVector_singlePlayerGapGame (x : Unit → Convexity.StdSimplex ℝ Bool)
    (i : Unit) (α : Bool) :
    payoffVector singlePlayerGapGame i x α = if α then 1 else 0 := by
  have hupd : Function.update x i (.single α) = fun _ ↦ Convexity.StdSimplex.single α := by
    ext j
    have hij : j = i := Subsingleton.elim j i
    subst hij
    simp
  rw [payoffVector_apply, hupd, GameTheory.mixedPayoff_single, singlePlayerGapGame_apply]

/-- The pure strategy placing full weight on `true` is a strict mixed Nash equilibrium of
`singlePlayerGapGame`. -/
theorem isStrictMixedNashEquilibrium_singlePlayerGapGame :
    IsStrictMixedNashEquilibrium singlePlayerGapGame
      (fun _ ↦ Convexity.StdSimplex.single true) := by
  rw [isStrictMixedNashEquilibrium_iff]
  intro i τ hτ
  have hi : i = () := Subsingleton.elim i ()
  subst hi
  have hupd : Function.update (fun _ : Unit ↦ Convexity.StdSimplex.single (R := ℝ) true) () τ =
      fun _ ↦ τ := by
    ext j
    have hj : j = () := Subsingleton.elim j ()
    subst hj
    simp
  rw [hupd, GameTheory.mixedPayoff_single, singlePlayerGapGame_apply]
  have hmix : GameTheory.mixedPayoff singlePlayerGapGame () (fun _ ↦ τ) = τ.weights true := by
    rw [GameTheory.mixedPayoff_apply]
    let e : (Unit → Bool) ≃ Bool :=
      { toFun := fun a ↦ a ()
        invFun := fun b _ ↦ b
        left_inv := fun a ↦ by ext j; simp
        right_inv := fun b ↦ rfl }
    rw [Fintype.sum_equiv e _ (fun b ↦ τ.weights b * if b then (1 : ℝ) else 0)
      (fun a ↦ by simp [e])]
    simp
  rw [hmix]
  simp only [↓reduceIte]
  by_contra hge
  have hle : τ.weights true ≤ 1 := τ.weights_apply_le_one true
  have heq1 : τ.weights true = 1 := le_antisymm hle (not_lt.mp hge)
  have htot : τ.weights true + τ.weights false = 1 := by
    simpa [Fintype.sum_bool] using τ.total_of_fintype
  have heq0 : τ.weights false = 0 := by linarith
  apply hτ
  ext b
  cases b <;> simp [heq1, heq0]

private theorem profileDist_bool_single_true (x : Unit → Convexity.StdSimplex ℝ Bool) :
    profileDist x (fun _ ↦ Convexity.StdSimplex.single true) = (x ()).weights false := by
  have hge : (x ()).weights false ≤
      profileDist x (fun _ ↦ Convexity.StdSimplex.single true) := by
    have h := abs_weights_sub_le_profileDist x (fun _ ↦ Convexity.StdSimplex.single true) () false
    simpa [abs_of_nonneg ((x ()).weights_nonneg false)] using h
  have hle : profileDist x (fun _ ↦ Convexity.StdSimplex.single true) ≤ (x ()).weights false := by
    rw [profileDist_pure_le_iff _ _ ((x ()).weights_nonneg false)]
    intro i
    have hi : i = () := Subsingleton.elim i ()
    subst hi
    have htot : (x ()).weights true + (x ()).weights false = 1 := by
      simpa [Fintype.sum_bool] using (x ()).total_of_fintype
    linarith
  exact le_antisymm hle hge

private theorem profileDist_logitProfile_bool_single_true (y : Unit → Bool → ℝ) :
    profileDist (logitProfile y) (fun _ ↦ Convexity.StdSimplex.single true) =
      Real.exp (y () false - y () true) / (1 + Real.exp (y () false - y () true)) := by
  rw [profileDist_bool_single_true, weights_logitProfile, PaperLib.InformationTheory.softmax_def,
    Fintype.sum_bool]
  have hpos : 0 < Real.exp (y () true) := Real.exp_pos _
  rw [Real.exp_sub]
  field_simp [hpos.ne']

private theorem profileDist_logitProfile_pos (y : Unit → Bool → ℝ) :
    0 < profileDist (logitProfile y) (fun _ ↦ Convexity.StdSimplex.single true) := by
  rw [profileDist_logitProfile_bool_single_true]
  positivity

end SinglePlayerGame

/-! ## Vanishing-Friction Discrete FTXL Rate -/

section VanishingFriction

/-- Exact sum-product formula for the momentum difference `p (m + 1) () false - p (m + 1) () true`
under vanishing friction `r / n` (`m ≥ 1`). -/
theorem vanishingFriction_momentumDiff_sum_eq {K : Unit → DecomposableKernel}
    (γ r : ℝ) {y p : ℕ → Unit → Bool → ℝ} {x : ℕ → Unit → Convexity.StdSimplex ℝ Bool}
    (hRec : IsDiscreteFtxlFrictionRec K γ r
      (fun n i ↦ payoffVector singlePlayerGapGame i (x n)) y p x)
    {m : ℕ} (hm : 1 ≤ m) :
    p (m + 1) () false - p (m + 1) () true =
      -γ * (1 + ∑ k ∈ Finset.Ico 1 m, ∏ l ∈ Finset.range k, (1 - γ * r / ((m : ℝ) - l))) := by
  obtain ⟨hp1, hp_rec, -, -⟩ := (isDiscreteFtxlFrictionRec_iff _ _ _ _ _ _ _).mp hRec
  have hstep : ∀ n ≥ 1, p (n + 1) () false - p (n + 1) () true =
      (1 - γ * r / (n : ℝ)) * (p n () false - p n () true) - γ := by
    intro n hn
    have h := hp_rec n hn
    have hf := congrArg (fun f ↦ f () false) h
    have ht := congrArg (fun f ↦ f () true) h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, payoffVector_singlePlayerGapGame,
      Bool.false_eq_true, ↓reduceIte] at hf ht
    linarith
  have hw1 : p 1 () false - p 1 () true = 0 := by simp [hp1]
  induction m, hm using Nat.le_induction with
  | base =>
    rw [hstep 1 le_rfl, hw1]
    simp
  | succ m hm ih =>
    rw [hstep (m + 1) (by omega), ih]
    change (1 - γ * r / (((m + 1 : ℕ) : ℝ))) * (-γ * (1 + sumProd (γ * r) m)) - γ =
      -γ * (1 + sumProd (γ * r) (m + 1))
    rw [sumProd_succ (γ * r) hm]
    push_cast
    ring

/-- Closed-form momentum difference for vanishing friction `r / n` (`m ≥ 1`, `1 + γ * r ≠ 0`). -/
theorem vanishingFriction_momentumDiff_eq {K : Unit → DecomposableKernel}
    {γ r : ℝ} (hγr : 1 + γ * r ≠ 0)
    {y p : ℕ → Unit → Bool → ℝ} {x : ℕ → Unit → Convexity.StdSimplex ℝ Bool}
    (hRec : IsDiscreteFtxlFrictionRec K γ r
      (fun n i ↦ payoffVector singlePlayerGapGame i (x n)) y p x)
    {m : ℕ} (hm : 1 ≤ m) :
    p (m + 1) () false - p (m + 1) () true =
      -γ * ((m : ℝ) + 1) / (1 + γ * r) +
        (γ / (1 + γ * r)) * ∏ l ∈ Finset.Icc 1 m, (1 - γ * r / (l : ℝ)) := by
  rw [vanishingFriction_momentumDiff_sum_eq γ r hRec hm,
    discrete_sum_prod_eq_of_add_one_ne_zero m hm hγr]
  field_simp [hγr]
  ring

/-- Closed-form score difference `y T () false - y T () true` for discrete `(FTXL)` with
vanishing friction `r / n` (`T ≥ 1`). -/
theorem vanishingFriction_scoreDiff_eq {K : Unit → DecomposableKernel}
    {γ r : ℝ} (hγ : 0 < γ) (hr : 0 ≤ r)
    {y p : ℕ → Unit → Bool → ℝ} {x : ℕ → Unit → Convexity.StdSimplex ℝ Bool}
    (hRec : IsDiscreteFtxlFrictionRec K γ r
      (fun n i ↦ payoffVector singlePlayerGapGame i (x n)) y p x)
    {T : ℕ} (hT : 1 ≤ T) :
    y T () false - y T () true =
      (y 1 () false - y 1 () true) -
        γ ^ 2 * (T : ℝ) * ((T : ℝ) - 1) / (2 * (1 + γ * r)) -
        γ ^ 2 * ((T : ℝ) - 1) / (1 + γ * r) +
        (γ ^ 2 / (1 + γ * r)) *
          ∑ m ∈ Finset.Ico 1 T, ∏ l ∈ Finset.Icc 1 m, (1 - γ * r / (l : ℝ)) := by
  have hγr : 1 + γ * r ≠ 0 := by positivity
  obtain ⟨-, -, hy_rec_all, -⟩ := (isDiscreteFtxlFrictionRec_iff _ _ _ _ _ _ _).mp hRec
  have hy_rec : ∀ m ≥ 1, y (m + 1) () false - y (m + 1) () true =
      (y m () false - y m () true) + γ * (p (m + 1) () false - p (m + 1) () true) := by
    intro m hm
    have h := hy_rec_all m hm
    have hf := congrArg (fun f ↦ f () false) h
    have ht := congrArg (fun f ↦ f () true) h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hf ht
    linarith
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ T hT ih =>
    rw [hy_rec T hT, ih, vanishingFriction_momentumDiff_eq hγr hRec hT,
      Finset.sum_Ico_succ_top hT]
    push_cast
    field_simp [hγr]
    ring

/-- Repaired vanishing-friction proposition (`prop:ftxl-friction`, vanishing friction):
under discrete `(FTXL)` with vanishing friction `r / n` (`γ > 0`, `r ≥ 0`) and logit play
`x n = logitProfile (y n)` on `singlePlayerGapGame`, the equilibrium distance
`profileDist (x T) (fun _ ↦ .single true)` satisfies:
1. the exact quadratic logarithmic rate `log (profileDist (x T) x*) / T^2 → -γ^2 / (2(γ r + 1))`,
2. a uniform two-sided exponential sandwich `exp (C₀ - C_lin * T - γ^2 T^2 / (2(γ r + 1))) ≤
   profileDist (x T) x* ≤ exp (C₁ + C_lin * T - γ^2 T^2 / (2(γ r + 1)))` for all `T ≥ 1`.

(The linear term `± C_lin * T` repairs the literal asymptotic `~ exp(C - γ^2 T^2 / (2(γ r + 1)))`
stated in the source paper, whose omitted `Θ(T)` score-difference term alters the ratio
asymptotically.) -/
theorem prop_ftxl_vanishing_friction_repaired
    {γ r : ℝ} (hγ : 0 < γ) (hr : 0 ≤ r)
    {y p : ℕ → Unit → Bool → ℝ} {x : ℕ → Unit → Convexity.StdSimplex ℝ Bool}
    (hRec : IsDiscreteFtxlFrictionRec (fun _ ↦ negEntropyKernel) γ r
      (fun n i ↦ payoffVector singlePlayerGapGame i (x n)) y p x)
    (hx : ∀ n ≥ 1, x n = logitProfile (y n)) :
    Tendsto (fun T : ℕ ↦
      Real.log (profileDist (x T) (fun _ ↦ Convexity.StdSimplex.single true)) / (T : ℝ) ^ 2)
      atTop (𝓝 (-γ ^ 2 / (2 * (γ * r + 1)))) ∧
    ∃ C₀ C₁ C_lin : ℝ, ∀ T : ℕ, 1 ≤ T →
      Real.exp (C₀ - C_lin * (T : ℝ) - γ ^ 2 * (T : ℝ) ^ 2 / (2 * (γ * r + 1))) ≤
        profileDist (x T) (fun _ ↦ Convexity.StdSimplex.single true) ∧
      profileDist (x T) (fun _ ↦ Convexity.StdSimplex.single true) ≤
        Real.exp (C₁ + C_lin * (T : ℝ) - γ ^ 2 * (T : ℝ) ^ 2 / (2 * (γ * r + 1))) := by
  obtain ⟨B, hBpos, hB⟩ := prod_one_sub_div_abs_le (mul_nonneg hγ.le hr)
  have hden : 0 < γ * r + 1 := by positivity
  let z1 : ℝ := y 1 () false - y 1 () true
  let α : ℝ := γ ^ 2 / (2 * (γ * r + 1))
  let C_lin : ℝ := γ ^ 2 * (1 / 2 + B) / (γ * r + 1)
  let K0 : ℝ := γ ^ 2 / (γ * r + 1)
  have hz_err : ∀ T : ℕ, 1 ≤ T →
      |(y T () false - y T () true) - (z1 - α * (T : ℝ) ^ 2)| ≤ K0 + C_lin * (T : ℝ) := by
    intro T hT
    have hsum_abs :
        |∑ m ∈ Finset.Ico 1 T, ∏ l ∈ Finset.Icc 1 m, (1 - γ * r / (l : ℝ))| ≤
          B * (T : ℝ) := by
      calc
        |∑ m ∈ Finset.Ico 1 T, ∏ l ∈ Finset.Icc 1 m, (1 - γ * r / (l : ℝ))|
          ≤ ∑ m ∈ Finset.Ico 1 T, |∏ l ∈ Finset.Icc 1 m, (1 - γ * r / (l : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ m ∈ Finset.Ico 1 T, ∏ l ∈ Finset.Icc 1 m, |1 - γ * r / (l : ℝ)| := by
            refine Finset.sum_congr rfl fun m _ ↦ Finset.abs_prod _ _
        _ ≤ ∑ _m ∈ Finset.Ico 1 T, B := Finset.sum_le_sum fun m _ ↦ hB m
        _ = ((T - 1 : ℕ) : ℝ) * B := by simp [Nat.card_Ico]
        _ ≤ (T : ℝ) * B := by
            refine mul_le_mul_of_nonneg_right ?_ hBpos.le
            exact_mod_cast Nat.sub_le T 1
        _ = B * (T : ℝ) := mul_comm _ _
    have hscore := vanishingFriction_scoreDiff_eq hγ hr hRec hT
    have hdiff : (y T () false - y T () true) - (z1 - α * (T : ℝ) ^ 2) =
        -γ ^ 2 * (T : ℝ) / (2 * (γ * r + 1)) + γ ^ 2 / (γ * r + 1) +
          (γ ^ 2 / (γ * r + 1)) *
            ∑ m ∈ Finset.Ico 1 T, ∏ l ∈ Finset.Icc 1 m, (1 - γ * r / (l : ℝ)) := by
      rw [hscore]
      simp only [z1, α]
      field_simp [hden.ne']
      ring
    rw [hdiff]
    have hneg : -γ ^ 2 * (T : ℝ) = -(γ ^ 2 * (T : ℝ)) := by ring
    have h1 : |-γ ^ 2 * (T : ℝ) / (2 * (γ * r + 1))| =
        γ ^ 2 / (2 * (γ * r + 1)) * (T : ℝ) := by
      rw [abs_div, hneg, abs_neg, abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
      ring
    have h2 : |γ ^ 2 / (γ * r + 1)| = K0 := abs_of_pos (by positivity)
    have h3 : |(γ ^ 2 / (γ * r + 1)) *
        ∑ m ∈ Finset.Ico 1 T, ∏ l ∈ Finset.Icc 1 m, (1 - γ * r / (l : ℝ))| ≤
        (γ ^ 2 / (γ * r + 1)) * (B * (T : ℝ)) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < γ ^ 2 / (γ * r + 1))]
      exact mul_le_mul_of_nonneg_left hsum_abs (by positivity)
    have h4 : γ ^ 2 / (2 * (γ * r + 1)) * (T : ℝ) + K0 + (γ ^ 2 / (γ * r + 1)) * (B * (T : ℝ)) =
        K0 + C_lin * (T : ℝ) := by
      simp only [C_lin, K0]
      field_simp [hden.ne']
      ring
    linarith [abs_add_le (-γ ^ 2 * (T : ℝ) / (2 * (γ * r + 1))) (γ ^ 2 / (γ * r + 1)),
      abs_add_le (-γ ^ 2 * (T : ℝ) / (2 * (γ * r + 1)) + γ ^ 2 / (γ * r + 1))
        ((γ ^ 2 / (γ * r + 1)) *
          ∑ m ∈ Finset.Ico 1 T, ∏ l ∈ Finset.Icc 1 m, (1 - γ * r / (l : ℝ)))]
  have hα_pos : 0 < α := by positivity
  let M_top : ℝ := z1 + K0 + C_lin ^ 2 / (4 * α)
  have hz_ub : ∀ T : ℕ, 1 ≤ T → y T () false - y T () true ≤ M_top := by
    intro T hT
    have herr := (abs_le.mp (hz_err T hT)).2
    have hquad : C_lin * (T : ℝ) - α * (T : ℝ) ^ 2 ≤ C_lin ^ 2 / (4 * α) := by
      have hsq : 0 ≤ α * ((T : ℝ) - C_lin / (2 * α)) ^ 2 :=
        mul_nonneg hα_pos.le (sq_nonneg _)
      have hid : α * ((T : ℝ) - C_lin / (2 * α)) ^ 2 =
          C_lin ^ 2 / (4 * α) - (C_lin * (T : ℝ) - α * (T : ℝ) ^ 2) := by
        field_simp [hα_pos.ne']
        ring
      linarith
    linarith
  let C₀ : ℝ := z1 - K0 - Real.log (1 + Real.exp M_top)
  let C₁ : ℝ := z1 + K0
  have hsand : ∀ T : ℕ, 1 ≤ T →
      Real.exp (C₀ - C_lin * (T : ℝ) - γ ^ 2 * (T : ℝ) ^ 2 / (2 * (γ * r + 1))) ≤
        profileDist (x T) (fun _ ↦ Convexity.StdSimplex.single true) ∧
      profileDist (x T) (fun _ ↦ Convexity.StdSimplex.single true) ≤
        Real.exp (C₁ + C_lin * (T : ℝ) - γ ^ 2 * (T : ℝ) ^ 2 / (2 * (γ * r + 1))) := by
    intro T hT
    rw [hx T hT, profileDist_logitProfile_bool_single_true]
    let zT : ℝ := y T () false - y T () true
    have herr : -(K0 + C_lin * (T : ℝ)) ≤
        zT - (z1 - γ ^ 2 * (T : ℝ) ^ 2 / (2 * (γ * r + 1))) ∧
        zT - (z1 - γ ^ 2 * (T : ℝ) ^ 2 / (2 * (γ * r + 1))) ≤ K0 + C_lin * (T : ℝ) := by
      simpa only [zT, α, div_mul_eq_mul_div] using abs_le.mp (hz_err T hT)
    have hden_ge : (1 : ℝ) ≤ 1 + Real.exp zT := by linarith [Real.exp_pos zT]
    have hden_le : 1 + Real.exp zT ≤ 1 + Real.exp M_top := by
      linarith [Real.exp_le_exp.mpr (hz_ub T hT)]
    have hden_pos : 0 < 1 + Real.exp M_top := by positivity
    have hupper : Real.exp zT / (1 + Real.exp zT) ≤ Real.exp zT :=
      div_le_self (Real.exp_pos zT).le hden_ge
    have hlower : Real.exp (zT - Real.log (1 + Real.exp M_top)) ≤
        Real.exp zT / (1 + Real.exp zT) := by
      rw [Real.exp_sub, Real.exp_log hden_pos]
      exact div_le_div_of_nonneg_left (Real.exp_pos zT).le (by positivity) hden_le
    refine ⟨(Real.exp_le_exp.mpr ?_).trans hlower, hupper.trans (Real.exp_le_exp.mpr ?_)⟩
    · dsimp only [C₀]
      linarith [herr.1]
    · dsimp only [C₁]
      linarith [herr.2]
  refine ⟨?_, ⟨C₀, C₁, C_lin, hsand⟩⟩
  have hlog_le : ∀ᶠ T : ℕ in atTop,
      (C₀ - C_lin * (T : ℝ) - γ ^ 2 * (T : ℝ) ^ 2 / (2 * (γ * r + 1))) / (T : ℝ) ^ 2 ≤
        Real.log (profileDist (x T) (fun _ ↦ Convexity.StdSimplex.single true)) / (T : ℝ) ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hTpos : (0 : ℝ) < (T : ℝ) ^ 2 := by positivity
    have hpos : 0 < profileDist (x T) (fun _ ↦ Convexity.StdSimplex.single true) := by
      rw [hx T hT]
      exact profileDist_logitProfile_pos (y T)
    refine div_le_div_of_nonneg_right ?_ hTpos.le
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (hsand T hT).1
  have hlog_ge : ∀ᶠ T : ℕ in atTop,
      Real.log (profileDist (x T) (fun _ ↦ Convexity.StdSimplex.single true)) / (T : ℝ) ^ 2 ≤
        (C₁ + C_lin * (T : ℝ) - γ ^ 2 * (T : ℝ) ^ 2 / (2 * (γ * r + 1))) / (T : ℝ) ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hTpos : (0 : ℝ) < (T : ℝ) ^ 2 := by positivity
    have hpos : 0 < profileDist (x T) (fun _ ↦ Convexity.StdSimplex.single true) := by
      rw [hx T hT]
      exact profileDist_logitProfile_pos (y T)
    refine div_le_div_of_nonneg_right ?_ hTpos.le
    simpa [Real.log_exp] using Real.log_le_log hpos (hsand T hT).2
  have hinv : Tendsto (fun T : ℕ ↦ ((T : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hinv2 : Tendsto (fun T : ℕ ↦ ((T : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa [inv_pow] using hinv.pow 2
  have htend_bound : ∀ a b : ℝ,
      Tendsto (fun T : ℕ ↦ (a + b * (T : ℝ) - γ ^ 2 * (T : ℝ) ^ 2 / (2 * (γ * r + 1))) /
        (T : ℝ) ^ 2) atTop (𝓝 (-γ ^ 2 / (2 * (γ * r + 1)))) := by
    intro a b
    have hsim : (fun T : ℕ ↦ (a + b * (T : ℝ) - γ ^ 2 * (T : ℝ) ^ 2 / (2 * (γ * r + 1))) /
        (T : ℝ) ^ 2) =ᶠ[atTop]
        (fun T : ℕ ↦ a * ((T : ℝ) ^ 2)⁻¹ + b * ((T : ℝ))⁻¹ + (-γ ^ 2 / (2 * (γ * r + 1)))) := by
      filter_upwards [eventually_ge_atTop 1] with T hT
      have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hT0]
      ring
    refine Tendsto.congr' hsim.symm ?_
    simpa using ((tendsto_const_nhds.mul hinv2).add (tendsto_const_nhds.mul hinv)).add
      tendsto_const_nhds
  have hlb := by simpa [sub_eq_add_neg, neg_mul] using htend_bound C₀ (-C_lin)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb (htend_bound C₁ C_lin) hlog_le hlog_ge

end VanishingFriction

/-! ## Non-Vanishing Friction Discrete FTXL Rate -/

section ConstFriction

/-- Closed-form momentum difference `p n () false - p n () true` under non-vanishing friction `r`
(`n ≥ 1`, `r ≠ 0`). -/
theorem constFriction_momentumDiff_eq {K : Unit → DecomposableKernel}
    {γ r : ℝ} (hr : r ≠ 0)
    {y p : ℕ → Unit → Bool → ℝ} {x : ℕ → Unit → Convexity.StdSimplex ℝ Bool}
    (hRec : IsDiscreteFtxlConstFrictionRec K γ r
      (fun n i ↦ payoffVector singlePlayerGapGame i (x n)) y p x)
    {n : ℕ} (hn : 1 ≤ n) :
    p n () false - p n () true = -(1 - (1 - γ * r) ^ (n - 1)) / r := by
  obtain ⟨hp1, hp_rec, -, -⟩ := (isDiscreteFtxlConstFrictionRec_iff _ _ _ _ _ _ _).mp hRec
  have hstep : ∀ k ≥ 1, p (k + 1) () false - p (k + 1) () true =
      (1 - γ * r) * (p k () false - p k () true) - γ := by
    intro k hk
    have h := hp_rec k hk
    have hf := congrArg (fun f ↦ f () false) h
    have ht := congrArg (fun f ↦ f () true) h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, payoffVector_singlePlayerGapGame,
      Bool.false_eq_true, ↓reduceIte] at hf ht
    linarith
  induction n, hn using Nat.le_induction with
  | base =>
    simp [hp1]
  | succ k hk ih =>
    rw [hstep k hk, ih, Nat.add_sub_cancel]
    have hk1 : (1 - γ * r) ^ k = (1 - γ * r) * (1 - γ * r) ^ (k - 1) := by
      cases k with
      | zero => omega
      | succ k' => simp [pow_succ']
    rw [hk1]
    field_simp [hr]
    ring

/-- Closed-form score difference `y T () false - y T () true` for discrete `(FTXL)` with
non-vanishing friction `r ≠ 0` (`T ≥ 1`). -/
theorem constFriction_scoreDiff_eq {K : Unit → DecomposableKernel}
    {γ r : ℝ} (hr : r ≠ 0)
    {y p : ℕ → Unit → Bool → ℝ} {x : ℕ → Unit → Convexity.StdSimplex ℝ Bool}
    (hRec : IsDiscreteFtxlConstFrictionRec K γ r
      (fun n i ↦ payoffVector singlePlayerGapGame i (x n)) y p x)
    {T : ℕ} (hT : 1 ≤ T) :
    y T () false - y T () true =
      (y 1 () false - y 1 () true) - (γ / r) * ((T : ℝ) - 1) +
        ((1 - γ * r) / r ^ 2) * (1 - (1 - γ * r) ^ (T - 1)) := by
  obtain ⟨-, -, hy_rec_all, -⟩ := (isDiscreteFtxlConstFrictionRec_iff _ _ _ _ _ _ _).mp hRec
  have hy_rec : ∀ m ≥ 1, y (m + 1) () false - y (m + 1) () true =
      (y m () false - y m () true) + γ * (p (m + 1) () false - p (m + 1) () true) := by
    intro m hm
    have h := hy_rec_all m hm
    have hf := congrArg (fun f ↦ f () false) h
    have ht := congrArg (fun f ↦ f () true) h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hf ht
    linarith
  induction T, hT using Nat.le_induction with
  | base =>
    simp
  | succ T hT ih =>
    rw [hy_rec T hT, ih, constFriction_momentumDiff_eq hr hRec (by omega : 1 ≤ T + 1),
      Nat.add_sub_cancel]
    have hpow : (1 - γ * r) ^ T = (1 - γ * r) * (1 - γ * r) ^ (T - 1) := by
      cases T with
      | zero => omega
      | succ k => simp [pow_succ']
    rw [hpow]
    push_cast
    field_simp [hr]
    ring

/-- Sharp repaired asymptotic (`prop:ftxl-friction`, non-vanishing friction):
under discrete `(FTXL)` with constant friction `r > 0` (`γ > 0`, `γ * r < 1`) and logit play
`x n = logitProfile (y n)` on `singlePlayerGapGame`, with initialization-dependent constant
`C := (y 1 () false - y 1 () true) + γ / r + (1 - γ * r) / r ^ 2`, we have
`profileDist (x T) (fun _ ↦ .single true) / exp (C - (γ / r) * T) → 1`.

(This repairs the source paper's claim that `C > 0` holds unconditionally for every
initialization.) -/
theorem prop_ftxl_const_friction_repaired
    {γ r : ℝ} (hγ : 0 < γ) (hr : 0 < r) (hγr : γ * r < 1)
    {y p : ℕ → Unit → Bool → ℝ} {x : ℕ → Unit → Convexity.StdSimplex ℝ Bool}
    (hRec : IsDiscreteFtxlConstFrictionRec (fun _ ↦ negEntropyKernel) γ r
      (fun n i ↦ payoffVector singlePlayerGapGame i (x n)) y p x)
    (hx : ∀ n ≥ 1, x n = logitProfile (y n)) :
    let C : ℝ := (y 1 () false - y 1 () true) + γ / r + (1 - γ * r) / r ^ 2
    Tendsto (fun T : ℕ ↦
      profileDist (x T) (fun _ ↦ Convexity.StdSimplex.single true) /
        Real.exp (C - (γ / r) * (T : ℝ)))
      atTop (𝓝 1) := by
  intro C
  have hq_nonneg : 0 ≤ 1 - γ * r := sub_nonneg.mpr hγr.le
  have hq_lt_one : 1 - γ * r < 1 := by linarith [mul_pos hγ hr]
  have hq_pow : Tendsto (fun T : ℕ ↦ (1 - γ * r) ^ (T - 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).comp
      (tendsto_sub_atTop_nat 1)
  have hrem_tend : Tendsto (fun T : ℕ ↦ -((1 - γ * r) / r ^ 2) * (1 - γ * r) ^ (T - 1))
      atTop (𝓝 0) := by
    have hmul := (tendsto_const_nhds (x := -((1 - γ * r) / r ^ 2))).mul hq_pow
    simpa using hmul
  have hlin_tend : Tendsto (fun T : ℕ ↦ C - (γ / r) * (T : ℝ)) atTop atBot := by
    have hmul : Tendsto (fun T : ℕ ↦ (γ / r) * (T : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop).const_mul_atTop (div_pos hγ hr)
    simpa [sub_eq_add_neg] using
      tendsto_const_nhds.add_atBot (Filter.tendsto_neg_atTop_atBot.comp hmul)
  have hscore_eq : ∀ T ≥ 1,
      y T () false - y T () true =
        C - (γ / r) * (T : ℝ) - ((1 - γ * r) / r ^ 2) * (1 - γ * r) ^ (T - 1) := by
    intro T hT
    rw [constFriction_scoreDiff_eq hr.ne' hRec hT]
    simp only [C]
    ring
  have hz_tend : Tendsto (fun T : ℕ ↦ y T () false - y T () true) atTop atBot := by
    have heq : (fun T : ℕ ↦ y T () false - y T () true) =ᶠ[atTop]
        (fun T : ℕ ↦ C - (γ / r) * (T : ℝ) +
          (-((1 - γ * r) / r ^ 2) * (1 - γ * r) ^ (T - 1))) := by
      filter_upwards [eventually_ge_atTop 1] with T hT
      rw [hscore_eq T hT]
      ring
    exact Tendsto.congr' heq.symm (hlin_tend.atBot_add hrem_tend)
  have hexpz_tend : Tendsto (fun T : ℕ ↦ Real.exp (y T () false - y T () true)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hz_tend
  have hden_tend : Tendsto (fun T : ℕ ↦ 1 + Real.exp (y T () false - y T () true))
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hexpz_tend
  have hnum_tend : Tendsto (fun T : ℕ ↦
      Real.exp (-((1 - γ * r) / r ^ 2) * (1 - γ * r) ^ (T - 1))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hrem_tend
  have hratio : Tendsto (fun T : ℕ ↦
      Real.exp (-((1 - γ * r) / r ^ 2) * (1 - γ * r) ^ (T - 1)) /
        (1 + Real.exp (y T () false - y T () true))) atTop (𝓝 1) := by
    simpa [Pi.div_def] using hnum_tend.div hden_tend one_ne_zero
  refine Tendsto.congr' ?_ hratio
  filter_upwards [eventually_ge_atTop 1] with T hT
  rw [hx T hT, profileDist_logitProfile_bool_single_true, div_right_comm, ← Real.exp_sub,
    hscore_eq T hT]
  ring_nf

end ConstFriction

end

end Papers.arxiv_2412_20365
