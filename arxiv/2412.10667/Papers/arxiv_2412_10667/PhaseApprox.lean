module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Kalev, Itay Hen, "A simple quantum
   simulation algorithm with near-optimal precision scaling", arXiv:2412.10667,
   https://arxiv.org/abs/2412.10667, DOI: https://doi.org/10.1088/2058-9565/ae075a. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2412_10667.DividedDiff
public import Papers.arxiv_2412_10667.HermiteGenocchi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase-Sum Approximation of Divided Differences

This module formalizes Section 3.2 (Eqs. `eq:basicApprox`–`eq:e-hat2`) and Section 3.3.3
(Eq. (27)) of Amir Kalev and Itay Hen, *A simple quantum simulation algorithm with near-optimal
precision scaling* (`arXiv:2412.10667`).

## Main definitions

* `phaseApproxMatrix`: the upper-triangular matrix of single-interval phase approximations
  `((-i δ)^{b - a} / (b - a)!) e^{-i δ \bar{x}_{(a, b)}}` (`eq:basicApprox`).
* `expDividedDiffApprox`: the `K`-subdivision approximation `\hat{e}_K^{-i τ [x_0, ..., x_q]}`
  (`eq:dd_approx`, `eq:b1`).
* `prefixCount`, `prefixChain`: cumulative counts `\Sigma_\ell` associated to a multi-index
  `{\bf k}_q : Fin q → Fin K`.
* `phaseWeight`: the phase coefficients `\alpha_s({\bf k}_q)` (`eq:alpha`).
* `activeIntervals`: active interval set for a node `s` under `{\bf k}_q`.

## Main results

* `expDividedDiffApprox_eq_monChain_sum`: Eq. `eq:dd_approx` / `eq:b1`.
* `expDividedDiffApprox_eq_multinomial_sum`: multinomial reindexing over `\Omega_{(K, q)}`
  (`eq:e-hat`).
* `prod_intervalAvg_eq_prod_phaseWeight`: phase factorization identity (`eq:ell2s`).
* `expDividedDiffApprox_eq_phase_sum`: sum-of-phases identity over `Fin q → Fin K` (`eq:e-hat2`).
* `exp_phaseWeight_eq_prod_indicator`: `O(K)` indicator-product form (Section 3.3.3).
* `phaseWeight_eq_endpoints_of_lt`, `phaseWeight_eq_of_eq`, `counterexample_eq_alpha2`: sharp
  repaired formula for Eq. `eq:alpha2` separating the multi-interval and single-interval cases,
  with a compiling counterexample when `\ell_{\max} = \ell_{\min} + 1`.
-/

public section

namespace Papers.arxiv_2412_10667

open Complex Finset Matrix
open scoped BigOperators

/-! ### Phase-approximation matrix and `K`-subdivision approximation (Eqs. (10)–(11)) -/

/-- Upper-triangular `(q + 1) × (q + 1)` matrix of single-interval phase approximations
`((-i δ)^{b - a} / (b - a)!) e^{-i δ \bar{x}_{(a, b)}}` for `a ≤ b` (Eq. `eq:basicApprox`). -/
noncomputable def phaseApproxMatrix (δ : ℝ) {q : ℕ} (x : Fin (q + 1) → ℝ) :
    Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ :=
  Matrix.of fun a b ↦
    if hab : a ≤ b then
      (-Complex.I * (δ : ℂ)) ^ (b.1 - a.1) / ((b.1 - a.1).factorial : ℂ) *
        Complex.exp (-Complex.I * (δ : ℂ) * (nodeMean (subSlice x a b hab) : ℂ))
    else 0

theorem phaseApproxMatrix_apply_of_le (δ : ℝ) {q : ℕ} (x : Fin (q + 1) → ℝ)
    {a b : Fin (q + 1)} (hab : a ≤ b) :
    phaseApproxMatrix δ x a b =
      (-Complex.I * (δ : ℂ)) ^ (b.1 - a.1) / ((b.1 - a.1).factorial : ℂ) *
        Complex.exp (-Complex.I * (δ : ℂ) * (nodeMean (subSlice x a b hab) : ℂ)) := by
  simp [phaseApproxMatrix, hab]

theorem phaseApproxMatrix_apply_of_lt (δ : ℝ) {q : ℕ} (x : Fin (q + 1) → ℝ)
    {a b : Fin (q + 1)} (hba : b < a) :
    phaseApproxMatrix δ x a b = 0 := by
  simp [phaseApproxMatrix, not_le.mpr hba]

/-- The `K`-subdivision phase approximation `\hat{e}_K^{-i τ [x_0, ..., x_q]}`
(Section 3.2 Eq. `eq:dd_approx`, Appendix B Eq. `eq:b1`), defined as the `(0, q)` entry of
`(phaseApproxMatrix (τ / K) x) ^ K`. -/
noncomputable def expDividedDiffApprox (K : ℕ) (τ : ℝ) {q : ℕ} (x : Fin (q + 1) → ℝ) : ℂ :=
  (phaseApproxMatrix (τ / K) x ^ K) 0 (Fin.last q)

/-- Matrix-power representation of `expDividedDiffApprox`. -/
theorem expDividedDiffApprox_eq_pow_apply (K : ℕ) (τ : ℝ) {q : ℕ} (x : Fin (q + 1) → ℝ) :
    expDividedDiffApprox K τ x = (phaseApproxMatrix (τ / K) x ^ K) 0 (Fin.last q) := by
  rfl

/-- Shift invariance of `\hat{e}_K^{-i τ [x_0, ..., x_q]}` (Appendix B, Eq. `eq:bound_DeltaE`):
for `K ≥ 1`, `\hat{e}_K^{-i τ [x + c]} = e^{-i τ c} \hat{e}_K^{-i τ [x]}`. -/
theorem expDividedDiffApprox_shift {K : ℕ} (hK : 0 < K) (τ c : ℝ) {q : ℕ}
    (x : Fin (q + 1) → ℝ) :
    expDividedDiffApprox K τ (fun j ↦ x j + c) =
      Complex.exp (-Complex.I * (τ : ℂ) * (c : ℂ)) * expDividedDiffApprox K τ x := by
  have hmean : ∀ (a b : Fin (q + 1)) (hab : a ≤ b),
      nodeMean (subSlice (fun j ↦ x j + c) a b hab) = nodeMean (subSlice x a b hab) + c := by
    intro a b hab
    have hsub : subSlice (fun j ↦ x j + c) a b hab = fun j ↦ subSlice x a b hab j + c := by
      ext j; simp [subSlice_apply]
    rw [hsub, nodeMean_add_const]
  have hmat : phaseApproxMatrix (τ / K) (fun j ↦ x j + c) =
      Complex.exp (-Complex.I * ((τ / K : ℝ) : ℂ) * (c : ℂ)) • phaseApproxMatrix (τ / K) x := by
    ext a b
    by_cases hab : a ≤ b
    · rw [phaseApproxMatrix_apply_of_le _ _ hab, Matrix.smul_apply,
        phaseApproxMatrix_apply_of_le _ _ hab, smul_eq_mul, hmean a b hab]
      have hexp : Complex.exp (-Complex.I * ((τ / K : ℝ) : ℂ) *
            ((nodeMean (subSlice x a b hab) + c : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * ((τ / K : ℝ) : ℂ) * (c : ℂ)) *
            Complex.exp (-Complex.I * ((τ / K : ℝ) : ℂ) *
              (nodeMean (subSlice x a b hab) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    · rw [phaseApproxMatrix_apply_of_lt _ _ (lt_of_not_ge hab), Matrix.smul_apply,
        phaseApproxMatrix_apply_of_lt _ _ (lt_of_not_ge hab), smul_zero]
  unfold expDividedDiffApprox
  rw [hmat, smul_pow, Matrix.smul_apply, smul_eq_mul, ← Complex.exp_nat_mul]
  congr 2
  have hK0 : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  push_cast
  field_simp [hK0]

/-- Expansion of `\hat{e}_K^{-i τ [x_0, ..., x_q]}` as a sum over nondecreasing `K`-chains
`0 = c_0 ≤ c_1 ≤ ... ≤ c_K = q` (Section 3.2 Eq. `eq:dd_approx`, Appendix B Eq. `eq:b1`). -/
theorem expDividedDiffApprox_eq_monChain_sum (K : ℕ) (τ : ℝ) {q : ℕ} (x : Fin (q + 1) → ℝ) :
    expDividedDiffApprox K τ x =
      ∑ c ∈ monChains K q,
        ∏ l : Fin K, phaseApproxMatrix (τ / K) x (c l.castSucc) (c l.succ) := by
  rw [monChains_eq_monChainsBetween]
  exact upperTriangular_pow_apply_eq_sum_monChains
    (fun _ _ hba ↦ phaseApproxMatrix_apply_of_lt (τ / K) x hba) K 0 (Fin.last q)

/-! ### Phase weights `\alpha_s({\bf k}_q)` and reindexing (Eqs. (12)–(18), (27)) -/

/-- Cumulative count `\Sigma_l({\bf k}_q) = \#\{m : k_m < l\}` for `l ∈ {0, ..., K}`
(Section 3.2, below Eq. `eq:alpha`). -/
def prefixCount {K q : ℕ} (k : Fin q → Fin K) (l : Fin (K + 1)) : ℕ :=
  (Finset.univ.filter fun m : Fin q ↦ (k m).1 < l.1).card

/-- Cardinality characterization of `prefixCount`. -/
theorem prefixCount_eq_card {K q : ℕ} (k : Fin q → Fin K) (l : Fin (K + 1)) :
    prefixCount k l = (Finset.univ.filter fun m : Fin q ↦ (k m).1 < l.1).card := by
  rfl

theorem prefixCount_le_q {K q : ℕ} (k : Fin q → Fin K) (l : Fin (K + 1)) :
    prefixCount k l ≤ q := by
  unfold prefixCount
  calc
    (Finset.univ.filter fun m : Fin q ↦ (k m).1 < l.1).card ≤ (Finset.univ : Finset (Fin q)).card :=
      Finset.card_filter_le _ _
    _ = q := Fintype.card_fin q

theorem prefixCount_mono {K q : ℕ} (k : Fin q → Fin K) : Monotone (prefixCount k) := by
  intro l₁ l₂ hle
  unfold prefixCount
  refine Finset.card_le_card fun m hm ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
  exact lt_of_lt_of_le hm hle

@[simp]
theorem prefixCount_zero {K q : ℕ} (k : Fin q → Fin K) : prefixCount k 0 = 0 := by
  simp [prefixCount]

@[simp]
theorem prefixCount_last {K q : ℕ} (k : Fin q → Fin K) : prefixCount k (Fin.last K) = q := by
  unfold prefixCount
  simp only [Fin.val_last]
  have h : (Finset.univ.filter fun m : Fin q ↦ (k m).1 < K) = Finset.univ := by
    ext m; simp
  rw [h]; simp

/-- The monotone `K`-chain `c : Fin (K + 1) → Fin (q + 1)` determined by `k : Fin q → Fin K`. -/
def prefixChain {K q : ℕ} (k : Fin q → Fin K) : Fin (K + 1) → Fin (q + 1) :=
  fun l ↦ ⟨prefixCount k l, Nat.lt_succ_of_le (prefixCount_le_q k l)⟩

/-- Value of `prefixChain k` at index `l`. -/
@[simp]
theorem val_prefixChain {K q : ℕ} (k : Fin q → Fin K) (l : Fin (K + 1)) :
    (prefixChain k l).1 = prefixCount k l := by
  rfl

theorem prefixChain_mem_monChains {K q : ℕ} (k : Fin q → Fin K) :
    prefixChain k ∈ monChains K q := by
  rw [mem_monChains]
  refine ⟨fun _ _ h ↦ prefixCount_mono k h, ?_, ?_⟩
  · ext; simp [prefixChain]
  · ext; simp [prefixChain]

/-- Phase weight `\alpha_s` associated to an arbitrary nondecreasing chain `c`:
`\alpha_s(c) = ∑_{l : s ∈ [c_l, c_{l+1}]} 1 / (c_{l+1} - c_l + 1)` (Eq. `eq:alpha`). -/
noncomputable def chainPhaseWeight {K q : ℕ} (c : Fin (K + 1) → Fin (q + 1)) (s : Fin (q + 1)) :
    ℝ :=
  ∑ l : Fin K,
    if (c l.castSucc).1 ≤ s.1 ∧ s.1 ≤ (c l.succ).1 then
      (((c l.succ).1 - (c l.castSucc).1 + 1 : ℕ) : ℝ)⁻¹
    else 0

/-- Phase weight `\alpha_s({\bf k}_q)` for a multi-index `{\bf k}_q : Fin q → Fin K`
(Section 3.2, Eq. `eq:alpha`). -/
noncomputable def phaseWeight {K q : ℕ} (k : Fin q → Fin K) (s : Fin (q + 1)) : ℝ :=
  chainPhaseWeight (prefixChain k) s

/-- `phaseWeight k` is the `chainPhaseWeight` of `prefixChain k`. -/
theorem phaseWeight_eq_chainPhaseWeight {K q : ℕ} (k : Fin q → Fin K) (s : Fin (q + 1)) :
    phaseWeight k s = chainPhaseWeight (prefixChain k) s := by
  rfl

theorem phaseWeight_eq_sum {K q : ℕ} (k : Fin q → Fin K) (s : Fin (q + 1)) :
    phaseWeight k s =
      ∑ l : Fin K,
        if prefixCount k l.castSucc ≤ s.1 ∧ s.1 ≤ prefixCount k l.succ then
          ((prefixCount k l.succ - prefixCount k l.castSucc + 1 : ℕ) : ℝ)⁻¹
        else 0 := by
  rfl

/-- Sum of interval averages equals the `\alpha_s`-weighted energy sum (Section 3.2, Eq. `eq:ell2s`
at the exponent level). -/
theorem sum_intervalMean_eq_sum_phaseWeight {K q : ℕ} {c : Fin (K + 1) → Fin (q + 1)}
    (hc : Monotone c) (x : Fin (q + 1) → ℝ) :
    ∑ l : Fin K, nodeMean (subSlice x (c l.castSucc) (c l.succ) (hc (Fin.castSucc_le_succ l))) =
      ∑ s : Fin (q + 1), chainPhaseWeight c s * x s := by
  have hinner (l : Fin K) :
      nodeMean (subSlice x (c l.castSucc) (c l.succ) (hc (Fin.castSucc_le_succ l))) =
        ∑ s : Fin (q + 1),
          (if (c l.castSucc).1 ≤ s.1 ∧ s.1 ≤ (c l.succ).1 then
            (((c l.succ).1 - (c l.castSucc).1 + 1 : ℕ) : ℝ)⁻¹
          else 0) * x s := by
    rw [nodeMean_eq_sum, div_eq_inv_mul, Finset.mul_sum]
    have hfilt :
        ∑ s : Fin (q + 1),
            (if (c l.castSucc).1 ≤ s.1 ∧ s.1 ≤ (c l.succ).1 then
              (((c l.succ).1 - (c l.castSucc).1 + 1 : ℕ) : ℝ)⁻¹
            else 0) * x s =
          ∑ s ∈ Finset.univ.filter
              (fun s : Fin (q + 1) ↦ (c l.castSucc).1 ≤ s.1 ∧ s.1 ≤ (c l.succ).1),
            (((c l.succ).1 - (c l.castSucc).1 + 1 : ℕ) : ℝ)⁻¹ * x s := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs <;> simp
    rw [hfilt]
    have hle : (c l.castSucc).1 ≤ (c l.succ).1 := hc (Fin.castSucc_le_succ l)
    refine Finset.sum_nbij
      (fun j : Fin ((c l.succ).1 - (c l.castSucc).1 + 1) ↦
        (⟨(c l.castSucc).1 + j.1, by omega⟩ : Fin (q + 1)))
      (fun j _ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun j₁ _ j₂ _ heq ↦ by ext; simp only [Fin.mk.injEq] at heq; omega)
      (fun s hs ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        refine ⟨⟨s.1 - (c l.castSucc).1, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; dsimp; omega)
      (fun j _ ↦ by
        simp only [subSlice_apply, Nat.cast_add, Nat.cast_one])
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [chainPhaseWeight, Finset.sum_mul]

/-- Product-of-phases factorization identity (Section 3.2, Eq. `eq:ell2s`):
`∏_l e^{-i δ \bar{x}_l} = ∏_s e^{-i δ \alpha_s x_s}`. -/
theorem prod_intervalAvg_eq_prod_phaseWeight {K q : ℕ} (δ : ℝ)
    {c : Fin (K + 1) → Fin (q + 1)} (hc : Monotone c) (x : Fin (q + 1) → ℝ) :
    ∏ l : Fin K,
        Complex.exp (-Complex.I * (δ : ℂ) *
          (nodeMean (subSlice x (c l.castSucc) (c l.succ) (hc (Fin.castSucc_le_succ l))) : ℂ)) =
      ∏ s : Fin (q + 1),
        Complex.exp (-Complex.I * (δ : ℂ) * (chainPhaseWeight c s : ℂ) * (x s : ℂ)) := by
  rw [← Complex.exp_sum, ← Complex.exp_sum]
  congr 1
  have h1 : ∑ l : Fin K, -Complex.I * (δ : ℂ) *
      (nodeMean (subSlice x (c l.castSucc) (c l.succ) (hc (Fin.castSucc_le_succ l))) : ℂ) =
      (-Complex.I * (δ : ℂ)) *
        ((∑ l : Fin K, nodeMean
          (subSlice x (c l.castSucc) (c l.succ) (hc (Fin.castSucc_le_succ l))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
  have h2 : ∑ s : Fin (q + 1), -Complex.I * (δ : ℂ) * (chainPhaseWeight c s : ℂ) * (x s : ℂ) =
      (-Complex.I * (δ : ℂ)) *
        ((∑ s : Fin (q + 1), chainPhaseWeight c s * x s : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    push_cast; ring
  rw [h1, h2, sum_intervalMean_eq_sum_phaseWeight hc x]

/-- `O(K)` indicator-product factorization for `e^{-i δ \alpha_s E}` (Section 3.3.3, Eq. (27)):
`e^{-i δ \alpha_s({\bf k}_q) E} = ∏_l e^{-i δ (b_{s l} E) / (\Sigma_{l+1} - \Sigma_l + 1)}`. -/
theorem exp_phaseWeight_eq_prod_indicator {K q : ℕ} (δ E : ℝ) (k : Fin q → Fin K)
    (s : Fin (q + 1)) :
    Complex.exp (-Complex.I * (δ : ℂ) * (phaseWeight k s : ℂ) * (E : ℂ)) =
      ∏ l : Fin K,
        Complex.exp (-Complex.I * (δ : ℂ) *
          (((if prefixCount k l.castSucc ≤ s.1 ∧ s.1 ≤ prefixCount k l.succ then (1 : ℝ) else 0) *
            E / ((prefixCount k l.succ - prefixCount k l.castSucc + 1 : ℕ) : ℝ) : ℝ) : ℂ)) := by
  rw [← Complex.exp_sum, phaseWeight_eq_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  split_ifs
  · push_cast; ring
  · simp

/-! ### Multinomial fiber counting and sum-of-phases identity (Eqs. (12) and (18)) -/

private theorem sum_comp_prefixChain :
    ∀ (K q : ℕ) (F : (Fin (K + 1) → Fin (q + 1)) → ℂ),
      ∑ k : Fin q → Fin K, F (prefixChain k) =
        ∑ c ∈ monChains K q,
          (((q.factorial : ℂ) /
            ∏ l : Fin K, (((c l.succ).1 - (c l.castSucc).1).factorial : ℂ)) * F c)
  | 0, 0, F => by
    have hcard_mon : monChains 0 0 = {fun _ ↦ 0} := by
      ext c
      simp only [mem_monChains, Finset.mem_singleton]
      constructor
      · intro _; ext i; fin_cases i; exact congrArg Fin.val (Fin.eq_zero _)
      · rintro rfl; exact ⟨monotone_const, rfl, rfl⟩
    rw [hcard_mon, Finset.sum_singleton]
    have huniq : (Finset.univ : Finset (Fin 0 → Fin 0)) = {Fin.elim0} := by
      ext k; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext i; exact Fin.elim0 i
    rw [huniq, Finset.sum_singleton]
    simp only [Nat.factorial_zero, Nat.cast_one, Finset.univ_eq_empty, Finset.prod_empty,
      div_one, one_mul]
    have hpc : prefixChain (Fin.elim0 : Fin 0 → Fin 0) = fun _ ↦ 0 := by
      funext i; exact Fin.eq_zero _
    rw [hpc]
  | 0, q + 1, F => by
    have hempty_k : IsEmpty (Fin (q + 1) → Fin 0) :=
      ⟨fun k ↦ Fin.elim0 (k 0)⟩
    have hempty_m : monChains 0 (q + 1) = ∅ := by
      ext c
      simp only [mem_monChains, Finset.notMem_empty, iff_false]
      rintro ⟨_, h0, hl⟩
      have h0' : (c 0).1 = 0 := congrArg Fin.val h0
      have hl' : (c 0).1 = q + 1 := congrArg Fin.val hl
      omega
    rw [Finset.univ_eq_empty, Finset.sum_empty, hempty_m, Finset.sum_empty]
  | K + 1, q, F => by
    -- Partition tuples `k : Fin q → Fin (K + 1)` by the subset `S = {m | k m ≠ Fin.last K}`
    have hpart :
        ∑ k : Fin q → Fin (K + 1), F (prefixChain k) =
          ∑ S : Finset (Fin q),
            ∑ k ∈ Finset.univ.filter (fun k : Fin q → Fin (K + 1) ↦
                Finset.univ.filter (fun m ↦ (k m).1 < K) = S),
              F (prefixChain k) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun k : Fin q → Fin (K + 1) ↦
          Finset.univ.filter fun m ↦ (k m).1 < K) (fun _ _ ↦ Finset.mem_univ _)]
    rw [hpart]
    -- For each `S : Finset (Fin q)` of cardinality `r`, tuples with `{m | k m < K} = S`
    -- biject with `k' : Fin S.card → Fin K` via `S.orderEmbOfFin rfl`.
    have hfiber (S : Finset (Fin q)) :
        ∑ k ∈ Finset.univ.filter (fun k : Fin q → Fin (K + 1) ↦
            Finset.univ.filter (fun m ↦ (k m).1 < K) = S),
          F (prefixChain k) =
        ∑ c' ∈ monChains K S.card,
          (((S.card.factorial : ℂ) /
            ∏ l : Fin K, (((c' l.succ).1 - (c' l.castSucc).1).factorial : ℂ)) *
            F (Fin.snoc (fun l ↦ ⟨(c' l).1, by
                have := S.card_le_univ; rw [Fintype.card_fin] at this; omega⟩)
              (Fin.last q))) := by
      set e : Fin S.card ≃ S := (S.orderIsoOfFin rfl).toEquiv
      have hbij :
          ∑ k ∈ Finset.univ.filter (fun k : Fin q → Fin (K + 1) ↦
              Finset.univ.filter (fun m ↦ (k m).1 < K) = S),
            F (prefixChain k) =
          ∑ k' : Fin S.card → Fin K,
            F (Fin.snoc (fun l ↦ ⟨(prefixChain k' l).1, by
                have := S.card_le_univ; rw [Fintype.card_fin] at this; omega⟩)
              (Fin.last q)) := by
        symm
        refine Finset.sum_nbij
          (fun k' : Fin S.card → Fin K ↦ fun m : Fin q ↦
            if hm : m ∈ S then (k' (e.symm ⟨m, hm⟩)).castSucc else Fin.last K)
          (fun k' _ ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            ext m
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hm : m ∈ S
            · simp [hm, (k' (e.symm ⟨m, hm⟩)).2]
            · simp [hm])
          (fun k₁ _ k₂ _ heq ↦ by
            ext i
            have hm := congrFun heq (e i).1
            simp only [(e i).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply] at hm
            exact congrArg Fin.val (Fin.castSucc_injective K hm))
          (fun k hk ↦ by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
            refine ⟨fun i ↦ ⟨(k (e i).1).1, by
                have hmem : (e i).1 ∈ Finset.univ.filter (fun m ↦ (k m).1 < K) := by
                  rw [hk]; exact (e i).2
                exact (Finset.mem_filter.mp hmem).2⟩, Finset.mem_univ _, ?_⟩
            ext m
            by_cases hm : m ∈ S
            · simp [hm]
            · have hnot : m ∉ Finset.univ.filter (fun m ↦ (k m).1 < K) := by rw [hk]; exact hm
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
              have hval : (k m).1 = K := le_antisymm (Nat.le_of_lt_succ (k m).2) hnot
              simp [hm, hval])
          (fun k' _ ↦ by
            congr 1
            ext l
            induction l using Fin.lastCases with
            | last => simp [prefixChain]
            | cast l' =>
              simp only [Fin.snoc_castSucc, prefixChain, prefixCount]
              refine Finset.card_nbij (fun i : Fin S.card ↦ (e i).1)
                (fun i hi ↦ by
                  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                  simp [(e i).2, Subtype.coe_eta, Equiv.symm_apply_apply, hi])
                (fun i₁ _ i₂ _ h ↦ e.injective (Subtype.ext h))
                (fun m hm ↦ by
                  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hm
                  have hmS : m ∈ S := by
                    by_contra hnot
                    simp only [hnot, ↓reduceDIte, Fin.val_last, Fin.val_castSucc] at hm
                    have := l'.2
                    omega
                  refine ⟨e.symm ⟨m, hmS⟩, ?_, by simp⟩
                  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
                  simpa [hmS] using hm))
      rw [hbij]
      exact sum_comp_prefixChain K S.card (fun c' ↦
        F (Fin.snoc (fun l ↦ ⟨(c' l).1, by
            have := S.card_le_univ; rw [Fintype.card_fin] at this; omega⟩)
          (Fin.last q)))
    simp_rw [hfiber]
    -- Group subsets `S : Finset (Fin q)` by their cardinality `r : Fin (q + 1)`
    have hcard_group :
        ∑ S : Finset (Fin q),
          ∑ c' ∈ monChains K S.card,
            (((S.card.factorial : ℂ) /
              ∏ l : Fin K, (((c' l.succ).1 - (c' l.castSucc).1).factorial : ℂ)) *
              F (Fin.snoc (fun l ↦ ⟨(c' l).1, by
                  have := S.card_le_univ; rw [Fintype.card_fin] at this; omega⟩)
                (Fin.last q))) =
        ∑ r : Fin (q + 1),
          ((q.choose r.1 : ℂ) *
            ∑ c' ∈ monChains K r.1,
              (((r.1.factorial : ℂ) /
                ∏ l : Fin K, (((c' l.succ).1 - (c' l.castSucc).1).factorial : ℂ)) *
                F (Fin.snoc (fun l ↦ ⟨(c' l).1, by omega⟩) (Fin.last q)))) := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun S : Finset (Fin q) ↦ (⟨S.card, by
            have := S.card_le_univ; rw [Fintype.card_fin] at this; omega⟩ : Fin (q + 1)))
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hconst : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin q) ↦
            (⟨S.card, by have := S.card_le_univ; rw [Fintype.card_fin] at this; omega⟩ :
              Fin (q + 1)) = r),
          (∑ c' ∈ monChains K S.card,
            (((S.card.factorial : ℂ) /
              ∏ l : Fin K, (((c' l.succ).1 - (c' l.castSucc).1).factorial : ℂ)) *
              F (Fin.snoc (fun l ↦ ⟨(c' l).1, by
                  have := S.card_le_univ; rw [Fintype.card_fin] at this; omega⟩)
                (Fin.last q)))) =
          (∑ c' ∈ monChains K r.1,
            (((r.1.factorial : ℂ) /
              ∏ l : Fin K, (((c' l.succ).1 - (c' l.castSucc).1).factorial : ℂ)) *
              F (Fin.snoc (fun l ↦ ⟨(c' l).1, by omega⟩) (Fin.last q)))) := by
        intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff] at hS
        have hsubst : ∀ (m : ℕ) (hm : m = r.1) (hmq : m ≤ q),
            (∑ c' ∈ monChains K m,
              (((m.factorial : ℂ) /
                ∏ l : Fin K, (((c' l.succ).1 - (c' l.castSucc).1).factorial : ℂ)) *
                F (Fin.snoc (fun l ↦ ⟨(c' l).1, by omega⟩) (Fin.last q)))) =
            (∑ c' ∈ monChains K r.1,
              (((r.1.factorial : ℂ) /
                ∏ l : Fin K, (((c' l.succ).1 - (c' l.castSucc).1).factorial : ℂ)) *
                F (Fin.snoc (fun l ↦ ⟨(c' l).1, by omega⟩) (Fin.last q)))) := by
          rintro _ rfl _; rfl
        exact hsubst S.card hS (by have := S.card_le_univ; rwa [Fintype.card_fin] at this)
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard_eq : (Finset.univ.filter fun S : Finset (Fin q) ↦
          (⟨S.card, by have := S.card_le_univ; rw [Fintype.card_fin] at this; omega⟩ :
            Fin (q + 1)) = r).card = q.choose r.1 := by
        have hset : (Finset.univ.filter fun S : Finset (Fin q) ↦
            (⟨S.card, by have := S.card_le_univ; rw [Fintype.card_fin] at this; omega⟩ :
              Fin (q + 1)) = r) = Finset.powersetCard r.1 (Finset.univ : Finset (Fin q)) := by
          ext S
          simp [Finset.mem_powersetCard, Fin.ext_iff]
        rw [hset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [hcard_eq]
    rw [hcard_group]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij
      (fun p : Σ r : Fin (q + 1), (Fin (K + 1) → Fin (r.1 + 1)) ↦
        Fin.snoc (fun l ↦ (⟨(p.2 l).1, by omega⟩ : Fin (q + 1))) (Fin.last q))
      (fun p hp ↦ by
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, mem_monChains] at hp ⊢
        refine ⟨?_, ?_, Fin.snoc_last _ _⟩
        · intro i j hij
          induction i using Fin.lastCases with
          | last =>
            have hj : j = Fin.last (K + 1) := le_antisymm (Fin.le_last j) hij
            subst hj; exact le_rfl
          | cast i' =>
            induction j using Fin.lastCases with
            | last =>
              simp only [Fin.snoc_castSucc, Fin.snoc_last]
              exact Fin.le_last _
            | cast j' =>
              simp only [Fin.snoc_castSucc]
              exact hp.1 (Fin.castSucc_le_castSucc_iff.mp hij)
        · rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
          ext; simp [hp.2.1])
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, true_and,
          mem_monChains] at hp₁ hp₂
        have hval : ∀ l : Fin (K + 1), (p₁.2 l).1 = (p₂.2 l).1 := by
          intro l
          have h := congrArg (fun f ↦ (f l.castSucc).1) heq
          simpa [Fin.snoc_castSucc] using h
        have hr : p₁.1 = p₂.1 := by
          ext
          have hl := hval (Fin.last K)
          have h1 : (p₁.2 (Fin.last K)).1 = p₁.1.1 := congrArg Fin.val hp₁.2.2
          have h2 : (p₂.2 (Fin.last K)).1 = p₂.1.1 := congrArg Fin.val hp₂.2.2
          omega
        cases p₁ with | mk r₁ c₁ =>
        cases p₂ with | mk r₂ c₂ =>
        dsimp only at hr hval
        subst hr
        congr 1
        ext l
        exact hval l)
      (fun c hc ↦ by
        simp only [Finset.mem_coe, mem_monChains] at hc
        set r : Fin (q + 1) := c (Fin.castSucc (Fin.last K))
        refine ⟨⟨r, fun l ↦ ⟨(c l.castSucc).1, by
            have hle : c l.castSucc ≤ r := hc.1 (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last l))
            exact Nat.lt_succ_of_le hle⟩⟩, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, true_and, mem_monChains]
          refine ⟨fun i j hij ↦ hc.1 (Fin.castSucc_le_castSucc_iff.mpr hij), ?_, ?_⟩
          · ext; simp [hc.2.1]
          · ext; simp [r]
        · ext i
          induction i using Fin.lastCases with
          | last => simp [Fin.snoc_last, hc.2.2]
          | cast i' => simp [Fin.snoc_castSucc])
      (fun p hp ↦ by
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, mem_monChains] at hp
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
        have hlast_eq : (p.2 (Fin.last K)).1 = p.1.1 := congrArg Fin.val hp.2.2
        have hprod_eq :
            (∏ l : Fin K, (((Fin.snoc (α := fun _ ↦ Fin (q + 1))
                (fun l ↦ (⟨(p.2 l).1, by omega⟩ : Fin (q + 1)))
              (Fin.last q) l.castSucc.succ).1 - (p.2 l.castSucc).1).factorial : ℂ)) =
            ∏ l : Fin K, (((p.2 l.succ).1 - (p.2 l.castSucc).1).factorial : ℂ) := by
          refine Finset.prod_congr rfl fun l _ ↦ ?_
          have hcs : l.castSucc.succ = l.succ.castSucc := by ext; simp
          rw [hcs, Fin.snoc_castSucc]
        rw [hprod_eq, hlast_eq, Fin.val_last]
        have hchoose : (q.choose p.1.1 : ℂ) * (p.1.1.factorial : ℂ) * ((q - p.1.1).factorial : ℂ) =
            (q.factorial : ℂ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ p.1.2)
        have hf1 : ((q - p.1.1).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hfp : (∏ l : Fin K, (((p.2 l.succ).1 - (p.2 l.castSucc).1).factorial : ℂ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun l _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [← mul_assoc]
        congr 1
        field_simp [hf1, hfp]
        rw [← hchoose])

private theorem sum_monotone_diffs :
    ∀ (m : ℕ) (f : Fin (m + 1) → ℕ), Monotone f →
      ∑ l : Fin m, (f l.succ - f l.castSucc) = f (Fin.last m) - f 0
  | 0, f, _ => by simp
  | m + 1, f, hf => by
    rw [Fin.sum_univ_castSucc]
    have hprev : ∑ i : Fin m, (f i.castSucc.succ - f i.castSucc.castSucc) =
        ∑ i : Fin m, ((f ∘ Fin.castSucc) i.succ - (f ∘ Fin.castSucc) i.castSucc) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hs : i.castSucc.succ = i.succ.castSucc := by ext; simp
      rw [hs]; rfl
    rw [hprev, sum_monotone_diffs m (f ∘ Fin.castSucc) (hf.comp Fin.strictMono_castSucc.monotone)]
    simp only [Function.comp_apply, Fin.castSucc_zero]
    have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
    rw [hlast]
    have h1 : f 0 ≤ f (Fin.castSucc (Fin.last m)) := hf (Fin.zero_le _)
    have h2 : f (Fin.castSucc (Fin.last m)) ≤ f (Fin.last (m + 1)) := hf (Fin.le_last _)
    omega

private theorem chain_prod_phaseApproxMatrix {K q : ℕ} (δ : ℝ) (x : Fin (q + 1) → ℝ)
    {c : Fin (K + 1) → Fin (q + 1)} (hc : c ∈ monChains K q) :
    ∏ l : Fin K, phaseApproxMatrix δ x (c l.castSucc) (c l.succ) =
      (-Complex.I * (δ : ℂ)) ^ q /
        (∏ l : Fin K, (((c l.succ).1 - (c l.castSucc).1).factorial : ℂ)) *
        Complex.exp (-Complex.I * (δ : ℂ) *
          ((∑ s : Fin (q + 1), chainPhaseWeight c s * x s : ℝ) : ℂ)) := by
  rw [mem_monChains] at hc
  have hstep : ∀ l : Fin K, phaseApproxMatrix δ x (c l.castSucc) (c l.succ) =
      ((-Complex.I * (δ : ℂ)) ^ ((c l.succ).1 - (c l.castSucc).1) /
        (((c l.succ).1 - (c l.castSucc).1).factorial : ℂ)) *
      Complex.exp (-Complex.I * (δ : ℂ) *
        (nodeMean (subSlice x (c l.castSucc) (c l.succ)
          (hc.1 (Fin.castSucc_le_succ l))) : ℂ)) :=
    fun l ↦ phaseApproxMatrix_apply_of_le δ x (hc.1 (Fin.castSucc_le_succ l))
  simp_rw [hstep, Finset.prod_mul_distrib, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum, ← Complex.exp_sum]
  have htelesc : ∑ l : Fin K, ((c l.succ).1 - (c l.castSucc).1) = q := by
    have := sum_monotone_diffs K (fun l ↦ (c l).1) hc.1
    rw [hc.2.1, hc.2.2] at this
    simpa using this
  rw [htelesc]
  congr 2
  have hsum : ∑ l : Fin K, -Complex.I * (δ : ℂ) *
      (nodeMean (subSlice x (c l.castSucc) (c l.succ) (hc.1 (Fin.castSucc_le_succ l))) : ℂ) =
      -Complex.I * (δ : ℂ) *
        ((∑ l : Fin K, nodeMean (subSlice x (c l.castSucc) (c l.succ)
          (hc.1 (Fin.castSucc_le_succ l))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
  rw [hsum, sum_intervalMean_eq_sum_phaseWeight hc.1 x]

/-- **Sum-of-phases identity** (Section 3.2, Eq. `eq:e-hat2`):
`\hat{e}_K^{-i τ [x_0, ..., x_q]} = ((-i τ/K)^q / q!) ∑_k e^{-i (τ/K) ∑_s \alpha_s(k) x_s}`. -/
theorem expDividedDiffApprox_eq_phase_sum (K : ℕ) (τ : ℝ) {q : ℕ} (x : Fin (q + 1) → ℝ) :
    expDividedDiffApprox K τ x =
      (-Complex.I * ((τ / K : ℝ) : ℂ)) ^ q / (q.factorial : ℂ) *
        ∑ k : Fin q → Fin K,
          Complex.exp (-Complex.I * ((τ / K : ℝ) : ℂ) *
            ((∑ s : Fin (q + 1), phaseWeight k s * x s : ℝ) : ℂ)) := by
  rw [expDividedDiffApprox_eq_monChain_sum]
  have hcomp := sum_comp_prefixChain K q (fun c ↦
      Complex.exp (-Complex.I * ((τ / K : ℝ) : ℂ) *
        ((∑ s : Fin (q + 1), chainPhaseWeight c s * x s : ℝ) : ℂ)))
  simp only [phaseWeight]
  rw [hcomp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [chain_prod_phaseApproxMatrix (τ / K) x hc]
  have hqf : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  have hpf : (∏ l : Fin K, (((c l.succ).1 - (c l.castSucc).1).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hqf, hpf]

/-- Multinomial reindexing over `\Omega_{(K, q)} = antidiagonalTuple K q` (Section 3.2,
Eq. `eq:e-hat`):
`\hat{e}_K^{-i τ [x]} = ((-i δ)^q / q!) ∑_c multinomial(Δc) e^{-i δ ∑_s \alpha_s x_s}`. -/
theorem expDividedDiffApprox_eq_multinomial_sum (K : ℕ) (τ : ℝ) {q : ℕ} (x : Fin (q + 1) → ℝ) :
    expDividedDiffApprox K τ x =
      (-Complex.I * ((τ / K : ℝ) : ℂ)) ^ q / (q.factorial : ℂ) *
        ∑ c ∈ monChains K q,
          ((Nat.multinomial Finset.univ (fun l : Fin K ↦ (c l.succ).1 - (c l.castSucc).1) : ℂ) *
            Complex.exp (-Complex.I * ((τ / K : ℝ) : ℂ) *
              ((∑ s : Fin (q + 1), chainPhaseWeight c s * x s : ℝ) : ℂ))) := by
  rw [expDividedDiffApprox_eq_monChain_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [chain_prod_phaseApproxMatrix (τ / K) x hc]
  have hmon := mem_monChains.mp hc
  have hsum_j : ∑ l : Fin K, ((c l.succ).1 - (c l.castSucc).1) = q := by
    have := sum_monotone_diffs K (fun l ↦ (c l).1) hmon.1
    rw [hmon.2.1, hmon.2.2] at this
    simpa using this
  have hmult : (Nat.multinomial Finset.univ (fun l : Fin K ↦ (c l.succ).1 - (c l.castSucc).1) : ℂ) *
      (∏ l : Fin K, (((c l.succ).1 - (c l.castSucc).1).factorial : ℂ)) = (q.factorial : ℂ) := by
    have hnat := Nat.multinomial_spec Finset.univ (fun l : Fin K ↦ (c l.succ).1 - (c l.castSucc).1)
    rw [hsum_j, mul_comm] at hnat
    exact_mod_cast hnat
  have hqf : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  have hpf : (∏ l : Fin K, (((c l.succ).1 - (c l.castSucc).1).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hdiv : (Nat.multinomial Finset.univ (fun l : Fin K ↦ (c l.succ).1 - (c l.castSucc).1) : ℂ) =
      (q.factorial : ℂ) / ∏ l : Fin K, (((c l.succ).1 - (c l.castSucc).1).factorial : ℂ) := by
    rw [eq_div_iff hpf]; exact hmult
  rw [hdiv]
  field_simp [hqf, hpf]

/-! ### Repaired Eq. `eq:alpha2` and counterexample for single-interval nodes -/

/-- Set of active intervals `l ∈ Fin K` whose range `[\Sigma_l, \Sigma_{l+1}]` contains `s`. -/
def activeIntervals {K q : ℕ} (k : Fin q → Fin K) (s : Fin (q + 1)) : Finset (Fin K) :=
  Finset.univ.filter fun l : Fin K ↦ prefixCount k l.castSucc ≤ s.1 ∧ s.1 ≤ prefixCount k l.succ

theorem mem_activeIntervals {K q : ℕ} (k : Fin q → Fin K) (s : Fin (q + 1)) (l : Fin K) :
    l ∈ activeIntervals k s ↔
      prefixCount k l.castSucc ≤ s.1 ∧ s.1 ≤ prefixCount k l.succ := by
  simp [activeIntervals]

theorem activeIntervals_nonempty {K q : ℕ} (hK : 0 < K) (k : Fin q → Fin K)
    (s : Fin (q + 1)) : (activeIntervals k s).Nonempty := by
  by_cases h0 : s.1 = 0
  · refine ⟨⟨0, hK⟩, ?_⟩
    simp only [activeIntervals, Finset.mem_filter, Finset.mem_univ, true_and, h0]
    exact ⟨by simp, Nat.zero_le _⟩
  · have hK_le : s.1 ≤ prefixCount k (Fin.last K) := by
      rw [prefixCount_last]; exact Nat.le_of_lt_succ s.2
    have haux : ∀ m : ℕ, (hm : m ≤ K) → s.1 ≤ prefixCount k ⟨m, by omega⟩ →
        ∃ l : Fin K, prefixCount k l.castSucc ≤ s.1 ∧ s.1 ≤ prefixCount k l.succ := by
      intro m
      induction m with
      | zero =>
        intro _ hs
        have : prefixCount k 0 = 0 := prefixCount_zero k
        change s.1 ≤ prefixCount k 0 at hs
        omega
      | succ m ih =>
        intro hm hs
        by_cases hprev : s.1 ≤ prefixCount k ⟨m, by omega⟩
        · exact ih (by omega) hprev
        · refine ⟨⟨m, by omega⟩, ?_, ?_⟩
          · change prefixCount k ⟨m, by omega⟩ ≤ s.1; omega
          · exact hs
    obtain ⟨l, h1, h2⟩ := haux K le_rfl hK_le
    exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩

/-- **Repaired Eq. `eq:alpha2` (multi-interval case)**: when `s` lies in at least two intervals
(`lMin < lMax`, corresponding to `\ell_{\max} ≥ \ell_{\min} + 2` in 1-indexed notation),
`\alpha_s` equals `1 / (j_{lMin} + 1) + 1 / (j_{lMax} + 1) + (lMax - lMin - 1)`. -/
theorem phaseWeight_eq_endpoints_of_lt {K q : ℕ} (k : Fin q → Fin K) (s : Fin (q + 1))
    {lMin lMax : Fin K} (hmin : lMin ∈ activeIntervals k s) (hmax : lMax ∈ activeIntervals k s)
    (hle_min : ∀ l ∈ activeIntervals k s, lMin ≤ l)
    (hle_max : ∀ l ∈ activeIntervals k s, l ≤ lMax)
    (hlt : lMin < lMax) :
    phaseWeight k s =
      ((prefixCount k lMin.succ - prefixCount k lMin.castSucc + 1 : ℕ) : ℝ)⁻¹ +
        ((prefixCount k lMax.succ - prefixCount k lMax.castSucc + 1 : ℕ) : ℝ)⁻¹ +
        ((lMax.1 - lMin.1 - 1 : ℕ) : ℝ) := by
  rw [phaseWeight_eq_sum, ← Finset.sum_filter]
  change ∑ l ∈ activeIntervals k s,
      ((prefixCount k l.succ - prefixCount k l.castSucc + 1 : ℕ) : ℝ)⁻¹ = _
  have hact : activeIntervals k s = Finset.Icc lMin lMax := by
    ext l
    simp only [Finset.mem_Icc]
    constructor
    · intro hl; exact ⟨hle_min l hl, hle_max l hl⟩
    · rintro ⟨h1, h2⟩
      simp only [activeIntervals, Finset.mem_filter, Finset.mem_univ, true_and] at hmin hmax ⊢
      refine ⟨?_, ?_⟩
      · exact (prefixCount_mono k (Fin.castSucc_le_castSucc_iff.mpr h2)).trans hmax.1
      · exact hmin.2.trans (prefixCount_mono k (Fin.succ_le_succ_iff.mpr h1))
  rw [hact]
  have hmin_mem : lMin ∈ Finset.Icc lMin lMax := Finset.mem_Icc.mpr ⟨le_rfl, hlt.le⟩
  rw [← Finset.add_sum_erase _ _ hmin_mem]
  have hmax_mem : lMax ∈ (Finset.Icc lMin lMax).erase lMin :=
    Finset.mem_erase.mpr ⟨hlt.ne', Finset.mem_Icc.mpr ⟨hlt.le, le_rfl⟩⟩
  rw [← Finset.add_sum_erase _ _ hmax_mem]
  have hmid : ∀ l ∈ ((Finset.Icc lMin lMax).erase lMin).erase lMax,
      ((prefixCount k l.succ - prefixCount k l.castSucc + 1 : ℕ) : ℝ)⁻¹ = 1 := by
    intro l hl
    simp only [Finset.mem_erase, Finset.mem_Icc] at hl
    have hl1 : lMin.succ ≤ l.castSucc := by
      change lMin.1 + 1 ≤ l.1
      have : lMin.1 < l.1 := lt_of_le_of_ne hl.2.2.1 (Fin.val_ne_of_ne (Ne.symm hl.2.1))
      omega
    have hl2 : l.succ ≤ lMax.castSucc := by
      change l.1 + 1 ≤ lMax.1
      have : l.1 < lMax.1 := lt_of_le_of_ne hl.2.2.2 (Fin.val_ne_of_ne hl.1)
      omega
    simp only [activeIntervals, Finset.mem_filter, Finset.mem_univ, true_and] at hmin hmax
    have hs1 : s.1 ≤ prefixCount k l.castSucc := hmin.2.trans (prefixCount_mono k hl1)
    have hs2 : prefixCount k l.succ ≤ s.1 := (prefixCount_mono k hl2).trans hmax.1
    have hmono : prefixCount k l.castSucc ≤ prefixCount k l.succ :=
      prefixCount_mono k (Fin.castSucc_le_succ l)
    have heq : prefixCount k l.succ - prefixCount k l.castSucc = 0 := by omega
    simp [heq]
  rw [Finset.sum_congr rfl hmid, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (((Finset.Icc lMin lMax).erase lMin).erase lMax).card = lMax.1 - lMin.1 - 1 := by
    rw [Finset.card_erase_of_mem hmax_mem, Finset.card_erase_of_mem hmin_mem, Fin.card_Icc]
    have : lMin.1 < lMax.1 := hlt
    omega
  rw [hcard]
  ring

/-- **Repaired Eq. `eq:alpha2` (single-interval boundary case)**: when `s` lies in a unique
interval (`lMin = lMax`, corresponding to `\ell_{\max} = \ell_{\min} + 1`),
`\alpha_s` equals `1 / (j_{lMin} + 1)`. -/
theorem phaseWeight_eq_of_eq {K q : ℕ} (k : Fin q → Fin K) (s : Fin (q + 1))
    {l₀ : Fin K} (hmem : l₀ ∈ activeIntervals k s)
    (huniq : ∀ l ∈ activeIntervals k s, l = l₀) :
    phaseWeight k s =
      ((prefixCount k l₀.succ - prefixCount k l₀.castSucc + 1 : ℕ) : ℝ)⁻¹ := by
  rw [phaseWeight_eq_sum, ← Finset.sum_filter]
  change ∑ l ∈ activeIntervals k s,
      ((prefixCount k l.succ - prefixCount k l.castSucc + 1 : ℕ) : ℝ)⁻¹ = _
  have hsing : activeIntervals k s = {l₀} := by
    ext l
    simp only [Finset.mem_singleton]
    exact ⟨huniq l, fun h ↦ h ▸ hmem⟩
  rw [hsing, Finset.sum_singleton]

/-- **Counterexample to literal Eq. `eq:alpha2`** (Section 3.2, line 226):
for `K = 3, q = 2`, `{\bf k}_2 = (0, 0)` (i.e. `j = (2, 0, 0)`, `\Sigma = (0, 2, 2, 2)`), and
`s = 1`, the unique active interval is `l = 0` (`\ell_{\min} = 0, \ell_{\max} = 1` in the
paper's indexing). The true weight is `\alpha_1 = 1/3`, whereas literal Eq. `eq:alpha2`
evaluates to `1/3 + 1/3 + (1 - 0 - 2) = -1/3 ≠ 1/3`. -/
theorem counterexample_eq_alpha2 :
    let k : Fin 2 → Fin 3 := fun _ ↦ 0
    let s : Fin 3 := 1
    let lMin : ℕ := 0
    let lMax : ℕ := 1
    activeIntervals k s = {0} ∧
      phaseWeight k s = (1 : ℝ) / 3 ∧
      ((prefixCount k 1 - prefixCount k 0 + 1 : ℕ) : ℝ)⁻¹ +
        ((prefixCount k 1 - prefixCount k 0 + 1 : ℕ) : ℝ)⁻¹ +
        ((lMax : ℝ) - (lMin : ℝ) - 2) = -((1 : ℝ) / 3) ∧
      phaseWeight k s ≠
        ((prefixCount k 1 - prefixCount k 0 + 1 : ℕ) : ℝ)⁻¹ +
          ((prefixCount k 1 - prefixCount k 0 + 1 : ℕ) : ℝ)⁻¹ +
          ((lMax : ℝ) - (lMin : ℝ) - 2) := by
  have hact : activeIntervals (fun _ : Fin 2 ↦ (0 : Fin 3)) (1 : Fin 3) = {0} := by
    decide
  have hpc0 : prefixCount (fun _ : Fin 2 ↦ (0 : Fin 3)) 0 = 0 := by decide
  have hpc1 : prefixCount (fun _ : Fin 2 ↦ (0 : Fin 3)) 1 = 2 := by decide
  have hpw : phaseWeight (fun _ : Fin 2 ↦ (0 : Fin 3)) (1 : Fin 3) = (1 : ℝ) / 3 := by
    rw [phaseWeight_eq_of_eq _ _ (l₀ := 0) (by rw [hact]; simp)
      (fun l hl ↦ by rw [hact] at hl; exact Finset.mem_singleton.mp hl)]
    change ((prefixCount (fun _ : Fin 2 ↦ (0 : Fin 3)) 1 -
      prefixCount (fun _ : Fin 2 ↦ (0 : Fin 3)) 0 + 1 : ℕ) : ℝ)⁻¹ = 1 / 3
    rw [hpc1, hpc0]; norm_num
  refine ⟨hact, hpw, ?_, ?_⟩
  · rw [hpc1, hpc0]; norm_num
  · rw [hpw, hpc1, hpc0]; norm_num


end Papers.arxiv_2412_10667
