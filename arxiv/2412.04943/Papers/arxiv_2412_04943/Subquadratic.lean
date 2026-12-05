module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthijs Ebbens, Nicole Funk, Jan
   Höckendorff, Christian Sohler, Vera Weil, "A Subquadratic Time Approximation Algorithm for
   Individually Fair k-Center", arXiv:2412.04943, https://arxiv.org/abs/2412.04943. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_04943.CostCandidates
public import Papers.arxiv_2412_04943.FairSampling

import CslibFrontier.Probability.PMF.Event
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 5.3: Subquadratic Time Approximation Algorithm

This module formalizes Section 5.3 of Ebbens, Funk, Höckendorff, Sohler, and Weil
(`arXiv:2412.04943`, `main.tex:525-584`):

* Algorithm 6 `(10, 2 + ε)-ApproxFairCenter` (`main.tex:531-557`):
  `subquadraticApproxFairCenterProg` (using the approximated fairness radii `\tilde{r}` in the
  final `FairCenter` call as analyzed in `main.tex:573-579`; see `README.md` `## Formalization
  Notes` for the printed typo `r_k` at `main.tex:554` and the reversed `(fairness, cost)` tuple
  convention).
* **Theorem `thm: subquadratic time`** (`main.tex:560-584`, also Result 3 at `main.tex:102-109`):
  `subquadraticApproxFairCenter_prob_ge`, `countQueries_subquadraticApproxFairCenterProg_real_le`,
  and `theorem_subquadratic_time`, proving that with probability at least `1 - \delta` Algorithm 6
  computes a center set of size at most `k` with cost at most `(2 + \varepsilon) \Delta^*` and
  `(10 \alpha, k)`-individual fairness, in worst-case `O(k n \log(n / \delta) + k^2 / \varepsilon)`
  operations.
-/

public section

namespace Papers.arxiv_2412_04943

open Cslib (FreeM)
open Cslib.Probability.PMF

section SubquadraticAlgo

/-- Core subquadratic pipeline executed when `6 * k ≤ n` and `k^2 / ε ≤ n^2 \ln n`
(`main.tex:539-555`), using `\tilde{r}` in the final `FairCenter` call as proved at
`main.tex:573-579`. -/
@[expose] noncomputable def subquadraticCoreProg {n : ℕ} (hn : 0 < n) (k : ℕ) (α ε δ : ℝ)
    (S : Fin (sampleSize n k δ) → Fin n) : FreeM (MetricOp n) (Option (List (Fin n))) := do
  let rtilde? ← approxFairRadiiProg k δ S
  match rtilde? with
  | none => pure none
  | some rtilde => do
    let L ← costCandidatesProg hn k (ε / 2)
    let sorted ← sortByKeyProg rtilde (List.finRange n)
    let Δ? ← medianSearchProg
      (fun Δ => Option.isSome <$> fairCenterProg k α Δ rtilde sorted) L none
    match Δ? with
    | none => pure none
    | some Δ => fairCenterProg k α Δ rtilde sorted

/-- **Algorithm 6 `(10, 2 + ε)-ApproxFairCenter`** (`main.tex:531-557`):
falls back to Algorithm 2 `(2, 2)-ApproxFairCenter` when `k > n / 6` or `k^2 / ε > n^2 \ln n`,
and otherwise runs `subquadraticCoreProg` combining `ApproxFairRadii`, `CostCandidates`, and
median-partition binary search over `FairCenter`. -/
@[expose] noncomputable def subquadraticApproxFairCenterProg {n : ℕ} (hn : 0 < n) (k : ℕ)
    (α ε δ : ℝ) (S : Fin (sampleSize n k δ) → Fin n) :
    FreeM (MetricOp n) (Option (List (Fin n))) := by
  classical
  exact
    if 6 * k > n ∨ (k : ℝ) ^ 2 / ε > (n : ℝ) ^ 2 * Real.log (n : ℝ) then
      approxFairCenter22Prog k α
    else
      subquadraticCoreProg hn k α ε δ S

/-- Deterministic correctness of `subquadraticCoreProg` whenever `ApproxFairRadii` succeeds with
`5`-approximate fairness radii `r_k(p) ≤ \tilde{r}(p) ≤ 5 r_k(p)` (`main.tex:569-579`). -/
theorem eval_subquadraticCoreProg_of_good_radii {P : Type*} [MetricSpace P] [Fintype P]
    [Nonempty P] {k : ℕ} {α ε δ : ℝ} (hk : 0 < k) (hα : 0 < α) (hε : 0 < ε)
    (e : Fin (Fintype.card P) ≃ P)
    (S : Fin (sampleSize (Fintype.card P) k δ) → Fin (Fintype.card P))
    (rtilde : Fin (Fintype.card P) → ℝ)
    (hr_eval : (approxFairRadiiProg k δ S).eval (metricOracle e) = some rtilde)
    (hr_bounds : ∀ i : Fin (Fintype.card P),
      fairRadius k (e i) ≤ rtilde i ∧ rtilde i ≤ 5 * fairRadius k (e i))
    (hfeas : ∃ C : Finset P, IsFeasible k α C) :
    ∃ Lc, (subquadraticCoreProg (Fintype.card_pos (α := P)) k α ε δ S).eval (metricOracle e) =
        some Lc ∧
      IsBicriteriaApprox k α (2 + ε) 10 (Lc.toFinset.map e.toEmbedding) := by
  classical
  obtain ⟨Δstar, hΔstar0, hopt, _, _, _⟩ := exists_real_eq_fairOptCost hfeas
  obtain ⟨Cstar, hCstar_feas, hCstar_cost⟩ := exists_feasible_eq_fairOptCost hfeas
  have hε2 : 0 < ε / 2 := half_pos hε
  have hcc := costCandidatesProg_spec (α := α) hk hε2 e
  set L := (costCandidatesProg (Fintype.card_pos (α := P)) k (ε / 2)).eval (metricOracle e)
  obtain ⟨Δ₀, hΔ₀_mem, hΔ₀_lo, hΔ₀_hi⟩ := hcc.2.2.2 Δstar hfeas hopt
  set sorted := (sortByKeyProg rtilde (List.finRange (Fintype.card P))).eval (metricOracle e)
  have hperm : sorted.Perm (List.finRange (Fintype.card P)) :=
    perm_eval_sortByKeyProg e rtilde (List.finRange (Fintype.card P))
  have hcover : ∀ p : P, p ∈ sorted.map e := fun p =>
    List.mem_map.2 ⟨e.symm p, hperm.mem_iff.2 (List.mem_finRange _), e.apply_symm_apply p⟩
  set rP : P → ℝ := fun p => rtilde (e.symm p)
  have hrP_lo : ∀ p : P, fairRadius k p ≤ rP p := fun p => by
    simpa [rP] using (hr_bounds (e.symm p)).1
  have hrP_hi : ∀ p : P, rP p ≤ 5 * fairRadius k p := fun p => by
    simpa [rP] using (hr_bounds (e.symm p)).2
  have hrP_nn : ∀ p : P, 0 ≤ rP p := fun p => (fairRadius_nonneg k p).trans (hrP_lo p)
  have hsorted : (sorted.map e).Pairwise fun p q => rP p ≤ rP q := by
    have hp := pairwise_eval_sortByKeyProg e rtilde (List.finRange (Fintype.card P))
    rw [List.pairwise_map]
    exact hp.imp fun {i j} h => by simpa [rP] using h
  have hsuffix : ∀ y : ℝ, Δ₀ ≤ y →
      (Option.isSome <$> fairCenterProg k α y rtilde sorted).eval (metricOracle e) = true := by
    intro y hy
    simp only [FreeM.eval_map]
    have hlen : (fairCenterList α y rP (sorted.map e)).length ≤ k := by
      refine length_fairCenterList_le hα hsorted (fun p _ => hrP_lo p) ⟨Cstar, hCstar_feas, ?_⟩
      rw [hCstar_cost, hopt]
      exact WithTop.coe_le_coe.2 (hΔ₀_lo.trans hy)
    obtain ⟨Lc, hLc, _⟩ := (eval_fairCenterProg e k α y rtilde sorted).1 hlen
    simp [hLc]
  obtain ⟨Δ, hΔ_eq, hΔ_mem, hΔ_le, hΔ_ok⟩ :=
    eval_medianSearchProg_spec e
      (fun y => Option.isSome <$> fairCenterProg k α y rtilde sorted) hΔ₀_mem hsuffix
  have hΔ0 : 0 ≤ Δ := hcc.1 Δ hΔ_mem
  simp only [FreeM.eval_map] at hΔ_ok
  cases hfc : (fairCenterProg k α Δ rtilde sorted).eval (metricOracle e) with
  | none => simp [hfc] at hΔ_ok
  | some Lc =>
    have hfull_le : (fairCenterList α Δ rP (sorted.map e)).length ≤ k := by
      by_contra hgt
      push Not at hgt
      have hnone := (eval_fairCenterProg e k α Δ rtilde sorted).2 hgt
      rw [hnone] at hfc
      cases hfc
    obtain ⟨Lc', hLc', hset_eq⟩ := (eval_fairCenterProg e k α Δ rtilde sorted).1 hfull_le
    rw [hLc'] at hfc
    cases hfc
    refine ⟨Lc, ?_, ?_⟩
    · simp only [subquadraticCoreProg, FreeM.eval_bind, hr_eval]
      change (match (medianSearchProg
          (fun y => Option.isSome <$> fairCenterProg k α y rtilde sorted) L none).eval
            (metricOracle e) with
        | none => (pure none : FreeM (MetricOp (Fintype.card P))
            (Option (List (Fin (Fintype.card P)))))
        | some d => fairCenterProg k α d rtilde sorted).eval (metricOracle e) = some Lc
      rw [hΔ_eq]
      dsimp only
      exact hLc'
    · rw [hset_eq, isBicriteriaApprox_iff]
      refine ⟨(card_fairCenter_le_length α Δ rP (sorted.map e)).trans hfull_le, ?_,
        isIndividuallyFair_iff.2 fun p => ?_⟩
      · intro Δ' hΔ'
        rw [hopt, WithTop.coe_le_coe] at hΔ'
        rw [Cslib.Algorithms.Lean.KCenter.radius_le_iff]
        intro p
        have hc := centerDist_fairCenter_le (r := rP) hα hΔ0 hrP_nn hcover p
        refine hc.trans (WithTop.coe_le_coe.2 ?_)
        have hmin : min (α * rP p) Δ ≤ Δ := min_le_right _ _
        have h2Δ : 2 * Δ ≤ (2 + ε) * Δstar := by linarith
        have hmul : (2 + ε) * Δstar ≤ (2 + ε) * Δ' :=
          mul_le_mul_of_nonneg_left hΔ' (by linarith)
        linarith
      · have hc := centerDist_fairCenter_le (r := rP) hα hΔ0 hrP_nn hcover p
        refine hc.trans (WithTop.coe_le_coe.2 ?_)
        have hmin : min (α * rP p) Δ ≤ α * rP p := min_le_left _ _
        have h5 : α * rP p ≤ α * (5 * fairRadius k p) :=
          mul_le_mul_of_nonneg_left (hrP_hi p) hα.le
        linarith

/-- **Theorem `thm: subquadratic time` (Probability Guarantee)** (`main.tex:560-579`):
for `k ≥ 1`, `α > 0`, `ε > 0`, `δ ∈ (0, 1)`, injective distances from each point
(`∀ p, Function.Injective (dist p)`), and any feasible `α`-fair `k`-center instance,
Algorithm 6 outputs with probability at least `1 - δ` a center set `C` of size at most `k` with
cost at most `(2 + ε) Δ*` and `(10 α, k)`-individual fairness (`IsBicriteriaApprox k α (2 + ε) 10`,
written `(10, 2 + ε)` in the reversed tuple order of `main.tex:562`). -/
theorem subquadraticApproxFairCenter_prob_ge {P : Type*} [MetricSpace P] [Fintype P] [Nonempty P]
    {k : ℕ} {α ε δ : ℝ} (hk : 0 < k) (hα : 0 < α) (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hinj : ∀ p : P, Function.Injective (dist p))
    (e : Fin (Fintype.card P) ≃ P)
    (hfeas : ∃ C : Finset P, IsFeasible k α C) :
    let s := sampleSize (Fintype.card P) k δ
    1 - δ ≤ ((uniformOfFintype (Fin s → Fin (Fintype.card P))).toOuterMeasure
      {S | ∃ Lc, (subquadraticApproxFairCenterProg (Fintype.card_pos (α := P)) k α ε δ S).eval
          (metricOracle e) = some Lc ∧
        IsBicriteriaApprox k α (2 + ε) 10 (Lc.toFinset.map e.toEmbedding)}).toReal := by
  classical
  set s := sampleSize (Fintype.card P) k δ
  set μ := uniformOfFintype (Fin s → Fin (Fintype.card P))
  by_cases hbranch :
      6 * k > Fintype.card P ∨
        (k : ℝ) ^ 2 / ε > (Fintype.card P : ℝ) ^ 2 * Real.log (Fintype.card P : ℝ)
  · obtain ⟨Lc, hLc_eval, hLc_approx⟩ := approxFairCenter22_correct hk hα e hfeas
    have hLc_sub : IsBicriteriaApprox k α (2 + ε) 10 (Lc.toFinset.map e.toEmbedding) :=
      hLc_approx.mono hα.le (by linarith) (by norm_num)
    have huniv :
        {S : Fin s → Fin (Fintype.card P) |
          ∃ Lc, (subquadraticApproxFairCenterProg
              (Fintype.card_pos (α := P)) k α ε δ S).eval (metricOracle e) = some Lc ∧
            IsBicriteriaApprox k α (2 + ε) 10 (Lc.toFinset.map e.toEmbedding)} = Set.univ := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, subquadraticApproxFairCenterProg,
        hbranch, ↓reduceIte]
      exact ⟨Lc, hLc_eval, hLc_sub⟩
    change 1 - δ ≤ (μ.toOuterMeasure _).toReal
    rw [huniv]
    have hadd := toOuterMeasure_toReal_add_compl μ Set.univ
    have h0 : μ.toOuterMeasure ∅ = 0 := by simp
    rw [Set.compl_univ, h0, ENNReal.toReal_zero, add_zero] at hadd
    linarith
  · have hkn : 6 * k ≤ Fintype.card P := by omega
    have hrad := (lemma_approx_fair_radii hk hkn hδ0 hδ1 hinj e).1
    set good : Set (Fin s → Fin (Fintype.card P)) :=
      {S | ∃ rtilde, (approxFairRadiiProg k δ S).eval (metricOracle e) = some rtilde ∧
        ∀ i : Fin (Fintype.card P),
          fairRadius k (e i) ≤ rtilde i ∧ rtilde i ≤ 5 * fairRadius k (e i)}
    set target : Set (Fin s → Fin (Fintype.card P)) :=
      {S | ∃ Lc, (subquadraticApproxFairCenterProg (Fintype.card_pos (α := P)) k α ε δ S).eval
          (metricOracle e) = some Lc ∧
        IsBicriteriaApprox k α (2 + ε) 10 (Lc.toFinset.map e.toEmbedding)}
    have hsub : good ⊆ target := by
      intro S hS
      simp only [good, target, Set.mem_ofPred_eq, subquadraticApproxFairCenterProg,
        hbranch, ↓reduceIte] at hS ⊢
      obtain ⟨rtilde, hr_eval, hr_bounds⟩ := hS
      exact eval_subquadraticCoreProg_of_good_radii hk hα hε e S rtilde hr_eval hr_bounds hfeas
    have hmono : (μ.toOuterMeasure good).toReal ≤ (μ.toOuterMeasure target).toReal :=
      ENNReal.toReal_mono (toOuterMeasure_ne_top μ _) (μ.toOuterMeasure.mono hsub)
    exact hrad.trans hmono

/-- **Theorem `thm: subquadratic time` (Worst-Case Running Time)** (`main.tex:563, 581-583`):
for `k ≥ 1`, `n ≥ 2`, `ε > 0`, `δ ∈ (0, 1)`, every `α : ℝ`, and EVERY sample `S` (across both
branches and both success and failure runs), Algorithm 6 uses at most
`11000 * (k * n * \ln(n / \delta) + k^2 / \varepsilon)`
(`O(k n \log(n / \delta) + k^2 / \varepsilon)`) operations. -/
theorem countQueries_subquadraticApproxFairCenterProg_real_le {P : Type*} [MetricSpace P]
    [Fintype P] [Nonempty P] {k : ℕ} {ε δ : ℝ} (hk : 0 < k) (hn : 2 ≤ Fintype.card P)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (α : ℝ) (e : Fin (Fintype.card P) ≃ P)
    (S : Fin (sampleSize (Fintype.card P) k δ) → Fin (Fintype.card P)) :
    ((subquadraticApproxFairCenterProg (Fintype.card_pos (α := P)) k α ε δ S).countQueries
        (metricOracle e) : ℝ) ≤
      11000 * ((k : ℝ) * (Fintype.card P : ℝ) * Real.log ((Fintype.card P : ℝ) / δ) +
        (k : ℝ) ^ 2 / ε) := by
  classical
  have hn_pos : 0 < Fintype.card P := by omega
  have hn2_r : (2 : ℝ) ≤ (Fintype.card P : ℝ) := by exact_mod_cast hn
  have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogn_ge : (1 : ℝ) / 2 ≤ Real.log (Fintype.card P : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) hn2_r)
  have hlogn_le : Real.log (Fintype.card P : ℝ) ≤ Real.log ((Fintype.card P : ℝ) / δ) :=
    Real.log_le_log (by positivity) (by
      rw [le_div_iff₀ hδ0]
      nlinarith)
  have hlognd_ge : (1 : ℝ) / 2 ≤ Real.log ((Fintype.card P : ℝ) / δ) := hlogn_ge.trans hlogn_le
  have hkn_le_log : (k : ℝ) * (Fintype.card P : ℝ) ≤
      2 * (k : ℝ) * (Fintype.card P : ℝ) * Real.log ((Fintype.card P : ℝ) / δ) := by
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith : (1 : ℝ) ≤ 2 * Real.log ((Fintype.card P : ℝ) / δ))
      (by positivity : (0 : ℝ) ≤ (k : ℝ) * (Fintype.card P : ℝ))
    linarith
  have hk2e_nn : (0 : ℝ) ≤ (k : ℝ) ^ 2 / ε := by positivity
  by_cases hbranch :
      6 * k > Fintype.card P ∨
        (k : ℝ) ^ 2 / ε > (Fintype.card P : ℝ) ^ 2 * Real.log (Fintype.card P : ℝ)
  · -- Branch 1: deterministic fallback to Algorithm 2 `(2, 2)-ApproxFairCenter`
    simp only [subquadraticApproxFairCenterProg, hbranch, ↓reduceIte]
    have h22 := countQueries_approxFairCenter22Prog_real_le hk hn α e
    have h44 : 44 * (k : ℝ) * (Fintype.card P : ℝ) * Real.log (Fintype.card P : ℝ) ≤
        44 * (k : ℝ) * (Fintype.card P : ℝ) * Real.log ((Fintype.card P : ℝ) / δ) :=
      mul_le_mul_of_nonneg_left hlogn_le (by positivity)
    rcases hbranch with h6k | hk2big
    · have hn_le_6k : (Fintype.card P : ℝ) ≤ 6 * (k : ℝ) := by
        exact_mod_cast (by omega : Fintype.card P ≤ 6 * k)
      have hn2_le : (Fintype.card P : ℝ) ^ 2 ≤ 6 * (k : ℝ) * (Fintype.card P : ℝ) := by nlinarith
      linarith
    · have hn2_le_log : (Fintype.card P : ℝ) ^ 2 ≤
          2 * ((Fintype.card P : ℝ) ^ 2 * Real.log (Fintype.card P : ℝ)) := by nlinarith
      have hkn_log_nn : 0 ≤ (k : ℝ) * (Fintype.card P : ℝ) *
          Real.log ((Fintype.card P : ℝ) / δ) := by positivity
      linarith
  · -- Branch 2: subquadratic pipeline (`6 * k ≤ n` and `k^2 / ε ≤ n^2 * log n`)
    simp only [subquadraticApproxFairCenterProg, hbranch, ↓reduceIte]
    push Not at hbranch
    obtain ⟨h6k, hk2_le⟩ := hbranch
    have hkn : k ≤ Fintype.card P := by omega
    have hn6 : 6 ≤ Fintype.card P := by omega
    have hkn_r : (k : ℝ) ≤ (Fintype.card P : ℝ) := by exact_mod_cast hkn
    have hrad_cost := countQueries_approxFairRadiiProg_real_le hk hn hδ0 hδ1 e S
    simp only [subquadraticCoreProg, FreeM.countQueries_bind]
    cases hrad_eval : (approxFairRadiiProg k δ S).eval (metricOracle e) with
    | none =>
      simp only [FreeM.countQueries_pure, add_zero]
      linarith
    | some rtilde =>
      dsimp only
      have hε2 : 0 < ε / 2 := half_pos hε
      set L := (costCandidatesProg hn_pos k (ε / 2)).eval (metricOracle e)
      set sorted := (sortByKeyProg rtilde (List.finRange (Fintype.card P))).eval (metricOracle e)
      have hcc_real := costCandidatesProg_size_and_time_real hk hε2 e
      have hL_len : (L.length : ℝ) ≤ 8 * (k : ℝ) ^ 2 + 12 * ((k : ℝ) ^ 2 / ε) := by
        have h1 := hcc_real.1
        have hdiv : (k : ℝ) ^ 2 / (ε / 2) = 2 * ((k : ℝ) ^ 2 / ε) := by ring
        linarith
      have hcc_cost : ((costCandidatesProg hn_pos k (ε / 2)).countQueries (metricOracle e) : ℝ) ≤
          15 * (k : ℝ) * (Fintype.card P : ℝ) + 12 * ((k : ℝ) ^ 2 / ε) := by
        have h1 := hcc_real.2.2 hkn
        have hdiv : (k : ℝ) ^ 2 / (ε / 2) = 2 * ((k : ℝ) ^ 2 / ε) := by ring
        linarith
      have hsorted_len : sorted.length = Fintype.card P := by
        have hp := perm_eval_sortByKeyProg e rtilde (List.finRange (Fintype.card P))
        simpa [List.length_finRange] using hp.length_eq
      have hsort_nat := countQueries_sortByKeyProg_le e rtilde (List.finRange (Fintype.card P))
      simp only [List.length_finRange] at hsort_nat
      have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have hclog_le : (Nat.clog 2 (Fintype.card P) : ℝ) ≤
          4 * Real.log ((Fintype.card P : ℝ) / δ) := by
        have hnatlog : (Nat.log 2 (Fintype.card P) : ℝ) ≤
            Real.log (Fintype.card P : ℝ) / Real.log 2 := by
          rw [le_div_iff₀ hlog2_pos]
          have hpow : ((2 ^ Nat.log 2 (Fintype.card P) : ℕ) : ℝ) ≤ (Fintype.card P : ℝ) := by
            exact_mod_cast Nat.pow_log_le_self 2 (by omega)
          simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow
        have hnatlog_le : (Nat.log 2 (Fintype.card P) : ℝ) ≤
            2 * Real.log (Fintype.card P : ℝ) := by
          have h1 : Real.log (Fintype.card P : ℝ) / Real.log 2 ≤
              Real.log (Fintype.card P : ℝ) / ((1 : ℝ) / 2) :=
            div_le_div_of_nonneg_left (by linarith) (by norm_num) half_le_log_two
          linarith
        have hcl : (Nat.clog 2 (Fintype.card P) : ℝ) ≤ (Nat.log 2 (Fintype.card P) : ℝ) + 1 := by
          exact_mod_cast
            Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) (Fintype.card P)).le
        linarith
      have hsort_cost : ((sortByKeyProg rtilde (List.finRange (Fintype.card P))).countQueries
          (metricOracle e) : ℝ) ≤
          4 * (k : ℝ) * (Fintype.card P : ℝ) * Real.log ((Fintype.card P : ℝ) / δ) := by
        have hcast : ((sortByKeyProg rtilde (List.finRange (Fintype.card P))).countQueries
            (metricOracle e) : ℝ) ≤
            (Fintype.card P : ℝ) * (Nat.clog 2 (Fintype.card P) : ℝ) := by
          exact_mod_cast hsort_nat
        have h1 := mul_le_mul_of_nonneg_left hclog_le (Nat.cast_nonneg (α := ℝ) (Fintype.card P))
        have h2 := mul_le_mul_of_nonneg_right hk1_r
          (by positivity : (0 : ℝ) ≤
            4 * (Fintype.card P : ℝ) * Real.log ((Fintype.card P : ℝ) / δ))
        linarith
      have htest_le : ∀ Δ : ℝ,
          (Option.isSome <$> fairCenterProg k α Δ rtilde sorted).countQueries (metricOracle e) ≤
            Fintype.card P * (2 * k + 2) := by
        intro Δ
        rw [FreeM.countQueries_map]
        exact (countQueries_fairCenterProg_le e k α Δ rtilde sorted).trans (by rw [hsorted_len])
      have hmed_nat := countQueries_medianSearchProg_le e
        (fun Δ => Option.isSome <$> fairCenterProg k α Δ rtilde sorted) htest_le L none
      have hfc_final_nat :
          (match (medianSearchProg
              (fun Δ => Option.isSome <$> fairCenterProg k α Δ rtilde sorted) L none).eval
                (metricOracle e) with
            | none => (pure none : FreeM (MetricOp (Fintype.card P))
                (Option (List (Fin (Fintype.card P)))))
            | some Δ => fairCenterProg k α Δ rtilde sorted).countQueries (metricOracle e) ≤
            Fintype.card P * (2 * k + 2) := by
        cases (medianSearchProg
            (fun Δ => Option.isSome <$> fairCenterProg k α Δ rtilde sorted) L none).eval
              (metricOracle e) with
        | none => simp
        | some Δ =>
          exact (countQueries_fairCenterProg_le e k α Δ rtilde sorted).trans (by rw [hsorted_len])
      have hfc_real : ((Fintype.card P * (2 * k + 2) : ℕ) : ℝ) ≤
          4 * (k : ℝ) * (Fintype.card P : ℝ) := by
        push_cast
        nlinarith
      -- Bound `(if L.length = 0 then 0 else (Nat.log 2 L.length + 1) * (n * (2 * k + 2)))`
      have hmed_log_part :
          ((if L.length = 0 then 0
            else (Nat.log 2 L.length + 1) * (Fintype.card P * (2 * k + 2)) : ℕ) : ℝ) ≤
            48 * (k : ℝ) * (Fintype.card P : ℝ) * Real.log ((Fintype.card P : ℝ) / δ) := by
        split_ifs with hL0
        · simp only [Nat.cast_zero]
          positivity
        · have hlogn_le_n : Real.log (Fintype.card P : ℝ) ≤ (Fintype.card P : ℝ) := by
            have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (Fintype.card P : ℝ))
            linarith
          have hn6_r : (6 : ℝ) ≤ (Fintype.card P : ℝ) := by exact_mod_cast hn6
          have hL_le_n5 : (L.length : ℝ) ≤ (Fintype.card P : ℝ) ^ 5 := by
            have hk2_le_n2 : (k : ℝ) ^ 2 ≤ (Fintype.card P : ℝ) ^ 2 := by nlinarith
            have h1 : (L.length : ℝ) ≤
                8 * (Fintype.card P : ℝ) ^ 2 +
                  12 * ((Fintype.card P : ℝ) ^ 2 * Real.log (Fintype.card P : ℝ)) := by
              linarith
            have h2 : (Fintype.card P : ℝ) ^ 2 * Real.log (Fintype.card P : ℝ) ≤
                (Fintype.card P : ℝ) ^ 3 := by
              have := mul_le_mul_of_nonneg_left hlogn_le_n (sq_nonneg (Fintype.card P : ℝ))
              linarith
            have h3 : (Fintype.card P : ℝ) ^ 2 ≤ (Fintype.card P : ℝ) ^ 3 := by nlinarith
            have h4 : 20 * (Fintype.card P : ℝ) ^ 3 ≤ (Fintype.card P : ℝ) ^ 5 := by
              have hn2_ge : (20 : ℝ) ≤ (Fintype.card P : ℝ) ^ 2 := by nlinarith
              have := mul_le_mul_of_nonneg_right hn2_ge
                (by positivity : (0 : ℝ) ≤ (Fintype.card P : ℝ) ^ 3)
              linarith
            linarith
          have hnatlogL : (Nat.log 2 L.length : ℝ) ≤ 10 * Real.log (Fintype.card P : ℝ) := by
            have hpow : ((2 ^ Nat.log 2 L.length : ℕ) : ℝ) ≤ (Fintype.card P : ℝ) ^ 5 :=
              (by exact_mod_cast Nat.pow_log_le_self 2 hL0 :
                ((2 ^ Nat.log 2 L.length : ℕ) : ℝ) ≤ (L.length : ℝ)).trans hL_le_n5
            have hln := Real.log_le_log (by positivity) hpow
            simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hln
            have hdiv : (Nat.log 2 L.length : ℝ) ≤
                5 * Real.log (Fintype.card P : ℝ) / Real.log 2 := by
              rw [le_div_iff₀ hlog2_pos]
              linarith
            have hdiv2 : 5 * Real.log (Fintype.card P : ℝ) / Real.log 2 ≤
                5 * Real.log (Fintype.card P : ℝ) / ((1 : ℝ) / 2) :=
              div_le_div_of_nonneg_left (by linarith) (by norm_num) half_le_log_two
            linarith
          have hstep_le : (Nat.log 2 L.length : ℝ) + 1 ≤
              12 * Real.log ((Fintype.card P : ℝ) / δ) := by
            linarith
          push_cast
          have hprod := mul_le_mul hstep_le (by exact_mod_cast hfc_real :
            (Fintype.card P : ℝ) * (2 * (k : ℝ) + 2) ≤ 4 * (k : ℝ) * (Fintype.card P : ℝ))
            (by positivity) (by positivity)
          linarith
      have hmed_cost : ((medianSearchProg
          (fun Δ => Option.isSome <$> fairCenterProg k α Δ rtilde sorted) L none).countQueries
            (metricOracle e) : ℝ) ≤
          (1248 + 48) * (k : ℝ) * (Fintype.card P : ℝ) * Real.log ((Fintype.card P : ℝ) / δ) +
            936 * ((k : ℝ) ^ 2 / ε) := by
        have hcast : ((medianSearchProg
            (fun Δ => Option.isSome <$> fairCenterProg k α Δ rtilde sorted) L none).countQueries
              (metricOracle e) : ℝ) ≤
            78 * (L.length : ℝ) +
              ((if L.length = 0 then 0
                else (Nat.log 2 L.length + 1) * (Fintype.card P * (2 * k + 2)) : ℕ) : ℝ) := by
          exact_mod_cast hmed_nat
        have hk2_le_kn : (k : ℝ) ^ 2 ≤ (k : ℝ) * (Fintype.card P : ℝ) := by
          rw [sq]
          exact mul_le_mul_of_nonneg_left hkn_r (Nat.cast_nonneg k)
        linarith only [hcast, hL_len, hmed_log_part, hk2_le_kn, hkn_le_log]
      have hfc_final_cost : ((match (medianSearchProg
            (fun Δ => Option.isSome <$> fairCenterProg k α Δ rtilde sorted) L none).eval
              (metricOracle e) with
          | none => (pure none : FreeM (MetricOp (Fintype.card P))
              (Option (List (Fin (Fintype.card P)))))
          | some Δ => fairCenterProg k α Δ rtilde sorted).countQueries (metricOracle e) : ℝ) ≤
          8 * (k : ℝ) * (Fintype.card P : ℝ) * Real.log ((Fintype.card P : ℝ) / δ) := by
        have hcast : ((match (medianSearchProg
              (fun Δ => Option.isSome <$> fairCenterProg k α Δ rtilde sorted) L none).eval
                (metricOracle e) with
            | none => (pure none : FreeM (MetricOp (Fintype.card P))
                (Option (List (Fin (Fintype.card P)))))
            | some Δ => fairCenterProg k α Δ rtilde sorted).countQueries (metricOracle e) : ℝ) ≤
            ((Fintype.card P * (2 * k + 2) : ℕ) : ℝ) := by exact_mod_cast hfc_final_nat
        linarith only [hcast, hfc_real, hkn_le_log]
      -- Assemble all five sequential query-count terms
      simp only [FreeM.countQueries_bind, Nat.cast_add]
      change ((approxFairRadiiProg k δ S).countQueries (metricOracle e) : ℝ) +
          (((costCandidatesProg hn_pos k (ε / 2)).countQueries (metricOracle e) : ℝ) +
          (((sortByKeyProg rtilde (List.finRange (Fintype.card P))).countQueries
              (metricOracle e) : ℝ) +
          (((medianSearchProg
              (fun Δ => Option.isSome <$> fairCenterProg k α Δ rtilde sorted) L none).countQueries
              (metricOracle e) : ℝ) +
          ((match (medianSearchProg
                (fun Δ => Option.isSome <$> fairCenterProg k α Δ rtilde sorted) L none).eval
                  (metricOracle e) with
            | none => (pure none : FreeM (MetricOp (Fintype.card P))
                (Option (List (Fin (Fintype.card P)))))
            | some Δ => fairCenterProg k α Δ rtilde sorted).countQueries
              (metricOracle e) : ℝ)))) ≤ _
      have hkn_log_nn : 0 ≤ (k : ℝ) * (Fintype.card P : ℝ) *
          Real.log ((Fintype.card P : ℝ) / δ) := by positivity
      linarith only [hrad_cost, hcc_cost, hsort_cost, hmed_cost, hfc_final_cost,
        hkn_le_log, hk2e_nn, hkn_log_nn]

/-- **Theorem `thm: subquadratic time`** (`main.tex:560-564`, combined correctness and running time;
also covers Result 3 at `main.tex:102-109`): given `k ≥ 1`, `n ≥ 2`, `α > 0`, `ε > 0`,
`δ ∈ (0, 1)`, injective distances from each point (`∀ p, Function.Injective (dist p)`, implied by
Section 5's distinct pairwise distances at `main.tex:310`), and a feasible `α`-fair `k`-center
instance:
1. Algorithm 6 outputs with probability at least `1 - δ` a center set `C` of size at most `k` with
   cost at most `(2 + ε) Δ*` and `(10 α, k)`-individual fairness
   (`IsBicriteriaApprox k α (2 + ε) 10`);
2. for every sample `S`, Algorithm 6 runs in at most
   `11000 * (k * n * \ln(n / \delta) + k^2 / \varepsilon)`
   (`O(k n \log(n / \delta) + k^2 / \varepsilon)`) operations. -/
theorem theorem_subquadratic_time {P : Type*} [MetricSpace P] [Fintype P] [Nonempty P]
    {k : ℕ} {α ε δ : ℝ} (hk : 0 < k) (hn : 2 ≤ Fintype.card P) (hα : 0 < α) (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hinj : ∀ p : P, Function.Injective (dist p))
    (e : Fin (Fintype.card P) ≃ P)
    (hfeas : ∃ C : Finset P, IsFeasible k α C) :
    let s := sampleSize (Fintype.card P) k δ
    1 - δ ≤ ((uniformOfFintype (Fin s → Fin (Fintype.card P))).toOuterMeasure
      {S | ∃ Lc, (subquadraticApproxFairCenterProg (Fintype.card_pos (α := P)) k α ε δ S).eval
          (metricOracle e) = some Lc ∧
        IsBicriteriaApprox k α (2 + ε) 10 (Lc.toFinset.map e.toEmbedding)}).toReal ∧
    ∀ S : Fin s → Fin (Fintype.card P),
      ((subquadraticApproxFairCenterProg (Fintype.card_pos (α := P)) k α ε δ S).countQueries
          (metricOracle e) : ℝ) ≤
        11000 * ((k : ℝ) * (Fintype.card P : ℝ) * Real.log ((Fintype.card P : ℝ) / δ) +
          (k : ℝ) ^ 2 / ε) :=
  ⟨subquadraticApproxFairCenter_prob_ge hk hα hε hδ0 hδ1 hinj e hfeas,
   fun S => countQueries_subquadraticApproxFairCenterProg_real_le hk hn hε hδ0 hδ1 α e S⟩

end SubquadraticAlgo

end Papers.arxiv_2412_04943
