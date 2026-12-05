module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fathima Zarin Faizal, Asuman Ozdaglar,
   Martin J. Wainwright, "Finite-Sample Guarantees for Learning Dynamics in Zero-Sum Polymatrix
   Games", arXiv:2407.20128, https://arxiv.org/abs/2407.20128. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_20128.Defs
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.NearPotentialGame

import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Basic Lyapunov Identities, Nash Gap Bounds, and Equilibrium Uniqueness

Formalizes the variational, convexity, and equilibrium-characterization properties of the
Lyapunov functions from Faizal, Ozdaglar, and Wainwright (`arXiv:2407.20128`, Sections 2–3 and
Appendices):

- Bridges between polymatrix game primitives (`IsNashEquilibrium`, `IsEpsNashEquilibrium`,
  `nashGap`) and `GameTheory` (`mixedPayoff`, `IsMixedNashEquilibrium`,
  `IsEpsMixedNashEquilibrium`, `nikaidoIsodaRegretOn`), plus `nashGap_nonneg` and
  `isEpsNashEquilibrium_of_nashGap_le`.
- Variational Legendre–Fenchel `logSumExp` characterization of `regBestResp` and `stratLyap`
  (`sSup_inner_add_tau_shannonEntropy`, `stratLyap_eq_sum_logSumExp`), plus `stratLyap_nonneg`.
- `harrisLyap_eq_nashGap`, `nashGap_le_stratLyap`,
  `abs_stratLyap_sub_harrisLyap_le`, and `tauRegNashEquilibrium_isEpsNashEquilibrium`.
- Proof of `\label{PropLyapKL}`: `klLyap_eq_sum_sub_entropy_add_logSumExp`,
  `altLyap_eq_tau_mul_klLyap`, strict
  convexity of `altLyap` and `klLyap` (`strictConvexOn_altLyap`, `strictConvexOn_klLyap`),
  existence via Brouwer's fixed-point theorem (`exists_isTauRegNashEquilibrium`), and uniqueness
  as the global minimizer of `klLyap` (`isMinOn_klLyap_iff_isTauRegNashEquilibrium`,
  `existsUnique_isTauRegNashEquilibrium`).

## Source correspondence

Corresponds to `PolymatrixArxiv.tex`:
- `\label{SecZS}` (lines 584–620), `\label{SecSmoothedBR}` (lines 659–720), `\label{SecLyap}`
  (`\label{eqn:nash_bound}`, line 965), and `\label{sec:lyapunov_remarks}` (`\label{PropLyapKL}`,
  lines 3588–3800).

## Formalization Notes

In `PolymatrixArxiv.tex` (Appendix `\label{AppPropLyapKL}`, display `(i)` at line 3770), the
intermediate expansion of $\mathcal{V}_{\mathrm{KL}}(\boldsymbol{\pi})$ prints an extraneous
factor of $\tau$ in front of the sum before canceling it in display `(ii)` (line 3775). The
statement of `\label{EqnEquivalence}` (`altLyap_eq_tau_mul_klLyap`) is unaffected.
-/

noncomputable section

open scoped BigOperators
open Finset GameTheory InformationTheory ProbabilityTheory Set

namespace Papers.arxiv_2407_20128

public section

private lemma finiteShannonEntropy_eq_log_card_sub_shiftedNegEntropy {X : Type*} [Fintype X]
    (p : X → ℝ) :
    finiteShannonEntropy p = Real.log (Fintype.card X) - GameTheory.shiftedNegEntropy p := by
  rw [finiteShannonEntropy_def, GameTheory.shiftedNegEntropy_apply]
  ring

/-! ### 1. Upstream GameTheory and Simplex Bridges -/

section GameTheoryBridges

/-- Simplex weight vectors on `Finset.univ` coincide with `ProbabilityTheory.IsProbDist`. -/
theorem mem_univ_isSimplexWeightOn_iff_isProbDist {X : Type*} [Fintype X] (p : X → ℝ) :
    (Finset.univ : Finset X).IsSimplexWeightOn p ↔ IsProbDist p := by
  simp only [Finset.isSimplexWeightOn_iff, isProbDist_iff, Finset.mem_univ, forall_const]

private lemma sum_pi_prod_mul_offDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ k, Fintype (A k)] {π : ∀ k, A k → ℝ} (hπ : ∀ k, IsProbDist (π k))
    {i j : ι} (hji : j ≠ i) (M : A i → A j → ℝ) :
    (∑ x : ∀ k, A k, (∏ k, π k (x k)) * M (x i) (x j)) =
      ∑ a : A i, π i a * ∑ b : A j, M a b * π j b := by
  classical
  let g (a : A i) (b : A j) (k : ι) (c : A k) : ℝ :=
    if hk : k = i then (if c = hk ▸ a then π k (hk ▸ a) else 0)
    else if hk' : k = j then (if c = hk' ▸ b then π k (hk' ▸ b) else 0) else π k c
  have hpoint (x : ∀ k, A k) :
      (∏ k, π k (x k)) * M (x i) (x j) =
        ∑ a : A i, ∑ b : A j, (∏ k, g a b k (x k)) * M a b := by
    rw [Finset.sum_eq_single (x i), Finset.sum_eq_single (x j)]
    · congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_
      by_cases hki : k = i
      · subst hki; simp [g]
      · by_cases hkj : k = j
        · subst hkj; simp [g, hki]
        · simp [g, hki, hkj]
    · intro b _ hbx
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [g, hji, Ne.symm hbx]), zero_mul]
    · intro hx; exact (hx (Finset.mem_univ (x j))).elim
    · intro a _ hax
      exact Finset.sum_eq_zero fun b _ ↦ by
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, Ne.symm hax]), zero_mul]
    · intro hx; exact (hx (Finset.mem_univ (x i))).elim
  simp_rw [hpoint]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Finset.sum_mul, ← Fintype.prod_sum]
  have hcoord (k : ι) :
      (∑ c : A k, g a b k c) = if k = i then π i a else if k = j then π j b else 1 := by
    by_cases hki : k = i
    · subst hki; simp [g]
    · by_cases hkj : k = j
      · subst hkj; simp [g, hji]
      · simp [g, hki, hkj, (hπ k).sum_eq_one]
  simp_rw [hcoord]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _
      (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
  have hrest : (∏ k ∈ (Finset.univ.erase i).erase j,
      (if k = i then π i a else if k = j then π j b else 1)) = 1 :=
    Finset.prod_eq_one fun k hk ↦ by
      simp [Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk), Finset.ne_of_mem_erase hk]
  simp only [↓reduceIte, hji, hrest, mul_one]; ring

variable {ι : Type*} {A : ι → Type*}

/-- Under zero diagonal blocks (`IsPolymatrixPayoff R`), the mixed expected payoff of
`polymatrixUtility R` equals the `σ i`-weighted average of `expectedPayoff R`. -/
theorem mixedPayoff_polymatrixUtility [Fintype ι] [∀ i, Fintype (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsPolymatrixPayoff R) (i : ι)
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) :
    GameTheory.mixedPayoff (polymatrixUtility R) i σ =
      ∑ a : A i, (σ i).weights a * expectedPayoff R (fun j ↦ (σ j).weights) i a := by
  classical
  let π : ∀ j, A j → ℝ := fun j ↦ (σ j).weights
  have hπ : ∀ j, IsProbDist (π j) := fun j ↦ isProbDist_weights (σ j)
  rw [GameTheory.mixedPayoff_def]
  simp_rw [polymatrixUtility_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  have hterm (j : ι) :
      (∑ x : ∀ k, A k, (∏ k, π k (x k)) * R ⟨i, x i⟩ ⟨j, x j⟩) =
        ∑ a : A i, π i a * ∑ b : A j, R ⟨i, a⟩ ⟨j, b⟩ * π j b := by
    by_cases hji : j = i
    · subst hji
      simp_rw [hR.diag_zero, mul_zero, zero_mul, Finset.sum_const_zero]
      simp only [mul_zero, Finset.sum_const_zero]
    · exact sum_pi_prod_mul_offDiag hπ hji fun a b ↦ R ⟨i, a⟩ ⟨j, b⟩
  trans ∑ j : ι, ∑ a : A i, π i a * ∑ b : A j, R ⟨i, a⟩ ⟨j, b⟩ * π j b
  · exact Finset.sum_congr rfl fun j _ ↦ hterm j
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.mul_sum, expectedPayoff_apply]

private lemma mixedPayoff_polymatrixUtility_update [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsPolymatrixPayoff R)
    (i : ι) (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) (τ : Convexity.StdSimplex ℝ (A i)) :
    GameTheory.mixedPayoff (polymatrixUtility R) i (Function.update σ i τ) =
      ∑ a : A i, τ.weights a * expectedPayoff R (fun j ↦ (σ j).weights) i a := by
  rw [mixedPayoff_polymatrixUtility hR]
  have hupd : (fun j ↦ (⇑(Function.update σ i τ j).weights : A j → ℝ)) =
      Function.update (fun j ↦ ⇑(σ j).weights) i ⇑τ.weights := by
    ext j a
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  simp_rw [Function.update_self, hupd, expectedPayoff_update_self hR]

private lemma forall_probDist_le_iff_stdSimplex [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsPolymatrixPayoff R)
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) (i : ι) (c : ℝ) :
    (∀ p : A i → ℝ, IsProbDist p →
        ∑ a : A i, p a * expectedPayoff R (fun j ↦ (σ j).weights) i a ≤ c) ↔
      ∀ τ : Convexity.StdSimplex ℝ (A i),
        GameTheory.mixedPayoff (polymatrixUtility R) i (Function.update σ i τ) ≤ c := by
  refine ⟨fun h τ ↦ ?_, fun h p hp ↦ ?_⟩
  · rw [mixedPayoff_polymatrixUtility_update hR]; exact h τ.weights (isProbDist_weights τ)
  · obtain ⟨τ, hτ⟩ := isProbDist_iff_mem_stdSimplex.mp hp
    have hle := h τ; rw [mixedPayoff_polymatrixUtility_update hR] at hle; simpa [hτ] using hle

/-- Polymatrix Nash equilibrium coincides with `GameTheory.IsMixedNashEquilibrium` on
`polymatrixUtility R`. -/
theorem isNashEquilibrium_iff_isMixedNashEquilibrium [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsPolymatrixPayoff R)
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) :
    IsNashEquilibrium R (fun j ↦ (σ j).weights) ↔
      GameTheory.IsMixedNashEquilibrium (polymatrixUtility R) σ := by
  rw [isNashEquilibrium_iff, GameTheory.isMixedNashEquilibrium_iff]
  simp only [fun j ↦ isProbDist_weights (σ j), implies_true, true_and]
  refine forall_congr' fun i ↦ ?_
  rw [mixedPayoff_polymatrixUtility hR]
  exact forall_probDist_le_iff_stdSimplex hR σ i _

/-- Approximate polymatrix $\varepsilon$-Nash equilibrium coincides with
`GameTheory.IsEpsMixedNashEquilibrium` on `polymatrixUtility R`. -/
theorem isEpsNashEquilibrium_iff_isEpsMixedNashEquilibrium [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsPolymatrixPayoff R)
    (ε : ℝ) (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) :
    IsEpsNashEquilibrium R ε (fun j ↦ (σ j).weights) ↔
      GameTheory.IsEpsMixedNashEquilibrium (polymatrixUtility R) ε σ := by
  rw [isEpsNashEquilibrium_iff, GameTheory.isEpsMixedNashEquilibrium_iff]
  simp only [fun j ↦ isProbDist_weights (σ j), implies_true, true_and]
  refine forall_congr' fun i ↦ ?_
  rw [mixedPayoff_polymatrixUtility hR]
  exact forall_probDist_le_iff_stdSimplex hR σ i _

/-- The polymatrix Nash gap equals the Nikaido–Isoda regret of `polymatrixUtility R` on the
unconstrained product of standard simplices. -/
theorem nashGap_eq_nikaidoIsodaRegretOn [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsPolymatrixPayoff R)
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) :
    nashGap R (fun j ↦ (σ j).weights) =
      GameTheory.nikaidoIsodaRegretOn (fun _ ↦ Set.univ)
        (GameTheory.mixedPayoff (polymatrixUtility R)) σ := by
  have hS : ∀ i : ι, (Set.univ : Set (Convexity.StdSimplex ℝ (A i))).Nonempty :=
    fun i ↦ ⟨σ i, Set.mem_univ _⟩
  have hbdd : ∀ i : ι,
      BddAbove ((fun τ : Convexity.StdSimplex ℝ (A i) ↦
        GameTheory.mixedPayoff (polymatrixUtility R) i (Function.update σ i τ)) '' Set.univ) := by
    intro i
    have hcont : Continuous (fun τ : Convexity.StdSimplex ℝ (A i) ↦
        GameTheory.mixedPayoff (polymatrixUtility R) i (Function.update σ i τ)) := by
      refine (GameTheory.continuous_mixedPayoff (polymatrixUtility R) i).comp
        (continuous_pi fun j ↦ ?_)
      by_cases hji : j = i
      · subst hji; simpa using continuous_id'
      · simp [hji, continuous_const]
    exact (isCompact_univ.image hcont).bddAbove
  rw [GameTheory.nikaidoIsodaRegretOn_eq_sum_playerRegretOn_of_bddAbove hS hbdd, nashGap_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [GameTheory.playerRegretOn_def]
  congr 1; ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨τ, hτ⟩ := isProbDist_iff_mem_stdSimplex.mp hp
    refine ⟨τ, ?_⟩
    rw [mixedPayoff_polymatrixUtility_update hR, mixedPayoff_polymatrixUtility hR,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [← hτ]; ring
  · rintro ⟨τ, rfl⟩
    refine ⟨τ.weights, isProbDist_weights τ, ?_⟩
    rw [mixedPayoff_polymatrixUtility_update hR, mixedPayoff_polymatrixUtility hR,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring

private lemma bddAbove_inner_sub_image {X : Type*} [Fintype X] (q : X → ℝ) (c : ℝ) :
    BddAbove ((fun p : X → ℝ ↦ (∑ a, p a * q a) - c) '' {p | IsProbDist p}) := by
  refine ⟨(∑ a : X, |q a|) - c, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  refine sub_le_sub_right (Finset.sum_le_sum fun a _ ↦ ?_) c
  calc
    p a * q a ≤ p a * |q a| := mul_le_mul_of_nonneg_left (le_abs_self _) (hp.nonneg a)
    _ ≤ 1 * |q a| := mul_le_mul_of_nonneg_right (hp.le_one a) (abs_nonneg _)
    _ = |q a| := one_mul _

private lemma bddAbove_nashGap_term {X : Type*} [Fintype X] (π₀ q : X → ℝ) :
    BddAbove ((fun p : X → ℝ ↦ ∑ a : X, (p a - π₀ a) * q a) '' {p | IsProbDist p}) := by
  have heq : (fun p : X → ℝ ↦ ∑ a : X, (p a - π₀ a) * q a) =
      (fun p : X → ℝ ↦ (∑ a : X, p a * q a) - ∑ a : X, π₀ a * q a) := by
    ext p; simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [heq]
  exact bddAbove_inner_sub_image q _

private lemma nashGap_term_nonneg {X : Type*} [Fintype X] {π₀ : X → ℝ} (hπ₀ : IsProbDist π₀)
    (q : X → ℝ) :
    0 ≤ sSup ((fun p : X → ℝ ↦ ∑ a : X, (p a - π₀ a) * q a) '' {p | IsProbDist p}) := by
  exact le_csSup (bddAbove_nashGap_term π₀ q) ⟨π₀, hπ₀, by simp⟩

/-- Nonnegativity of `nashGap` at every valid joint strategy profile. -/
theorem nashGap_nonneg [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) {π : ∀ i, A i → ℝ} (hπ : ∀ i, IsProbDist (π i)) :
    0 ≤ nashGap R π := by
  rw [nashGap_def]
  exact Finset.sum_nonneg fun i _ ↦ nashGap_term_nonneg (hπ i) (expectedPayoff R π i)

/-- Any strategy profile with `nashGap R π ≤ ε` is an $\varepsilon$-Nash equilibrium
(`PolymatrixArxiv.tex`, Section `\label{SecZS}`). -/
theorem isEpsNashEquilibrium_of_nashGap_le [Fintype ι] [∀ i, Fintype (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} {π : ∀ i, A i → ℝ} (hπ : ∀ i, IsProbDist (π i))
    {ε : ℝ} (hgap : nashGap R π ≤ ε) :
    IsEpsNashEquilibrium R ε π := by
  refine (isEpsNashEquilibrium_iff R ε π).mpr ⟨hπ, fun i p hp ↦ ?_⟩
  have hsingle_le :
      sSup ((fun p' : A i → ℝ ↦
        ∑ a : A i, (p' a - π i a) * expectedPayoff R π i a) '' {p' | IsProbDist p'}) ≤
        nashGap R π := by
    rw [nashGap_def]
    exact Finset.single_le_sum (fun j _ ↦ nashGap_term_nonneg (hπ j) (expectedPayoff R π j))
      (Finset.mem_univ i)
  have hdev_le : ∑ a : A i, (p a - π i a) * expectedPayoff R π i a ≤ ε :=
    (le_csSup (bddAbove_nashGap_term (π i) (expectedPayoff R π i)) ⟨p, hp, rfl⟩).trans
      (hsingle_le.trans hgap)
  simp_rw [sub_mul, Finset.sum_sub_distrib] at hdev_le
  linarith

end GameTheoryBridges

/-! ### 2. Variational `logSumExp` Characterizations -/

section VariationalLogSumExp

/-- `regBestResp τ q` coincides with `Finset.univ.softmax (fun a ↦ τ⁻¹ * q a)`. -/
theorem regBestResp_eq_softmax {X : Type*} [Fintype X] (τ : ℝ) (q : X → ℝ) :
    regBestResp τ q = Finset.univ.softmax (fun a ↦ τ⁻¹ * q a) := by
  ext a
  rw [regBestResp_apply, Finset.softmax_apply]

/-- `InformationTheory.logPartition β q` equals `Finset.univ.logSumExp (fun a ↦ β * q a)`. -/
theorem logPartition_eq_logSumExp {X : Type*} [Fintype X] (β : ℝ) (q : X → ℝ) :
    InformationTheory.logPartition β q = Finset.univ.logSumExp (fun a ↦ β * q a) := by
  rw [InformationTheory.logPartition_def, InformationTheory.partitionFun_def,
    Finset.logSumExp_def]

private lemma inner_add_tau_shannonEntropy_eq_mul {X : Type*} [Fintype X]
    {τ : ℝ} (hτ : τ ≠ 0) (q p : X → ℝ) :
    (∑ a : X, p a * q a) + τ * finiteShannonEntropy p =
      τ * (∑ a : X, p a * (τ⁻¹ * q a) - ∑ a : X, p a * Real.log (p a)) := by
  rw [finiteShannonEntropy_def]
  have hq : ∑ a : X, p a * q a = τ * ∑ a : X, p a * (τ⁻¹ * q a) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by field_simp
  rw [hq]; ring

/-- Optimality characterization of `regBestResp`: for `τ > 0` and any probability distribution
`p`, the regularized objective achieves `τ * logSumExp (τ⁻¹ * q)` iff `p = regBestResp τ q`. -/
theorem inner_add_tau_shannonEntropy_eq_iff {X : Type*} [Fintype X] {τ : ℝ} (hτ : 0 < τ)
    (q : X → ℝ) {p : X → ℝ} (hp : IsProbDist p) :
    (∑ a : X, p a * q a) + τ * finiteShannonEntropy p =
      τ * Finset.univ.logSumExp (fun a ↦ τ⁻¹ * q a) ↔ p = regBestResp τ q := by
  rw [inner_add_tau_shannonEntropy_eq_mul hτ.ne', mul_eq_mul_left_iff, or_iff_left hτ.ne']
  have hsw := (mem_univ_isSimplexWeightOn_iff_isProbDist p).mpr hp
  rw [Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff hsw (fun a ↦ τ⁻¹ * q a),
    regBestResp_eq_softmax]
  simp [funext_iff]

/-- The $\tau$-regularized best response achieves the regularized variational maximum. -/
theorem inner_add_tau_shannonEntropy_regBestResp {X : Type*} [Fintype X] [Nonempty X]
    {τ : ℝ} (hτ : 0 < τ) (q : X → ℝ) :
    (∑ a : X, regBestResp τ q a * q a) + τ * finiteShannonEntropy (regBestResp τ q) =
      τ * Finset.univ.logSumExp (fun a ↦ τ⁻¹ * q a) := by
  exact (inner_add_tau_shannonEntropy_eq_iff hτ q (isProbDist_regBestResp τ q)).mpr rfl

/-- Variational `IsGreatest` characterization of `τ * logSumExp (τ⁻¹ * q)` over the simplex. -/
theorem isGreatest_inner_add_tau_shannonEntropy {X : Type*} [Fintype X] [Nonempty X]
    {τ : ℝ} (hτ : 0 < τ) (q : X → ℝ) :
    IsGreatest
      ((fun p : X → ℝ ↦ (∑ a, p a * q a) + τ * finiteShannonEntropy p) '' {p | IsProbDist p})
      (τ * Finset.univ.logSumExp (fun a ↦ τ⁻¹ * q a)) := by
  refine ⟨⟨regBestResp τ q, isProbDist_regBestResp τ q,
    inner_add_tau_shannonEntropy_regBestResp hτ q⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  dsimp only
  rw [inner_add_tau_shannonEntropy_eq_mul hτ.ne']
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_mul_sub_sum_mul_log_le_logSumExp
      ((mem_univ_isSimplexWeightOn_iff_isProbDist p).mpr hp) _) hτ.le

/-- Supremum formula for the entropy-regularized linear optimization over the simplex. -/
theorem sSup_inner_add_tau_shannonEntropy {X : Type*} [Fintype X] [Nonempty X]
    {τ : ℝ} (hτ : 0 < τ) (q : X → ℝ) :
    sSup ((fun p : X → ℝ ↦ (∑ a, p a * q a) + τ * finiteShannonEntropy p) '' {p | IsProbDist p}) =
      τ * Finset.univ.logSumExp (fun a ↦ τ⁻¹ * q a) := by
  exact (isGreatest_inner_add_tau_shannonEntropy hτ q).csSup_eq

/-- Log-partition form of `sSup_inner_add_tau_shannonEntropy`. -/
theorem sSup_inner_add_tau_shannonEntropy_eq_logPartition {X : Type*} [Fintype X] [Nonempty X]
    {τ : ℝ} (hτ : 0 < τ) (q : X → ℝ) :
    sSup ((fun p : X → ℝ ↦ (∑ a, p a * q a) + τ * finiteShannonEntropy p) '' {p | IsProbDist p}) =
      τ * InformationTheory.logPartition τ⁻¹ q := by
  rw [sSup_inner_add_tau_shannonEntropy hτ q, logPartition_eq_logSumExp]

/-- Closed-form `logSumExp` formula for `stratLyap` when `0 < τ`. -/
theorem stratLyap_eq_sum_logSumExp {ι : Type*} {A : ι → Type*} [Fintype ι] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) {τ : ℝ} (hτ : 0 < τ)
    (π : ∀ i, A i → ℝ) :
    stratLyap R τ π =
      ∑ i : ι, τ * Finset.univ.logSumExp (fun a : A i ↦ τ⁻¹ * expectedPayoff R π i a) := by
  rw [stratLyap_def]
  exact Finset.sum_congr rfl fun i _ ↦
    sSup_inner_add_tau_shannonEntropy hτ (expectedPayoff R π i)

private lemma bddAbove_inner_add_tau_shannonEntropy {X : Type*} [Fintype X]
    (τ : ℝ) (q : X → ℝ) :
    BddAbove
      ((fun p : X → ℝ ↦ (∑ a, p a * q a) + τ * finiteShannonEntropy p) '' {p | IsProbDist p}) := by
  by_cases hne : Nonempty X
  · refine ⟨(∑ a : X, |q a|) + |τ| * Real.log (Fintype.card X), ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have hinner : ∑ a : X, p a * q a ≤ ∑ a : X, |q a| := Finset.sum_le_sum fun a _ ↦
      (mul_le_mul_of_nonneg_left (le_abs_self _) (hp.nonneg a)).trans
        (by simpa using mul_le_mul_of_nonneg_right (hp.le_one a) (abs_nonneg (q a)))
    have hent : τ * finiteShannonEntropy p ≤ |τ| * Real.log (Fintype.card X) :=
      (mul_le_mul_of_nonneg_right (le_abs_self τ) (finiteShannonEntropy_nonneg hp)).trans
        (mul_le_mul_of_nonneg_left (finiteShannonEntropy_le_log_card hp) (abs_nonneg τ))
    exact add_le_add hinner hent
  · have hempty : {p : X → ℝ | IsProbDist p} = ∅ := Set.eq_empty_of_forall_notMem fun p hp ↦
      hne hp.nonempty
    rw [hempty, Set.image_empty]
    exact bddAbove_empty

/-- Every joint probability profile `p` lower-bounds `stratLyap R τ π`. -/
theorem sum_mul_expectedPayoff_add_tau_shannonEntropy_le_stratLyap {ι : Type*} {A : ι → Type*}
    [Fintype ι] [∀ i, Fintype (A i)] (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ)
    (π : ∀ i, A i → ℝ) {p : ∀ i, A i → ℝ} (hp : ∀ i, IsProbDist (p i)) :
    ∑ i : ι, ((∑ a : A i, p i a * expectedPayoff R π i a) + τ * finiteShannonEntropy (p i)) ≤
      stratLyap R τ π := by
  rw [stratLyap_def]
  exact Finset.sum_le_sum fun i _ ↦
    le_csSup (bddAbove_inner_add_tau_shannonEntropy τ (expectedPayoff R π i)) ⟨p i, hp i, rfl⟩

/-- Nonnegativity of `stratLyap R τ π` in any zero-sum polymatrix game (`0 ≤ τ`). -/
theorem stratLyap_nonneg {ι : Type*} {A : ι → Type*} [Fintype ι] [∀ i, Fintype (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R)
    {τ : ℝ} (hτ : 0 ≤ τ) {π : ∀ i, A i → ℝ} (hπ : ∀ i, IsProbDist (π i)) :
    0 ≤ stratLyap R τ π := by
  have hle := sum_mul_expectedPayoff_add_tau_shannonEntropy_le_stratLyap R τ π hπ
  have hent_nonneg : 0 ≤ ∑ i : ι, τ * finiteShannonEntropy (π i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg hτ (finiteShannonEntropy_nonneg (hπ i))
  rw [Finset.sum_add_distrib, hR.sum_payoff_eq_zero hπ, zero_add] at hle
  exact hent_nonneg.trans hle

end VariationalLogSumExp

/-! ### 3. Nash Gap and Harris Bounds -/

section NashGapAndHarrisBounds

variable {ι : Type*} {A : ι → Type*}

private lemma sSup_image_sub_const {α : Type*} {S : Set α} (hS : S.Nonempty) (f : α → ℝ)
    (c : ℝ) (hbdd : BddAbove (f '' S)) :
    sSup ((fun p ↦ f p - c) '' S) = sSup (f '' S) - c := by
  have hne : ((fun p ↦ f p - c) '' S).Nonempty := hS.image _
  have hbdd_sub : BddAbove ((fun p ↦ f p - c) '' S) := by
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨M - c, fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ sub_le_sub_right (hM ⟨p, hp, rfl⟩) c⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le hne fun _ ⟨p, hp, hpeq⟩ ↦ ?_
    exact hpeq ▸ sub_le_sub_right (le_csSup hbdd ⟨p, hp, rfl⟩) c
  · rw [sub_le_iff_le_add]
    refine csSup_le (hS.image f) ?_
    rintro _ ⟨p, hp, rfl⟩
    linarith [le_csSup hbdd_sub ⟨p, hp, rfl⟩]

/-- General decomposition relating `nashGap R π` to `harrisLyap R π` and the total expected
payoff. -/
theorem nashGap_eq_harrisLyap_sub [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) {π : ∀ i, A i → ℝ} (hπ : ∀ i, IsProbDist (π i)) :
    nashGap R π =
      harrisLyap R π - ∑ i : ι, ∑ a : A i, π i a * expectedPayoff R π i a := by
  rw [nashGap_def, harrisLyap_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq : (fun p : A i → ℝ ↦ ∑ a : A i, (p a - π i a) * expectedPayoff R π i a) =
      (fun p : A i → ℝ ↦ (∑ a : A i, p a * expectedPayoff R π i a) -
        ∑ a : A i, π i a * expectedPayoff R π i a) := by
    ext p; simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [heq]
  have hbdd : BddAbove ((fun p : A i → ℝ ↦
      ∑ a : A i, p a * expectedPayoff R π i a) '' {p | IsProbDist p}) := by
    simpa using bddAbove_inner_sub_image (expectedPayoff R π i) 0
  exact sSup_image_sub_const ⟨π i, hπ i⟩ _ _ hbdd

/-- In a zero-sum polymatrix game, the Harris Lyapunov function equals the Nash gap. -/
theorem harrisLyap_eq_nashGap [Fintype ι] [∀ i, Fintype (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R)
    {π : ∀ i, A i → ℝ} (hπ : ∀ i, IsProbDist (π i)) :
    harrisLyap R π = nashGap R π := by
  rw [nashGap_eq_harrisLyap_sub R hπ, hR.sum_payoff_eq_zero hπ, sub_zero]

/-- Symmetric form of `harrisLyap_eq_nashGap`. -/
theorem nashGap_eq_harrisLyap [Fintype ι] [∀ i, Fintype (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R)
    {π : ∀ i, A i → ℝ} (hπ : ∀ i, IsProbDist (π i)) :
    nashGap R π = harrisLyap R π := by
  exact (harrisLyap_eq_nashGap hR hπ).symm

/-- For `0 ≤ τ`, `harrisLyap R π ≤ stratLyap R τ π`. -/
theorem harrisLyap_le_stratLyap [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (π : ∀ i, A i → ℝ) :
    harrisLyap R π ≤ stratLyap R τ π := by
  rw [harrisLyap_def, stratLyap_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hne : {p : A i → ℝ | IsProbDist p}.Nonempty
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    have hle : ∑ a : A i, p a * expectedPayoff R π i a ≤
        (∑ a : A i, p a * expectedPayoff R π i a) + τ * finiteShannonEntropy p :=
      le_add_of_nonneg_right (mul_nonneg hτ (finiteShannonEntropy_nonneg hp))
    exact hle.trans (le_csSup (bddAbove_inner_add_tau_shannonEntropy τ _) ⟨p, hp, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Set.image_empty, Set.image_empty]

/-- Fundamental Nash-gap Lyapunov bound: in any zero-sum polymatrix
game with `0 ≤ τ`, `nashGap R π ≤ stratLyap R τ π`. -/
theorem nashGap_le_stratLyap [Fintype ι] [∀ i, Fintype (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R)
    {τ : ℝ} (hτ : 0 ≤ τ) {π : ∀ i, A i → ℝ} (hπ : ∀ i, IsProbDist (π i)) :
    nashGap R π ≤ stratLyap R τ π := by
  rw [nashGap_eq_harrisLyap hR hπ]
  exact harrisLyap_le_stratLyap R hτ π

/-- Uniform approximation bound between `stratLyap` and `harrisLyap` (`PolymatrixArxiv.tex`,
Section `\label{sec:lyapunov_remarks}`, item (b), line 3657). -/
theorem abs_stratLyap_sub_harrisLyap_le [Fintype ι] [Nonempty ι] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (π : ∀ i, A i → ℝ) :
    |stratLyap R τ π - harrisLyap R π| ≤
      (Fintype.card ι : ℝ) * τ * Real.log (maxActions A) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (harrisLyap_le_stratLyap R hτ π))]
  rw [stratLyap_def, harrisLyap_def, ← Finset.sum_sub_distrib]
  have hterm (i : ι) :
      sSup ((fun p : A i → ℝ ↦
        (∑ a : A i, p a * expectedPayoff R π i a) + τ * finiteShannonEntropy p) ''
          {p | IsProbDist p}) -
      sSup ((fun p : A i → ℝ ↦
        ∑ a : A i, p a * expectedPayoff R π i a) '' {p | IsProbDist p}) ≤
        τ * Real.log (maxActions A) := by
    have hne : {p : A i → ℝ | IsProbDist p}.Nonempty :=
      ⟨uniformProfile (A := A) i, isProbDist_uniformProfile i⟩
    have hbdd_h : BddAbove ((fun p : A i → ℝ ↦
        ∑ a : A i, p a * expectedPayoff R π i a) '' {p | IsProbDist p}) := by
      simpa using bddAbove_inner_sub_image (expectedPayoff R π i) 0
    rw [sub_le_iff_le_add]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    have hlog := Real.log_le_log (Nat.cast_pos.mpr (Fintype.card_pos (α := A i)))
      (Nat.cast_le.mpr (card_le_maxActions i))
    have hent := mul_le_mul_of_nonneg_left ((finiteShannonEntropy_le_log_card hp).trans hlog) hτ
    have hlin := le_csSup hbdd_h ⟨p, hp, rfl⟩
    linarith
  calc
    ∑ i : ι, _ ≤ ∑ _i : ι, τ * Real.log (maxActions A) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (Fintype.card ι : ℝ) * τ * Real.log (maxActions A) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- For a zero-sum polymatrix game, `stratLyap` at any $\tau$-regularized Nash equilibrium
equals $\tau \sum_i H(\pi^i)$. -/
theorem stratLyap_of_isTauRegNashEquilibrium [Fintype ι] [∀ i, Fintype (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R)
    {τ : ℝ} (hτ : 0 < τ) {π : ∀ i, A i → ℝ} (hπ : IsTauRegNashEquilibrium R τ π) :
    stratLyap R τ π = τ * ∑ i : ι, finiteShannonEntropy (π i) := by
  have hprob := ((isTauRegNashEquilibrium_iff R τ π).mp hπ).1
  have hbr := ((isTauRegNashEquilibrium_iff R τ π).mp hπ).2
  have hne : ∀ i, Nonempty (A i) := fun i ↦ (hprob i).nonempty
  rw [stratLyap_eq_sum_logSumExp R hτ π]
  have hterm (i : ι) :
      τ * Finset.univ.logSumExp (fun a : A i ↦ τ⁻¹ * expectedPayoff R π i a) =
        (∑ a : A i, π i a * expectedPayoff R π i a) + τ * finiteShannonEntropy (π i) :=
    ((inner_add_tau_shannonEntropy_eq_iff hτ (expectedPayoff R π i) (hprob i)).mpr (hbr i)).symm
  simp_rw [hterm, Finset.sum_add_distrib, hR.sum_payoff_eq_zero hprob, zero_add, ← Finset.mul_sum]

/-- Any $\tau$-regularized Nash equilibrium has Nash gap bounded by
`N * τ * Real.log (maxActions A)` (`PolymatrixArxiv.tex`, lines 716–719). -/
theorem tauRegNashEquilibrium_nashGap_le [Fintype ι] [Nonempty ι] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) {τ ε : ℝ} (hτ : 0 < τ)
    {π : ∀ i, A i → ℝ} (hπ : IsTauRegNashEquilibrium R τ π)
    (hε : (Fintype.card ι : ℝ) * τ * Real.log (maxActions A) ≤ ε) :
    nashGap R π ≤ ε := by
  have hprob := ((isTauRegNashEquilibrium_iff R τ π).mp hπ).1
  have hbr := ((isTauRegNashEquilibrium_iff R τ π).mp hπ).2
  have hbound : nashGap R π ≤ (Fintype.card ι : ℝ) * τ * Real.log (maxActions A) := by
    rw [nashGap_def]
    have hterm (i : ι) :
        sSup ((fun p : A i → ℝ ↦
          ∑ a : A i, (p a - π i a) * expectedPayoff R π i a) '' {p | IsProbDist p}) ≤
          τ * Real.log (maxActions A) := by
      refine csSup_le (Set.Nonempty.image _ ⟨π i, hprob i⟩) ?_
      rintro _ ⟨p, hp, rfl⟩
      have hmax :=
        (isGreatest_inner_add_tau_shannonEntropy hτ (expectedPayoff R π i)).2 ⟨p, hp, rfl⟩
      have heq :=
        (inner_add_tau_shannonEntropy_eq_iff hτ (expectedPayoff R π i) (hprob i)).mpr (hbr i)
      have hlog := Real.log_le_log (Nat.cast_pos.mpr (Fintype.card_pos (α := A i)))
        (Nat.cast_le.mpr (card_le_maxActions i))
      have h1 : 0 ≤ τ * finiteShannonEntropy p := mul_nonneg hτ.le (finiteShannonEntropy_nonneg hp)
      have h2 := mul_le_mul_of_nonneg_left
        ((finiteShannonEntropy_le_log_card (hprob i)).trans hlog) hτ.le
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      linarith
    calc
      ∑ i : ι, _ ≤ ∑ _i : ι, τ * Real.log (maxActions A) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (Fintype.card ι : ℝ) * τ * Real.log (maxActions A) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  exact hbound.trans hε

/-- Any $\tau$-regularized Nash equilibrium with
`(Fintype.card ι : ℝ) * τ * Real.log (maxActions A) ≤ ε` is an $\varepsilon$-Nash equilibrium
(`PolymatrixArxiv.tex`, lines 716–719). -/
theorem tauRegNashEquilibrium_isEpsNashEquilibrium [Fintype ι] [Nonempty ι] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) {τ ε : ℝ} (hτ : 0 < τ)
    {π : ∀ i, A i → ℝ} (hπ : IsTauRegNashEquilibrium R τ π)
    (hε : (Fintype.card ι : ℝ) * τ * Real.log (maxActions A) ≤ ε) :
    IsEpsNashEquilibrium R ε π := by
  exact isEpsNashEquilibrium_of_nashGap_le ((isTauRegNashEquilibrium_iff R τ π).mp hπ).1
    (tauRegNashEquilibrium_nashGap_le R hτ hπ hε)

end NashGapAndHarrisBounds

/-! ### 4. KL Equivalence, Strict Convexity, Existence, and Uniqueness (`PropLyapKL`) -/

section PropLyapKL

variable {ι : Type*} {A : ι → Type*}

/-- Auxiliary KL identity: in a zero-sum polymatrix game,
$\mathcal{V}_{\mathrm{KL}}(\boldsymbol{\pi}) =
\sum_i (-H(\pi^i) + \mathrm{logSumExp}(\tau^{-1} q^i(\pi)))$. -/
theorem klLyap_eq_sum_sub_entropy_add_logSumExp [Fintype ι] [∀ i, Fintype (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R)
    {τ : ℝ} (_hτ : 0 < τ) {π : ∀ i, A i → ℝ} (hπ : ∀ i, IsProbDist (π i)) :
    klLyap R τ π = ∑ i : ι,
      (-finiteShannonEntropy (π i) +
        Finset.univ.logSumExp (fun a : A i ↦ τ⁻¹ * expectedPayoff R π i a)) := by
  have hne : ∀ i, Nonempty (A i) := fun i ↦ (hπ i).nonempty
  rw [klLyap_def]
  have hterm (i : ι) :
      InformationTheory.discreteKLDiv (π i) (regBestResp τ (expectedPayoff R π i)) =
        -finiteShannonEntropy (π i) +
          Finset.univ.logSumExp (fun a : A i ↦ τ⁻¹ * expectedPayoff R π i a) -
          τ⁻¹ * ∑ a : A i, π i a * expectedPayoff R π i a := by
    rw [InformationTheory.discreteKLDiv_eq_sum]
    have hlog_div (a : A i) :
        π i a * Real.log (π i a / regBestResp τ (expectedPayoff R π i) a) =
          π i a * Real.log (π i a) -
            π i a * Real.log (regBestResp τ (expectedPayoff R π i) a) := by
      by_cases ha : π i a = 0
      · simp [ha]
      · rw [Real.log_div ha (regBestResp_pos τ (expectedPayoff R π i) a).ne', mul_sub]
    have hlog_br (a : A i) :
        Real.log (regBestResp τ (expectedPayoff R π i) a) =
          τ⁻¹ * expectedPayoff R π i a -
            Finset.univ.logSumExp (fun a' : A i ↦ τ⁻¹ * expectedPayoff R π i a') := by
      rw [regBestResp_eq_softmax, Finset.log_softmax Finset.univ_nonempty]
    simp_rw [hlog_div, hlog_br, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      (hπ i).sum_eq_one, one_mul, finiteShannonEntropy_def, neg_neg]
    have hq : ∑ a : A i, π i a * (τ⁻¹ * expectedPayoff R π i a) =
        τ⁻¹ * ∑ a : A i, π i a * expectedPayoff R π i a := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hq]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hR.sum_payoff_eq_zero hπ, mul_zero,
    sub_zero]

/-- Equivalence of Lyapunov functions: in a zero-sum polymatrix game,
`altLyap R τ π = τ * klLyap R τ π`. (Note that `PolymatrixArxiv.tex` display `(i)` at line 3770
prints an extra factor of `τ` in front of the intermediate sum before canceling it at line 3775;
the theorem statement itself is exact.) -/
theorem altLyap_eq_tau_mul_klLyap [Fintype ι] [∀ i, Fintype (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R)
    {τ : ℝ} (hτ : 0 < τ) {π : ∀ i, A i → ℝ} (hπ : ∀ i, IsProbDist (π i)) :
    altLyap R τ π = τ * klLyap R τ π := by
  have hne : ∀ i, Nonempty (A i) := fun i ↦ (hπ i).nonempty
  rw [altLyap_eq_stratLyap_sub, stratLyap_eq_sum_logSumExp R hτ π,
    klLyap_eq_sum_sub_entropy_add_logSumExp hR hτ hπ, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma discreteKLDiv_regBestResp_nonneg {X : Type*} [Fintype X] {p : X → ℝ}
    (hp : IsProbDist p) (τ : ℝ) (q : X → ℝ) :
    0 ≤ InformationTheory.discreteKLDiv p (regBestResp τ q) := by
  have : Nonempty X := hp.nonempty
  have hbr := isProbDist_regBestResp τ q
  exact InformationTheory.discreteKLDiv_nonneg hp.nonneg hbr.nonneg hp.sum_eq_one hbr.sum_eq_one
    fun a ha ↦ absurd ha (regBestResp_pos τ q a).ne'

/-- Nonnegativity of `klLyap R τ π` on the joint probability simplex. -/
theorem klLyap_nonneg [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ) {π : ∀ i, A i → ℝ}
    (hπ : ∀ i, IsProbDist (π i)) :
    0 ≤ klLyap R τ π := by
  rw [klLyap_def]
  exact Finset.sum_nonneg fun i _ ↦ discreteKLDiv_regBestResp_nonneg (hπ i) τ _

private lemma discreteKLDiv_eq_zero_iff_of_pos {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hq_pos : ∀ x, 0 < q x) :
    InformationTheory.discreteKLDiv p q = 0 ↔ p = q := by
  refine ⟨fun h0 ↦ funext fun x ↦ ?_, fun h ↦ h ▸ InformationTheory.discreteKLDiv_self p⟩
  have hterm_nn : ∀ y, 0 ≤ p y * Real.log (p y / q y) - (p y - q y) := fun y ↦ by
    by_cases hy : p y = 0
    · simp [hy, (hq_pos y).le]
    · have hp_pos : 0 < p y := lt_of_le_of_ne (hp.nonneg y) (Ne.symm hy)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hq_pos y) hp_pos)
      rw [show Real.log (q y / p y) = -Real.log (p y / q y) by
        rw [← inv_div, Real.log_inv]] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      have hsimp : p y * (q y / p y - 1) = q y - p y := by field_simp [hp_pos.ne']
      linarith
  have hsum : ∑ y, (p y * Real.log (p y / q y) - (p y - q y)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← InformationTheory.discreteKLDiv_eq_sum,
      h0, hp.sum_eq_one, hq.sum_eq_one, sub_self, sub_zero]
  have hx0 : p x * Real.log (p x / q x) - (p x - q x) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hterm_nn y).mp hsum x (Finset.mem_univ x)
  by_cases hpx : p x = 0
  · rw [hpx, zero_mul, zero_sub, zero_sub, neg_eq_zero] at hx0
    linarith [hq_pos x]
  · have hp_pos : 0 < p x := lt_of_le_of_ne (hp.nonneg x) (Ne.symm hpx)
    by_contra hne
    have hdiv_ne : q x / p x ≠ 1 := by
      intro hdiv
      exact hne ((div_eq_one_iff_eq hp_pos.ne').mp hdiv).symm
    have hlt := Real.log_lt_sub_one_of_pos (div_pos (hq_pos x) hp_pos) hdiv_ne
    rw [show Real.log (q x / p x) = -Real.log (p x / q x) by rw [← inv_div, Real.log_inv]] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt hp_pos
    have hsimp : p x * (q x / p x - 1) = q x - p x := by field_simp [hp_pos.ne']
    linarith

/-- On the joint probability simplex, `klLyap R τ π = 0` iff `π` is a $\tau$-regularized Nash
equilibrium. -/
theorem klLyap_eq_zero_iff_isTauRegNashEquilibrium [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ) {π : ∀ i, A i → ℝ}
    (hπ : ∀ i, IsProbDist (π i)) :
    klLyap R τ π = 0 ↔ IsTauRegNashEquilibrium R τ π := by
  have hne : ∀ i, Nonempty (A i) := fun i ↦ (hπ i).nonempty
  rw [klLyap_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      discreteKLDiv_regBestResp_nonneg (hπ i) τ _,
    isTauRegNashEquilibrium_iff]
  simp only [hπ, implies_true, true_and, Finset.mem_univ, forall_const]
  refine forall_congr' fun i ↦ ?_
  exact discreteKLDiv_eq_zero_iff_of_pos (hπ i)
    (isProbDist_regBestResp τ (expectedPayoff R π i))
    fun a ↦ regBestResp_pos τ (expectedPayoff R π i) a

/-- Strict convexity of `GameTheory.shiftedNegEntropy` on the probability simplex. -/
theorem strictConvexOn_shiftedNegEntropy {X : Type*} [Fintype X] :
    StrictConvexOn ℝ {p : X → ℝ | IsProbDist p} GameTheory.shiftedNegEntropy := by
  have hsc := GameTheory.isStronglyConvexWrt_l1NormVec_shiftedNegEntropy (A := X)
  refine ⟨GameTheory.convex_isProbDist, fun p hp q hq hpq a b ha hb hab ↦ ?_⟩
  have hne : GameTheory.l1NormVec (p - q) ≠ 0 := by
    rwa [ne_eq, GameTheory.l1NormVec_eq_zero_iff, sub_eq_zero]
  have hpos : 0 < GameTheory.l1NormVec (p - q) :=
    lt_of_le_of_ne (GameTheory.l1NormVec_nonneg _) hne.symm
  have hle := hsc.2 hp hq ha.le hb.le hab
  have hstrict : 0 < a * b * (1 / 2 * (GameTheory.l1NormVec (p - q)) ^ 2) := by positivity
  simp only [smul_eq_mul]; linarith

private lemma strictConvexOn_pi_sum {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, AddCommMonoid (E i)] [∀ i, Module ℝ (E i)]
    {S : ∀ i, Set (E i)} {f : ∀ i, E i → ℝ}
    (hf : ∀ i, StrictConvexOn ℝ (S i) (f i)) :
    StrictConvexOn ℝ (Set.pi Set.univ S) (fun x ↦ ∑ i, f i (x i)) := by
  refine ⟨convex_pi fun i _ ↦ (hf i).1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hxy
  have hlt := (hf i₀).2 (hx i₀ (Set.mem_univ _)) (hy i₀ (Set.mem_univ _)) hi₀ ha hb hab
  have hle (i : ι) := (hf i).convexOn.2 (hx i (Set.mem_univ _)) (hy i (Set.mem_univ _))
    ha.le hb.le hab
  have hsum := Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hlt⟩
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    using hsum

private lemma strictConvexOn_const_mul {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} {f : E → ℝ} (hf : StrictConvexOn ℝ s f) {c : ℝ} (hc : 0 < c) :
    StrictConvexOn ℝ s (fun x ↦ c * f x) := by
  refine ⟨hf.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hlt := mul_lt_mul_of_pos_left (hf.2 hx hy hxy ha hb hab) hc
  simp only [smul_eq_mul] at hlt ⊢; linarith

private lemma convexOn_sum_finset {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {κ : Type*} (t : Finset κ) {s : Set E} (hs : Convex ℝ s) {g : κ → E → ℝ}
    (hg : ∀ i ∈ t, ConvexOn ℝ s (g i)) :
    ConvexOn ℝ s (fun x ↦ ∑ i ∈ t, g i x) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hsum := Finset.sum_le_sum fun i hi ↦ (hg i hi).2 hx hy ha hb hab
  simpa only [smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] using hsum

/-- Strict convexity of `altLyap R τ` on the joint probability simplex for `0 < τ`
(`PolymatrixArxiv.tex`). -/
theorem strictConvexOn_altLyap [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) {τ : ℝ} (hτ : 0 < τ) :
    StrictConvexOn ℝ {π : ∀ i, A i → ℝ | ∀ i, IsProbDist (π i)} (altLyap R τ) := by
  let S : Set (∀ i, A i → ℝ) := {π | ∀ i, IsProbDist (π i)}
  have hS_eq : S = Set.pi Set.univ (fun i ↦ {p : A i → ℝ | IsProbDist p}) := by ext π; simp [S]
  let f₁ : (∀ i, A i → ℝ) → ℝ := fun π ↦ ∑ i : ι, τ * GameTheory.shiftedNegEntropy (π i)
  have hf₁ : StrictConvexOn ℝ S f₁ := by
    rw [hS_eq]
    exact strictConvexOn_pi_sum (E := fun i ↦ A i → ℝ) fun i ↦
      strictConvexOn_const_mul strictConvexOn_shiftedNegEntropy hτ
  let L (i : ι) : (∀ j, A j → ℝ) →ₗ[ℝ] (A i → ℝ) :=
    { toFun := fun π a ↦ τ⁻¹ * expectedPayoff R π i a
      map_add' := fun π₁ π₂ ↦ by
        ext a; simp only [expectedPayoff_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c π ↦ by
        ext a; simp only [expectedPayoff_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        calc
          τ⁻¹ * ∑ j : ι, ∑ b : A j, R ⟨i, a⟩ ⟨j, b⟩ * (c * π j b)
            = ∑ j : ι, ∑ b : A j, τ⁻¹ * (R ⟨i, a⟩ ⟨j, b⟩ * (c * π j b)) := by
                simp_rw [Finset.mul_sum]
          _ = ∑ j : ι, ∑ b : A j, c * (τ⁻¹ * (R ⟨i, a⟩ ⟨j, b⟩ * π j b)) :=
                Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
          _ = c * (τ⁻¹ * ∑ j : ι, ∑ b : A j, R ⟨i, a⟩ ⟨j, b⟩ * π j b) := by
                simp_rw [← Finset.mul_sum] }
  let g (i : ι) : (∀ j, A j → ℝ) → ℝ :=
    fun π ↦ τ * Finset.univ.logSumExp (L i π) - τ * Real.log (Fintype.card (A i))
  have hg (i : ι) : ConvexOn ℝ S (g i) := by
    have hlog := (Finset.convexOn_univ_logSumExp (Finset.univ_nonempty (α := A i))).comp_linearMap
      (L i)
    refine ⟨hf₁.1, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hle := hlog.2 (Set.mem_preimage.mpr (Set.mem_univ (L i x)))
      (Set.mem_preimage.mpr (Set.mem_univ (L i y))) ha hb hab
    simp only [Function.comp_apply, map_add, map_smul, smul_eq_mul] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hτ.le
    have hc : a * (τ * Real.log (Fintype.card (A i))) + b * (τ * Real.log (Fintype.card (A i))) =
        τ * Real.log (Fintype.card (A i)) := by
      linear_combination (τ * Real.log (Fintype.card (A i))) * hab
    simp only [g, smul_eq_mul, map_add, map_smul]; linarith
  have hf₂ : ConvexOn ℝ S (fun π ↦ ∑ i : ι, g i π) :=
    convexOn_sum_finset (E := ∀ i, A i → ℝ) Finset.univ hf₁.1 fun i _ ↦ hg i
  refine (hf₁.add_convexOn hf₂).congr fun π _ ↦ ?_
  rw [Pi.add_apply, altLyap_eq_stratLyap_sub, stratLyap_eq_sum_logSumExp R hτ π]
  have hsum1 : τ * ∑ i : ι, finiteShannonEntropy (π i) =
      ∑ i : ι, (τ * Real.log (Fintype.card (A i)) - τ * GameTheory.shiftedNegEntropy (π i)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [finiteShannonEntropy_eq_log_card_sub_shiftedNegEntropy, mul_sub]
  dsimp only [f₁, g, L, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hsum1, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Strict convexity of `klLyap R τ` on the joint probability simplex for zero-sum polymatrix
games (`PolymatrixArxiv.tex`). -/
theorem strictConvexOn_klLyap [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R)
    {τ : ℝ} (hτ : 0 < τ) :
    StrictConvexOn ℝ {π : ∀ i, A i → ℝ | ∀ i, IsProbDist (π i)} (klLyap R τ) := by
  have hscaled := strictConvexOn_const_mul (strictConvexOn_altLyap R hτ) (inv_pos.mpr hτ)
  refine hscaled.congr fun π hπ ↦ ?_
  dsimp only
  rw [altLyap_eq_tau_mul_klLyap hR hτ hπ, inv_mul_cancel_left₀ hτ.ne']

/-- Existence of a $\tau$-regularized Nash equilibrium via Brouwer's fixed-point theorem
(`PolymatrixArxiv.tex`, Section `\label{SecSmoothedBR}`, line 710). -/
theorem exists_isTauRegNashEquilibrium [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) {τ : ℝ} (_hτ : 0 < τ) :
    ∃ π : ∀ i, A i → ℝ, IsTauRegNashEquilibrium R τ π := by
  let C : Set (∀ i, A i → ℝ) := {π | ∀ i, IsProbDist (π i)}
  have hC_eq : C = Set.pi Set.univ (fun i ↦ {p : A i → ℝ | IsProbDist p}) := by ext π; simp [C]
  have hC_comp : IsCompact C := by
    rw [hC_eq]; exact isCompact_univ_pi fun i ↦ GameTheory.isCompact_isProbDist
  have hC_conv : Convex ℝ C := by
    rw [hC_eq]; exact convex_pi fun i _ ↦ GameTheory.convex_isProbDist
  have hC_ne : C.Nonempty := ⟨uniformProfile (A := A), fun i ↦ isProbDist_uniformProfile i⟩
  let F : (∀ i, A i → ℝ) → (∀ i, A i → ℝ) := fun π i ↦ regBestResp τ (expectedPayoff R π i)
  have hF_maps : Set.MapsTo F C C := fun π _ i ↦ isProbDist_regBestResp τ (expectedPayoff R π i)
  have hF_cont : Continuous F := by
    refine continuous_pi fun i ↦ continuous_pi fun a ↦ ?_
    simp_rw [F, regBestResp_apply]
    have hq : ∀ a' : A i, Continuous (fun π : ∀ j, A j → ℝ ↦ expectedPayoff R π i a') := fun a' ↦
      by simp_rw [expectedPayoff_apply]; fun_prop
    refine Continuous.div (Real.continuous_exp.comp (continuous_const.mul (hq a))) (by fun_prop)
      fun π ↦ (Finset.sum_pos (fun a' _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  obtain ⟨⟨π, hπ⟩, hfix⟩ := TauCeti.brouwerFixedPoint_compactConvex hC_comp hC_conv hC_ne
    ⟨hF_maps.restrict F C C, hF_cont.continuousOn.mapsToRestrict hF_maps⟩
  have hfix' : F π = π := congrArg Subtype.val hfix
  exact ⟨π, (isTauRegNashEquilibrium_iff R τ π).mpr ⟨hπ, fun i ↦ (congrFun hfix' i).symm⟩⟩

/-- On the joint probability simplex, `π` minimizes `klLyap R τ` iff `π` is a $\tau$-regularized
Nash equilibrium (`PolymatrixArxiv.tex`). -/
theorem isMinOn_klLyap_iff_isTauRegNashEquilibrium [Fintype ι] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) {τ : ℝ} (hτ : 0 < τ)
    {π : ∀ i, A i → ℝ} (hπ : ∀ i, IsProbDist (π i)) :
    IsMinOn (klLyap R τ) {π' | ∀ i, IsProbDist (π' i)} π ↔
      IsTauRegNashEquilibrium R τ π := by
  constructor
  · intro hmin
    obtain ⟨π₀, hπ₀⟩ := exists_isTauRegNashEquilibrium R hτ
    have hprob₀ := ((isTauRegNashEquilibrium_iff R τ π₀).mp hπ₀).1
    have hzero := (klLyap_eq_zero_iff_isTauRegNashEquilibrium R τ hprob₀).mpr hπ₀
    have hkl_zero := le_antisymm ((hmin hprob₀).trans_eq hzero) (klLyap_nonneg R τ hπ)
    exact (klLyap_eq_zero_iff_isTauRegNashEquilibrium R τ hπ).mp hkl_zero
  · intro hreg π' hπ'
    rw [(klLyap_eq_zero_iff_isTauRegNashEquilibrium R τ hπ).mpr hreg]
    exact klLyap_nonneg R τ hπ'

/-- Uniqueness of the $\tau$-regularized Nash equilibrium in any zero-sum polymatrix game for
`0 < τ` (`PolymatrixArxiv.tex`). -/
theorem existsUnique_isTauRegNashEquilibrium [Fintype ι] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃! π : ∀ i, A i → ℝ, IsTauRegNashEquilibrium R τ π := by
  obtain ⟨π₀, hπ₀⟩ := exists_isTauRegNashEquilibrium R hτ
  have hprob₀ := ((isTauRegNashEquilibrium_iff R τ π₀).mp hπ₀).1
  refine ⟨π₀, hπ₀, fun π₁ hπ₁ ↦ ?_⟩
  by_contra hne
  have hprob₁ := ((isTauRegNashEquilibrium_iff R τ π₁).mp hπ₁).1
  have hsc := strictConvexOn_klLyap hR hτ
  have hhalf_pos : (0 : ℝ) < 2⁻¹ := by norm_num
  have hhalf_sum : (2⁻¹ : ℝ) + 2⁻¹ = 1 := by norm_num
  have hmid := hsc.1 hprob₁ hprob₀ hhalf_pos.le hhalf_pos.le hhalf_sum
  have hlt := hsc.2 hprob₁ hprob₀ hne hhalf_pos hhalf_pos hhalf_sum
  have hzero₁ := (klLyap_eq_zero_iff_isTauRegNashEquilibrium R τ hprob₁).mpr hπ₁
  have hzero₀ := (klLyap_eq_zero_iff_isTauRegNashEquilibrium R τ hprob₀).mpr hπ₀
  simp only [smul_eq_mul, hzero₁, hzero₀, mul_zero, add_zero] at hlt
  linarith [klLyap_nonneg R τ hmid]

end PropLyapKL

end

end Papers.arxiv_2407_20128

end
