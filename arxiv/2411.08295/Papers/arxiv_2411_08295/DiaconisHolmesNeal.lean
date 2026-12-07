module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. H. Choi, Max Hird, Youjia Wang,
   "Improving the Convergence of Markov Chains via Permutations and Projections",
   arXiv:2411.08295v3, https://arxiv.org/abs/2411.08295v3, DOI: https://doi.org/10.1002/rsa.70016.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08295.GeneralPermutations

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Section 8.1: Diaconis–Holmes–Neal Random Walk and `[D24]` Audit

Formalization of Section 8.1 (`main_May2025_black.tex:1313–1339`) of Choi–Hird–Wang
(`arXiv:2411.08295`), defining the Diaconis–Holmes–Neal nearest-neighbor random walk `dhnWalk n`
on `Fin (n + 2)` with endpoint holding probability $1/2$, proving all unconditional properties of
`dhnWalk n` (symmetry, row support $\le 2$, stochasticity, uniform reversibility/stationarity,
irreducibility, constant row entropy $\ln 2$, and `InformationTheory.markovEntropyRate` $= \ln 2$),
and proving formal counterexamples under standard Lean axioms showing why Proposition 8.3's
citation of `[D24, Theorem 1.1]` (`arXiv:2401.03937`) does not prove the $\frac{\ln n}{\ln 2}$
cutoff bound for $\overline{P}(Q_\sigma) = \frac{1}{2}(P + Q_\sigma P^* Q_\sigma)$:

* `Papers.arxiv_2411_08295.not_isReversibleMeasure_permutedMixture_dhnWalk_fin4`:
  `permutedMixture` on `dhnWalk 2` fails $\mathrm{unif}$-reversibility at $\sigma = (0\,1\,2\,3)$.
* `Papers.arxiv_2411_08295.permutedMixture_dhnWalk_ne_reversiblePermutedMixture_fin4`:
  `permutedMixture` differs from Dubail's reversible conjugate `reversiblePermutedMixture`.
* `Papers.arxiv_2411_08295.not_reversiblePermutedMixture_dhnWalk_cutoff_at_log_two`:
  even on Dubail's reversible kernel `reversiblePermutedMixture (dhnWalk n) σ`, the
  total-variation distance remains strictly $> \varepsilon$ for **every**
  $\sigma \in \mathrm{Sym}(\mathrm{Fin}(n + 2))$ and every
  $t \le \frac{\ln(n + 2)}{\ln 2} + C \sqrt{\ln(n + 2)}$ for all large $n$.
-/

public section

namespace Papers.arxiv_2411_08295

open scoped BigOperators Matrix ENNReal Topology
open Finset Filter Matrix ProbabilityTheory PaperLib.ProbabilityTheory

section DiaconisHolmesNeal

/-- Left-step neighbor with holding at `0` for the Diaconis–Holmes–Neal walk on `Fin (n + 2)`. -/
private def dhnLeft (n : ℕ) (x : Fin (n + 2)) : Fin (n + 2) :=
  if h : x.val = 0 then x else ⟨x.val - 1, by omega⟩

/-- Right-step neighbor with holding at `Fin.last (n + 1)` for the Diaconis–Holmes–Neal walk on
`Fin (n + 2)`. -/
private def dhnRight (n : ℕ) (x : Fin (n + 2)) : Fin (n + 2) :=
  if h : x.val = n + 1 then x else ⟨x.val + 1, by omega⟩

private lemma dhnLeft_val (n : ℕ) (x : Fin (n + 2)) :
    (dhnLeft n x).val = if x.val = 0 then 0 else x.val - 1 := by
  unfold dhnLeft
  split_ifs with h <;> simp [h]

private lemma dhnRight_val (n : ℕ) (x : Fin (n + 2)) :
    (dhnRight n x).val = if x.val = n + 1 then n + 1 else x.val + 1 := by
  unfold dhnRight
  split_ifs with h <;> simp [h]

private lemma dhnLeft_ne_dhnRight (n : ℕ) (x : Fin (n + 2)) :
    dhnLeft n x ≠ dhnRight n x := by
  intro h
  have hv := congrArg Fin.val h
  rw [dhnLeft_val, dhnRight_val] at hv
  split_ifs at hv <;> omega

/-- Section 8.1: the nearest-neighbor simple random walk of Diaconis–Holmes–Neal on `Fin (n + 2)`
with holding probability $1/2$ at the endpoints `0` and `Fin.last (n + 1)` and transition
probability $1/2$ to each adjacent state. -/
noncomputable def dhnWalk (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  Matrix.of fun x y ↦
    if (x.val = 0 ∧ y.val = 0) ∨ (x.val = n + 1 ∧ y.val = n + 1) ∨
        x.val + 1 = y.val ∨ y.val + 1 = x.val then
      (1 / 2 : ℝ)
    else 0

lemma dhnWalk_def (n : ℕ) :
    dhnWalk n = Matrix.of fun x y ↦
      if (x.val = 0 ∧ y.val = 0) ∨ (x.val = n + 1 ∧ y.val = n + 1) ∨
          x.val + 1 = y.val ∨ y.val + 1 = x.val then
        (1 / 2 : ℝ)
      else 0 := by rfl

@[simp]
lemma dhnWalk_apply (n : ℕ) (x y : Fin (n + 2)) :
    dhnWalk n x y =
      if (x.val = 0 ∧ y.val = 0) ∨ (x.val = n + 1 ∧ y.val = n + 1) ∨
          x.val + 1 = y.val ∨ y.val + 1 = x.val then
        (1 / 2 : ℝ)
      else 0 := by rfl

private lemma dhnWalk_cond_iff (n : ℕ) (x y : Fin (n + 2)) :
    ((x.val = 0 ∧ y.val = 0) ∨ (x.val = n + 1 ∧ y.val = n + 1) ∨
        x.val + 1 = y.val ∨ y.val + 1 = x.val) ↔
      y = dhnLeft n x ∨ y = dhnRight n x := by
  have hl := dhnLeft_val n x
  have hr := dhnRight_val n x
  constructor
  · intro h
    rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ | hxy | hyx
    · left; exact Fin.ext (by rw [hl]; split_ifs; omega)
    · right; exact Fin.ext (by rw [hr]; split_ifs; omega)
    · right; exact Fin.ext (by rw [hr]; split_ifs <;> omega)
    · left; exact Fin.ext (by rw [hl]; split_ifs <;> omega)
  · intro h
    rcases h with h | h
    · have hv : y.val = (dhnLeft n x).val := congrArg Fin.val h
      rw [hl] at hv
      split_ifs at hv <;> omega
    · have hv : y.val = (dhnRight n x).val := congrArg Fin.val h
      rw [hr] at hv
      split_ifs at hv <;> omega

private lemma dhnWalk_eq_ite_pair (n : ℕ) (x y : Fin (n + 2)) :
    dhnWalk n x y = if y = dhnLeft n x ∨ y = dhnRight n x then (1 / 2 : ℝ) else 0 := by
  rw [dhnWalk_apply, if_congr (dhnWalk_cond_iff n x y) rfl rfl]

private lemma dhnWalk_row_support_eq (n : ℕ) (x : Fin (n + 2)) :
    (univ.filter fun y : Fin (n + 2) ↦ dhnWalk n x y ≠ 0) = {dhnLeft n x, dhnRight n x} := by
  ext y
  rw [mem_filter, mem_insert, mem_singleton, dhnWalk_eq_ite_pair]
  simp only [mem_univ, true_and]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ by norm_num⟩
  · exact ⟨fun h0 ↦ absurd rfl h0, fun hy ↦ absurd hy h⟩

/-- The Diaconis–Holmes–Neal walk matrix is symmetric: $P(x, y) = P(y, x)$. -/
theorem dhnWalk_symm (n : ℕ) (x y : Fin (n + 2)) :
    dhnWalk n x y = dhnWalk n y x := by
  rw [dhnWalk_apply, dhnWalk_apply]
  refine if_congr ?_ rfl rfl
  tauto

/-- Each row of the Diaconis–Holmes–Neal walk has support size at most $2$ (in fact exactly $2$). -/
theorem dhnWalk_row_support_card_le_two (n : ℕ) (x : Fin (n + 2)) :
    (univ.filter fun y : Fin (n + 2) ↦ dhnWalk n x y ≠ 0).card ≤ 2 := by
  rw [dhnWalk_row_support_eq, card_pair (dhnLeft_ne_dhnRight n x)]

/-- The Diaconis–Holmes–Neal walk matrix is row-stochastic. -/
theorem isStochasticMatrix_dhnWalk (n : ℕ) : IsStochasticMatrix (dhnWalk n) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [dhnWalk_apply]; split_ifs <;> norm_num
  · have hsub : ∑ y : Fin (n + 2), dhnWalk n x y =
        ∑ y ∈ ({dhnLeft n x, dhnRight n x} : Finset (Fin (n + 2))), dhnWalk n x y := by
      refine (sum_subset (subset_univ _) fun y _ hy ↦ ?_).symm
      rw [dhnWalk_eq_ite_pair]
      simp only [mem_insert, mem_singleton, not_or] at hy
      simp [hy.1, hy.2]
    rw [hsub, sum_pair (dhnLeft_ne_dhnRight n x), dhnWalk_eq_ite_pair, dhnWalk_eq_ite_pair]
    simp only [true_or, or_true, ↓reduceIte]
    norm_num

/-- The Diaconis–Holmes–Neal walk is reversible with respect to the discrete uniform
distribution. -/
theorem isReversibleMeasure_dhnWalk (n : ℕ) :
    IsReversibleMeasure (dhnWalk n) (uniformDist (Fin (n + 2))) := by
  rw [isReversibleMeasure_iff]
  intro x y
  rw [uniformDist_apply, uniformDist_apply, dhnWalk_symm]

/-- The Diaconis–Holmes–Neal walk preserves the discrete uniform distribution. -/
theorem isStationaryMeasure_dhnWalk (n : ℕ) :
    IsStationaryMeasure (dhnWalk n) (uniformDist (Fin (n + 2))) :=
  (isReversibleMeasure_dhnWalk n).isStationaryMeasure (isStochasticMatrix_dhnWalk n)

/-- Positive entries of matrix powers compose via intermediate vertices for nonnegative matrices. -/
private lemma pow_apply_pos_of_mul {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : ∀ i j, 0 ≤ P i j) {k₁ k₂ : ℕ} {i w j : Fin m}
    (h1 : 0 < (P ^ k₁) i w) (h2 : 0 < (P ^ k₂) w j) :
    0 < (P ^ (k₁ + k₂)) i j := by
  have hpow_nn : ∀ k : ℕ, ∀ a b : Fin m, 0 ≤ (P ^ k) a b := by
    intro k
    induction k with
    | zero =>
      intro a b
      rw [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ k ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply]
      exact sum_nonneg fun c _ ↦ mul_nonneg (ih a c) (hP c b)
  rw [pow_add, Matrix.mul_apply]
  have hle : (P ^ k₁) i w * (P ^ k₂) w j ≤ ∑ c : Fin m, (P ^ k₁) i c * (P ^ k₂) c j :=
    single_le_sum (fun c _ ↦ mul_nonneg (hpow_nn k₁ i c) (hpow_nn k₂ c j)) (mem_univ w)
  exact lt_of_lt_of_le (mul_pos h1 h2) hle

/-- The Diaconis–Holmes–Neal walk on `Fin (n + 2)` is irreducible. -/
theorem isIrreducible_dhnWalk (n : ℕ) : (dhnWalk n).IsIrreducible := by
  have hnn : ∀ i j : Fin (n + 2), 0 ≤ dhnWalk n i j := (isStochasticMatrix_dhnWalk n).nonneg
  rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]
  have hreach : ∀ a : ℕ, (ha : a < n + 2) →
      0 < (dhnWalk n ^ (a + 1)) ⟨a, ha⟩ ⟨0, by omega⟩ ∧
      0 < (dhnWalk n ^ (a + 1)) ⟨0, by omega⟩ ⟨a, ha⟩ := by
    intro a
    induction a with
    | zero =>
      intro _
      simp [pow_one]
    | succ a ih =>
      intro ha
      have ha' : a < n + 2 := by omega
      obtain ⟨hleft, hright⟩ := ih ha'
      have hstep1 : 0 < (dhnWalk n ^ 1) ⟨a + 1, ha⟩ ⟨a, ha'⟩ := by
        rw [pow_one, dhnWalk_apply]
        simp
      have hstep2 : 0 < (dhnWalk n ^ 1) ⟨a, ha'⟩ ⟨a + 1, ha⟩ := by
        rw [pow_one, dhnWalk_apply]
        simp
      refine ⟨?_, ?_⟩
      · have := pow_apply_pos_of_mul hnn hstep1 hleft
        simpa [Nat.add_comm 1 (a + 1)] using this
      · exact pow_apply_pos_of_mul hnn hright hstep2
  intro i j
  refine ⟨(i.val + 1) + (j.val + 1), by omega, ?_⟩
  exact pow_apply_pos_of_mul hnn (hreach i.val i.isLt).1 (hreach j.val j.isLt).2

/-- Every row of the Diaconis–Holmes–Neal walk has Shannon entropy $\ln 2$. -/
theorem dhnWalk_row_entropy_eq_log_two (n : ℕ) (x : Fin (n + 2)) :
    -∑ y : Fin (n + 2), dhnWalk n x y * Real.log (dhnWalk n x y) = Real.log 2 := by
  have hsub : ∑ y : Fin (n + 2), dhnWalk n x y * Real.log (dhnWalk n x y) =
      ∑ y ∈ ({dhnLeft n x, dhnRight n x} : Finset (Fin (n + 2))),
        dhnWalk n x y * Real.log (dhnWalk n x y) := by
    refine (sum_subset (subset_univ _) fun y _ hy ↦ ?_).symm
    rw [dhnWalk_eq_ite_pair]
    simp only [mem_insert, mem_singleton, not_or] at hy
    simp [hy.1, hy.2]
  rw [hsub, sum_pair (dhnLeft_ne_dhnRight n x), dhnWalk_eq_ite_pair, dhnWalk_eq_ite_pair]
  simp only [true_or, or_true, ↓reduceIte, one_div, Real.log_inv]
  ring

/-- The Markov entropy rate of the Diaconis–Holmes–Neal walk with respect to the discrete uniform
distribution equals $\ln 2$. -/
theorem markovEntropyRate_dhnWalk_eq_log_two (n : ℕ) :
    InformationTheory.markovEntropyRate (uniformDist (Fin (n + 2))) (dhnWalk n) =
      Real.log 2 :=
  PaperLib.InformationTheory.markovEntropyRate_eq_of_const_row
    (isProbDist_uniformDist (Fin (n + 2))) (dhnWalk_row_entropy_eq_log_two n)

/-- For every permutation $\sigma$, Dubail's reversible permutation-conjugated mixture
$\widetilde{P}_n(\sigma) = \frac{1}{2}(P_n + Q_\sigma P_n Q_\sigma^{-1})$ of `dhnWalk n`
is $\mathrm{unif}$-reversible. -/
theorem isReversibleMeasure_reversiblePermutedMixture_dhnWalk (n : ℕ)
    (σ : Equiv.Perm (Fin (n + 2))) :
    IsReversibleMeasure (reversiblePermutedMixture (dhnWalk n) σ)
      (uniformDist (Fin (n + 2))) :=
  isReversibleMeasure_reversiblePermutedMixture (isReversibleMeasure_dhnWalk n)
    (fun _ ↦ by simp [uniformDist_apply])

/-- Section 8.1 (`[D24]` applicability counterexample): on `Fin 4` with the 4-cycle
$\sigma = (0\,1\,2\,3)$, the permuted mixture $\overline{P}(Q_\sigma)$ of `dhnWalk 2` is not
$\mathrm{unif}$-reversible (entry $(0, 3) = 1/4 \ne 0 = (3, 0)$). -/
theorem not_isReversibleMeasure_permutedMixture_dhnWalk_fin4 :
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
    ¬ IsReversibleMeasure (permutedMixture (uniformDist (Fin 4)) (σ.permMatrix ℝ) (dhnWalk 2))
        (uniformDist (Fin 4)) := by
  intro σ hrev
  rw [isReversibleMeasure_iff] at hrev
  have h03 := hrev 0 3
  simp only [permutedMixture_apply,
    permMatrix_mul_weightedAdjoint_mul_permMatrix_uniformDist_apply,
    uniformDist_apply, dhnWalk_apply] at h03
  have hσ0 : σ 0 = 1 := by decide
  have hσ3 : σ 3 = 0 := by decide
  have hσs3 : σ.symm 3 = 2 := by decide
  have hσs0 : σ.symm 0 = 3 := by decide
  rw [hσ0, hσ3, hσs3, hσs0] at h03
  norm_num at h03

/-- Section 8.1 (`[D24]` kernel separation): on `Fin 4` with $\sigma = (0\,1\,2\,3)$,
`permutedMixture` differs from Dubail's reversible conjugate mixture
`reversiblePermutedMixture`. -/
theorem permutedMixture_dhnWalk_ne_reversiblePermutedMixture_fin4 :
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
    permutedMixture (uniformDist (Fin 4)) (σ.permMatrix ℝ) (dhnWalk 2) ≠
      reversiblePermutedMixture (dhnWalk 2) σ := by
  intro σ heq
  have h30 := congrFun (congrFun heq 3) 0
  simp only [permutedMixture_apply,
    permMatrix_mul_weightedAdjoint_mul_permMatrix_uniformDist_apply,
    reversiblePermutedMixture_apply, dhnWalk_apply] at h30
  have hσ0 : σ 0 = 1 := by decide
  have hσ3 : σ 3 = 0 := by decide
  have hσs0 : σ.symm 0 = 3 := by decide
  rw [hσ0, hσ3, hσs0] at h30
  norm_num at h30

private def dhnRevMove (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))) :
    Fin 4 → Fin (n + 2) → Fin (n + 2)
  | 0 => dhnLeft n
  | 1 => dhnRight n
  | 2 => fun x ↦ σ.symm (dhnLeft n (σ x))
  | 3 => fun x ↦ σ.symm (dhnRight n (σ x))

private lemma dhnWalk_apply_eq_half_indicators (n : ℕ) (x y : Fin (n + 2)) :
    dhnWalk n x y =
      (1 / 2 : ℝ) * ((if y = dhnLeft n x then 1 else 0) +
        (if y = dhnRight n x then 1 else 0)) := by
  rw [dhnWalk_eq_ite_pair]
  by_cases hl : y = dhnLeft n x
  · subst hl
    simp [dhnLeft_ne_dhnRight]
  · by_cases hr : y = dhnRight n x
    · subst hr
      simp [(dhnLeft_ne_dhnRight n x).symm]
    · simp [hl, hr]

private lemma reversiblePermutedMixture_dhnWalk_apply_eq (n : ℕ)
    (σ : Equiv.Perm (Fin (n + 2))) (x y : Fin (n + 2)) :
    reversiblePermutedMixture (dhnWalk n) σ x y =
      (1 / 4 : ℝ) * ∑ i : Fin 4, if y = dhnRevMove n σ i x then 1 else 0 := by
  rw [reversiblePermutedMixture_apply, dhnWalk_apply_eq_half_indicators,
    dhnWalk_apply_eq_half_indicators]
  have hadd {a b c d : ℝ} (h1 : a = b) (h2 : c = d) : a + c = b + d := h1 ▸ h2 ▸ rfl
  have hlin (a b c d : ℝ) :
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (a + b) + (1 / 2 : ℝ) * (c + d)) =
        (1 / 4 : ℝ) * (a + b + c + d) := by ring
  rw [hlin]
  simp only [Fin.sum_univ_four, dhnRevMove]
  refine congrArg ((1 / 4 : ℝ) * ·) (hadd (hadd (hadd ?_ ?_) ?_) ?_) <;>
    · split_ifs <;> simp_all [Equiv.eq_symm_apply]

private lemma dhnWalk_half_eq_iff (n : ℕ) (a b : Fin (n + 2)) :
    dhnWalk n a b = (1 / 2 : ℝ) ↔ b = dhnLeft n a ∨ b = dhnRight n a := by
  rw [dhnWalk_eq_ite_pair]
  split_ifs with h <;> simp [h]

private lemma dhnRevMove_symm (n : ℕ) (σ : Equiv.Perm (Fin (n + 2)))
    {x y : Fin (n + 2)} {i : Fin 4} (hy : y = dhnRevMove n σ i x) :
    ∃ j : Fin 4, x = dhnRevMove n σ j y := by
  fin_cases i
  · have h : dhnWalk n y x = 1 / 2 := by
      rw [dhnWalk_symm, dhnWalk_half_eq_iff]; exact Or.inl hy
    rcases (dhnWalk_half_eq_iff n y x).mp h with hx | hx
    · exact ⟨0, hx⟩
    · exact ⟨1, hx⟩
  · have h : dhnWalk n y x = 1 / 2 := by
      rw [dhnWalk_symm, dhnWalk_half_eq_iff]; exact Or.inr hy
    rcases (dhnWalk_half_eq_iff n y x).mp h with hx | hx
    · exact ⟨0, hx⟩
    · exact ⟨1, hx⟩
  · have hy' : σ y = dhnLeft n (σ x) := (Equiv.eq_symm_apply σ).mp hy
    have h : dhnWalk n (σ y) (σ x) = 1 / 2 := by
      rw [dhnWalk_symm, dhnWalk_half_eq_iff]; exact Or.inl hy'
    rcases (dhnWalk_half_eq_iff n (σ y) (σ x)).mp h with hx | hx
    · exact ⟨2, (Equiv.eq_symm_apply σ).mpr hx⟩
    · exact ⟨3, (Equiv.eq_symm_apply σ).mpr hx⟩
  · have hy' : σ y = dhnRight n (σ x) := (Equiv.eq_symm_apply σ).mp hy
    have h : dhnWalk n (σ y) (σ x) = 1 / 2 := by
      rw [dhnWalk_symm, dhnWalk_half_eq_iff]; exact Or.inr hy'
    rcases (dhnWalk_half_eq_iff n (σ y) (σ x)).mp h with hx | hx
    · exact ⟨2, (Equiv.eq_symm_apply σ).mpr hx⟩
    · exact ⟨3, (Equiv.eq_symm_apply σ).mpr hx⟩

private def dhnRevStep (n : ℕ) (σ : Equiv.Perm (Fin (n + 2)))
    (A : Finset (Fin (n + 2))) : Finset (Fin (n + 2)) :=
  A.biUnion fun x ↦ univ.image (fun i : Fin 4 ↦ dhnRevMove n σ i x)

private def dhnRevBall (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))) :
    ℕ → Finset (Fin (n + 2))
  | 0 => {0}
  | k + 1 => dhnRevBall n σ k ∪ dhnRevStep n σ (dhnRevBall n σ k)

private lemma mem_dhnRevBall_of_move (n : ℕ) (σ : Equiv.Perm (Fin (n + 2)))
    {k : ℕ} {x : Fin (n + 2)} (hx : x ∈ dhnRevBall n σ k) (i : Fin 4) :
    dhnRevMove n σ i x ∈ dhnRevBall n σ (k + 1) := by
  rw [dhnRevBall, mem_union]
  right
  rw [dhnRevStep, mem_biUnion]
  exact ⟨x, hx, mem_image.mpr ⟨i, mem_univ i, rfl⟩⟩

private lemma dhnRevBall_mono (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))) :
    Monotone (dhnRevBall n σ) := by
  intro a b hab
  induction hab with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (fun z hz ↦ by rw [dhnRevBall, mem_union]; exact Or.inl hz)

private lemma mem_dhnRevBall_val (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))) :
    ∀ (k : ℕ) (hk : k < n + 2), ⟨k, hk⟩ ∈ dhnRevBall n σ k
  | 0, _ => by rw [dhnRevBall, mem_singleton]; rfl
  | k + 1, hk => by
    have hk' : k < n + 2 := by omega
    have hstep : dhnRevMove n σ 1 ⟨k, hk'⟩ = ⟨k + 1, hk⟩ := by
      apply Fin.ext
      rw [dhnRevMove, dhnRight_val]
      dsimp only
      split_ifs <;> omega
    rw [← hstep]
    exact mem_dhnRevBall_of_move n σ (mem_dhnRevBall_val n σ k hk') 1

private lemma dhnRevBall_sdiff_card_le (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))) :
    ∀ r : ℕ, (dhnRevBall n σ (r + 1) \ dhnRevBall n σ r).card ≤ 4 * 3 ^ r
  | 0 => by
    have hsub : dhnRevBall n σ 1 \ dhnRevBall n σ 0 ⊆
        univ.image (fun i : Fin 4 ↦ dhnRevMove n σ i 0) := by
      intro y hy
      rw [Finset.mem_sdiff] at hy
      have hy1 : y ∈ dhnRevBall n σ 0 ∪ dhnRevStep n σ (dhnRevBall n σ 0) := hy.1
      rw [mem_union] at hy1
      rcases hy1 with hy0 | hy_step
      · exact absurd hy0 hy.2
      · rw [dhnRevStep, mem_biUnion] at hy_step
        rcases hy_step with ⟨z, hz, hy_img⟩
        change z ∈ ({0} : Finset (Fin (n + 2))) at hz
        rw [mem_singleton] at hz
        rwa [hz] at hy_img
    calc (dhnRevBall n σ 1 \ dhnRevBall n σ 0).card
        ≤ (univ.image (fun i : Fin 4 ↦ dhnRevMove n σ i 0)).card := card_le_card hsub
      _ ≤ (univ : Finset (Fin 4)).card := card_image_le
      _ = 4 * 3 ^ 0 := by simp
  | r + 1 => by
    let S := dhnRevBall n σ
    let adj : Fin (n + 2) → Finset (Fin (n + 2)) := fun u ↦
      (univ.image (fun i : Fin 4 ↦ dhnRevMove n σ i u)) \ S (r + 1)
    have hsub : S (r + 2) \ S (r + 1) ⊆ (S (r + 1) \ S r).biUnion adj := by
      intro y hy
      rw [Finset.mem_sdiff] at hy
      have hy_step : y ∈ dhnRevStep n σ (S (r + 1)) := by
        rcases hy with ⟨hy2, hy1⟩
        change y ∈ S (r + 1) ∪ dhnRevStep n σ (S (r + 1)) at hy2
        rcases mem_union.mp hy2 with h1 | h2
        · exact absurd h1 hy1
        · exact h2
      rw [dhnRevStep, mem_biUnion] at hy_step
      rcases hy_step with ⟨u, hu1, hy_img⟩
      have hu_not_r : u ∉ S r := by
        intro hur
        rcases mem_image.mp hy_img with ⟨i, _, rfl⟩
        exact hy.2 (mem_dhnRevBall_of_move n σ hur i)
      rw [mem_biUnion]
      exact ⟨u, Finset.mem_sdiff.mpr ⟨hu1, hu_not_r⟩, Finset.mem_sdiff.mpr ⟨hy_img, hy.2⟩⟩
    have hadj : ∀ u ∈ S (r + 1) \ S r, (adj u).card ≤ 3 := by
      intro u hu
      rw [Finset.mem_sdiff] at hu
      have hu_step : u ∈ dhnRevStep n σ (S r) := by
        have h1 := hu.1
        change u ∈ S r ∪ dhnRevStep n σ (S r) at h1
        rcases mem_union.mp h1 with hr | hstep
        · exact absurd hr hu.2
        · exact hstep
      rw [dhnRevStep, mem_biUnion] at hu_step
      rcases hu_step with ⟨v, hv, hu_img⟩
      rcases mem_image.mp hu_img with ⟨i, _, hui⟩
      obtain ⟨j, hvj⟩ := dhnRevMove_symm n σ hui.symm
      have hv1 : dhnRevMove n σ j u ∈ S (r + 1) := by
        rw [← hvj]
        exact dhnRevBall_mono n σ (Nat.le_succ r) hv
      have hsub_u : adj u ⊆ (univ.erase j).image (fun k : Fin 4 ↦ dhnRevMove n σ k u) := by
        intro y hy
        rw [Finset.mem_sdiff, mem_image] at hy
        rcases hy with ⟨⟨k, _, rfl⟩, hy_not⟩
        refine mem_image.mpr ⟨k, mem_erase.mpr ⟨?_, mem_univ k⟩, rfl⟩
        intro hkj
        subst hkj
        exact hy_not hv1
      calc (adj u).card
          ≤ ((univ.erase j).image (fun k : Fin 4 ↦ dhnRevMove n σ k u)).card :=
            card_le_card hsub_u
        _ ≤ (univ.erase j).card := card_image_le
        _ = 3 := by simp [card_erase_of_mem (mem_univ j)]
    calc (S (r + 2) \ S (r + 1)).card
        ≤ ((S (r + 1) \ S r).biUnion adj).card := card_le_card hsub
      _ ≤ ∑ u ∈ S (r + 1) \ S r, (adj u).card := card_biUnion_le
      _ ≤ ∑ _u ∈ S (r + 1) \ S r, 3 := sum_le_sum fun u hu ↦ hadj u hu
      _ = 3 * (S (r + 1) \ S r).card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ 3 * (4 * 3 ^ r) := mul_le_mul_of_nonneg_left (dhnRevBall_sdiff_card_le n σ r)
          (by norm_num)
      _ = 4 * 3 ^ (r + 1) := by ring

private lemma dhnRevBall_card_le (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))) :
    ∀ r : ℕ, (dhnRevBall n σ r).card + 1 ≤ 2 * 3 ^ r
  | 0 => by rw [dhnRevBall]; simp
  | r + 1 => by
    have hsplit : (dhnRevBall n σ (r + 1)).card ≤
        (dhnRevBall n σ r).card + (dhnRevBall n σ (r + 1) \ dhnRevBall n σ r).card := by
      rw [← card_union_of_disjoint disjoint_sdiff_self_right]
      exact card_le_card (by intro x hx; by_cases hx0 : x ∈ dhnRevBall n σ r <;> simp [hx, hx0])
    have ih := dhnRevBall_card_le n σ r
    have hsdiff := dhnRevBall_sdiff_card_le n σ r
    calc (dhnRevBall n σ (r + 1)).card + 1
        ≤ (dhnRevBall n σ r).card + (dhnRevBall n σ (r + 1) \ dhnRevBall n σ r).card + 1 := by
          omega
      _ ≤ 2 * 3 ^ r + 4 * 3 ^ r := by omega
      _ = 2 * 3 ^ (r + 1) := by ring

private lemma exists_mem_dhnRevBall (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))) (x : Fin (n + 2)) :
    ∃ k : ℕ, x ∈ dhnRevBall n σ k :=
  ⟨x.val, by simpa using mem_dhnRevBall_val n σ x.val x.isLt⟩

private def dhnRevDist (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))) (x : Fin (n + 2)) : ℕ :=
  Nat.find (exists_mem_dhnRevBall n σ x)

private lemma dhnRevDist_zero (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))) :
    dhnRevDist n σ 0 = 0 :=
  Nat.le_zero.mp
    (Nat.find_min' (exists_mem_dhnRevBall n σ 0)
      (by change (0 : Fin (n + 2)) ∈ ({0} : Finset (Fin (n + 2))); exact mem_singleton.mpr rfl))

private lemma mem_dhnRevBall_iff_dist_le (n : ℕ) (σ : Equiv.Perm (Fin (n + 2)))
    (x : Fin (n + 2)) (k : ℕ) :
    x ∈ dhnRevBall n σ k ↔ dhnRevDist n σ x ≤ k := by
  constructor
  · intro hx
    exact Nat.find_min' (exists_mem_dhnRevBall n σ x) hx
  · intro hle
    exact dhnRevBall_mono n σ hle (Nat.find_spec (exists_mem_dhnRevBall n σ x))

private lemma dhnRevDist_move_le (n : ℕ) (σ : Equiv.Perm (Fin (n + 2)))
    (i : Fin 4) (x : Fin (n + 2)) :
    dhnRevDist n σ (dhnRevMove n σ i x) ≤ dhnRevDist n σ x + 1 := by
  rw [← mem_dhnRevBall_iff_dist_le]
  exact mem_dhnRevBall_of_move n σ ((mem_dhnRevBall_iff_dist_le n σ x _).mpr le_rfl) i

private lemma exists_move_dhnRevDist_lt (n : ℕ) (σ : Equiv.Perm (Fin (n + 2)))
    {x : Fin (n + 2)} (hx : 0 < dhnRevDist n σ x) :
    ∃ i : Fin 4, dhnRevDist n σ (dhnRevMove n σ i x) ≤ dhnRevDist n σ x - 1 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  have hx_mem : x ∈ dhnRevBall n σ (k + 1) :=
    (mem_dhnRevBall_iff_dist_le n σ x (k + 1)).mpr hk.le
  have hx_not : x ∉ dhnRevBall n σ k := by
    rw [mem_dhnRevBall_iff_dist_le]
    omega
  change x ∈ dhnRevBall n σ k ∪ dhnRevStep n σ (dhnRevBall n σ k) at hx_mem
  rcases mem_union.mp hx_mem with hx0 | hx_step
  · exact absurd hx0 hx_not
  · rw [dhnRevStep, mem_biUnion] at hx_step
    rcases hx_step with ⟨v, hv, hx_img⟩
    rcases mem_image.mp hx_img with ⟨i, _, hvi⟩
    obtain ⟨j, hvj⟩ := dhnRevMove_symm n σ hvi.symm
    refine ⟨j, ?_⟩
    rw [← hvj, hk]
    exact (mem_dhnRevBall_iff_dist_le n σ v k).mp hv

private lemma pow_dhnRevBall_compl_eq_zero_of_le (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))) :
    ∀ t L : ℕ, t ≤ L → ∀ y : Fin (n + 2), y ∉ dhnRevBall n σ L →
      ((reversiblePermutedMixture (dhnWalk n) σ) ^ t) 0 y = 0
  | 0, L, _, y, hy => by
    have hy0 : y ≠ 0 := fun h ↦ hy (h ▸ dhnRevBall_mono n σ (Nat.zero_le L)
      (by rw [dhnRevBall, mem_singleton]))
    simp [pow_zero, hy0.symm]
  | t + 1, L, hle, y, hy => by
    rw [pow_succ, Matrix.mul_apply]
    refine sum_eq_zero fun z _ ↦ ?_
    by_cases hz : z ∈ dhnRevBall n σ t
    · have hM0 : reversiblePermutedMixture (dhnWalk n) σ z y = 0 := by
        rw [reversiblePermutedMixture_dhnWalk_apply_eq]
        have hsum : ∑ i : Fin 4, (if y = dhnRevMove n σ i z then (1 : ℝ) else 0) = 0 := by
          refine sum_eq_zero fun i _ ↦ ?_
          have hne : y ≠ dhnRevMove n σ i z := fun h ↦
            hy (dhnRevBall_mono n σ hle (h ▸ mem_dhnRevBall_of_move n σ hz i))
          simp [hne]
        rw [hsum, mul_zero]
      rw [hM0, mul_zero]
    · rw [pow_dhnRevBall_compl_eq_zero_of_le n σ t t le_rfl z hz, zero_mul]

private lemma exp_quarter_three_quarter_le {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1 / 2) :
    (1 / 4 : ℝ) * Real.exp (-l) + (3 / 4 : ℝ) * Real.exp l ≤ Real.exp (l / 2 + l ^ 2) := by
  have hlow : 1 + l + l ^ 2 / 2 ≤ Real.exp l := by
    have h := Real.sum_le_exp_of_nonneg hl0 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one] at h
    norm_num at h
    linarith
  have hlow_pos : 0 < 1 + l + l ^ 2 / 2 := by nlinarith
  have hneg : Real.exp (-l) ≤ 1 - l + l ^ 2 / 2 := by
    rw [Real.exp_neg]
    have hinv : (Real.exp l)⁻¹ ≤ (1 + l + l ^ 2 / 2)⁻¹ :=
      inv_anti₀ hlow_pos hlow
    have hprod : (1 + l + l ^ 2 / 2)⁻¹ ≤ 1 - l + l ^ 2 / 2 := by
      rw [inv_eq_one_div, div_le_iff₀ hlow_pos]
      nlinarith [sq_nonneg (l ^ 2)]
    exact hinv.trans hprod
  have hpos : Real.exp l ≤ 1 + l + l ^ 2 := by
    have h := Real.exp_bound' hl0 (by linarith : l ≤ 1) (by norm_num : 0 < 3)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one] at h
    norm_num at h
    nlinarith [sq_nonneg l]
  have hcomb : (1 / 4 : ℝ) * Real.exp (-l) + (3 / 4 : ℝ) * Real.exp l ≤ 1 + l / 2 + l ^ 2 := by
    linarith
  have hexp := Real.add_one_le_exp (l / 2 + l ^ 2)
  linarith

private lemma pow_dhnRevBall_compl_sum_le (n : ℕ) (σ : Equiv.Perm (Fin (n + 2)))
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1 / 2) (t L : ℕ) :
    ∑ y ∈ univ.filter (fun y : Fin (n + 2) ↦ y ∉ dhnRevBall n σ L),
        ((reversiblePermutedMixture (dhnWalk n) σ) ^ t) 0 y ≤
      (t + 1 : ℝ) * Real.exp l * Real.exp ((t : ℝ) * (l / 2 + l ^ 2) - l * (L : ℝ)) := by
  let M := reversiblePermutedMixture (dhnWalk n) σ
  have hM : IsStochasticMatrix M :=
    isStochasticMatrix_reversiblePermutedMixture (isStochasticMatrix_dhnWalk n) σ
  let Φ : Fin (n + 2) → ℝ := fun y ↦ Real.exp (l * (dhnRevDist n σ y : ℝ))
  let c : ℝ := Real.exp (l / 2 + l ^ 2)
  have hc1 : 1 ≤ c := Real.one_le_exp (by positivity)
  have hstep : ∀ x : Fin (n + 2), ∑ y : Fin (n + 2), M x y * Φ y ≤ c * Φ x + Real.exp l := by
    intro x
    have hexp : ∑ y : Fin (n + 2), M x y * Φ y =
        (1 / 4 : ℝ) * ∑ i : Fin 4, Φ (dhnRevMove n σ i x) := by
      simp_rw [M, reversiblePermutedMixture_dhnWalk_apply_eq, mul_assoc, sum_mul]
      rw [← mul_sum]
      congr 1
      rw [sum_comm]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← add_sum_erase univ _ (mem_univ (dhnRevMove n σ i x))]
      simp
    rw [hexp]
    by_cases hx : dhnRevDist n σ x = 0
    · have hle : ∀ i : Fin 4, Φ (dhnRevMove n σ i x) ≤ Real.exp l := fun i ↦ by
        apply Real.exp_le_exp.mpr
        have hd := dhnRevDist_move_le n σ i x
        rw [hx, zero_add] at hd
        have hdr : (dhnRevDist n σ (dhnRevMove n σ i x) : ℝ) ≤ 1 := by exact_mod_cast hd
        nlinarith
      have hsum : ∑ i : Fin 4, Φ (dhnRevMove n σ i x) ≤ 4 * Real.exp l :=
        (sum_le_sum fun i _ ↦ hle i).trans_eq (by simp)
      have hnonneg : 0 ≤ c * Φ x := mul_nonneg (by positivity) (Real.exp_pos _).le
      linarith
    · have hpos : 0 < dhnRevDist n σ x := Nat.pos_of_ne_zero hx
      obtain ⟨i₀, hi₀⟩ := exists_move_dhnRevDist_lt n σ hpos
      have hdec : Φ (dhnRevMove n σ i₀ x) ≤ Real.exp (-l) * Φ x := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hd : (dhnRevDist n σ (dhnRevMove n σ i₀ x) : ℝ) ≤ (dhnRevDist n σ x : ℝ) - 1 := by
          have : (dhnRevDist n σ (dhnRevMove n σ i₀ x) : ℝ) ≤ ((dhnRevDist n σ x - 1 : ℕ) : ℝ) :=
            by exact_mod_cast hi₀
          rwa [Nat.cast_sub (Nat.succ_le_of_lt hpos), Nat.cast_one] at this
        nlinarith
      have hinc : ∀ i : Fin 4, Φ (dhnRevMove n σ i x) ≤ Real.exp l * Φ x := fun i ↦ by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hd : (dhnRevDist n σ (dhnRevMove n σ i x) : ℝ) ≤ (dhnRevDist n σ x : ℝ) + 1 := by
          exact_mod_cast dhnRevDist_move_le n σ i x
        nlinarith
      have hsum : ∑ i : Fin 4, Φ (dhnRevMove n σ i x) ≤
          Real.exp (-l) * Φ x + 3 * (Real.exp l * Φ x) := by
        rw [← add_sum_erase univ _ (mem_univ i₀)]
        have hrest : ∑ i ∈ univ.erase i₀, Φ (dhnRevMove n σ i x) ≤
            3 * (Real.exp l * Φ x) := by
          refine (sum_le_sum fun i _ ↦ hinc i).trans_eq ?_
          simp [card_erase_of_mem (mem_univ i₀)]
        linarith
      have hq := mul_le_mul_of_nonneg_right (exp_quarter_three_quarter_le hl0 hl1)
        (Real.exp_pos (l * (dhnRevDist n σ x : ℝ))).le
      have hexp_l_nonneg : 0 ≤ Real.exp l := (Real.exp_pos l).le
      linarith
  have hpow : ∀ k : ℕ, ∑ y : Fin (n + 2), (M ^ k) 0 y * Φ y ≤ (k + 1 : ℝ) * Real.exp l * c ^ k := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero]
      simp [Matrix.one_apply, Φ, dhnRevDist_zero, Real.one_le_exp hl0]
    | succ k ih =>
      have hk_st : IsStochasticMatrix (M ^ k) := hM.pow k
      calc ∑ y : Fin (n + 2), (M ^ (k + 1)) 0 y * Φ y
          = ∑ y : Fin (n + 2), (∑ z : Fin (n + 2), (M ^ k) 0 z * M z y) * Φ y := by
              simp_rw [pow_succ, Matrix.mul_apply]
        _ = ∑ z : Fin (n + 2), (M ^ k) 0 z * ∑ y : Fin (n + 2), M z y * Φ y := by
              simp_rw [sum_mul, mul_assoc]
              rw [sum_comm]
              refine sum_congr rfl fun z _ ↦ (mul_sum ..).symm
        _ ≤ ∑ z : Fin (n + 2), (M ^ k) 0 z * (c * Φ z + Real.exp l) :=
              sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hstep z) (hk_st.nonneg 0 z)
        _ = c * (∑ z : Fin (n + 2), (M ^ k) 0 z * Φ z) +
              Real.exp l * ∑ z : Fin (n + 2), (M ^ k) 0 z := by
              simp_rw [mul_add]
              rw [sum_add_distrib, mul_sum, mul_sum]
              congr 1
              · refine sum_congr rfl fun z _ ↦ by ring
              · refine sum_congr rfl fun z _ ↦ mul_comm ..
        _ ≤ c * ((k + 1 : ℝ) * Real.exp l * c ^ k) + Real.exp l * 1 := by
              rw [hk_st.row_sum 0]
              gcongr
        _ ≤ c * ((k + 1 : ℝ) * Real.exp l * c ^ k) + Real.exp l * c ^ (k + 1) := by
              gcongr
              exact one_le_pow₀ hc1
        _ = ((k + 1 : ℕ) + 1 : ℝ) * Real.exp l * c ^ (k + 1) := by
              push_cast
              ring
  have hmarkov : Real.exp (l * (L : ℝ)) *
      ∑ y ∈ univ.filter (fun y : Fin (n + 2) ↦ y ∉ dhnRevBall n σ L), (M ^ t) 0 y ≤
      (t + 1 : ℝ) * Real.exp l * c ^ t := by
    have ht_st : IsStochasticMatrix (M ^ t) := hM.pow t
    calc Real.exp (l * (L : ℝ)) *
          ∑ y ∈ univ.filter (fun y : Fin (n + 2) ↦ y ∉ dhnRevBall n σ L), (M ^ t) 0 y
        = ∑ y ∈ univ.filter (fun y : Fin (n + 2) ↦ y ∉ dhnRevBall n σ L),
            (M ^ t) 0 y * Real.exp (l * (L : ℝ)) := by
          rw [mul_sum]
          refine sum_congr rfl fun y _ ↦ mul_comm ..
      _ ≤ ∑ y ∈ univ.filter (fun y : Fin (n + 2) ↦ y ∉ dhnRevBall n σ L), (M ^ t) 0 y * Φ y := by
          refine sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left ?_ (ht_st.nonneg 0 y)
          rw [mem_filter] at hy
          have hlt : L < dhnRevDist n σ y := by
            by_contra hle
            exact hy.2 ((mem_dhnRevBall_iff_dist_le n σ y L).mpr (not_lt.mp hle))
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hlt.le) hl0
      _ ≤ ∑ y : Fin (n + 2), (M ^ t) 0 y * Φ y :=
          sum_le_univ_sum_of_nonneg fun y ↦ mul_nonneg (ht_st.nonneg 0 y) (Real.exp_pos _).le
      _ ≤ (t + 1 : ℝ) * Real.exp l * c ^ t := hpow t
  have hc_pow : c ^ t = Real.exp ((t : ℝ) * (l / 2 + l ^ 2)) := by
    rw [← Real.exp_nat_mul]
  rw [hc_pow] at hmarkov
  have hdiv := div_le_div_of_nonneg_right hmarkov (Real.exp_pos (l * (L : ℝ))).le
  rw [mul_div_cancel_left₀ _ (Real.exp_pos _).ne'] at hdiv
  refine hdiv.trans_eq ?_
  rw [mul_div_assoc, ← Real.exp_sub]

/-- Section 8.1 (`[D24]` rate refutation): for every $\varepsilon < 1$ and every $C \in \mathbb{R}$,
for all sufficiently large $n$ and **every**
$\sigma \in \mathrm{Sym}(\mathrm{Fin}(n + 2))$, Dubail's reversible permutation-conjugated mixture
$\widetilde{P}_n(\sigma) =
  \frac{1}{2}(\mathrm{dhnWalk}_n + Q_\sigma \mathrm{dhnWalk}_n Q_\sigma^{-1})$
has total-variation distance strictly greater than $\varepsilon$ from the discrete uniform
distribution at every step $t \le \frac{\ln(n + 2)}{\ln 2} + C \sqrt{\ln(n + 2)}$. Consequently,
`[D24, Theorem 1.1]` cannot yield the Section 8.1 $\frac{\ln n}{\ln 2}$ mixing-time bound even on
its reversible kernel. -/
theorem not_reversiblePermutedMixture_dhnWalk_cutoff_at_log_two
    {ε : ℝ} (hε : ε < 1) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (σ : Equiv.Perm (Fin (n + 2))) (t : ℕ),
      (t : ℝ) ≤ Real.log (n + 2 : ℝ) / Real.log 2 + C * √(Real.log (n + 2 : ℝ)) →
      ε < (reversiblePermutedMixture (dhnWalk n) σ).maxTvDist (uniformDist (Fin (n + 2))) t := by
  have hgap_pos : 0 < 1 - ε := sub_pos.mpr hε
  let T₀ : ℕ := Nat.ceil (20 / (1 - ε)) + 100
  have hT0_ge : 100 ≤ T₀ := Nat.le_add_left 100 _
  have hT0_bound : (20 : ℝ) / (1 - ε) ≤ T₀ :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 100)
  have hexp34 : Real.exp (3 / 4 : ℝ) < 3 := by
    have h := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1)
      (by norm_num : 0 < 3)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one] at h
    norm_num at h
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_lt : Real.log 3 < 2 * Real.log 2 := by
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < 2 ^ 2)
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  let δ : ℝ := 1 - Real.log 3 / (2 * Real.log 2)
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    linarith [(div_lt_one (by positivity : 0 < 2 * Real.log 2)).mpr hlog3_lt]
  let B : ℕ → ℝ := fun n ↦
    Real.log (n + 2 : ℝ) / Real.log 2 + C * √(Real.log (n + 2 : ℝ))
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n + 2 : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsqrt_div : Tendsto (fun x : ℝ ↦ √x / x) atTop (𝓝 0) := by
    have hinv : Tendsto (fun x : ℝ ↦ 1 / √x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hx.le,
      show -(1 / 2 : ℝ) = 1 / 2 - 1 by norm_num, Real.rpow_sub hx, Real.rpow_one]
  have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (r := (1 : ℝ)) (by norm_num)).tendsto_div_nhds_zero
    simpa [Real.rpow_one] using h
  have hB_le : ∀ᶠ n : ℕ in atTop, 1 ≤ B n ∧ B n ≤ (2 / Real.log 2) * Real.log (n + 2 : ℝ) := by
    have hsmall := (hsqrt_div.comp hlog_atTop).eventually
      (eventually_lt_nhds (by positivity : (0 : ℝ) < (1 / (2 * Real.log 2)) / (|C| + 1)))
    have hbig := hlog_atTop.eventually (eventually_ge_atTop (2 * Real.log 2))
    filter_upwards [hsmall, hbig] with n hn hx
    have hxpos : 0 < Real.log (n + 2 : ℝ) := lt_of_lt_of_le (by positivity) hx
    have hCbd : |C| * √(Real.log (n + 2 : ℝ)) ≤
        (1 / (2 * Real.log 2)) * Real.log (n + 2 : ℝ) := by
      have h1 : √(Real.log (n + 2 : ℝ)) / Real.log (n + 2 : ℝ) * (|C| + 1) <
          1 / (2 * Real.log 2) := (lt_div_iff₀ (by positivity)).mp hn
      have h2 : |C| * (√(Real.log (n + 2 : ℝ)) / Real.log (n + 2 : ℝ)) ≤
          1 / (2 * Real.log 2) := by
        nlinarith [le_abs_self C, Real.sqrt_nonneg (Real.log (n + 2 : ℝ)),
          div_nonneg (Real.sqrt_nonneg (Real.log (n + 2 : ℝ))) hxpos.le]
      rwa [mul_div_assoc', div_le_iff₀ hxpos] at h2
    have hlow_C : -(1 / (2 * Real.log 2)) * Real.log (n + 2 : ℝ) ≤
        C * √(Real.log (n + 2 : ℝ)) := by
      have h := neg_le_abs (C * √(Real.log (n + 2 : ℝ)))
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h
      linarith
    have hup_C : C * √(Real.log (n + 2 : ℝ)) ≤
        (1 / (2 * Real.log 2)) * Real.log (n + 2 : ℝ) :=
      (le_abs_self _).trans (by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hCbd)
    constructor
    · dsimp [B]
      have h1 : Real.log (n + 2 : ℝ) / (2 * Real.log 2) ≤
          Real.log (n + 2 : ℝ) / Real.log 2 + C * √(Real.log (n + 2 : ℝ)) := by
        linarith [show Real.log (n + 2 : ℝ) / Real.log 2 -
            (1 / (2 * Real.log 2)) * Real.log (n + 2 : ℝ) =
            Real.log (n + 2 : ℝ) / (2 * Real.log 2) by ring]
      have h2 : 1 ≤ Real.log (n + 2 : ℝ) / (2 * Real.log 2) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      exact h2.trans h1
    · dsimp [B]
      have h2eq : (2 / Real.log 2) * Real.log (n + 2 : ℝ) =
          Real.log (n + 2 : ℝ) / Real.log 2 + Real.log (n + 2 : ℝ) / Real.log 2 := by ring
      have hhalf_le : (1 / (2 * Real.log 2)) * Real.log (n + 2 : ℝ) ≤
          Real.log (n + 2 : ℝ) / Real.log 2 := by
        have : Real.log (n + 2 : ℝ) / Real.log 2 =
            (1 / Real.log 2) * Real.log (n + 2 : ℝ) := by ring
        rw [this]
        gcongr
        linarith
      linarith
  have hlogB_div : Tendsto (fun n : ℕ ↦
      √((2 / Real.log 2) * Real.log (n + 2 : ℝ) *
        Real.log ((2 / Real.log 2) * Real.log (n + 2 : ℝ))) / Real.log (n + 2 : ℝ))
      atTop (𝓝 0) := by
    have hlog2_le1 : Real.log 2 ≤ 1 :=
      (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have h2div_ge1 : 1 ≤ 2 / Real.log 2 := (one_le_div hlog2_pos).mpr (by linarith)
    have hinner : Tendsto (fun x : ℝ ↦
        (2 / Real.log 2) * ((Real.log (2 / Real.log 2) + Real.log x) / x)) atTop (𝓝 0) := by
      have hconst : Tendsto (fun x : ℝ ↦ Real.log (2 / Real.log 2) / x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hsum := (hconst.add hlog_div).const_mul (2 / Real.log 2)
      simpa [add_div, mul_zero] using hsum
    have hsqrt_in := Real.continuous_sqrt.continuousAt.tendsto.comp (hinner.comp hlog_atTop)
    simp only [Function.comp_def, Real.sqrt_zero] at hsqrt_in
    refine hsqrt_in.congr' ?_
    filter_upwards [hlog_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with n hx1
    have hx : 0 < Real.log (n + 2 : ℝ) := lt_of_lt_of_le (by norm_num) hx1
    have h2pos : 0 < 2 / Real.log 2 := by positivity
    have hnum_nn : 0 ≤ (2 / Real.log 2) *
        ((Real.log (2 / Real.log 2) + Real.log (Real.log (n + 2 : ℝ))) /
          Real.log (n + 2 : ℝ)) :=
      mul_nonneg h2pos.le (div_nonneg (add_nonneg (Real.log_nonneg h2div_ge1)
        (Real.log_nonneg hx1)) hx.le)
    rw [Real.log_mul h2pos.ne' hx.ne']
    rw [show (2 / Real.log 2) * Real.log (n + 2 : ℝ) *
          (Real.log (2 / Real.log 2) + Real.log (Real.log (n + 2 : ℝ))) =
        ((2 / Real.log 2) * ((Real.log (2 / Real.log 2) + Real.log (Real.log (n + 2 : ℝ))) /
          Real.log (n + 2 : ℝ))) * (Real.log (n + 2 : ℝ)) ^ 2 by
      field_simp [hx.ne']]
    rw [Real.sqrt_mul hnum_nn, Real.sqrt_sq hx.le]
    field_simp [hx.ne']
  let U : ℕ → ℝ := fun n ↦
    B n / 2 + 3 * √(B n * Real.log (B n)) + 1
  have hU_atBot : Tendsto (fun n : ℕ ↦
      Real.log 2 + U n * Real.log 3 - Real.log (n + 2 : ℝ)) atTop atBot := by
    let g : ℕ → ℝ := fun n ↦
      (Real.log 2 + Real.log 3) / Real.log (n + 2 : ℝ) +
      (C * Real.log 3 / 2) * (√(Real.log (n + 2 : ℝ)) / Real.log (n + 2 : ℝ)) +
      (3 * Real.log 3) * (√((2 / Real.log 2) * Real.log (n + 2 : ℝ) *
        Real.log ((2 / Real.log 2) * Real.log (n + 2 : ℝ))) / Real.log (n + 2 : ℝ)) - δ
    have hg_tend : Tendsto g atTop (𝓝 (-δ)) := by
      have h1 : Tendsto (fun n : ℕ ↦ (Real.log 2 + Real.log 3) / Real.log (n + 2 : ℝ))
          atTop (𝓝 0) := (tendsto_const_nhds.div_atTop hlog_atTop)
      have h2 : Tendsto (fun n : ℕ ↦
          (C * Real.log 3 / 2) * (√(Real.log (n + 2 : ℝ)) / Real.log (n + 2 : ℝ)))
          atTop (𝓝 0) := by
        simpa using (hsqrt_div.comp hlog_atTop).const_mul (C * Real.log 3 / 2)
      have h3 : Tendsto (fun n : ℕ ↦
          (3 * Real.log 3) * (√((2 / Real.log 2) * Real.log (n + 2 : ℝ) *
            Real.log ((2 / Real.log 2) * Real.log (n + 2 : ℝ))) / Real.log (n + 2 : ℝ)))
          atTop (𝓝 0) := by
        simpa using hlogB_div.const_mul (3 * Real.log 3)
      have hsum := ((h1.add h2).add h3).sub_const δ
      simpa [g, zero_add, zero_sub] using hsum
    have hprod_atBot : Tendsto (fun n : ℕ ↦ Real.log (n + 2 : ℝ) * g n) atTop atBot :=
      Tendsto.atTop_mul_neg (by linarith : -δ < 0) hlog_atTop hg_tend
    refine tendsto_atBot_mono' atTop ?_ hprod_atBot
    filter_upwards [hB_le, hlog_atTop.eventually (eventually_gt_atTop (1 : ℝ))] with
      n ⟨hB1, hBup⟩ hx1
    have hxpos : 0 < Real.log (n + 2 : ℝ) := lt_trans zero_lt_one hx1
    have hlog3_pos : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hBn_log : √(B n * Real.log (B n)) ≤
        √((2 / Real.log 2) * Real.log (n + 2 : ℝ) *
          Real.log ((2 / Real.log 2) * Real.log (n + 2 : ℝ))) := by
      apply Real.sqrt_le_sqrt
      exact mul_le_mul hBup (Real.log_le_log (by linarith) hBup)
        (Real.log_nonneg hB1) (by positivity)
    have hU_bound : Real.log 2 + U n * Real.log 3 - Real.log (n + 2 : ℝ) ≤
        Real.log (n + 2 : ℝ) * g n := by
      have hB_exp : B n / 2 * Real.log 3 - Real.log (n + 2 : ℝ) =
          Real.log (n + 2 : ℝ) * (-δ) +
          (C * Real.log 3 / 2) * √(Real.log (n + 2 : ℝ)) := by
        dsimp [B, δ]
        field_simp [hlog2_pos.ne']
        ring
      have hmul_g : Real.log (n + 2 : ℝ) * g n =
          (Real.log 2 + Real.log 3) +
          (C * Real.log 3 / 2) * √(Real.log (n + 2 : ℝ)) +
          (3 * Real.log 3) * √((2 / Real.log 2) * Real.log (n + 2 : ℝ) *
            Real.log ((2 / Real.log 2) * Real.log (n + 2 : ℝ))) +
          Real.log (n + 2 : ℝ) * (-δ) := by
        dsimp [g]
        field_simp [hxpos.ne']
        ring
      dsimp [U]
      linarith [mul_le_mul_of_nonneg_left hBn_log (by positivity : 0 ≤ 3 * Real.log 3)]
    exact hU_bound
  have hsmall_ball : ∀ᶠ n : ℕ in atTop,
      (2 * (3 : ℝ) ^ T₀) / (n + 2 : ℝ) < (1 - ε) / 2 := by
    have htend : Tendsto (fun n : ℕ ↦ (2 * (3 : ℝ) ^ T₀) / (n + 2 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact htend.eventually (eventually_lt_nhds (by positivity))
  have hlarge_ball : ∀ᶠ n : ℕ in atTop,
      2 * Real.exp (U n * Real.log 3 - Real.log (n + 2 : ℝ)) < (1 - ε) / 2 := by
    have htend : Tendsto (fun n : ℕ ↦
        2 * Real.exp (U n * Real.log 3 - Real.log (n + 2 : ℝ))) atTop (𝓝 0) := by
      have hsub : Tendsto (fun n : ℕ ↦ U n * Real.log 3 - Real.log (n + 2 : ℝ)) atTop atBot :=
        tendsto_atBot_mono (fun n ↦ by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
          hU_atBot
      simpa using (Real.tendsto_exp_atBot.comp hsub).const_mul 2
    exact htend.eventually (eventually_lt_nhds (by positivity))
  filter_upwards [hB_le, hsmall_ball, hlarge_ball] with n ⟨hB1, _⟩ hsm hlg
  intro σ t htB
  let M := reversiblePermutedMixture (dhnWalk n) σ
  have hM : IsStochasticMatrix M :=
    isStochasticMatrix_reversiblePermutedMixture (isStochasticMatrix_dhnWalk n) σ
  have ht_st : IsStochasticMatrix (M ^ t) := hM.pow t
  have hL_claim : ∃ L : ℕ,
      ∑ y ∈ univ.filter (fun y : Fin (n + 2) ↦ y ∉ dhnRevBall n σ L), (M ^ t) 0 y < (1 - ε) / 2 ∧
      ((dhnRevBall n σ L).card : ℝ) / (n + 2 : ℝ) < (1 - ε) / 2 := by
    by_cases htT0 : t ≤ T₀
    · refine ⟨T₀, ?_, ?_⟩
      · have hzero : ∑ y ∈ univ.filter (fun y : Fin (n + 2) ↦ y ∉ dhnRevBall n σ T₀),
            (M ^ t) 0 y = 0 :=
          sum_eq_zero fun y hy ↦ pow_dhnRevBall_compl_eq_zero_of_le n σ t T₀ htT0 y
            (mem_filter.mp hy).2
        rw [hzero]
        positivity
      · have hcard : ((dhnRevBall n σ T₀).card : ℝ) ≤ 2 * (3 : ℝ) ^ T₀ := by
          have hc := dhnRevBall_card_le n σ T₀
          exact_mod_cast (by omega : (dhnRevBall n σ T₀).card ≤ 2 * 3 ^ T₀)
        exact (div_le_div_of_nonneg_right hcard (by positivity)).trans_lt hsm
    · have ht_gt : T₀ < t := Nat.lt_of_not_le htT0
      have ht100 : 100 ≤ t := hT0_ge.trans ht_gt.le
      have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
      have ht1_le : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
      let l : ℝ := √(Real.log (t : ℝ) / (t : ℝ))
      have hl0 : 0 ≤ l := Real.sqrt_nonneg _
      have hl1 : l ≤ 1 / 2 := by
        dsimp [l]
        rw [Real.sqrt_le_iff]
        refine ⟨by norm_num, ?_⟩
        have hsq : Real.log (t : ℝ) ≤ 2 * √(t : ℝ) := by
          have hlog_sqrt : Real.log (t : ℝ) = 2 * Real.log (√(t : ℝ)) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.sq_sqrt ht_pos.le]
          rw [hlog_sqrt]
          have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht_pos)
          linarith
        have hsqrt_ge8 : (8 : ℝ) ≤ √(t : ℝ) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
          apply Real.sqrt_le_sqrt
          norm_num
          exact_mod_cast (by omega : 64 ≤ t)
        have hdiv : 2 * (√(t : ℝ) / (t : ℝ)) = 2 / √(t : ℝ) := by
          rw [mul_div_assoc', div_eq_div_iff ht_pos.ne' (Real.sqrt_pos.mpr ht_pos).ne',
            mul_assoc, Real.mul_self_sqrt ht_pos.le]
        rw [div_le_iff₀ ht_pos]
        calc Real.log (t : ℝ) ≤ 2 * √(t : ℝ) := hsq
          _ = 2 * (√(t : ℝ) / (t : ℝ)) * (t : ℝ) := by field_simp [ht_pos.ne']
          _ = (2 / √(t : ℝ)) * (t : ℝ) := by rw [hdiv]
          _ ≤ (1 / 4 : ℝ) * (t : ℝ) := by
              have : 2 / √(t : ℝ) ≤ 1 / 4 := by
                rw [div_le_div_iff₀ (Real.sqrt_pos.mpr ht_pos) (by norm_num)]
                linarith
              gcongr
          _ = (1 / 2 : ℝ) ^ 2 * (t : ℝ) := by norm_num
      let L : ℕ := t / 2 + Nat.ceil (3 * √((t : ℝ) * Real.log (t : ℝ)))
      refine ⟨L, ?_, ?_⟩
      · have hout := pow_dhnRevBall_compl_sum_le n σ hl0 hl1 t L
        have hL_ge : (t : ℝ) / 2 - 1 / 2 + 3 * √((t : ℝ) * Real.log (t : ℝ)) ≤ L := by
          have hdiv2 : (t : ℝ) ≤ 2 * ((t / 2 : ℕ) : ℝ) + 1 := by
            have := Nat.div_add_mod t 2
            have hmod := Nat.mod_lt t (by norm_num : 0 < 2)
            exact_mod_cast (by omega : t ≤ 2 * (t / 2) + 1)
          have hceil := Nat.le_ceil (3 * √((t : ℝ) * Real.log (t : ℝ)))
          push_cast [L]
          linarith
        have hl_sq : (t : ℝ) * l ^ 2 = Real.log (t : ℝ) := by
          dsimp [l]
          rw [Real.sq_sqrt (div_nonneg (Real.log_nonneg ht1_le) ht_pos.le)]
          field_simp [ht_pos.ne']
        have hl_prod : l * √((t : ℝ) * Real.log (t : ℝ)) = Real.log (t : ℝ) := by
          dsimp [l]
          rw [← Real.sqrt_mul (div_nonneg (Real.log_nonneg ht1_le) ht_pos.le)]
          have : Real.log (t : ℝ) / (t : ℝ) * ((t : ℝ) * Real.log (t : ℝ)) =
              (Real.log (t : ℝ)) ^ 2 := by
            field_simp [ht_pos.ne']
          rw [this, Real.sqrt_sq (Real.log_nonneg ht1_le)]
        have hexp_bound : (t : ℝ) * (l / 2 + l ^ 2) - l * (L : ℝ) ≤
            1 / 4 - 2 * Real.log (t : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hL_ge hl0
          calc (t : ℝ) * (l / 2 + l ^ 2) - l * (L : ℝ)
              ≤ (t : ℝ) * (l / 2) + (t : ℝ) * l ^ 2 -
                  l * ((t : ℝ) / 2 - 1 / 2 + 3 * √((t : ℝ) * Real.log (t : ℝ))) := by linarith
            _ = l / 2 + (t : ℝ) * l ^ 2 - 3 * (l * √((t : ℝ) * Real.log (t : ℝ))) := by ring
            _ = l / 2 - 2 * Real.log (t : ℝ) := by rw [hl_sq, hl_prod]; ring
            _ ≤ 1 / 4 - 2 * Real.log (t : ℝ) := by linarith
        have hmain : (t + 1 : ℝ) * Real.exp l * Real.exp ((t : ℝ) * (l / 2 + l ^ 2) - l * (L : ℝ)) ≤
            ((t + 1 : ℝ) / (t : ℝ) ^ 2) * Real.exp (3 / 4 : ℝ) := by
          have hexp_le : Real.exp l * Real.exp ((t : ℝ) * (l / 2 + l ^ 2) - l * (L : ℝ)) ≤
              Real.exp (3 / 4 : ℝ) / (t : ℝ) ^ 2 := by
            rw [← Real.exp_add]
            have hsum_le : l + ((t : ℝ) * (l / 2 + l ^ 2) - l * (L : ℝ)) ≤
                3 / 4 - 2 * Real.log (t : ℝ) := by linarith
            calc Real.exp (l + ((t : ℝ) * (l / 2 + l ^ 2) - l * (L : ℝ)))
                ≤ Real.exp (3 / 4 - 2 * Real.log (t : ℝ)) := Real.exp_le_exp.mpr hsum_le
              _ = Real.exp (3 / 4 : ℝ) / Real.exp (2 * Real.log (t : ℝ)) := Real.exp_sub ..
              _ = Real.exp (3 / 4 : ℝ) / (t : ℝ) ^ 2 := by
                  congr 1
                  rw [mul_comm, Real.exp_mul, Real.exp_log ht_pos]
                  norm_num
          calc (t + 1 : ℝ) * Real.exp l *
                Real.exp ((t : ℝ) * (l / 2 + l ^ 2) - l * (L : ℝ))
              = (t + 1 : ℝ) *
                  (Real.exp l * Real.exp ((t : ℝ) * (l / 2 + l ^ 2) - l * (L : ℝ))) := by
                  ring
            _ ≤ (t + 1 : ℝ) * (Real.exp (3 / 4 : ℝ) / (t : ℝ) ^ 2) :=
                  mul_le_mul_of_nonneg_left hexp_le (by positivity)
            _ = ((t + 1 : ℝ) / (t : ℝ) ^ 2) * Real.exp (3 / 4 : ℝ) := by ring
        have hfinal : ((t + 1 : ℝ) / (t : ℝ) ^ 2) * Real.exp (3 / 4 : ℝ) < (1 - ε) / 2 := by
          have ht1_le_2t : (t + 1 : ℝ) ≤ 2 * (t : ℝ) := by linarith
          have hfrac : (t + 1 : ℝ) / (t : ℝ) ^ 2 ≤ 2 / (T₀ : ℝ) := by
            have hT0_pos : (0 : ℝ) < T₀ := by exact_mod_cast (by omega : 0 < T₀)
            rw [div_le_div_iff₀ (sq_pos_of_pos ht_pos) hT0_pos]
            have hle : (T₀ : ℝ) ≤ t := by exact_mod_cast ht_gt.le
            nlinarith
          have hbound : 2 / (T₀ : ℝ) ≤ (1 - ε) / 10 := by
            have hT0_pos : (0 : ℝ) < T₀ := by exact_mod_cast (by omega : 0 < T₀)
            rw [div_le_div_iff₀ hT0_pos (by norm_num)]
            linarith [(div_le_iff₀ hgap_pos).mp hT0_bound]
          calc ((t + 1 : ℝ) / (t : ℝ) ^ 2) * Real.exp (3 / 4 : ℝ)
              ≤ (2 / (T₀ : ℝ)) * Real.exp (3 / 4 : ℝ) :=
                mul_le_mul_of_nonneg_right hfrac (Real.exp_pos _).le
            _ < (2 / (T₀ : ℝ)) * 3 := mul_lt_mul_of_pos_left hexp34 (by positivity)
            _ ≤ ((1 - ε) / 10) * 3 := by linarith
            _ < (1 - ε) / 2 := by linarith
        exact (hout.trans hmain).trans_lt hfinal
      · have hL_le : (L : ℝ) ≤ U n := by
          have hdiv2 : ((t / 2 : ℕ) : ℝ) ≤ (t : ℝ) / 2 := by
            have h : ((t / 2 : ℕ) : ℝ) * 2 ≤ (t : ℝ) := by exact_mod_cast Nat.div_mul_le_self t 2
            linarith
          have hceil_lt : (Nat.ceil (3 * √((t : ℝ) * Real.log (t : ℝ))) : ℝ) ≤
              3 * √((t : ℝ) * Real.log (t : ℝ)) + 1 :=
            (Nat.ceil_lt_add_one (by positivity)).le
          have hsqrt_le : √((t : ℝ) * Real.log (t : ℝ)) ≤ √(B n * Real.log (B n)) := by
            apply Real.sqrt_le_sqrt
            exact mul_le_mul htB (Real.log_le_log ht_pos htB) (Real.log_nonneg ht1_le)
              (by linarith)
          push_cast [L]
          dsimp [U]
          linarith
        have hcard : ((dhnRevBall n σ L).card : ℝ) ≤ 2 * (3 : ℝ) ^ L := by
          have hc := dhnRevBall_card_le n σ L
          exact_mod_cast (by omega : (dhnRevBall n σ L).card ≤ 2 * 3 ^ L)
        have h3pow : (3 : ℝ) ^ L = Real.exp ((L : ℝ) * Real.log 3) := by
          rw [← Real.rpow_natCast 3 L, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
          ring_nf
        have hNpos : (0 : ℝ) < n + 2 := by positivity
        have hquot : Real.exp ((L : ℝ) * Real.log 3) / (n + 2 : ℝ) =
            Real.exp ((L : ℝ) * Real.log 3 - Real.log (n + 2 : ℝ)) := by
          rw [Real.exp_sub, Real.exp_log hNpos]
        have hexp_card : (2 * (3 : ℝ) ^ L) / (n + 2 : ℝ) ≤
            2 * Real.exp (U n * Real.log 3 - Real.log (n + 2 : ℝ)) := by
          calc (2 * (3 : ℝ) ^ L) / (n + 2 : ℝ)
              = 2 * (Real.exp ((L : ℝ) * Real.log 3) / (n + 2 : ℝ)) := by
                  rw [h3pow, mul_div_assoc]
            _ = 2 * Real.exp ((L : ℝ) * Real.log 3 - Real.log (n + 2 : ℝ)) := by rw [hquot]
            _ ≤ 2 * Real.exp (U n * Real.log 3 - Real.log (n + 2 : ℝ)) := by gcongr
        exact ((div_le_div_of_nonneg_right hcard (by positivity)).trans hexp_card).trans_lt hlg
  obtain ⟨L, hout, hball⟩ := hL_claim
  let A := dhnRevBall n σ L
  have hsum_A : ∑ y ∈ A, (M ^ t) 0 y =
      1 - ∑ y ∈ univ.filter (fun y : Fin (n + 2) ↦ y ∉ A), (M ^ t) 0 y := by
    have hpart := sum_add_sum_compl A (fun y ↦ (M ^ t) 0 y)
    have hcompl : Aᶜ = univ.filter (fun y : Fin (n + 2) ↦ y ∉ A) := by
      ext y; simp
    rw [hcompl, ht_st.row_sum 0] at hpart
    linarith
  have hsum_unif : ∑ y ∈ A, uniformDist (Fin (n + 2)) y =
      (A.card : ℝ) / (n + 2 : ℝ) := by
    simp [uniformDist_apply, div_eq_mul_inv]
  have heq_sum : ∑ y : Fin (n + 2), (M ^ t) 0 y =
      ∑ y : Fin (n + 2), uniformDist (Fin (n + 2)) y := by
    rw [ht_st.row_sum 0, (isProbDist_uniformDist (Fin (n + 2))).sum_eq_one]
  have habs := abs_sum_sub_le_tvDistVec heq_sum A
  have hdiff : ε < ∑ y ∈ A, ((M ^ t) 0 y - uniformDist (Fin (n + 2)) y) := by
    rw [sum_sub_distrib, hsum_A, hsum_unif]
    linarith
  have hle_max : tvDistVec ((M ^ t) 0) (uniformDist (Fin (n + 2))) ≤
      M.maxTvDist (uniformDist (Fin (n + 2))) t := by
    let ν : Fin (n + 2) → ℝ := Pi.single 0 1
    have hν : IsProbDist ν := isProbDist_iff.mpr ⟨fun i ↦ by
      by_cases h : i = 0 <;> simp [ν, h], by simp [ν]⟩
    have hvec : ν ᵥ* M ^ t = (M ^ t) 0 := by
      ext y
      simp [ν, Matrix.vecMul, dotProduct, Pi.single_apply]
    have hbdd : BddAbove {r : ℝ | ∃ μ : Fin (n + 2) → ℝ,
        IsProbDist μ ∧ r = tvDistVec (μ ᵥ* M ^ t) (uniformDist (Fin (n + 2)))} := by
      refine ⟨1, ?_⟩
      rintro r ⟨μ, hμ, rfl⟩
      exact tvDistVec_le_one (ht_st.vecMul_isProbDist hμ) (isProbDist_uniformDist (Fin (n + 2)))
    rw [Matrix.maxTvDist_def]
    exact le_csSup hbdd ⟨ν, hν, hvec ▸ rfl⟩
  exact hdiff.trans_le ((le_abs_self _).trans (habs.trans hle_max))

end DiaconisHolmesNeal

end Papers.arxiv_2411_08295
