module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonhard Grosse, Sara Saeidian, Parastoo
   Sadeghi, Tobias J. Oechtering, Mikael Skoglund, "Quantifying Privacy via Information
   Density", arXiv:2402.12967 (v1), https://arxiv.org/abs/2402.12967v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12967.PrivacyMetrics

/-!
# Operationalizing Lower Bounds on Information Density via Guessing Leakage

This module formalizes the risk-averse adversary guessing framework and the operational
characterization of lower bounds on information density from Grosse, Saeidian, Sadeghi,
Oechtering, and Skoglund, *"Quantifying Privacy via Information Density"* (`arXiv:2402.12967v1`):

1. **Guessing framework**: prior and posterior guessing error probabilities (`priorGuessError`,
   `posteriorGuessError`), Bayes error infima (`inf_priorGuessError_eq`,
   `inf_posteriorGuessError_eq`), single-attribute guessing leakage (`guessingLeakage`), and
   maximal guessing leakage (`maxGuessingLeakage`).
2. **Operationalization of minimum information density**: equality of `maxGuessingLeakage` with
   the support supremum of $-i(x; y)$ (`maxGuessingLeakage_eq_sup_neg_infoDensity`), full-support
   equivalence with `-minInfoDensity` (`maxGuessingLeakage_eq_neg_minInfoDensity`), threshold
   equivalence (`neg_le_minInfoDensity_iff_maxGuessingLeakage_le`), and operational
   characterization of ALIP (`isALIP_iff_maxGuessingLeakage_and_isPML`).

## Main declarations

- `Papers.arxiv_2402_12967.priorGuessError`, `Papers.arxiv_2402_12967.posteriorGuessError`,
  `Papers.arxiv_2402_12967.inf_priorGuessError_eq`,
  `Papers.arxiv_2402_12967.inf_posteriorGuessError_eq`: prior and posterior guessing errors and
  their Bayes infima.
- `Papers.arxiv_2402_12967.guessingLeakage`, `Papers.arxiv_2402_12967.maxGuessingLeakage`,
  `Papers.arxiv_2402_12967.maxGuessingLeakage_eq_iSup_type`,
  `Papers.arxiv_2402_12967.maxGuessingLeakage_nonneg`: single-attribute and maximal guessing
  leakage.
- `Papers.arxiv_2402_12967.maxGuessingLeakage_eq_sup_neg_infoDensity`,
  `Papers.arxiv_2402_12967.maxGuessingLeakage_eq_neg_minInfoDensity`,
  `Papers.arxiv_2402_12967.neg_le_minInfoDensity_iff_maxGuessingLeakage_le`,
  `Papers.arxiv_2402_12967.isALIP_iff_maxGuessingLeakage_and_isPML`: operationalization of
  minimum information density and ALIP.

## Source correspondence

From `sections/operationalization.tex` (`arXiv:2402.12967v1`):

- `\label{eq:U_def}`, `\label{eq:lambda_sup_U}`: `priorGuessError`, `posteriorGuessError`,
  `inf_priorGuessError_eq`, `inf_posteriorGuessError_eq`, `guessingLeakage`, `maxGuessingLeakage`.
- `\label{thrm:operationalization}`: `maxGuessingLeakage_eq_sup_neg_infoDensity`,
  `maxGuessingLeakage_eq_neg_minInfoDensity`, `neg_le_minInfoDensity_iff_maxGuessingLeakage_le`.
- `\label{eq:remInvInfDens}`: `maxGuessingLeakage_eq_sup_neg_infoDensity`,
  `maxGuessingLeakage_eq_neg_minInfoDensity`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open ProbabilityTheory InformationTheory

namespace Papers.arxiv_2402_12967

section GuessingFramework

variable {U X Y : Type*}

/-- Output marginal `marginalU P_X P_UgX` is a finite probability distribution on $U$. -/
lemma isProbDist_marginalU [Fintype X] [Fintype U]
    {P_X : X → ℝ} {P_UgX : X → U → ℝ}
    (hPX : IsProbDist P_X) (hPU : IsDiscreteMarkovKernel P_UgX) :
    IsProbDist (marginalU P_X P_UgX) := by
  have heq : marginalU P_X P_UgX = marginalY P_X P_UgX := by
    ext u
    rw [marginalU_apply, marginalY_apply]
  rw [heq]
  exact isProbDist_marginalY hPX hPU

/-- Posterior distribution `posteriorU P_X P_UgX P_YgX y` is a finite probability distribution on
$U$ whenever $P_Y(y) > 0$. -/
lemma isProbDist_posteriorU [Fintype X] [Fintype U]
    {P_X : X → ℝ} {P_UgX : X → U → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : IsProbDist P_X) (hPY : ∀ x y, 0 ≤ P_YgX x y)
    (hPU : IsDiscreteMarkovKernel P_UgX) {y : Y} (hy : 0 < marginalY P_X P_YgX y) :
    IsProbDist (posteriorU P_X P_UgX P_YgX y) := by
  have heq : posteriorU P_X P_UgX P_YgX y = marginalY (posterior P_X P_YgX y) P_UgX := by
    ext u
    rw [posteriorU_eq_sum_posterior_mul, marginalY_apply]
  rw [heq]
  exact isProbDist_marginalY (isProbDist_posterior hPX.nonneg hPY hy) hPU

private lemma sum_erase_eq_one_sub [Fintype U] [DecidableEq U]
    {f : U → ℝ} (hf : ∑ u : U, f u = 1) (u₀ : U) :
    ∑ u ∈ Finset.univ.erase u₀, f u = 1 - f u₀ := by
  linarith [Finset.add_sum_erase Finset.univ f (Finset.mem_univ u₀), hf]

private lemma sum_mul_ite_ne_eq_one_sub [Fintype X] [DecidableEq X]
    {f : X → ℝ} (hf : ∑ x : X, f x = 1) (x₀ : X) :
    (∑ x : X, f x * if x = x₀ then (0 : ℝ) else 1) = 1 - f x₀ := by
  have h1 : (∑ x : X, f x * if x = x₀ then (0 : ℝ) else 1) + f x₀ = ∑ x : X, f x := by
    have hdiag : (∑ x : X, if x = x₀ then f x else 0) = f x₀ := by simp
    rw [← hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x = x₀
    · simp [hx]
    · simp [hx]
  linarith

private lemma one_sub_pMax_fin_two {f : Fin 2 → ℝ} (hsum : f 0 + f 1 = 1) (h0 : f 0 ≤ 1 / 2) :
    1 - pMax f = f 0 := by
  have h1 : f 1 = 1 - f 0 := by linarith
  have hp : pMax f = f 1 := by
    apply le_antisymm _ (le_pMax f 1)
    rw [pMax_le_iff]
    intro u
    fin_cases u
    · simp
      linarith
    · simp
  linarith

private lemma one_sub_sum_mul_eq_sum_ne [Fintype U] [DecidableEq U]
    {p q : U → ℝ} (hp : ∑ u : U, p u = 1) (hq : ∑ u : U, q u = 1) :
    1 - ∑ u : U, p u * q u =
      ∑ u : U, ∑ u' : U, if u ≠ u' then p u * q u' else 0 := by
  have hprod : (∑ u : U, ∑ u' : U, p u * q u') = 1 := by
    simp_rw [← Finset.mul_sum, hq, mul_one, hp]
  have hsplit : (∑ u : U, ∑ u' : U, p u * q u') =
      (∑ u : U, ∑ u' : U, if u ≠ u' then p u * q u' else 0) + ∑ u : U, p u * q u := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hdiag : (∑ u' : U, if u = u' then p u * q u' else 0) = p u * q u := by
      simp [Finset.sum_ite_eq]
    rw [← hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    by_cases h : u = u'
    · simp [h]
    · simp [h]
  linarith

private lemma sInf_one_sub_sum_mul [Fintype U] [Nonempty U] (p : U → ℝ) :
    sInf {e : ℝ | ∃ q : U → ℝ, IsProbDist q ∧ e = 1 - ∑ u : U, p u * q u} =
      1 - Finset.univ.sup' Finset.univ_nonempty p := by
  classical
  let S : Set ℝ := {e : ℝ | ∃ q : U → ℝ, IsProbDist q ∧ e = 1 - ∑ u : U, p u * q u}
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty p
  obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty p
  have hmem : 1 - M ∈ S := ⟨fun u ↦ if u = u₀ then 1 else 0, isProbDist_ite_eq u₀, by
    simp [M, hu₀]⟩
  have hle : ∀ e ∈ S, 1 - M ≤ e := by
    rintro e ⟨q, hq, rfl⟩
    have hsum : ∑ u : U, p u * q u ≤ M := calc
      ∑ u : U, p u * q u ≤ ∑ u : U, M * q u := Finset.sum_le_sum fun u _ ↦
        mul_le_mul_of_nonneg_right (Finset.le_sup' p (Finset.mem_univ u)) (hq.nonneg u)
      _ = M * ∑ u : U, q u := (Finset.mul_sum Finset.univ q M).symm
      _ = M := by rw [hq.sum_eq_one, mul_one]
    linarith
  exact le_antisymm (csInf_le ⟨1 - M, hle⟩ hmem) (le_csInf ⟨1 - M, hmem⟩ hle)

/-- Prior probability of error $\mathbb{P}[U \neq \hat{U}] = 1 - \sum_u P_U(u) P_{\hat{U}}(u)$
for an adversary guessing $U$ according to $P_{\hat{U}}$ without observing $Y$. -/
def priorGuessError [Fintype X] [Fintype U]
    (P_X : X → ℝ) (P_UgX : X → U → ℝ) (P_Uhat : U → ℝ) : ℝ :=
  1 - ∑ u : U, marginalU P_X P_UgX u * P_Uhat u

/-- Definitional unfolding of `priorGuessError`. -/
lemma priorGuessError_def [Fintype X] [Fintype U]
    (P_X : X → ℝ) (P_UgX : X → U → ℝ) (P_Uhat : U → ℝ) :
    priorGuessError P_X P_UgX P_Uhat =
      1 - ∑ u : U, marginalU P_X P_UgX u * P_Uhat u := rfl

/-- Off-diagonal sum form of `priorGuessError` for normalized distributions $P_X$, $P_{U|X}$, and
$P_{\hat{U}}$. -/
lemma priorGuessError_eq_sum_ne [Fintype X] [Fintype U] [DecidableEq U]
    {P_X : X → ℝ} {P_UgX : X → U → ℝ} {P_Uhat : U → ℝ}
    (hPX : IsProbDist P_X) (hPU : IsDiscreteMarkovKernel P_UgX) (hUhat : IsProbDist P_Uhat) :
    priorGuessError P_X P_UgX P_Uhat =
      ∑ u : U, ∑ u' : U, if u ≠ u' then marginalU P_X P_UgX u * P_Uhat u' else 0 := by
  rw [priorGuessError_def]
  exact one_sub_sum_mul_eq_sum_ne (isProbDist_marginalU hPX hPU).sum_eq_one hUhat.sum_eq_one

/-- Posterior probability of error $\mathbb{P}[U \neq \hat{U} \mid Y = y] =
1 - \sum_u P_{U|Y=y}(u) P_{\hat{U}}(u)$ upon observing $y \in Y$. -/
def posteriorGuessError [Fintype X] [Fintype U]
    (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (P_UgX : X → U → ℝ) (y : Y) (P_Uhat : U → ℝ) : ℝ :=
  1 - ∑ u : U, posteriorU P_X P_UgX P_YgX y u * P_Uhat u

/-- Definitional unfolding of `posteriorGuessError`. -/
lemma posteriorGuessError_def [Fintype X] [Fintype U]
    (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (P_UgX : X → U → ℝ) (y : Y) (P_Uhat : U → ℝ) :
    posteriorGuessError P_X P_YgX P_UgX y P_Uhat =
      1 - ∑ u : U, posteriorU P_X P_UgX P_YgX y u * P_Uhat u := rfl

/-- Off-diagonal sum form of `posteriorGuessError` for normalized distributions when
$P_Y(y) > 0$. -/
lemma posteriorGuessError_eq_sum_ne [Fintype X] [Fintype U] [DecidableEq U]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ} {P_UgX : X → U → ℝ} {y : Y} {P_Uhat : U → ℝ}
    (hPX : IsProbDist P_X) (hPY : ∀ x y, 0 ≤ P_YgX x y)
    (hPU : IsDiscreteMarkovKernel P_UgX) (hy : 0 < marginalY P_X P_YgX y)
    (hUhat : IsProbDist P_Uhat) :
    posteriorGuessError P_X P_YgX P_UgX y P_Uhat =
      ∑ u : U, ∑ u' : U, if u ≠ u' then posteriorU P_X P_UgX P_YgX y u * P_Uhat u' else 0 := by
  rw [posteriorGuessError_def]
  exact one_sub_sum_mul_eq_sum_ne
    (isProbDist_posteriorU hPX hPY hPU hy).sum_eq_one hUhat.sum_eq_one

/-- Minimum prior probability of error equals $1 - \max_{u \in U} P_U(u)$. -/
lemma inf_priorGuessError_eq [Fintype X] [Fintype U] [Nonempty U]
    (P_X : X → ℝ) (P_UgX : X → U → ℝ) :
    sInf {e : ℝ | ∃ P_Uhat : U → ℝ, IsProbDist P_Uhat ∧ e = priorGuessError P_X P_UgX P_Uhat} =
      1 - Finset.univ.sup' Finset.univ_nonempty (marginalU P_X P_UgX) :=
  sInf_one_sub_sum_mul (marginalU P_X P_UgX)

/-- Minimum posterior probability of error equals $1 - \max_{u \in U} P_{U|Y=y}(u)$. -/
lemma inf_posteriorGuessError_eq [Fintype X] [Fintype U] [Nonempty U]
    (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (P_UgX : X → U → ℝ) (y : Y) :
    sInf {e : ℝ | ∃ P_Uhat : U → ℝ, IsProbDist P_Uhat ∧
        e = posteriorGuessError P_X P_YgX P_UgX y P_Uhat} =
      1 - Finset.univ.sup' Finset.univ_nonempty (posteriorU P_X P_UgX P_YgX y) :=
  sInf_one_sub_sum_mul (posteriorU P_X P_UgX P_YgX y)

/-- Single-attribute risk-averse guessing leakage $\Lambda_U(X \to y)$ defined as the logarithmic
ratio of optimal prior guessing error to optimal posterior guessing error. -/
def guessingLeakage [Fintype X] [Fintype U]
    (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (P_UgX : X → U → ℝ) (y : Y) : EReal :=
  ENNReal.log
    (ENNReal.ofReal (sInf {e : ℝ | ∃ P_Uhat : U → ℝ,
        IsProbDist P_Uhat ∧ e = priorGuessError P_X P_UgX P_Uhat}) /
      ENNReal.ofReal (sInf {e : ℝ | ∃ P_Uhat : U → ℝ,
        IsProbDist P_Uhat ∧ e = posteriorGuessError P_X P_YgX P_UgX y P_Uhat}))

/-- Definitional unfolding of `guessingLeakage`. -/
lemma guessingLeakage_def [Fintype X] [Fintype U]
    (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (P_UgX : X → U → ℝ) (y : Y) :
    guessingLeakage P_X P_YgX P_UgX y =
      ENNReal.log
        (ENNReal.ofReal (sInf {e : ℝ | ∃ P_Uhat : U → ℝ,
            IsProbDist P_Uhat ∧ e = priorGuessError P_X P_UgX P_Uhat}) /
          ENNReal.ofReal (sInf {e : ℝ | ∃ P_Uhat : U → ℝ,
            IsProbDist P_Uhat ∧ e = posteriorGuessError P_X P_YgX P_UgX y P_Uhat})) := rfl

/-- Closed-form expression $\Lambda_U(X \to y) =
\log((1 - \max_u P_U(u)) / (1 - \max_u P_{U|Y=y}(u)))$ for `guessingLeakage`. -/
@[simp]
lemma guessingLeakage_eq_log_one_sub_max [Fintype X] [Fintype U] [Nonempty U]
    (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (P_UgX : X → U → ℝ) (y : Y) :
    guessingLeakage P_X P_YgX P_UgX y =
      ENNReal.log
        (ENNReal.ofReal (1 - pMax (marginalU P_X P_UgX)) /
          ENNReal.ofReal (1 - pMax (posteriorU P_X P_UgX P_YgX y))) := by
  rw [guessingLeakage_def, inf_priorGuessError_eq, inf_posteriorGuessError_eq, pMax_def, pMax_def]

/-- Maximal guessing leakage $\Lambda_{P_{XY}}(X \to y) = \sup_{U : U - X - Y} \Lambda_U(X \to y)$
over all finite nonempty alphabets `Fin n` and discrete Markov kernels $P_{U|X}$. -/
def maxGuessingLeakage [Fintype X] (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (y : Y) : EReal :=
  ⨆ (n : ℕ) (_ : NeZero n)
    (P_UgX : {K : X → Fin n → ℝ // IsDiscreteMarkovKernel K}),
    guessingLeakage P_X P_YgX P_UgX.1 y

/-- Definitional unfolding of `maxGuessingLeakage`. -/
lemma maxGuessingLeakage_def [Fintype X] (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (y : Y) :
    maxGuessingLeakage P_X P_YgX y =
      ⨆ (n : ℕ) (_ : NeZero n)
        (P_UgX : {K : X → Fin n → ℝ // IsDiscreteMarkovKernel K}),
        guessingLeakage P_X P_YgX P_UgX.1 y := rfl

private lemma pMax_comp_equiv_op {U V : Type*} [Fintype U] [Nonempty U] [Fintype V] [Nonempty V]
    (f : U → ℝ) (e : U ≃ V) : pMax (fun v ↦ f (e.symm v)) = pMax f := by
  apply le_antisymm
  · rw [pMax_le_iff]
    intro v
    exact le_pMax f (e.symm v)
  · rw [pMax_le_iff]
    intro u
    simpa using le_pMax (fun v ↦ f (e.symm v)) (e u)

/-- Every single-attribute guessing leakage `guessingLeakage P_X P_YgX P_UgX y` on an arbitrary
finite nonempty type $U$ is bounded above by `maxGuessingLeakage P_X P_YgX y`. -/
lemma guessingLeakage_le_maxGuessingLeakage [Fintype X] [Fintype U] [Nonempty U]
    (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (y : Y)
    (P_UgX : X → U → ℝ) (hPU : IsDiscreteMarkovKernel P_UgX) :
    guessingLeakage P_X P_YgX P_UgX y ≤ maxGuessingLeakage P_X P_YgX y := by
  let n := Fintype.card U
  have hn : NeZero n := ⟨Fintype.card_ne_zero⟩
  let e : U ≃ Fin n := Fintype.equivFin U
  let Q : X → Fin n → ℝ := fun x i ↦ P_UgX x (e.symm i)
  have hQ : IsDiscreteMarkovKernel Q := by
    rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun x i ↦ hPU.nonneg x (e.symm i), fun x ↦ ?_⟩
    simpa [Q] using (Equiv.sum_comp e.symm (P_UgX x)).trans (hPU.sum_eq_one x)
  have hmarg_fun : marginalU P_X Q = fun i ↦ marginalU P_X P_UgX (e.symm i) := by
    ext i
    simp [Q, marginalU_apply]
  have hmarg : pMax (marginalU P_X Q) = pMax (marginalU P_X P_UgX) :=
    hmarg_fun ▸ pMax_comp_equiv_op (marginalU P_X P_UgX) e
  have hpost_fun :
      posteriorU P_X Q P_YgX y = fun i ↦ posteriorU P_X P_UgX P_YgX y (e.symm i) := by
    ext i
    simp [Q, posteriorU_apply]
  have hpost : pMax (posteriorU P_X Q P_YgX y) = pMax (posteriorU P_X P_UgX P_YgX y) :=
    hpost_fun ▸ pMax_comp_equiv_op (posteriorU P_X P_UgX P_YgX y) e
  have hguess : guessingLeakage P_X P_YgX P_UgX y = guessingLeakage P_X P_YgX Q y := by
    rw [guessingLeakage_eq_log_one_sub_max, guessingLeakage_eq_log_one_sub_max, hmarg, hpost]
  rw [hguess, maxGuessingLeakage_def]
  exact le_iSup_of_le n (le_iSup_of_le hn (le_iSup_of_le ⟨Q, hQ⟩ le_rfl))

/-- Equivalence between `maxGuessingLeakage` and the supremum over arbitrary finite nonempty types
`U : Type` and discrete Markov kernels $P_{U|X}$. -/
theorem maxGuessingLeakage_eq_iSup_type [Fintype X]
    (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (y : Y) :
    maxGuessingLeakage P_X P_YgX y =
      ⨆ (U : Type) (_ : Fintype U) (_ : Nonempty U)
        (P_UgX : {K : X → U → ℝ // IsDiscreteMarkovKernel K}),
        guessingLeakage P_X P_YgX P_UgX.1 y := by
  apply le_antisymm
  · rw [maxGuessingLeakage_def]
    exact iSup_le fun n ↦ iSup_le fun _ ↦ iSup_le fun P_UgX ↦
      le_iSup_of_le (Fin n) (le_iSup_of_le inferInstance
        (le_iSup_of_le inferInstance (le_iSup_of_le P_UgX le_rfl)))
  · exact iSup_le fun U ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun P_UgX ↦
      guessingLeakage_le_maxGuessingLeakage P_X P_YgX y P_UgX.1 P_UgX.2

/-- Binary attribute construction realizing logarithmic ratio of linear expectations bounded by
$1 / 2$. -/
lemma guessingLeakage_fin_two_of_le_half [Fintype X]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : IsProbDist P_X) (hPY : ∀ x y, 0 ≤ P_YgX x y)
    {y : Y} (hy : 0 < marginalY P_X P_YgX y)
    (f : X → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf_half : ∀ x, f x ≤ 1 / 2) :
    ∃ P_UgX : X → Fin 2 → ℝ, IsDiscreteMarkovKernel P_UgX ∧
      guessingLeakage P_X P_YgX P_UgX y =
        ENNReal.log (ENNReal.ofReal (∑ x : X, P_X x * f x) /
          ENNReal.ofReal (∑ x : X, posterior P_X P_YgX y x * f x)) := by
  let P_UgX : X → Fin 2 → ℝ := fun x u ↦ if u = 0 then f x else 1 - f x
  have hPU : IsDiscreteMarkovKernel P_UgX := by
    rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun x u ↦ ?_, fun x ↦ by simp [P_UgX, Fin.sum_univ_two]⟩
    fin_cases u
    · simp [P_UgX, hf0 x]
    · simp [P_UgX]
      linarith [hf_half x]
  have hmarg0 : marginalU P_X P_UgX 0 = ∑ x : X, P_X x * f x := by
    simp [marginalU_apply, P_UgX]
  have hpM : 1 - pMax (marginalU P_X P_UgX) = ∑ x : X, P_X x * f x := by
    rw [← hmarg0]
    refine one_sub_pMax_fin_two
      (by simpa [Fin.sum_univ_two] using (isProbDist_marginalU hPX hPU).sum_eq_one) ?_
    rw [hmarg0]
    calc ∑ x : X, P_X x * f x ≤ ∑ x : X, P_X x * (1 / 2) :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hf_half x) (hPX.nonneg x)
      _ = 1 / 2 := by rw [← Finset.sum_mul, hPX.sum_eq_one, one_mul]
  have hpost0 : posteriorU P_X P_UgX P_YgX y 0 = ∑ x : X, posterior P_X P_YgX y x * f x := by
    rw [posteriorU_eq_sum_posterior_mul]
    simp [P_UgX]
  have hpP : 1 - pMax (posteriorU P_X P_UgX P_YgX y) = ∑ x : X, posterior P_X P_YgX y x * f x := by
    rw [← hpost0]
    refine one_sub_pMax_fin_two
      (by simpa [Fin.sum_univ_two] using (isProbDist_posteriorU hPX hPY hPU hy).sum_eq_one) ?_
    rw [hpost0]
    calc ∑ x : X, posterior P_X P_YgX y x * f x
        ≤ ∑ x : X, posterior P_X P_YgX y x * (1 / 2) :=
          Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left (hf_half x) (posterior_nonneg hPX.nonneg hPY y x)
      _ = 1 / 2 := by
          rw [← Finset.sum_mul, (isProbDist_posterior hPX.nonneg hPY hy).sum_eq_one, one_mul]
  exact ⟨P_UgX, hPU, by rw [guessingLeakage_eq_log_one_sub_max, hpM, hpP]⟩

/-- For any prior $P_X$ and nonnegative kernel $P_{Y|X}$, if $P_Y(y) > 0$ then
`0 ≤ maxGuessingLeakage P_X P_YgX y`. -/
lemma maxGuessingLeakage_nonneg [Fintype X]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : IsProbDist P_X) (hPY : ∀ x y, 0 ≤ P_YgX x y)
    {y : Y} (hy : 0 < marginalY P_X P_YgX y) :
    0 ≤ maxGuessingLeakage P_X P_YgX y := by
  obtain ⟨Q, hQ, hguess⟩ := guessingLeakage_fin_two_of_le_half hPX hPY hy
    (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num) (fun _ ↦ le_rfl)
  have h1 : (∑ x : X, P_X x * (1 / 2 : ℝ)) = 1 / 2 := by
    rw [← Finset.sum_mul, hPX.sum_eq_one, one_mul]
  have h2 : (∑ x : X, posterior P_X P_YgX y x * (1 / 2 : ℝ)) = 1 / 2 := by
    rw [← Finset.sum_mul, (isProbDist_posterior hPX.nonneg hPY hy).sum_eq_one, one_mul]
  rw [h1, h2, ENNReal.div_self (ENNReal.ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top,
    ENNReal.log_one] at hguess
  exact hguess ▸ guessingLeakage_le_maxGuessingLeakage P_X P_YgX y Q hQ

end GuessingFramework

section OperationalizationTheorem

variable {U X Y : Type*}

private lemma ennreal_div_le_of_le_mul {a b c : ℝ≥0∞} (hb : b ≠ ⊤) (h : a ≤ c * b) :
    a / b ≤ c := by
  by_cases hb0 : b = 0
  · rw [hb0, mul_zero, le_zero_iff] at h
    simp [h, hb0]
  · exact (ENNReal.div_le_iff_le_mul (Or.inl hb0) (Or.inl hb)).mpr h

private lemma neg_infoDensity_eq_log_prior_div_posterior [Fintype X]
    {P_X : X → ℝ} (P_YgX : X → Y → ℝ) (y : Y) {x : X} (hx : 0 < P_X x) :
    -infoDensity P_X P_YgX x y =
      ENNReal.log (ENNReal.ofReal (P_X x) / ENNReal.ofReal (posterior P_X P_YgX y x)) := by
  rw [infoDensity_def, ← ENNReal.log_inv,
    ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inl (ENNReal.ofReal_pos.mpr hx).ne')]

private lemma guessingLeakage_le_of_prior_le_mul_posterior [Fintype X] [Fintype U] [Nonempty U]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : IsProbDist P_X) (hPY : ∀ x y, 0 ≤ P_YgX x y)
    {y : Y} (hy : 0 < marginalY P_X P_YgX y)
    (P_UgX : X → U → ℝ) (hPU : IsDiscreteMarkovKernel P_UgX)
    {r : ℝ} (hr : 0 ≤ r) (hle : ∀ x : X, P_X x ≤ r * posterior P_X P_YgX y x) :
    guessingLeakage P_X P_YgX P_UgX y ≤ ENNReal.log (ENNReal.ofReal r) := by
  classical
  rw [guessingLeakage_eq_log_one_sub_max]
  refine ENNReal.log_le_log (ennreal_div_le_of_le_mul ENNReal.ofReal_ne_top ?_)
  obtain ⟨u₂, _, hu₂⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (posteriorU P_X P_UgX P_YgX y)
  have hU_le : ∀ u : U, marginalU P_X P_UgX u ≤ r * posteriorU P_X P_UgX P_YgX y u := fun u ↦ by
    rw [marginalU_apply, posteriorU_eq_sum_posterior_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    calc P_X x * P_UgX x u ≤ (r * posterior P_X P_YgX y x) * P_UgX x u :=
          mul_le_mul_of_nonneg_right (hle x) (hPU.nonneg x u)
      _ = r * (posterior P_X P_YgX y x * P_UgX x u) := by ring
  have hineq : 1 - pMax (marginalU P_X P_UgX) ≤
      r * (1 - pMax (posteriorU P_X P_UgX P_YgX y)) := by
    calc 1 - pMax (marginalU P_X P_UgX)
        ≤ 1 - marginalU P_X P_UgX u₂ := sub_le_sub_left (le_pMax (marginalU P_X P_UgX) u₂) 1
      _ = ∑ u ∈ Finset.univ.erase u₂, marginalU P_X P_UgX u :=
          (sum_erase_eq_one_sub (isProbDist_marginalU hPX hPU).sum_eq_one u₂).symm
      _ ≤ ∑ u ∈ Finset.univ.erase u₂, r * posteriorU P_X P_UgX P_YgX y u :=
          Finset.sum_le_sum fun u _ ↦ hU_le u
      _ = r * ∑ u ∈ Finset.univ.erase u₂, posteriorU P_X P_UgX P_YgX y u :=
          (Finset.mul_sum (Finset.univ.erase u₂) (posteriorU P_X P_UgX P_YgX y) r).symm
      _ = r * (1 - pMax (posteriorU P_X P_UgX P_YgX y)) := by
          rw [sum_erase_eq_one_sub (isProbDist_posteriorU hPX hPY hPU hy).sum_eq_one u₂,
            pMax_def, hu₂]
  rw [← ENNReal.ofReal_mul hr]
  exact ENNReal.ofReal_le_ofReal hineq

private lemma pMax_witness_eq_one_sub [Fintype X] [DecidableEq X]
    {f : X → ℝ} (hf_sum : ∑ x : X, f x = 1) (x₀ : X) {k : ℕ}
    (hle : f x₀ / (k : ℝ) ≤ 1 - f x₀) :
    pMax (fun u : Fin (k + 1) ↦ ∑ x : X, f x *
      if x = x₀ then (if u = Fin.last k then 0 else 1 / (k : ℝ))
      else (if u = Fin.last k then 1 else 0)) = 1 - f x₀ := by
  let g : Fin (k + 1) → ℝ := fun u ↦ ∑ x : X, f x *
    if x = x₀ then (if u = Fin.last k then 0 else 1 / (k : ℝ))
    else (if u = Fin.last k then 1 else 0)
  have hlast : g (Fin.last k) = 1 - f x₀ := by
    dsimp [g]
    rw [← sum_mul_ite_ne_eq_one_sub hf_sum x₀]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x = x₀
    · simp [hx]
    · simp [hx]
  change pMax g = 1 - f x₀
  apply le_antisymm _ (hlast ▸ le_pMax g (Fin.last k))
  rw [pMax_le_iff]
  refine Fin.lastCases (by rw [hlast]) fun j ↦ ?_
  have hj : g j.castSucc = f x₀ / (k : ℝ) := by
    simp [g, Fin.castSucc_ne_last, div_eq_mul_inv]
  exact hj ▸ hle

private lemma neg_infoDensity_le_guessingLeakage_witness [Fintype X]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : IsProbDist P_X) (hPY : ∀ x y, 0 ≤ P_YgX x y)
    {y : Y} (hy : 0 < marginalY P_X P_YgX y)
    (x₀ : X) (hx₀_pos : 0 < P_X x₀) (hx₀_lt1 : P_X x₀ < 1)
    (hpost_lt1 : posterior P_X P_YgX y x₀ < 1) :
    -infoDensity P_X P_YgX x₀ y ≤ maxGuessingLeakage P_X P_YgX y := by
  classical
  have hpost_nn : 0 ≤ posterior P_X P_YgX y x₀ := posterior_nonneg hPX.nonneg hPY y x₀
  obtain ⟨k, hk_gt⟩ := exists_nat_gt
    (max (P_X x₀ / (1 - P_X x₀)) (posterior P_X P_YgX y x₀ / (1 - posterior P_X P_YgX y x₀)))
  have hmax_nn : 0 ≤ max (P_X x₀ / (1 - P_X x₀))
      (posterior P_X P_YgX y x₀ / (1 - posterior P_X P_YgX y x₀)) :=
    le_max_of_le_left (div_nonneg hx₀_pos.le (sub_pos.mpr hx₀_lt1).le)
  have hk_pos : (0 : ℝ) < k := lt_of_le_of_lt hmax_nn hk_gt
  have hk_prior : P_X x₀ / (k : ℝ) ≤ 1 - P_X x₀ := (div_le_iff₀ hk_pos).mpr (by
    linarith [(div_lt_iff₀ (sub_pos.mpr hx₀_lt1)).mp ((le_max_left _ _).trans_lt hk_gt)])
  have hk_post : posterior P_X P_YgX y x₀ / (k : ℝ) ≤ 1 - posterior P_X P_YgX y x₀ :=
    (div_le_iff₀ hk_pos).mpr (by
      linarith [(div_lt_iff₀ (sub_pos.mpr hpost_lt1)).mp ((le_max_right _ _).trans_lt hk_gt)])
  let Q : X → Fin (k + 1) → ℝ := fun x u ↦
    if x = x₀ then (if u = Fin.last k then 0 else 1 / (k : ℝ))
    else (if u = Fin.last k then 1 else 0)
  have hQ : IsDiscreteMarkovKernel Q := by
    rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun x u ↦ ?_, fun x ↦ ?_⟩
    · dsimp [Q]
      by_cases hx : x = x₀
      · rw [ite_eq_left hx]
        by_cases hu : u = Fin.last k
        · rw [ite_eq_left hu]
        · rw [ite_eq_right hu]
          positivity
      · rw [ite_eq_right hx]
        by_cases hu : u = Fin.last k
        · rw [ite_eq_left hu]
          positivity
        · rw [ite_eq_right hu]
    · rw [Fin.sum_univ_castSucc]
      by_cases hx : x = x₀
      · subst hx
        simp only [Q, ↓reduceIte, Fin.castSucc_ne_last, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul, add_zero]
        exact mul_one_div_cancel hk_pos.ne'
      · simp [Q, hx, Fin.castSucc_ne_last]
  have hpMax_marg : pMax (marginalU P_X Q) = 1 - P_X x₀ := by
    simpa [marginalU_def, Q] using pMax_witness_eq_one_sub hPX.sum_eq_one x₀ hk_prior
  have hpMax_post : pMax (posteriorU P_X Q P_YgX y) = 1 - posterior P_X P_YgX y x₀ := by
    have heq : posteriorU P_X Q P_YgX y = fun u ↦ ∑ x : X, posterior P_X P_YgX y x * Q x u := by
      ext u
      exact posteriorU_eq_sum_posterior_mul P_X Q P_YgX y u
    rw [heq]
    exact pMax_witness_eq_one_sub (isProbDist_posterior hPX.nonneg hPY hy).sum_eq_one x₀ hk_post
  have hguess : guessingLeakage P_X P_YgX Q y = -infoDensity P_X P_YgX x₀ y := by
    rw [guessingLeakage_eq_log_one_sub_max, hpMax_marg, hpMax_post,
      neg_infoDensity_eq_log_prior_div_posterior P_YgX y hx₀_pos]
    ring_nf
  exact hguess ▸ guessingLeakage_le_maxGuessingLeakage P_X P_YgX y Q hQ

/-- Operationalization of minimum information density: for any prior $P_X$, nonnegative kernel
$P_{Y|X}$, and outcome $y \in Y$ with $P_Y(y) > 0$, `maxGuessingLeakage P_X P_YgX y` equals the
supremum of $-i(x; y)$ over $x \in \mathrm{supp}(P_X)$. -/
theorem maxGuessingLeakage_eq_sup_neg_infoDensity [Fintype X]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : IsProbDist P_X) (hPY : ∀ x y, 0 ≤ P_YgX x y)
    {y : Y} (hy : 0 < marginalY P_X P_YgX y) :
    maxGuessingLeakage P_X P_YgX y =
      (Finset.univ.filter (fun x : X ↦ 0 < P_X x)).sup'
        (by
          obtain ⟨x, hx⟩ := hPX.exists_pos
          exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩)
        fun x ↦ -infoDensity P_X P_YgX x y := by
  classical
  let supp : Finset X := Finset.univ.filter (fun x : X ↦ 0 < P_X x)
  have hsupp : supp.Nonempty := by
    obtain ⟨x, hx⟩ := hPX.exists_pos
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ :=
    Finset.exists_mem_eq_sup' hsupp (fun x ↦ -infoDensity P_X P_YgX x y)
  have hx₀_pos : 0 < P_X x₀ := (Finset.mem_filter.mp hx₀_mem).2
  apply le_antisymm
  · rw [maxGuessingLeakage_def]
    refine iSup_le fun n ↦ iSup_le fun _ ↦ iSup_le fun P_UgX ↦ ?_
    change guessingLeakage P_X P_YgX P_UgX.1 y ≤ supp.sup' hsupp _
    by_cases hLtop : supp.sup' hsupp (fun x ↦ -infoDensity P_X P_YgX x y) = ⊤
    · rw [hLtop]
      exact le_top
    · have hpost₀_ne : posterior P_X P_YgX y x₀ ≠ 0 := fun h0 ↦
        hLtop (by rw [hx₀_eq, neg_infoDensity_eq_log_prior_div_posterior P_YgX y hx₀_pos, h0,
          ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_pos.mpr hx₀_pos).ne',
          ENNReal.log_top])
      have hpost₀_pos : 0 < posterior P_X P_YgX y x₀ :=
        lt_of_le_of_ne (posterior_nonneg hPX.nonneg hPY y x₀) (Ne.symm hpost₀_ne)
      let r : ℝ := P_X x₀ / posterior P_X P_YgX y x₀
      have hr_pos : 0 < r := div_pos hx₀_pos hpost₀_pos
      have hr_log : ENNReal.log (ENNReal.ofReal r) = -infoDensity P_X P_YgX x₀ y := by
        rw [neg_infoDensity_eq_log_prior_div_posterior P_YgX y hx₀_pos,
          ENNReal.ofReal_div_of_pos hpost₀_pos]
      have hle_all : ∀ x : X, P_X x ≤ r * posterior P_X P_YgX y x := fun x ↦ by
        rcases eq_or_lt_of_le (hPX.nonneg x) with hx0 | hxpos
        · rw [← hx0]
          exact mul_nonneg hr_pos.le (posterior_nonneg hPX.nonneg hPY y x)
        · have hle_L : -infoDensity P_X P_YgX x y ≤ ENNReal.log (ENNReal.ofReal r) :=
            hr_log.symm ▸ hx₀_eq ▸ Finset.le_sup' (fun z ↦ -infoDensity P_X P_YgX z y)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxpos⟩)
          rw [neg_infoDensity_eq_log_prior_div_posterior P_YgX y hxpos,
            ENNReal.log_le_log_iff] at hle_L
          have hpost_ne : posterior P_X P_YgX y x ≠ 0 := fun h0 ↦ by
            rw [h0, ENNReal.ofReal_zero,
              ENNReal.div_zero (ENNReal.ofReal_pos.mpr hxpos).ne', top_le_iff] at hle_L
            exact ENNReal.ofReal_ne_top hle_L
          have hpost_pos : 0 < posterior P_X P_YgX y x :=
            lt_of_le_of_ne (posterior_nonneg hPX.nonneg hPY y x) (Ne.symm hpost_ne)
          rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hpost_pos).ne')
            (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hr_pos.le,
            ENNReal.ofReal_le_ofReal_iff (mul_nonneg hr_pos.le hpost_pos.le)] at hle_L
          exact hle_L
      rw [hx₀_eq, ← hr_log]
      exact guessingLeakage_le_of_prior_le_mul_posterior
        hPX hPY hy P_UgX.1 P_UgX.2 hr_pos.le hle_all
  · change supp.sup' hsupp _ ≤ maxGuessingLeakage P_X P_YgX y
    rw [hx₀_eq]
    rcases eq_or_lt_of_le (hPX.le_one x₀) with hx1 | hxlt1
    · have hpost1 : posterior P_X P_YgX y x₀ = 1 := by
        have hsum_erase : ∑ z ∈ Finset.univ.erase x₀, P_X z = 0 := by
          linarith [sum_erase_eq_one_sub hPX.sum_eq_one x₀]
        have hzero_off : ∀ x ∈ Finset.univ.erase x₀, posterior P_X P_YgX y x = 0 := fun x hx ↦
          posterior_eq_zero_of_prior_zero P_X P_YgX y
            ((Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ hPX.nonneg z).mp hsum_erase x hx)
        linarith [sum_erase_eq_one_sub (isProbDist_posterior hPX.nonneg hPY hy).sum_eq_one x₀,
          Finset.sum_eq_zero hzero_off]
      rw [neg_infoDensity_eq_log_prior_div_posterior P_YgX y hx₀_pos, hx1, hpost1]
      simp [maxGuessingLeakage_nonneg hPX hPY hy]
    · have hpost_lt1 : posterior P_X P_YgX y x₀ < 1 := by
        by_contra! hge1
        have hpost1 : posterior P_X P_YgX y x₀ = 1 :=
          le_antisymm ((isProbDist_posterior hPX.nonneg hPY hy).le_one x₀) hge1
        obtain ⟨x₁, hx₁_erase, hx₁_pos⟩ : ∃ x₁ ∈ Finset.univ.erase x₀, 0 < P_X x₁ := by
          by_contra! hle0
          have hzero : ∑ z ∈ Finset.univ.erase x₀, P_X z = 0 :=
            Finset.sum_eq_zero fun z hz ↦ le_antisymm (hle0 z hz) (hPX.nonneg z)
          linarith [sum_erase_eq_one_sub hPX.sum_eq_one x₀]
        have hsum_post_erase : ∑ z ∈ Finset.univ.erase x₀, posterior P_X P_YgX y z = 0 := by
          linarith [sum_erase_eq_one_sub (isProbDist_posterior hPX.nonneg hPY hy).sum_eq_one x₀]
        have hpost_x₁ : posterior P_X P_YgX y x₁ = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
            (isProbDist_posterior hPX.nonneg hPY hy).nonneg z).mp hsum_post_erase x₁ hx₁_erase
        have hle_top : (⊤ : EReal) ≤ -infoDensity P_X P_YgX x₀ y := by
          have htop_x₁ : -infoDensity P_X P_YgX x₁ y = ⊤ := by
            rw [neg_infoDensity_eq_log_prior_div_posterior P_YgX y hx₁_pos, hpost_x₁,
              ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_pos.mpr hx₁_pos).ne',
              ENNReal.log_top]
          exact htop_x₁ ▸ hx₀_eq ▸ Finset.le_sup' (fun z ↦ -infoDensity P_X P_YgX z y)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ x₁, hx₁_pos⟩)
        rw [neg_infoDensity_eq_log_prior_div_posterior P_YgX y hx₀_pos, hpost1, ENNReal.ofReal_one,
          div_one, ENNReal.log_ofReal_of_pos hx₀_pos, top_le_iff] at hle_top
        exact EReal.coe_ne_top _ hle_top
      exact neg_infoDensity_le_guessingLeakage_witness hPX hPY hy x₀ hx₀_pos hxlt1 hpost_lt1

private lemma neg_inf'_ereal {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → EReal) :
    -(s.inf' hs f) = s.sup' hs fun i ↦ -f i := by
  apply le_antisymm
  · rw [EReal.neg_le]
    exact Finset.le_inf' hs f fun i hi ↦ (EReal.neg_le).mp (Finset.le_sup' (fun j ↦ -f j) hi)
  · exact Finset.sup'_le hs _ fun i hi ↦ EReal.neg_le_neg_iff.mpr (Finset.inf'_le f hi)

/-- Under full prior support $\forall x, 0 < P_X(x)$, `maxGuessingLeakage P_X P_YgX y` equals
$-\min_{x \in X} i(x; y)$. -/
theorem maxGuessingLeakage_eq_neg_minInfoDensity [Fintype X] [Nonempty X]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : IsProbDist P_X) (hsupp : ∀ x : X, 0 < P_X x) (hPY : ∀ x y, 0 ≤ P_YgX x y)
    {y : Y} (hy : 0 < marginalY P_X P_YgX y) :
    maxGuessingLeakage P_X P_YgX y = -minInfoDensity P_X P_YgX y := by
  classical
  rw [maxGuessingLeakage_eq_sup_neg_infoDensity hPX hPY hy, minInfoDensity_def,
    neg_inf'_ereal Finset.univ Finset.univ_nonempty]
  exact Finset.sup'_congr _ (Finset.filter_eq_self.mpr fun x _ ↦ hsupp x) fun _ _ ↦ rfl

/-- Under full prior support $\forall x, 0 < P_X(x)$, lower bounding $\min_{x \in X} i(x; y)$ by
$-\varepsilon$ is equivalent to upper bounding `maxGuessingLeakage P_X P_YgX y` by $\varepsilon$. -/
theorem neg_le_minInfoDensity_iff_maxGuessingLeakage_le [Fintype X] [Nonempty X]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : IsProbDist P_X) (hsupp : ∀ x : X, 0 < P_X x)
    (hPY : ∀ x y, 0 ≤ P_YgX x y) {y : Y} (hy : 0 < marginalY P_X P_YgX y) (ε : ℝ) :
    -(ε : EReal) ≤ minInfoDensity P_X P_YgX y ↔ maxGuessingLeakage P_X P_YgX y ≤ (ε : EReal) := by
  rw [maxGuessingLeakage_eq_neg_minInfoDensity hPX hsupp hPY hy, EReal.neg_le]

/-- Under full prior support $\forall x, 0 < P_X(x)$, $(\varepsilon_l, \varepsilon_u)$-ALIP is
equivalent to simultaneously bounding $\Lambda_{P_{XY}}(X \to y) \le \varepsilon_l$ and
$\ell(X \to y) \le \varepsilon_u$ across all outcomes $y$ with $P_Y(y) > 0$. -/
theorem isALIP_iff_maxGuessingLeakage_and_isPML [Fintype X] [Nonempty X]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : IsProbDist P_X) (hsupp : ∀ x : X, 0 < P_X x)
    (hPY : ∀ x y, 0 ≤ P_YgX x y) (ε_l ε_u : ℝ) :
    IsALIP P_X P_YgX ε_l ε_u ↔
      (∀ y : Y, 0 < marginalY P_X P_YgX y → maxGuessingLeakage P_X P_YgX y ≤ (ε_l : EReal)) ∧
        IsPML P_X P_YgX hPX ε_u := by
  rw [isALIP_iff]
  simp_rw [imp_and]
  rw [forall_and, isALIP_upper_iff_isPML hPX hsupp ε_u]
  refine and_congr_left' ?_
  exact forall₂_congr fun y hy ↦
    neg_le_minInfoDensity_iff_maxGuessingLeakage_le hPX hsupp hPY hy ε_l

end OperationalizationTheorem

end Papers.arxiv_2402_12967
