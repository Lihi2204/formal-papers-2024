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

public import Papers.arxiv_2402_12967.InformationDensityBounds

/-!
# Privacy Mechanism Design under ALIP and PML

This module formalizes the privacy mechanism design results from Section IV of Grosse, Saeidian,
Sadeghi, Oechtering, and Skoglund, *"Quantifying Privacy via Information Density"*
(`arXiv:2402.12967v1`):

1. **Feasible-set and optimality equivalence between ALIP and PML**: in the high-privacy regime
   $\varepsilon_u < \log(1 / (1 - p_{\min}(P_X)))$ with
   $\varepsilon_l \ge \varepsilon_l(\varepsilon_u)$, a discrete Markov kernel satisfies
   $(\varepsilon_l, \varepsilon_u)$-ALIP if and only if it satisfies $\varepsilon_u$-PML
   (`isALIP_iff_isPML`), and therefore optimal mechanisms coincide for every utility functional
   (`isOptimalALIP_iff_isOptimalPML`).
2. **Closed-form high-privacy optimal mechanism**: `highPrivacyOptimalMechanism P_X ε_u`, its
   Markov kernel validity, marginal preservation (`marginalY_highPrivacyOptimalMechanism`),
   $\varepsilon_u$-PML and $(\varepsilon_l, \varepsilon_u)$-ALIP guarantees, tightness at $p_{\min}$
   (`minInfoDensity_highPrivacyOptimalMechanism_eq`), and binary randomized-response correspondence
   (`highPrivacyOptimalMechanism_binaryUniformPrior_flip_eq_binaryRandomizedResponse`).
3. **Sub-convex utility optimality**: sublinear column functionals `IsSublinearUtility`,
   sub-convex mechanism utilities `subconvexUtility` (instantiated on Bayes decision utilities
   `isSublinearUtility_bayesDecision`), extremal cone decomposition in the high-privacy PML regime
   (`grosse_saeidian_oechtering_optPML`), and optimality under $(\varepsilon_l, \varepsilon_u)$-ALIP
   (`isOptimalALIP_highPrivacyOptimalMechanism`).

## Main declarations

- `Papers.arxiv_2402_12967.isALIP_iff_isPML`,
  `Papers.arxiv_2402_12967.IsOptimalMechanism`,
  `Papers.arxiv_2402_12967.expectedUtility`,
  `Papers.arxiv_2402_12967.isOptimalALIP_iff_isOptimalPML`: equivalence of $(\varepsilon_l,
  \varepsilon_u)$-ALIP and $\varepsilon_u$-PML optimality in the high-privacy regime.
- `Papers.arxiv_2402_12967.highPrivacyOptimalMechanism`,
  `Papers.arxiv_2402_12967.isDiscreteMarkovKernel_highPrivacyOptimalMechanism`,
  `Papers.arxiv_2402_12967.isPML_highPrivacyOptimalMechanism`,
  `Papers.arxiv_2402_12967.isALIP_highPrivacyOptimalMechanism`: closed-form high-privacy
  mechanism and its privacy and tightness properties.
- `Papers.arxiv_2402_12967.IsSublinearUtility`,
  `Papers.arxiv_2402_12967.subconvexUtility`,
  `Papers.arxiv_2402_12967.grosse_saeidian_oechtering_optPML`,
  `Papers.arxiv_2402_12967.isOptimalALIP_highPrivacyOptimalMechanism`: optimality of the
  closed-form mechanism for sub-convex utilities under $\varepsilon_u$-PML and
  $(\varepsilon_l, \varepsilon_u)$-ALIP.

## Source correspondence

From `sections/mechdesign.tex` (`arXiv:2402.12967v1`):

- `\label{prop:optimalPML}`: `isALIP_iff_isPML_of_exp_lt`, `isALIP_iff_isPML`,
  `IsOptimalMechanism`, `expectedUtility`, `isOptimalALIP_iff_isOptimalPML_of_exp_lt`,
  `isOptimalALIP_iff_isOptimalPML`.
- `\label{corr:optMech}`, `\label{eq:optPMLsubconvex}`: `highPrivacyOptimalMechanism`,
  `isDiscreteMarkovKernel_highPrivacyOptimalMechanism`, `isPML_highPrivacyOptimalMechanism`,
  `isALIP_highPrivacyOptimalMechanism`, `minInfoDensity_highPrivacyOptimalMechanism_eq`,
  `IsSublinearUtility`, `subconvexUtility`, `isSublinearUtility_bayesDecision`,
  `grosse_saeidian_oechtering_optPML`, `isOptimalALIP_highPrivacyOptimalMechanism`.
- `sections/newrelations.tex`, `\label{ex:binaryuniform}`:
  `highPrivacyOptimalMechanism_binaryUniformPrior_flip_eq_binaryRandomizedResponse`.

## Formalization notes

- In `sections/mechdesign.tex` (`arXiv:2402.12967v1`), Proposition 3
  (`prop:optimalPML`) and Corollary 4 (`corr:optMech`) state the high-privacy condition as
  $\epsilon_u < \frac{1}{1 - p_{\min}}$ rather than $\epsilon_u < \log \frac{1}{1 - p_{\min}}$.
  For $\log \frac{1}{1 - p_{\min}} \le \epsilon_u < \frac{1}{1 - p_{\min}}$,
  $1 - e^{\epsilon_u}(1 - p_{\min}) \le 0$ so $\epsilon_l(\epsilon_u)$ is undefined in $\mathbb{R}$
  and $\epsilon_u$-PML mechanisms can assign zero transition probabilities (failing
  $(\epsilon_l, \epsilon_u)$-ALIP for every finite $\epsilon_l \in \mathbb{R}$, as witnessed by the
  identity kernel under a uniform binary prior at $\epsilon_u = \ln 2 < 2$; see
  `BoundaryCounterexamples.lean`).
  Accordingly, `isOptimalALIP_iff_isOptimalPML` and `isOptimalALIP_highPrivacyOptimalMechanism`
  require the exact high-privacy condition $\varepsilon_u < \log(1 / (1 - p_{\min}(P_X)))$.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open ProbabilityTheory InformationTheory

namespace Papers.arxiv_2402_12967

section MechanismOptimalityEquivalence

variable {X Y : Type*}

/-- Feasible-set equivalence between $(\varepsilon_l, \varepsilon_u)$-ALIP and $\varepsilon_u$-PML
under full prior support when $e^{\varepsilon_u}(1 - p_{\min}(P_X)) < 1$ and
$\varepsilon_l(p_{\min}(P_X), \varepsilon_u) \le \varepsilon_l$. -/
theorem isALIP_iff_isPML_of_exp_lt [Fintype X] [Nonempty X] [Fintype Y]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ} {ε_l ε_u : ℝ}
    (hPX : IsProbDist P_X) (hsupp : ∀ x : X, 0 < P_X x)
    (hPY : IsDiscreteMarkovKernel P_YgX)
    (hden : Real.exp ε_u * (1 - pMin P_X) < 1)
    (hεl : epsL (pMin P_X) ε_u ≤ ε_l) :
    IsALIP P_X P_YgX ε_l ε_u ↔ IsPML P_X P_YgX hPX ε_u :=
  ⟨fun hALIP ↦ hALIP.isPML hPX,
    fun hPML ↦ (isALIP_of_isPML_of_exp_lt hPX hsupp hPY hden hPML).mono hεl le_rfl⟩

/-- Feasible-set equivalence between $(\varepsilon_l, \varepsilon_u)$-ALIP and $\varepsilon_u$-PML
under full prior support on a finite nontrivial alphabet $X$ in the high-privacy regime
$\varepsilon_u < \log(1 / (1 - p_{\min}(P_X)))$ with
$\varepsilon_l(p_{\min}(P_X), \varepsilon_u) \le \varepsilon_l$. -/
theorem isALIP_iff_isPML [Fintype X] [Nontrivial X] [Fintype Y]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ} {ε_l ε_u : ℝ}
    (hPX : IsProbDist P_X) (hsupp : ∀ x : X, 0 < P_X x)
    (hPY : IsDiscreteMarkovKernel P_YgX)
    (hεu : ε_u < Real.log (1 / (1 - pMin P_X)))
    (hεl : epsL (pMin P_X) ε_u ≤ ε_l) :
    IsALIP P_X P_YgX ε_l ε_u ↔ IsPML P_X P_YgX hPX ε_u :=
  ⟨fun hALIP ↦ hALIP.isPML hPX,
    fun hPML ↦ (isALIP_of_isPML hPX hsupp hPY hεu hPML).mono hεl le_rfl⟩

/-- Optimality predicate for a discrete Markov kernel `P_star` maximizing utility functional `U`
subject to privacy constraint `Spec`. -/
def IsOptimalMechanism [Fintype Y] (U : (X → Y → ℝ) → ℝ)
    (Spec : (X → Y → ℝ) → Prop) (P_star : X → Y → ℝ) : Prop :=
  IsDiscreteMarkovKernel P_star ∧ Spec P_star ∧
    ∀ Q : X → Y → ℝ, IsDiscreteMarkovKernel Q → Spec Q → U Q ≤ U P_star

/-- Definitional unfolding of `IsOptimalMechanism`. -/
lemma isOptimalMechanism_def [Fintype Y] (U : (X → Y → ℝ) → ℝ)
    (Spec : (X → Y → ℝ) → Prop) (P_star : X → Y → ℝ) :
    IsOptimalMechanism U Spec P_star =
      (IsDiscreteMarkovKernel P_star ∧ Spec P_star ∧
        ∀ Q : X → Y → ℝ, IsDiscreteMarkovKernel Q → Spec Q → U Q ≤ U P_star) := rfl

/-- Expected utility $\sum_{x \in X} \sum_{y \in Y} P_X(x) P_{Y|X}(y \mid x) u(x, y)$ of a
mechanism with respect to a realization-level utility function $u : X \to Y \to \mathbb{R}$. -/
def expectedUtility [Fintype X] [Fintype Y]
    (P_X : X → ℝ) (u : X → Y → ℝ) (P_YgX : X → Y → ℝ) : ℝ :=
  ∑ x : X, ∑ y : Y, P_X x * P_YgX x y * u x y

/-- Definitional unfolding of `expectedUtility`. -/
lemma expectedUtility_def [Fintype X] [Fintype Y]
    (P_X : X → ℝ) (u : X → Y → ℝ) (P_YgX : X → Y → ℝ) :
    expectedUtility P_X u P_YgX = ∑ x : X, ∑ y : Y, P_X x * P_YgX x y * u x y := rfl

/-- Optimality equivalence between $(\varepsilon_l, \varepsilon_u)$-ALIP and $\varepsilon_u$-PML
under $e^{\varepsilon_u}(1 - p_{\min}(P_X)) < 1$ and
$\varepsilon_l(p_{\min}(P_X), \varepsilon_u) \le \varepsilon_l$. -/
theorem isOptimalALIP_iff_isOptimalPML_of_exp_lt [Fintype X] [Nonempty X] [Fintype Y]
    {P_X : X → ℝ} (hPX : IsProbDist P_X) (hsupp : ∀ x : X, 0 < P_X x)
    (U : (X → Y → ℝ) → ℝ) {ε_l ε_u : ℝ}
    (hden : Real.exp ε_u * (1 - pMin P_X) < 1)
    (hεl : epsL (pMin P_X) ε_u ≤ ε_l)
    (P_star : X → Y → ℝ) :
    IsOptimalMechanism U (fun K ↦ IsALIP P_X K ε_l ε_u) P_star ↔
      IsOptimalMechanism U (fun K ↦ IsPML P_X K hPX ε_u) P_star := by
  refine ⟨fun ⟨hK, hALIP, hmax⟩ ↦ ⟨hK,
    (isALIP_iff_isPML_of_exp_lt hPX hsupp hK hden hεl).mp hALIP,
    fun Q hQ hPML ↦ hmax Q hQ ((isALIP_iff_isPML_of_exp_lt hPX hsupp hQ hden hεl).mpr hPML)⟩,
    fun ⟨hK, hPML, hmax⟩ ↦ ⟨hK,
      (isALIP_iff_isPML_of_exp_lt hPX hsupp hK hden hεl).mpr hPML,
      fun Q hQ hALIP ↦ hmax Q hQ ((isALIP_iff_isPML_of_exp_lt hPX hsupp hQ hden hεl).mp hALIP)⟩⟩

/-- Optimality equivalence between $(\varepsilon_l, \varepsilon_u)$-ALIP and $\varepsilon_u$-PML
in the high-privacy regime $\varepsilon_u < \log(1 / (1 - p_{\min}(P_X)))$ with
$\varepsilon_l(p_{\min}(P_X), \varepsilon_u) \le \varepsilon_l$. -/
theorem isOptimalALIP_iff_isOptimalPML [Fintype X] [Nontrivial X] [Fintype Y]
    {P_X : X → ℝ} (hPX : IsProbDist P_X) (hsupp : ∀ x : X, 0 < P_X x)
    (U : (X → Y → ℝ) → ℝ) {ε_l ε_u : ℝ}
    (hεu : ε_u < Real.log (1 / (1 - pMin P_X)))
    (hεl : epsL (pMin P_X) ε_u ≤ ε_l)
    (P_star : X → Y → ℝ) :
    IsOptimalMechanism U (fun K ↦ IsALIP P_X K ε_l ε_u) P_star ↔
      IsOptimalMechanism U (fun K ↦ IsPML P_X K hPX ε_u) P_star :=
  isOptimalALIP_iff_isOptimalPML_of_exp_lt hPX hsupp U
    ((exp_mul_one_sub_lt_one_iff (sub_pos.mp (one_sub_pMin_pos hPX))).mpr hεu) hεl P_star

end MechanismOptimalityEquivalence

section HighPrivacyOptimalMechanism

variable {X : Type*}

/-- Closed-form high-privacy optimal mechanism $P^*_{Y|X}(x' \mid x)$ on output alphabet $X$:
diagonal entries $1 - e^{\varepsilon_u}(1 - P_X(x))$ and off-diagonal entries
$e^{\varepsilon_u} P_X(x')$. -/
def highPrivacyOptimalMechanism [DecidableEq X] (P_X : X → ℝ) (ε_u : ℝ) (x x' : X) : ℝ :=
  if x = x' then 1 - Real.exp ε_u * (1 - P_X x) else Real.exp ε_u * P_X x'

/-- Definitional unfolding of `highPrivacyOptimalMechanism`. -/
lemma highPrivacyOptimalMechanism_def [DecidableEq X] (P_X : X → ℝ) (ε_u : ℝ) :
    highPrivacyOptimalMechanism P_X ε_u = fun x x' ↦
      if x = x' then 1 - Real.exp ε_u * (1 - P_X x) else Real.exp ε_u * P_X x' := rfl

/-- Diagonal evaluation of `highPrivacyOptimalMechanism`. -/
@[simp, grind =]
lemma highPrivacyOptimalMechanism_self [DecidableEq X] (P_X : X → ℝ) (ε_u : ℝ) (x : X) :
    highPrivacyOptimalMechanism P_X ε_u x x = 1 - Real.exp ε_u * (1 - P_X x) := by
  simp [highPrivacyOptimalMechanism_def]

/-- Off-diagonal evaluation of `highPrivacyOptimalMechanism`. -/
@[simp]
lemma highPrivacyOptimalMechanism_of_ne [DecidableEq X] (P_X : X → ℝ) (ε_u : ℝ) {x x' : X}
    (hne : x ≠ x') :
    highPrivacyOptimalMechanism P_X ε_u x x' = Real.exp ε_u * P_X x' := by
  simp [highPrivacyOptimalMechanism_def, hne]

/-- `highPrivacyOptimalMechanism P_X ε_u` is a discrete Markov kernel whenever
$e^{\varepsilon_u}(1 - p_{\min}(P_X)) < 1$. -/
lemma isDiscreteMarkovKernel_highPrivacyOptimalMechanism_of_exp_lt
    [Fintype X] [Nonempty X] [DecidableEq X]
    {P_X : X → ℝ} (hPX : IsProbDist P_X) {ε_u : ℝ}
    (hden : Real.exp ε_u * (1 - pMin P_X) < 1) :
    IsDiscreteMarkovKernel (highPrivacyOptimalMechanism P_X ε_u) := by
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun x x' ↦ ?_, fun x ↦ ?_⟩
  · by_cases hxx' : x = x'
    · subst hxx'
      rw [highPrivacyOptimalMechanism_self]
      have hmul : Real.exp ε_u * (1 - P_X x) ≤ Real.exp ε_u * (1 - pMin P_X) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left (pMin_le P_X x) 1) (Real.exp_pos ε_u).le
      linarith
    · rw [highPrivacyOptimalMechanism_of_ne P_X ε_u hxx']
      exact mul_nonneg (Real.exp_pos ε_u).le (hPX.nonneg x')
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
      highPrivacyOptimalMechanism_self]
    have herase :
        ∑ x' ∈ Finset.univ.erase x, highPrivacyOptimalMechanism P_X ε_u x x' =
          Real.exp ε_u * (1 - P_X x) := by
      have hcongr :
          ∑ x' ∈ Finset.univ.erase x, highPrivacyOptimalMechanism P_X ε_u x x' =
            ∑ x' ∈ Finset.univ.erase x, Real.exp ε_u * P_X x' :=
        Finset.sum_congr rfl fun x' hx' ↦
          highPrivacyOptimalMechanism_of_ne P_X ε_u (Ne.symm (Finset.ne_of_mem_erase hx'))
      have hprior_erase : ∑ x' ∈ Finset.univ.erase x, P_X x' = 1 - P_X x := by
        linarith [Finset.add_sum_erase Finset.univ P_X (Finset.mem_univ x), hPX.sum_eq_one]
      rw [hcongr, ← Finset.mul_sum, hprior_erase]
    linarith

/-- `highPrivacyOptimalMechanism P_X ε_u` is a discrete Markov kernel in the high-privacy regime
$\varepsilon_u < \log(1 / (1 - p_{\min}(P_X)))$. -/
lemma isDiscreteMarkovKernel_highPrivacyOptimalMechanism
    [Fintype X] [Nontrivial X] [DecidableEq X]
    {P_X : X → ℝ} (hPX : IsProbDist P_X) {ε_u : ℝ}
    (hεu : ε_u < Real.log (1 / (1 - pMin P_X))) :
    IsDiscreteMarkovKernel (highPrivacyOptimalMechanism P_X ε_u) :=
  isDiscreteMarkovKernel_highPrivacyOptimalMechanism_of_exp_lt hPX
    ((exp_mul_one_sub_lt_one_iff (sub_pos.mp (one_sub_pMin_pos hPX))).mpr hεu)

/-- The output marginal distribution of `highPrivacyOptimalMechanism P_X ε_u` reproduces the prior
$P_X$ identically. -/
lemma marginalY_highPrivacyOptimalMechanism [Fintype X] [DecidableEq X]
    {P_X : X → ℝ} (hPX : IsProbDist P_X) (ε_u : ℝ) (x' : X) :
    marginalY P_X (highPrivacyOptimalMechanism P_X ε_u) x' = P_X x' := by
  rw [marginalY_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x'),
    highPrivacyOptimalMechanism_self]
  have herase :
      ∑ x ∈ Finset.univ.erase x', P_X x * highPrivacyOptimalMechanism P_X ε_u x x' =
        Real.exp ε_u * P_X x' * (1 - P_X x') := by
    have hcongr :
        ∑ x ∈ Finset.univ.erase x', P_X x * highPrivacyOptimalMechanism P_X ε_u x x' =
          ∑ x ∈ Finset.univ.erase x', P_X x * (Real.exp ε_u * P_X x') :=
      Finset.sum_congr rfl fun x hx ↦ by
        rw [highPrivacyOptimalMechanism_of_ne P_X ε_u (Finset.ne_of_mem_erase hx)]
    have hprior_erase : ∑ x ∈ Finset.univ.erase x', P_X x = 1 - P_X x' := by
      linarith [Finset.add_sum_erase Finset.univ P_X (Finset.mem_univ x'), hPX.sum_eq_one]
    rw [hcongr, ← Finset.sum_mul, hprior_erase]
    ring
  rw [herase]
  ring

/-- Under full prior support, the posterior of `highPrivacyOptimalMechanism P_X ε_u` at output
$x'$ satisfies $P_{X|Y=x'}(x) = P_X(x) P^*_{Y|X}(x' \mid x) / P_X(x')$. -/
lemma posterior_highPrivacyOptimalMechanism [Fintype X] [DecidableEq X]
    {P_X : X → ℝ} (hPX : IsProbDist P_X) (ε_u : ℝ) (x' x : X) :
    posterior P_X (highPrivacyOptimalMechanism P_X ε_u) x' x =
      P_X x * highPrivacyOptimalMechanism P_X ε_u x x' / P_X x' := by
  rw [posterior_apply, marginalY_highPrivacyOptimalMechanism hPX ε_u x']

/-- `highPrivacyOptimalMechanism P_X ε_u` satisfies $\varepsilon_u$-PML whenever
$\varepsilon_u \ge 0$ and $e^{\varepsilon_u}(1 - p_{\min}(P_X)) < 1$. -/
theorem isPML_highPrivacyOptimalMechanism_of_exp_lt
    [Fintype X] [Nonempty X] [DecidableEq X]
    {P_X : X → ℝ} (hPX : IsProbDist P_X) (hsupp : ∀ x : X, 0 < P_X x)
    {ε_u : ℝ} (hε0 : 0 ≤ ε_u) (hden : Real.exp ε_u * (1 - pMin P_X) < 1) :
    IsPML P_X (highPrivacyOptimalMechanism P_X ε_u) hPX ε_u := by
  have hK := isDiscreteMarkovKernel_highPrivacyOptimalMechanism_of_exp_lt hPX hden
  rw [isPML_iff_mul hK.nonneg]
  intro x' _ x
  rw [posterior_highPrivacyOptimalMechanism hPX ε_u x' x,
    div_le_iff₀ (hsupp x')]
  by_cases hxx' : x = x'
  · subst hxx'
    rw [highPrivacyOptimalMechanism_self]
    have hdiag_le : 1 - Real.exp ε_u * (1 - P_X x) ≤ Real.exp ε_u * P_X x := by
      have hexp1 : 1 ≤ Real.exp ε_u := Real.one_le_exp hε0
      have hprod : 0 ≤ (Real.exp ε_u - 1) * 1 := by linarith
      linarith
    exact (mul_le_mul_of_nonneg_left hdiag_le (hsupp x).le).trans_eq (by ring)
  · rw [highPrivacyOptimalMechanism_of_ne P_X ε_u hxx']
    ring_nf
    exact le_rfl

/-- `highPrivacyOptimalMechanism P_X ε_u` satisfies $\varepsilon_u$-PML in the high-privacy regime
$0 \le \varepsilon_u < \log(1 / (1 - p_{\min}(P_X)))$. -/
theorem isPML_highPrivacyOptimalMechanism
    [Fintype X] [Nontrivial X] [DecidableEq X]
    {P_X : X → ℝ} (hPX : IsProbDist P_X) (hsupp : ∀ x : X, 0 < P_X x)
    {ε_u : ℝ} (hε0 : 0 ≤ ε_u) (hεu : ε_u < Real.log (1 / (1 - pMin P_X))) :
    IsPML P_X (highPrivacyOptimalMechanism P_X ε_u) hPX ε_u :=
  isPML_highPrivacyOptimalMechanism_of_exp_lt hPX hsupp hε0
    ((exp_mul_one_sub_lt_one_iff (sub_pos.mp (one_sub_pMin_pos hPX))).mpr hεu)

/-- `highPrivacyOptimalMechanism P_X ε_u` satisfies $(\varepsilon_l, \varepsilon_u)$-ALIP whenever
$0 \le \varepsilon_u < \log(1 / (1 - p_{\min}(P_X)))$ and
$\varepsilon_l(p_{\min}(P_X), \varepsilon_u) \le \varepsilon_l$. -/
theorem isALIP_highPrivacyOptimalMechanism
    [Fintype X] [Nontrivial X] [DecidableEq X]
    {P_X : X → ℝ} (hPX : IsProbDist P_X) (hsupp : ∀ x : X, 0 < P_X x)
    {ε_l ε_u : ℝ} (hε0 : 0 ≤ ε_u) (hεu : ε_u < Real.log (1 / (1 - pMin P_X)))
    (hεl : epsL (pMin P_X) ε_u ≤ ε_l) :
    IsALIP P_X (highPrivacyOptimalMechanism P_X ε_u) ε_l ε_u :=
  (isALIP_of_isPML hPX hsupp
    (isDiscreteMarkovKernel_highPrivacyOptimalMechanism hPX hεu) hεu
    (isPML_highPrivacyOptimalMechanism hPX hsupp hε0 hεu)).mono hεl le_rfl

/-- Sharpness of the lower information-density bound: at any minimum-probability state $x_0$ with
$P_X(x_0) = p_{\min}(P_X)$, `highPrivacyOptimalMechanism P_X ε_u` attains
$\min_x i(x; x_0) = -\varepsilon_l(p_{\min}(P_X), \varepsilon_u)$. -/
theorem minInfoDensity_highPrivacyOptimalMechanism_eq
    [Fintype X] [Nonempty X] [DecidableEq X]
    {P_X : X → ℝ} (hPX : IsProbDist P_X) (hsupp : ∀ x : X, 0 < P_X x)
    {ε_u : ℝ} (hε0 : 0 ≤ ε_u) (hden : Real.exp ε_u * (1 - pMin P_X) < 1)
    {x₀ : X} (hx₀ : P_X x₀ = pMin P_X) :
    minInfoDensity P_X (highPrivacyOptimalMechanism P_X ε_u) x₀ =
      -(epsL (pMin P_X) ε_u : EReal) := by
  have hK := isDiscreteMarkovKernel_highPrivacyOptimalMechanism_of_exp_lt hPX hden
  have hy : 0 < marginalY P_X (highPrivacyOptimalMechanism P_X ε_u) x₀ := by
    rw [marginalY_highPrivacyOptimalMechanism hPX ε_u x₀]
    exact hsupp x₀
  apply le_antisymm
  · refine (minInfoDensity_le P_X (highPrivacyOptimalMechanism P_X ε_u) x₀ x₀).trans_eq ?_
    have hdiag_pos : 0 < highPrivacyOptimalMechanism P_X ε_u x₀ x₀ := by
      rw [highPrivacyOptimalMechanism_self, hx₀]
      linarith
    rw [infoDensity_eq_coe_real_log (hsupp x₀) hdiag_pos hy,
      posterior_highPrivacyOptimalMechanism hPX ε_u x₀ x₀,
      highPrivacyOptimalMechanism_self, hx₀,
      mul_div_cancel_left₀ _ (pMin_pos_of_forall_pos hsupp).ne',
      epsL_def, ← EReal.coe_neg]
    congr 1
    rw [Real.log_div (sub_pos.mpr hden).ne' (pMin_pos_of_forall_pos hsupp).ne',
      Real.log_div (pMin_pos_of_forall_pos hsupp).ne' (sub_pos.mpr hden).ne']
    ring
  · exact minInfoDensity_ge_neg_epsL_of_maxInfoDensity_le_of_exp_lt hPX hsupp hK hy hden
      ((isALIP_upper_iff_isPML hPX hsupp ε_u).mpr
        (isPML_highPrivacyOptimalMechanism_of_exp_lt hPX hsupp hε0 hden) x₀ hy)

/-- Binary uniform correspondence (Example 1): under `binaryUniformPrior` and
$\varepsilon_{\mathrm{LDP}} = \varepsilon_l(1/2, \varepsilon) + \varepsilon$ with
$\varepsilon < \ln 2$, `highPrivacyOptimalMechanism binaryUniformPrior ε` coincides with
`binaryRandomizedResponse ε_LDP` after relabeling the binary output $y \mapsto 1 - y$. -/
theorem highPrivacyOptimalMechanism_binaryUniformPrior_flip_eq_binaryRandomizedResponse
    {ε : ℝ} (hε : ε < Real.log 2) (x y : Fin 2) :
    highPrivacyOptimalMechanism binaryUniformPrior ε x (1 - y) =
      binaryRandomizedResponse (epsL (1 / 2) ε + ε) x y := by
  have hexp_lt : Real.exp ε < 2 := (Real.lt_log_iff_exp_lt (by norm_num)).mp hε
  have hden : Real.exp ε * (1 - (1 / 2 : ℝ)) < 1 := by linarith
  have hden2 : 0 < 2 - Real.exp ε := by linarith
  have harg := epsL_arg_pos (by norm_num) hden
  have hexp_sum : Real.exp (epsL (1 / 2) ε + ε) = Real.exp ε / (2 - Real.exp ε) := by
    have hne : 1 - Real.exp ε * (1 - (1 / 2 : ℝ)) ≠ 0 := by linarith
    rw [Real.exp_add, epsL_def, Real.exp_log harg, div_mul_eq_mul_div,
      div_eq_div_iff hne hden2.ne']
    ring
  have hsum_pos : 0 < Real.exp (epsL (1 / 2) ε + ε) + 1 := by positivity
  rw [highPrivacyOptimalMechanism_def, binaryRandomizedResponse_apply, hexp_sum]
  fin_cases x
  · fin_cases y
    · simp [binaryUniformPrior_apply]
      field_simp [hden2.ne']
      ring
    · simp [binaryUniformPrior_apply]
      field_simp [hden2.ne']
      ring
  · fin_cases y
    · simp [binaryUniformPrior_apply]
      field_simp [hden2.ne']
      ring
    · simp [binaryUniformPrior_apply]
      field_simp [hden2.ne']
      ring

end HighPrivacyOptimalMechanism

section SubConvexUtilityOptimality

variable {A X Y : Type*}

/-- Sublinearity of a column-utility functional $\mu : (X \to \mathbb{R}) \to \mathbb{R}$:
positive homogeneity ($\mu(c q) = c \mu(q)$ for $c \ge 0$) and subadditivity
($\mu(q_1 + q_2) \le \mu(q_1) + \mu(q_2)$). -/
def IsSublinearUtility (μ : (X → ℝ) → ℝ) : Prop :=
  (∀ (c : ℝ) (q : X → ℝ), 0 ≤ c → μ (fun x ↦ c * q x) = c * μ q) ∧
    (∀ q₁ q₂ : X → ℝ, μ (fun x ↦ q₁ x + q₂ x) ≤ μ q₁ + μ q₂)

/-- Definitional unfolding of `IsSublinearUtility`. -/
lemma isSublinearUtility_def (μ : (X → ℝ) → ℝ) :
    IsSublinearUtility μ =
      ((∀ (c : ℝ) (q : X → ℝ), 0 ≤ c → μ (fun x ↦ c * q x) = c * μ q) ∧
        (∀ q₁ q₂ : X → ℝ, μ (fun x ↦ q₁ x + q₂ x) ≤ μ q₁ + μ q₂)) := rfl

/-- Sub-convex mechanism utility $U(P_{Y|X}) = \sum_{y \in Y} \mu(P_X(\cdot) P_{Y|X}(\cdot, y))$
induced by a sublinear column functional $\mu$. -/
def subconvexUtility [Fintype Y] (μ : (X → ℝ) → ℝ)
    (P_X : X → ℝ) (P_YgX : X → Y → ℝ) : ℝ :=
  ∑ y : Y, μ (fun x ↦ P_X x * P_YgX x y)

/-- Definitional unfolding of `subconvexUtility`. -/
lemma subconvexUtility_def [Fintype Y] (μ : (X → ℝ) → ℝ)
    (P_X : X → ℝ) (P_YgX : X → Y → ℝ) :
    subconvexUtility μ P_X P_YgX = ∑ y : Y, μ (fun x ↦ P_X x * P_YgX x y) := rfl

/-- Bayes decision column functional $\mu_u(q) = \max_{a \in A} \sum_{x \in X} q(x) u(x, a)$ is
sublinear, confirming that expected Bayes decision utility is a sub-convex mechanism utility. -/
lemma isSublinearUtility_bayesDecision [Fintype X] [Fintype A] [Nonempty A] (u : X → A → ℝ) :
    IsSublinearUtility (fun q : X → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty fun a : A ↦ ∑ x : X, q x * u x a) := by
  refine ⟨fun c q hc ↦ ?_, fun q₁ q₂ ↦ ?_⟩
  · apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
      have hsum : (∑ x : X, (c * q x) * u x a) = c * ∑ x : X, q x * u x a := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hsum]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun b : A ↦ ∑ x : X, q x * u x b) (Finset.mem_univ a)) hc
    · obtain ⟨a₀, _, ha₀⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a : A ↦ ∑ x : X, q x * u x a)
      rw [show (fun q : X → ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty fun a : A ↦ ∑ x : X, q x * u x a) q =
        ∑ x : X, q x * u x a₀ from ha₀]
      have hsum : c * (∑ x : X, q x * u x a₀) = ∑ x : X, (c * q x) * u x a₀ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hsum]
      exact Finset.le_sup' (fun b : A ↦ ∑ x : X, (c * q x) * u x b) (Finset.mem_univ a₀)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
    have hsum :
        (∑ x : X, (q₁ x + q₂ x) * u x a) =
          (∑ x : X, q₁ x * u x a) + ∑ x : X, q₂ x * u x a := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsum]
    exact add_le_add
      (Finset.le_sup' (fun b : A ↦ ∑ x : X, q₁ x * u x b) (Finset.mem_univ a))
      (Finset.le_sup' (fun b : A ↦ ∑ x : X, q₂ x * u x b) (Finset.mem_univ a))

private lemma IsSublinearUtility.map_zero {μ : (X → ℝ) → ℝ} (hμ : IsSublinearUtility μ) :
    μ (fun _ ↦ 0) = 0 := by
  have h := hμ.1 0 (fun _ ↦ 0) le_rfl
  simpa using h

private lemma IsSublinearUtility.map_sum {ι : Type*} (s : Finset ι) {μ : (X → ℝ) → ℝ}
    (hμ : IsSublinearUtility μ) (f : ι → X → ℝ) :
    μ (fun x ↦ ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hμ.map_zero]
  | @insert a s ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x
        exact Finset.sum_insert ha
      rw [heq, Finset.sum_insert ha]
      exact (hμ.2 (f a) (fun x ↦ ∑ i ∈ s, f i x)).trans (add_le_add le_rfl ih)

/-- High-privacy PML optimality of `highPrivacyOptimalMechanism` (Grosse, Saeidian, and
Oechtering, `arXiv:2310.07381`, Thm. 3): under full prior support and
$0 \le \varepsilon_u < \log(1 / (1 - p_{\min}(P_X)))$, `highPrivacyOptimalMechanism P_X ε_u`
maximizes every sub-convex utility functional over all finite-alphabet $\varepsilon_u$-PML
mechanisms. -/
theorem grosse_saeidian_oechtering_optPML
    [Fintype X] [Nonempty X] [DecidableEq X] [Fintype Y]
    {P_X : X → ℝ} (hPX : IsProbDist P_X) (hsupp : ∀ x : X, 0 < P_X x)
    {ε_u : ℝ} (hε0 : 0 ≤ ε_u) (hden : Real.exp ε_u * (1 - pMin P_X) < 1)
    {μ : (X → ℝ) → ℝ} (hμ : IsSublinearUtility μ)
    {P_YgX : X → Y → ℝ} (hPY : IsDiscreteMarkovKernel P_YgX)
    (hPML : IsPML P_X P_YgX hPX ε_u) :
    subconvexUtility μ P_X P_YgX ≤
      subconvexUtility μ P_X (highPrivacyOptimalMechanism P_X ε_u) := by
  have hcol : ∀ (j : X),
      (fun x ↦ P_X x * highPrivacyOptimalMechanism P_X ε_u x j) =
        fun x ↦ P_X j * highPrivacyOptimalMechanism P_X ε_u j x := by
    intro j
    ext x
    by_cases hxj : x = j
    · subst hxj
      rfl
    · rw [highPrivacyOptimalMechanism_of_ne P_X ε_u hxj,
        highPrivacyOptimalMechanism_of_ne P_X ε_u (Ne.symm hxj)]
      ring
  have hopt_rhs :
      subconvexUtility μ P_X (highPrivacyOptimalMechanism P_X ε_u) =
        ∑ j : X, P_X j * μ (fun x ↦ highPrivacyOptimalMechanism P_X ε_u j x) := by
    rw [subconvexUtility_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcol j, hμ.1 (P_X j) _ (hsupp j).le]
  rw [hopt_rhs, subconvexUtility_def]
  have hpml_joint : ∀ (y : Y) (j : X),
      P_X j * P_YgX j y ≤ Real.exp ε_u * P_X j * marginalY P_X P_YgX y := by
    intro y j
    rcases eq_or_lt_of_le (marginalY_nonneg hPX.nonneg hPY.nonneg y) with hy0 | hypos
    · have hy0' : marginalY P_X P_YgX y = 0 := hy0.symm
      have hterm0 : P_X j * P_YgX j y = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
          mul_nonneg (hPX.nonneg z) (hPY.nonneg z y)).mp
          ((marginalY_apply P_X P_YgX y).symm.trans hy0') j (Finset.mem_univ j)
      rw [hterm0, hy0', mul_zero]
    · have hpost := (isPML_iff_mul hPY.nonneg).mp hPML y hypos j
      rw [posterior_apply, div_le_iff₀ hypos] at hpost
      exact hpost.trans_eq (by ring)
  rcases eq_or_lt_of_le hε0 with rfl | hεpos
  · have hcol_zero : ∀ y : Y,
        (fun x ↦ P_X x * P_YgX x y) = fun x ↦ marginalY P_X P_YgX y * P_X x := by
      intro y
      have hle_all : ∀ x : X, P_X x * P_YgX x y ≤ marginalY P_X P_YgX y * P_X x := fun x ↦ by
        have h := hpml_joint y x
        rw [Real.exp_zero, one_mul] at h
        linarith
      have hsum_eq :
          ∑ x : X, P_X x * P_YgX x y = ∑ x : X, marginalY P_X P_YgX y * P_X x := by
        rw [← marginalY_apply, ← Finset.mul_sum, hPX.sum_eq_one, mul_one]
      ext x
      by_contra hne
      have hlt : P_X x * P_YgX x y < marginalY P_X P_YgX y * P_X x :=
        lt_of_le_of_ne (hle_all x) hne
      have hsum_lt := Finset.sum_lt_sum (fun z _ ↦ hle_all z) ⟨x, Finset.mem_univ x, hlt⟩
      exact lt_irrefl _ (hsum_eq ▸ hsum_lt)
    have hopt_zero : ∀ j : X,
        (fun x ↦ highPrivacyOptimalMechanism P_X 0 j x) = P_X := fun j ↦ by
      ext x
      by_cases hjx : j = x
      · simp [hjx]
      · simp [hjx]
    refine le_of_eq ?_
    calc ∑ y : Y, μ (fun x ↦ P_X x * P_YgX x y)
        = ∑ y : Y, μ (fun x ↦ marginalY P_X P_YgX y * P_X x) :=
          Finset.sum_congr rfl fun y _ ↦ by rw [hcol_zero y]
      _ = ∑ y : Y, marginalY P_X P_YgX y * μ P_X :=
          Finset.sum_congr rfl fun y _ ↦
            hμ.1 _ P_X (marginalY_nonneg hPX.nonneg hPY.nonneg y)
      _ = (∑ y : Y, marginalY P_X P_YgX y) * μ P_X := (Finset.sum_mul _ _ _).symm
      _ = (∑ j : X, P_X j) * μ P_X := by
          rw [(isProbDist_marginalY hPX hPY).sum_eq_one, hPX.sum_eq_one]
      _ = ∑ j : X, P_X j * μ (fun x ↦ highPrivacyOptimalMechanism P_X 0 j x) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hopt_zero j]
  · have hexp_gt1 : 1 < Real.exp ε_u := Real.one_lt_exp_iff.mpr hεpos
    have hden_pos : 0 < Real.exp ε_u - 1 := sub_pos.mpr hexp_gt1
    let α : Y → X → ℝ := fun y j ↦
      (Real.exp ε_u * P_X j * marginalY P_X P_YgX y - P_X j * P_YgX j y) / (Real.exp ε_u - 1)
    have hα_nn : ∀ y j, 0 ≤ α y j := fun y j ↦
      div_nonneg (sub_nonneg.mpr (hpml_joint y j)) hden_pos.le
    have hα_sumY : ∀ j : X, ∑ y : Y, α y j = P_X j := fun j ↦ by
      dsimp [α]
      rw [← Finset.sum_div, Finset.sum_sub_distrib,
        ← Finset.mul_sum, (isProbDist_marginalY hPX hPY).sum_eq_one, mul_one,
        ← Finset.mul_sum, hPY.sum_eq_one j, mul_one]
      have hnum : Real.exp ε_u * P_X j - P_X j = P_X j * (Real.exp ε_u - 1) := by ring
      rw [hnum, mul_div_cancel_right₀ _ hden_pos.ne']
    have hα_sumX : ∀ y : Y, ∑ j : X, α y j = marginalY P_X P_YgX y := fun y ↦ by
      dsimp [α]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        hPX.sum_eq_one, mul_one, ← marginalY_apply]
      have hnum :
          Real.exp ε_u * marginalY P_X P_YgX y - marginalY P_X P_YgX y =
            marginalY P_X P_YgX y * (Real.exp ε_u - 1) := by ring
      rw [hnum, mul_div_cancel_right₀ _ hden_pos.ne']
    have hdecomp : ∀ (y : Y) (x : X),
        P_X x * P_YgX x y = ∑ j : X, α y j * highPrivacyOptimalMechanism P_X ε_u j x := by
      intro y x
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
        highPrivacyOptimalMechanism_self]
      have herase :
          ∑ j ∈ Finset.univ.erase x, α y j * highPrivacyOptimalMechanism P_X ε_u j x =
            Real.exp ε_u * P_X x * (marginalY P_X P_YgX y - α y x) := by
        have hcongr :
            ∑ j ∈ Finset.univ.erase x, α y j * highPrivacyOptimalMechanism P_X ε_u j x =
              ∑ j ∈ Finset.univ.erase x, α y j * (Real.exp ε_u * P_X x) :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [highPrivacyOptimalMechanism_of_ne P_X ε_u (Finset.ne_of_mem_erase hj)]
        have hα_erase : ∑ j ∈ Finset.univ.erase x, α y j = marginalY P_X P_YgX y - α y x := by
          linarith [Finset.add_sum_erase Finset.univ (α y) (Finset.mem_univ x), hα_sumX y]
        rw [hcongr, ← Finset.sum_mul, hα_erase]
        ring
      rw [herase]
      have hid :
          α y x * (1 - Real.exp ε_u * (1 - P_X x)) +
            Real.exp ε_u * P_X x * (marginalY P_X P_YgX y - α y x) =
            Real.exp ε_u * P_X x * marginalY P_X P_YgX y - α y x * (Real.exp ε_u - 1) := by
        ring
      rw [hid]
      dsimp [α]
      rw [div_mul_cancel₀ _ hden_pos.ne']
      ring
    calc ∑ y : Y, μ (fun x ↦ P_X x * P_YgX x y)
        = ∑ y : Y, μ (fun x ↦ ∑ j : X, α y j * highPrivacyOptimalMechanism P_X ε_u j x) :=
          Finset.sum_congr rfl fun y _ ↦ by
            congr 1
            ext x
            exact hdecomp y x
      _ ≤ ∑ y : Y, ∑ j : X, μ (fun x ↦ α y j * highPrivacyOptimalMechanism P_X ε_u j x) :=
          Finset.sum_le_sum fun y _ ↦ hμ.map_sum Finset.univ _
      _ = ∑ y : Y, ∑ j : X, α y j * μ (fun x ↦ highPrivacyOptimalMechanism P_X ε_u j x) :=
          Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun j _ ↦
            hμ.1 (α y j) _ (hα_nn y j)
      _ = ∑ j : X, (∑ y : Y, α y j) * μ (fun x ↦ highPrivacyOptimalMechanism P_X ε_u j x) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ j : X, P_X j * μ (fun x ↦ highPrivacyOptimalMechanism P_X ε_u j x) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hα_sumY j]

/-- Optimality of `highPrivacyOptimalMechanism P_X ε_u` under $(\varepsilon_l, \varepsilon_u)$-ALIP
in the high-privacy regime $0 \le \varepsilon_u < \log(1 / (1 - p_{\min}(P_X)))$ and
$\varepsilon_l(p_{\min}(P_X), \varepsilon_u) \le \varepsilon_l$: it maximizes every sub-convex
utility functional over all $(\varepsilon_l, \varepsilon_u)$-ALIP mechanisms. -/
theorem isOptimalALIP_highPrivacyOptimalMechanism
    [Fintype X] [Nontrivial X] [DecidableEq X]
    {P_X : X → ℝ} (hPX : IsProbDist P_X) (hsupp : ∀ x : X, 0 < P_X x)
    {ε_l ε_u : ℝ} (hε0 : 0 ≤ ε_u) (hεu : ε_u < Real.log (1 / (1 - pMin P_X)))
    (hεl : epsL (pMin P_X) ε_u ≤ ε_l)
    {μ : (X → ℝ) → ℝ} (hμ : IsSublinearUtility μ) :
    IsOptimalMechanism (subconvexUtility μ P_X) (fun K ↦ IsALIP P_X K ε_l ε_u)
      (highPrivacyOptimalMechanism P_X ε_u) := by
  have hden : Real.exp ε_u * (1 - pMin P_X) < 1 :=
    (exp_mul_one_sub_lt_one_iff (sub_pos.mp (one_sub_pMin_pos hPX))).mpr hεu
  refine ⟨isDiscreteMarkovKernel_highPrivacyOptimalMechanism hPX hεu,
    isALIP_highPrivacyOptimalMechanism hPX hsupp hε0 hεu hεl,
    fun Q hQ hALIP ↦
      grosse_saeidian_oechtering_optPML hPX hsupp hε0 hden hμ hQ (hALIP.isPML hPX)⟩

end SubConvexUtilityOptimality

end Papers.arxiv_2402_12967
