module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel O. Ferreira, Chiara Ravazzi,
   Fabrizio Dabbene, Giuseppe C. Calafiore, "Power minimization and resource allocation in
   HetNets with uncertain channel-gains", arXiv:2411.05440, https://arxiv.org/abs/2411.05440.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05440.ChannelModel
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Robust MIGP: Uncertainty Boxes and Chance-Constraint Feasibility

This module formalizes Section IV and the one-sided box refinement of
Section V-C of Ferreira, Ravazzi, Dabbene, and Calafiore
(`arXiv:2411.05440`).

Specifically, it establishes:
1. **Proposition 1 (Box uncertainty)**: for independent standard normal variables
   $\rho_{i1}, \dots, \rho_{iN} \sim \mathcal{N}(0, 1)$, the probability of falling inside an
   uncertainty box $\prod_{j=1}^N [\underline{\rho}_{ij}, \overline{\rho}_{ij}]$ is the product of
   the error-function factors
   $\varphi_j = \frac{\mathrm{erf}(\overline{\rho}_{ij}/\sqrt{2}) -
   \mathrm{erf}(\underline{\rho}_{ij}/\sqrt{2})}{2}$, as well as the corresponding one-sided tail
   product formula for $[\underline{\rho}_{ij}, \infty) \times \prod_{k \neq j} (-\infty,
   \overline{\rho}_{ik}]$.
2. **Worst-case log-sum-exp domination**: substituting $g_{ik} = e^{c(\tilde{\mu}_{ik} +
   \rho_{ik}\tilde{\sigma}_{ik})}$ into $\hat{f}_\ell(q_j, u_{ij})$ yields an expression bounded
   above over the entire uncertainty box by $\log(\eta^2 e^{\beta_{ij\ell}} + \sum_{k \neq j}
   e^{\zeta_{ik\ell}})$, and reducing identically to deterministic `(MIGP)` when
   $\tilde{\sigma}_{ik} = 0$.
3. **Theorem 1 (Feasibility of `(Robust-MIGP)` for `(CC-MIGP)`)**: every feasible solution — and
   in particular every optimal solution $(u_{ij}^\star, \bar{z}_{ij}^\star, q_j^\star)$ — of
   `(Robust-MIGP)` is feasible for `(CC-MIGP)` whenever the uncertainty box probability satisfies
   $\prod_{j=1}^N \varphi_j \geq 1 - \alpha_i$ (in particular when $\prod_{j=1}^N \varphi_j =
   1 - \alpha_i$).

## Main declarations

- `Papers.arxiv_2411_05440.gaussianBoxProb`: interval probability
  $(\mathrm{erf}(\overline{\rho}/\sqrt{2}) - \mathrm{erf}(\underline{\rho}/\sqrt{2})) / 2$.
- `Papers.arxiv_2411_05440.measureReal_Icc_eq_gaussianBoxProb`,
  `Papers.arxiv_2411_05440.measureReal_box_eq_prod_gaussianBoxProb`: Proposition 1 box
  probability identities.
- `Papers.arxiv_2411_05440.robustBeta`, `Papers.arxiv_2411_05440.robustZeta`,
  `Papers.arxiv_2411_05440.robustConstraintVal`: worst-case log-sum-exp exponents and constraint
  function.
- `Papers.arxiv_2411_05440.IsRobustMIGPFeasible`, `Papers.arxiv_2411_05440.IsRobustMIGPOptimal`:
  feasibility and global optimality predicates for `(Robust-MIGP)`.
- `Papers.arxiv_2411_05440.isCCMIGPFeasible_of_isRobustMIGPFeasible`,
  `Papers.arxiv_2411_05440.isCCMIGPFeasible_of_isRobustMIGPOptimal`: Theorem 1 feasibility
  implications from `(Robust-MIGP)` to `(CC-MIGP)`.
- `Papers.arxiv_2411_05440.isCCMIGPFeasible_of_isRobustMIGPFeasible_oneSided`: one-sided box
  feasibility implication from Section V-C.
- `Papers.arxiv_2411_05440.robustConstraintVal_zero_sigma_eq`: zero-variance reduction to
  deterministic `(MIGP)`.

## Source correspondence

Compiled source `MainArXiv.tex` (`arXiv:2411.05440`, Sections IV &
V-C):
- Proposition 1 (`\label{sec:RobustMIGP}`, Box uncertainty): `gaussianBoxProb`,
  `measureReal_Icc_eq_gaussianBoxProb`, `measureReal_box_eq_prod_gaussianBoxProb`.
- Theorem 1: `robustBeta`,
  `robustZeta`, `robustConstraintVal`, `IsRobustMIGPFeasible`, `IsRobustMIGPOptimal`,
  `migpConstraintVal_channelGainOfNorm_le_robustConstraintVal`,
  `isCCMIGPFeasible_of_isRobustMIGPFeasible`, `isCCMIGPFeasible_of_isRobustMIGPOptimal`.
- Zero-variance reduction (`MainArXiv.tex:319`): `robustConstraintVal_zero_sigma_eq`.
- One-sided uncertainty box (`\label{sec:CCOP}`, `MainArXiv.tex:375-393`):
  `gaussianUpperTailProb`, `gaussianLowerTailProb`, `measureReal_oneSidedBox_eq_prod`,
  `isCCMIGPFeasible_of_isRobustMIGPFeasible_oneSided`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace Papers.arxiv_2411_05440

section BoxProbability

/-- Error-function formula for the probability that a standard normal random variable lies in
$[\underline{\rho}, \overline{\rho}]$:
$$\varphi = \frac{\mathrm{erf}(\overline{\rho} / \sqrt{2}) -
\mathrm{erf}(\underline{\rho} / \sqrt{2})}{2}.$$ -/
noncomputable def gaussianBoxProb (rhoLo rhoHi : ℝ) : ℝ :=
  (TauCeti.Real.erf (rhoHi / √2) - TauCeti.Real.erf (rhoLo / √2)) / 2

theorem gaussianBoxProb_def (rhoLo rhoHi : ℝ) :
    gaussianBoxProb rhoLo rhoHi =
      (TauCeti.Real.erf (rhoHi / √2) - TauCeti.Real.erf (rhoLo / √2)) / 2 := rfl

/-- Upper-tail standard normal probability
$\mathbb{P}(\rho \geq \underline{\rho}) = \frac{\mathrm{erfc}(\underline{\rho} / \sqrt{2})}{2}
= \frac{1 - \mathrm{erf}(\underline{\rho} / \sqrt{2})}{2}$. -/
noncomputable def gaussianUpperTailProb (rhoLo : ℝ) : ℝ :=
  TauCeti.Real.erfc (rhoLo / √2) / 2

theorem gaussianUpperTailProb_def (rhoLo : ℝ) :
    gaussianUpperTailProb rhoLo = TauCeti.Real.erfc (rhoLo / √2) / 2 := rfl

/-- Lower-tail standard normal probability
$\mathbb{P}(\rho \leq \overline{\rho}) = \frac{1 + \mathrm{erf}(\overline{\rho} / \sqrt{2})}{2}$. -/
noncomputable def gaussianLowerTailProb (rhoHi : ℝ) : ℝ :=
  (1 + TauCeti.Real.erf (rhoHi / √2)) / 2

theorem gaussianLowerTailProb_def (rhoHi : ℝ) :
    gaussianLowerTailProb rhoHi = (1 + TauCeti.Real.erf (rhoHi / √2)) / 2 := rfl

/-- **Proposition 1 (single-link interval probability)**: if $\rho$ has standard normal law
$\mathcal{N}(0, 1)$ and $\underline{\rho} \leq \overline{\rho}$, then
$$\mathbb{P}(\underline{\rho} \leq \rho \leq \overline{\rho}) =
\frac{\mathrm{erf}(\overline{\rho}/\sqrt{2}) - \mathrm{erf}(\underline{\rho}/\sqrt{2})}{2}.$$ -/
theorem measureReal_Icc_eq_gaussianBoxProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ρ : Ω → ℝ} (hρ : HasLaw ρ (gaussianReal 0 1) P) {rhoLo rhoHi : ℝ}
    (hlr : rhoLo ≤ rhoHi) :
    P.real {ω | ρ ω ∈ Set.Icc rhoLo rhoHi} = gaussianBoxProb rhoLo rhoHi := by
  have hpre : {ω | ρ ω ∈ Set.Icc rhoLo rhoHi} = ρ ⁻¹' Set.Icc rhoLo rhoHi := rfl
  rw [hpre, Measure.real,
    ← Measure.map_apply_of_aemeasurable hρ.aemeasurable measurableSet_Icc,
    hρ.map_eq, ← Measure.real,
    TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero hlr
      Ioo_subset_Icc_self Subset.rfl]
  simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one,
    TauCeti.Probability.cdf_gaussianReal_zero_one, gaussianBoxProb_def]
  ring

/-- Upper-tail probability for a standard normal random variable:
$\mathbb{P}(\underline{\rho} \leq \rho) = \mathrm{erfc}(\underline{\rho}/\sqrt{2}) / 2$. -/
theorem measureReal_Ici_eq_gaussianUpperTailProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ρ : Ω → ℝ} (hρ : HasLaw ρ (gaussianReal 0 1) P) (rhoLo : ℝ) :
    P.real {ω | rhoLo ≤ ρ ω} = gaussianUpperTailProb rhoLo := by
  have hpre : {ω | rhoLo ≤ ρ ω} = ρ ⁻¹' Set.Ici rhoLo := rfl
  have hnull := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hIci : (gaussianReal 0 1).real (Set.Ici rhoLo) =
      (gaussianReal 0 1).real (Set.Ioi rhoLo) := by
    refine congrArg ENNReal.toReal ?_
    rw [← Set.Ioi_union_left]
    exact le_antisymm
      ((measure_union_le _ _).trans (by simp [measure_singleton]))
      (measure_mono Set.subset_union_left)
  rw [hpre, Measure.real,
    ← Measure.map_apply_of_aemeasurable hρ.aemeasurable measurableSet_Ici,
    hρ.map_eq, ← Measure.real, hIci,
    TauCeti.Probability.measureReal_Ioi_gaussianReal 0 one_ne_zero rhoLo]
  simp [gaussianUpperTailProb_def]

/-- Lower-tail probability for a standard normal random variable:
$\mathbb{P}(\rho \leq \overline{\rho}) = (1 + \mathrm{erf}(\overline{\rho}/\sqrt{2})) / 2$. -/
theorem measureReal_Iic_eq_gaussianLowerTailProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ρ : Ω → ℝ} (hρ : HasLaw ρ (gaussianReal 0 1) P) (rhoHi : ℝ) :
    P.real {ω | ρ ω ≤ rhoHi} = gaussianLowerTailProb rhoHi := by
  have hpre : {ω | ρ ω ≤ rhoHi} = ρ ⁻¹' Set.Iic rhoHi := rfl
  rw [hpre, Measure.real,
    ← Measure.map_apply_of_aemeasurable hρ.aemeasurable measurableSet_Iic,
    hρ.map_eq, ← Measure.real, ← cdf_eq_real,
    TauCeti.Probability.cdf_gaussianReal_zero_one, gaussianLowerTailProb_def]

/-- **Proposition 1 (box uncertainty product formula)**: if $\rho_{i1}, \dots, \rho_{iN}$ are
mutually independent standard normal random variables under $\mathbb{P}_i$ and
$\underline{\rho}_{ij} \leq \overline{\rho}_{ij}$ for all $j \in \mathrm{Fin}\ N$, then the
uncertainty box probability factorizes as
$$\mathbb{P}_i\left(\forall j \in [N],\; \underline{\rho}_{ij} \leq \rho_{ij} \leq
\overline{\rho}_{ij}\right) = \prod_{j=1}^N \varphi_j.$$ -/
theorem measureReal_box_eq_prod_gaussianBoxProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} {ρ : Fin N → Ω → ℝ}
    (hindep : iIndepFun ρ P) (hρ : ∀ j, HasLaw (ρ j) (gaussianReal 0 1) P)
    {rhoLo rhoHi : Fin N → ℝ} (hlr : ∀ j, rhoLo j ≤ rhoHi j) :
    P.real {ω | ∀ j : Fin N, ρ j ω ∈ Set.Icc (rhoLo j) (rhoHi j)} =
      ∏ j : Fin N, gaussianBoxProb (rhoLo j) (rhoHi j) := by
  have heq : {ω | ∀ j : Fin N, ρ j ω ∈ Set.Icc (rhoLo j) (rhoHi j)} =
      ⋂ j : Fin N, (ρ j) ⁻¹' Set.Icc (rhoLo j) (rhoHi j) := by
    ext ω
    simp
  rw [heq, Measure.real,
    hindep.meas_iInter (fun j ↦ ⟨Set.Icc (rhoLo j) (rhoHi j), measurableSet_Icc, rfl⟩),
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact measureReal_Icc_eq_gaussianBoxProb (hρ j) (hlr j)

/-- One-sided uncertainty box product probability (Section V-C): for fixed base station `j`,
$$\mathbb{P}_i\left(\underline{\rho}_{ij} \leq \rho_{ij} \;\wedge\;
\forall k \neq j,\; \rho_{ik} \leq \overline{\rho}_{ik}\right) =
\frac{\mathrm{erfc}(\underline{\rho}_{ij}/\sqrt{2})}{2}
\prod_{k \neq j} \frac{1 + \mathrm{erf}(\overline{\rho}_{ik}/\sqrt{2})}{2}.$$ -/
theorem measureReal_oneSidedBox_eq_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} [DecidableEq (Fin N)]
    {ρ : Fin N → Ω → ℝ} (hindep : iIndepFun ρ P)
    (hρ : ∀ k, HasLaw (ρ k) (gaussianReal 0 1) P)
    (j : Fin N) (rhoLo_j : ℝ) (rhoHi : Fin N → ℝ) :
    P.real {ω | rhoLo_j ≤ ρ j ω ∧ ∀ k ∈ Finset.univ.erase j, ρ k ω ≤ rhoHi k} =
      gaussianUpperTailProb rhoLo_j *
        ∏ k ∈ Finset.univ.erase j, gaussianLowerTailProb (rhoHi k) := by
  let S : Fin N → Set ℝ := fun k ↦ if k = j then Set.Ici rhoLo_j else Set.Iic (rhoHi k)
  have hS_meas : ∀ k, MeasurableSet (S k) := by
    intro k
    dsimp [S]
    split_ifs
    · exact measurableSet_Ici
    · exact measurableSet_Iic
  have heq : {ω | rhoLo_j ≤ ρ j ω ∧ ∀ k ∈ Finset.univ.erase j, ρ k ω ≤ rhoHi k} =
      ⋂ k : Fin N, (ρ k) ⁻¹' S k := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, S, Finset.mem_erase,
      Finset.mem_univ, and_true]
    constructor
    · rintro ⟨hj, hk⟩ k
      split_ifs with hkj
      · subst hkj; exact hj
      · exact hk k hkj
    · intro h
      refine ⟨?_, ?_⟩
      · simpa using h j
      · intro k hkj
        simpa [hkj] using h k
  rw [heq, Measure.real, hindep.meas_iInter (fun k ↦ ⟨S k, hS_meas k, rfl⟩),
    ENNReal.toReal_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  congr 1
  · have hSj : (P ((ρ j) ⁻¹' S j)).toReal = P.real {ω | rhoLo_j ≤ ρ j ω} := by
      simp [S, Measure.real]
      rfl
    rw [hSj, measureReal_Ici_eq_gaussianUpperTailProb (hρ j) rhoLo_j]
  · refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hSk : (P ((ρ k) ⁻¹' S k)).toReal = P.real {ω | ρ k ω ≤ rhoHi k} := by
      simp [S, hkj, Measure.real]
      rfl
    rw [hSk, measureReal_Iic_eq_gaussianLowerTailProb (hρ k) (rhoHi k)]

end BoxProbability

section RobustMIGPDefs

variable {n N m : ℕ}

/-- Worst-case noise exponent $\beta_{ij\ell}$ in `(Robust-MIGP)`:
$$\beta_{ij\ell} = -c(\tilde{\mu}_{ij} + \underline{\rho}_{ij} \tilde{\sigma}_{ij}) - q_j -
\frac{u_{ij}}{b_\ell}.$$ -/
noncomputable def robustBeta (muTilde sigmaTilde rhoLo : Fin n → Fin N → ℝ)
    (b : Fin m → ℝ) (q : Fin N → ℝ) (u : Fin n → Fin N → ℝ)
    (i : Fin n) (j : Fin N) (l : Fin m) : ℝ :=
  -dbScale * (muTilde i j + rhoLo i j * sigmaTilde i j) - q j - u i j / b l

theorem robustBeta_def (muTilde sigmaTilde rhoLo : Fin n → Fin N → ℝ)
    (b : Fin m → ℝ) (q : Fin N → ℝ) (u : Fin n → Fin N → ℝ)
    (i : Fin n) (j : Fin N) (l : Fin m) :
    robustBeta muTilde sigmaTilde rhoLo b q u i j l =
      -dbScale * (muTilde i j + rhoLo i j * sigmaTilde i j) - q j - u i j / b l := rfl

/-- Worst-case interference exponent $\zeta_{ik\ell}$ ($k \neq j$) in `(Robust-MIGP)`:
$$\zeta_{ik\ell} = c(\tilde{\mu}_{ik} + \overline{\rho}_{ik}\tilde{\sigma}_{ik} -
\tilde{\mu}_{ij} - \underline{\rho}_{ij}\tilde{\sigma}_{ij}) + q_k - q_j -
\frac{u_{ij}}{b_\ell}.$$ -/
noncomputable def robustZeta (muTilde sigmaTilde rhoLo rhoHi : Fin n → Fin N → ℝ)
    (b : Fin m → ℝ) (q : Fin N → ℝ) (u : Fin n → Fin N → ℝ)
    (i : Fin n) (j k : Fin N) (l : Fin m) : ℝ :=
  dbScale *
    (muTilde i k + rhoHi i k * sigmaTilde i k - muTilde i j - rhoLo i j * sigmaTilde i j) +
    q k - q j - u i j / b l

theorem robustZeta_def (muTilde sigmaTilde rhoLo rhoHi : Fin n → Fin N → ℝ)
    (b : Fin m → ℝ) (q : Fin N → ℝ) (u : Fin n → Fin N → ℝ)
    (i : Fin n) (j k : Fin N) (l : Fin m) :
    robustZeta muTilde sigmaTilde rhoLo rhoHi b q u i j k l =
      dbScale *
        (muTilde i k + rhoHi i k * sigmaTilde i k - muTilde i j - rhoLo i j * sigmaTilde i j) +
        q k - q j - u i j / b l := rfl

/-- Robust log-sum-exp constraint left-hand side
$$\log\left(\eta^2 e^{\beta_{ij\ell}} + \sum_{k \neq j} e^{\zeta_{ik\ell}}\right).$$ -/
noncomputable def robustConstraintVal (etaSq : ℝ)
    (muTilde sigmaTilde rhoLo rhoHi : Fin n → Fin N → ℝ)
    (b : Fin m → ℝ) (q : Fin N → ℝ) (u : Fin n → Fin N → ℝ)
    (i : Fin n) (j : Fin N) (l : Fin m) : ℝ :=
  Real.log
    (etaSq * Real.exp (robustBeta muTilde sigmaTilde rhoLo b q u i j l) +
      ∑ k ∈ Finset.univ.erase j,
        Real.exp (robustZeta muTilde sigmaTilde rhoLo rhoHi b q u i j k l))

theorem robustConstraintVal_def (etaSq : ℝ)
    (muTilde sigmaTilde rhoLo rhoHi : Fin n → Fin N → ℝ)
    (b : Fin m → ℝ) (q : Fin N → ℝ) (u : Fin n → Fin N → ℝ)
    (i : Fin n) (j : Fin N) (l : Fin m) :
    robustConstraintVal etaSq muTilde sigmaTilde rhoLo rhoHi b q u i j l =
      Real.log
        (etaSq * Real.exp (robustBeta muTilde sigmaTilde rhoLo b q u i j l) +
          ∑ k ∈ Finset.univ.erase j,
            Real.exp (robustZeta muTilde sigmaTilde rhoLo rhoHi b q u i j k l)) := rfl

/-- Feasibility predicate for the Mixed-Integer Robust Geometric Program `(Robust-MIGP)`. -/
noncomputable def IsRobustMIGPFeasible (etaSq bigM : ℝ) (pHat B : Fin N → ℝ)
    (r : Fin n → ℝ) (a b : Fin m → ℝ)
    (muTilde sigmaTilde rhoLo rhoHi : Fin n → Fin N → ℝ)
    (q : Fin N → ℝ) (u zBar : Fin n → Fin N → ℝ) : Prop :=
  (∀ i j, Real.exp (u i j) ≤ 1) ∧
  (∀ i j, zBar i j = 0 ∨ zBar i j = 1) ∧
  (∀ j, Real.exp (q j) ≤ pHat j) ∧
  (∀ i, ∑ j : Fin N, zBar i j = (N : ℝ) - 1) ∧
  (∀ j, ∑ i : Fin n, Real.exp (u i j) ≤ 1) ∧
  (∀ i j l, robustConstraintVal etaSq muTilde sigmaTilde rhoLo rhoHi b q u i j l ≤
    migpRhs B r a b i j l + bigM * zBar i j)

theorem isRobustMIGPFeasible_def (etaSq bigM : ℝ) (pHat B : Fin N → ℝ)
    (r : Fin n → ℝ) (a b : Fin m → ℝ)
    (muTilde sigmaTilde rhoLo rhoHi : Fin n → Fin N → ℝ)
    (q : Fin N → ℝ) (u zBar : Fin n → Fin N → ℝ) :
    IsRobustMIGPFeasible etaSq bigM pHat B r a b muTilde sigmaTilde rhoLo rhoHi q u zBar ↔
      (∀ i j, Real.exp (u i j) ≤ 1) ∧
      (∀ i j, zBar i j = 0 ∨ zBar i j = 1) ∧
      (∀ j, Real.exp (q j) ≤ pHat j) ∧
      (∀ i, ∑ j : Fin N, zBar i j = (N : ℝ) - 1) ∧
      (∀ j, ∑ i : Fin n, Real.exp (u i j) ≤ 1) ∧
      (∀ i j l, robustConstraintVal etaSq muTilde sigmaTilde rhoLo rhoHi b q u i j l ≤
        migpRhs B r a b i j l + bigM * zBar i j) := Iff.rfl

/-- Global optimality predicate for `(Robust-MIGP)`: $(q^\star, u^\star, \bar{z}^\star)$ is
feasible for `(Robust-MIGP)` and minimizes $\sum_{j=1}^N e^{q_j}$ over all feasible points. -/
noncomputable def IsRobustMIGPOptimal (etaSq bigM : ℝ) (pHat B : Fin N → ℝ)
    (r : Fin n → ℝ) (a b : Fin m → ℝ)
    (muTilde sigmaTilde rhoLo rhoHi : Fin n → Fin N → ℝ)
    (qStar : Fin N → ℝ) (uStar zBarStar : Fin n → Fin N → ℝ) : Prop :=
  IsRobustMIGPFeasible etaSq bigM pHat B r a b muTilde sigmaTilde rhoLo rhoHi
    qStar uStar zBarStar ∧
  ∀ q u zBar,
    IsRobustMIGPFeasible etaSq bigM pHat B r a b muTilde sigmaTilde rhoLo rhoHi q u zBar →
      migpPowerObj qStar ≤ migpPowerObj q

end RobustMIGPDefs

section RobustMIGPTheorems

variable {n N m : ℕ}

/-- Algebraic substitution of $g_{ik}(\rho) = e^{c(\tilde{\mu}_{ik} + \rho_{ik}
\tilde{\sigma}_{ik})}$ into $\hat{f}_\ell(q_j, u_{ij})$:
$$\hat{f}_\ell(q_j, u_{ij}) = \log\left(
\eta^2 e^{-c(\tilde{\mu}_{ij} + \rho_{ij}\tilde{\sigma}_{ij}) - q_j - u_{ij}/b_\ell} +
\sum_{k \neq j} e^{c(\tilde{\mu}_{ik} + \rho_{ik}\tilde{\sigma}_{ik} - \tilde{\mu}_{ij} -
\rho_{ij}\tilde{\sigma}_{ij}) + q_k - q_j - u_{ij}/b_\ell}\right).$$ -/
theorem migpConstraintVal_channelGainOfNorm_eq (etaSq : ℝ)
    (muTilde sigmaTilde rho : Fin n → Fin N → ℝ)
    (b : Fin m → ℝ) (q : Fin N → ℝ) (u : Fin n → Fin N → ℝ)
    (i : Fin n) (j : Fin N) (l : Fin m) :
    migpConstraintVal etaSq b
      (fun i' k' ↦ channelGainOfNorm (muTilde i' k') (sigmaTilde i' k') (rho i' k'))
      q u i j l =
      robustConstraintVal etaSq muTilde sigmaTilde rho rho b q u i j l := by
  rw [migpConstraintVal_def, robustConstraintVal_def]
  congr 1
  congr 1
  · rw [channelGainOfNorm_def, robustBeta_def, div_eq_mul_inv, ← Real.exp_neg, mul_assoc,
      ← Real.exp_add]
    congr 2
    ring
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [channelGainOfNorm_def, channelGainOfNorm_def, robustZeta_def, div_eq_mul_inv,
      ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring

/-- **Zero-variance reduction (`MainArXiv.tex:319`)**: when $\tilde{\sigma}_{ik} = 0$ for all
$i, k$, the robust constraint left-hand side equals the deterministic `(MIGP)` constraint
left-hand side evaluated at deterministic channel gains $g_{ik} = e^{c\tilde{\mu}_{ik}}$. -/
theorem robustConstraintVal_zero_sigma_eq (etaSq : ℝ)
    (muTilde rhoLo rhoHi : Fin n → Fin N → ℝ)
    (b : Fin m → ℝ) (q : Fin N → ℝ) (u : Fin n → Fin N → ℝ)
    (i : Fin n) (j : Fin N) (l : Fin m) :
    robustConstraintVal etaSq muTilde (fun _ _ ↦ 0) rhoLo rhoHi b q u i j l =
      migpConstraintVal etaSq b
        (fun i' k' ↦ Real.exp (dbScale * muTilde i' k')) q u i j l := by
  have hzero :
      (fun i' k' ↦ channelGainOfNorm (muTilde i' k') ((0 : Fin n → Fin N → ℝ) i' k')
        (rhoLo i' k')) =
      (fun i' k' ↦ Real.exp (dbScale * muTilde i' k')) := by
    ext i' k'
    exact channelGainOfNorm_zero_sigma (muTilde i' k') (rhoLo i' k')
  rw [← hzero, migpConstraintVal_channelGainOfNorm_eq]
  simp [robustConstraintVal_def, robustBeta_def, robustZeta_def]

/-- **Worst-case domination bound**: for $\eta^2 > 0$ and $\tilde{\sigma}_{ik} \geq 0$, whenever
$\underline{\rho}_{ij} \leq \rho_{ij}$ and $\rho_{ik} \leq \overline{\rho}_{ik}$ for all
$k \neq j$, the realized constraint value $\hat{f}_\ell(q_j, u_{ij})$ is bounded above by the
worst-case robust constraint value $\log(\eta^2 e^{\beta_{ij\ell}} + \sum_{k \neq j}
e^{\zeta_{ik\ell}})$. -/
theorem migpConstraintVal_channelGainOfNorm_le_robustConstraintVal {etaSq : ℝ}
    {muTilde sigmaTilde rho rhoLo rhoHi : Fin n → Fin N → ℝ}
    {b : Fin m → ℝ} {q : Fin N → ℝ} {u : Fin n → Fin N → ℝ}
    {i : Fin n} {j : Fin N} (l : Fin m)
    (heta : 0 < etaSq) (hsigma : ∀ k, 0 ≤ sigmaTilde i k)
    (hlo : rhoLo i j ≤ rho i j) (hhi : ∀ k ∈ Finset.univ.erase j, rho i k ≤ rhoHi i k) :
    migpConstraintVal etaSq b
      (fun i' k' ↦ channelGainOfNorm (muTilde i' k') (sigmaTilde i' k') (rho i' k'))
      q u i j l ≤
      robustConstraintVal etaSq muTilde sigmaTilde rhoLo rhoHi b q u i j l := by
  rw [migpConstraintVal_channelGainOfNorm_eq, robustConstraintVal_def, robustConstraintVal_def]
  have hc : 0 < dbScale := dbScale_pos
  have hpos : 0 < etaSq * Real.exp (robustBeta muTilde sigmaTilde rho b q u i j l) +
      ∑ k ∈ Finset.univ.erase j,
        Real.exp (robustZeta muTilde sigmaTilde rho rho b q u i j k l) := by
    have h1 : 0 < etaSq * Real.exp (robustBeta muTilde sigmaTilde rho b q u i j l) :=
      mul_pos heta (Real.exp_pos _)
    have h2 : 0 ≤ ∑ k ∈ Finset.univ.erase j,
        Real.exp (robustZeta muTilde sigmaTilde rho rho b q u i j k l) :=
      Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _
    linarith
  refine Real.log_le_log hpos (add_le_add ?_ ?_)
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) heta.le
    rw [robustBeta_def, robustBeta_def]
    have hmul : rhoLo i j * sigmaTilde i j ≤ rho i j * sigmaTilde i j :=
      mul_le_mul_of_nonneg_right hlo (hsigma j)
    nlinarith
  · refine Finset.sum_le_sum fun k hk ↦ Real.exp_le_exp.mpr ?_
    rw [robustZeta_def, robustZeta_def]
    have hmul_j : rhoLo i j * sigmaTilde i j ≤ rho i j * sigmaTilde i j :=
      mul_le_mul_of_nonneg_right hlo (hsigma j)
    have hmul_k : rho i k * sigmaTilde i k ≤ rhoHi i k * sigmaTilde i k :=
      mul_le_mul_of_nonneg_right (hhi k hk) (hsigma k)
    nlinarith

/-- **Theorem 1 (Feasibility of `(Robust-MIGP)` for `(CC-MIGP)`)**: for uncertainty boxes
$[\underline{\rho}_{ij}, \overline{\rho}_{ij}]$ whose error-function product satisfies
$\prod_{j=1}^N \varphi_{ij} \geq 1 - \alpha_i$ (in particular when $\prod_{j=1}^N \varphi_{ij}
= 1 - \alpha_i$), every feasible point $(q, u, \bar{z})$ of `(Robust-MIGP)` is feasible for
`(CC-MIGP)`. -/
theorem isCCMIGPFeasible_of_isRobustMIGPFeasible
    {Ω : Type*} [MeasurableSpace Ω] {P : Fin n → Measure Ω}
    [∀ i, IsProbabilityMeasure (P i)]
    {etaSq bigM : ℝ} {pHat B : Fin N → ℝ} {r α : Fin n → ℝ} {a b : Fin m → ℝ}
    {muTilde sigmaTilde rhoLo rhoHi : Fin n → Fin N → ℝ}
    {ρ : Fin n → Fin N → Ω → ℝ}
    {q : Fin N → ℝ} {u zBar : Fin n → Fin N → ℝ}
    (heta : 0 < etaSq) (hsigma : ∀ i k, 0 ≤ sigmaTilde i k)
    (hindep : ∀ i, iIndepFun (fun j ω ↦ ρ i j ω) (P i))
    (hρ : ∀ i j, HasLaw (ρ i j) (gaussianReal 0 1) (P i))
    (hlr : ∀ i j, rhoLo i j ≤ rhoHi i j)
    (hbox_prob : ∀ i, 1 - α i ≤ ∏ j : Fin N, gaussianBoxProb (rhoLo i j) (rhoHi i j))
    (hrob : IsRobustMIGPFeasible etaSq bigM pHat B r a b muTilde sigmaTilde rhoLo rhoHi
      q u zBar) :
    IsCCMIGPFeasible P etaSq bigM pHat B r α a b
      (fun ω i k ↦ channelGainOfNorm (muTilde i k) (sigmaTilde i k) (ρ i k ω))
      q u zBar := by
  rcases hrob with ⟨hu_le, hz_bin, hq_le, hz_sum, hu_sum, hrob_con⟩
  refine ⟨hu_le, hz_bin, hq_le, hz_sum, hu_sum, ?_⟩
  intro i j l
  let boxEvent : Set Ω := {ω | ∀ k : Fin N, ρ i k ω ∈ Set.Icc (rhoLo i k) (rhoHi i k)}
  let ccEvent : Set Ω :=
    {ω | migpConstraintVal etaSq b
      (fun i' k' ↦ channelGainOfNorm (muTilde i' k') (sigmaTilde i' k') (ρ i' k' ω))
      q u i j l ≤ migpRhs B r a b i j l + bigM * zBar i j}
  have hsub : boxEvent ⊆ ccEvent := by
    intro ω hω
    have hle := migpConstraintVal_channelGainOfNorm_le_robustConstraintVal
      (etaSq := etaSq) (muTilde := muTilde) (sigmaTilde := sigmaTilde)
      (rho := fun i' k' ↦ ρ i' k' ω) (rhoLo := rhoLo) (rhoHi := rhoHi)
      (b := b) (q := q) (u := u) (i := i) (j := j) l
      heta (hsigma i) (hω j).1 (fun k _ ↦ (hω k).2)
    exact hle.trans (hrob_con i j l)
  have hbox_eq : (P i).real boxEvent =
      ∏ k : Fin N, gaussianBoxProb (rhoLo i k) (rhoHi i k) :=
    measureReal_box_eq_prod_gaussianBoxProb (hindep i) (hρ i) (hlr i)
  exact (hbox_prob i).trans (hbox_eq ▸ measureReal_mono hsub)

/-- **Theorem 1 (Optimal solution corollary)**: the optimal solution $(u_{ij}^\star,
\bar{z}_{ij}^\star, q_j^\star)$ to `(Robust-MIGP)` is always feasible for `(CC-MIGP)`. -/
theorem isCCMIGPFeasible_of_isRobustMIGPOptimal
    {Ω : Type*} [MeasurableSpace Ω] {P : Fin n → Measure Ω}
    [∀ i, IsProbabilityMeasure (P i)]
    {etaSq bigM : ℝ} {pHat B : Fin N → ℝ} {r α : Fin n → ℝ} {a b : Fin m → ℝ}
    {muTilde sigmaTilde rhoLo rhoHi : Fin n → Fin N → ℝ}
    {ρ : Fin n → Fin N → Ω → ℝ}
    {qStar : Fin N → ℝ} {uStar zBarStar : Fin n → Fin N → ℝ}
    (heta : 0 < etaSq) (hsigma : ∀ i k, 0 ≤ sigmaTilde i k)
    (hindep : ∀ i, iIndepFun (fun j ω ↦ ρ i j ω) (P i))
    (hρ : ∀ i j, HasLaw (ρ i j) (gaussianReal 0 1) (P i))
    (hlr : ∀ i j, rhoLo i j ≤ rhoHi i j)
    (hbox_prob : ∀ i, 1 - α i ≤ ∏ j : Fin N, gaussianBoxProb (rhoLo i j) (rhoHi i j))
    (hopt : IsRobustMIGPOptimal etaSq bigM pHat B r a b muTilde sigmaTilde rhoLo rhoHi
      qStar uStar zBarStar) :
    IsCCMIGPFeasible P etaSq bigM pHat B r α a b
      (fun ω i k ↦ channelGainOfNorm (muTilde i k) (sigmaTilde i k) (ρ i k ω))
      qStar uStar zBarStar :=
  isCCMIGPFeasible_of_isRobustMIGPFeasible
    heta hsigma hindep hρ hlr hbox_prob hopt.1

/-- **One-sided uncertainty box theorem (Section V-C)**: because $\hat{f}_\ell(q_j, u_{ij})$ is
nonincreasing in $\rho_{ij}$ and nondecreasing in $\rho_{ik}$ ($k \neq j$), `(Robust-MIGP)`
remains feasible for `(CC-MIGP)` when using one-sided boxes $[\underline{\rho}_{ij}, \infty)$ for
the desired link and $(-\infty, \overline{\rho}_{ik}]$ for interfering links. -/
theorem isCCMIGPFeasible_of_isRobustMIGPFeasible_oneSided
    {Ω : Type*} [MeasurableSpace Ω] {P : Fin n → Measure Ω}
    [∀ i, IsProbabilityMeasure (P i)]
    {etaSq bigM : ℝ} {pHat B : Fin N → ℝ} {r α : Fin n → ℝ} {a b : Fin m → ℝ}
    {muTilde sigmaTilde rhoLo rhoHi : Fin n → Fin N → ℝ}
    {ρ : Fin n → Fin N → Ω → ℝ}
    {q : Fin N → ℝ} {u zBar : Fin n → Fin N → ℝ}
    (heta : 0 < etaSq) (hsigma : ∀ i k, 0 ≤ sigmaTilde i k)
    (hindep : ∀ i, iIndepFun (fun j ω ↦ ρ i j ω) (P i))
    (hρ : ∀ i j, HasLaw (ρ i j) (gaussianReal 0 1) (P i))
    (hbox_prob : ∀ i j, 1 - α i ≤
      gaussianUpperTailProb (rhoLo i j) *
        ∏ k ∈ Finset.univ.erase j, gaussianLowerTailProb (rhoHi i k))
    (hrob : IsRobustMIGPFeasible etaSq bigM pHat B r a b muTilde sigmaTilde rhoLo rhoHi
      q u zBar) :
    IsCCMIGPFeasible P etaSq bigM pHat B r α a b
      (fun ω i k ↦ channelGainOfNorm (muTilde i k) (sigmaTilde i k) (ρ i k ω))
      q u zBar := by
  classical
  rcases hrob with ⟨hu_le, hz_bin, hq_le, hz_sum, hu_sum, hrob_con⟩
  refine ⟨hu_le, hz_bin, hq_le, hz_sum, hu_sum, ?_⟩
  intro i j l
  let oneSidedEvent : Set Ω :=
    {ω | rhoLo i j ≤ ρ i j ω ∧ ∀ k ∈ Finset.univ.erase j, ρ i k ω ≤ rhoHi i k}
  let ccEvent : Set Ω :=
    {ω | migpConstraintVal etaSq b
      (fun i' k' ↦ channelGainOfNorm (muTilde i' k') (sigmaTilde i' k') (ρ i' k' ω))
      q u i j l ≤ migpRhs B r a b i j l + bigM * zBar i j}
  have hsub : oneSidedEvent ⊆ ccEvent := by
    intro ω ⟨hlo_ω, hhi_ω⟩
    have hle := migpConstraintVal_channelGainOfNorm_le_robustConstraintVal
      (etaSq := etaSq) (muTilde := muTilde) (sigmaTilde := sigmaTilde)
      (rho := fun i' k' ↦ ρ i' k' ω) (rhoLo := rhoLo) (rhoHi := rhoHi)
      (b := b) (q := q) (u := u) (i := i) (j := j) l
      heta (hsigma i) hlo_ω hhi_ω
    exact hle.trans (hrob_con i j l)
  have hevent_eq : (P i).real oneSidedEvent =
      gaussianUpperTailProb (rhoLo i j) *
        ∏ k ∈ Finset.univ.erase j, gaussianLowerTailProb (rhoHi i k) :=
    measureReal_oneSidedBox_eq_prod (hindep i) (hρ i) j (rhoLo i j) (rhoHi i)
  exact (hbox_prob i j).trans (hevent_eq ▸ measureReal_mono hsub)

end RobustMIGPTheorems

end Papers.arxiv_2411_05440
