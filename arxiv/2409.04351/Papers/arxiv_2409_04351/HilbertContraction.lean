module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunus Emre Demirci, Ali Devran Kara, Serdar
   Yüksel, "Refined Bounds on Near Optimality Finite Window Policies in POMDPs and Their
   Reinforcement Learning", arXiv:2409.04351, https://arxiv.org/abs/2409.04351v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Filtering.ProjectiveContraction
public import Papers.arxiv_2409_04351.WassersteinSeries

/-!
# Hilbert Projective Metric Filter Stability and Sample-Path Total Variation Bounds

Formalizes Section 5.2 (`L960–1145`) of Demirci, Kara, and Yüksel (`arXiv:2409.04351v1`):
- `MixingKernelAssumption`: Assumption `mixing_kernel_con` (`L1034–1040`) requiring uniform
  observation positivity $Q(y \mid x) \ge \varepsilon > 0$ and projective mixing of each
  controlled transition kernel $\mathcal{T}(\cdot \mid \cdot, u)$ with constant $\varepsilon_u \in
  (0, 1]$.
- `hilbertProjDist_bayesFilter_le`: Lemma `clm` (`L1042–1056`), showing the one-step Bayes
  filter contracts the Hilbert projective metric by $r_u = \frac{1 - \varepsilon_u^2 \varepsilon}
  {1 + \varepsilon_u^2 \varepsilon} < 1$.
- `hilbertProjDist_windowBelief_succ_le`: Lemma `h_bound` (`L1062–1069`), iterating the
  contraction across an $N$-step window.
- `uniformTvStability_succ_le`, `expectedTvStability_succ_le`, and
  `policy_loss_le_hilbert_geometric`: Theorem `d` (`L1075–1086`), Lemma `L_t_n` (`L1090–1096`), and
  Corollary `cor_kara_y` (`L1110–1119`), establishing geometric decay of uniform and expected
  total-variation filter stability and finite-window policy loss.
  (The quantized belief MDP comparison `Theorem L_uniform_thm` is formalized in
  `QuantizedBelief.lean`.)

## Source correspondence

Labels refer to `Refined_Window_L.tex` (`arXiv:2409.04351v1`):
- Equation `\label{TVUnifB}` (`L965–969`): `uniformTvStability`.
- Assumption `\label{mixing_kernel_con}` (`L1034–1040`): `MixingKernelAssumption`.
- Lemma `\label{clm}` (`L1042–1056`): `hilbertProjDist_bayesFilter_le`.
- Lemma `\label{h_bound}` (`L1062–1069`): `hilbertProjDist_windowBelief_succ_le`.
- Theorem `\label{d}` (`L1075–1086`): `uniformTvStability_succ_le`.
- Lemma `\label{L_t_n}` (`L1090–1096`): `expectedTvStability_succ_le`.
- Corollary `\label{cor_kara_y}` (`L1110–1119`): `policy_loss_le_hilbert_geometric`.

## Formalization Notes

- In `L1003–1015`, $\|\mu - \nu\|_{TV} \le \frac{2}{\log 3} h(\mu, \nu)$ requires
  $\mu, \nu$ to be probability measures (counterexample for unnormalized finite measures in
  `Errata.lean` and `ProjectiveContraction.lean`).
- In `L1034–1040`, the paper writes $Q(y \mid x) \ge \epsilon$
  without stating $0 < \epsilon$ (at $\epsilon = 0$, $r = 1$ fails strict contraction).
- In `L1114–1115`, the left-hand side writes
  $\tilde{J}_\beta^N(\hat{z}_0, \tilde{\phi}^N)$ for the true-system policy value
  $J_\beta(\hat{z}_0, \tilde{\phi}^N)$ and conditions on $I_0^N$; unlike `J_diff` and
  `J_diff_policy`, under `MixingKernelAssumption` the pointwise/conditional bound genuinely holds
  (`policy_loss_pointwise_le_hilbert_geometric`) alongside the unconditional expectation
  (`policy_loss_le_hilbert_geometric`).
- In `L1125–1141`, the paper quotes Kara & Yüksel (2022) Theorem 17
  for quantized belief MDPs without defining $J_\beta^N(z)$, $\gamma_N$, or
  $\tilde{\delta}(\mathcal{T})$, and the $\sup_z$ statement fails for $\bar{L}_{TV}^N$ alone
  without belief-quantization cell radius control (formalized in `QuantizedBelief.lean`;
  counterexample in `Errata.lean`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2409_04351

section HilbertAssumptions

variable {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]

/-- Mixing-kernel and observation-positivity assumptions (`Assumption mixing_kernel_con`,
`L1034–1040`, with explicit $0 < \varepsilon \le 1$): the observation likelihood satisfies
$Q(y \mid x) \ge \varepsilon > 0$ everywhere and each transition kernel
$\mathcal{T}(\cdot \mid \cdot, u)$ is a projective mixing kernel with constant
$\varepsilon_u \in (0, 1]$. -/
structure MixingKernelAssumption (m : POMDPModel X Y U) where
  /-- Uniform lower bound $\varepsilon > 0$ on observation likelihoods $Q(y \mid x)$. -/
  obsEps : ℝ
  /-- Positivity $\varepsilon > 0$ (required for strict contraction $r < 1$). -/
  obsEps_pos : 0 < obsEps
  /-- Upper bound $\varepsilon \le 1$. -/
  obsEps_le_one : obsEps ≤ 1
  /-- Pointwise lower bound $Q(y \mid x) \ge \varepsilon$. -/
  obs_lower : ∀ (x : X) (y : Y), obsEps ≤ obsLikelihood m y x
  /-- Mixing constant $\varepsilon_u \in (0, 1]$ for each control action $u \in \mathbb{U}$. -/
  transMixingEps : U → ℝ
  /-- Reference measure $\lambda_u$ witnessing mixing of $\mathcal{T}(\cdot \mid \cdot, u)$. -/
  transMixingMeas : U → Measure X
  /-- Projective mixing certificate
  $\varepsilon_u \lambda_u(A) \le \mathcal{T}(A \mid x, u) \le \varepsilon_u^{-1} \lambda_u(A)$. -/
  trans_mixing : ∀ u : U,
    IsProjectiveMixingKernel (actionKernel m u) (transMixingEps u) (transMixingMeas u)

/-- Action-dependent Hilbert contraction rate
$r_u = \frac{1 - \varepsilon_u^2 \varepsilon}{1 + \varepsilon_u^2 \varepsilon}$ (`L1052`). -/
noncomputable def hilbertContractionRate {m : POMDPModel X Y U}
    (h : MixingKernelAssumption m) (u : U) : ℝ :=
  (1 - (h.transMixingEps u) ^ 2 * h.obsEps) / (1 + (h.transMixingEps u) ^ 2 * h.obsEps)

lemma hilbertContractionRate_nonneg {m : POMDPModel X Y U}
    (h : MixingKernelAssumption m) (u : U) :
    0 ≤ hilbertContractionRate h u := by
  have hmix := (isProjectiveMixingKernel_iff _ _ _).mp (h.trans_mixing u)
  have heps0 : 0 < h.transMixingEps u := hmix.1
  have heps1 : h.transMixingEps u ≤ 1 := hmix.2.1
  have hsq1 : (h.transMixingEps u) ^ 2 ≤ 1 := by nlinarith
  have hprod1 : (h.transMixingEps u) ^ 2 * h.obsEps ≤ 1 := by
    nlinarith [h.obsEps_pos, h.obsEps_le_one]
  have hden : 0 < 1 + (h.transMixingEps u) ^ 2 * h.obsEps := by
    nlinarith [sq_nonneg (h.transMixingEps u), h.obsEps_pos]
  exact div_nonneg (by linarith) hden.le

lemma hilbertContractionRate_lt_one {m : POMDPModel X Y U}
    (h : MixingKernelAssumption m) (u : U) :
    hilbertContractionRate h u < 1 := by
  have hmix := (isProjectiveMixingKernel_iff _ _ _).mp (h.trans_mixing u)
  have heps0 : 0 < h.transMixingEps u := hmix.1
  have hprod0 : 0 < (h.transMixingEps u) ^ 2 * h.obsEps :=
    mul_pos (sq_pos_of_pos heps0) h.obsEps_pos
  have hden : 0 < 1 + (h.transMixingEps u) ^ 2 * h.obsEps := by linarith
  rw [hilbertContractionRate, div_lt_one hden]
  linarith

/-- Uniform Hilbert contraction factor
$r = \sup_{u \in \mathbb{U}} \frac{1 - \varepsilon_u^2 \varepsilon}
{1 + \varepsilon_u^2 \varepsilon}$ (`L1068`) over a nonempty finite action space `U`. -/
noncomputable def supHilbertContractionRate [Fintype U] [Nonempty U] {m : POMDPModel X Y U}
    (h : MixingKernelAssumption m) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (hilbertContractionRate h)

lemma hilbertContractionRate_le_sup [Fintype U] [Nonempty U] {m : POMDPModel X Y U}
    (h : MixingKernelAssumption m) (u : U) :
    hilbertContractionRate h u ≤ supHilbertContractionRate h :=
  Finset.le_sup' (hilbertContractionRate h) (Finset.mem_univ u)

lemma supHilbertContractionRate_nonneg [Fintype U] [Nonempty U] {m : POMDPModel X Y U}
    (h : MixingKernelAssumption m) :
    0 ≤ supHilbertContractionRate h := by
  obtain ⟨u₀⟩ := ‹Nonempty U›
  exact (hilbertContractionRate_nonneg h u₀).trans (hilbertContractionRate_le_sup h u₀)

lemma supHilbertContractionRate_lt_one [Fintype U] [Nonempty U] {m : POMDPModel X Y U}
    (h : MixingKernelAssumption m) :
    supHilbertContractionRate h < 1 :=
  (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun u _ ↦ hilbertContractionRate_lt_one h u

/-- Uniform initial Hilbert projective diameter bound
$H_0 = \log\bigl(1 / (\varepsilon_{\min}^2 \varepsilon)^2\bigr)$ after one observation-action
step (`L1081`). -/
noncomputable def hilbertInitDiameter [Fintype U] [Nonempty U] {m : POMDPModel X Y U}
    (h : MixingKernelAssumption m) : ℝ :=
  Real.log (1 / ((Finset.univ.inf' Finset.univ_nonempty h.transMixingEps) ^ 2 * h.obsEps) ^ 2)

lemma hilbertInitDiameter_nonneg [Fintype U] [Nonempty U] {m : POMDPModel X Y U}
    (h : MixingKernelAssumption m) :
    0 ≤ hilbertInitDiameter h := by
  obtain ⟨uMin, _, hmin⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty h.transMixingEps
  have hmix := (isProjectiveMixingKernel_iff _ _ _).mp (h.trans_mixing uMin)
  have heps0 : 0 < h.transMixingEps uMin := hmix.1
  have heps1 : h.transMixingEps uMin ≤ 1 := hmix.2.1
  have hsq0 : 0 < (h.transMixingEps uMin) ^ 2 := sq_pos_of_pos heps0
  have hsq1 : (h.transMixingEps uMin) ^ 2 ≤ 1 := by nlinarith
  have hp0 : 0 < (h.transMixingEps uMin) ^ 2 * h.obsEps := mul_pos hsq0 h.obsEps_pos
  have hp1 : (h.transMixingEps uMin) ^ 2 * h.obsEps ≤ 1 := by
    nlinarith [h.obsEps_pos, h.obsEps_le_one]
  have hsqp0 : 0 < ((h.transMixingEps uMin) ^ 2 * h.obsEps) ^ 2 := sq_pos_of_pos hp0
  have hsqp1 : ((h.transMixingEps uMin) ^ 2 * h.obsEps) ^ 2 ≤ 1 := by nlinarith
  rw [hilbertInitDiameter, hmin]
  exact Real.log_nonneg ((one_le_div hsqp0).mpr hsqp1)

end HilbertAssumptions

/-! ### Lemma `clm`, Lemma `h_bound`, Theorem `d`, Lemma `L_t_n`, and Corollary `cor_kara_y` -/

section HilbertFilterStability

variable {X Y U : Type*} [MeasurableSpace X]
variable [MeasurableSpace Y] [MeasurableSingletonClass Y]
variable [MeasurableSpace U]

private lemma bayesFilter_coe_eq_boltzmannGibbs_bind (m : POMDPModel X Y U)
    (h : MixingKernelAssumption m) (z : BeliefSpace X) (u : U) (y : Y) :
    ((bayesFilter m z u y : BeliefSpace X) : Measure X) =
      boltzmannGibbs (obsLikelihood m y) (actionKernel m u ∘ₘ (z : Measure X)) := by
  have hpos : 0 < obsProb m z u y := by
    rw [obsProb_def, initObsProb_def, measureEval_apply]
    refine h.obsEps_pos.trans_le ?_
    calc
      h.obsEps = ∫ _ : X, h.obsEps ∂((beliefStep m z u : BeliefSpace X) : Measure X) := by simp
      _ ≤ ∫ x, obsLikelihood m y x ∂((beliefStep m z u : BeliefSpace X) : Measure X) :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ h.obsEps_pos.le)
              (integrable_obsLikelihood m (beliefStep m z u) y)
              (Filter.Eventually.of_forall fun x ↦ h.obs_lower x y)
  have hpos0 : 0 < initObsProb m (beliefStep m z u) y := by
    simpa only [obsProb_def] using hpos
  rw [bayesFilter_def, bayesFilter0_def]
  simp only [hpos0, ↓reduceDIte, ProbabilityMeasure.coe_mk, beliefStep_coe]

/-- Comparability of one-step Bayesian updates (`L1072`): under `MixingKernelAssumption`, for any
two prior beliefs $z_1, z_2 \in \mathcal{P}(\mathbb{X})$, any action $u$, and any observation $y$,
$F(z_1, u, y)$ and $F(z_2, u, y)$ are comparable measures. -/
theorem comparableMeasures_bayesFilter (m : POMDPModel X Y U) (h : MixingKernelAssumption m)
    (z₁ z₂ : BeliefSpace X) (u : U) (y : Y) :
    ComparableMeasures ((bayesFilter m z₁ u y : BeliefSpace X) : Measure X)
      ((bayesFilter m z₂ u y : BeliefSpace X) : Measure X) := by
  rw [bayesFilter_coe_eq_boltzmannGibbs_bind m h z₁ u y,
    bayesFilter_coe_eq_boltzmannGibbs_bind m h z₂ u y]
  exact (h.trans_mixing u).comparableMeasures_boltzmannGibbs_bind
    (measurable_obsLikelihood m y) h.obsEps_pos
    (fun x ↦ ⟨h.obs_lower x y, obsLikelihood_le_one m y x⟩)
    (z₁ : Measure X) (z₂ : Measure X)

/-- One-step Hilbert diameter bound (`L1081`): under `MixingKernelAssumption`, for any prior
beliefs $z_1, z_2 \in \mathcal{P}(\mathbb{X})$, action $u \in \mathbb{U}$, and observation $y$,
$h(F(z_1, u, y), F(z_2, u, y)) \le \text{hilbertInitDiameter } h$. -/
theorem hilbertProjDist_bayesFilter_le_initDiameter [Fintype U] [Nonempty U]
    (m : POMDPModel X Y U) (h : MixingKernelAssumption m)
    (z₁ z₂ : BeliefSpace X) (u : U) (y : Y) :
    hilbertProjDist ((bayesFilter m z₁ u y : BeliefSpace X) : Measure X)
      ((bayesFilter m z₂ u y : BeliefSpace X) : Measure X) ≤ hilbertInitDiameter h := by
  rw [bayesFilter_coe_eq_boltzmannGibbs_bind m h z₁ u y,
    bayesFilter_coe_eq_boltzmannGibbs_bind m h z₂ u y]
  have h1 := (h.trans_mixing u).hilbertProjDist_boltzmannGibbs_bind_le_of_prob
    (measurable_obsLikelihood m y) h.obsEps_pos h.obsEps_le_one
    (fun x ↦ ⟨h.obs_lower x y, obsLikelihood_le_one m y x⟩)
    (z₁ : Measure X) (z₂ : Measure X)
  refine h1.trans ?_
  obtain ⟨uMin, _, hmin⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty h.transMixingEps
  have hmix_u := (isProjectiveMixingKernel_iff _ _ _).mp (h.trans_mixing u)
  have hmix_min := (isProjectiveMixingKernel_iff _ _ _).mp (h.trans_mixing uMin)
  have hle_eps : h.transMixingEps uMin ≤ h.transMixingEps u := by
    rw [← hmin]
    exact Finset.inf'_le h.transMixingEps (Finset.mem_univ u)
  have hsq_le : (h.transMixingEps uMin) ^ 2 ≤ (h.transMixingEps u) ^ 2 := by
    nlinarith [hmix_min.1, hmix_u.1]
  have hp_pos : 0 < ((h.transMixingEps uMin) ^ 2 * h.obsEps) ^ 2 :=
    sq_pos_of_pos (mul_pos (sq_pos_of_pos hmix_min.1) h.obsEps_pos)
  have hp_le : ((h.transMixingEps uMin) ^ 2 * h.obsEps) ^ 2 ≤
      ((h.transMixingEps u) ^ 2 * h.obsEps) ^ 2 := by
    have hprod_le : (h.transMixingEps uMin) ^ 2 * h.obsEps ≤
        (h.transMixingEps u) ^ 2 * h.obsEps :=
      mul_le_mul_of_nonneg_right hsq_le h.obsEps_pos.le
    have hprod_nn : 0 ≤ (h.transMixingEps uMin) ^ 2 * h.obsEps :=
      mul_nonneg (sq_nonneg _) h.obsEps_pos.le
    nlinarith
  rw [hilbertInitDiameter, hmin]
  exact Real.log_le_log (one_div_pos.mpr (sq_pos_of_pos
    (mul_pos (sq_pos_of_pos hmix_u.1) h.obsEps_pos)))
    (one_div_le_one_div_of_le hp_pos hp_le)

/-- Lemma `clm` (`L1042–1056`): under `MixingKernelAssumption`, for any comparable prior beliefs
$z_1, z_2 \in \mathcal{P}(\mathbb{X})$, any action $u \in \mathbb{U}$, and any observation
$y \in \mathbb{Y}$,
$$h(F(z_1, u, y), F(z_2, u, y)) \le
\frac{1 - \varepsilon_u^2 \varepsilon}{1 + \varepsilon_u^2 \varepsilon} h(z_1, z_2).$$ -/
theorem hilbertProjDist_bayesFilter_le (m : POMDPModel X Y U) (h : MixingKernelAssumption m)
    {z₁ z₂ : BeliefSpace X}
    (hcomp : ComparableMeasures (z₁ : Measure X) (z₂ : Measure X))
    (u : U) (y : Y) :
    hilbertProjDist ((bayesFilter m z₁ u y : BeliefSpace X) : Measure X)
      ((bayesFilter m z₂ u y : BeliefSpace X) : Measure X) ≤
      hilbertContractionRate h u * hilbertProjDist (z₁ : Measure X) (z₂ : Measure X) := by
  rw [bayesFilter_coe_eq_boltzmannGibbs_bind m h z₁ u y,
    bayesFilter_coe_eq_boltzmannGibbs_bind m h z₂ u y]
  exact (h.trans_mixing u).hilbertProjDist_boltzmannGibbs_bind_le
    (measurable_obsLikelihood m y) h.obsEps_pos h.obsEps_le_one
    (fun x ↦ ⟨h.obs_lower x y, obsLikelihood_le_one m y x⟩) hcomp

/-- Length-1 initial sub-window `(y_0, y_1; u_0)` extracted from an `(N + 1)`-step window
`I : InfoWindow Y U (N + 1)`, corresponding to $Z_1 = F(z_0, u_0, y_1)$ in `L1066`. -/
def headOneWindow {Y U : Type*} {N : ℕ} (I : InfoWindow Y U (N + 1)) : InfoWindow Y U 1 :=
  (fun i : Fin 2 ↦ I.1 ⟨i.val, by omega⟩, fun _ : Fin 1 ↦ I.2 ⟨0, Nat.zero_lt_succ N⟩)

lemma windowBelief_headOneWindow (m : POMDPModel X Y U) (zMinus : BeliefSpace X)
    {N : ℕ} (I : InfoWindow Y U (N + 1)) :
    windowBelief m zMinus (headOneWindow I) =
      bayesFilter m (bayesFilter0 m zMinus (I.1 0))
        (I.2 ⟨0, Nat.zero_lt_succ N⟩) (I.1 ⟨1, by omega⟩) := by
  rw [windowBelief_succ, windowBelief_zero]
  rfl

/-- Lemma `h_bound` (`L1062–1069`): under `MixingKernelAssumption`, for any $N \ge 1$ (written
$N + 1$), any two prior beliefs $z, z^* \in \mathcal{P}(\mathbb{X})$, and any realization
$I^{N+1}$, the updated beliefs $Z_{N+1} = \psi(z, I^{N+1})$ and $Z_{N+1}^* = \psi(z^*, I^{N+1})$
are comparable and satisfy
$$h(Z_{N+1}, Z_{N+1}^*) \le r^N h(Z_1, Z_1^*) \le r^N H_0.$$ -/
theorem comparableMeasures_windowBelief_succ (m : POMDPModel X Y U)
    (h : MixingKernelAssumption m) (z zStar : BeliefSpace X) :
    ∀ (N : ℕ) (I : InfoWindow Y U (N + 1)),
      ComparableMeasures ((windowBelief m z I : BeliefSpace X) : Measure X)
        ((windowBelief m zStar I : BeliefSpace X) : Measure X)
  | 0, I => by
      have heq : I = headOneWindow I := by
        refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
        · fin_cases i <;> rfl
        · fin_cases j; rfl
      rw [heq, windowBelief_headOneWindow, windowBelief_headOneWindow]
      exact comparableMeasures_bayesFilter m h _ _ _ _
  | N + 1, I => by
      rw [windowBelief_succ, windowBelief_succ]
      exact comparableMeasures_bayesFilter m h _ _ _ _

theorem hilbertProjDist_windowBelief_succ_le [Fintype U] [Nonempty U]
    (m : POMDPModel X Y U) (h : MixingKernelAssumption m) (z zStar : BeliefSpace X) :
    ∀ (N : ℕ) (I : InfoWindow Y U (N + 1)),
      hilbertProjDist ((windowBelief m z I : BeliefSpace X) : Measure X)
        ((windowBelief m zStar I : BeliefSpace X) : Measure X) ≤
        (supHilbertContractionRate h) ^ N *
          hilbertProjDist ((windowBelief m z (headOneWindow I) : BeliefSpace X) : Measure X)
            ((windowBelief m zStar (headOneWindow I) : BeliefSpace X) : Measure X)
  | 0, I => by
      have heq : I = headOneWindow I := by
        refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
        · fin_cases i <;> rfl
        · fin_cases j; rfl
      rw [pow_zero, one_mul, ← heq]
  | N + 1, I => by
      have hhead : headOneWindow (initInfoWindow I) = headOneWindow I := by
        refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
        · fin_cases i <;> rfl
        · fin_cases j; rfl
      have hcomp := comparableMeasures_windowBelief_succ m h z zStar N (initInfoWindow I)
      have hih := hilbertProjDist_windowBelief_succ_le m h z zStar N (initInfoWindow I)
      rw [hhead] at hih
      rw [windowBelief_succ, windowBelief_succ]
      calc
        hilbertProjDist
            ((bayesFilter m (windowBelief m z (initInfoWindow I))
              (I.2 (Fin.last (N + 1))) (I.1 (Fin.last (N + 2))) : BeliefSpace X) : Measure X)
            ((bayesFilter m (windowBelief m zStar (initInfoWindow I))
              (I.2 (Fin.last (N + 1))) (I.1 (Fin.last (N + 2))) : BeliefSpace X) : Measure X)
            ≤ hilbertContractionRate h (I.2 (Fin.last (N + 1))) *
                hilbertProjDist
                  ((windowBelief m z (initInfoWindow I) : BeliefSpace X) : Measure X)
                  ((windowBelief m zStar (initInfoWindow I) : BeliefSpace X) : Measure X) :=
              hilbertProjDist_bayesFilter_le m h hcomp _ _
        _ ≤ supHilbertContractionRate h *
              ((supHilbertContractionRate h) ^ N *
                hilbertProjDist ((windowBelief m z (headOneWindow I) : BeliefSpace X) : Measure X)
                  ((windowBelief m zStar (headOneWindow I) : BeliefSpace X) : Measure X)) :=
              mul_le_mul (hilbertContractionRate_le_sup h _) hih
                (hilbertProjDist_nonneg _ _) (supHilbertContractionRate_nonneg h)
        _ = (supHilbertContractionRate h) ^ (N + 1) *
              hilbertProjDist ((windowBelief m z (headOneWindow I) : BeliefSpace X) : Measure X)
                ((windowBelief m zStar (headOneWindow I) : BeliefSpace X) : Measure X) := by
              rw [pow_succ']
              ring

theorem hilbertProjDist_windowBelief_succ_le_const [Fintype U] [Nonempty U]
    (m : POMDPModel X Y U) (h : MixingKernelAssumption m) (z zStar : BeliefSpace X)
    (N : ℕ) (I : InfoWindow Y U (N + 1)) :
    hilbertProjDist ((windowBelief m z I : BeliefSpace X) : Measure X)
      ((windowBelief m zStar I : BeliefSpace X) : Measure X) ≤
      (supHilbertContractionRate h) ^ N * hilbertInitDiameter h := by
  refine (hilbertProjDist_windowBelief_succ_le m h z zStar N I).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (supHilbertContractionRate_nonneg h) N)
  rw [windowBelief_headOneWindow, windowBelief_headOneWindow]
  exact hilbertProjDist_bayesFilter_le_initDiameter m h _ _ _ _

/-- Pointwise total variation distance between window beliefs under two priors $z, z^*$. -/
noncomputable def windowBeliefTvDist (m : POMDPModel X Y U) (z zStar : BeliefSpace X)
    {N : ℕ} (I : InfoWindow Y U N) : ℝ :=
  tvDist ((windowBelief m z I : BeliefSpace X) : Measure X)
    ((windowBelief m zStar I : BeliefSpace X) : Measure X)

/-- Uniform sample-path total-variation filter stability $\bar{L}_{TV}^N$ (`eq. TVUnifB`,
`L965–969`):
$$\bar{L}_{TV}^N = \sup_{z \in \mathcal{P}(\mathbb{X})} \sup_{I^N}
\|P^z(X_N \in \cdot \mid I^N) - P^{z^*}(X_N \in \cdot \mid I^N)\|_{TV}.$$ -/
noncomputable def uniformTvStability (m : POMDPModel X Y U) (zStar : BeliefSpace X)
    (N : ℕ) : ℝ :=
  ⨆ (z : BeliefSpace X) (I : InfoWindow Y U N), windowBeliefTvDist m z zStar I

lemma windowBeliefTvDist_le_two (m : POMDPModel X Y U) (z zStar : BeliefSpace X)
    {N : ℕ} (I : InfoWindow Y U N) :
    windowBeliefTvDist m z zStar I ≤ 2 := by
  rw [windowBeliefTvDist]
  exact tvDist_le_add.trans_eq (by simp; norm_num)

/-- Theorem `d` (`L1075–1086`): under `MixingKernelAssumption`, for all $N \ge 1$ (written
$N + 1$), the uniform sample-path total variation distance satisfies
$$\bar{L}_{TV}^{N+1} \le r^N \left(\frac{2}{\log 3} H_0\right).$$ -/
theorem uniformTvStability_succ_le [Fintype U] [Nonempty U]
    (m : POMDPModel X Y U) (h : MixingKernelAssumption m)
    (zStar : BeliefSpace X) (N : ℕ) :
    uniformTvStability m zStar (N + 1) ≤
      (supHilbertContractionRate h) ^ N * ((2 / Real.log 3) * hilbertInitDiameter h) := by
  have hrhs_nonneg : 0 ≤
      (supHilbertContractionRate h) ^ N * ((2 / Real.log 3) * hilbertInitDiameter h) :=
    mul_nonneg (pow_nonneg (supHilbertContractionRate_nonneg h) N)
      (mul_nonneg (div_nonneg zero_le_two (Real.log_nonneg (by norm_num)))
        (hilbertInitDiameter_nonneg h))
  by_cases hX : Nonempty X
  · have : Nonempty (BeliefSpace X) := ⟨⟨Measure.dirac (Classical.arbitrary X), inferInstance⟩⟩
    by_cases hY : Nonempty Y
    · have : Nonempty (InfoWindow Y U (N + 1)) :=
        ⟨(fun _ ↦ Classical.arbitrary Y, fun _ ↦ Classical.arbitrary U)⟩
      refine ciSup_le fun z ↦ ciSup_le fun I ↦ ?_
      have hcomp := comparableMeasures_windowBelief_succ m h z zStar N I
      have htv := tvDist_le_two_div_log_three_mul_hilbertProjDist
        ((windowBelief m z I : BeliefSpace X) : Measure X)
        ((windowBelief m zStar I : BeliefSpace X) : Measure X) hcomp
      have hh := hilbertProjDist_windowBelief_succ_le_const m h z zStar N I
      have hlog3 : 0 ≤ 2 / Real.log 3 := div_nonneg zero_le_two (Real.log_nonneg (by norm_num))
      calc
        windowBeliefTvDist m z zStar I
            ≤ (2 / Real.log 3) *
                hilbertProjDist ((windowBelief m z I : BeliefSpace X) : Measure X)
                  ((windowBelief m zStar I : BeliefSpace X) : Measure X) := htv
        _ ≤ (2 / Real.log 3) * ((supHilbertContractionRate h) ^ N * hilbertInitDiameter h) :=
              mul_le_mul_of_nonneg_left hh hlog3
        _ = (supHilbertContractionRate h) ^ N *
              ((2 / Real.log 3) * hilbertInitDiameter h) := by ring
    · have : IsEmpty (InfoWindow Y U (N + 1)) := ⟨fun I ↦ hY ⟨I.1 0⟩⟩
      simp [uniformTvStability, hrhs_nonneg]
  · have : IsEmpty (BeliefSpace X) :=
      ⟨fun z ↦ hX (nonempty_of_isProbabilityMeasure (z : Measure X))⟩
    simp [uniformTvStability, hrhs_nonneg]

/-- Expected total-variation filter stability $L_t^N$ (`L1090–1096`) at lag $t$ with window
size $N$. -/
noncomputable def expectedTvStability [Fintype Y] [Fintype U] [Nonempty U]
    (m : POMDPModel X Y U) (z₀ zStar : BeliefSpace X) (N t : ℕ) : ℝ :=
  maxInitWindowExpectation m z₀ N fun I₀ ↦
    maxWindowStepExpectation m t
      (fun zHat ↦ windowBeliefTvDist m zHat.1 zStar zHat.2) (z₀, I₀)

lemma expectedTvStability_le_uniformTvStability [Fintype Y] [Fintype U] [Nonempty U]
    (m : POMDPModel X Y U) (z₀ zStar : BeliefSpace X) (N t : ℕ) :
    expectedTvStability m z₀ zStar N t ≤ uniformTvStability m zStar N := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure (z₀ : Measure X)
  have : Nonempty (BeliefSpace X) := ⟨z₀⟩
  have hb : BddAbove (Set.range fun z : BeliefSpace X ↦
      ⨆ (I : InfoWindow Y U N), windowBeliefTvDist m z zStar I) := by
    refine ⟨2, fun y hy ↦ ?_⟩
    obtain ⟨z, rfl⟩ := hy
    by_cases hY : Nonempty Y
    · have : Nonempty (InfoWindow Y U N) :=
        ⟨(fun _ ↦ Classical.arbitrary Y, fun _ ↦ Classical.arbitrary U)⟩
      exact ciSup_le fun I ↦ windowBeliefTvDist_le_two m z zStar I
    · have : IsEmpty (InfoWindow Y U N) := ⟨fun I ↦ hY ⟨I.1 0⟩⟩
      simp
  have hpoint : ∀ zHat : ExtWindowState X Y U N,
      windowBeliefTvDist m zHat.1 zStar zHat.2 ≤ uniformTvStability m zStar N := by
    intro zHat
    have : Nonempty (InfoWindow Y U N) := ⟨zHat.2⟩
    have hbI : BddAbove (Set.range fun I : InfoWindow Y U N ↦
        windowBeliefTvDist m zHat.1 zStar I) :=
      ⟨2, fun y hy ↦ by obtain ⟨I, rfl⟩ := hy; exact windowBeliefTvDist_le_two m _ _ I⟩
    exact (le_ciSup hbI zHat.2).trans (le_ciSup hb zHat.1)
  calc
    expectedTvStability m z₀ zStar N t
        ≤ maxInitWindowExpectation m z₀ N (fun _ ↦ uniformTvStability m zStar N) :=
          maxInitWindowExpectation_mono m z₀ N fun I₀ ↦
            (maxWindowStepExpectation_mono m t hpoint (z₀, I₀)).trans_eq
              (maxWindowStepExpectation_const m t _ _)
    _ = uniformTvStability m zStar N := maxInitWindowExpectation_const m z₀ N _

/-- Lemma `L_t_n` (`L1090–1096`): under `MixingKernelAssumption`, for all $N \ge 1$ (written
$N + 1$) and $t \ge 0$,
$$L_t^{N+1} \le r^N \left(\frac{2}{\log 3} H_0\right).$$ -/
theorem expectedTvStability_succ_le [Fintype Y] [Fintype U] [Nonempty U]
    (m : POMDPModel X Y U) (h : MixingKernelAssumption m)
    (z₀ zStar : BeliefSpace X) (N t : ℕ) :
    expectedTvStability m z₀ zStar (N + 1) t ≤
      (supHilbertContractionRate h) ^ N * ((2 / Real.log 3) * hilbertInitDiameter h) :=
  (expectedTvStability_le_uniformTvStability m z₀ zStar (N + 1) t).trans
    (uniformTvStability_succ_le m h zStar N)

end HilbertFilterStability

/-! ### TV Series Policy-Loss Bound and Corollary `cor_kara_y` -/

section HilbertPolicyLoss

variable {X Y U : Type*} [MeasurableSpace X]
variable [MeasurableSpace Y] [Fintype Y] [MeasurableSingletonClass Y]
variable [MeasurableSpace U] [Fintype U] [Nonempty U]

omit [Fintype Y] [Fintype U] [Nonempty U] in
private lemma abs_approxWindowCost_sub_beliefCost_le_tv (m : POMDPModel X Y U)
    (zStar : BeliefSpace X) {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x u, |m.cost x u| ≤ C)
    {N : ℕ} (zHat : ExtWindowState X Y U N) (u : U) :
    |approxWindowCost m zStar zHat.2 u - beliefCost m (windowBelief m zHat.1 zHat.2) u| ≤
      C * windowBeliefTvDist m zHat.1 zStar zHat.2 := by
  change |beliefCost m (windowBelief m zStar zHat.2) u -
      beliefCost m (windowBelief m zHat.1 zHat.2) u| ≤ _
  rw [beliefCost_def, beliefCost_def, ← measureEval_apply, ← measureEval_apply,
    abs_sub_comm, windowBeliefTvDist, mul_comm]
  have hbm : IsBoundedMeasurable (fun x : X ↦ m.cost x u) :=
    ⟨m.measurable_cost.comp (measurable_id.prodMk measurable_const), C, fun x ↦ hbound x u⟩
  exact (abs_measureEval_sub_le_tvDist_mul_supNorm _ _ hbm).trans
    (mul_le_mul_of_nonneg_left (supNorm_le_of_nonneg hC fun x ↦ hbound x u) tvDist_nonneg)

omit [Fintype U] [Nonempty U] in
private lemma abs_obsProb_sub_le_tv (m : POMDPModel X Y U) (z₁ z₂ : BeliefSpace X) (u : U) :
    ∑ y' : Y, |obsProb m z₁ u y' - obsProb m z₂ u y'| ≤
      tvDist (z₁ : Measure X) (z₂ : Measure X) := by
  classical
  let f : Y → ℝ := fun y' ↦ if obsProb m z₂ u y' ≤ obsProb m z₁ u y' then 1 else -1
  have hf_abs : ∀ y' : Y, |f y'| ≤ 1 := fun y' ↦ by
    dsimp only [f]; split_ifs <;> norm_num
  let φ : X → ℝ := fun x₁ ↦ ∑ y' : Y, f y' * obsLikelihood m y' x₁
  have hφ_meas : Measurable φ :=
    Finset.measurable_sum _ fun y' _ ↦ measurable_const.mul (measurable_obsLikelihood m y')
  have hφ_bound : ∀ x₁ : X, |φ x₁| ≤ 1 := by
    intro x₁
    calc
      |φ x₁| ≤ ∑ y' : Y, |f y' * obsLikelihood m y' x₁| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y' : Y, 1 * obsLikelihood m y' x₁ := by
            refine Finset.sum_le_sum fun y' _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (obsLikelihood_nonneg m y' x₁)]
            exact mul_le_mul_of_nonneg_right (hf_abs y') (obsLikelihood_nonneg m y' x₁)
      _ = 1 := by simp only [one_mul]; exact sum_obsLikelihood_eq_one m x₁
  have hφ_bm : IsBoundedMeasurable φ := ⟨hφ_meas, 1, hφ_bound⟩
  have hsingle : ∀ z : BeliefSpace X,
      ∑ y' : Y, f y' * obsProb m z u y' =
        measureEval ((beliefStep m z u : BeliefSpace X) : Measure X) φ := by
    intro z
    have hint_sum : ∀ s : Finset Y,
        Integrable (fun x₁ ↦ ∑ y' ∈ s, f y' * obsLikelihood m y' x₁)
          ((beliefStep m z u : BeliefSpace X) : Measure X) ∧
        ∑ y' ∈ s, ∫ x₁, f y' * obsLikelihood m y' x₁
          ∂((beliefStep m z u : BeliefSpace X) : Measure X) =
        ∫ x₁, (∑ y' ∈ s, f y' * obsLikelihood m y' x₁)
          ∂((beliefStep m z u : BeliefSpace X) : Measure X) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          have hint_a := (integrable_obsLikelihood m (beliefStep m z u) a).const_mul (f a)
          refine ⟨?_, ?_⟩
          · simp only [Finset.sum_insert ha]
            exact hint_a.add ih.1
          · rw [Finset.sum_insert ha, ih.2, ← integral_add hint_a ih.1]
            refine integral_congr_ae (Filter.Eventually.of_forall fun x₁ ↦ ?_)
            simp [Finset.sum_insert ha]
    rw [measureEval_apply, ← (hint_sum Finset.univ).2]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    rw [obsProb_def, initObsProb_def, measureEval_apply, integral_const_mul]
  have habs_eq : ∑ y' : Y, |obsProb m z₁ u y' - obsProb m z₂ u y'| =
      ∑ y' : Y, f y' * obsProb m z₁ u y' - ∑ y' : Y, f y' * obsProb m z₂ u y' := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    dsimp only [f]
    split_ifs with hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; ring
    · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hle))]; ring
  rw [habs_eq, hsingle z₁, hsingle z₂]
  have hstep_tv :
      tvDist ((beliefStep m z₁ u : BeliefSpace X) : Measure X)
        ((beliefStep m z₂ u : BeliefSpace X) : Measure X) ≤
        tvDist (z₁ : Measure X) (z₂ : Measure X) := by
    rw [beliefStep_coe, beliefStep_coe]
    exact tvDist_comp_le (actionKernel m u) (by simp)
  calc
    measureEval ((beliefStep m z₁ u : BeliefSpace X) : Measure X) φ -
        measureEval ((beliefStep m z₂ u : BeliefSpace X) : Measure X) φ
        ≤ |measureEval ((beliefStep m z₁ u : BeliefSpace X) : Measure X) φ -
            measureEval ((beliefStep m z₂ u : BeliefSpace X) : Measure X) φ| := le_abs_self _
    _ ≤ tvDist ((beliefStep m z₁ u : BeliefSpace X) : Measure X)
          ((beliefStep m z₂ u : BeliefSpace X) : Measure X) * supNorm φ :=
          abs_measureEval_sub_le_tvDist_mul_supNorm _ _ hφ_bm
    _ ≤ tvDist (z₁ : Measure X) (z₂ : Measure X) * 1 :=
          mul_le_mul hstep_tv (supNorm_le_of_nonneg zero_le_one hφ_bound)
            (supNorm_nonneg φ) tvDist_nonneg
    _ = tvDist (z₁ : Measure X) (z₂ : Measure X) := mul_one _

private lemma oneStep_value_diff_le_tv {m : POMDPModel X Y U} (zStar : BeliefSpace X)
    {β C : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hC : 0 ≤ C)
    (hbound : ∀ x u, |m.cost x u| ≤ C) {N : ℕ} (zHat : ExtWindowState X Y U N) :
    |extApproxValue m zStar β zHat - extOptimalValue m β C zHat| ≤
      (C / (1 - β)) * windowBeliefTvDist m zHat.1 zStar zHat.2 +
        β * maxWindowStepExpectation m 1
          (fun w ↦ |extApproxValue m zStar β w - extOptimalValue m β C w|) zHat := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have hJ_bound : ∀ I : InfoWindow Y U N, |approxOptimalValue m zStar β N I| ≤ C / (1 - β) :=
    abs_approxOptimalValue_le m zStar hβ₀ hβ₁ hbound N
  have happrox : extApproxValue m zStar β zHat =
      Finset.univ.inf' Finset.univ_nonempty fun u ↦
        approxWindowCost m zStar zHat.2 u +
          β * ∑ y' : Y,
            extApproxValue m zStar β (stepExtWindow m zHat u y') *
              approxWindowObsProb m zStar zHat.2 u y' := by
    change approxOptimalValue m zStar β N zHat.2 = _
    rw [← congrFun (approxOptimalValue_fixedPt m zStar hβ₀ hβ₁ N) zHat.2]
    rfl
  have hopt : extOptimalValue m β C zHat =
      Finset.univ.inf' Finset.univ_nonempty fun u ↦
        beliefCost m (windowBelief m zHat.1 zHat.2) u +
          β * ∑ y' : Y,
            extOptimalValue m β C (stepExtWindow m zHat u y') *
              obsProb m (windowBelief m zHat.1 zHat.2) u y' := by
    change optimalBeliefValue m β C (windowBelief m zHat.1 zHat.2) = _
    rw [optimalBeliefValue_eq_inf m hβ₀ hβ₁ hbound]
    refine Finset.inf'_congr Finset.univ_nonempty rfl fun u _ ↦ ?_
    congr 1; congr 1
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    rw [stepExtWindow_def]
    change optimalBeliefValue m β C (bayesFilter m (windowBelief m zHat.1 zHat.2) u y') *
        obsProb m (windowBelief m zHat.1 zHat.2) u y' =
      optimalBeliefValue m β C
        (windowBelief m (predictorUpdate m zHat.1 (zHat.2.1 0) (oldestAction zHat.2 u))
          (shiftInfoWindow zHat.2 u y')) *
        obsProb m (windowBelief m zHat.1 zHat.2) u y'
    rw [windowBelief_shift]
  have hinf_le :
      |Finset.univ.inf' Finset.univ_nonempty (fun u ↦
          approxWindowCost m zStar zHat.2 u +
            β * ∑ y' : Y,
              extApproxValue m zStar β (stepExtWindow m zHat u y') *
                approxWindowObsProb m zStar zHat.2 u y') -
        Finset.univ.inf' Finset.univ_nonempty (fun u ↦
          beliefCost m (windowBelief m zHat.1 zHat.2) u +
            β * ∑ y' : Y,
              extOptimalValue m β C (stepExtWindow m zHat u y') *
                obsProb m (windowBelief m zHat.1 zHat.2) u y')| ≤
      Finset.univ.sup' Finset.univ_nonempty fun u ↦
        |(approxWindowCost m zStar zHat.2 u +
            β * ∑ y' : Y,
              extApproxValue m zStar β (stepExtWindow m zHat u y') *
                approxWindowObsProb m zStar zHat.2 u y') -
          (beliefCost m (windowBelief m zHat.1 zHat.2) u +
            β * ∑ y' : Y,
              extOptimalValue m β C (stepExtWindow m zHat u y') *
                obsProb m (windowBelief m zHat.1 zHat.2) u y')| := by
    rw [abs_le]
    constructor
    · rw [neg_le_sub_iff_le_add]
      suffices hsub :
          Finset.univ.inf' Finset.univ_nonempty (fun u ↦
            beliefCost m (windowBelief m zHat.1 zHat.2) u +
              β * ∑ y' : Y,
                extOptimalValue m β C (stepExtWindow m zHat u y') *
                  obsProb m (windowBelief m zHat.1 zHat.2) u y') -
            Finset.univ.sup' Finset.univ_nonempty (fun u ↦
              |(approxWindowCost m zStar zHat.2 u +
                  β * ∑ y' : Y,
                    extApproxValue m zStar β (stepExtWindow m zHat u y') *
                      approxWindowObsProb m zStar zHat.2 u y') -
                (beliefCost m (windowBelief m zHat.1 zHat.2) u +
                  β * ∑ y' : Y,
                    extOptimalValue m β C (stepExtWindow m zHat u y') *
                      obsProb m (windowBelief m zHat.1 zHat.2) u y')|) ≤
            Finset.univ.inf' Finset.univ_nonempty (fun u ↦
              approxWindowCost m zStar zHat.2 u +
                β * ∑ y' : Y,
                  extApproxValue m zStar β (stepExtWindow m zHat u y') *
                    approxWindowObsProb m zStar zHat.2 u y') by linarith
      refine Finset.le_inf' Finset.univ_nonempty _ fun u hu ↦ ?_
      have h1 := Finset.inf'_le (fun v ↦
        beliefCost m (windowBelief m zHat.1 zHat.2) v +
          β * ∑ y' : Y,
            extOptimalValue m β C (stepExtWindow m zHat v y') *
              obsProb m (windowBelief m zHat.1 zHat.2) v y') hu
      have h2 := (le_abs_self
        ((beliefCost m (windowBelief m zHat.1 zHat.2) u +
            β * ∑ y' : Y,
              extOptimalValue m β C (stepExtWindow m zHat u y') *
                obsProb m (windowBelief m zHat.1 zHat.2) u y') -
          (approxWindowCost m zStar zHat.2 u +
            β * ∑ y' : Y,
              extApproxValue m zStar β (stepExtWindow m zHat u y') *
                approxWindowObsProb m zStar zHat.2 u y'))).trans
        (by simpa only [abs_sub_comm] using Finset.le_sup' (fun v ↦
          |(approxWindowCost m zStar zHat.2 v +
              β * ∑ y' : Y,
                extApproxValue m zStar β (stepExtWindow m zHat v y') *
                  approxWindowObsProb m zStar zHat.2 v y') -
            (beliefCost m (windowBelief m zHat.1 zHat.2) v +
              β * ∑ y' : Y,
                extOptimalValue m β C (stepExtWindow m zHat v y') *
                  obsProb m (windowBelief m zHat.1 zHat.2) v y')|) hu)
      linarith
    · rw [sub_le_iff_le_add]
      suffices hsub :
          Finset.univ.inf' Finset.univ_nonempty (fun u ↦
            approxWindowCost m zStar zHat.2 u +
              β * ∑ y' : Y,
                extApproxValue m zStar β (stepExtWindow m zHat u y') *
                  approxWindowObsProb m zStar zHat.2 u y') -
            Finset.univ.sup' Finset.univ_nonempty (fun u ↦
              |(approxWindowCost m zStar zHat.2 u +
                  β * ∑ y' : Y,
                    extApproxValue m zStar β (stepExtWindow m zHat u y') *
                      approxWindowObsProb m zStar zHat.2 u y') -
                (beliefCost m (windowBelief m zHat.1 zHat.2) u +
                  β * ∑ y' : Y,
                    extOptimalValue m β C (stepExtWindow m zHat u y') *
                      obsProb m (windowBelief m zHat.1 zHat.2) u y')|) ≤
            Finset.univ.inf' Finset.univ_nonempty (fun u ↦
              beliefCost m (windowBelief m zHat.1 zHat.2) u +
                β * ∑ y' : Y,
                  extOptimalValue m β C (stepExtWindow m zHat u y') *
                    obsProb m (windowBelief m zHat.1 zHat.2) u y') by linarith
      refine Finset.le_inf' Finset.univ_nonempty _ fun u hu ↦ ?_
      have h1 := Finset.inf'_le (fun v ↦
        approxWindowCost m zStar zHat.2 v +
          β * ∑ y' : Y,
            extApproxValue m zStar β (stepExtWindow m zHat v y') *
              approxWindowObsProb m zStar zHat.2 v y') hu
      have h2 := (le_abs_self (_ - _)).trans (Finset.le_sup' (fun v ↦
        |(approxWindowCost m zStar zHat.2 v +
            β * ∑ y' : Y,
              extApproxValue m zStar β (stepExtWindow m zHat v y') *
                approxWindowObsProb m zStar zHat.2 v y') -
          (beliefCost m (windowBelief m zHat.1 zHat.2) v +
            β * ∑ y' : Y,
              extOptimalValue m β C (stepExtWindow m zHat v y') *
                obsProb m (windowBelief m zHat.1 zHat.2) v y')|) hu)
      linarith
  rw [happrox, hopt]
  refine hinf_le.trans (Finset.sup'_le Finset.univ_nonempty _ fun u hu ↦ ?_)
  have hsplit :
      (approxWindowCost m zStar zHat.2 u +
          β * ∑ y' : Y,
            extApproxValue m zStar β (stepExtWindow m zHat u y') *
              approxWindowObsProb m zStar zHat.2 u y') -
        (beliefCost m (windowBelief m zHat.1 zHat.2) u +
          β * ∑ y' : Y,
            extOptimalValue m β C (stepExtWindow m zHat u y') *
              obsProb m (windowBelief m zHat.1 zHat.2) u y') =
      (approxWindowCost m zStar zHat.2 u - beliefCost m (windowBelief m zHat.1 zHat.2) u) +
        β * (∑ y' : Y,
          extApproxValue m zStar β (stepExtWindow m zHat u y') *
            (approxWindowObsProb m zStar zHat.2 u y' -
              obsProb m (windowBelief m zHat.1 zHat.2) u y')) +
        β * (∑ y' : Y,
          (extApproxValue m zStar β (stepExtWindow m zHat u y') -
            extOptimalValue m β C (stepExtWindow m zHat u y')) *
            obsProb m (windowBelief m zHat.1 zHat.2) u y') := by
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  have hobs_term :
      |∑ y' : Y,
        extApproxValue m zStar β (stepExtWindow m zHat u y') *
          (approxWindowObsProb m zStar zHat.2 u y' -
            obsProb m (windowBelief m zHat.1 zHat.2) u y')| ≤
        (C / (1 - β)) * windowBeliefTvDist m zHat.1 zStar zHat.2 := by
    calc
      |∑ y' : Y,
          extApproxValue m zStar β (stepExtWindow m zHat u y') *
            (approxWindowObsProb m zStar zHat.2 u y' -
              obsProb m (windowBelief m zHat.1 zHat.2) u y')|
          ≤ ∑ y' : Y,
              |extApproxValue m zStar β (stepExtWindow m zHat u y') *
                (approxWindowObsProb m zStar zHat.2 u y' -
                  obsProb m (windowBelief m zHat.1 zHat.2) u y')| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y' : Y,
            (C / (1 - β)) *
              |approxWindowObsProb m zStar zHat.2 u y' -
                obsProb m (windowBelief m zHat.1 zHat.2) u y'| := by
            refine Finset.sum_le_sum fun y' _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hJ_bound _) (abs_nonneg _)
      _ = (C / (1 - β)) *
            ∑ y' : Y,
              |obsProb m (windowBelief m zHat.1 zHat.2) u y' -
                approxWindowObsProb m zStar zHat.2 u y'| := by
            rw [← Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun y' _ ↦ abs_sub_comm _ _
      _ ≤ (C / (1 - β)) * windowBeliefTvDist m zHat.1 zStar zHat.2 := by
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hC h1β.le)
            change ∑ y' : Y, |obsProb m (windowBelief m zHat.1 zHat.2) u y' -
                obsProb m (windowBelief m zStar zHat.2) u y'| ≤ _
            exact abs_obsProb_sub_le_tv m _ _ u
  have hnext_term :
      |∑ y' : Y,
        (extApproxValue m zStar β (stepExtWindow m zHat u y') -
          extOptimalValue m β C (stepExtWindow m zHat u y')) *
          obsProb m (windowBelief m zHat.1 zHat.2) u y'| ≤
        maxWindowStepExpectation m 1
          (fun w ↦ |extApproxValue m zStar β w - extOptimalValue m β C w|) zHat := by
    calc
      |∑ y' : Y,
          (extApproxValue m zStar β (stepExtWindow m zHat u y') -
            extOptimalValue m β C (stepExtWindow m zHat u y')) *
            obsProb m (windowBelief m zHat.1 zHat.2) u y'|
          ≤ ∑ y' : Y,
              |(extApproxValue m zStar β (stepExtWindow m zHat u y') -
                extOptimalValue m β C (stepExtWindow m zHat u y')) *
                obsProb m (windowBelief m zHat.1 zHat.2) u y'| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y' : Y,
            obsProb m (windowBelief m zHat.1 zHat.2) u y' *
              |extApproxValue m zStar β (stepExtWindow m zHat u y') -
                extOptimalValue m β C (stepExtWindow m zHat u y')| := by
            refine Finset.sum_congr rfl fun y' _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (obsProb_nonneg m _ u y'), mul_comm]
      _ ≤ maxWindowStepExpectation m 1
            (fun w ↦ |extApproxValue m zStar β w - extOptimalValue m β C w|) zHat := by
            rw [maxWindowStepExpectation_succ]
            exact Finset.le_sup' (fun v : U ↦
              ∑ y' : Y, obsProb m (windowBelief m zHat.1 zHat.2) v y' *
                |extApproxValue m zStar β (stepExtWindow m zHat v y') -
                  extOptimalValue m β C (stepExtWindow m zHat v y')|) hu
  rw [hsplit]
  calc
    |(approxWindowCost m zStar zHat.2 u - beliefCost m (windowBelief m zHat.1 zHat.2) u) +
        β * (∑ y' : Y,
          extApproxValue m zStar β (stepExtWindow m zHat u y') *
            (approxWindowObsProb m zStar zHat.2 u y' -
              obsProb m (windowBelief m zHat.1 zHat.2) u y')) +
        β * (∑ y' : Y,
          (extApproxValue m zStar β (stepExtWindow m zHat u y') -
            extOptimalValue m β C (stepExtWindow m zHat u y')) *
            obsProb m (windowBelief m zHat.1 zHat.2) u y')|
        ≤ |approxWindowCost m zStar zHat.2 u - beliefCost m (windowBelief m zHat.1 zHat.2) u| +
            |β * (∑ y' : Y,
              extApproxValue m zStar β (stepExtWindow m zHat u y') *
                (approxWindowObsProb m zStar zHat.2 u y' -
                  obsProb m (windowBelief m zHat.1 zHat.2) u y'))| +
            |β * (∑ y' : Y,
              (extApproxValue m zStar β (stepExtWindow m zHat u y') -
                extOptimalValue m β C (stepExtWindow m zHat u y')) *
                obsProb m (windowBelief m zHat.1 zHat.2) u y')| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ C * windowBeliefTvDist m zHat.1 zStar zHat.2 +
          β * ((C / (1 - β)) * windowBeliefTvDist m zHat.1 zStar zHat.2) +
          β * maxWindowStepExpectation m 1
            (fun w ↦ |extApproxValue m zStar β w - extOptimalValue m β C w|) zHat := by
          rw [abs_mul, abs_mul, abs_of_nonneg hβ₀]
          exact add_le_add
            (add_le_add (abs_approxWindowCost_sub_beliefCost_le_tv m zStar hC hbound zHat u)
              (mul_le_mul_of_nonneg_left hobs_term hβ₀))
            (mul_le_mul_of_nonneg_left hnext_term hβ₀)
    _ = (C / (1 - β)) * windowBeliefTvDist m zHat.1 zStar zHat.2 +
          β * maxWindowStepExpectation m 1
            (fun w ↦ |extApproxValue m zStar β w - extOptimalValue m β C w|) zHat := by
          have hcoeff : C + β * (C / (1 - β)) = C / (1 - β) := by
            field_simp [h1β.ne']; ring
          linarith [show C * windowBeliefTvDist m zHat.1 zStar zHat.2 +
              β * ((C / (1 - β)) * windowBeliefTvDist m zHat.1 zStar zHat.2) =
              (C + β * (C / (1 - β))) * windowBeliefTvDist m zHat.1 zStar zHat.2 by ring,
            congrArg (· * windowBeliefTvDist m zHat.1 zStar zHat.2) hcoeff]

private lemma oneStep_policy_approx_diff_le_tv {m : POMDPModel X Y U} (zStar : BeliefSpace X)
    {β C : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hC : 0 ≤ C)
    (hbound : ∀ x u, |m.cost x u| ≤ C) {N : ℕ} (zHat : ExtWindowState X Y U N) :
    |extWindowPolicyValue m zStar β C zHat - extApproxValue m zStar β zHat| ≤
      (C / (1 - β)) * windowBeliefTvDist m zHat.1 zStar zHat.2 +
        β * maxWindowStepExpectation m 1
          (fun w ↦ |extWindowPolicyValue m zStar β C w - extApproxValue m zStar β w|) zHat := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have hJ_bound : ∀ I : InfoWindow Y U N, |approxOptimalValue m zStar β N I| ≤ C / (1 - β) :=
    abs_approxOptimalValue_le m zStar hβ₀ hβ₁ hbound N
  set uN := extApproxPolicy m zStar β zHat
  have hpol : extWindowPolicyValue m zStar β C zHat =
      beliefCost m (windowBelief m zHat.1 zHat.2) uN +
        β * ∑ y' : Y,
          extWindowPolicyValue m zStar β C (stepExtWindow m zHat uN y') *
            obsProb m (windowBelief m zHat.1 zHat.2) uN y' := by
    simpa only [stepExtWindow_def] using extWindowPolicyValue_eq m zStar hβ₀ hβ₁ hbound zHat
  have happ : extApproxValue m zStar β zHat =
      approxWindowCost m zStar zHat.2 uN +
        β * ∑ y' : Y,
          extApproxValue m zStar β (stepExtWindow m zHat uN y') *
            approxWindowObsProb m zStar zHat.2 uN y' :=
    approxOptimalValue_eq_policy m zStar hβ₀ hβ₁ N zHat.2
  have hsplit :
      extWindowPolicyValue m zStar β C zHat - extApproxValue m zStar β zHat =
        (beliefCost m (windowBelief m zHat.1 zHat.2) uN - approxWindowCost m zStar zHat.2 uN) +
          β * (∑ y' : Y,
            extApproxValue m zStar β (stepExtWindow m zHat uN y') *
              (obsProb m (windowBelief m zHat.1 zHat.2) uN y' -
                approxWindowObsProb m zStar zHat.2 uN y')) +
          β * (∑ y' : Y,
            (extWindowPolicyValue m zStar β C (stepExtWindow m zHat uN y') -
              extApproxValue m zStar β (stepExtWindow m zHat uN y')) *
              obsProb m (windowBelief m zHat.1 zHat.2) uN y') := by
    rw [hpol, happ]
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  have hobs_term :
      |∑ y' : Y,
        extApproxValue m zStar β (stepExtWindow m zHat uN y') *
          (obsProb m (windowBelief m zHat.1 zHat.2) uN y' -
            approxWindowObsProb m zStar zHat.2 uN y')| ≤
        (C / (1 - β)) * windowBeliefTvDist m zHat.1 zStar zHat.2 := by
    calc
      |∑ y' : Y,
          extApproxValue m zStar β (stepExtWindow m zHat uN y') *
            (obsProb m (windowBelief m zHat.1 zHat.2) uN y' -
              approxWindowObsProb m zStar zHat.2 uN y')|
          ≤ ∑ y' : Y,
              |extApproxValue m zStar β (stepExtWindow m zHat uN y') *
                (obsProb m (windowBelief m zHat.1 zHat.2) uN y' -
                  approxWindowObsProb m zStar zHat.2 uN y')| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y' : Y,
            (C / (1 - β)) *
              |obsProb m (windowBelief m zHat.1 zHat.2) uN y' -
                approxWindowObsProb m zStar zHat.2 uN y'| := by
            refine Finset.sum_le_sum fun y' _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hJ_bound _) (abs_nonneg _)
      _ = (C / (1 - β)) *
            ∑ y' : Y,
              |obsProb m (windowBelief m zHat.1 zHat.2) uN y' -
                approxWindowObsProb m zStar zHat.2 uN y'| := (Finset.mul_sum _ _ _).symm
      _ ≤ (C / (1 - β)) * windowBeliefTvDist m zHat.1 zStar zHat.2 := by
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hC h1β.le)
            change ∑ y' : Y, |obsProb m (windowBelief m zHat.1 zHat.2) uN y' -
                obsProb m (windowBelief m zStar zHat.2) uN y'| ≤ _
            exact abs_obsProb_sub_le_tv m _ _ uN
  let diff : ExtWindowState X Y U N → ℝ := fun w ↦
    |extWindowPolicyValue m zStar β C w - extApproxValue m zStar β w|
  have hnext_term :
      |∑ y' : Y,
        (extWindowPolicyValue m zStar β C (stepExtWindow m zHat uN y') -
          extApproxValue m zStar β (stepExtWindow m zHat uN y')) *
          obsProb m (windowBelief m zHat.1 zHat.2) uN y'| ≤
        maxWindowStepExpectation m 1 diff zHat := by
    calc
      |∑ y' : Y,
          (extWindowPolicyValue m zStar β C (stepExtWindow m zHat uN y') -
            extApproxValue m zStar β (stepExtWindow m zHat uN y')) *
            obsProb m (windowBelief m zHat.1 zHat.2) uN y'|
          ≤ ∑ y' : Y,
              |(extWindowPolicyValue m zStar β C (stepExtWindow m zHat uN y') -
                extApproxValue m zStar β (stepExtWindow m zHat uN y')) *
                obsProb m (windowBelief m zHat.1 zHat.2) uN y'| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y' : Y,
            obsProb m (windowBelief m zHat.1 zHat.2) uN y' *
              diff (stepExtWindow m zHat uN y') := by
            refine Finset.sum_congr rfl fun y' _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (obsProb_nonneg m _ uN y'), mul_comm]
      _ ≤ maxWindowStepExpectation m 1 diff zHat := by
            rw [maxWindowStepExpectation_succ]
            exact Finset.le_sup' (fun v : U ↦
              ∑ y' : Y, obsProb m (windowBelief m zHat.1 zHat.2) v y' *
                diff (stepExtWindow m zHat v y')) (Finset.mem_univ uN)
  rw [hsplit]
  calc
    |(beliefCost m (windowBelief m zHat.1 zHat.2) uN - approxWindowCost m zStar zHat.2 uN) +
        β * (∑ y' : Y,
          extApproxValue m zStar β (stepExtWindow m zHat uN y') *
            (obsProb m (windowBelief m zHat.1 zHat.2) uN y' -
              approxWindowObsProb m zStar zHat.2 uN y')) +
        β * (∑ y' : Y,
          (extWindowPolicyValue m zStar β C (stepExtWindow m zHat uN y') -
            extApproxValue m zStar β (stepExtWindow m zHat uN y')) *
            obsProb m (windowBelief m zHat.1 zHat.2) uN y')|
        ≤ |beliefCost m (windowBelief m zHat.1 zHat.2) uN - approxWindowCost m zStar zHat.2 uN| +
            |β * (∑ y' : Y,
              extApproxValue m zStar β (stepExtWindow m zHat uN y') *
                (obsProb m (windowBelief m zHat.1 zHat.2) uN y' -
                  approxWindowObsProb m zStar zHat.2 uN y'))| +
            |β * (∑ y' : Y,
              (extWindowPolicyValue m zStar β C (stepExtWindow m zHat uN y') -
                extApproxValue m zStar β (stepExtWindow m zHat uN y')) *
                obsProb m (windowBelief m zHat.1 zHat.2) uN y')| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ C * windowBeliefTvDist m zHat.1 zStar zHat.2 +
          β * ((C / (1 - β)) * windowBeliefTvDist m zHat.1 zStar zHat.2) +
          β * maxWindowStepExpectation m 1 diff zHat := by
          rw [abs_sub_comm (beliefCost m _ uN), abs_mul, abs_mul, abs_of_nonneg hβ₀]
          exact add_le_add (add_le_add
            (abs_approxWindowCost_sub_beliefCost_le_tv m zStar hC hbound zHat uN)
            (mul_le_mul_of_nonneg_left hobs_term hβ₀))
            (mul_le_mul_of_nonneg_left hnext_term hβ₀)
    _ = (C / (1 - β)) * windowBeliefTvDist m zHat.1 zStar zHat.2 +
          β * maxWindowStepExpectation m 1 diff zHat := by
          have hcoeff : C + β * (C / (1 - β)) = C / (1 - β) := by
            field_simp [h1β.ne']; ring
          linarith [show C * windowBeliefTvDist m zHat.1 zStar zHat.2 +
              β * ((C / (1 - β)) * windowBeliefTvDist m zHat.1 zStar zHat.2) =
              (C + β * (C / (1 - β))) * windowBeliefTvDist m zHat.1 zStar zHat.2 by ring,
            congrArg (· * windowBeliefTvDist m zHat.1 zStar zHat.2) hcoeff]

private lemma tv_step_sum_le (m : POMDPModel X Y U) {N : ℕ}
    {β : ℝ} (hβ₀ : 0 ≤ β) (s : Finset ℕ) (f : ℕ → ExtWindowState X Y U N → ℝ)
    (zHat : ExtWindowState X Y U N) :
    maxWindowStepExpectation m 1 (fun w ↦ ∑ t ∈ s, β ^ t * f t w) zHat ≤
      ∑ t ∈ s, β ^ t * maxWindowStepExpectation m 1 (f t) zHat := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [maxWindowStepExpectation_const m 1 0 zHat]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      refine (maxWindowStepExpectation_add_le m 1 _ _ zHat).trans (add_le_add ?_ ih)
      rw [maxWindowStepExpectation_const_mul m 1 (pow_nonneg hβ₀ a)]

private lemma pointwise_tv_diff_le_partial_sum (m : POMDPModel X Y U)
    (zStar : BeliefSpace X) {β C : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hC : 0 ≤ C) {N : ℕ}
    {f g : ExtWindowState X Y U N → ℝ}
    (hf : ∀ zHat, |f zHat| ≤ C / (1 - β))
    (hg : ∀ zHat, |g zHat| ≤ C / (1 - β))
    (hstep : ∀ zHat, |f zHat - g zHat| ≤
      (C / (1 - β)) * windowBeliefTvDist m zHat.1 zStar zHat.2 +
        β * maxWindowStepExpectation m 1 (fun w ↦ |f w - g w|) zHat) :
    ∀ (T : ℕ) (zHat : ExtWindowState X Y U N),
      |f zHat - g zHat| ≤
        (C / (1 - β)) *
          ∑ t ∈ Finset.range T,
            β ^ t * maxWindowStepExpectation m t
              (fun w ↦ windowBeliefTvDist m w.1 zStar w.2) zHat +
          β ^ T * (2 * (C / (1 - β)))
  | 0, zHat => by
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, pow_zero, one_mul]
      exact (abs_sub _ _).trans (by linarith [hf zHat, hg zHat])
  | T + 1, zHat => by
      have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
      set K : ℝ := C / (1 - β)
      have hK_nonneg : 0 ≤ K := div_nonneg hC h1β.le
      have hih := pointwise_tv_diff_le_partial_sum m zStar hβ₀ hβ₁ hC hf hg hstep T
      let wTv : ExtWindowState X Y U N → ℝ := fun u' ↦ windowBeliefTvDist m u'.1 zStar u'.2
      have hstep_expect :
          maxWindowStepExpectation m 1 (fun w ↦ |f w - g w|) zHat ≤
            K * ∑ t ∈ Finset.range T, β ^ t * maxWindowStepExpectation m (t + 1) wTv zHat +
              β ^ T * (2 * K) := by
        calc
          maxWindowStepExpectation m 1 (fun w ↦ |f w - g w|) zHat
              ≤ maxWindowStepExpectation m 1
                  (fun w ↦ K * ∑ t ∈ Finset.range T, β ^ t * maxWindowStepExpectation m t wTv w +
                    β ^ T * (2 * K)) zHat :=
                maxWindowStepExpectation_mono m 1 hih zHat
          _ ≤ maxWindowStepExpectation m 1
                (fun w ↦ K * ∑ t ∈ Finset.range T, β ^ t * maxWindowStepExpectation m t wTv w)
                zHat +
              maxWindowStepExpectation m 1 (fun _ ↦ β ^ T * (2 * K)) zHat :=
              maxWindowStepExpectation_add_le m 1 _ _ zHat
          _ = K * maxWindowStepExpectation m 1
                (fun w ↦ ∑ t ∈ Finset.range T, β ^ t * maxWindowStepExpectation m t wTv w) zHat +
              β ^ T * (2 * K) := by
              rw [maxWindowStepExpectation_const_mul m 1 hK_nonneg,
                maxWindowStepExpectation_const m 1]
          _ ≤ K * ∑ t ∈ Finset.range T, β ^ t * maxWindowStepExpectation m (t + 1) wTv zHat +
              β ^ T * (2 * K) := by
              refine add_le_add (mul_le_mul_of_nonneg_left ?_ hK_nonneg) le_rfl
              refine (tv_step_sum_le m hβ₀ (Finset.range T)
                (fun t w ↦ maxWindowStepExpectation m t wTv w) zHat).trans_eq ?_
              exact Finset.sum_congr rfl fun t _ ↦ by
                rw [← maxWindowStepExpectation_succ_left m t wTv zHat]
      have h0 : maxWindowStepExpectation m 0 wTv zHat = wTv zHat := rfl
      have hsum_succ :
          ∑ t ∈ Finset.range (T + 1), β ^ t * maxWindowStepExpectation m t wTv zHat =
            wTv zHat +
              β * ∑ t ∈ Finset.range T, β ^ t * maxWindowStepExpectation m (t + 1) wTv zHat := by
        rw [Finset.sum_range_succ', pow_zero, one_mul, h0, Finset.mul_sum, add_comm]
        congr 1
        exact Finset.sum_congr rfl fun t _ ↦ by rw [pow_succ']; ring
      rw [hsum_succ]
      calc
        |f zHat - g zHat|
            ≤ K * wTv zHat +
                β * (K * ∑ t ∈ Finset.range T, β ^ t * maxWindowStepExpectation m (t + 1) wTv zHat +
                  β ^ T * (2 * K)) :=
              (hstep zHat).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hstep_expect hβ₀))
        _ = K * (wTv zHat +
              β * ∑ t ∈ Finset.range T, β ^ t * maxWindowStepExpectation m (t + 1) wTv zHat) +
              β ^ (T + 1) * (2 * K) := by rw [pow_succ']; ring

/-- Pointwise Corollary `cor_kara_y` (`L1110–1119`): under `MixingKernelAssumption`, for all
$N \ge 1$ (written $N + 1$), uniformly bounded stage costs $|c(x, u)| \le \|c\|_\infty$, and every
initial extended window state $\hat{z}_0 = (z_0^-, I_0^{N+1})$, the finite-window policy loss
conditioned on $I_0^{N+1}$ satisfies
$$\left|J_\beta(\hat{z}_0, \tilde{\phi}^{N+1}) - J_\beta^*(\hat{z}_0)\right| \le
\frac{2 \|c\|_\infty}{(1 - \beta)^2} r^N \left(\frac{2}{\log 3} H_0\right).$$ -/
theorem policy_loss_pointwise_le_hilbert_geometric (m : POMDPModel X Y U)
    (h : MixingKernelAssumption m) (zStar : BeliefSpace X) {β C : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hbound : ∀ x u, |m.cost x u| ≤ C) (N : ℕ)
    (zHat : ExtWindowState X Y U (N + 1)) :
    |extWindowPolicyValue m zStar β C zHat - extOptimalValue m β C zHat| ≤
      (2 * C / (1 - β) ^ 2) *
        ((supHilbertContractionRate h) ^ N * ((2 / Real.log 3) * hilbertInitDiameter h)) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure (zHat.1 : Measure X)
  have hC : 0 ≤ C := (abs_nonneg (m.cost (Classical.arbitrary X) (Classical.arbitrary U))).trans
    (hbound _ _)
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  set K : ℝ := C / (1 - β)
  have hK_nonneg : 0 ≤ K := div_nonneg hC h1β.le
  set B : ℝ :=
    (supHilbertContractionRate h) ^ N * ((2 / Real.log 3) * hilbertInitDiameter h)
  have hB_nonneg : 0 ≤ B :=
    mul_nonneg (pow_nonneg (supHilbertContractionRate_nonneg h) N)
      (mul_nonneg (div_nonneg zero_le_two (Real.log_nonneg (by norm_num)))
        (hilbertInitDiameter_nonneg h))
  have hwTv_le_B : ∀ w : ExtWindowState X Y U (N + 1),
      windowBeliefTvDist m w.1 zStar w.2 ≤ B := fun w ↦ by
    have hcomp := comparableMeasures_windowBelief_succ m h w.1 zStar N w.2
    have htv := tvDist_le_two_div_log_three_mul_hilbertProjDist
      ((windowBelief m w.1 w.2 : BeliefSpace X) : Measure X)
      ((windowBelief m zStar w.2 : BeliefSpace X) : Measure X) hcomp
    have hh := hilbertProjDist_windowBelief_succ_le_const m h w.1 zStar N w.2
    have hlog3 : 0 ≤ 2 / Real.log 3 := div_nonneg zero_le_two (Real.log_nonneg (by norm_num))
    calc
      windowBeliefTvDist m w.1 zStar w.2
          ≤ (2 / Real.log 3) *
              hilbertProjDist ((windowBelief m w.1 w.2 : BeliefSpace X) : Measure X)
                ((windowBelief m zStar w.2 : BeliefSpace X) : Measure X) := htv
      _ ≤ (2 / Real.log 3) * ((supHilbertContractionRate h) ^ N * hilbertInitDiameter h) :=
            mul_le_mul_of_nonneg_left hh hlog3
      _ = B := by dsimp only [B]; ring
  have hstep_le_B : ∀ (t : ℕ) (w : ExtWindowState X Y U (N + 1)),
      maxWindowStepExpectation m t (fun u' ↦ windowBeliefTvDist m u'.1 zStar u'.2) w ≤ B :=
    fun t w ↦
      (maxWindowStepExpectation_mono m t hwTv_le_B w).trans_eq
        (maxWindowStepExpectation_const m t _ _)
  have ht1 : Filter.Tendsto
      (fun T : ℕ ↦ (C / (1 - β) ^ 2) * B + β ^ T * (2 * K))
      Filter.atTop (𝓝 ((C / (1 - β) ^ 2) * B + 0)) := by
    refine Filter.Tendsto.add tendsto_const_nhds ?_
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀ hβ₁).mul_const (2 * K)
  rw [add_zero] at ht1
  have hfg_bound : ∀ (f g : ExtWindowState X Y U (N + 1) → ℝ),
      (∀ w, |f w| ≤ C / (1 - β)) →
      (∀ w, |g w| ≤ C / (1 - β)) →
      (∀ w, |f w - g w| ≤
        (C / (1 - β)) * windowBeliefTvDist m w.1 zStar w.2 +
          β * maxWindowStepExpectation m 1 (fun u' ↦ |f u' - g u'|) w) →
      |f zHat - g zHat| ≤ (C / (1 - β) ^ 2) * B := by
    intro f g hf hg hstep
    refine ge_of_tendsto' ht1 fun T ↦ ?_
    refine (pointwise_tv_diff_le_partial_sum m zStar hβ₀ hβ₁ hC hf hg hstep T zHat).trans ?_
    refine add_le_add ?_ le_rfl
    have hsum_le : ∑ t ∈ Finset.range T, β ^ t *
        maxWindowStepExpectation m t (fun w ↦ windowBeliefTvDist m w.1 zStar w.2) zHat ≤
        B * (1 - β)⁻¹ := by
      have h1 : ∑ t ∈ Finset.range T, β ^ t *
          maxWindowStepExpectation m t (fun w ↦ windowBeliefTvDist m w.1 zStar w.2) zHat ≤
          ∑ t ∈ Finset.range T, β ^ t * B :=
        Finset.sum_le_sum fun t _ ↦
          mul_le_mul_of_nonneg_left (hstep_le_B t zHat) (pow_nonneg hβ₀ t)
      refine h1.trans ?_
      rw [← Finset.sum_mul, geom_sum_eq hβ₁.ne]
      have hfrac : (β ^ T - 1) / (β - 1) ≤ (1 - β)⁻¹ := by
        have hrew : (β ^ T - 1) / (β - 1) = (1 - β ^ T) / (1 - β) := by
          rw [← neg_div_neg_eq]; ring_nf
        rw [hrew, div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr h1β.le)
          (sub_le_self 1 (pow_nonneg hβ₀ T))
      exact (mul_le_mul_of_nonneg_right hfrac hB_nonneg).trans_eq (mul_comm _ _)
    calc
      K * ∑ t ∈ Finset.range T, β ^ t *
            maxWindowStepExpectation m t (fun w ↦ windowBeliefTvDist m w.1 zStar w.2) zHat
          ≤ K * (B * (1 - β)⁻¹) := mul_le_mul_of_nonneg_left hsum_le hK_nonneg
      _ = (C / (1 - β) ^ 2) * B := by dsimp only [K]; field_simp [h1β.ne']
  have happ_opt := hfg_bound
    (extApproxValue m zStar β) (extOptimalValue m β C)
    (fun w ↦ abs_approxOptimalValue_le m zStar hβ₀ hβ₁ hbound (N + 1) w.2)
    (fun w ↦ abs_optimalBeliefValue_le m hβ₀ hβ₁ hbound _)
    (oneStep_value_diff_le_tv zStar hβ₀ hβ₁ hC hbound)
  have hpol_app := hfg_bound
    (extWindowPolicyValue m zStar β C) (extApproxValue m zStar β)
    (abs_extWindowPolicyValue_le m zStar hβ₀ hβ₁ hbound)
    (fun w ↦ abs_approxOptimalValue_le m zStar hβ₀ hβ₁ hbound (N + 1) w.2)
    (oneStep_policy_approx_diff_le_tv zStar hβ₀ hβ₁ hC hbound)
  have h2C : (2 * C / (1 - β) ^ 2) * B = (C / (1 - β) ^ 2) * B + (C / (1 - β) ^ 2) * B := by
    ring
  rw [h2C]
  exact (abs_sub_le _ _ _).trans (by linarith [hpol_app, happ_opt])

/-- Corollary `cor_kara_y` (`L1110–1119`): under `MixingKernelAssumption`, for all $N \ge 1$
(written $N + 1$) and uniformly bounded stage costs $|c(x, u)| \le \|c\|_\infty$, the expected
performance loss of the finite-window policy $\tilde{\phi}^{N+1}$ satisfies
$$E_{z_0^-}^{\gamma}\left[\left|J_\beta(\hat{z}_0, \tilde{\phi}^{N+1}) -
J_\beta^*(\hat{z}_0)\right|\right] \le
\frac{2 \|c\|_\infty}{(1 - \beta)^2} r^N \left(\frac{2}{\log 3} H_0\right).$$ -/
theorem policy_loss_le_hilbert_geometric (m : POMDPModel X Y U) (h : MixingKernelAssumption m)
    (z₀ zStar : BeliefSpace X) {β C : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hbound : ∀ x u, |m.cost x u| ≤ C) (N : ℕ)
    (γ : ∀ k : ℕ, InfoWindow Y U k → U) :
    initWindowExpectation m z₀ γ (N + 1) (fun I₀ ↦
      |extWindowPolicyValue m zStar β C (z₀, I₀) -
        extOptimalValue m β C (z₀, I₀)|) ≤
      (2 * C / (1 - β) ^ 2) *
        ((supHilbertContractionRate h) ^ N * ((2 / Real.log 3) * hilbertInitDiameter h)) := by
  refine (initWindowExpectation_le_max m z₀ γ (N + 1) _).trans ?_
  refine (maxInitWindowExpectation_mono m z₀ (N + 1) fun I₀ ↦
    policy_loss_pointwise_le_hilbert_geometric m h zStar hβ₀ hβ₁ hbound N (z₀, I₀)).trans_eq ?_
  exact maxInitWindowExpectation_const m z₀ (N + 1) _

end HilbertPolicyLoss

end Papers.arxiv_2409_04351
