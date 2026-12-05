module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa S. Abbas, Zahra Mobini, Hien Quoc
   Ngo, Michail Matthaiou, "Unicast-Multicast Cell-Free Massive MIMO: Gradient-Based Resource
   Allocation", arXiv:2410.03506 (v1), https://arxiv.org/abs/2410.03506v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03506.PenaltyAnalysis
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Refutation of Finite-Penalty Equivalence (Equation (27)) and Benchmark Non-Vacuity

This module formalizes:
1. Joint intended-domain non-vacuity on a concrete multi-AP, multi-user unicast and multi-group
   multicast Cell-Free Massive MIMO benchmark system (`benchmarkSystem_joint_nonvacuity`).
2. A Case-2 formal refutation of Equation (27) (`\label{eq:apgopt}`, `Globecom.tex:588-592`):
   for every finite choice of positive penalty parameters $X, \mu_1, \mu_2, \mu_3 > 0$,
   minimizing the quadratically penalized objective $g(\boldsymbol{\vartheta})$ (Equation (26))
   over the convex set $\widehat{\mathcal{C}}$ is strictly inequivalent to solving the reformulated
   problem (16) (`IsFeasibleTheta`). Specifically, on a concrete non-degenerate system where all
   standing assumptions ($w_1 + w_2 = 1$, $w_1, w_2 > 0$, $U + M \le \tau < T$,
   $1 \le K_{\max} \le U + M$, positive fading and estimation variances, strictly positive QoS
   thresholds, and joint feasibility) hold and the feasible power allocation is uniquely pinned at
   $(\theta_{0,0}, \bar{\theta}_{0,0}) = (3/10, 4/10)$, perturbing $\bar{\theta}_{0,0}$ downward
   yields an infeasible point $\boldsymbol{\vartheta} \in \widehat{\mathcal{C}}$ with strictly
   lower objective $g(\boldsymbol{\vartheta})$ than every feasible point of Problem (16).

## Main declarations

- `Papers.arxiv_2410_03506.spectralEfficiency_pos`,
  `Papers.arxiv_2410_03506.benchmarkSystem_joint_nonvacuity`:
  joint intended-domain non-vacuity on a $2$-AP, $1$-unicast, $1$-group ($2$-user) CF-mMIMO
  system.
- `Papers.arxiv_2410_03506.eq27_refutation_system_nonvacuity`,
  `Papers.arxiv_2410_03506.eq27_refutation_feasible_power_unique`,
  `Papers.arxiv_2410_03506.eq27_finite_X_refutation`:
  joint non-vacuity, unique feasible power allocation, and finite-$X$ refutation of Equation (27).

## Source correspondence

- `Globecom.tex`, lines 429–596 (`arXiv:2410.03506v1`), Section III and Subsection III-A,
  Equations (12)–(27).
-/

public section

namespace Papers.arxiv_2410_03506

open scoped BigOperators

/-! ### Joint Intended-Domain Non-Vacuity Verification -/

/-- Strict positivity of `spectralEfficiency T τ sinr` whenever $0 < T - \tau$, $0 < T$, and
$0 < \mathrm{sinr}$. -/
lemma spectralEfficiency_pos {T τ sinr : ℝ} (hT : 0 < T) (hTτ : τ < T) (hsinr : 0 < sinr) :
    0 < spectralEfficiency T τ sinr := by
  rw [spectralEfficiency_def]
  have h_sub : 0 < T - τ := sub_pos.mpr hTτ
  have h_log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_log_sinr : 0 < Real.log (1 + sinr) := Real.log_pos (by linarith)
  positivity

/-- Benchmark AP index type ($N = 2$ APs). -/
abbrev BenchmarkAP := Fin 2
/-- Benchmark unicast user index type ($U = 1$ unicast user). -/
abbrev BenchmarkUnicast := Fin 1
/-- Benchmark multicast group index type ($M = 1$ multicast group). -/
abbrev BenchmarkMulticastGroup := Fin 1
/-- Benchmark multicast user index type ($|\mathcal{K}_0| = 2$ users in group $0$). -/
abbrev BenchmarkMulticastUser (_ : BenchmarkMulticastGroup) := Fin 2

/-- Unit large-scale fading coefficients $\beta_{n,u} = 1 > 0$ for the benchmark system. -/
def benchmarkBeta : BenchmarkAP → BenchmarkUnicast → ℝ := fun _ _ ↦ 1
lemma benchmarkBeta_def : benchmarkBeta = fun _ _ ↦ (1 : ℝ) := by rfl

/-- Unit large-scale fading coefficients $\lambda_{n,m,k} = 1 > 0$ for the benchmark system. -/
def benchmarkLamMc : ∀ _n : BenchmarkAP, ∀ m : BenchmarkMulticastGroup,
    BenchmarkMulticastUser m → ℝ := fun _ _ _ ↦ 1
lemma benchmarkLamMc_def :
    benchmarkLamMc = fun _ _ _ ↦ (1 : ℝ) := by rfl

/-- Unicast MMSE channel estimation variance $\gamma_{n,u}$ for the benchmark system. -/
noncomputable def benchmarkGamma : BenchmarkAP → BenchmarkUnicast → ℝ :=
  fun n u ↦ unicastEstVar 2 1 (benchmarkBeta n u)
lemma benchmarkGamma_def :
    benchmarkGamma = fun n u ↦ unicastEstVar 2 1 (benchmarkBeta n u) := by rfl

/-- Multicast user MMSE channel estimation variance $\xi_{n,m,k}$ for the benchmark system. -/
noncomputable def benchmarkXi : ∀ _n : BenchmarkAP, ∀ m : BenchmarkMulticastGroup,
    BenchmarkMulticastUser m → ℝ :=
  fun n m k ↦ multicastUserEstVar (K := BenchmarkMulticastUser) 2 1 (benchmarkLamMc n m) k
lemma benchmarkXi_def :
    benchmarkXi = fun n m k ↦
      multicastUserEstVar (K := BenchmarkMulticastUser) 2 1 (benchmarkLamMc n m) k := by rfl

/-- Aggregate multicast group MMSE variance $\zeta_{n,m}$ for the benchmark system. -/
noncomputable def benchmarkZeta : BenchmarkAP → BenchmarkMulticastGroup → ℝ :=
  fun n m ↦ multicastGroupEstVar (K := BenchmarkMulticastUser) 2 1 (benchmarkLamMc n m)
lemma benchmarkZeta_def :
    benchmarkZeta = fun n m ↦
      multicastGroupEstVar (K := BenchmarkMulticastUser) 2 1 (benchmarkLamMc n m) := by rfl

/-- Benchmark unicast quadratic association variable $z_{n,u} = 1$. -/
def benchmarkZ : BenchmarkAP → BenchmarkUnicast → ℝ := fun _ _ ↦ 1
lemma benchmarkZ_def : benchmarkZ = fun _ _ ↦ (1 : ℝ) := by rfl

/-- Benchmark multicast quadratic association variable $\bar{z}_{n,m} = 1$. -/
def benchmarkZMc : BenchmarkAP → BenchmarkMulticastGroup → ℝ := fun _ _ ↦ 1
lemma benchmarkZMc_def : benchmarkZMc = fun _ _ ↦ (1 : ℝ) := by rfl

/-- Benchmark unicast binary association variable $a_{n,u} = z_{n,u}^2 = 1$. -/
def benchmarkA : BenchmarkAP → BenchmarkUnicast → ℝ := fun n u ↦ (benchmarkZ n u) ^ 2
lemma benchmarkA_def : benchmarkA = fun n u ↦ (benchmarkZ n u) ^ 2 := by rfl

/-- Benchmark multicast binary association variable $\bar{a}_{n,m} = \bar{z}_{n,m}^2 = 1$. -/
def benchmarkAMc : BenchmarkAP → BenchmarkMulticastGroup → ℝ := fun n m ↦ (benchmarkZMc n m) ^ 2
lemma benchmarkAMc_def : benchmarkAMc = fun n m ↦ (benchmarkZMc n m) ^ 2 := by rfl

/-- Uniform feasible unicast power variable $\theta_{n,u} = 1/4$. -/
noncomputable def benchmarkTheta : BenchmarkAP → BenchmarkUnicast → ℝ := fun _ _ ↦ 1 / 4
lemma benchmarkTheta_def : benchmarkTheta = fun _ _ ↦ (1 / 4 : ℝ) := by rfl

/-- Uniform feasible multicast power variable $\bar{\theta}_{n,m} = 1/4$. -/
noncomputable def benchmarkThetaMc : BenchmarkAP → BenchmarkMulticastGroup → ℝ := fun _ _ ↦ 1 / 4
lemma benchmarkThetaMc_def : benchmarkThetaMc = fun _ _ ↦ (1 / 4 : ℝ) := by rfl

/-- Original unicast power control coefficient $\eta_{n,u}$ in the benchmark system. -/
noncomputable def benchmarkEta : BenchmarkAP → BenchmarkUnicast → ℝ :=
  etaOfTheta benchmarkGamma benchmarkTheta
lemma benchmarkEta_def : benchmarkEta = etaOfTheta benchmarkGamma benchmarkTheta := by rfl

/-- Original multicast power control coefficient $\bar{\eta}_{n,m}$ in the benchmark system. -/
noncomputable def benchmarkEtaMc : BenchmarkAP → BenchmarkMulticastGroup → ℝ :=
  etaMcOfTheta benchmarkZeta benchmarkThetaMc
lemma benchmarkEtaMc_def : benchmarkEtaMc = etaMcOfTheta benchmarkZeta benchmarkThetaMc := by rfl

/-- Exact positive value $\gamma_{n,u} = 2/3$ in the benchmark system. -/
lemma benchmarkGamma_eq (n : BenchmarkAP) (u : BenchmarkUnicast) : benchmarkGamma n u = 2 / 3 := by
  change unicastEstVar 2 1 1 = 2 / 3; rw [unicastEstVar_def]; norm_num

/-- Exact positive value $\xi_{n,m,k} = 2/5$ in the benchmark system. -/
lemma benchmarkXi_eq (n : BenchmarkAP) (m : BenchmarkMulticastGroup)
    (k : BenchmarkMulticastUser m) : benchmarkXi n m k = 2 / 5 := by
  change multicastUserEstVar (K := BenchmarkMulticastUser) 2 1 (fun _ ↦ 1) k = 2 / 5
  rw [multicastUserEstVar_def]; norm_num

/-- Exact positive value $\zeta_{n,m} = 8/5$ in the benchmark system. -/
lemma benchmarkZeta_eq (n : BenchmarkAP) (m : BenchmarkMulticastGroup) :
    benchmarkZeta n m = 8 / 5 := by
  change multicastGroupEstVar (K := BenchmarkMulticastUser) 2 1 (fun _ ↦ 1) = 8 / 5
  rw [multicastGroupEstVar_def]
  have hsum : (∑ _k : Fin 2, (1 : ℝ)) = 2 := by norm_num
  rw [hsum, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- Positive unicast QoS threshold achieved by the benchmark system. -/
noncomputable def benchmarkSEQoS : ℝ :=
  unicastSETheta 200 2 1 4 benchmarkBeta benchmarkGamma benchmarkTheta benchmarkThetaMc 0
lemma benchmarkSEQoS_def :
    benchmarkSEQoS =
      unicastSETheta 200 2 1 4 benchmarkBeta benchmarkGamma benchmarkTheta benchmarkThetaMc 0 := by
  rfl

/-- Positive multicast QoS threshold achieved by the benchmark system. -/
noncomputable def benchmarkSEMcQoS : ℝ :=
  multicastSETheta (K := BenchmarkMulticastUser) 200 2 1 4
    benchmarkLamMc benchmarkXi benchmarkZeta benchmarkTheta benchmarkThetaMc 0 0
lemma benchmarkSEMcQoS_def :
    benchmarkSEMcQoS =
      multicastSETheta (K := BenchmarkMulticastUser) 200 2 1 4
        benchmarkLamMc benchmarkXi benchmarkZeta benchmarkTheta benchmarkThetaMc 0 0 := by rfl

/-- Strict positivity of the benchmark unicast QoS threshold `benchmarkSEQoS > 0`. -/
theorem benchmarkSEQoS_pos : 0 < benchmarkSEQoS := by
  rw [benchmarkSEQoS_def, unicastSETheta_def]
  refine spectralEfficiency_pos (by norm_num) (by norm_num) ?_
  rw [unicastSINRTheta_def, unicastSignalNum_def, unicastInterfDenom_def]
  rw [benchmarkTheta_def, benchmarkThetaMc_def, benchmarkBeta_def]
  have hγ : ∀ n : BenchmarkAP, benchmarkGamma n 0 = 2 / 3 := fun n ↦ benchmarkGamma_eq n 0
  have h_sqrt_pos : 0 < Real.sqrt (2 / 3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have h_num_pos : 0 < (Real.sqrt 1 * 4 *
      ∑ n : BenchmarkAP, (1 / 4 : ℝ) * Real.sqrt (benchmarkGamma n 0)) ^ 2 := by
    simp only [hγ, Fin.sum_univ_two, Real.sqrt_one]; positivity
  exact div_pos h_num_pos (by norm_num)

/-- Strict positivity of the benchmark multicast QoS threshold `benchmarkSEMcQoS > 0`. -/
theorem benchmarkSEMcQoS_pos : 0 < benchmarkSEMcQoS := by
  rw [benchmarkSEMcQoS_def, multicastSETheta_def]
  refine spectralEfficiency_pos (by norm_num) (by norm_num) ?_
  rw [multicastSINRTheta_def, multicastSignalNum_def, multicastInterfDenom_def]
  rw [benchmarkTheta_def, benchmarkThetaMc_def, benchmarkLamMc_def]
  have hξ : ∀ n : BenchmarkAP, benchmarkXi n 0 0 = 2 / 5 := fun n ↦ benchmarkXi_eq n 0 0
  have hζ : ∀ n : BenchmarkAP, benchmarkZeta n 0 = 8 / 5 := fun n ↦ benchmarkZeta_eq n 0
  have h_sqrt_pos : 0 < Real.sqrt (8 / 5 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have h_num_pos : 0 < (Real.sqrt 1 * 4 * ∑ n : BenchmarkAP,
      (1 / 4 : ℝ) * (benchmarkXi n 0 0 / Real.sqrt (benchmarkZeta n 0))) ^ 2 := by
    simp only [hξ, hζ, Fin.sum_univ_two, Real.sqrt_one]; positivity
  exact div_pos h_num_pos (by norm_num)

/-- Symmetry of `multicastSETheta` across users $k \in \mathcal{K}_m$ in the benchmark system. -/
lemma benchmark_multicastSETheta_eq (m : BenchmarkMulticastGroup)
    (k : BenchmarkMulticastUser m) :
    multicastSETheta (K := BenchmarkMulticastUser) 200 2 1 4
      benchmarkLamMc benchmarkXi benchmarkZeta benchmarkTheta benchmarkThetaMc m k =
    benchmarkSEMcQoS := by
  rcases Subsingleton.elim m 0 with rfl
  rw [benchmarkSEMcQoS_def, multicastSETheta_def, multicastSETheta_def,
      multicastSINRTheta_def, multicastSINRTheta_def,
      multicastSignalNum_def, multicastSignalNum_def,
      multicastInterfDenom_def, multicastInterfDenom_def]
  simp_rw [benchmarkXi_eq, benchmarkLamMc_def]

/-- Symmetry of `unicastSETheta` across unicast users $u \in \mathcal{U}$ in the benchmark
system. -/
lemma benchmark_unicastSETheta_eq (u : BenchmarkUnicast) :
    unicastSETheta 200 2 1 4 benchmarkBeta benchmarkGamma benchmarkTheta benchmarkThetaMc u =
    benchmarkSEQoS := by rcases Subsingleton.elim u 0 with rfl; rfl

/-- The benchmark state $(\boldsymbol{\theta}, \mathbf{z})$ belongs to the convex feasible set
$\widehat{\mathcal{C}}$ with $L = 4$ and $K_{\max} = 2$. -/
theorem benchmark_inConvexFeasibleSet :
    InConvexFeasibleSet 4 2 benchmarkTheta benchmarkThetaMc benchmarkZ benchmarkZMc where
  theta_nonneg _ _ := by rw [benchmarkTheta_def]; norm_num
  theta_mc_nonneg _ _ := by rw [benchmarkThetaMc_def]; norm_num
  theta_power _ := by rw [benchmarkTheta_def, benchmarkThetaMc_def]; norm_num
  z_bounds _ _ := by rw [benchmarkZ_def]; constructor <;> norm_num
  z_mc_bounds _ _ := by rw [benchmarkZMc_def]; constructor <;> norm_num
  z_capacity _ := by rw [benchmarkZ_def, benchmarkZMc_def]; norm_num

/-- The benchmark state $(\boldsymbol{a}, \boldsymbol{\theta})$ satisfies `IsFeasibleTheta` with
strictly positive QoS thresholds `benchmarkSEQoS` and `benchmarkSEMcQoS`. -/
theorem benchmark_isFeasibleTheta :
    IsFeasibleTheta (K := BenchmarkMulticastUser) 200 2 1 4 benchmarkSEQoS benchmarkSEMcQoS 2
      benchmarkBeta benchmarkLamMc benchmarkGamma benchmarkXi benchmarkZeta
      benchmarkA benchmarkAMc benchmarkTheta benchmarkThetaMc where
  binary := (isBinaryAssociation_iff _ _).mpr
    ⟨fun _ _ ↦ Or.inr (by rw [benchmarkA_def, benchmarkZ_def]; norm_num),
     fun _ _ ↦ Or.inr (by rw [benchmarkAMc_def, benchmarkZMc_def]; norm_num)⟩
  zero_unicast _ _ ha := by
    exfalso; rw [benchmarkA_def, benchmarkZ_def] at ha; norm_num at ha
  zero_multicast _ _ ha := by
    exfalso; rw [benchmarkAMc_def, benchmarkZMc_def] at ha; norm_num at ha
  c1_unicast u := by rw [benchmark_unicastSETheta_eq u]
  c1_multicast m k := by rw [benchmark_multicastSETheta_eq m k]
  c2_unicast _ _ := by rw [benchmarkTheta_def]; norm_num
  c2_multicast _ _ := by rw [benchmarkThetaMc_def]; norm_num
  c3_power _ := by rw [benchmarkTheta_def, benchmarkThetaMc_def]; norm_num
  c4_unicast _ := by rw [benchmarkA_def, benchmarkZ_def]; norm_num
  c4_multicast _ := by rw [benchmarkAMc_def, benchmarkZMc_def]; norm_num
  c5_capacity _ := by
    rw [benchmarkA_def, benchmarkAMc_def, benchmarkZ_def, benchmarkZMc_def]; norm_num

/-- The benchmark state $(\boldsymbol{a}, \boldsymbol{\eta})$ satisfies the original problem
feasibility predicate `IsFeasibleOrig`. -/
theorem benchmark_isFeasibleOrig :
    IsFeasibleOrig (K := BenchmarkMulticastUser) 200 2 1 4 benchmarkSEQoS benchmarkSEMcQoS 2
      benchmarkBeta benchmarkLamMc benchmarkGamma benchmarkXi benchmarkZeta
      benchmarkA benchmarkAMc benchmarkEta benchmarkEtaMc := by
  rw [benchmarkEta_def, benchmarkEtaMc_def]
  exact isFeasibleOrig_of_isFeasibleTheta 200 2 1 4 benchmarkSEQoS benchmarkSEMcQoS 2
    benchmarkBeta benchmarkLamMc benchmarkGamma benchmarkXi benchmarkZeta
    benchmarkA benchmarkAMc benchmarkTheta benchmarkThetaMc benchmark_isFeasibleTheta
    (fun n u ↦ by rw [benchmarkGamma_eq]; norm_num) (fun n m ↦ by rw [benchmarkZeta_eq]; norm_num)

/-- Joint intended-domain non-vacuity theorem: the concrete multi-AP multi-user cell-free massive
MIMO benchmark instance has strictly positive fading, estimation variances, and QoS thresholds,
and simultaneously satisfies `InConvexFeasibleSet`, `IsFeasibleTheta`, `IsFeasibleOrig`, and exact
zero penalty in `apgObjective`. -/
theorem benchmarkSystem_joint_nonvacuity (w₁ w₂ X μ₁ μ₂ μ₃ : ℝ)
    (hX : 0 < X) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃) :
    0 < benchmarkSEQoS ∧ 0 < benchmarkSEMcQoS ∧
    InConvexFeasibleSet 4 2 benchmarkTheta benchmarkThetaMc benchmarkZ benchmarkZMc ∧
    IsFeasibleTheta (K := BenchmarkMulticastUser) 200 2 1 4 benchmarkSEQoS benchmarkSEMcQoS 2
      benchmarkBeta benchmarkLamMc benchmarkGamma benchmarkXi benchmarkZeta
      benchmarkA benchmarkAMc benchmarkTheta benchmarkThetaMc ∧
    IsFeasibleOrig (K := BenchmarkMulticastUser) 200 2 1 4 benchmarkSEQoS benchmarkSEMcQoS 2
      benchmarkBeta benchmarkLamMc benchmarkGamma benchmarkXi benchmarkZeta
      benchmarkA benchmarkAMc benchmarkEta benchmarkEtaMc ∧
    apgObjective (K := BenchmarkMulticastUser) w₁ w₂ 200 2 1 4
        benchmarkSEQoS benchmarkSEMcQoS X μ₁ μ₂ μ₃
        benchmarkBeta benchmarkLamMc benchmarkGamma benchmarkXi benchmarkZeta
        benchmarkTheta benchmarkThetaMc benchmarkZ benchmarkZMc =
      -weightedSumSETheta (K := BenchmarkMulticastUser) w₁ w₂ 200 2 1 4
        benchmarkBeta benchmarkLamMc benchmarkGamma benchmarkXi benchmarkZeta
        benchmarkTheta benchmarkThetaMc :=
  ⟨benchmarkSEQoS_pos, benchmarkSEMcQoS_pos, benchmark_inConvexFeasibleSet,
   benchmark_isFeasibleTheta, benchmark_isFeasibleOrig,
   (apgObjective_eq_neg_weightedSumSETheta_iff_isFeasibleTheta_of_one_le_L
     w₁ w₂ 200 2 1 4 benchmarkSEQoS benchmarkSEMcQoS 2 X μ₁ μ₂ μ₃
     benchmarkBeta benchmarkLamMc benchmarkGamma benchmarkXi benchmarkZeta
     benchmarkTheta benchmarkThetaMc benchmarkZ benchmarkZMc
     benchmark_inConvexFeasibleSet (by norm_num) hX hμ₁ hμ₂ hμ₃).mpr benchmark_isFeasibleTheta⟩

/-! ### Case-2 Refutation of Equation (27) -/

/-- Counterexample AP index type ($N = 1$ AP). -/
abbrev Eq27AP := Fin 1
/-- Counterexample unicast user index type ($U = 1$ unicast user). -/
abbrev Eq27Unicast := Fin 1
/-- Counterexample multicast group index type ($M = 1$ multicast group). -/
abbrev Eq27MulticastGroup := Fin 1
/-- Counterexample multicast user index type ($|\mathcal{K}_0| = 1$ user in group $0$). -/
abbrev Eq27MulticastUser (_ : Eq27MulticastGroup) := Fin 1

/-- Unicast large-scale fading $\beta_{0,0} = 1 > 0$ for the Eq. (27) refutation system. -/
def eq27Beta : Eq27AP → Eq27Unicast → ℝ := fun _ _ ↦ 1
lemma eq27Beta_def : eq27Beta = fun _ _ ↦ (1 : ℝ) := by rfl

/-- Multicast large-scale fading $\lambda_{0,0,0} = 1 > 0$ for the Eq. (27) refutation system. -/
def eq27LamMc : ∀ _n : Eq27AP, ∀ m : Eq27MulticastGroup, Eq27MulticastUser m → ℝ :=
  fun _ _ _ ↦ 1
lemma eq27LamMc_def : eq27LamMc = fun _ _ _ ↦ (1 : ℝ) := by rfl

/-- Unicast MMSE estimation variance $\gamma_{0,0} = 2/3$ for the Eq. (27) refutation system. -/
noncomputable def eq27Gamma : Eq27AP → Eq27Unicast → ℝ :=
  fun n u ↦ unicastEstVar 2 1 (eq27Beta n u)
lemma eq27Gamma_def : eq27Gamma = fun n u ↦ unicastEstVar 2 1 (eq27Beta n u) := by rfl

/-- Multicast user MMSE estimation variance $\xi_{0,0,0} = 2/3$ for the Eq. (27) refutation
system. -/
noncomputable def eq27Xi : ∀ _n : Eq27AP, ∀ m : Eq27MulticastGroup, Eq27MulticastUser m → ℝ :=
  fun n m k ↦ multicastUserEstVar (K := Eq27MulticastUser) 2 1 (eq27LamMc n m) k
lemma eq27Xi_def :
    eq27Xi = fun n m k ↦
      multicastUserEstVar (K := Eq27MulticastUser) 2 1 (eq27LamMc n m) k := by rfl

/-- Multicast group MMSE variance $\zeta_{0,0} = 2/3$ for the Eq. (27) refutation system. -/
noncomputable def eq27Zeta : Eq27AP → Eq27MulticastGroup → ℝ :=
  fun n m ↦ multicastGroupEstVar (K := Eq27MulticastUser) 2 1 (eq27LamMc n m)
lemma eq27Zeta_def :
    eq27Zeta = fun n m ↦
      multicastGroupEstVar (K := Eq27MulticastUser) 2 1 (eq27LamMc n m) := by rfl

lemma eq27Gamma_eq (n : Eq27AP) (u : Eq27Unicast) : eq27Gamma n u = 2 / 3 := by
  change unicastEstVar 2 1 1 = 2 / 3; rw [unicastEstVar_def]; norm_num

lemma eq27Xi_eq (n : Eq27AP) (m : Eq27MulticastGroup) (k : Eq27MulticastUser m) :
    eq27Xi n m k = 2 / 3 := by
  change multicastUserEstVar (K := Eq27MulticastUser) 2 1 (fun _ ↦ 1) k = 2 / 3
  rw [multicastUserEstVar_def]; norm_num

lemma eq27Zeta_eq (n : Eq27AP) (m : Eq27MulticastGroup) : eq27Zeta n m = 2 / 3 := by
  change multicastGroupEstVar (K := Eq27MulticastUser) 2 1 (fun _ ↦ 1) = 2 / 3
  rw [multicastGroupEstVar_def]
  have hsum : (∑ _k : Fin 1, (1 : ℝ)) = 1 := by norm_num
  rw [hsum, mul_one, mul_one, Real.sq_sqrt (by norm_num)]; norm_num

/-- Feasible unicast power coefficient $t_0 = 3/10$. -/
noncomputable def eq27Theta0 : Eq27AP → Eq27Unicast → ℝ := fun _ _ ↦ 3 / 10
lemma eq27Theta0_def : eq27Theta0 = fun _ _ ↦ (3 / 10 : ℝ) := by rfl

/-- Feasible multicast power coefficient $s_0 = 4/10$. -/
noncomputable def eq27ThetaMc0 : Eq27AP → Eq27MulticastGroup → ℝ := fun _ _ ↦ 4 / 10
lemma eq27ThetaMc0_def : eq27ThetaMc0 = fun _ _ ↦ (4 / 10 : ℝ) := by rfl

/-- Active association vector $z = 1$ for the Eq. (27) refutation system. -/
def eq27Z0 : Eq27AP → Eq27Unicast → ℝ := fun _ _ ↦ 1
lemma eq27Z0_def : eq27Z0 = fun _ _ ↦ (1 : ℝ) := by rfl

/-- Active multicast association vector $\bar{z} = 1$ for the Eq. (27) refutation system. -/
def eq27ZMc0 : Eq27AP → Eq27MulticastGroup → ℝ := fun _ _ ↦ 1
lemma eq27ZMc0_def : eq27ZMc0 = fun _ _ ↦ (1 : ℝ) := by rfl

/-- Positive unicast QoS target achieved at $(t_0, s_0) = (3/10, 4/10)$. -/
noncomputable def eq27SEQoS : ℝ :=
  unicastSETheta 200 2 1 4 eq27Beta eq27Gamma eq27Theta0 eq27ThetaMc0 0
lemma eq27SEQoS_def :
    eq27SEQoS = unicastSETheta 200 2 1 4 eq27Beta eq27Gamma eq27Theta0 eq27ThetaMc0 0 := by rfl

/-- Positive multicast QoS target achieved at $(t_0, s_0) = (3/10, 4/10)$. -/
noncomputable def eq27SEMcQoS : ℝ :=
  multicastSETheta (K := Eq27MulticastUser) 200 2 1 4
    eq27LamMc eq27Xi eq27Zeta eq27Theta0 eq27ThetaMc0 0 0
lemma eq27SEMcQoS_def :
    eq27SEMcQoS = multicastSETheta (K := Eq27MulticastUser) 200 2 1 4
      eq27LamMc eq27Xi eq27Zeta eq27Theta0 eq27ThetaMc0 0 0 := by rfl

private lemma eq27_unicastSINR_formula (θ : Eq27AP → Eq27Unicast → ℝ)
    (θ_mc : Eq27AP → Eq27MulticastGroup → ℝ) :
    unicastSINRTheta 1 4 eq27Beta eq27Gamma θ θ_mc 0 =
      (32 / 3 * (θ 0 0) ^ 2) / (4 * (θ 0 0) ^ 2 + 4 * (θ_mc 0 0) ^ 2 + 1) := by
  rw [unicastSINRTheta_def, unicastSignalNum_def, unicastInterfDenom_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.sqrt_one,
    eq27Beta_def, eq27Gamma_eq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  ring

private lemma eq27_multicastSINR_formula (θ : Eq27AP → Eq27Unicast → ℝ)
    (θ_mc : Eq27AP → Eq27MulticastGroup → ℝ) :
    multicastSINRTheta (K := Eq27MulticastUser) 1 4 eq27LamMc eq27Xi eq27Zeta θ θ_mc 0 0 =
      (32 / 3 * (θ_mc 0 0) ^ 2) / (4 * (θ 0 0) ^ 2 + 4 * (θ_mc 0 0) ^ 2 + 1) := by
  rw [multicastSINRTheta_def, multicastSignalNum_def, multicastInterfDenom_def]
  have hsq : ((2 / 3 : ℝ) / Real.sqrt (2 / 3)) ^ 2 = 2 / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.sqrt_one,
    eq27LamMc_def, eq27Xi_eq, eq27Zeta_eq, mul_pow, hsq]
  ring

private lemma spectralEfficiency_le_iff {T τ a b : ℝ} (hT : 0 < T) (hTτ : τ < T)
    (ha : -1 < a) (hb : -1 < b) :
    spectralEfficiency T τ a ≤ spectralEfficiency T τ b ↔ a ≤ b := by
  rw [spectralEfficiency_def, spectralEfficiency_def]
  have h_pref : 0 < (T - τ) / T / Real.log 2 :=
    div_pos (div_pos (sub_pos.mpr hTτ) hT) (Real.log_pos (by norm_num))
  have h1 : (T - τ) / T * (Real.log (1 + a) / Real.log 2) =
      ((T - τ) / T / Real.log 2) * Real.log (1 + a) := by ring
  have h2 : (T - τ) / T * (Real.log (1 + b) / Real.log 2) =
      ((T - τ) / T / Real.log 2) * Real.log (1 + b) := by ring
  rw [h1, h2, mul_le_mul_iff_right₀ h_pref, Real.log_le_log_iff (by linarith) (by linarith)]
  constructor <;> intro h <;> linarith

/-- Joint non-vacuity of the Eq. (27) refutation system: `(t₀, s₀) = (3/10, 4/10)` is strictly
positive, `0 < eq27SEQoS`, `0 < eq27SEMcQoS`, and `IsFeasibleTheta`, `InConvexFeasibleSet 4 2`,
and `IsFeasibleOrig` all hold simultaneously under all standing paper assumptions. -/
theorem eq27_refutation_system_nonvacuity :
    (0 : ℝ) < 3 / 10 ∧ (0 : ℝ) < 4 / 10 ∧
    0 < eq27SEQoS ∧ 0 < eq27SEMcQoS ∧
    InConvexFeasibleSet 4 2 eq27Theta0 eq27ThetaMc0 eq27Z0 eq27ZMc0 ∧
    IsFeasibleTheta (K := Eq27MulticastUser) 200 2 1 4 eq27SEQoS eq27SEMcQoS 2
      eq27Beta eq27LamMc eq27Gamma eq27Xi eq27Zeta
      (fun n u ↦ (eq27Z0 n u) ^ 2) (fun n m ↦ (eq27ZMc0 n m) ^ 2) eq27Theta0 eq27ThetaMc0 ∧
    IsFeasibleOrig (K := Eq27MulticastUser) 200 2 1 4 eq27SEQoS eq27SEMcQoS 2
      eq27Beta eq27LamMc eq27Gamma eq27Xi eq27Zeta
      (fun n u ↦ (eq27Z0 n u) ^ 2) (fun n m ↦ (eq27ZMc0 n m) ^ 2)
      (etaOfTheta eq27Gamma eq27Theta0) (etaMcOfTheta eq27Zeta eq27ThetaMc0) := by
  have hSEu : 0 < eq27SEQoS := by
    rw [eq27SEQoS_def, unicastSETheta_def, eq27_unicastSINR_formula]
    refine spectralEfficiency_pos (by norm_num) (by norm_num) ?_
    rw [eq27Theta0_def, eq27ThetaMc0_def]; norm_num
  have hSEm : 0 < eq27SEMcQoS := by
    rw [eq27SEMcQoS_def, multicastSETheta_def, eq27_multicastSINR_formula]
    refine spectralEfficiency_pos (by norm_num) (by norm_num) ?_
    rw [eq27Theta0_def, eq27ThetaMc0_def]; norm_num
  have hC : InConvexFeasibleSet 4 2 eq27Theta0 eq27ThetaMc0 eq27Z0 eq27ZMc0 :=
    ⟨fun _ _ ↦ by rw [eq27Theta0_def]; norm_num,
     fun _ _ ↦ by rw [eq27ThetaMc0_def]; norm_num,
     fun _ ↦ by rw [eq27Theta0_def, eq27ThetaMc0_def]; norm_num,
     fun _ _ ↦ ⟨by simp [eq27Z0_def], by simp [eq27Z0_def]⟩,
     fun _ _ ↦ ⟨by simp [eq27ZMc0_def], by simp [eq27ZMc0_def]⟩,
     fun _ ↦ by rw [eq27Z0_def, eq27ZMc0_def]; norm_num⟩
  have hTh : IsFeasibleTheta (K := Eq27MulticastUser) 200 2 1 4 eq27SEQoS eq27SEMcQoS 2
      eq27Beta eq27LamMc eq27Gamma eq27Xi eq27Zeta
      (fun n u ↦ (eq27Z0 n u) ^ 2) (fun n m ↦ (eq27ZMc0 n m) ^ 2) eq27Theta0 eq27ThetaMc0 :=
    ⟨(isBinaryAssociation_iff _ _).mpr
      ⟨fun _ _ ↦ Or.inr (by rw [eq27Z0_def]; norm_num),
       fun _ _ ↦ Or.inr (by rw [eq27ZMc0_def]; norm_num)⟩,
     fun _ _ ha ↦ by exfalso; rw [eq27Z0_def] at ha; norm_num at ha,
     fun _ _ ha ↦ by exfalso; rw [eq27ZMc0_def] at ha; norm_num at ha,
     fun u ↦ by rcases Subsingleton.elim u 0 with rfl; rw [eq27SEQoS_def],
     fun m k ↦ by
       rcases Subsingleton.elim m 0 with rfl; rcases Subsingleton.elim k 0 with rfl
       rw [eq27SEMcQoS_def],
     fun _ _ ↦ by rw [eq27Theta0_def]; norm_num,
     fun _ _ ↦ by rw [eq27ThetaMc0_def]; norm_num,
     fun _ ↦ by rw [eq27Theta0_def, eq27ThetaMc0_def]; norm_num,
     fun _ ↦ by rw [eq27Z0_def]; norm_num,
     fun _ ↦ by rw [eq27ZMc0_def]; norm_num,
     fun _ ↦ by rw [eq27Z0_def, eq27ZMc0_def]; norm_num⟩
  have hOrig := isFeasibleOrig_of_isFeasibleTheta 200 2 1 4 eq27SEQoS eq27SEMcQoS 2
    eq27Beta eq27LamMc eq27Gamma eq27Xi eq27Zeta
    (fun n u ↦ (eq27Z0 n u) ^ 2) (fun n m ↦ (eq27ZMc0 n m) ^ 2) eq27Theta0 eq27ThetaMc0 hTh
    (fun n u ↦ by rw [eq27Gamma_eq]; norm_num) (fun n m ↦ by rw [eq27Zeta_eq]; norm_num)
  exact ⟨by norm_num, by norm_num, hSEu, hSEm, hC, hTh, hOrig⟩

/-- Uniqueness of the feasible power allocation in the Eq. (27) refutation system: any point
$(\boldsymbol{a}, \boldsymbol{\theta})$ satisfying `IsFeasibleTheta` must have
$\theta_{0,0} = 3/10$ and $\bar{\theta}_{0,0} = 4/10$. -/
theorem eq27_refutation_feasible_power_unique
    (a : Eq27AP → Eq27Unicast → ℝ) (a_mc : Eq27AP → Eq27MulticastGroup → ℝ)
    (θ : Eq27AP → Eq27Unicast → ℝ) (θ_mc : Eq27AP → Eq27MulticastGroup → ℝ)
    (h : IsFeasibleTheta (K := Eq27MulticastUser) 200 2 1 4 eq27SEQoS eq27SEMcQoS 2
      eq27Beta eq27LamMc eq27Gamma eq27Xi eq27Zeta a a_mc θ θ_mc) :
    θ 0 0 = 3 / 10 ∧ θ_mc 0 0 = 4 / 10 := by
  set t := θ 0 0
  set s := θ_mc 0 0
  have ht_nn : 0 ≤ t := h.c2_unicast 0 0
  have hs_nn : 0 ≤ s := h.c2_multicast 0 0
  have hpow : 4 * t ^ 2 + 4 * s ^ 2 ≤ 1 := by
    simpa [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] using h.c3_power 0
  have hu_sinr : (32 / 3 * (3 / 10 : ℝ) ^ 2) / 2 ≤
      (32 / 3 * t ^ 2) / (4 * t ^ 2 + 4 * s ^ 2 + 1) := by
    have hse := h.c1_unicast 0
    rw [eq27SEQoS_def, unicastSETheta_def, unicastSETheta_def] at hse
    have hu_nn : 0 ≤ (32 / 3 * t ^ 2) / (4 * t ^ 2 + 4 * s ^ 2 + 1) := by positivity
    have h1 := (spectralEfficiency_le_iff (by norm_num) (by norm_num)
      (by rw [eq27_unicastSINR_formula, eq27Theta0_def, eq27ThetaMc0_def]; norm_num)
      (by rw [eq27_unicastSINR_formula]; linarith)).mp hse
    rw [eq27_unicastSINR_formula, eq27_unicastSINR_formula, eq27Theta0_def, eq27ThetaMc0_def] at h1
    linarith [show (4 * (3 / 10 : ℝ) ^ 2 + 4 * (4 / 10 : ℝ) ^ 2 + 1 : ℝ) = 2 by norm_num]
  have hm_sinr : (32 / 3 * (4 / 10 : ℝ) ^ 2) / 2 ≤
      (32 / 3 * s ^ 2) / (4 * t ^ 2 + 4 * s ^ 2 + 1) := by
    have hse := h.c1_multicast 0 0
    rw [eq27SEMcQoS_def, multicastSETheta_def, multicastSETheta_def] at hse
    have hm_nn : 0 ≤ (32 / 3 * s ^ 2) / (4 * t ^ 2 + 4 * s ^ 2 + 1) := by positivity
    have h1 := (spectralEfficiency_le_iff (by norm_num) (by norm_num)
      (by rw [eq27_multicastSINR_formula, eq27Theta0_def, eq27ThetaMc0_def]; norm_num)
      (by rw [eq27_multicastSINR_formula]; linarith)).mp hse
    rw [eq27_multicastSINR_formula, eq27_multicastSINR_formula,
      eq27Theta0_def, eq27ThetaMc0_def] at h1
    linarith [show (4 * (3 / 10 : ℝ) ^ 2 + 4 * (4 / 10 : ℝ) ^ 2 + 1 : ℝ) = 2 by norm_num]
  have hden_pos : 0 < 4 * t ^ 2 + 4 * s ^ 2 + 1 := by positivity
  have hu_cross : (3 / 10 : ℝ) ^ 2 * (4 * t ^ 2 + 4 * s ^ 2 + 1) ≤ 2 * t ^ 2 := by
    have hmul := (div_le_div_iff₀ (by norm_num) hden_pos).mp hu_sinr
    linarith
  have hm_cross : (4 / 10 : ℝ) ^ 2 * (4 * t ^ 2 + 4 * s ^ 2 + 1) ≤ 2 * s ^ 2 := by
    have hmul := (div_le_div_iff₀ (by norm_num) hden_pos).mp hm_sinr
    linarith
  have hsum_sq : t ^ 2 + s ^ 2 = (3 / 10 : ℝ) ^ 2 + (4 / 10 : ℝ) ^ 2 := by linarith
  have ht_sq : t ^ 2 = (3 / 10 : ℝ) ^ 2 := by nlinarith
  have hs_sq : s ^ 2 = (4 / 10 : ℝ) ^ 2 := by linarith
  exact ⟨by nlinarith, by nlinarith⟩

private lemma hasDerivAt_sq_max_zero_at_zero :
    HasDerivAt (fun x : ℝ ↦ (max 0 x) ^ 2) 0 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simp only [max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    smul_eq_mul, mul_zero, zero_add]
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  have h_le : |max 0 x| ≤ |x| := by
    rcases le_total 0 x with hx0 | hx0
    · rw [max_eq_right hx0]
    · rw [max_eq_left hx0, abs_zero]; exact abs_nonneg x
  calc
    |max 0 x| ^ 2 ≤ |x| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h_le 2
    _ = |x| * |x| := sq _
    _ ≤ ε * |x| := mul_le_mul_of_nonneg_right (le_of_lt hx) (abs_nonneg x)

private lemma hasDerivAt_eq27_uSE_mc :
    HasDerivAt (fun s : ℝ ↦ unicastSETheta 200 2 1 4 eq27Beta eq27Gamma
        eq27Theta0 (fun (_ : Eq27AP) (_ : Eq27MulticastGroup) ↦ s) 0)
      (((198 / 200 : ℝ) / Real.log 2) * (-96 / 185)) (4 / 10) := by
  have hfn : (fun s : ℝ ↦ unicastSETheta 200 2 1 4 eq27Beta eq27Gamma
      eq27Theta0 (fun (_ : Eq27AP) (_ : Eq27MulticastGroup) ↦ s) 0) =
      fun s : ℝ ↦ ((198 / 200 : ℝ) / Real.log 2) *
        Real.log (1 + (24 / 25 : ℝ) * (4 * s ^ 2 + 34 / 25)⁻¹) := by
    ext s
    rw [unicastSETheta_def, spectralEfficiency_def, eq27_unicastSINR_formula, eq27Theta0_def]
    ring
  rw [hfn]
  have h_den : HasDerivAt (fun s : ℝ ↦ 4 * s ^ 2 + 34 / 25) (8 * (4 / 10)) (4 / 10) := by
    convert ((hasDerivAt_pow 2 (4 / 10 : ℝ)).const_mul 4).add_const (34 / 25 : ℝ) using 1; ring
  have h_arg := ((h_den.inv (by norm_num)).const_mul (24 / 25 : ℝ)).const_add 1
  convert (h_arg.log (by norm_num)).const_mul ((198 / 200 : ℝ) / Real.log 2) using 1
  norm_num

private lemma hasDerivAt_eq27_mSE_mc :
    HasDerivAt (fun s : ℝ ↦ multicastSETheta (K := Eq27MulticastUser) 200 2 1 4
        eq27LamMc eq27Xi eq27Zeta eq27Theta0 (fun (_ : Eq27AP) (_ : Eq27MulticastGroup) ↦ s) 0 0)
      (((198 / 200 : ℝ) / Real.log 2) * (1088 / 695)) (4 / 10) := by
  have hfn : (fun s : ℝ ↦ multicastSETheta (K := Eq27MulticastUser) 200 2 1 4
      eq27LamMc eq27Xi eq27Zeta eq27Theta0 (fun (_ : Eq27AP) (_ : Eq27MulticastGroup) ↦ s) 0 0) =
      fun s : ℝ ↦ ((198 / 200 : ℝ) / Real.log 2) *
        Real.log (1 + (32 / 3 * s ^ 2) * (4 * s ^ 2 + 34 / 25)⁻¹) := by
    ext s
    rw [multicastSETheta_def, spectralEfficiency_def, eq27_multicastSINR_formula, eq27Theta0_def]
    ring
  rw [hfn]
  have h_num : HasDerivAt (fun s : ℝ ↦ 32 / 3 * s ^ 2) (64 / 3 * (4 / 10)) (4 / 10) := by
    convert (hasDerivAt_pow 2 (4 / 10 : ℝ)).const_mul (32 / 3 : ℝ) using 1; ring
  have h_den : HasDerivAt (fun s : ℝ ↦ 4 * s ^ 2 + 34 / 25) (8 * (4 / 10)) (4 / 10) := by
    convert ((hasDerivAt_pow 2 (4 / 10 : ℝ)).const_mul 4).add_const (34 / 25 : ℝ) using 1; ring
  have h_arg := (h_num.mul (h_den.inv (by norm_num))).const_add 1
  convert (h_arg.log (by norm_num)).const_mul ((198 / 200 : ℝ) / Real.log 2) using 1
  norm_num

private lemma hasDerivAt_sq_max_zero_comp {f : ℝ → ℝ} {f' : ℝ} (hf0 : f (4 / 10) = 0)
    (hf : HasDerivAt f f' (4 / 10)) :
    HasDerivAt (fun s : ℝ ↦ (max 0 (f s)) ^ 2) 0 (4 / 10) := by
  have h0 : HasDerivAt (fun x : ℝ ↦ (max 0 x) ^ 2) 0 (f (4 / 10)) := by
    rw [hf0]; exact hasDerivAt_sq_max_zero_at_zero
  have hc := h0.comp (4 / 10 : ℝ) hf; rw [zero_mul] at hc; exact hc

private lemma apgObjEuclidean_toAPGPoint (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ : ℝ)
    (θ : Eq27AP → Eq27Unicast → ℝ) (θ_mc : Eq27AP → Eq27MulticastGroup → ℝ)
    (z : Eq27AP → Eq27Unicast → ℝ) (z_mc : Eq27AP → Eq27MulticastGroup → ℝ) :
    apgObjEuclidean (K := Eq27MulticastUser) w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃
      eq27Beta eq27LamMc eq27Gamma eq27Xi eq27Zeta (toAPGPoint θ θ_mc z z_mc) =
    apgObjective (K := Eq27MulticastUser) w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃
      eq27Beta eq27LamMc eq27Gamma eq27Xi eq27Zeta θ θ_mc z z_mc := by
  rw [apgObjEuclidean_def]
  have h1 : thetaPart (toAPGPoint θ θ_mc z z_mc) = θ := by ext _ _; simp
  have h2 : thetaMcPart (toAPGPoint θ θ_mc z z_mc) = θ_mc := by ext _ _; simp
  have h3 : zPart (toAPGPoint θ θ_mc z z_mc) = z := by ext _ _; simp
  have h4 : zMcPart (toAPGPoint θ θ_mc z z_mc) = z_mc := by ext _ _; simp
  rw [h1, h2, h3, h4]

private lemma hasDerivAt_eq27_apgObj (X μ₁ μ₂ μ₃ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ apgObjEuclidean (K := Eq27MulticastUser)
        (99 / 100) (1 / 100) 200 2 1 4 eq27SEQoS eq27SEMcQoS X μ₁ μ₂ μ₃
        eq27Beta eq27LamMc eq27Gamma eq27Xi eq27Zeta
        (toAPGPoint eq27Theta0 (fun (_ : Eq27AP) (_ : Eq27MulticastGroup) ↦ s) eq27Z0 eq27ZMc0))
      (((198 / 200 : ℝ) / Real.log 2) *
        (-((99 / 100 : ℝ) * (-96 / 185) + (1 / 100 : ℝ) * (1088 / 695))))
      (4 / 10) := by
  have hu := hasDerivAt_eq27_uSE_mc
  have hm := hasDerivAt_eq27_mSE_mc
  have hu0 : unicastSETheta 200 2 1 4 eq27Beta eq27Gamma eq27Theta0
      (fun (_ : Eq27AP) (_ : Eq27MulticastGroup) ↦ 4 / 10) 0 = eq27SEQoS := by
    rw [eq27SEQoS_def, eq27ThetaMc0_def]
  have hm0 : multicastSETheta (K := Eq27MulticastUser) 200 2 1 4 eq27LamMc eq27Xi eq27Zeta
      eq27Theta0 (fun (_ : Eq27AP) (_ : Eq27MulticastGroup) ↦ 4 / 10) 0 0 = eq27SEMcQoS := by
    rw [eq27SEMcQoS_def, eq27ThetaMc0_def]
  have hc1u : HasDerivAt (fun s : ℝ ↦ penaltyC1Unicast 200 2 1 4 eq27SEQoS eq27Beta eq27Gamma
      eq27Theta0 (fun (_ : Eq27AP) (_ : Eq27MulticastGroup) ↦ s)) 0 (4 / 10) := by
    simp_rw [penaltyC1Unicast_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    exact hasDerivAt_sq_max_zero_comp (by rw [hu0, sub_self]) (hu.const_sub eq27SEQoS)
  have hc1m : HasDerivAt (fun s : ℝ ↦ penaltyC1Multicast (K := Eq27MulticastUser) 200 2 1 4
      eq27SEMcQoS eq27LamMc eq27Xi eq27Zeta eq27Theta0
      (fun (_ : Eq27AP) (_ : Eq27MulticastGroup) ↦ s)) 0 (4 / 10) := by
    simp_rw [penaltyC1Multicast_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    exact hasDerivAt_sq_max_zero_comp (by rw [hm0, sub_self]) (hm.const_sub eq27SEMcQoS)
  have hc3m : HasDerivAt (fun s : ℝ ↦ penaltyC3Multicast
      (fun (_ : Eq27AP) (_ : Eq27MulticastGroup) ↦ s) eq27ZMc0) 0 (4 / 10) := by
    refine (hasDerivAt_const (4 / 10 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (4 / 10 : ℝ) (by norm_num : (0 : ℝ) < 1 / 10)] with s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    rw [penaltyC3Multicast_def, eq27ZMc0_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_pow, sub_self,
      max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    have hsq : s ^ 2 - 1 ≤ 0 := by nlinarith
    rw [max_eq_left hsq]; norm_num
  have hfn : (fun s : ℝ ↦ apgObjEuclidean (K := Eq27MulticastUser)
      (99 / 100) (1 / 100) 200 2 1 4 eq27SEQoS eq27SEMcQoS X μ₁ μ₂ μ₃
      eq27Beta eq27LamMc eq27Gamma eq27Xi eq27Zeta
      (toAPGPoint eq27Theta0 (fun (_ : Eq27AP) (_ : Eq27MulticastGroup) ↦ s)
        eq27Z0 eq27ZMc0)) =
      fun s : ℝ ↦ -((99 / 100 : ℝ) * unicastSETheta 200 2 1 4 eq27Beta eq27Gamma
          eq27Theta0 (fun (_ : Eq27AP) (_ : Eq27MulticastGroup) ↦ s) 0 +
        (1 / 100 : ℝ) * multicastSETheta (K := Eq27MulticastUser) 200 2 1 4
          eq27LamMc eq27Xi eq27Zeta eq27Theta0
          (fun (_ : Eq27AP) (_ : Eq27MulticastGroup) ↦ s) 0 0) +
        X * (μ₁ * (penaltyC1Unicast 200 2 1 4 eq27SEQoS eq27Beta eq27Gamma
              eq27Theta0 (fun (_ : Eq27AP) (_ : Eq27MulticastGroup) ↦ s) +
            penaltyC1Multicast (K := Eq27MulticastUser) 200 2 1 4 eq27SEMcQoS
              eq27LamMc eq27Xi eq27Zeta eq27Theta0
              (fun (_ : Eq27AP) (_ : Eq27MulticastGroup) ↦ s)) +
          μ₂ * (penaltyC2Unicast eq27Z0 + penaltyC2Multicast eq27ZMc0) +
          μ₃ * (penaltyC3Unicast eq27Theta0 eq27Z0 +
            penaltyC3Multicast (fun (_ : Eq27AP) (_ : Eq27MulticastGroup) ↦ s) eq27ZMc0)) := by
    ext s
    rw [apgObjEuclidean_toAPGPoint, apgObjective_def, weightedSumSETheta_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  rw [hfn]
  have h_wse := (hu.const_mul (99 / 100 : ℝ)).add (hm.const_mul (1 / 100 : ℝ))
  have h_pen := (((hc1u.add hc1m).const_mul μ₁).add
    (hasDerivAt_const (4 / 10 : ℝ)
      (μ₂ * (penaltyC2Unicast eq27Z0 + penaltyC2Multicast eq27ZMc0)))).add
    ((hc3m.const_add (penaltyC3Unicast eq27Theta0 eq27Z0)).const_mul μ₃)
  convert h_wse.neg.add (h_pen.const_mul X) using 1; ring

/-- Case-2 refutation of Equation (27) (`\label{eq:apgopt}`, `Globecom.tex:588-592`):
for EVERY finite choice of positive penalty parameters $X, \mu_1, \mu_2, \mu_3 > 0$, there exists
a point $\boldsymbol{\vartheta} \in \widehat{\mathcal{C}}$ that is infeasible for Problem (16)
(`IsFeasibleTheta`) yet achieves a strictly lower penalized objective $g(\boldsymbol{\vartheta})$
than both the optimal value $-\mathrm{weightedSumSETheta}$ and
$g(\boldsymbol{\vartheta}_{\mathrm{feas}})$ of every feasible solution of Problem (16). -/
theorem eq27_finite_X_refutation (X μ₁ μ₂ μ₃ : ℝ)
    (hX : 0 < X) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃) :
    ∃ ϑ ∈ feasibleSetC (N := Eq27AP) (U := Eq27Unicast) (M := Eq27MulticastGroup) 4 2,
      ¬ IsFeasibleTheta (K := Eq27MulticastUser) 200 2 1 4 eq27SEQoS eq27SEMcQoS 2
        eq27Beta eq27LamMc eq27Gamma eq27Xi eq27Zeta
        (fun n u ↦ zPart ϑ n u ^ 2) (fun n m ↦ zMcPart ϑ n m ^ 2)
        (thetaPart ϑ) (thetaMcPart ϑ) ∧
      (∀ a a_mc θ θ_mc z z_mc,
        IsFeasibleTheta (K := Eq27MulticastUser) 200 2 1 4 eq27SEQoS eq27SEMcQoS 2
          eq27Beta eq27LamMc eq27Gamma eq27Xi eq27Zeta a a_mc θ θ_mc →
        InConvexFeasibleSet 4 2 θ θ_mc z z_mc →
        apgObjEuclidean (K := Eq27MulticastUser)
            (99 / 100) (1 / 100) 200 2 1 4 eq27SEQoS eq27SEMcQoS X μ₁ μ₂ μ₃
            eq27Beta eq27LamMc eq27Gamma eq27Xi eq27Zeta ϑ <
          -weightedSumSETheta (K := Eq27MulticastUser) (99 / 100) (1 / 100) 200 2 1 4
            eq27Beta eq27LamMc eq27Gamma eq27Xi eq27Zeta θ θ_mc ∧
        apgObjEuclidean (K := Eq27MulticastUser)
            (99 / 100) (1 / 100) 200 2 1 4 eq27SEQoS eq27SEMcQoS X μ₁ μ₂ μ₃
            eq27Beta eq27LamMc eq27Gamma eq27Xi eq27Zeta ϑ <
          apgObjEuclidean (K := Eq27MulticastUser)
            (99 / 100) (1 / 100) 200 2 1 4 eq27SEQoS eq27SEMcQoS X μ₁ μ₂ μ₃
            eq27Beta eq27LamMc eq27Gamma eq27Xi eq27Zeta (toAPGPoint θ θ_mc z z_mc)) := by
  let f : ℝ → ℝ := fun s ↦ apgObjEuclidean (K := Eq27MulticastUser)
    (99 / 100) (1 / 100) 200 2 1 4 eq27SEQoS eq27SEMcQoS X μ₁ μ₂ μ₃
    eq27Beta eq27LamMc eq27Gamma eq27Xi eq27Zeta
    (toAPGPoint eq27Theta0 (fun (_ : Eq27AP) (_ : Eq27MulticastGroup) ↦ s) eq27Z0 eq27ZMc0)
  let d : ℝ := ((198 / 200 : ℝ) / Real.log 2) *
    (-((99 / 100 : ℝ) * (-96 / 185) + (1 / 100 : ℝ) * (1088 / 695)))
  have hd_pos : 0 < d :=
    mul_pos (div_pos (by norm_num) (Real.log_pos (by norm_num))) (by norm_num)
  have h_ev : ∀ᶠ s in nhdsWithin (4 / 10) {(4 / 10)}ᶜ, 0 < slope f (4 / 10) s :=
    (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_eq27_apgObj X μ₁ μ₂ μ₃)).eventually
      (lt_mem_nhds hd_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev
  rcases h_ev with ⟨ε, hε, hs_prop⟩
  let δ : ℝ := min (1 / 10) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hε)
  have hδ_lt : δ < 4 / 10 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let s₁ : ℝ := 4 / 10 - δ
  have hs₁_dist : dist s₁ (4 / 10) < ε := by
    rw [Real.dist_eq, show |s₁ - 4 / 10| = δ by simp [s₁, abs_of_neg (neg_lt_zero.mpr hδ_pos)]]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
  have hs₁_ne : s₁ ∈ ({(4 / 10 : ℝ)}ᶜ : Set ℝ) := by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, s₁]; linarith
  have h_slope_pos : 0 < (f s₁ - f (4 / 10)) / (s₁ - 4 / 10) := by
    simpa [slope_def_field] using hs_prop hs₁_dist hs₁_ne
  have h_sub_neg : s₁ - 4 / 10 < 0 := by dsimp [s₁]; linarith
  have h_fs_lt : f s₁ < f (4 / 10) := by
    have h_eq : f s₁ - f (4 / 10) =
        ((f s₁ - f (4 / 10)) / (s₁ - 4 / 10)) * (s₁ - 4 / 10) :=
      (div_mul_cancel₀ _ (ne_of_lt h_sub_neg)).symm
    nlinarith
  refine ⟨toAPGPoint eq27Theta0 (fun _ _ ↦ s₁) eq27Z0 eq27ZMc0, ?_, ?_, ?_⟩
  · rw [mem_feasibleSetC_iff]
    refine ⟨fun _ _ ↦ by simp [eq27Theta0_def]; norm_num, fun _ _ ↦ by simp [s₁]; linarith,
      fun _ ↦ by
        simp only [thetaPart_toAPGPoint, thetaMcPart_toAPGPoint, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, eq27Theta0_def]
        have hs₁_nn : 0 ≤ s₁ := by dsimp [s₁]; linarith
        have hs₁_le : s₁ ≤ 4 / 10 := by dsimp [s₁]; linarith
        nlinarith,
      fun _ _ ↦ ⟨by simp [eq27Z0_def], by simp [eq27Z0_def]⟩,
      fun _ _ ↦ ⟨by simp [eq27ZMc0_def], by simp [eq27ZMc0_def]⟩,
      fun _ ↦ by simp [eq27Z0_def, eq27ZMc0_def]; norm_num⟩
  · intro h_feas
    have h_uniq := eq27_refutation_feasible_power_unique _ _ _ _ h_feas
    simp only [thetaMcPart_toAPGPoint, s₁] at h_uniq; linarith
  · intro a a_mc θ θ_mc z z_mc h_feas h_C
    have h_uniq := eq27_refutation_feasible_power_unique a a_mc θ θ_mc h_feas
    have h_th_eq : θ = eq27Theta0 := by
      ext n u; rcases Subsingleton.elim n 0 with rfl; rcases Subsingleton.elim u 0 with rfl
      rw [eq27Theta0_def]; exact h_uniq.1
    have h_thm_eq : θ_mc = eq27ThetaMc0 := by
      ext n m; rcases Subsingleton.elim n 0 with rfl; rcases Subsingleton.elim m 0 with rfl
      rw [eq27ThetaMc0_def]; exact h_uniq.2
    have h_f0 : f (4 / 10) =
        -weightedSumSETheta (K := Eq27MulticastUser) (99 / 100) (1 / 100) 200 2 1 4
          eq27Beta eq27LamMc eq27Gamma eq27Xi eq27Zeta θ θ_mc := by
      dsimp [f]
      rw [apgObjEuclidean_toAPGPoint, show (fun (_ : Eq27AP) (_ : Eq27MulticastGroup) ↦
        (4 / 10 : ℝ)) = eq27ThetaMc0 from rfl, h_th_eq, h_thm_eq]
      have h_nv := eq27_refutation_system_nonvacuity
      exact (apgObjective_eq_neg_weightedSumSETheta_iff_isFeasibleTheta_of_one_le_L
        (99 / 100) (1 / 100) 200 2 1 4 eq27SEQoS eq27SEMcQoS 2 X μ₁ μ₂ μ₃
        eq27Beta eq27LamMc eq27Gamma eq27Xi eq27Zeta eq27Theta0 eq27ThetaMc0 eq27Z0 eq27ZMc0
        h_nv.2.2.2.2.1 (by norm_num) hX hμ₁ hμ₂ hμ₃).mpr h_nv.2.2.2.2.2.1
    have h_ge := apgObjective_ge_neg_weightedSumSETheta
      (99 / 100) (1 / 100) 200 2 1 4 eq27SEQoS eq27SEMcQoS 2 X μ₁ μ₂ μ₃
      eq27Beta eq27LamMc eq27Gamma eq27Xi eq27Zeta θ θ_mc z z_mc h_C
      (le_of_lt hX) (le_of_lt hμ₁) (le_of_lt hμ₂) (le_of_lt hμ₃)
    refine ⟨by change f s₁ < _; linarith, ?_⟩
    change f s₁ < _
    rw [apgObjEuclidean_toAPGPoint]; linarith

end Papers.arxiv_2410_03506

end
