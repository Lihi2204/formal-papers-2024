module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre L. M. Levada, "An
   information-geometric approach for network decomposition using the q-state Potts model",
   arXiv:2406.17144 (v1), https://arxiv.org/abs/2406.17144. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Isotropic q-State Potts Model and Maximum Pseudo-Likelihood Estimation

Formalizes Sections 2 and 3 (and the critical inverse temperature from Section 6) of
Alexandre L. M. Levada, *An information-geometric approach for network decomposition using the
q-state Potts model* (`arXiv:2406.17144v1`).

## Main declarations

- `neighborLabelCount`: local agreement count $U_i(m)$ of neighbors of $i$ carrying label $m$.
- `pottsPartitionFn`: local normalization constant $Z_i(\beta) = \sum_\ell \exp(\beta U_i(\ell))$.
- `pottsLocalCondProb`: local conditional probability $p(x_i = m \mid \eta_i, \beta)$ (Eq. 1).
- `pseudoLikelihood` and `logPseudoLikelihood`: pseudo-likelihood $PL(\beta)$ (Eq. 2) and its
  logarithm.
- `hasDerivAt_logPseudoLikelihood` and `deriv_logPseudoLikelihood_eq_zero_iff`: score equation
  equating observed energy to expected energy (Eq. 4).
- `pottsCriticalInvTemp` and `cappedInvTempEstimator`: critical inverse temperature
  $\beta_c = \ln(1 + \sqrt{q})$ and capped estimator $\hat{\beta} = \min\{\beta_c, \beta_{MPL}\}$.

## Source correspondence

- `paper.tex:80-82` (Eq. 1): `pottsLocalCondProb`, `pottsLocalCondProb_zero`,
  `sum_pottsLocalCondProb_eq_one`.
- `paper.tex:96-108` (Eqs. 2–4): `pseudoLikelihood`, `logPseudoLikelihood`,
  `logPseudoLikelihood_eq_sum`, `hasDerivAt_logPseudoLikelihood`,
  `deriv_logPseudoLikelihood_eq_zero_iff`.
- `paper.tex:465`: `pottsCriticalInvTemp`, `cappedInvTempEstimator`.
-/

public section

namespace Papers.arxiv_2406_17144

open Finset Real

section PottsLocal

variable {V : Type*} [Fintype V] {q : ℕ}

/-- Number $U_i(m)$ of neighbors of vertex $i$ in simple graph $G$ carrying label $m$. -/
def neighborLabelCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (m : Fin q) : ℕ :=
  ((G.neighborFinset i).filter (fun j ↦ x j = m)).card

lemma neighborLabelCount_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (m : Fin q) :
    neighborLabelCount G x i m = ((G.neighborFinset i).filter (fun j ↦ x j = m)).card := by
  unfold neighborLabelCount
  rfl

/-- Local agreement count $U_i(m)$ never exceeds the degree of vertex $i$. -/
theorem neighborLabelCount_le_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (m : Fin q) :
    neighborLabelCount G x i m ≤ G.degree i := by
  rw [neighborLabelCount_def, ← G.card_neighborFinset_eq_degree i]
  exact card_filter_le _ _

/-- Summing $U_i(m)$ over all $q$ labels yields the degree of vertex $i$. -/
theorem sum_neighborLabelCount_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) :
    ∑ m : Fin q, neighborLabelCount G x i m = G.degree i := by
  classical
  simp only [neighborLabelCount_def]
  rw [← card_biUnion, ← G.card_neighborFinset_eq_degree i]
  · congr 1
    ext j
    simp
  · intro a _ b _ hab
    exact Finset.disjoint_filter.mpr (fun _ _ h1 h2 ↦ hab (h1.symm.trans h2))

/-- Local partition function $Z_i(\beta) = \sum_{\ell=1}^q \exp(\beta U_i(\ell))$ at vertex $i$. -/
noncomputable def pottsPartitionFn (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (β : ℝ) : ℝ :=
  ∑ l : Fin q, Real.exp (β * (neighborLabelCount G x i l : ℝ))

lemma pottsPartitionFn_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (β : ℝ) :
    pottsPartitionFn G x i β = ∑ l : Fin q, Real.exp (β * (neighborLabelCount G x i l : ℝ)) := by
  unfold pottsPartitionFn
  rfl

/-- When $q > 0$, the local Potts partition function $Z_i(\beta)$ is strictly positive. -/
theorem pottsPartitionFn_pos [NeZero q] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (β : ℝ) :
    0 < pottsPartitionFn G x i β := by
  rw [pottsPartitionFn_def]
  exact Finset.sum_pos (fun l _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- At inverse temperature $\beta = 0$, the local partition function equals $q$. -/
@[simp]
theorem pottsPartitionFn_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) :
    pottsPartitionFn G x i 0 = (q : ℝ) := by
  simp [pottsPartitionFn_def]

/-- Local conditional probability $p(x_i = m \mid \eta_i, \beta)$ of the pairwise isotropic
$q$-state Potts Markov random field (Eq. 1). -/
noncomputable def pottsLocalCondProb (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (β : ℝ) (m : Fin q) : ℝ :=
  Real.exp (β * (neighborLabelCount G x i m : ℝ)) / pottsPartitionFn G x i β

lemma pottsLocalCondProb_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (β : ℝ) (m : Fin q) :
    pottsLocalCondProb G x i β m =
      Real.exp (β * (neighborLabelCount G x i m : ℝ)) / pottsPartitionFn G x i β := by
  unfold pottsLocalCondProb
  rfl

/-- Every local conditional probability $p(x_i = m \mid \eta_i, \beta)$ is strictly positive. -/
theorem pottsLocalCondProb_pos [NeZero q] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (β : ℝ) (m : Fin q) :
    0 < pottsLocalCondProb G x i β m :=
  div_pos (Real.exp_pos _) (pottsPartitionFn_pos G x i β)

/-- Every local conditional probability $p(x_i = m \mid \eta_i, \beta)$ is at most $1$. -/
theorem pottsLocalCondProb_le_one [NeZero q] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (β : ℝ) (m : Fin q) :
    pottsLocalCondProb G x i β m ≤ 1 := by
  rw [pottsLocalCondProb_def, div_le_one (pottsPartitionFn_pos G x i β), pottsPartitionFn_def]
  exact Finset.single_le_sum
    (f := fun l ↦ Real.exp (β * (neighborLabelCount G x i l : ℝ)))
    (fun l _ ↦ (Real.exp_pos _).le) (Finset.mem_univ m)

/-- The local conditional probabilities over all $q$ states sum to $1$. -/
@[simp]
theorem sum_pottsLocalCondProb_eq_one [NeZero q] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (β : ℝ) :
    ∑ m : Fin q, pottsLocalCondProb G x i β m = 1 := by
  simp only [pottsLocalCondProb_def, div_eq_mul_inv, ← Finset.sum_mul, ← pottsPartitionFn_def]
  exact mul_inv_cancel₀ (pottsPartitionFn_pos G x i β).ne'

/-- At $\beta = 0$, the local conditional distribution degenerates to the uniform distribution
$1 / q$ over states. -/
@[simp]
theorem pottsLocalCondProb_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (m : Fin q) :
    pottsLocalCondProb G x i 0 m = 1 / (q : ℝ) := by
  simp [pottsLocalCondProb_def]

/-- In the $2$-state Ising specialization ($q = 2$), the local conditional probability takes the
two-term logistic form. -/
theorem pottsLocalCondProb_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin 2) (i : V) (β : ℝ) (m : Fin 2) :
    pottsLocalCondProb G x i β m =
      Real.exp (β * (neighborLabelCount G x i m : ℝ)) /
        (Real.exp (β * (neighborLabelCount G x i 0 : ℝ)) +
          Real.exp (β * (neighborLabelCount G x i 1 : ℝ))) := by
  simp [pottsLocalCondProb_def, pottsPartitionFn_def, Fin.sum_univ_two]

end PottsLocal

section PseudoLikelihood

variable {V : Type*} [Fintype V] {q : ℕ}

/-- Pseudo-likelihood function $PL(\beta) = \prod_{i \in V} p(x_i \mid \eta_i, \beta)$ (Eq. 2). -/
noncomputable def pseudoLikelihood (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (β : ℝ) : ℝ :=
  ∏ i : V, pottsLocalCondProb G x i β (x i)

lemma pseudoLikelihood_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (β : ℝ) :
    pseudoLikelihood G x β = ∏ i : V, pottsLocalCondProb G x i β (x i) := by
  unfold pseudoLikelihood
  rfl

/-- For $q > 0$, the pseudo-likelihood $PL(\beta)$ is strictly positive. -/
theorem pseudoLikelihood_pos [NeZero q] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (β : ℝ) :
    0 < pseudoLikelihood G x β :=
  Finset.prod_pos (fun i _ ↦ pottsLocalCondProb_pos G x i β (x i))

/-- Log-pseudo-likelihood $\log PL(\beta)$ of the $q$-state Potts model. -/
noncomputable def logPseudoLikelihood (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (β : ℝ) : ℝ :=
  Real.log (pseudoLikelihood G x β)

lemma logPseudoLikelihood_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (β : ℝ) :
    logPseudoLikelihood G x β = Real.log (pseudoLikelihood G x β) := by
  unfold logPseudoLikelihood
  rfl

/-- Exact expansion of $\log PL(\beta)$ as a sum of local log-probabilities
$\sum_{i \in V} [\beta U_i(x_i) - \log Z_i(\beta)]$. -/
theorem logPseudoLikelihood_eq_sum [NeZero q] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (β : ℝ) :
    logPseudoLikelihood G x β =
      ∑ i : V, (β * (neighborLabelCount G x i (x i) : ℝ) -
        Real.log (pottsPartitionFn G x i β)) := by
  rw [logPseudoLikelihood_def, pseudoLikelihood_def,
    Real.log_prod (fun i _ ↦ (pottsLocalCondProb_pos G x i β (x i)).ne')]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pottsLocalCondProb_def,
    Real.log_div (Real.exp_pos _).ne' (pottsPartitionFn_pos G x i β).ne',
    Real.log_exp]

/-- Observed local agreement energy $\sum_{i \in V} U_i(x_i)$. -/
def observedEnergy (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Fin q) : ℝ :=
  ∑ i : V, (neighborLabelCount G x i (x i) : ℝ)

lemma observedEnergy_def (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Fin q) :
    observedEnergy G x = ∑ i : V, (neighborLabelCount G x i (x i) : ℝ) := by
  unfold observedEnergy
  rfl

/-- Expected local agreement energy
$\sum_{i \in V} \frac{\sum_{\ell} U_i(\ell) \exp(\beta U_i(\ell))}{Z_i(\beta)}$ at $\beta$. -/
noncomputable def expectedEnergy (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (β : ℝ) : ℝ :=
  ∑ i : V,
    (∑ l : Fin q, (neighborLabelCount G x i l : ℝ) *
      Real.exp (β * (neighborLabelCount G x i l : ℝ))) /
    pottsPartitionFn G x i β

lemma expectedEnergy_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (β : ℝ) :
    expectedEnergy G x β =
      ∑ i : V,
        (∑ l : Fin q, (neighborLabelCount G x i l : ℝ) *
          Real.exp (β * (neighborLabelCount G x i l : ℝ))) /
        pottsPartitionFn G x i β := by
  unfold expectedEnergy
  rfl

/-- Derivative of the local partition function $Z_i(\beta)$ with respect to $\beta$. -/
theorem hasDerivAt_pottsPartitionFn (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (β : ℝ) :
    HasDerivAt (pottsPartitionFn G x i)
      (∑ l : Fin q, (neighborLabelCount G x i l : ℝ) *
        Real.exp (β * (neighborLabelCount G x i l : ℝ))) β := by
  have h1 : ∀ l ∈ (Finset.univ : Finset (Fin q)),
      HasDerivAt (fun t ↦ Real.exp (t * (neighborLabelCount G x i l : ℝ)))
        ((neighborLabelCount G x i l : ℝ) *
          Real.exp (β * (neighborLabelCount G x i l : ℝ))) β := by
    intro l _
    simpa [mul_comm] using
      ((hasDerivAt_id β).mul_const (neighborLabelCount G x i l : ℝ)).exp
  have hsum := HasDerivAt.fun_sum h1
  convert hsum using 1
  ext t
  exact pottsPartitionFn_def G x i t

/-- Score derivative $\frac{\partial}{\partial \beta} \log PL(\beta)$ equals observed energy
minus expected energy (Eq. 4). -/
theorem hasDerivAt_logPseudoLikelihood [NeZero q] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (β : ℝ) :
    HasDerivAt (logPseudoLikelihood G x)
      (observedEnergy G x - expectedEnergy G x β) β := by
  have hfun : logPseudoLikelihood G x = fun t ↦
      ∑ i : V, (t * (neighborLabelCount G x i (x i) : ℝ) -
        Real.log (pottsPartitionFn G x i t)) := by
    ext t
    exact logPseudoLikelihood_eq_sum G x t
  rw [hfun]
  have hterm : ∀ i ∈ (Finset.univ : Finset V),
      HasDerivAt (fun t ↦ t * (neighborLabelCount G x i (x i) : ℝ) -
        Real.log (pottsPartitionFn G x i t))
        ((neighborLabelCount G x i (x i) : ℝ) -
          (∑ l : Fin q, (neighborLabelCount G x i l : ℝ) *
            Real.exp (β * (neighborLabelCount G x i l : ℝ))) /
          pottsPartitionFn G x i β) β := by
    intro i _
    have hlin : HasDerivAt (fun t ↦ t * (neighborLabelCount G x i (x i) : ℝ))
        (neighborLabelCount G x i (x i) : ℝ) β := by
      simpa using (hasDerivAt_id β).mul_const (neighborLabelCount G x i (x i) : ℝ)
    have hlog := (hasDerivAt_pottsPartitionFn G x i β).log
      (pottsPartitionFn_pos G x i β).ne'
    exact hlin.sub hlog
  convert HasDerivAt.fun_sum hterm using 1
  simp [observedEnergy_def, expectedEnergy_def, Finset.sum_sub_distrib]

/-- Explicit derivative formula for $\log PL(\beta)$ (Eq. 4). -/
theorem deriv_logPseudoLikelihood [NeZero q] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (β : ℝ) :
    deriv (logPseudoLikelihood G x) β = observedEnergy G x - expectedEnergy G x β :=
  (hasDerivAt_logPseudoLikelihood G x β).deriv

/-- Maximum pseudo-likelihood stationarity condition:
$\frac{\partial}{\partial \beta} \log PL(\beta) = 0$ holds if and only if the observed energy
equals the expected energy (Eq. 4). -/
theorem deriv_logPseudoLikelihood_eq_zero_iff [NeZero q] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (β : ℝ) :
    deriv (logPseudoLikelihood G x) β = 0 ↔ observedEnergy G x = expectedEnergy G x β := by
  rw [deriv_logPseudoLikelihood, sub_eq_zero]

end PseudoLikelihood

section CriticalTemperature

/-- Critical inverse temperature $\beta_c = \ln(1 + \sqrt{q})$ of the isotropic $q$-state Potts
model (Section 6). -/
noncomputable def pottsCriticalInvTemp (q : ℕ) : ℝ :=
  Real.log (1 + Real.sqrt (q : ℝ))

lemma pottsCriticalInvTemp_def (q : ℕ) :
    pottsCriticalInvTemp q = Real.log (1 + Real.sqrt (q : ℝ)) := by
  unfold pottsCriticalInvTemp
  rfl

/-- For every $q \ge 1$, the critical inverse temperature $\beta_c = \ln(1 + \sqrt{q})$ is
strictly positive. -/
theorem pottsCriticalInvTemp_pos {q : ℕ} (hq : 1 ≤ q) :
    0 < pottsCriticalInvTemp q := by
  rw [pottsCriticalInvTemp_def]
  apply Real.log_pos
  have h1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (q : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt h1
  linarith

/-- The critical inverse temperature $\beta_c(q) = \ln(1 + \sqrt{q})$ is strictly increasing in
the number of states $q$. -/
theorem pottsCriticalInvTemp_strictMono : StrictMono pottsCriticalInvTemp := by
  intro a b hab
  rw [pottsCriticalInvTemp_def, pottsCriticalInvTemp_def]
  apply Real.log_lt_log
  · have : 0 ≤ Real.sqrt (a : ℝ) := Real.sqrt_nonneg _
    linarith
  · have hlt : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
    linarith [Real.sqrt_lt_sqrt (Nat.cast_nonneg a) hlt]

/-- For the $2$-state Ising model, $\beta_c(2) = \ln(1 + \sqrt{2})$. -/
@[simp]
theorem pottsCriticalInvTemp_two :
    pottsCriticalInvTemp 2 = Real.log (1 + Real.sqrt 2) := by
  simp [pottsCriticalInvTemp_def]

/-- Capped inverse temperature estimator $\hat{\beta} = \min\{\beta_c, \beta_{MPL}\}$ used on
heterogeneous-degree networks (Section 6). -/
noncomputable def cappedInvTempEstimator (q : ℕ) (β_mpl : ℝ) : ℝ :=
  min (pottsCriticalInvTemp q) β_mpl

lemma cappedInvTempEstimator_def (q : ℕ) (β_mpl : ℝ) :
    cappedInvTempEstimator q β_mpl = min (pottsCriticalInvTemp q) β_mpl := by
  unfold cappedInvTempEstimator
  rfl

/-- The capped estimator $\hat{\beta}$ never exceeds the critical inverse temperature $\beta_c$. -/
theorem cappedInvTempEstimator_le_critical (q : ℕ) (β_mpl : ℝ) :
    cappedInvTempEstimator q β_mpl ≤ pottsCriticalInvTemp q :=
  min_le_left _ _

/-- The capped estimator $\hat{\beta}$ never exceeds the raw MPL estimate $\beta_{MPL}$. -/
theorem cappedInvTempEstimator_le_mpl (q : ℕ) (β_mpl : ℝ) :
    cappedInvTempEstimator q β_mpl ≤ β_mpl :=
  min_le_right _ _

end CriticalTemperature

end Papers.arxiv_2406_17144

end
