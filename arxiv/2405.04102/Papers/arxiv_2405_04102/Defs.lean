module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Grosof, Yige Hong, Mor
   Harchol-Balter, "Analysis of Markovian Arrivals and Service with Applications to Intermittent
   Overload", arXiv:2405.04102 (v4), https://arxiv.org/abs/2405.04102. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.CountableDrift
public import PaperLib.Probability.MarkovProcess.DeviationMatrix

/-!
# MAMS Models, Relative Event Functions, and Generators

This module defines the canonical MAMS mathematical objects for `arXiv:2405.04102v4`:

1. **Guarded queue-completion arithmetic** (`unusedService`, `postCompQueue`): unused service
   $u = (c - q)^+$ and post-completion queue length $(q - c)^+ = q - c + u$.
2. **Irreducible finite-state Markov event chains** (`MarkovEventChain`): continuous-time Markov
   chains with transition rates $r_{i,j,a}$ ($a \in \{0, 1\}$) where $a = 1$ marks an arrival or
   completion event and $r_{i,i,0} = 0$, together with stationary distributions, instantaneous and
   long-run event rates, event-weighted phase distributions ($Y_A^{\mathrm{arrival}}$,
   $Y_C^{\mathrm{comp}}$), cumulative expected events $\mathbb{E}[A_i(t)]$, and the relative
   arrivals/completions bias $\Delta(i) = \lim_{t \to \infty} (\mathbb{E}[A_i(t)] - \lambda t)$.
3. **Poisson equation and zero-mean properties of relative events**: convergence of the defining
   asymptotic limit (`tendsto_expectedEvents_sub`), stationary zero-mean (Lemma 4.3),
   continuous-time MDP Poisson system (Lemma B.1), and transition-drift identities
   (Corollary B.1).
4. **General MAMS single-server queue** (`MamsQueue`): countable-state pure-jump kernel on
   $\mathbb{N} \times \mathbb{A} \times \mathbb{C}$, instantaneous generator $G$, generic generator
   expansion (Lemma 4.2), quadratic test function $f_{\Delta_A, \Delta_C}$, and arrival
   and completion drift components $g_A, g_C$.

All declarations in this module hold under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_04102.unusedService`, `Papers.arxiv_2405_04102.postCompQueue`
* `Papers.arxiv_2405_04102.MarkovEventChain`,
  `Papers.arxiv_2405_04102.MarkovEventChain.expectedEvents`,
  `Papers.arxiv_2405_04102.MarkovEventChain.relEvents`,
  `Papers.arxiv_2405_04102.MarkovEventChain.eventWeightedDist`
* `Papers.arxiv_2405_04102.MarkovEventChain.expected_relEvents_eq_zero`,
  `Papers.arxiv_2405_04102.MarkovEventChain.relEvents_poisson_eq`,
  `Papers.arxiv_2405_04102.MarkovEventChain.sum_rate_relEvents_sub_add`
* `Papers.arxiv_2405_04102.MamsQueue`, `Papers.arxiv_2405_04102.MamsQueue.jumpKernel`,
  `Papers.arxiv_2405_04102.MamsQueue.gen`, `Papers.arxiv_2405_04102.MamsQueue.gen_eq`,
  `Papers.arxiv_2405_04102.MamsQueue.testFunc`

## Source correspondence

* `arXiv:2405.04102v4`, Section 4:
  - Lemma 4.2: `MamsQueue.gen_eq`.
  - Definition 4.1: `MarkovEventChain.relEvents`, `MamsQueue.relArrival`,
    `MamsQueue.relCompletion`.
  - Lemma 4.3: `MarkovEventChain.expected_relEvents_eq_zero`,
    `MamsQueue.expected_relArrival_eq_zero`, `MamsQueue.expected_relCompletion_eq_zero`.
  - Section 4.5 test function (Definition 4.2, `main.tex:869-871`): `MamsQueue.testFunc`.
* `arXiv:2405.04102v4`, Appendix B:
  - Lemma B.1:
    `MarkovEventChain.relEvents_poisson_eq`, `MamsQueue.relArrival_poisson_eq`,
    `MamsQueue.relCompletion_poisson_eq`.
  - Corollary B.1:
    `MarkovEventChain.sum_rate_relEvents_sub_add`, `MamsQueue.effect_arrival_on_relArrival`,
    `MamsQueue.effect_completion_on_relCompletion`, `MamsQueue.gen_relArrival`,
    `MamsQueue.gen_relCompletion`.
-/

public section

namespace Papers.arxiv_2405_04102

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix Topology

/-! ### 1. Guarded queue-completion arithmetic -/

/-- Unused service $u = (c - q)^+$ incurred when a transition with $c$ potential completions occurs
at queue length $q$. -/
def unusedService (c q : ℕ) : ℕ :=
  if q ≤ c then c - q else 0

theorem unusedService_def (c q : ℕ) :
    unusedService c q = if q ≤ c then c - q else 0 := by rfl

@[simp, grind =] theorem unusedService_zero_left (q : ℕ) : unusedService 0 q = 0 := by
  simp [unusedService]

@[simp, grind =] theorem unusedService_zero_right (c : ℕ) : unusedService c 0 = c := by
  simp [unusedService]

@[simp, grind =] theorem unusedService_one_of_pos {q : ℕ} (hq : 0 < q) :
    unusedService 1 q = 0 := by
  rw [unusedService]
  split_ifs with h
  · omega
  · rfl

theorem unusedService_cast_eq_max (c q : ℕ) :
    (unusedService c q : ℝ) = max ((c : ℝ) - (q : ℝ)) 0 := by
  rw [unusedService]
  split_ifs with h
  · have hle : (q : ℝ) ≤ (c : ℝ) := Nat.cast_le.mpr h
    rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr hle)]
  · push Not at h
    have hlt : (c : ℝ) < (q : ℝ) := Nat.cast_lt.mpr h
    rw [Nat.cast_zero, max_eq_right (by linarith)]

/-- Post-completion queue length $(q - c)^+ = q - c + u$ after $c$ potential completions from queue
length $q$, defined without unguarded `ℕ` truncation. -/
def postCompQueue (q c : ℕ) : ℕ :=
  if c ≤ q then q - c else 0

theorem postCompQueue_def (q c : ℕ) :
    postCompQueue q c = if c ≤ q then q - c else 0 := by rfl

@[simp, grind =] theorem postCompQueue_zero_right (q : ℕ) : postCompQueue q 0 = q := by
  simp [postCompQueue]

@[simp, grind =] theorem postCompQueue_zero_left (c : ℕ) : postCompQueue 0 c = 0 := by
  rw [postCompQueue]
  split_ifs with h <;> omega

@[simp, grind =] theorem postCompQueue_one_of_pos {q : ℕ} (hq : 0 < q) :
    postCompQueue q 1 = q - 1 := by
  rw [postCompQueue]
  split_ifs with h
  · rfl
  · omega

theorem postCompQueue_cast_eq (q c : ℕ) :
    (postCompQueue q c : ℝ) = (q : ℝ) - (c : ℝ) + (unusedService c q : ℝ) := by
  by_cases hcq : c ≤ q
  · rcases eq_or_lt_of_le hcq with rfl | hlt
    · simp [postCompQueue, unusedService]
    · have hnot : ¬ q ≤ c := by omega
      simp [postCompQueue, unusedService, hcq, hnot, Nat.cast_sub hcq]
  · have hqc : q ≤ c := by omega
    simp only [postCompQueue, unusedService, hcq, hqc, ↓reduceIte, Nat.cast_zero, Nat.cast_sub hqc]
    ring

/-! ### 2. Finite-state Markov event chains and relative event functions -/

/-- Underlying conservative Markov rate matrix on `S` induced by event-tagged transition rates
`rate : S → S → Fin 2 → ℝ`, with off-diagonal entries $r_{i,j,0} + r_{i,j,1}$ and diagonal entries
$-\sum_{k \neq i} (r_{i,k,0} + r_{i,k,1})$. -/
def phaseRateMatrix {S : Type*} [Fintype S] [DecidableEq S] (rate : S → S → Fin 2 → ℝ) :
    Matrix S S ℝ :=
  Matrix.of fun i j ↦
    if i = j then -∑ k ∈ Finset.univ.erase i, (rate i k 0 + rate i k 1)
    else rate i j 0 + rate i j 1

theorem phaseRateMatrix_def {S : Type*} [Fintype S] [DecidableEq S] (rate : S → S → Fin 2 → ℝ) :
    phaseRateMatrix rate = Matrix.of fun i j ↦
      if i = j then -∑ k ∈ Finset.univ.erase i, (rate i k 0 + rate i k 1)
      else rate i j 0 + rate i j 1 := by rfl

@[simp, grind =] theorem phaseRateMatrix_diag {S : Type*} [Fintype S] [DecidableEq S]
    (rate : S → S → Fin 2 → ℝ) (i : S) :
    phaseRateMatrix rate i i = -∑ k ∈ Finset.univ.erase i, (rate i k 0 + rate i k 1) := by
  simp [phaseRateMatrix]

@[simp, grind =] theorem phaseRateMatrix_offDiag {S : Type*} [Fintype S] [DecidableEq S]
    (rate : S → S → Fin 2 → ℝ) {i j : S} (hij : i ≠ j) :
    phaseRateMatrix rate i j = rate i j 0 + rate i j 1 := by
  simp [phaseRateMatrix, hij]

/-- Every nonnegative event-rate table induces a conservative Markov generator `phaseRateMatrix`. -/
theorem isMarkovGenerator_phaseRateMatrix {S : Type*} [Fintype S] [DecidableEq S]
    {rate : S → S → Fin 2 → ℝ} (hnn : ∀ i j a, 0 ≤ rate i j a) :
    (phaseRateMatrix rate).IsMarkovGenerator := by
  refine ⟨Matrix.isMetzler_iff.mpr fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [phaseRateMatrix_offDiag rate hij]
    exact add_nonneg (hnn i j 0) (hnn i j 1)
  · rw [← Finset.insert_erase (Finset.mem_univ i), Finset.sum_insert (Finset.notMem_erase i _),
      phaseRateMatrix_diag]
    have hsum : ∑ x ∈ Finset.univ.erase i, phaseRateMatrix rate i x =
        ∑ x ∈ Finset.univ.erase i, (rate i x 0 + rate i x 1) :=
      Finset.sum_congr rfl fun x hx ↦ phaseRateMatrix_offDiag rate (Finset.ne_of_mem_erase hx).symm
    rw [hsum]
    ring

/-- Finite-state irreducible continuous-time Markov chain on `S` with binary event-tagged transition
rates $r_{i,j,a}$ ($a \in \{0, 1\}$), modeling either the arrival chain $\mathbb{A}$ or the
completion chain $\mathbb{C}$ in a MAMS queue. -/
structure MarkovEventChain (S : Type*) [Fintype S] [DecidableEq S] [Nonempty S] where
  /-- Transition rate $r_{i,j,a}$ from phase $i$ to phase $j$ accompanied by $a \in \{0, 1\}$
  events. -/
  rate : S → S → Fin 2 → ℝ
  /-- Nonnegativity $r_{i,j,a} \ge 0$ of all transition rates. -/
  rate_nonneg : ∀ i j a, 0 ≤ rate i j a
  /-- Self-transitions without an event do not occur ($r_{i,i,0} = 0$). -/
  diag_zero : ∀ i, rate i i 0 = 0
  /-- Markov generator irreducibility of the underlying phase transition rate matrix. -/
  irreducible : (phaseRateMatrix rate).IsIrreducibleGenerator

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {g : ι → ℝ}
    {l : Filter ℝ} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

section MarkovEventChainAPI

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] (C : MarkovEventChain S)

/-- Underlying conservative Markov generator $Q \in \mathbb{R}^{S \times S}$ of `C`. -/
def MarkovEventChain.stateGen : Matrix S S ℝ :=
  phaseRateMatrix C.rate

theorem MarkovEventChain.stateGen_def : C.stateGen = phaseRateMatrix C.rate := by rfl

/-- Aggregated pair transition rate $r_{i,j,\cdot} = \sum_{a \in \{0, 1\}} r_{i,j,a}$. -/
def MarkovEventChain.pairRate (i j : S) : ℝ :=
  ∑ a : Fin 2, C.rate i j a

@[simp, grind =] theorem MarkovEventChain.pairRate_apply (i j : S) :
    C.pairRate i j = C.rate i j 0 + C.rate i j 1 := by
  simp [MarkovEventChain.pairRate, Fin.sum_univ_two]

/-- Total outgoing transition rate $r_{i,\cdot,\cdot} = \sum_{j \in S, a \in \{0, 1\}} r_{i,j,a}$
including event-bearing self-transitions $r_{i,i,1}$. -/
def MarkovEventChain.totalRate (i : S) : ℝ :=
  ∑ j : S, C.pairRate i j

theorem MarkovEventChain.totalRate_def (i : S) :
    C.totalRate i = ∑ j : S, C.pairRate i j := by rfl

/-- Instantaneous event rate $\lambda_i = r_{i,\cdot,1} = \sum_{j \in S} r_{i,j,1}$ in phase $i$. -/
def MarkovEventChain.instRate (i : S) : ℝ :=
  ∑ j : S, C.rate i j 1

theorem MarkovEventChain.instRate_def (i : S) :
    C.instRate i = ∑ j : S, C.rate i j 1 := by rfl

theorem MarkovEventChain.instRate_nonneg (i : S) : 0 ≤ C.instRate i :=
  Finset.sum_nonneg fun j _ ↦ C.rate_nonneg i j 1

theorem MarkovEventChain.pairRate_nonneg (i j : S) : 0 ≤ C.pairRate i j := by
  rw [pairRate_apply]; exact add_nonneg (C.rate_nonneg i j 0) (C.rate_nonneg i j 1)

theorem MarkovEventChain.totalRate_nonneg (i : S) : 0 ≤ C.totalRate i :=
  Finset.sum_nonneg fun j _ ↦ C.pairRate_nonneg i j

/-- Unique stationary phase distribution $\pi \colon S \to \mathbb{R}$ of `C`. -/
noncomputable def MarkovEventChain.stationary : S → ℝ :=
  C.irreducible.ctmcStationary

theorem MarkovEventChain.stationary_def : C.stationary = C.irreducible.ctmcStationary := by rfl

theorem MarkovEventChain.isProbDist_stationary : IsProbDist C.stationary :=
  C.irreducible.isProbDist_ctmcStationary

theorem MarkovEventChain.stationary_pos (i : S) : 0 < C.stationary i :=
  C.irreducible.ctmcStationary_pos i

theorem MarkovEventChain.stationary_nonneg (i : S) : 0 ≤ C.stationary i :=
  (C.stationary_pos i).le

theorem MarkovEventChain.sum_stationary : ∑ i : S, C.stationary i = 1 :=
  C.isProbDist_stationary.sum_eq_one

theorem MarkovEventChain.stationary_vecMul_stateGen : C.stationary ᵥ* C.stateGen = 0 :=
  C.irreducible.ctmcStationary_vecMul

/-- Long-run average event rate $\lambda = \sum_{i \in S} \pi(i) \lambda_i$. -/
noncomputable def MarkovEventChain.avgRate : ℝ :=
  C.stationary ⬝ᵥ C.instRate

theorem MarkovEventChain.avgRate_def : C.avgRate = C.stationary ⬝ᵥ C.instRate := by rfl

theorem MarkovEventChain.avgRate_eq_sum :
    C.avgRate = ∑ i : S, C.stationary i * C.instRate i := by rfl

theorem MarkovEventChain.avgRate_nonneg : 0 ≤ C.avgRate :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (C.stationary_nonneg i) (C.instRate_nonneg i)

/-- Event-rate-weighted phase distribution $P(Y^{\mathrm{event}} = j) =
(\sum_{i \in S} \pi(i) r_{i,j,1}) / \lambda$, recording the phase immediately after an event. -/
noncomputable def MarkovEventChain.eventWeightedDist (j : S) : ℝ :=
  (∑ i : S, C.stationary i * C.rate i j 1) / C.avgRate

@[simp, grind =] theorem MarkovEventChain.eventWeightedDist_apply (j : S) :
    C.eventWeightedDist j = (∑ i : S, C.stationary i * C.rate i j 1) / C.avgRate := by rfl

/-- When the long-run event rate is strictly positive, `eventWeightedDist` is a valid probability
distribution on `S`. -/
theorem MarkovEventChain.isProbDist_eventWeightedDist (havg : 0 < C.avgRate) :
    IsProbDist C.eventWeightedDist := by
  refine ⟨fun j ↦ div_nonneg (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (C.stationary_nonneg i) (C.rate_nonneg i j 1)) havg.le, ?_⟩
  simp only [eventWeightedDist_apply, ← Finset.sum_div]
  rw [Finset.sum_comm]
  have hnum : (∑ i : S, ∑ j : S, C.stationary i * C.rate i j 1) = C.avgRate := by
    rw [avgRate_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum, instRate_def]
  rw [hnum, div_self havg.ne']

/-- Expected cumulative number of events $\mathbb{E}[A_i(t)] = \int_0^t (e^{u Q} \lambda_\bullet)_i
\,\mathrm{d}u$ in $[0, t]$ starting from initial phase $i \in S$. -/
noncomputable def MarkovEventChain.expectedEvents (i : S) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, (NormedSpace.exp (u • C.stateGen) *ᵥ C.instRate) i

theorem MarkovEventChain.expectedEvents_def (i : S) (t : ℝ) :
    C.expectedEvents i t =
      ∫ u in (0 : ℝ)..t, (NormedSpace.exp (u • C.stateGen) *ᵥ C.instRate) i := by rfl

/-- Relative events (bias) function
$\Delta(i) := \lim_{t \to \infty} (\mathbb{E}[A_i(t)] - \lambda t)$ (`def:rel-arr-comp`). -/
noncomputable def MarkovEventChain.relEvents (i : S) : ℝ :=
  limUnder atTop (fun t : ℝ ↦ C.expectedEvents i t - C.avgRate * t)

theorem MarkovEventChain.relEvents_def (i : S) :
    C.relEvents i = limUnder atTop (fun t : ℝ ↦ C.expectedEvents i t - C.avgRate * t) := by rfl

/-- Convergence of the defining limit $\lim_{t \to \infty} (\mathbb{E}[A_i(t)] - \lambda t)$ to the
deviation-matrix potential $(D \lambda_\bullet)_i$ for every finite-state irreducible chain. -/
theorem MarkovEventChain.tendsto_expectedEvents_sub (i : S) :
    Tendsto (fun t : ℝ ↦ C.expectedEvents i t - C.avgRate * t)
      atTop (𝓝 ((C.irreducible.ctmcDeviationMatrix *ᵥ C.instRate) i)) :=
  C.irreducible.tendsto_integral_exp_smul_mulVec_sub_mul C.instRate i

/-- Explicit representation $\Delta = D \lambda_\bullet$ of `MarkovEventChain.relEvents` via the
CTMC deviation matrix. -/
theorem MarkovEventChain.relEvents_eq_deviationMatrix_mulVec :
    C.relEvents = C.irreducible.ctmcDeviationMatrix *ᵥ C.instRate := by
  ext i
  exact (C.tendsto_expectedEvents_sub i).limUnder_eq

/-- Started from the stationary phase distribution $\pi$, expected cumulative events by time $t$
equal $\lambda t$: $\sum_{i \in S} \pi(i) \mathbb{E}[A_i(t)] = \lambda t$. -/
theorem MarkovEventChain.sum_stationary_mul_expectedEvents (t : ℝ) :
    ∑ i : S, C.stationary i * C.expectedEvents i t = C.avgRate * t := by
  have hint : ∀ i : S, IntervalIntegrable
      (fun u : ℝ ↦ C.stationary i * (NormedSpace.exp (u • C.stateGen) *ᵥ C.instRate) i)
      volume 0 t := fun i ↦ by
    refine IntervalIntegrable.const_mul ?_ (C.stationary i)
    exact ((continuous_apply i).comp
      ((Matrix.continuous_exp_smul C.stateGen).matrix_mulVec continuous_const)).intervalIntegrable
      0 t
  simp only [expectedEvents_def, ← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum (s := Finset.univ) fun i _ ↦ hint i]
  have hconst : ∀ u : ℝ,
      (∑ i : S, C.stationary i * (NormedSpace.exp (u • C.stateGen) *ᵥ C.instRate) i) =
        C.avgRate := fun u ↦ by
    change C.stationary ⬝ᵥ (NormedSpace.exp (u • C.stateGen) *ᵥ C.instRate) = C.avgRate
    rw [Matrix.dotProduct_mulVec,
      Matrix.vecMul_exp_smul_eq_self_of_vecMul_eq_zero C.stationary_vecMul_stateGen u, avgRate_def]
  simp_rw [hconst]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

/-- Stationary zero-mean property $\mathbb{E}[\Delta(Y)] = \sum_{i \in S} \pi(i) \Delta(i) = 0$
(`lem:mean-delta`, `main.tex:841-849`), proved directly from $\mathbb{E}[A_Y(t)] = \lambda t$. -/
theorem MarkovEventChain.expected_relEvents_eq_zero :
    ∑ i : S, C.stationary i * C.relEvents i = 0 := by
  have hlim : Tendsto (fun t : ℝ ↦ ∑ i : S, C.stationary i * (C.expectedEvents i t - C.avgRate * t))
      atTop (𝓝 (∑ i : S, C.stationary i * C.relEvents i)) := by
    refine tendsto_sum_finset Finset.univ fun i _ ↦ ?_
    rw [C.relEvents_eq_deviationMatrix_mulVec]
    exact (C.tendsto_expectedEvents_sub i).const_mul (C.stationary i)
  have hzero : (fun t : ℝ ↦ ∑ i : S, C.stationary i * (C.expectedEvents i t - C.avgRate * t)) =
      fun _ ↦ 0 := by
    ext t
    simp_rw [mul_sub, Finset.sum_sub_distrib, C.sum_stationary_mul_expectedEvents t,
      ← Finset.sum_mul, C.sum_stationary, one_mul, sub_self]
  rw [hzero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Generator action $(Q \Delta)_i = \lambda - \lambda_i$ on `MarkovEventChain.relEvents`. -/
theorem MarkovEventChain.stateGen_mulVec_relEvents (i : S) :
    (C.stateGen *ᵥ C.relEvents) i = C.avgRate - C.instRate i := by
  rw [C.relEvents_eq_deviationMatrix_mulVec]
  have h := congr_fun (C.irreducible.mulVec_ctmcDeviationMatrix_mulVec C.instRate) i
  simpa [stateGen_def, stationary_def, avgRate_def] using h

/-- Strict positivity $r_{i,\cdot,\cdot} > 0$ of every state's total outgoing rate whenever the
long-run event rate is strictly positive (covering both $|S| = 1$ and $|S| \ge 2$). -/
theorem MarkovEventChain.totalRate_pos (havg : 0 < C.avgRate) (i : S) :
    0 < C.totalRate i := by
  rcases subsingleton_or_nontrivial S with hsub | hnt
  · have huniv : (Finset.univ : Finset S) = {i} := by
      ext j; simp [Subsingleton.elim j i]
    have hstat : C.stationary i = 1 := by
      have h1 := C.sum_stationary
      rwa [huniv, Finset.sum_singleton] at h1
    have havg_eq : C.avgRate = C.rate i i 1 := by
      rw [avgRate_eq_sum, huniv, Finset.sum_singleton, hstat, one_mul, instRate_def, huniv,
        Finset.sum_singleton]
    rw [totalRate_def, huniv, Finset.sum_singleton, pairRate_apply, C.diag_zero i, zero_add,
      ← havg_eq]
    exact havg
  · obtain ⟨j, hji, hj⟩ := C.irreducible.exists_offDiag_pos i
    have hij : phaseRateMatrix C.rate i j = C.pairRate i j := by
      rw [phaseRateMatrix_offDiag C.rate hji.symm, pairRate_apply]
    rw [hij] at hj
    exact hj.trans_le (Finset.single_le_sum (fun k _ ↦ C.pairRate_nonneg i k) (Finset.mem_univ j))

/-- Off-diagonal difference identity $\sum_{j \in S} r_{i,j,\cdot} (\Delta(j) - \Delta(i)) =
(Q \Delta)_i$. -/
theorem MarkovEventChain.sum_pairRate_mul_relEvents_sub (i : S) :
    ∑ j : S, C.pairRate i j * (C.relEvents j - C.relEvents i) =
      (C.stateGen *ᵥ C.relEvents) i := by
  have hlhs : ∑ j : S, C.pairRate i j * (C.relEvents j - C.relEvents i) =
      ∑ x ∈ Finset.univ.erase i, C.pairRate i x * (C.relEvents x - C.relEvents i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, mul_zero, zero_add]
  have hrhs : (C.stateGen *ᵥ C.relEvents) i =
      (-∑ x ∈ Finset.univ.erase i, C.pairRate i x) * C.relEvents i +
        ∑ x ∈ Finset.univ.erase i, C.pairRate i x * C.relEvents x := by
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      stateGen_def, phaseRateMatrix_diag]
    congr 1
    · congr 2
      exact Finset.sum_congr rfl fun k _ ↦ (C.pairRate_apply i k).symm
    · exact Finset.sum_congr rfl fun x hx ↦ by
        rw [phaseRateMatrix_offDiag C.rate (Finset.ne_of_mem_erase hx).symm, pairRate_apply]
  rw [hlhs, hrhs, neg_mul, Finset.sum_mul, ← sub_eq_neg_add, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- Embedded discrete-time Poisson equation (`lem:poisson-delta`, `appendix_lemmas.tex:141-149`):
$\Delta(i) = \frac{\lambda_i - \lambda}{r_{i,\cdot,\cdot}} +
\sum_{j \in S} \frac{r_{i,j,\cdot}}{r_{i,\cdot,\cdot}} \Delta(j)$. -/
theorem MarkovEventChain.relEvents_poisson_eq (havg : 0 < C.avgRate) (i : S) :
    C.relEvents i = (C.instRate i - C.avgRate) / C.totalRate i +
      ∑ j : S, (C.pairRate i j / C.totalRate i) * C.relEvents j := by
  have htot : 0 < C.totalRate i := C.totalRate_pos havg i
  have hgen := C.stateGen_mulVec_relEvents i
  rw [← C.sum_pairRate_mul_relEvents_sub i] at hgen
  have hexpand : ∑ j : S, C.pairRate i j * (C.relEvents j - C.relEvents i) =
      (∑ j : S, C.pairRate i j * C.relEvents j) - C.totalRate i * C.relEvents i := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, totalRate_def]
  rw [hexpand] at hgen
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, ← add_div]
  rw [eq_div_iff htot.ne']
  linarith

/-- Effect of an event-chain transition on `relEvents` (`cor:effect-arr-comp-on-rel`,
`appendix_lemmas.tex:185-190`):
$\sum_{j \in S, a \in \{0, 1\}} r_{i,j,a} (\Delta(j) - \Delta(i) + a) = \lambda$. -/
theorem MarkovEventChain.sum_rate_relEvents_sub_add (i : S) :
    ∑ j : S, ∑ a : Fin 2, C.rate i j a * (C.relEvents j - C.relEvents i + (a.val : ℝ)) =
      C.avgRate := by
  have h1 : ∑ j : S, ∑ a : Fin 2, C.rate i j a * (C.relEvents j - C.relEvents i + (a.val : ℝ)) =
      (∑ j : S, C.pairRate i j * (C.relEvents j - C.relEvents i)) + C.instRate i := by
    rw [instRate_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
      pairRate_apply]
    ring
  rw [h1, C.sum_pairRate_mul_relEvents_sub i, C.stateGen_mulVec_relEvents i]
  ring

/-- Maximum value $\Delta^{\max} = \max_{i \in S} \Delta(i)$ over the finite phase space `S`. -/
noncomputable def MarkovEventChain.relEventsMax : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty C.relEvents

/-- Minimum value $\Delta^{\min} = \min_{i \in S} \Delta(i)$ over the finite phase space `S`. -/
noncomputable def MarkovEventChain.relEventsMin : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty C.relEvents

theorem MarkovEventChain.le_relEventsMax (i : S) : C.relEvents i ≤ C.relEventsMax :=
  Finset.le_sup' C.relEvents (Finset.mem_univ i)

theorem MarkovEventChain.relEventsMin_le (i : S) : C.relEventsMin ≤ C.relEvents i :=
  Finset.inf'_le C.relEvents (Finset.mem_univ i)

/-- Expected value $\mathbb{E}[\Delta(Y^{\mathrm{event}})] =
\sum_{j \in S} P(Y^{\mathrm{event}} = j) \Delta(j)$ at event epochs. -/
noncomputable def MarkovEventChain.expectedRelEventsAtEvent : ℝ :=
  ∑ j : S, C.eventWeightedDist j * C.relEvents j

theorem MarkovEventChain.expectedRelEventsAtEvent_def :
    C.expectedRelEventsAtEvent = ∑ j : S, C.eventWeightedDist j * C.relEvents j := by rfl

theorem MarkovEventChain.mul_expectedRelEventsAtEvent (havg : 0 < C.avgRate) :
    C.avgRate * C.expectedRelEventsAtEvent =
      ∑ i : S, ∑ j : S, C.stationary i * C.rate i j 1 * C.relEvents j := by
  rw [expectedRelEventsAtEvent_def, Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eventWeightedDist_apply]
  have hne : C.avgRate ≠ 0 := havg.ne'
  have h1 : C.avgRate * ((∑ i : S, C.stationary i * C.rate i j 1) / C.avgRate * C.relEvents j) =
      (∑ i : S, C.stationary i * C.rate i j 1) * C.relEvents j := by
    field_simp [hne]
  rw [h1, Finset.sum_mul]

end MarkovEventChainAPI

/-! ### 3. General MAMS single-server queue and generator -/

/-- General Markovian-Arrivals Markovian-Service (`MAMS`) single-server queue (`sec:model`),
parameterized by an irreducible arrival chain on finite state space `A` and an independent
irreducible completion chain on finite state space `C` with $0 < \lambda < \mu$. -/
structure MamsQueue (A C : Type*) [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype C] [DecidableEq C] [Nonempty C] where
  /-- Arrival Markov event chain on finite phase space `A`. -/
  arr : MarkovEventChain A
  /-- Completion Markov event chain on finite phase space `C`. -/
  comp : MarkovEventChain C
  /-- Strictly positive long-run arrival rate $0 < \lambda$. -/
  arrRate_pos : 0 < arr.avgRate
  /-- Stability condition $\lambda < \mu$ ($\rho = \lambda / \mu < 1$). -/
  arrRate_lt_compRate : arr.avgRate < comp.avgRate

/-- Finite candidate outgoing support from state $s = (q, i_A, i_C)$ under the MAMS transitions. -/
def mamsOutFinset {A C : Type*} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
    (s : ℕ × A × C) : Finset (ℕ × A × C) :=
  (Finset.univ.biUnion fun jA : A ↦ Finset.univ.image fun a : Fin 2 ↦ (s.1 + a.val, jA, s.2.2)) ∪
    (Finset.univ.biUnion fun jC : C ↦
      Finset.univ.image fun c : Fin 2 ↦ (postCompQueue s.1 c.val, s.2.1, jC))

section MamsQueueAPI

variable {A C : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype C] [DecidableEq C] [Nonempty C] (M : MamsQueue A C)

/-- Long-run average arrival rate $\lambda$. -/
noncomputable def MamsQueue.arrRate : ℝ := M.arr.avgRate

/-- Long-run average completion transition rate $\mu$. -/
noncomputable def MamsQueue.compRate : ℝ := M.comp.avgRate

/-- System load $\rho = \lambda / \mu$. -/
noncomputable def MamsQueue.load : ℝ := M.arrRate / M.compRate

@[simp, grind =] theorem MamsQueue.arrRate_def : M.arrRate = M.arr.avgRate := by rfl
@[simp, grind =] theorem MamsQueue.compRate_def : M.compRate = M.comp.avgRate := by rfl
@[simp, grind =] theorem MamsQueue.load_def : M.load = M.arr.avgRate / M.comp.avgRate := by rfl

theorem MamsQueue.compRate_pos : 0 < M.compRate :=
  M.arrRate_pos.trans M.arrRate_lt_compRate

theorem MamsQueue.compRate_sub_arrRate_pos : 0 < M.compRate - M.arrRate :=
  sub_pos.mpr M.arrRate_lt_compRate

theorem MamsQueue.load_pos : 0 < M.load :=
  div_pos M.arrRate_pos M.compRate_pos

theorem MamsQueue.load_lt_one : M.load < 1 :=
  (div_lt_one M.compRate_pos).mpr M.arrRate_lt_compRate

theorem MamsQueue.one_sub_load_pos : 0 < 1 - M.load :=
  sub_pos.mpr M.load_lt_one

/-- Relative arrivals function $\Delta_A(i_A)$ (`def:rel-arr-comp`). -/
noncomputable def MamsQueue.relArrival (iA : A) : ℝ := M.arr.relEvents iA

/-- Relative completions function $\Delta_C(i_C)$ (`def:rel-arr-comp`). -/
noncomputable def MamsQueue.relCompletion (iC : C) : ℝ := M.comp.relEvents iC

@[simp, grind =] theorem MamsQueue.relArrival_apply (iA : A) :
    M.relArrival iA = M.arr.relEvents iA := by rfl

@[simp, grind =] theorem MamsQueue.relCompletion_apply (iC : C) :
    M.relCompletion iC = M.comp.relEvents iC := by rfl

/-- Zero stationary mean $\mathbb{E}[\Delta_A(Y_A)] = 0$ (`lem:mean-delta`). -/
theorem MamsQueue.expected_relArrival_eq_zero :
    ∑ iA : A, M.arr.stationary iA * M.relArrival iA = 0 :=
  M.arr.expected_relEvents_eq_zero

/-- Zero stationary mean $\mathbb{E}[\Delta_C(Y_C)] = 0$ (`lem:mean-delta`). -/
theorem MamsQueue.expected_relCompletion_eq_zero :
    ∑ iC : C, M.comp.stationary iC * M.relCompletion iC = 0 :=
  M.comp.expected_relEvents_eq_zero

/-- Poisson equation for $\Delta_A$ (`lem:poisson-delta`). -/
theorem MamsQueue.relArrival_poisson_eq (iA : A) :
    M.relArrival iA = (M.arr.instRate iA - M.arrRate) / M.arr.totalRate iA +
      ∑ jA : A, (M.arr.pairRate iA jA / M.arr.totalRate iA) * M.relArrival jA :=
  M.arr.relEvents_poisson_eq M.arrRate_pos iA

/-- Poisson equation for $\Delta_C$ (`lem:poisson-delta`). -/
theorem MamsQueue.relCompletion_poisson_eq (iC : C) :
    M.relCompletion iC = (M.comp.instRate iC - M.compRate) / M.comp.totalRate iC +
      ∑ jC : C, (M.comp.pairRate iC jC / M.comp.totalRate iC) * M.relCompletion jC :=
  M.comp.relEvents_poisson_eq M.compRate_pos iC

/-- Effect of arrival-chain transition on $\Delta_A$ (`eq:effect-arr-on-rel-arr` in
`cor:effect-arr-comp-on-rel`). -/
theorem MamsQueue.effect_arrival_on_relArrival (iA : A) :
    ∑ jA : A, ∑ a : Fin 2, M.arr.rate iA jA a *
      (M.relArrival jA - M.relArrival iA + (a.val : ℝ)) = M.arrRate :=
  M.arr.sum_rate_relEvents_sub_add iA

/-- Effect of completion-chain transition on $\Delta_C$ (`eq:effect-comp-on-rel-comp` in
`cor:effect-arr-comp-on-rel`). -/
theorem MamsQueue.effect_completion_on_relCompletion (iC : C) :
    ∑ jC : C, ∑ c : Fin 2, M.comp.rate iC jC c *
      (M.relCompletion jC - M.relCompletion iC + (c.val : ℝ)) = M.compRate :=
  M.comp.sum_rate_relEvents_sub_add iC

/-- Off-diagonal pure-jump rate kernel of the 3D MAMS process $(Q(t), Y_A(t), Y_C(t))$ on
$\mathbb{N} \times A \times C$. -/
def MamsQueue.jumpKernel (s s' : ℕ × A × C) : ℝ :=
  if s' = s then 0
  else
    (∑ jA : A, ∑ a : Fin 2,
      if (s.1 + a.val, jA, s.2.2) = s' then M.arr.rate s.2.1 jA a else 0) +
    (∑ jC : C, ∑ c : Fin 2,
      if (postCompQueue s.1 c.val, s.2.1, jC) = s' then M.comp.rate s.2.2 jC c else 0)

theorem MamsQueue.jumpKernel_def (s s' : ℕ × A × C) :
    M.jumpKernel s s' = if s' = s then 0 else
      (∑ jA : A, ∑ a : Fin 2,
        if (s.1 + a.val, jA, s.2.2) = s' then M.arr.rate s.2.1 jA a else 0) +
      (∑ jC : C, ∑ c : Fin 2,
        if (postCompQueue s.1 c.val, s.2.1, jC) = s' then M.comp.rate s.2.2 jC c else 0) := by
  rfl

theorem MamsQueue.jumpKernel_eq_zero_of_notMem_outFinset (s s' : ℕ × A × C)
    (hs' : s' ∉ mamsOutFinset s) : M.jumpKernel s s' = 0 := by
  rw [jumpKernel_def]
  split_ifs with hss
  · rfl
  · have hA : ∀ jA : A, ∀ a : Fin 2, (s.1 + a.val, jA, s.2.2) ≠ s' := by
      intro jA a heq
      apply hs'
      rw [mamsOutFinset, Finset.mem_union]
      left
      exact Finset.mem_biUnion.mpr ⟨jA, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨a, Finset.mem_univ _, heq⟩⟩
    have hC : ∀ jC : C, ∀ c : Fin 2, (postCompQueue s.1 c.val, s.2.1, jC) ≠ s' := by
      intro jC c heq
      apply hs'
      rw [mamsOutFinset, Finset.mem_union]
      right
      exact Finset.mem_biUnion.mpr ⟨jC, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨c, Finset.mem_univ _, heq⟩⟩
    simp [hA, hC]

/-- Instantaneous generator $G \circ f$ of the MAMS queue (`sec:drift-mams`), defined as the
pure-jump Markov generator of `M.jumpKernel`. -/
noncomputable def MamsQueue.gen (f : ℕ × A × C → ℝ) (s : ℕ × A × C) : ℝ :=
  countableJumpGen M.jumpKernel f s

theorem MamsQueue.gen_def (f : ℕ × A × C → ℝ) (s : ℕ × A × C) :
    M.gen f s = countableJumpGen M.jumpKernel f s := by rfl

/-- Generic drift formula for any real-valued test function $f$ in the MAMS queue
(`lem:g-f-formula-mams`, `main.tex:801-809` & `appendix_lemmas.tex:257-276`). -/
theorem MamsQueue.gen_eq (f : ℕ × A × C → ℝ) (q : ℕ) (iA : A) (iC : C) :
    M.gen f (q, iA, iC) =
      (∑ jA : A, ∑ a : Fin 2,
        M.arr.rate iA jA a * (f (q + a.val, jA, iC) - f (q, iA, iC))) +
      (∑ jC : C, ∑ c : Fin 2,
        M.comp.rate iC jC c * (f (postCompQueue q c.val, iA, jC) - f (q, iA, iC))) := by
  let s : ℕ × A × C := (q, iA, iC)
  let F : Finset (ℕ × A × C) := mamsOutFinset s
  rw [gen_def,
    countableJumpGen_eq_sum M.jumpKernel f s F (M.jumpKernel_eq_zero_of_notMem_outFinset s)]
  have hdrop : ∑ s' ∈ F, M.jumpKernel s s' * (f s' - f s) =
      ∑ s' ∈ F,
        ((∑ jA : A, ∑ a : Fin 2,
          if (q + a.val, jA, iC) = s' then M.arr.rate iA jA a else 0) +
        (∑ jC : C, ∑ c : Fin 2,
          if (postCompQueue q c.val, iA, jC) = s' then M.comp.rate iC jC c else 0)) *
          (f s' - f s) := by
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [jumpKernel_def]
    split_ifs with hss
    · subst hss; simp
    · rfl
  rw [hdrop]
  simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun jA _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hmem : (q + a.val, jA, iC) ∈ F := by
      dsimp only [F, s]
      rw [mamsOutFinset, Finset.mem_union]; left
      exact Finset.mem_biUnion.mpr ⟨jA, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩
    rw [Finset.sum_eq_single (q + a.val, jA, iC)
      (fun s' _ hs' ↦ by simp [hs'.symm]) (fun h ↦ absurd hmem h)]
    simp [s]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun jC _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hmem : (postCompQueue q c.val, iA, jC) ∈ F := by
      dsimp only [F, s]
      rw [mamsOutFinset, Finset.mem_union]; right
      exact Finset.mem_biUnion.mpr ⟨jC, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩⟩
    rw [Finset.sum_eq_single (postCompQueue q c.val, iA, jC)
      (fun s' _ hs' ↦ by simp [hs'.symm]) (fun h ↦ absurd hmem h)]
    simp [s]

/-- Generator form $G \circ \Delta_A(i_A) = \lambda - \lambda_{i_A}$ of
`cor:effect-arr-comp-on-rel` (`appendix_lemmas.tex:191`). -/
theorem MamsQueue.gen_relArrival (q : ℕ) (iA : A) (iC : C) :
    M.gen (fun s ↦ M.relArrival s.2.1) (q, iA, iC) = M.arrRate - M.arr.instRate iA := by
  rw [M.gen_eq]
  have hC0 : (∑ jC : C, ∑ c : Fin 2, M.comp.rate iC jC c *
      (M.relArrival iA - M.relArrival iA)) = 0 := by simp
  rw [hC0, add_zero]
  have hA := M.effect_arrival_on_relArrival iA
  have hsplit : ∑ jA : A, ∑ a : Fin 2, M.arr.rate iA jA a *
      (M.relArrival jA - M.relArrival iA + (a.val : ℝ)) =
      (∑ jA : A, ∑ a : Fin 2, M.arr.rate iA jA a * (M.relArrival jA - M.relArrival iA)) +
        M.arr.instRate iA := by
    simp_rw [mul_add, Finset.sum_add_distrib, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, zero_add]
    rw [MarkovEventChain.instRate_def]
  linarith

/-- Generator form $G \circ \Delta_C(i_C) = \mu - \mu_{i_C}$ of
`cor:effect-arr-comp-on-rel` (`appendix_lemmas.tex:191`). -/
theorem MamsQueue.gen_relCompletion (q : ℕ) (iA : A) (iC : C) :
    M.gen (fun s ↦ M.relCompletion s.2.2) (q, iA, iC) = M.compRate - M.comp.instRate iC := by
  rw [M.gen_eq]
  have hA0 : (∑ jA : A, ∑ a : Fin 2, M.arr.rate iA jA a *
      (M.relCompletion iC - M.relCompletion iC)) = 0 := by simp
  rw [hA0, zero_add]
  have hC := M.effect_completion_on_relCompletion iC
  have hsplit : ∑ jC : C, ∑ c : Fin 2, M.comp.rate iC jC c *
      (M.relCompletion jC - M.relCompletion iC + (c.val : ℝ)) =
      (∑ jC : C, ∑ c : Fin 2, M.comp.rate iC jC c * (M.relCompletion jC - M.relCompletion iC)) +
        M.comp.instRate iC := by
    simp_rw [mul_add, Finset.sum_add_distrib, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, zero_add]
    rw [MarkovEventChain.instRate_def]
  linarith

/-- Smoothed quadratic MAMS test function
$f_{\Delta_A, \Delta_C}(q, i_A, i_C) := q(q + 2\Delta_A(i_A) - 2\Delta_C(i_C))$
(`sec:test-func`, `main.tex:869-871`). -/
noncomputable def MamsQueue.testFunc (s : ℕ × A × C) : ℝ :=
  (s.1 : ℝ) * ((s.1 : ℝ) + 2 * M.relArrival s.2.1 - 2 * M.relCompletion s.2.2)

@[simp, grind =] theorem MamsQueue.testFunc_apply (q : ℕ) (iA : A) (iC : C) :
    M.testFunc (q, iA, iC) =
      (q : ℝ) * ((q : ℝ) + 2 * M.relArrival iA - 2 * M.relCompletion iC) := by rfl

/-- Arrivals drift component $g_A(q, i_A, i_C)$ (`eq:g-f-arrival-term` in `lem:generator-expand`,
`main.tex:968-970`). -/
noncomputable def MamsQueue.arrivalDriftTerm (q : ℕ) (iA : A) (iC : C) : ℝ :=
  ∑ jA : A, ∑ a : Fin 2, M.arr.rate iA jA a *
    (((q : ℝ) + (a.val : ℝ)) *
      ((q : ℝ) + (a.val : ℝ) + 2 * M.relArrival jA - 2 * M.relCompletion iC) -
      (q : ℝ) * ((q : ℝ) + 2 * M.relArrival iA - 2 * M.relCompletion iC))

theorem MamsQueue.arrivalDriftTerm_def (q : ℕ) (iA : A) (iC : C) :
    M.arrivalDriftTerm q iA iC =
      ∑ jA : A, ∑ a : Fin 2, M.arr.rate iA jA a *
        (((q : ℝ) + (a.val : ℝ)) *
          ((q : ℝ) + (a.val : ℝ) + 2 * M.relArrival jA - 2 * M.relCompletion iC) -
          (q : ℝ) * ((q : ℝ) + 2 * M.relArrival iA - 2 * M.relCompletion iC)) := by rfl

/-- Completions drift component $g_C(q, i_A, i_C)$ (`eq:g-f-completion-term` in
`lem:generator-expand`, `main.tex:972-974`). -/
noncomputable def MamsQueue.completionDriftTerm (q : ℕ) (iA : A) (iC : C) : ℝ :=
  ∑ jC : C, ∑ c : Fin 2, M.comp.rate iC jC c *
    (((q : ℝ) - (c.val : ℝ) + (unusedService c.val q : ℝ)) *
      ((q : ℝ) - (c.val : ℝ) + (unusedService c.val q : ℝ) +
        2 * M.relArrival iA - 2 * M.relCompletion jC) -
      (q : ℝ) * ((q : ℝ) + 2 * M.relArrival iA - 2 * M.relCompletion iC))

theorem MamsQueue.completionDriftTerm_def (q : ℕ) (iA : A) (iC : C) :
    M.completionDriftTerm q iA iC =
      ∑ jC : C, ∑ c : Fin 2, M.comp.rate iC jC c *
        (((q : ℝ) - (c.val : ℝ) + (unusedService c.val q : ℝ)) *
          ((q : ℝ) - (c.val : ℝ) + (unusedService c.val q : ℝ) +
            2 * M.relArrival iA - 2 * M.relCompletion jC) -
          (q : ℝ) * ((q : ℝ) + 2 * M.relArrival iA - 2 * M.relCompletion iC)) := by rfl

end MamsQueueAPI

end Papers.arxiv_2405_04102
