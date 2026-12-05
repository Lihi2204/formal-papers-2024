module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Collet, Servet Martínez, "Maxentropy
   completion and properties of some partially defined Stationary Markov chains",
   arXiv:2402.14019, https://arxiv.org/abs/2402.14019. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.Unichain
public import Papers.arxiv_2402_14019.Basic
public import TauCeti.Probability.Kernel.Matrix.Basic
public import TauCeti.Probability.Process.MarkovChain
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Quasi-Stationary Distributions, Geometric Hitting Times, and Exit Laws

Formalization of Section 4.1 of Pierre Collet and Servet Martínez, *"Maxentropy
completion and properties of some partially defined Stationary Markov chains"* (`arXiv:2402.14019`),
showing that $\widehat{\pi}_I$ and $\widehat{\pi}_{\mathcal{E}}$ are quasi-stationary
distributions for the killed chains $X^{(I)}$ and $X^{(\mathcal{E})}$, with independent geometric
hitting times $\tau_{\mathcal{E}} \sim \mathrm{Geometric}(\pi(\mathcal{E}))$ and
$\tau_I \sim \mathrm{Geometric}(\pi(I))$ and exit laws $\widehat{\pi}_{\mathcal{E}}$ and
$\widehat{\pi}_I$.

## Main declarations

* `Papers.arxiv_2402_14019.piHatI_vecMul_blockII_pow`,
  `Papers.arxiv_2402_14019.piHatE_vecMul_blockEE_pow`: left-eigenvalue identities
  $\widehat{\pi}_I^t P_{I \times I}^n = \pi(I)^n \widehat{\pi}_I^t$ and
  $\widehat{\pi}_{\mathcal{E}}^t P_{\mathcal{E} \times \mathcal{E}}^n = \pi(\mathcal{E})^n
  \widehat{\pi}_{\mathcal{E}}^t$.
* `Papers.arxiv_2402_14019.chainPathLaw`: canonical path law on `ℕ → I ⊕ E` induced by the
  transition matrix $P$ and initial distribution $\mu$ via `TauCeti.Probability.markovChainLaw`.
* `Papers.arxiv_2402_14019.prob_staysInIUpTo_eq_pow`,
  `Papers.arxiv_2402_14019.prob_staysInIUpTo_at_eq`,
  `Papers.arxiv_2402_14019.cond_staysInIUpTo_prob_eq`,
  `Papers.arxiv_2402_14019.cond_staysInIUpTo_eq`,
  `Papers.arxiv_2402_14019.prob_hitsEAt_eq_geometric`,
  `Papers.arxiv_2402_14019.prob_hitsEAtWith_eq_prod`,
  `Papers.arxiv_2402_14019.prob_hitsEAtWith_eq_piHatE_mul_prob_hitsEAt`,
  `Papers.arxiv_2402_14019.prob_eventuallyHitsEWith_eq_piHatE`,
  `Papers.arxiv_2402_14019.prob_eventuallyHitsEWith_inter_hitsEAt`: quasi-stationarity of
  $\widehat{\pi}_I$, geometric law of $\tau_{\mathcal{E}}$, independence of
  $X_{\tau_{\mathcal{E}}}$ and $\tau_{\mathcal{E}}$, and Equation (22).
* `Papers.arxiv_2402_14019.prob_staysInEUpTo_eq_pow`,
  `Papers.arxiv_2402_14019.prob_staysInEUpTo_at_eq`,
  `Papers.arxiv_2402_14019.cond_staysInEUpTo_prob_eq`,
  `Papers.arxiv_2402_14019.cond_staysInEUpTo_eq`,
  `Papers.arxiv_2402_14019.prob_hitsIAt_eq_geometric`,
  `Papers.arxiv_2402_14019.prob_hitsIAtWith_eq_prod`,
  `Papers.arxiv_2402_14019.prob_hitsIAtWith_eq_piHatI_mul_prob_hitsIAt`,
  `Papers.arxiv_2402_14019.prob_eventuallyHitsIWith_eq_piHatI`,
  `Papers.arxiv_2402_14019.prob_eventuallyHitsIWith_inter_hitsIAt`,
  `Papers.arxiv_2402_14019.prob_labyrinth_cylinder_hittingI_gt`,
  `Papers.arxiv_2402_14019.prob_labyrinth_cylinder_stays_hittingI_gt`,
  `Papers.arxiv_2402_14019.cond_labyrinth_cylinder_stays_hittingI_gt`,
  `Papers.arxiv_2402_14019.cond_staysInEUpTo_given_labyrinth_cylinder`: quasi-stationarity of
  $\widehat{\pi}_{\mathcal{E}}$, geometric law of $\tau_I$, independence of $X_{\tau_I}$ and
  $\tau_I$, Equation (23), and conditional independence / memorylessness of
  $\tau_I$.

## Source correspondence

* Section 4.1, Equations (22) and (23).
-/

public section

namespace Papers.arxiv_2402_14019

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

section MatrixPowers

variable {I E : Type*}

/-- Iterated left-eigenvalue identity $\widehat{\pi}_I^t P_{I \times I}^n =
\pi(I)^n \widehat{\pi}_I^t$ (Section 4.1). -/
theorem piHatI_vecMul_blockII_pow [Fintype I] [Fintype E] [DecidableEq I]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} {pi : I ⊕ E → ℝ}
    (hstat : IsStationaryMeasure P pi) (hpi : IsProbDist pi) (hH1 : SatisfiesH1 P pi)
    (n : ℕ) (j : I) :
    ∑ i : I, piHatI pi i * ((blockII P) ^ n) i j = (piMassI pi) ^ n * piHatI pi j := by
  induction n generalizing j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, one_mul]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    simp_rw [Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hstep : ∀ k : I,
        ∑ i : I, piHatI pi i * ((blockII P ^ n) i k * blockII P k j) =
          (piMassI pi) ^ n * (piHatI pi k * blockII P k j) := by
      intro k
      calc
        ∑ i : I, piHatI pi i * ((blockII P ^ n) i k * blockII P k j)
          = (∑ i : I, piHatI pi i * (blockII P ^ n) i k) * blockII P k j := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ((piMassI pi) ^ n * piHatI pi k) * blockII P k j := by rw [ih k]
        _ = (piMassI pi) ^ n * (piHatI pi k * blockII P k j) := by ring
    simp_rw [hstep, ← Finset.mul_sum, piHatI_apply]
    have h1 : ∑ k : I, (piMassI pi)⁻¹ * pi (.inl k) * blockII P k j =
        (piMassI pi)⁻¹ * ∑ k : I, pi (.inl k) * blockII P k j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, piI_vecMul_blockII_eq hstat hpi hH1 j]
    ring

/-- Iterated left-eigenvalue identity $\widehat{\pi}_{\mathcal{E}}^t
P_{\mathcal{E} \times \mathcal{E}}^n = \pi(\mathcal{E})^n \widehat{\pi}_{\mathcal{E}}^t$
under `(H2)` (Section 4.1). -/
theorem piHatE_vecMul_blockEE_pow [Fintype E] [DecidableEq E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} {pi : I ⊕ E → ℝ}
    (hH2 : SatisfiesH2 P pi) (n : ℕ) (e : E) :
    ∑ d : E, piHatE pi d * ((blockEE P) ^ n) d e = (piMassE pi) ^ n * piHatE pi e := by
  induction n generalizing e with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, one_mul]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    simp_rw [Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hstep : ∀ c : E,
        ∑ d : E, piHatE pi d * ((blockEE P ^ n) d c * blockEE P c e) =
          (piMassE pi) ^ n * (piHatE pi c * blockEE P c e) := by
      intro c
      calc
        ∑ d : E, piHatE pi d * ((blockEE P ^ n) d c * blockEE P c e)
          = (∑ d : E, piHatE pi d * (blockEE P ^ n) d c) * blockEE P c e := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun d _ ↦ by ring
        _ = ((piMassE pi) ^ n * piHatE pi c) * blockEE P c e := by rw [ih c]
        _ = (piMassE pi) ^ n * (piHatE pi c * blockEE P c e) := by ring
    simp_rw [hstep, ← Finset.mul_sum, piHatE_apply, blockEE_apply]
    have h1 : ∑ c : E, (piMassE pi)⁻¹ * pi (.inr c) * P (.inr c) (.inr e) =
        (piMassE pi)⁻¹ * ∑ c : E, pi (.inr c) * P (.inr c) (.inr e) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    rw [h1, hH2 e]
    ring

end MatrixPowers

section PathMeasureAndHittingEvents

variable {I E : Type*}

/-- Finite discrete initial measure $\sum_a \mu(a) \delta_a$ on a discrete state space. -/
@[expose] noncomputable def initialMeasure {α : Type*} [MeasurableSpace α] (mu : α → ℝ) :
    Measure α :=
  Measure.sum fun a : α ↦ ENNReal.ofReal (mu a) • Measure.dirac a

theorem initialMeasure_def {α : Type*} [MeasurableSpace α] (mu : α → ℝ) :
    initialMeasure mu = Measure.sum fun a : α ↦ ENNReal.ofReal (mu a) • Measure.dirac a := rfl

/-- Canonical path measure on `ℕ → I ⊕ E` for the Markov chain with transition matrix $P$ and
initial distribution $\mu$, constructed via `TauCeti.Probability.markovChainLaw`. -/
@[expose] noncomputable def chainPathLaw [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    (mu : I ⊕ E → ℝ) : Measure (ℕ → I ⊕ E) :=
  TauCeti.Probability.markovChainLaw (initialMeasure mu)
    (Matrix.rowStochastic.toKernel hP.toRowStochastic)

theorem chainPathLaw_def [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    (mu : I ⊕ E → ℝ) :
    chainPathLaw hP mu =
      TauCeti.Probability.markovChainLaw (initialMeasure mu)
        (Matrix.rowStochastic.toKernel hP.toRowStochastic) := rfl

/-- Event $\{\tau_{\mathcal{E}} > n\}$: the chain remains in $I$ at all times $0, 1, \dots, n$. -/
@[expose] def staysInIUpTo (n : ℕ) : Set (ℕ → I ⊕ E) :=
  {x | ∀ k ≤ n, ∃ i : I, x k = .inl i}

/-- Event $\{\tau_{\mathcal{E}} = n, X_{\tau_{\mathcal{E}}} = d\}$ ($n \ge 1$): the chain stays in
$I$ for $0 \le k < n$ and enters $\mathcal{E}$ at state $d$ at time $n$. -/
@[expose] def hitsEAtWith (n : ℕ) (d : E) : Set (ℕ → I ⊕ E) :=
  {x | (∀ k < n, ∃ i : I, x k = .inl i) ∧ x n = .inr d}

/-- Event $\{\tau_{\mathcal{E}} = n\}$ ($n \ge 1$): first hitting of $\mathcal{E}$ occurs at
time $n$. -/
@[expose] def hitsEAt (n : ℕ) : Set (ℕ → I ⊕ E) :=
  {x | (∀ k < n, ∃ i : I, x k = .inl i) ∧ ∃ d : E, x n = .inr d}

/-- Event $\{X_{\tau_{\mathcal{E}}} = d\}$: the chain hits $\mathcal{E}$ at some time $n \ge 1$
and its entry state is $d$. -/
@[expose] def eventuallyHitsEWith (d : E) : Set (ℕ → I ⊕ E) :=
  ⋃ (n : ℕ) (_ : 1 ≤ n), hitsEAtWith n d

/-- Event $\{\tau_I > n\}$: the chain remains in $\mathcal{E}$ at all times $0, 1, \dots, n$. -/
@[expose] def staysInEUpTo (n : ℕ) : Set (ℕ → I ⊕ E) :=
  {x | ∀ k ≤ n, ∃ d : E, x k = .inr d}

/-- Event $\{\tau_I = n, X_{\tau_I} = i\}$ ($n \ge 1$): the chain stays in $\mathcal{E}$ for
$0 \le k < n$ and emerges into $I$ at state $i$ at time $n$. -/
@[expose] def hitsIAtWith (n : ℕ) (i : I) : Set (ℕ → I ⊕ E) :=
  {x | (∀ k < n, ∃ d : E, x k = .inr d) ∧ x n = .inl i}

/-- Event $\{\tau_I = n\}$ ($n \ge 1$): first hitting of $I$ occurs at time $n$. -/
@[expose] def hitsIAt (n : ℕ) : Set (ℕ → I ⊕ E) :=
  {x | (∀ k < n, ∃ d : E, x k = .inr d) ∧ ∃ i : I, x n = .inl i}

/-- Event $\{X_{\tau_I} = i\}$: the chain hits $I$ at some time $n \ge 1$ and its exit state is
$i$. -/
@[expose] def eventuallyHitsIWith (i : I) : Set (ℕ → I ⊕ E) :=
  ⋃ (n : ℕ) (_ : 1 ≤ n), hitsIAtWith n i

end PathMeasureAndHittingEvents

section CylinderHelpers

variable {I E : Type*}

private def snocState {m : ℕ} (w : Fin (m + 1) → I ⊕ E) (a : I ⊕ E) :
    Fin (m + 2) → I ⊕ E :=
  Fin.snoc (α := fun _ ↦ I ⊕ E) w a

private def prefixCyl (n : ℕ) (w : Fin (n + 1) → I ⊕ E) : Set (ℕ → I ⊕ E) :=
  {x | ∀ k : Fin (n + 1), x k.1 = w k}

private theorem measurableSet_prefixCyl [MeasurableSpace (I ⊕ E)]
    [MeasurableSingletonClass (I ⊕ E)] (n : ℕ) (w : Fin (n + 1) → I ⊕ E) :
    MeasurableSet (prefixCyl n w) := by
  have hpre : ((fun (x : ℕ → I ⊕ E) (k : Fin (n + 1)) ↦ x k.1) ⁻¹' {w}) = prefixCyl n w := by
    ext x
    simp [prefixCyl, funext_iff]
  rw [← hpre]
  exact (measurableSet_singleton w).preimage (by fun_prop)

private theorem initialMeasure_apply_singleton [Finite I] [Finite E]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)]
    (mu : I ⊕ E → ℝ) (a : I ⊕ E) :
    initialMeasure mu {a} = ENNReal.ofReal (mu a) := by
  classical
  have := Fintype.ofFinite I
  have := Fintype.ofFinite E
  rw [initialMeasure, Measure.sum_apply _ (measurableSet_singleton a), tsum_fintype]
  rw [Finset.sum_eq_single a]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton a)]
  · intro b _ hba
    simp [Measure.dirac_apply' _ (measurableSet_singleton a), Ne.symm hba]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

private instance instIsFiniteMeasure_initialMeasure [Finite I] [Finite E]
    [MeasurableSpace (I ⊕ E)] (mu : I ⊕ E → ℝ) : IsFiniteMeasure (initialMeasure mu) := by
  have := Fintype.ofFinite I
  have := Fintype.ofFinite E
  refine ⟨?_⟩
  rw [initialMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.sum_lt_top.mpr fun a _ ↦ ENNReal.ofReal_lt_top

private instance instIsFiniteMeasure_chainPathLaw [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace (I ⊕ E)]
    [MeasurableSingletonClass (I ⊕ E)] {P : Matrix (I ⊕ E) (I ⊕ E) ℝ}
    (hP : IsStochasticMatrix P) (mu : I ⊕ E → ℝ) :
    IsFiniteMeasure (chainPathLaw hP mu) := by
  rw [chainPathLaw]
  infer_instance

private theorem chainPathLaw_prefixCyl_real [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace (I ⊕ E)]
    [MeasurableSingletonClass (I ⊕ E)] {P : Matrix (I ⊕ E) (I ⊕ E) ℝ}
    (hP : IsStochasticMatrix P) {mu : I ⊕ E → ℝ} (hmu : ∀ a, 0 ≤ mu a)
    (n : ℕ) (w : Fin (n + 1) → I ⊕ E) :
    (chainPathLaw hP mu).real (prefixCyl n w) =
      mu (w 0) * ∏ k : Fin n, P (w k.castSucc) (w k.succ) := by
  have hmeas : Measurable fun (x : ℕ → I ⊕ E) (k : Fin (n + 1)) ↦ x k.1 := by fun_prop
  have hpre : ((fun (x : ℕ → I ⊕ E) (k : Fin (n + 1)) ↦ x k.1) ⁻¹' {w}) = prefixCyl n w := by
    ext x
    simp [prefixCyl, funext_iff]
  have henn : chainPathLaw hP mu (prefixCyl n w) =
      ENNReal.ofReal (mu (w 0) * ∏ k : Fin n, P (w k.castSucc) (w k.succ)) := by
    rw [← hpre, ← Measure.map_apply hmeas (measurableSet_singleton w), chainPathLaw,
      TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton,
      initialMeasure_apply_singleton]
    simp only [Matrix.rowStochastic.toKernel_apply_singleton]
    have hcoe : ∀ k : Fin n,
        ((hP.toRowStochastic).val (w k.castSucc) (w k.succ) : ℝ≥0∞) =
          ENNReal.ofReal (P (w k.castSucc) (w k.succ)) := fun _ ↦ by
      rw [← ENNReal.ofReal_coe_nnreal, IsStochasticMatrix.coe_toRowStochastic_apply]
    simp_rw [hcoe]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ hP.1 _ _),
      ← ENNReal.ofReal_mul (hmu (w 0))]
  rw [Measure.real, henn,
    ENNReal.toReal_ofReal (mul_nonneg (hmu (w 0)) (Finset.prod_nonneg fun k _ ↦ hP.1 _ _))]

private theorem measureReal_biUnion_prefixCyl [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace (I ⊕ E)]
    [MeasurableSingletonClass (I ⊕ E)] {P : Matrix (I ⊕ E) (I ⊕ E) ℝ}
    (hP : IsStochasticMatrix P) {mu : I ⊕ E → ℝ} (hmu : ∀ a, 0 ≤ mu a)
    {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → Fin (n + 1) → I ⊕ E)
    (hinj : Function.Injective f) :
    (chainPathLaw hP mu).real (⋃ i ∈ s, prefixCyl n (f i)) =
      ∑ i ∈ s, (mu (f i 0) * ∏ k : Fin n, P (f i k.castSucc) (f i k.succ)) := by
  have hdisj : (s : Set ι).PairwiseDisjoint fun i ↦ prefixCyl n (f i) := by
    intro i₁ _ i₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    apply hinj
    funext k
    have h1 := hx₁ k
    rw [hx₂ k] at h1
    exact h1.symm
  rw [measureReal_biUnion_finset hdisj (fun i _ ↦ measurableSet_prefixCyl n (f i))]
  refine Finset.sum_congr rfl fun i _ ↦ chainPathLaw_prefixCyl_real hP hmu n (f i)

private theorem measureReal_iUnion_nat_disjoint {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : ℕ → Set Ω}
    (hdisj : Pairwise (Function.onFun Disjoint f)) (hmeas : ∀ n, MeasurableSet (f n)) :
    μ.real (⋃ n, f n) = ∑' n, μ.real (f n) := by
  rw [Measure.real, measure_iUnion hdisj hmeas,
    ENNReal.tsum_toReal_eq (fun n ↦ measure_ne_top μ _)]
  rfl

private def finSnocEquiv (α : Type*) (n : ℕ) :
    ((Fin (n + 1) → α) × α) ≃ (Fin (n + 2) → α) where
  toFun p := Fin.snoc (α := fun _ ↦ α) p.1 p.2
  invFun w := (Fin.init w, w (Fin.last (n + 1)))
  left_inv p := by
    ext k
    · simp [Fin.init]
    · simp
  right_inv w := by
    ext k
    refine Fin.lastCases ?_ (fun r ↦ ?_) k
    · simp
    · simp [Fin.init]

private theorem path_sum_eq_pow {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (n : ℕ) (mu : α → ℝ) (y : α) :
    ∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) → α ↦ w (Fin.last n) = y),
        mu (w 0) * ∏ k : Fin n, M (w k.castSucc) (w k.succ) =
      ∑ x : α, mu x * (M ^ n) x y := by
  rw [Finset.sum_filter]
  induction n generalizing y with
  | zero =>
    let e0 : α ≃ (Fin 1 → α) :=
      { toFun := fun a _ ↦ a
        invFun := fun w ↦ w 0
        left_inv := fun _ ↦ rfl
        right_inv := fun w ↦ funext fun i ↦ by rw [Fin.eq_zero i] }
    rw [← Fintype.sum_equiv e0 _ _ (fun _ ↦ rfl)]
    simp [e0, Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ]
    simp_rw [Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hrec : ∀ a : α,
        ∑ x : α, mu x * ((M ^ n) x a * M a y) =
          (∑ u : Fin (n + 1) → α, (if u (Fin.last n) = a then
            mu (u 0) * ∏ k : Fin n, M (u k.castSucc) (u k.succ) else 0)) * M a y := by
      intro a
      rw [ih a, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    simp_rw [hrec]
    rw [← Fintype.sum_equiv (finSnocEquiv α n) _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    have hlhs :
        (∑ u : Fin (n + 1) → α, ∑ a : α,
          if (finSnocEquiv α n) (u, a) (Fin.last (n + 1)) = y then
            mu ((finSnocEquiv α n) (u, a) 0) *
              ∏ k : Fin (n + 1),
                M ((finSnocEquiv α n) (u, a) k.castSucc) ((finSnocEquiv α n) (u, a) k.succ)
          else 0) =
        ∑ u : Fin (n + 1) → α,
          (mu (u 0) * ∏ k : Fin n, M (u k.castSucc) (u k.succ)) * M (u (Fin.last n)) y := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hterm_u : ∀ a : α,
          (if (finSnocEquiv α n) (u, a) (Fin.last (n + 1)) = y then
            mu ((finSnocEquiv α n) (u, a) 0) *
              ∏ k : Fin (n + 1),
                M ((finSnocEquiv α n) (u, a) k.castSucc) ((finSnocEquiv α n) (u, a) k.succ)
          else 0) =
          if a = y then
            (mu (u 0) * ∏ k : Fin n, M (u k.castSucc) (u k.succ)) * M (u (Fin.last n)) a
          else 0 := by
        intro a
        simp only [finSnocEquiv, Equiv.coe_fn_mk, Fin.snoc_last, Fin.prod_univ_castSucc,
          Fin.snoc_castSucc, Fin.succ_last]
        have h0 : Fin.snoc (α := fun _ ↦ α) u a 0 = u 0 := by
          change Fin.snoc (α := fun _ ↦ α) u a (0 : Fin (n + 1)).castSucc = u 0
          simp only [Fin.snoc_castSucc]
        have hstep : ∀ i : Fin n,
            Fin.snoc (α := fun _ ↦ α) u a i.castSucc.succ = u i.succ := by
          intro i
          change Fin.snoc (α := fun _ ↦ α) u a i.succ.castSucc = u i.succ
          simp only [Fin.snoc_castSucc]
        simp_rw [h0, hstep]
        split_ifs <;> ring
      simp_rw [hterm_u]
      simp
    have hrhs :
        (∑ b : α,
          (∑ u : Fin (n + 1) → α,
            if u (Fin.last n) = b then
              mu (u 0) * ∏ k : Fin n, M (u k.castSucc) (u k.succ)
            else 0) * M b y) =
        ∑ u : Fin (n + 1) → α,
          (mu (u 0) * ∏ k : Fin n, M (u k.castSucc) (u k.succ)) * M (u (Fin.last n)) y := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hterm_b : ∀ b : α,
          (if u (Fin.last n) = b then
            mu (u 0) * ∏ k : Fin n, M (u k.castSucc) (u k.succ)
          else 0) * M b y =
          if u (Fin.last n) = b then
            (mu (u 0) * ∏ k : Fin n, M (u k.castSucc) (u k.succ)) * M b y
          else 0 := fun b ↦ by split_ifs <;> ring
      simp_rw [hterm_b]
      simp
    exact hlhs.trans hrhs.symm

end CylinderHelpers

section VisibleQuasiStationarity

variable {I E : Type*}

private theorem piHatI_ext_nonneg [Fintype I] [Fintype E] {pi : I ⊕ E → ℝ} (hpi : IsProbDist pi)
    (a : I ⊕ E) :
    0 ≤ Sum.elim (piHatI pi) (fun _ : E ↦ (0 : ℝ)) a := by
  cases a with
  | inl i =>
    exact mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg (s := (Finset.univ : Finset I))
      fun _ _ ↦ hpi.1 _)) (hpi.1 _)
  | inr _ => exact le_refl 0

private theorem staysInIUpTo_at_eq_biUnion [Fintype I] [DecidableEq I] (n : ℕ) (j : I) :
    staysInIUpTo (E := E) n ∩ {x | x n = .inl j} =
      ⋃ w ∈ Finset.univ.filter (fun w : Fin (n + 1) → I ↦ w (Fin.last n) = j),
        prefixCyl n (fun k ↦ .inl (w k)) := by
  ext x
  simp only [staysInIUpTo, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, prefixCyl]
  constructor
  · rintro ⟨hx, hxn⟩
    choose w hw using fun k : Fin (n + 1) ↦ hx k.1 (Nat.lt_succ_iff.mp k.2)
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩, hw⟩
    have hlast := hw (Fin.last n)
    simp only [Fin.val_last, hxn, Sum.inl.injEq] at hlast
    exact hlast.symm
  · rintro ⟨w, hmem, hw⟩
    have hj : w (Fin.last n) = j := (Finset.mem_filter.mp hmem).2
    refine ⟨fun k hk ↦ ⟨w ⟨k, Nat.lt_succ_of_le hk⟩, hw ⟨k, Nat.lt_succ_of_le hk⟩⟩, ?_⟩
    have hlast := hw (Fin.last n)
    simpa [hj] using hlast

/-- Quasi-stationarity of $\widehat{\pi}_I$ at time $n$ (Section 4.1):
$\mathbb{P}_{\widehat{\pi}_I}(X_n = j, \tau_{\mathcal{E}} > n) =
\pi(I)^n \widehat{\pi}_I(j)$. -/
theorem prob_staysInIUpTo_at_eq [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P) {pi : I ⊕ E → ℝ}
    (hstat : IsStationaryMeasure P pi) (hpi : IsProbDist pi) (hH1 : SatisfiesH1 P pi)
    (n : ℕ) (j : I) :
    (chainPathLaw hP (Sum.elim (piHatI pi) (fun _ : E ↦ (0 : ℝ)))).real
        (staysInIUpTo n ∩ {x | x n = .inl j}) =
      (piMassI pi) ^ n * piHatI pi j := by
  have hinj : Function.Injective (fun (w : Fin (n + 1) → I) (k : Fin (n + 1)) ↦
      (Sum.inl (w k) : I ⊕ E)) := by
    intro w₁ w₂ h
    funext k
    exact Sum.inl.inj (congrFun h k)
  let s_j : Finset (Fin (n + 1) → I) :=
    Finset.univ.filter (fun w : Fin (n + 1) → I ↦ w (Fin.last n) = j)
  have hset : staysInIUpTo (E := E) n ∩ {x | x n = .inl j} =
      ⋃ w ∈ s_j, prefixCyl n (fun k ↦ .inl (w k)) :=
    staysInIUpTo_at_eq_biUnion n j
  rw [hset, measureReal_biUnion_prefixCyl hP (piHatI_ext_nonneg hpi) s_j n _ hinj]
  simp only [Sum.elim_inl]
  exact (path_sum_eq_pow (blockII P) n (piHatI pi) j).trans
    (piHatI_vecMul_blockII_pow hstat hpi hH1 n j)

/-- Survival probability of $X^{(I)}$ (Section 4.1):
$\mathbb{P}_{\widehat{\pi}_I}(\tau_{\mathcal{E}} > n) = \pi(I)^n$. -/
theorem prob_staysInIUpTo_eq_pow [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P) {pi : I ⊕ E → ℝ}
    (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi) (hH1 : SatisfiesH1 P pi)
    (n : ℕ) :
    (chainPathLaw hP (Sum.elim (piHatI pi) (fun _ : E ↦ (0 : ℝ)))).real (staysInIUpTo n) =
      (piMassI pi) ^ n := by
  have hunion : staysInIUpTo (I := I) (E := E) n =
      ⋃ j ∈ (Finset.univ : Finset I), (staysInIUpTo n ∩ {x | x n = .inl j}) := by
    ext x
    simp only [staysInIUpTo, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ,
      Set.mem_inter_iff, exists_prop, true_and]
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := hx n (le_refl n)
      exact ⟨j, hx, hj⟩
    · rintro ⟨j, hx, _⟩
      exact hx
  have hdisj : ((Finset.univ : Finset I) : Set I).PairwiseDisjoint fun j ↦
      staysInIUpTo (E := E) n ∩ {x | x n = .inl j} := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    have h1 : x n = Sum.inl j₁ := hx₁.2
    have h2 : x n = Sum.inl j₂ := hx₂.2
    rw [h2] at h1
    exact hne (Sum.inl.inj h1.symm)
  have hmeas : ∀ j : I, MeasurableSet (staysInIUpTo (E := E) n ∩ {x | x n = .inl j}) := by
    intro j
    rw [staysInIUpTo_at_eq_biUnion]
    exact Finset.measurableSet_biUnion _ fun w _ ↦ measurableSet_prefixCyl n _
  rw [hunion, measureReal_biUnion_finset hdisj (fun j _ ↦ hmeas j)]
  simp_rw [prob_staysInIUpTo_at_eq hP hstat hpi.isProbDist hH1 n]
  rw [← Finset.mul_sum, (piHatI_isPositiveDist hpi.1).2, mul_one]

private theorem measurableSet_staysInIUpTo [Finite I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] (n : ℕ) :
    MeasurableSet (staysInIUpTo (I := I) (E := E) n) := by
  have hs : staysInIUpTo (I := I) (E := E) n =
      ⋂ k ∈ Finset.range (n + 1), ⋃ i : I, {x | x k = .inl i} := by
    ext x; simp [staysInIUpTo]
  rw [hs]
  refine Finset.measurableSet_biInter _ fun k _ ↦ MeasurableSet.iUnion fun i ↦ ?_
  exact (measurableSet_singleton (Sum.inl i : I ⊕ E)).preimage (measurable_pi_apply k)

/-- Quasi-stationary conditional distribution of $X_n$ given $\{\tau_{\mathcal{E}} > n\}$ in
ratio form (Section 4.1):
$\mathbb{P}_{\widehat{\pi}_I}(X_n = j, \tau_{\mathcal{E}} > n) /
\mathbb{P}_{\widehat{\pi}_I}(\tau_{\mathcal{E}} > n) = \widehat{\pi}_I(j)$. -/
theorem cond_staysInIUpTo_prob_eq [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P) {pi : I ⊕ E → ℝ}
    (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi) (hH1 : SatisfiesH1 P pi)
    (n : ℕ) (j : I) :
    (chainPathLaw hP (Sum.elim (piHatI pi) (fun _ : E ↦ (0 : ℝ)))).real
          (staysInIUpTo n ∩ {x | x n = .inl j}) /
        (chainPathLaw hP (Sum.elim (piHatI pi) (fun _ : E ↦ (0 : ℝ)))).real
          (staysInIUpTo n) =
      piHatI pi j := by
  rw [prob_staysInIUpTo_at_eq hP hstat hpi.isProbDist hH1 n j,
    prob_staysInIUpTo_eq_pow hP hstat hpi hH1 n]
  exact mul_div_cancel_left₀ _ (pow_ne_zero n (piMassI_pos hpi.1).ne')

/-- Quasi-stationary conditional distribution of $X_n$ given $\{\tau_{\mathcal{E}} > n\}$
(Section 4.1):
$\mathbb{P}_{\widehat{\pi}_I}(X_n = j \mid \tau_{\mathcal{E}} > n) = \widehat{\pi}_I(j)$. -/
theorem cond_staysInIUpTo_eq [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P) {pi : I ⊕ E → ℝ}
    (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi) (hH1 : SatisfiesH1 P pi)
    (n : ℕ) (j : I) :
    ((chainPathLaw hP (Sum.elim (piHatI pi) (fun _ : E ↦ (0 : ℝ))))[{x | x n = .inl j} |
        staysInIUpTo n]).toReal =
      piHatI pi j := by
  rw [cond_apply (measurableSet_staysInIUpTo n), ENNReal.toReal_mul, ENNReal.toReal_inv]
  change ((chainPathLaw hP (Sum.elim (piHatI pi) (fun _ : E ↦ (0 : ℝ)))).real
      (staysInIUpTo n))⁻¹ *
    (chainPathLaw hP (Sum.elim (piHatI pi) (fun _ : E ↦ (0 : ℝ)))).real
      (staysInIUpTo n ∩ {x | x n = .inl j}) = piHatI pi j
  rw [← div_eq_inv_mul]
  exact cond_staysInIUpTo_prob_eq hP hstat hpi hH1 n j

private theorem hitsEAtWith_succ_eq_biUnion [Fintype I] (m : ℕ) (d : E) :
    hitsEAtWith (I := I) (m + 1) d =
      ⋃ w ∈ (Finset.univ : Finset (Fin (m + 1) → I)),
        prefixCyl (m + 1) (snocState (fun r ↦ .inl (w r)) (.inr d)) := by
  ext x
  simp only [hitsEAtWith, Set.mem_ofPred_eq, Set.mem_iUnion, prefixCyl]
  constructor
  · rintro ⟨hx, hxd⟩
    choose w hw using fun k : Fin (m + 1) ↦ hx k.1 k.2
    refine ⟨w, Finset.mem_univ w, fun k ↦ ?_⟩
    refine Fin.lastCases ?_ (fun r ↦ ?_) k
    · simp only [snocState, Fin.snoc_last]; exact hxd
    · simp only [snocState, Fin.snoc_castSucc]; exact hw r
  · rintro ⟨w, _, hw⟩
    refine ⟨fun k hk ↦ ⟨w ⟨k, hk⟩, ?_⟩, ?_⟩
    · have h := hw (Fin.castSucc ⟨k, hk⟩)
      simp only [snocState, Fin.snoc_castSucc] at h
      exact h
    · have h := hw (Fin.last (m + 1))
      simp only [snocState, Fin.snoc_last] at h
      exact h

/-- Joint law of $(\tau_{\mathcal{E}}, X_{\tau_{\mathcal{E}}})$ starting from $\widehat{\pi}_I$
(Section 4.1): for every $n \ge 1$ and $d \in \mathcal{E}$,
$\mathbb{P}_{\widehat{\pi}_I}(\tau_{\mathcal{E}} = n, X_{\tau_{\mathcal{E}}} = d) =
\widehat{\pi}_{\mathcal{E}}(d) \cdot \pi(I)^{n - 1} \pi(\mathcal{E})$. -/
theorem prob_hitsEAtWith_eq_prod [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P) {pi : I ⊕ E → ℝ}
    (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi) (hH1 : SatisfiesH1 P pi)
    (hH2 : SatisfiesH2 P pi) {n : ℕ} (hn : 1 ≤ n) (d : E) :
    (chainPathLaw hP (Sum.elim (piHatI pi) (fun _ : E ↦ (0 : ℝ)))).real (hitsEAtWith n d) =
      piHatE pi d * ((piMassI pi) ^ (n - 1) * piMassE pi) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  have hinj : Function.Injective (fun w : Fin (m + 1) → I ↦
      snocState (fun r ↦ .inl (w r)) (.inr d)) := by
    intro w₁ w₂ h
    funext r
    have hr := congrFun h (Fin.castSucc r)
    simp only [snocState, Fin.snoc_castSucc, Sum.inl.injEq] at hr
    exact hr
  let u_all : Finset (Fin (m + 1) → I) := Finset.univ
  have hset : hitsEAtWith (I := I) (m + 1) d =
      ⋃ w ∈ u_all, prefixCyl (m + 1) (snocState (fun r ↦ .inl (w r)) (.inr d)) :=
    hitsEAtWith_succ_eq_biUnion m d
  rw [hset,
    measureReal_biUnion_prefixCyl hP (piHatI_ext_nonneg hpi.isProbDist) u_all (m + 1) _ hinj]
  have hterm : ∀ w : Fin (m + 1) → I,
      (Sum.elim (piHatI pi) (fun _ : E ↦ (0 : ℝ))
          (snocState (fun r ↦ .inl (w r)) (.inr d) 0) *
        ∏ k : Fin (m + 1), P (snocState (fun r ↦ .inl (w r)) (.inr d) k.castSucc)
          (snocState (fun r ↦ .inl (w r)) (.inr d) k.succ)) =
      (piHatI pi (w 0) * ∏ r : Fin m, blockII P (w r.castSucc) (w r.succ)) *
        blockIE P (w (Fin.last m)) d := by
    intro w
    simp only [snocState, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      Fin.succ_last, blockII_apply, blockIE_apply]
    have h0 : Fin.snoc (α := fun _ ↦ I ⊕ E) (fun r ↦ .inl (w r)) (.inr d) 0 = .inl (w 0) := by
      change Fin.snoc (α := fun _ ↦ I ⊕ E) (fun r ↦ .inl (w r)) (.inr d)
        (0 : Fin (m + 1)).castSucc = .inl (w 0)
      simp only [Fin.snoc_castSucc]
    have hstep : ∀ r : Fin m,
        Fin.snoc (α := fun _ ↦ I ⊕ E) (fun r ↦ .inl (w r)) (.inr d) r.castSucc.succ =
          .inl (w r.succ) := by
      intro r
      change Fin.snoc (α := fun _ ↦ I ⊕ E) (fun r ↦ .inl (w r)) (.inr d)
        r.succ.castSucc = .inl (w r.succ)
      simp only [Fin.snoc_castSucc]
    simp_rw [h0, hstep, Sum.elim_inl]
    ring
  simp_rw [hterm]
  have hgroup : ∑ w ∈ u_all,
      (piHatI pi (w 0) * ∏ r : Fin m, blockII P (w r.castSucc) (w r.succ)) *
        blockIE P (w (Fin.last m)) d =
      ∑ j : I, (∑ w ∈ Finset.univ.filter (fun w : Fin (m + 1) → I ↦ w (Fin.last m) = j),
        piHatI pi (w 0) * ∏ r : Fin m, blockII P (w r.castSucc) (w r.succ)) *
        blockIE P j d := by
    simp_rw [u_all, Finset.sum_filter, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp
  rw [hgroup]
  simp_rw [path_sum_eq_pow (blockII P) m (piHatI pi),
    piHatI_vecMul_blockII_pow hstat hpi.isProbDist hH1 m]
  have hI_pos : 0 < piMassI pi := piMassI_pos hpi.1
  have hE_pos : 0 < piMassE pi := piMassE_pos hpi.1
  have hsum : ∑ j : I, (piMassI pi) ^ m * piHatI pi j * blockIE P j d =
      (piMassI pi) ^ m * ((piMassI pi)⁻¹ * ∑ j : I, pi (.inl j) * blockIE P j d) := by
    simp only [piHatI_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, ← piE_eq_inv_piMassI_mul hstat hpi.isProbDist hH2 hI_pos.ne' d]
  simp only [Nat.succ_sub_one, piHatE_apply]
  field_simp [hE_pos.ne']

/-- Geometric hitting time $\tau_{\mathcal{E}} \sim \mathrm{Geometric}(\pi(\mathcal{E}))$
starting from $\widehat{\pi}_I$ (Section 4.1):
$\mathbb{P}_{\widehat{\pi}_I}(\tau_{\mathcal{E}} = n) = \pi(I)^{n - 1} \pi(\mathcal{E})$
for all $n \ge 1$. -/
theorem prob_hitsEAt_eq_geometric [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P) {pi : I ⊕ E → ℝ}
    (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi) (hH1 : SatisfiesH1 P pi)
    (hH2 : SatisfiesH2 P pi) {n : ℕ} (hn : 1 ≤ n) :
    (chainPathLaw hP (Sum.elim (piHatI pi) (fun _ : E ↦ (0 : ℝ)))).real (hitsEAt n) =
      (piMassI pi) ^ (n - 1) * piMassE pi := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  have hunion : hitsEAt (I := I) (E := E) (m + 1) =
      ⋃ d ∈ (Finset.univ : Finset E), hitsEAtWith (m + 1) d := by
    ext x
    simp only [hitsEAt, hitsEAtWith, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ,
      exists_prop, true_and]
    exact ⟨fun ⟨h1, d, h2⟩ ↦ ⟨d, h1, h2⟩, fun ⟨d, h1, h2⟩ ↦ ⟨h1, d, h2⟩⟩
  have hdisj : ((Finset.univ : Finset E) : Set E).PairwiseDisjoint fun d ↦
      hitsEAtWith (I := I) (m + 1) d := by
    intro d₁ _ d₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    have h1 : x (m + 1) = Sum.inr d₁ := hx₁.2
    have h2 : x (m + 1) = Sum.inr d₂ := hx₂.2
    rw [h2] at h1
    exact hne (Sum.inr.inj h1.symm)
  have hmeas : ∀ d : E, MeasurableSet (hitsEAtWith (I := I) (m + 1) d) := by
    intro d
    rw [hitsEAtWith_succ_eq_biUnion]
    exact Finset.measurableSet_biUnion _ fun w _ ↦ measurableSet_prefixCyl (m + 1) _
  rw [hunion, measureReal_biUnion_finset hdisj (fun d _ ↦ hmeas d)]
  simp_rw [prob_hitsEAtWith_eq_prod hP hstat hpi hH1 hH2 hn]
  rw [← Finset.sum_mul, (piHatE_isPositiveDist hpi.1).2, one_mul]

/-- Equation (22): starting from $\widehat{\pi}_I$, the exit distribution
from $I$ into $\mathcal{E}$ is $\widehat{\pi}_{\mathcal{E}}$:
$\mathbb{P}_{\widehat{\pi}_I}(X_{\tau_{\mathcal{E}}} = d) = \widehat{\pi}_{\mathcal{E}}(d)$. -/
theorem prob_eventuallyHitsEWith_eq_piHatE [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P) {pi : I ⊕ E → ℝ}
    (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi) (hH1 : SatisfiesH1 P pi)
    (hH2 : SatisfiesH2 P pi) (d : E) :
    (chainPathLaw hP (Sum.elim (piHatI pi) (fun _ : E ↦ (0 : ℝ)))).real
        (eventuallyHitsEWith d) =
      piHatE pi d := by
  have hunion : eventuallyHitsEWith (I := I) d = ⋃ m : ℕ, hitsEAtWith (m + 1) d := by
    ext x
    simp only [eventuallyHitsEWith, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨n, hn, hx⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
      exact ⟨m, hx⟩
    · rintro ⟨m, hx⟩
      exact ⟨m + 1, Nat.succ_pos m, hx⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun m : ℕ ↦ hitsEAtWith (I := I) (m + 1) d) := by
    intro m₁ m₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · obtain ⟨i, hi⟩ := hx₂.1 (m₁ + 1) (Nat.succ_lt_succ hlt)
      rw [hx₁.2] at hi
      cases hi
    · exact hne rfl
    · obtain ⟨i, hi⟩ := hx₁.1 (m₂ + 1) (Nat.succ_lt_succ hgt)
      rw [hx₂.2] at hi
      cases hi
  have hmeas : ∀ m : ℕ, MeasurableSet (hitsEAtWith (I := I) (m + 1) d) := by
    intro m
    rw [hitsEAtWith_succ_eq_biUnion]
    exact Finset.measurableSet_biUnion _ fun w _ ↦ measurableSet_prefixCyl (m + 1) _
  rw [hunion, measureReal_iUnion_nat_disjoint hdisj hmeas]
  simp_rw [fun m : ℕ ↦ prob_hitsEAtWith_eq_prod hP hstat hpi hH1 hH2 (Nat.succ_pos m) d]
  simp only [Nat.succ_sub_one]
  have hI_nonneg : 0 ≤ piMassI pi := (piMassI_pos hpi.1).le
  have hI_lt : piMassI pi < 1 := piMassI_lt_one hpi
  have hE_pos : 0 < piMassE pi := piMassE_pos hpi.1
  have hmass : piMassI pi + piMassE pi = 1 := piMassI_add_piMassE_eq_one hpi.isProbDist
  have hgeom : ∑' m : ℕ, (piMassI pi) ^ m = (1 - piMassI pi)⁻¹ :=
    tsum_geometric_of_lt_one hI_nonneg hI_lt
  have htsum : ∑' m : ℕ, piHatE pi d * ((piMassI pi) ^ m * piMassE pi) =
      piHatE pi d * ((∑' m : ℕ, (piMassI pi) ^ m) * piMassE pi) := by
    rw [tsum_mul_left, tsum_mul_right]
  rw [htsum, hgeom]
  have hsub : 1 - piMassI pi = piMassE pi := by linarith
  rw [hsub, inv_mul_cancel₀ hE_pos.ne', mul_one]

/-- Factoring $\{\tau_{\mathcal{E}} = n, X_{\tau_{\mathcal{E}}} = d\}$ into
$\{\tau_{\mathcal{E}} = n\} \cap \{X_n = d\}$ (Section 4.1). -/
theorem hitsEAtWith_eq_hitsEAt_inter (n : ℕ) (d : E) :
    hitsEAtWith (I := I) n d = hitsEAt n ∩ {x | x n = .inr d} := by
  ext x
  simp only [hitsEAtWith, hitsEAt, Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, d, h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- For $n \ge 1$, $\{X_{\tau_{\mathcal{E}}} = d\} \cap \{\tau_{\mathcal{E}} = n\} =
\{\tau_{\mathcal{E}} = n, X_{\tau_{\mathcal{E}}} = d\}$ (Section 4.1). -/
theorem eventuallyHitsEWith_inter_hitsEAt {n : ℕ} (hn : 1 ≤ n) (d : E) :
    eventuallyHitsEWith (I := I) d ∩ hitsEAt n = hitsEAtWith n d := by
  ext x
  simp only [eventuallyHitsEWith, hitsEAtWith, hitsEAt, Set.mem_inter_iff, Set.mem_iUnion,
    Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨⟨m, _, hm1, hm2⟩, hn1, _, hn2⟩
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · obtain ⟨i, hi⟩ := hn1 m hlt
      rw [hm2] at hi
      cases hi
    · exact ⟨hm1, hm2⟩
    · obtain ⟨i, hi⟩ := hm1 n hgt
      rw [hn2] at hi
      cases hi
  · intro hx
    exact ⟨⟨n, hn, hx⟩, hx.1, d, hx.2⟩

/-- Independence of $X_{\tau_{\mathcal{E}}}$ and $\tau_{\mathcal{E}}$ starting from
$\widehat{\pi}_I$ (Section 4.1): for every $n \ge 1$ and $d \in \mathcal{E}$,
$\mathbb{P}_{\widehat{\pi}_I}(X_{\tau_{\mathcal{E}}} = d, \tau_{\mathcal{E}} = n) =
\widehat{\pi}_{\mathcal{E}}(d) \, \mathbb{P}_{\widehat{\pi}_I}(\tau_{\mathcal{E}} = n)$. -/
theorem prob_hitsEAtWith_eq_piHatE_mul_prob_hitsEAt [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace (I ⊕ E)]
    [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P) {pi : I ⊕ E → ℝ}
    (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi) (hH1 : SatisfiesH1 P pi)
    (hH2 : SatisfiesH2 P pi) {n : ℕ} (hn : 1 ≤ n) (d : E) :
    (chainPathLaw hP (Sum.elim (piHatI pi) (fun _ : E ↦ (0 : ℝ)))).real (hitsEAtWith n d) =
      piHatE pi d *
        (chainPathLaw hP (Sum.elim (piHatI pi) (fun _ : E ↦ (0 : ℝ)))).real (hitsEAt n) := by
  rw [prob_hitsEAtWith_eq_prod hP hstat hpi hH1 hH2 hn d,
    prob_hitsEAt_eq_geometric hP hstat hpi hH1 hH2 hn]

/-- Independence of $\{X_{\tau_{\mathcal{E}}} = d\}$ and $\{\tau_{\mathcal{E}} = n\}$ starting
from $\widehat{\pi}_I$ (Section 4.1):
$\mathbb{P}_{\widehat{\pi}_I}(X_{\tau_{\mathcal{E}}} = d, \tau_{\mathcal{E}} = n) =
\mathbb{P}_{\widehat{\pi}_I}(X_{\tau_{\mathcal{E}}} = d) \,
\mathbb{P}_{\widehat{\pi}_I}(\tau_{\mathcal{E}} = n)$. -/
theorem prob_eventuallyHitsEWith_inter_hitsEAt [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace (I ⊕ E)]
    [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P) {pi : I ⊕ E → ℝ}
    (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi) (hH1 : SatisfiesH1 P pi)
    (hH2 : SatisfiesH2 P pi) {n : ℕ} (hn : 1 ≤ n) (d : E) :
    (chainPathLaw hP (Sum.elim (piHatI pi) (fun _ : E ↦ (0 : ℝ)))).real
        (eventuallyHitsEWith d ∩ hitsEAt n) =
      (chainPathLaw hP (Sum.elim (piHatI pi) (fun _ : E ↦ (0 : ℝ)))).real
          (eventuallyHitsEWith d) *
        (chainPathLaw hP (Sum.elim (piHatI pi) (fun _ : E ↦ (0 : ℝ)))).real (hitsEAt n) := by
  rw [eventuallyHitsEWith_inter_hitsEAt hn d,
    prob_eventuallyHitsEWith_eq_piHatE hP hstat hpi hH1 hH2 d]
  exact prob_hitsEAtWith_eq_piHatE_mul_prob_hitsEAt hP hstat hpi hH1 hH2 hn d

end VisibleQuasiStationarity

section LabyrinthQuasiStationarity

variable {I E : Type*}

private theorem piHatE_ext_nonneg [Fintype I] [Fintype E] {pi : I ⊕ E → ℝ} (hpi : IsProbDist pi)
    (a : I ⊕ E) :
    0 ≤ Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi) a := by
  cases a with
  | inl _ => exact le_refl 0
  | inr d =>
    exact mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg (s := (Finset.univ : Finset E))
      fun _ _ ↦ hpi.1 _)) (hpi.1 _)

private theorem staysInEUpTo_at_eq_biUnion [Fintype E] [DecidableEq E] (n : ℕ) (d : E) :
    staysInEUpTo (I := I) n ∩ {x | x n = .inr d} =
      ⋃ w ∈ Finset.univ.filter (fun w : Fin (n + 1) → E ↦ w (Fin.last n) = d),
        prefixCyl n (fun k ↦ .inr (w k)) := by
  ext x
  simp only [staysInEUpTo, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, prefixCyl]
  constructor
  · rintro ⟨hx, hxn⟩
    choose w hw using fun k : Fin (n + 1) ↦ hx k.1 (Nat.lt_succ_iff.mp k.2)
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩, hw⟩
    have hlast := hw (Fin.last n)
    simp only [Fin.val_last, hxn, Sum.inr.injEq] at hlast
    exact hlast.symm
  · rintro ⟨w, hmem, hw⟩
    have hd : w (Fin.last n) = d := (Finset.mem_filter.mp hmem).2
    refine ⟨fun k hk ↦ ⟨w ⟨k, Nat.lt_succ_of_le hk⟩, hw ⟨k, Nat.lt_succ_of_le hk⟩⟩, ?_⟩
    have hlast := hw (Fin.last n)
    simpa [hd] using hlast

/-- Quasi-stationarity of $\widehat{\pi}_{\mathcal{E}}$ at time $n$ (Section 4.1):
$\mathbb{P}_{\widehat{\pi}_{\mathcal{E}}}(X_n = d, \tau_I > n) =
\pi(\mathcal{E})^n \widehat{\pi}_{\mathcal{E}}(d)$. -/
theorem prob_staysInEUpTo_at_eq [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P) {pi : I ⊕ E → ℝ}
    (hpi : IsProbDist pi) (hH2 : SatisfiesH2 P pi) (n : ℕ) (d : E) :
    (chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))).real
        (staysInEUpTo n ∩ {x | x n = .inr d}) =
      (piMassE pi) ^ n * piHatE pi d := by
  have hinj : Function.Injective (fun (w : Fin (n + 1) → E) (k : Fin (n + 1)) ↦
      (Sum.inr (w k) : I ⊕ E)) := by
    intro w₁ w₂ h
    funext k
    exact Sum.inr.inj (congrFun h k)
  let s_d : Finset (Fin (n + 1) → E) :=
    Finset.univ.filter (fun w : Fin (n + 1) → E ↦ w (Fin.last n) = d)
  have hset : staysInEUpTo (I := I) n ∩ {x | x n = .inr d} =
      ⋃ w ∈ s_d, prefixCyl n (fun k ↦ .inr (w k)) :=
    staysInEUpTo_at_eq_biUnion n d
  rw [hset, measureReal_biUnion_prefixCyl hP (piHatE_ext_nonneg hpi) s_d n _ hinj]
  simp only [Sum.elim_inr]
  exact (path_sum_eq_pow (blockEE P) n (piHatE pi) d).trans
    (piHatE_vecMul_blockEE_pow hH2 n d)

/-- Survival probability of $X^{(\mathcal{E})}$ (Section 4.1):
$\mathbb{P}_{\widehat{\pi}_{\mathcal{E}}}(\tau_I > n) = \pi(\mathcal{E})^n$. -/
theorem prob_staysInEUpTo_eq_pow [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P) {pi : I ⊕ E → ℝ}
    (hpi : IsPositiveDist pi) (hH2 : SatisfiesH2 P pi) (n : ℕ) :
    (chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))).real (staysInEUpTo n) =
      (piMassE pi) ^ n := by
  have hunion : staysInEUpTo (I := I) (E := E) n =
      ⋃ d ∈ (Finset.univ : Finset E), (staysInEUpTo n ∩ {x | x n = .inr d}) := by
    ext x
    simp only [staysInEUpTo, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ,
      Set.mem_inter_iff, exists_prop, true_and]
    constructor
    · intro hx
      obtain ⟨d, hd⟩ := hx n (le_refl n)
      exact ⟨d, hx, hd⟩
    · rintro ⟨d, hx, _⟩
      exact hx
  have hdisj : ((Finset.univ : Finset E) : Set E).PairwiseDisjoint fun d ↦
      staysInEUpTo (I := I) n ∩ {x | x n = .inr d} := by
    intro d₁ _ d₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    have h1 : x n = Sum.inr d₁ := hx₁.2
    have h2 : x n = Sum.inr d₂ := hx₂.2
    rw [h2] at h1
    exact hne (Sum.inr.inj h1.symm)
  have hmeas : ∀ d : E, MeasurableSet (staysInEUpTo (I := I) n ∩ {x | x n = .inr d}) := by
    intro d
    rw [staysInEUpTo_at_eq_biUnion]
    exact Finset.measurableSet_biUnion _ fun w _ ↦ measurableSet_prefixCyl n _
  rw [hunion, measureReal_biUnion_finset hdisj (fun d _ ↦ hmeas d)]
  simp_rw [prob_staysInEUpTo_at_eq hP hpi.isProbDist hH2 n]
  rw [← Finset.mul_sum, (piHatE_isPositiveDist hpi.1).2, mul_one]

private theorem measurableSet_staysInEUpTo [Finite E]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] (n : ℕ) :
    MeasurableSet (staysInEUpTo (I := I) (E := E) n) := by
  have hs : staysInEUpTo (I := I) (E := E) n =
      ⋂ k ∈ Finset.range (n + 1), ⋃ d : E, {x | x k = .inr d} := by
    ext x; simp [staysInEUpTo]
  rw [hs]
  refine Finset.measurableSet_biInter _ fun k _ ↦ MeasurableSet.iUnion fun d ↦ ?_
  exact (measurableSet_singleton (Sum.inr d : I ⊕ E)).preimage (measurable_pi_apply k)

/-- Quasi-stationary conditional distribution of $X_n$ given $\{\tau_I > n\}$ in ratio form
(Section 4.1):
$\mathbb{P}_{\widehat{\pi}_{\mathcal{E}}}(X_n = d, \tau_I > n) /
\mathbb{P}_{\widehat{\pi}_{\mathcal{E}}}(\tau_I > n) = \widehat{\pi}_{\mathcal{E}}(d)$. -/
theorem cond_staysInEUpTo_prob_eq [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P) {pi : I ⊕ E → ℝ}
    (hpi : IsPositiveDist pi) (hH2 : SatisfiesH2 P pi) (n : ℕ) (d : E) :
    (chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))).real
          (staysInEUpTo n ∩ {x | x n = .inr d}) /
        (chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))).real
          (staysInEUpTo n) =
      piHatE pi d := by
  rw [prob_staysInEUpTo_at_eq hP hpi.isProbDist hH2 n d, prob_staysInEUpTo_eq_pow hP hpi hH2 n]
  exact mul_div_cancel_left₀ _ (pow_ne_zero n (piMassE_pos hpi.1).ne')

/-- Quasi-stationary conditional distribution of $X_n$ given $\{\tau_I > n\}$ (Section 4.1):
$\mathbb{P}_{\widehat{\pi}_{\mathcal{E}}}(X_n = d \mid \tau_I > n) =
\widehat{\pi}_{\mathcal{E}}(d)$. -/
theorem cond_staysInEUpTo_eq [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P) {pi : I ⊕ E → ℝ}
    (hpi : IsPositiveDist pi) (hH2 : SatisfiesH2 P pi) (n : ℕ) (d : E) :
    ((chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi)))[{x | x n = .inr d} |
        staysInEUpTo n]).toReal =
      piHatE pi d := by
  rw [cond_apply (measurableSet_staysInEUpTo n), ENNReal.toReal_mul, ENNReal.toReal_inv]
  change ((chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))).real
      (staysInEUpTo n))⁻¹ *
    (chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))).real
      (staysInEUpTo n ∩ {x | x n = .inr d}) = piHatE pi d
  rw [← div_eq_inv_mul]
  exact cond_staysInEUpTo_prob_eq hP hpi hH2 n d

private theorem hitsIAtWith_succ_eq_biUnion [Fintype E] (m : ℕ) (i : I) :
    hitsIAtWith (E := E) (m + 1) i =
      ⋃ w ∈ (Finset.univ : Finset (Fin (m + 1) → E)),
        prefixCyl (m + 1) (snocState (fun r ↦ .inr (w r)) (.inl i)) := by
  ext x
  simp only [hitsIAtWith, Set.mem_ofPred_eq, Set.mem_iUnion, prefixCyl]
  constructor
  · rintro ⟨hx, hxi⟩
    choose w hw using fun k : Fin (m + 1) ↦ hx k.1 k.2
    refine ⟨w, Finset.mem_univ w, fun k ↦ ?_⟩
    refine Fin.lastCases ?_ (fun r ↦ ?_) k
    · simp only [snocState, Fin.snoc_last]; exact hxi
    · simp only [snocState, Fin.snoc_castSucc]; exact hw r
  · rintro ⟨w, _, hw⟩
    refine ⟨fun k hk ↦ ⟨w ⟨k, hk⟩, ?_⟩, ?_⟩
    · have h := hw (Fin.castSucc ⟨k, hk⟩)
      simp only [snocState, Fin.snoc_castSucc] at h
      exact h
    · have h := hw (Fin.last (m + 1))
      simp only [snocState, Fin.snoc_last] at h
      exact h

/-- Joint law of $(\tau_I, X_{\tau_I})$ starting from $\widehat{\pi}_{\mathcal{E}}$
(Section 4.1): for every $n \ge 1$ and $i \in I$,
$\mathbb{P}_{\widehat{\pi}_{\mathcal{E}}}(\tau_I = n, X_{\tau_I} = i) =
\widehat{\pi}_I(i) \cdot \pi(\mathcal{E})^{n - 1} \pi(I)$. -/
theorem prob_hitsIAtWith_eq_prod [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P) {pi : I ⊕ E → ℝ}
    (hpi : IsPositiveDist pi) (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi)
    {n : ℕ} (hn : 1 ≤ n) (i : I) :
    (chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))).real (hitsIAtWith n i) =
      piHatI pi i * ((piMassE pi) ^ (n - 1) * piMassI pi) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  have hinj : Function.Injective (fun w : Fin (m + 1) → E ↦
      snocState (fun r ↦ .inr (w r)) (.inl i)) := by
    intro w₁ w₂ h
    funext r
    have hr := congrFun h (Fin.castSucc r)
    simp only [snocState, Fin.snoc_castSucc, Sum.inr.injEq] at hr
    exact hr
  let u_all : Finset (Fin (m + 1) → E) := Finset.univ
  have hset : hitsIAtWith (E := E) (m + 1) i =
      ⋃ w ∈ u_all, prefixCyl (m + 1) (snocState (fun r ↦ .inr (w r)) (.inl i)) :=
    hitsIAtWith_succ_eq_biUnion m i
  rw [hset,
    measureReal_biUnion_prefixCyl hP (piHatE_ext_nonneg hpi.isProbDist) u_all (m + 1) _ hinj]
  have hterm : ∀ w : Fin (m + 1) → E,
      (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi)
          (snocState (fun r ↦ .inr (w r)) (.inl i) 0) *
        ∏ k : Fin (m + 1), P (snocState (fun r ↦ .inr (w r)) (.inl i) k.castSucc)
          (snocState (fun r ↦ .inr (w r)) (.inl i) k.succ)) =
      (piHatE pi (w 0) * ∏ r : Fin m, blockEE P (w r.castSucc) (w r.succ)) *
        pi (.inl i) := by
    intro w
    simp only [snocState, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      Fin.succ_last, blockEE_apply]
    have h0 : Fin.snoc (α := fun _ ↦ I ⊕ E) (fun r ↦ .inr (w r)) (.inl i) 0 = .inr (w 0) := by
      change Fin.snoc (α := fun _ ↦ I ⊕ E) (fun r ↦ .inr (w r)) (.inl i)
        (0 : Fin (m + 1)).castSucc = .inr (w 0)
      simp only [Fin.snoc_castSucc]
    have hstep : ∀ r : Fin m,
        Fin.snoc (α := fun _ ↦ I ⊕ E) (fun r ↦ .inr (w r)) (.inl i) r.castSucc.succ =
          .inr (w r.succ) := by
      intro r
      change Fin.snoc (α := fun _ ↦ I ⊕ E) (fun r ↦ .inr (w r)) (.inl i)
        r.succ.castSucc = .inr (w r.succ)
      simp only [Fin.snoc_castSucc]
    simp_rw [h0, hstep, Sum.elim_inr]
    rw [hH1]
    ring
  simp_rw [hterm]
  have hgroup : ∑ w ∈ u_all,
      (piHatE pi (w 0) * ∏ r : Fin m, blockEE P (w r.castSucc) (w r.succ)) * pi (.inl i) =
      (∑ d : E, ∑ w ∈ Finset.univ.filter (fun w : Fin (m + 1) → E ↦ w (Fin.last m) = d),
        piHatE pi (w 0) * ∏ r : Fin m, blockEE P (w r.castSucc) (w r.succ)) *
        pi (.inl i) := by
    simp_rw [u_all, Finset.sum_filter, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp
  rw [hgroup]
  simp_rw [path_sum_eq_pow (blockEE P) m (piHatE pi), piHatE_vecMul_blockEE_pow hH2 m]
  rw [← Finset.mul_sum, (piHatE_isPositiveDist hpi.1).2, mul_one, Nat.succ_sub_one]
  have hI_pos : 0 < piMassI pi := piMassI_pos hpi.1
  simp only [piHatI_apply]
  field_simp [hI_pos.ne']

/-- Geometric hitting time distribution $\tau_I \sim \mathrm{Geometric}(\pi(I))$ starting from
$\widehat{\pi}_{\mathcal{E}}$ (Section 4.1):
$\mathbb{P}_{\widehat{\pi}_{\mathcal{E}}}(\tau_I = n) = \pi(\mathcal{E})^{n - 1} \pi(I)$
for all $n \ge 1$. -/
theorem prob_hitsIAt_eq_geometric [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P) {pi : I ⊕ E → ℝ}
    (hpi : IsPositiveDist pi) (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi)
    {n : ℕ} (hn : 1 ≤ n) :
    (chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))).real (hitsIAt n) =
      (piMassE pi) ^ (n - 1) * piMassI pi := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  have hunion : hitsIAt (I := I) (E := E) (m + 1) =
      ⋃ i ∈ (Finset.univ : Finset I), hitsIAtWith (m + 1) i := by
    ext x
    simp only [hitsIAt, hitsIAtWith, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ,
      exists_prop, true_and]
    exact ⟨fun ⟨h1, i, h2⟩ ↦ ⟨i, h1, h2⟩, fun ⟨i, h1, h2⟩ ↦ ⟨h1, i, h2⟩⟩
  have hdisj : ((Finset.univ : Finset I) : Set I).PairwiseDisjoint fun i ↦
      hitsIAtWith (E := E) (m + 1) i := by
    intro i₁ _ i₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    have h1 : x (m + 1) = Sum.inl i₁ := hx₁.2
    have h2 : x (m + 1) = Sum.inl i₂ := hx₂.2
    rw [h2] at h1
    exact hne (Sum.inl.inj h1.symm)
  have hmeas : ∀ i : I, MeasurableSet (hitsIAtWith (E := E) (m + 1) i) := by
    intro i
    rw [hitsIAtWith_succ_eq_biUnion]
    exact Finset.measurableSet_biUnion _ fun w _ ↦ measurableSet_prefixCyl (m + 1) _
  rw [hunion, measureReal_biUnion_finset hdisj (fun i _ ↦ hmeas i)]
  simp_rw [prob_hitsIAtWith_eq_prod hP hpi hH1 hH2 hn]
  rw [← Finset.sum_mul, (piHatI_isPositiveDist hpi.1).2, one_mul]

/-- Equation (23): starting from $\widehat{\pi}_{\mathcal{E}}$, the exit
distribution from $\mathcal{E}$ into $I$ is $\widehat{\pi}_I$:
$\mathbb{P}_{\widehat{\pi}_{\mathcal{E}}}(X_{\tau_I} = i) = \widehat{\pi}_I(i)$. -/
theorem prob_eventuallyHitsIWith_eq_piHatI [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P) {pi : I ⊕ E → ℝ}
    (hpi : IsPositiveDist pi) (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi) (i : I) :
    (chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))).real
        (eventuallyHitsIWith i) =
      piHatI pi i := by
  have hunion : eventuallyHitsIWith (E := E) i = ⋃ m : ℕ, hitsIAtWith (m + 1) i := by
    ext x
    simp only [eventuallyHitsIWith, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨n, hn, hx⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
      exact ⟨m, hx⟩
    · rintro ⟨m, hx⟩
      exact ⟨m + 1, Nat.succ_pos m, hx⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun m : ℕ ↦ hitsIAtWith (E := E) (m + 1) i) := by
    intro m₁ m₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · obtain ⟨d, hd⟩ := hx₂.1 (m₁ + 1) (Nat.succ_lt_succ hlt)
      rw [hx₁.2] at hd
      cases hd
    · exact hne rfl
    · obtain ⟨d, hd⟩ := hx₁.1 (m₂ + 1) (Nat.succ_lt_succ hgt)
      rw [hx₂.2] at hd
      cases hd
  have hmeas : ∀ m : ℕ, MeasurableSet (hitsIAtWith (E := E) (m + 1) i) := by
    intro m
    rw [hitsIAtWith_succ_eq_biUnion]
    exact Finset.measurableSet_biUnion _ fun w _ ↦ measurableSet_prefixCyl (m + 1) _
  rw [hunion, measureReal_iUnion_nat_disjoint hdisj hmeas]
  simp_rw [fun m : ℕ ↦ prob_hitsIAtWith_eq_prod hP hpi hH1 hH2 (Nat.succ_pos m) i]
  simp only [Nat.succ_sub_one]
  have hE_nonneg : 0 ≤ piMassE pi := (piMassE_pos hpi.1).le
  have hE_lt : piMassE pi < 1 := piMassE_lt_one hpi
  have hI_pos : 0 < piMassI pi := piMassI_pos hpi.1
  have hmass : piMassI pi + piMassE pi = 1 := piMassI_add_piMassE_eq_one hpi.isProbDist
  have hgeom : ∑' m : ℕ, (piMassE pi) ^ m = (1 - piMassE pi)⁻¹ :=
    tsum_geometric_of_lt_one hE_nonneg hE_lt
  have htsum : ∑' m : ℕ, piHatI pi i * ((piMassE pi) ^ m * piMassI pi) =
      piHatI pi i * ((∑' m : ℕ, (piMassE pi) ^ m) * piMassI pi) := by
    rw [tsum_mul_left, tsum_mul_right]
  rw [htsum, hgeom]
  have hsub : 1 - piMassE pi = piMassI pi := by linarith
  rw [hsub, inv_mul_cancel₀ hI_pos.ne', mul_one]

/-- Factoring $\{\tau_I = n, X_{\tau_I} = i\}$ into $\{\tau_I = n\} \cap \{X_n = i\}$
(Section 4.1). -/
theorem hitsIAtWith_eq_hitsIAt_inter (n : ℕ) (i : I) :
    hitsIAtWith (E := E) n i = hitsIAt n ∩ {x | x n = .inl i} := by
  ext x
  simp only [hitsIAtWith, hitsIAt, Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, i, h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- For $n \ge 1$, $\{X_{\tau_I} = i\} \cap \{\tau_I = n\} = \{\tau_I = n, X_{\tau_I} = i\}$
(Section 4.1). -/
theorem eventuallyHitsIWith_inter_hitsIAt {n : ℕ} (hn : 1 ≤ n) (i : I) :
    eventuallyHitsIWith (E := E) i ∩ hitsIAt n = hitsIAtWith n i := by
  ext x
  simp only [eventuallyHitsIWith, hitsIAtWith, hitsIAt, Set.mem_inter_iff, Set.mem_iUnion,
    Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨⟨m, _, hm1, hm2⟩, hn1, _, hn2⟩
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · obtain ⟨d, hd⟩ := hn1 m hlt
      rw [hm2] at hd
      cases hd
    · exact ⟨hm1, hm2⟩
    · obtain ⟨d, hd⟩ := hm1 n hgt
      rw [hn2] at hd
      cases hd
  · intro hx
    exact ⟨⟨n, hn, hx⟩, hx.1, i, hx.2⟩

/-- Independence of $X_{\tau_I}$ and $\tau_I$ starting from $\widehat{\pi}_{\mathcal{E}}$
(Section 4.1): for every $n \ge 1$ and $i \in I$,
$\mathbb{P}_{\widehat{\pi}_{\mathcal{E}}}(X_{\tau_I} = i, \tau_I = n) =
\widehat{\pi}_I(i) \, \mathbb{P}_{\widehat{\pi}_{\mathcal{E}}}(\tau_I = n)$. -/
theorem prob_hitsIAtWith_eq_piHatI_mul_prob_hitsIAt [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace (I ⊕ E)]
    [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P) {pi : I ⊕ E → ℝ}
    (hpi : IsPositiveDist pi) (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi)
    {n : ℕ} (hn : 1 ≤ n) (i : I) :
    (chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))).real (hitsIAtWith n i) =
      piHatI pi i *
        (chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))).real (hitsIAt n) := by
  rw [prob_hitsIAtWith_eq_prod hP hpi hH1 hH2 hn i,
    prob_hitsIAt_eq_geometric hP hpi hH1 hH2 hn]

/-- Independence of $\{X_{\tau_I} = i\}$ and $\{\tau_I = n\}$ starting from
$\widehat{\pi}_{\mathcal{E}}$ (Section 4.1):
$\mathbb{P}_{\widehat{\pi}_{\mathcal{E}}}(X_{\tau_I} = i, \tau_I = n) =
\mathbb{P}_{\widehat{\pi}_{\mathcal{E}}}(X_{\tau_I} = i) \,
\mathbb{P}_{\widehat{\pi}_{\mathcal{E}}}(\tau_I = n)$. -/
theorem prob_eventuallyHitsIWith_inter_hitsIAt [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace (I ⊕ E)]
    [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P) {pi : I ⊕ E → ℝ}
    (hpi : IsPositiveDist pi) (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi)
    {n : ℕ} (hn : 1 ≤ n) (i : I) :
    (chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))).real
        (eventuallyHitsIWith i ∩ hitsIAt n) =
      (chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))).real
          (eventuallyHitsIWith i) *
        (chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))).real (hitsIAt n) := by
  rw [eventuallyHitsIWith_inter_hitsIAt hn i, prob_eventuallyHitsIWith_eq_piHatI hP hpi hH1 hH2 i]
  exact prob_hitsIAtWith_eq_piHatI_mul_prob_hitsIAt hP hpi hH1 hH2 hn i

/-- Memorylessness of $\tau_I$ given $(X_0, \dots, X_k)$ inside $\mathcal{E}$ (Section 4.1,
lines 1238–1240): since every row of $P_{\mathcal{E} \times \mathcal{E}}$ sums to
$\pi(\mathcal{E})$, for any labyrinth cylinder $w : \mathrm{Fin}(k + 1) \to \mathcal{E}$ and
$n \ge k$,
$\mathbb{P}_{\widehat{\pi}_{\mathcal{E}}}(X_0 = w_0, \dots, X_k = w_k, \tau_I > n) =
\mathbb{P}_{\widehat{\pi}_{\mathcal{E}}}(X_0 = w_0, \dots, X_k = w_k) \cdot
\pi(\mathcal{E})^{n - k}$. -/
theorem prob_labyrinth_cylinder_hittingI_gt [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P) {pi : I ⊕ E → ℝ}
    (hpi : IsProbDist pi) (hH1 : SatisfiesH1 P pi) {k n : ℕ} (hkn : k ≤ n)
    (w : Fin (k + 1) → E) :
    (chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))).real
        ({x | ∀ r : Fin (k + 1), x r.1 = .inr (w r)} ∩ staysInEUpTo n) =
      (chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))).real
          {x | ∀ r : Fin (k + 1), x r.1 = .inr (w r)} *
        (piMassE pi) ^ (n - k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
  rw [Nat.add_sub_cancel_left]
  have hmu := piHatE_ext_nonneg (I := I) hpi
  have hinj_e : ∀ (N : ℕ) (u : Fin (N + 1) → E),
      Function.Injective fun e : E ↦ snocState (I := I) (fun j ↦ .inr (u j)) (.inr e) := by
    intro N u e₁ e₂ h
    have hl := congrFun h (Fin.last (N + 1))
    simp only [snocState, Fin.snoc_last, Sum.inr.injEq] at hl
    exact hl
  have hstep_prefix : ∀ (N : ℕ) (u : Fin (N + 1) → E),
      (chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))).real
          (prefixCyl N (fun j ↦ .inr (u j)) ∩ staysInEUpTo (N + 1)) =
        (chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))).real
            (prefixCyl N (fun j ↦ .inr (u j))) *
          piMassE pi := by
    intro N u
    have hunion : (prefixCyl (I := I) N (fun j ↦ .inr (u j)) ∩ staysInEUpTo (N + 1)) =
        ⋃ e ∈ (Finset.univ : Finset E),
          prefixCyl (N + 1) (snocState (I := I) (fun j ↦ .inr (u j)) (.inr e)) := by
      ext x
      simp only [prefixCyl, staysInEUpTo, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨hu, hstay⟩
        obtain ⟨e, he⟩ := hstay (N + 1) (le_refl _)
        refine ⟨e, Finset.mem_univ e, fun r ↦ ?_⟩
        refine Fin.lastCases ?_ (fun j ↦ ?_) r
        · simp only [snocState, Fin.snoc_last]; exact he
        · simp only [snocState, Fin.snoc_castSucc]; exact hu j
      · rintro ⟨e, _, hr⟩
        refine ⟨fun j ↦ ?_, fun t ht ↦ ?_⟩
        · have h := hr (Fin.castSucc j)
          simp only [snocState, Fin.snoc_castSucc] at h
          exact h
        · rcases Nat.of_le_succ ht with hle | rfl
          · refine ⟨u ⟨t, Nat.lt_succ_of_le hle⟩, ?_⟩
            have hc := hr (Fin.castSucc ⟨t, Nat.lt_succ_of_le hle⟩)
            simp only [snocState, Fin.snoc_castSucc] at hc
            exact hc
          · refine ⟨e, ?_⟩
            have hl := hr (Fin.last (N + 1))
            simp only [snocState, Fin.snoc_last] at hl
            exact hl
    rw [hunion, measureReal_biUnion_prefixCyl hP hmu (Finset.univ : Finset E) (N + 1) _
      (hinj_e N u)]
    have hcyl : ∀ e : E,
        (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi)
            (snocState (fun j ↦ .inr (u j)) (.inr e) 0) *
          ∏ r : Fin (N + 1), P (snocState (fun j ↦ .inr (u j)) (.inr e) r.castSucc)
            (snocState (fun j ↦ .inr (u j)) (.inr e) r.succ)) =
        (chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))).real
            (prefixCyl N (fun j ↦ .inr (u j))) *
          blockEE P (u (Fin.last N)) e := by
      intro e
      rw [chainPathLaw_prefixCyl_real hP hmu N]
      simp only [snocState, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
        Fin.succ_last, blockEE_apply]
      have h0 : Fin.snoc (α := fun _ ↦ I ⊕ E) (fun j ↦ .inr (u j)) (.inr e) 0 = .inr (u 0) := by
        change Fin.snoc (α := fun _ ↦ I ⊕ E) (fun j ↦ .inr (u j)) (.inr e)
          (0 : Fin (N + 1)).castSucc = .inr (u 0)
        simp only [Fin.snoc_castSucc]
      have hstep : ∀ r : Fin N,
          Fin.snoc (α := fun _ ↦ I ⊕ E) (fun j ↦ .inr (u j)) (.inr e) r.castSucc.succ =
            .inr (u r.succ) := by
        intro r
        change Fin.snoc (α := fun _ ↦ I ⊕ E) (fun j ↦ .inr (u j)) (.inr e)
          r.succ.castSucc = .inr (u r.succ)
        simp only [Fin.snoc_castSucc]
      simp_rw [h0, hstep]
      ring
    simp_rw [hcyl, ← Finset.mul_sum, blockEE_rowSum_eq hP hpi hH1 (u (Fin.last N))]
  have hcyl_w : {x : ℕ → I ⊕ E | ∀ r : Fin (k + 1), x r.1 = .inr (w r)} =
      prefixCyl k (fun r ↦ .inr (w r)) := rfl
  rw [hcyl_w]
  induction m with
  | zero =>
    simp only [Nat.add_zero, pow_zero, mul_one]
    have heq : prefixCyl (I := I) k (fun r ↦ .inr (w r)) ∩ staysInEUpTo k =
        prefixCyl (I := I) k (fun r ↦ .inr (w r)) := by
      ext x
      simp only [prefixCyl, staysInEUpTo, Set.mem_inter_iff, Set.mem_ofPred_eq,
        and_iff_left_iff_imp]
      intro hx r hr
      exact ⟨w ⟨r, Nat.lt_succ_of_le hr⟩, hx ⟨r, Nat.lt_succ_of_le hr⟩⟩
    rw [heq]
  | succ m ih =>
    let emb : Fin (k + 1) → Fin (k + m + 1) := fun r ↦ ⟨r.1, by omega⟩
    let S_ext : Finset (Fin (k + m + 1) → E) :=
      Finset.univ.filter fun u ↦ ∀ r : Fin (k + 1), u (emb r) = w r
    have hinj_u : Function.Injective fun (u : Fin (k + m + 1) → E) (j : Fin (k + m + 1)) ↦
        (Sum.inr (u j) : I ⊕ E) := by
      intro u₁ u₂ h
      funext j
      exact Sum.inr.inj (congrFun h j)
    have hdecomp_u : prefixCyl (I := I) k (fun r ↦ .inr (w r)) ∩ staysInEUpTo (k + m) =
        ⋃ u ∈ S_ext, prefixCyl (I := I) (k + m) (fun j ↦ .inr (u j)) := by
      ext x
      simp only [prefixCyl, staysInEUpTo, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨hw, hstay⟩
        choose u hu using fun j : Fin (k + m + 1) ↦ hstay j.1 (Nat.lt_succ_iff.mp j.2)
        refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, fun r ↦ ?_⟩, hu⟩
        have h1 := hu (emb r)
        rw [hw r] at h1
        exact Sum.inr.inj h1.symm
      · rintro ⟨u, hmem, hu⟩
        have hwu := (Finset.mem_filter.mp hmem).2
        refine ⟨fun r ↦ ?_, fun t ht ↦ ⟨u ⟨t, Nat.lt_succ_of_le ht⟩, hu ⟨t, Nat.lt_succ_of_le ht⟩⟩⟩
        rw [← hwu r]
        exact hu (emb r)
    have hnext : prefixCyl (I := I) k (fun r ↦ .inr (w r)) ∩ staysInEUpTo (k + (m + 1)) =
        ⋃ u ∈ S_ext,
          (prefixCyl (I := I) (k + m) (fun j ↦ .inr (u j)) ∩ staysInEUpTo (k + m + 1)) := by
      ext x
      simp only [prefixCyl, staysInEUpTo, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨hw, hstay⟩
        choose u hu using fun j : Fin (k + m + 1) ↦
          hstay j.1 (Nat.le_succ_of_le (Nat.lt_succ_iff.mp j.2))
        refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, fun r ↦ ?_⟩, hu, hstay⟩
        have h1 := hu (emb r)
        rw [hw r] at h1
        exact Sum.inr.inj h1.symm
      · rintro ⟨u, hmem, hu, hstay⟩
        have hwu := (Finset.mem_filter.mp hmem).2
        refine ⟨fun r ↦ ?_, hstay⟩
        rw [← hwu r]
        exact hu (emb r)
    have hdisj_u : (S_ext : Set (Fin (k + m + 1) → E)).PairwiseDisjoint fun u ↦
        prefixCyl (I := I) (k + m) (fun j ↦ .inr (u j)) ∩ staysInEUpTo (k + m + 1) := by
      intro u₁ _ u₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx₁ hx₂
      apply hne
      funext j
      have h1 := hx₁.1 j
      rw [hx₂.1 j] at h1
      exact Sum.inr.inj h1.symm
    have hmeas_u : ∀ u : Fin (k + m + 1) → E,
        MeasurableSet
          (prefixCyl (I := I) (k + m) (fun j ↦ .inr (u j)) ∩ staysInEUpTo (k + m + 1)) :=
      fun u ↦ (measurableSet_prefixCyl (I := I) (k + m) _).inter
        (measurableSet_staysInEUpTo (k + m + 1))
    rw [hnext, measureReal_biUnion_finset hdisj_u (fun u _ ↦ hmeas_u u)]
    simp_rw [hstep_prefix (k + m), ← Finset.sum_mul, chainPathLaw_prefixCyl_real hP hmu (k + m)]
    rw [← measureReal_biUnion_prefixCyl hP hmu S_ext (k + m)
        (fun (u : Fin (k + m + 1) → E) (j : Fin (k + m + 1)) ↦ (Sum.inr (u j) : I ⊕ E)) hinj_u,
      ← hdecomp_u, ih (Nat.le_add_right k m), pow_succ]
    ring

/-- Every labyrinth cylinder $\{X_0 = w_0, \dots, X_k = w_k\}$ with $w : \mathrm{Fin}(k+1) \to
\mathcal{E}$ is contained in $\{\tau_I > k\}$ (Section 4.1). -/
theorem labyrinth_cylinder_inter_staysInEUpTo (k : ℕ) (w : Fin (k + 1) → E) :
    ({x : ℕ → I ⊕ E | ∀ r : Fin (k + 1), x r.1 = .inr (w r)} ∩ staysInEUpTo k) =
      {x : ℕ → I ⊕ E | ∀ r : Fin (k + 1), x r.1 = .inr (w r)} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, staysInEUpTo, and_iff_left_iff_imp]
  intro hx t ht
  exact ⟨w ⟨t, Nat.lt_succ_of_le ht⟩, hx ⟨t, Nat.lt_succ_of_le ht⟩⟩

/-- Conditional independence of $(X_0, \dots, X_k, \tau_I > k)$ and $\{\tau_I > n\}$ given
$\{\tau_I > k\}$ under $\mathbb{P}_{\widehat{\pi}_{\mathcal{E}}}$ for $k \le n$ (Section 4.1). -/
theorem prob_labyrinth_cylinder_stays_hittingI_gt [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace (I ⊕ E)]
    [MeasurableSingletonClass (I ⊕ E)] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P) {pi : I ⊕ E → ℝ}
    (hpi : IsPositiveDist pi) (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi)
    {k n : ℕ} (hkn : k ≤ n) (w : Fin (k + 1) → E) :
    (chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))).real
          ({x | ∀ r : Fin (k + 1), x r.1 = .inr (w r)} ∩ staysInEUpTo k ∩ staysInEUpTo n) *
        (chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))).real (staysInEUpTo k) =
      (chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))).real
          ({x | ∀ r : Fin (k + 1), x r.1 = .inr (w r)} ∩ staysInEUpTo k) *
        (chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))).real (staysInEUpTo n) := by
  rw [labyrinth_cylinder_inter_staysInEUpTo k w,
    prob_labyrinth_cylinder_hittingI_gt hP hpi.isProbDist hH1 hkn w,
    prob_staysInEUpTo_eq_pow hP hpi hH2 k, prob_staysInEUpTo_eq_pow hP hpi hH2 n,
    mul_assoc, ← pow_add, Nat.sub_add_cancel hkn]

/-- Conditional independence of $(X_0, \dots, X_k, \tau_I > k)$ and $\{\tau_I > n\}$ given
$\{\tau_I > k\}$ in `ProbabilityTheory.cond` form (Section 4.1). -/
theorem cond_labyrinth_cylinder_stays_hittingI_gt [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace (I ⊕ E)]
    [MeasurableSingletonClass (I ⊕ E)] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P) {pi : I ⊕ E → ℝ}
    (hpi : IsPositiveDist pi) (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi)
    {k n : ℕ} (hkn : k ≤ n) (w : Fin (k + 1) → E) :
    ((chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi)))[
        {x | ∀ r : Fin (k + 1), x r.1 = .inr (w r)} ∩ staysInEUpTo n |
        staysInEUpTo k]).toReal =
      ((chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi)))[
          {x | ∀ r : Fin (k + 1), x r.1 = .inr (w r)} | staysInEUpTo k]).toReal *
        ((chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi)))[
          staysInEUpTo n | staysInEUpTo k]).toReal := by
  let μ := chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))
  have hk_ne : μ.real (staysInEUpTo k) ≠ 0 := by
    rw [prob_staysInEUpTo_eq_pow hP hpi hH2 k]
    exact pow_ne_zero k (piMassE_pos hpi.1).ne'
  have hsub : staysInEUpTo (I := I) (E := E) k ∩ staysInEUpTo n = staysInEUpTo n :=
    Set.inter_eq_right.mpr fun x hx t ht ↦ hx t (ht.trans hkn)
  have hinter : staysInEUpTo (I := I) (E := E) k ∩
      ({x | ∀ r : Fin (k + 1), x r.1 = .inr (w r)} ∩ staysInEUpTo n) =
      {x | ∀ r : Fin (k + 1), x r.1 = .inr (w r)} ∩ staysInEUpTo k ∩ staysInEUpTo n := by
    rw [Set.inter_left_comm, Set.inter_assoc]
  simp only [cond_apply (measurableSet_staysInEUpTo k), ENNReal.toReal_mul, ENNReal.toReal_inv]
  change (μ.real (staysInEUpTo k))⁻¹ *
      μ.real (staysInEUpTo k ∩ ({x | ∀ r : Fin (k + 1), x r.1 = .inr (w r)} ∩ staysInEUpTo n)) =
    ((μ.real (staysInEUpTo k))⁻¹ *
        μ.real (staysInEUpTo k ∩ {x | ∀ r : Fin (k + 1), x r.1 = .inr (w r)})) *
      ((μ.real (staysInEUpTo k))⁻¹ * μ.real (staysInEUpTo k ∩ staysInEUpTo n))
  rw [hinter, Set.inter_comm (staysInEUpTo k), hsub]
  have hrel := prob_labyrinth_cylinder_stays_hittingI_gt hP hpi hH1 hH2 hkn w
  field_simp [hk_ne]
  rw [mul_comm (μ.real (staysInEUpTo k))]
  exact hrel

/-- Conditional survival probability $\mathbb{P}_{\widehat{\pi}_{\mathcal{E}}}(\tau_I > n \mid
X_0 = w_0, \dots, X_k = w_k, \tau_I > k) = \pi(\mathcal{E})^{n - k}$ in ratio form
(Section 4.1). -/
theorem cond_staysInEUpTo_given_labyrinth_cylinder_prob_eq [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace (I ⊕ E)]
    [MeasurableSingletonClass (I ⊕ E)]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P) {pi : I ⊕ E → ℝ}
    (hpi : IsProbDist pi) (hH1 : SatisfiesH1 P pi) {k n : ℕ} (hkn : k ≤ n)
    (w : Fin (k + 1) → E)
    (hw : (chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))).real
      {x | ∀ r : Fin (k + 1), x r.1 = .inr (w r)} ≠ 0) :
    (chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))).real
          ({x | ∀ r : Fin (k + 1), x r.1 = .inr (w r)} ∩ staysInEUpTo n) /
        (chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))).real
          {x | ∀ r : Fin (k + 1), x r.1 = .inr (w r)} =
      (piMassE pi) ^ (n - k) := by
  rw [prob_labyrinth_cylinder_hittingI_gt hP hpi hH1 hkn w]
  exact mul_div_cancel_left₀ _ hw

/-- Conditional survival probability $\mathbb{P}_{\widehat{\pi}_{\mathcal{E}}}(\tau_I > n \mid
X_0 = w_0, \dots, X_k = w_k, \tau_I > k) = \pi(\mathcal{E})^{n - k}$ (Section 4.1). -/
theorem cond_staysInEUpTo_given_labyrinth_cylinder [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace (I ⊕ E)]
    [MeasurableSingletonClass (I ⊕ E)]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P) {pi : I ⊕ E → ℝ}
    (hpi : IsProbDist pi) (hH1 : SatisfiesH1 P pi) {k n : ℕ} (hkn : k ≤ n)
    (w : Fin (k + 1) → E)
    (hw : 0 < (chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))).real
      {x | ∀ r : Fin (k + 1), x r.1 = .inr (w r)}) :
    ((chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi)))[staysInEUpTo n |
        {x | ∀ r : Fin (k + 1), x r.1 = .inr (w r)} ∩ staysInEUpTo k]).toReal =
      (piMassE pi) ^ (n - k) := by
  have hmeas : MeasurableSet
      ({x : ℕ → I ⊕ E | ∀ r : Fin (k + 1), x r.1 = .inr (w r)} ∩ staysInEUpTo k) := by
    rw [labyrinth_cylinder_inter_staysInEUpTo]
    exact measurableSet_prefixCyl k (fun r ↦ .inr (w r))
  rw [cond_apply hmeas, ENNReal.toReal_mul, ENNReal.toReal_inv,
    labyrinth_cylinder_inter_staysInEUpTo]
  change ((chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))).real
      {x | ∀ r : Fin (k + 1), x r.1 = .inr (w r)})⁻¹ *
    (chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))).real
      ({x | ∀ r : Fin (k + 1), x r.1 = .inr (w r)} ∩ staysInEUpTo n) = (piMassE pi) ^ (n - k)
  rw [← div_eq_inv_mul]
  exact cond_staysInEUpTo_given_labyrinth_cylinder_prob_eq hP hpi hH1 hkn w hw.ne'

end LabyrinthQuasiStationarity

end Papers.arxiv_2402_14019
