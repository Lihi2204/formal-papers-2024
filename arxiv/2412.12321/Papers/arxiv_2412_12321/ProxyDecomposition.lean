module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chamsi Hssaine, Huseyin Topaloglu, Garrett
   van Ryzin, "Online Allocation of Throughput-Constrained Resources Using Proxy Assignments",
   arXiv:2412.12321, https://arxiv.org/abs/2412.12321. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_12321.Model
public import TauCeti.Probability.Distributions.Multinomial.Sampling
public import TauCeti.Probability.Distributions.Multinomial.Moments
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Proxy Assignment Algorithm, Feedback Dependencies, and Regret Decomposition

Formalizes Algorithm 2 (`alg:multi-stages`), proxy online/offline benchmarks, Proposition 3,
Lemmas 1–3, and multinomial variance/Jensen bounds under standard Lean axioms
(`parts/main-result.tex`, `parts/{proxy-to-actual-tikz,actual-to-proxy-tikz}.tex`). Errata: None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2412_12321

/-! ### Epoch indexing -/

private lemma div_pos_of_fin {K T : ℕ} (hdiv : K ∣ T) (t : Fin T) : 0 < T / K := by
  have hKM := Nat.mul_div_cancel' hdiv; have := t.2
  exact Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hKM; omega

/-- Epoch index `k : Fin K` containing period `t : Fin T` when `K ∣ T`. -/
def epochOfPeriod (K T : ℕ) (hdiv : K ∣ T) (t : Fin T) : Fin K :=
  ⟨t.1 / (T / K), (Nat.div_lt_iff_lt_mul (div_pos_of_fin hdiv t)).mpr
    (t.2.trans_eq (Nat.mul_div_cancel' hdiv).symm)⟩

/-- Value formula for `epochOfPeriod`. -/
lemma epochOfPeriod_val (K T : ℕ) (hdiv : K ∣ T) (t : Fin T) :
    (epochOfPeriod K T hdiv t).1 = t.1 / (T / K) := by rfl

/-- Characterization of `epochOfPeriod K T hdiv t = k`. -/
lemma epochOfPeriod_eq_iff {K T : ℕ} (hdiv : K ∣ T) (t : Fin T) (k : Fin K) :
    epochOfPeriod K T hdiv t = k ↔ k.1 * (T / K) ≤ t.1 ∧ t.1 < (k.1 + 1) * (T / K) := by
  have hM := div_pos_of_fin hdiv t; rw [Fin.ext_iff, epochOfPeriod_val]
  exact ⟨fun h ↦ h ▸ ⟨Nat.div_mul_le_self _ _, (Nat.lt_div_mul_add hM).trans_eq (by ring)⟩,
    fun ⟨h1, h2⟩ ↦ Nat.le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hM).mpr h2))
      ((Nat.le_div_iff_mul_le hM).mpr h1)⟩

/-- Period `t` lies in the interval of `epochOfPeriod K T hdiv t`. -/
lemma mem_epoch_of_epochOfPeriod {K T : ℕ} (hdiv : K ∣ T) (t : Fin T) :
    (epochOfPeriod K T hdiv t).1 * (T / K) ≤ t.1 ∧
      t.1 < ((epochOfPeriod K T hdiv t).1 + 1) * (T / K) := (epochOfPeriod_eq_iff hdiv t _).mp rfl

/-! ### Coupled idealized consumption problem (`eq:many-stages-aux-problem`) -/

/-- Objective of the coupled idealized consumption problem from epoch `k` onward. -/
noncomputable def auxIdealObj {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (k : Fin K) (z : Fin m → ℕ) (μ a : Fin K → Fin m → ℝ) : ℝ :=
  (∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k ≤ k'), (k'.1 + 1 : ℝ) * ∑ i : Fin m,
      I.devCost k' i ((z i : ℝ) / (((k'.1 + 1) * (T / K) : ℕ) : ℝ) +
        ∑ k'' ∈ Finset.Icc k k', a k'' i / (k'.1 + 1 : ℝ))) +
    ∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k ≤ k'), ∑ i : Fin m, μ k' i * a k' i

/-- Unfolding formula for `auxIdealObj`. -/
lemma auxIdealObj_def {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ) (k : Fin K)
    (z : Fin m → ℕ) (μ a : Fin K → Fin m → ℝ) :
    auxIdealObj I T k z μ a =
      (∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k ≤ k'), (k'.1 + 1 : ℝ) * ∑ i : Fin m,
          I.devCost k' i ((z i : ℝ) / (((k'.1 + 1) * (T / K) : ℕ) : ℝ) +
            ∑ k'' ∈ Finset.Icc k k', a k'' i / (k'.1 + 1 : ℝ))) +
        ∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k ≤ k'),
          ∑ i : Fin m, μ k' i * a k' i := by rfl

private lemma finset_Icc_fin_card {K : ℕ} (k k' : Fin K) :
    (Finset.Icc k k').card = k'.1 + 1 - k.1 := by
  have him : Finset.image Fin.val (Finset.Icc k k') = Finset.Icc k.1 k'.1 := by
    ext x; simp only [Finset.mem_image, Finset.mem_Icc]
    exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ hy, fun ⟨h1, h2⟩ ↦ ⟨⟨x, lt_of_le_of_lt h2 k'.2⟩, ⟨h1, h2⟩, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, him, Nat.card_Icc]

/-- Under `z i ≤ k.1 * (T / K)` and `a ∈ [0, 1]`, the deviation cost argument lies in `[0, 1]`. -/
lemma auxIdealObj_arg_mem_Icc {T K m : ℕ} {k k' : Fin K} (hkk' : k ≤ k')
    {z : Fin m → ℕ} (hz : ∀ i : Fin m, z i ≤ k.1 * (T / K))
    {a : Fin K → Fin m → ℝ} (ha : ∀ k'' i, a k'' i ∈ Set.Icc (0 : ℝ) 1) (i : Fin m) :
    (z i : ℝ) / (((k'.1 + 1) * (T / K) : ℕ) : ℝ) +
      ∑ k'' ∈ Finset.Icc k k', a k'' i / (k'.1 + 1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hkpos : (0 : ℝ) < (k'.1 + 1 : ℝ) := by positivity
  refine ⟨add_nonneg (by positivity)
    (Finset.sum_nonneg fun k'' _ ↦ div_nonneg (ha k'' i).1 hkpos.le), ?_⟩
  have h1 : (z i : ℝ) / (((k'.1 + 1) * (T / K) : ℕ) : ℝ) ≤ (k.1 : ℝ) / (k'.1 + 1 : ℝ) := by
    by_cases hM : T / K = 0
    · have hz0 : z i = 0 := by have := hz i; rw [hM, mul_zero] at this; omega
      simp only [hz0, hM, mul_zero, Nat.cast_zero, div_zero]; positivity
    · have hMpos : (0 : ℝ) < ((T / K : ℕ) : ℝ) := by positivity
      have hzi : (z i : ℝ) ≤ (k.1 : ℝ) * ((T / K : ℕ) : ℝ) := by exact_mod_cast hz i
      rw [show (((k'.1 + 1) * (T / K) : ℕ) : ℝ) = (k'.1 + 1 : ℝ) * ((T / K : ℕ) : ℝ) by
        push_cast; ring, div_le_div_iff₀ (mul_pos hkpos hMpos) hkpos]; nlinarith
  have h2 : ∑ k'' ∈ Finset.Icc k k', a k'' i / (k'.1 + 1 : ℝ) ≤
      ((k'.1 + 1 : ℝ) - (k.1 : ℝ)) / (k'.1 + 1 : ℝ) :=
    (Finset.sum_le_sum fun k'' _ ↦ div_le_div_of_nonneg_right (ha k'' i).2 hkpos.le).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, finset_Icc_fin_card,
        Nat.cast_sub (Nat.le_succ_of_le hkk')]; push_cast; ring)
  exact (add_le_add h1 h2).trans_eq (by rw [← add_div, add_sub_cancel, div_self hkpos.ne'])

/-- `auxIdealObj` is continuous on the `[0, 1]` box whenever `∀ i, z i ≤ k.1 * (T / K)`. -/
lemma continuous_auxIdealObj {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (k : Fin K) {z : Fin m → ℕ} (hz : ∀ i : Fin m, z i ≤ k.1 * (T / K))
    (μ : Fin K → Fin m → ℝ) :
    ContinuousOn (auxIdealObj I T k z μ) {a | ∀ k' i, a k' i ∈ Set.Icc (0 : ℝ) 1} := by
  rw [funext fun a ↦ auxIdealObj_def I T k z μ a]
  exact ContinuousOn.add (continuousOn_finsetSum _ fun k' hk' ↦ ContinuousOn.mul
    continuousOn_const (continuousOn_finsetSum _ fun i _ ↦
      (I.devCost_lipschitz k' i).continuousOn.comp (continuous_const.add (continuous_finsetSum _
        fun k'' _ ↦ ((continuous_apply i).comp (continuous_apply k'')).div_const _)).continuousOn
        fun a ha ↦ auxIdealObj_arg_mem_Icc (Finset.mem_filter.mp hk').2 hz ha i))
    (Continuous.continuousOn (continuous_finsetSum _ fun k' _ ↦ continuous_finsetSum _ fun i _ ↦
      continuous_const.mul ((continuous_apply i).comp (continuous_apply k'))))

/-- Existence of a minimizer for `auxIdealObj` on the compact `[0, 1]` box. -/
lemma exists_isMinOn_auxIdealObj {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (k : Fin K) {z : Fin m → ℕ} (hz : ∀ i : Fin m, z i ≤ k.1 * (T / K))
    (μ : Fin K → Fin m → ℝ) :
    ∃ a ∈ {b : Fin K → Fin m → ℝ | ∀ k' i, b k' i ∈ Set.Icc (0 : ℝ) 1},
      IsMinOn (auxIdealObj I T k z μ) {b | ∀ k' i, b k' i ∈ Set.Icc (0 : ℝ) 1} a := by
  have hB : {b : Fin K → Fin m → ℝ | ∀ k' i, b k' i ∈ Set.Icc (0 : ℝ) 1} =
      Set.pi Set.univ fun _ : Fin K ↦ Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1 := by
    ext b; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
  exact (hB ▸ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).exists_isMinOn
    ⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩ (continuous_auxIdealObj I T k hz μ)

/-! ### Algorithm 2 (`alg:multi-stages`): trajectories, causality, and feedback loops -/

/-- Trajectory produced by Algorithm 2 over `T` periods and `K` epochs. -/
structure ProxyDualTraj (T K m : ℕ) where
  /-- Proxy assignment decisions `xtilde t k' i`. -/
  xtilde : Fin T → Fin K → Fin m → ℕ
  /-- Primal assignment decisions `x t i`. -/
  x : Fin T → Fin m → ℕ
  /-- Idealized average consumption variables `a t k' i`. -/
  a : Fin T → Fin K → Fin m → ℝ
  /-- Dual shadow prices `μ t k' i`. -/
  μ : Fin T → Fin K → Fin m → ℝ

/-- Specification of Algorithm 2 (`alg:multi-stages`) on sample path `ω`. -/
structure IsProxyDualTraj {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ) (hdiv : K ∣ T)
    (η : ℝ) (μInit : Fin K → Fin m → ℝ) (ω : Fin T → Fin n)
    (xtilde : Fin T → Fin K → Fin m → ℕ) (x : Fin T → Fin m → ℕ)
    (a μ : Fin T → Fin K → Fin m → ℝ) : Prop where
  /-- Dual variables reset to `μInit` at each epoch start `t.1 = k.1 * (T / K)`. -/
  reset : ∀ t : Fin T, let k := epochOfPeriod K T hdiv t
    t.1 = k.1 * (T / K) → ∀ k' : Fin K, k ≤ k' → μ t k' = μInit k'
  /-- Proxy assignments minimize dual-adjusted assignment cost for all `k' ≥ k`. -/
  proxy_min : ∀ t : Fin T, ∀ k' : Fin K, epochOfPeriod K T hdiv t ≤ k' →
    IsFeasibleAssign I.allowed (ω t) (xtilde t k') ∧
    IsMinOn (fun y : Fin m → ℕ ↦ ∑ i : Fin m, (y i : ℝ) * (I.cost (ω t) i - μ t k' i))
      {y | IsFeasibleAssign I.allowed (ω t) y} (xtilde t k')
  /-- Primal assignment equals the current-epoch proxy assignment. -/
  primal_eq : ∀ t : Fin T, x t = xtilde t (epochOfPeriod K T hdiv t)
  /-- Idealized consumptions minimize `auxIdealObj` over `[0, 1]`. -/
  aux_min : ∀ t : Fin T, let k := epochOfPeriod K T hdiv t
    (∀ k' i, a t k' i ∈ Set.Icc (0 : ℝ) 1) ∧
    IsMinOn (auxIdealObj I T k (fun i ↦ resPeriodCount x 0 (k.1 * (T / K)) i) (μ t))
      {b : Fin K → Fin m → ℝ | ∀ k' i, b k' i ∈ Set.Icc (0 : ℝ) 1} (a t)
  /-- Within an epoch, dual variables update by OGD (`eq:ogd-step`). -/
  ogd_step : ∀ t : Fin T, let k := epochOfPeriod K T hdiv t
    ∀ hlt : t.1 + 1 < (k.1 + 1) * (T / K), ∀ k' : Fin K, k ≤ k' → ∀ i : Fin m,
      μ ⟨t.1 + 1, lt_of_lt_of_le hlt
        ((Nat.mul_le_mul_right _ k.2).trans_eq (Nat.mul_div_cancel' hdiv))⟩ k' i =
        μ t k' i + η * (a t k' i - (xtilde t k' i : ℝ))

/-- Deterministic primal/proxy assignment step `f₁` (`eq:proxy-step`). -/
noncomputable def proxyAssignChoice {K n m : ℕ} (I : AllocationInstance K n m)
    (j : Fin n) (ν : Fin m → ℝ) : Fin m → ℕ :=
  Classical.choose (exists_isMinOn_feasibleAssign I.allowed j
    (fun y : Fin m → ℕ ↦ ∑ i : Fin m, (y i : ℝ) * (I.cost j i - ν i)))

/-- `proxyAssignChoice` is feasible and minimizes the dual-adjusted assignment cost. -/
lemma proxyAssignChoice_spec {K n m : ℕ} (I : AllocationInstance K n m)
    (j : Fin n) (ν : Fin m → ℝ) :
    IsFeasibleAssign I.allowed j (proxyAssignChoice I j ν) ∧
      IsMinOn (fun y : Fin m → ℕ ↦ ∑ i : Fin m, (y i : ℝ) * (I.cost j i - ν i))
        {y | IsFeasibleAssign I.allowed j y} (proxyAssignChoice I j ν) :=
  Classical.choose_spec (exists_isMinOn_feasibleAssign I.allowed j _)

/-- Deterministic idealized consumption step `f₃` (`eq:many-stages-aux-problem`). -/
noncomputable def auxIdealChoice {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (k : Fin K) (z : Fin m → ℕ) (μ : Fin K → Fin m → ℝ) : Fin K → Fin m → ℝ :=
  if h : ∀ i : Fin m, z i ≤ k.1 * (T / K) then
    Classical.choose (exists_isMinOn_auxIdealObj I T k (z := z) h μ) else 0

/-- `auxIdealChoice` lies in `[0, 1]` and minimizes `auxIdealObj` when `z i ≤ k.1 * (T / K)`. -/
lemma auxIdealChoice_spec {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (k : Fin K) {z : Fin m → ℕ} (hz : ∀ i : Fin m, z i ≤ k.1 * (T / K))
    (μ : Fin K → Fin m → ℝ) :
    (∀ k' i, auxIdealChoice I T k z μ k' i ∈ Set.Icc (0 : ℝ) 1) ∧
      IsMinOn (auxIdealObj I T k z μ) {b | ∀ k' i, b k' i ∈ Set.Icc (0 : ℝ) 1}
        (auxIdealChoice I T k z μ) := by
  have heq : auxIdealChoice I T k z μ =
      Classical.choose (exists_isMinOn_auxIdealObj I T k (z := z) hz μ) := by
    rw [auxIdealChoice]; split_ifs; rfl
  rw [heq]; exact Classical.choose_spec (exists_isMinOn_auxIdealObj I T k (z := z) hz μ)

/-- Deterministic OGD dual update step `f₂` (`eq:ogd-step`). -/
def ogdUpdateStep {m : ℕ} (η : ℝ) (ν b : Fin m → ℝ) (y : Fin m → ℕ) : Fin m → ℝ :=
  fun i ↦ ν i + η * (b i - (y i : ℝ))

/-- Unfolding formula for `ogdUpdateStep`. -/
lemma ogdUpdateStep_apply {m : ℕ} (η : ℝ) (ν b : Fin m → ℝ) (y : Fin m → ℕ) (i : Fin m) :
    ogdUpdateStep η ν b y i = ν i + η * (b i - (y i : ℝ)) := by rfl

private structure CanonicalPt (K m : ℕ) where
  xtilde : Fin K → Fin m → ℕ
  x : Fin m → ℕ
  a : Fin K → Fin m → ℝ
  μ : Fin K → Fin m → ℝ

private noncomputable def canonicalStep {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (hdiv : K ∣ T) (η : ℝ) (μInit : Fin K → Fin m → ℝ) (t : ℕ) (ht : t < T) (j : Fin n)
    (prev : (s : ℕ) → s < t → CanonicalPt K m) : CanonicalPt K m :=
  let k := epochOfPeriod K T hdiv ⟨t, ht⟩
  let μ_t : Fin K → Fin m → ℝ := fun k' ↦
    if t = k.1 * (T / K) then μInit k'
    else if h0 : 0 < t then let p := prev (t - 1) (Nat.sub_lt h0 Nat.one_pos)
      ogdUpdateStep η (p.μ k') (p.a k') (p.xtilde k') else μInit k'
  let xt : Fin K → Fin m → ℕ := fun k' ↦ proxyAssignChoice I j (μ_t k')
  ⟨xt, xt k, auxIdealChoice I T k (fun i ↦ ∑ s : Fin (k.1 * (T / K)),
    (prev s.1 (lt_of_lt_of_le s.2 (mem_epoch_of_epochOfPeriod hdiv ⟨t, ht⟩).1)).x i) μ_t, μ_t⟩

private noncomputable def canonicalPrefix {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (hdiv : K ∣ T) (η : ℝ) (μInit : Fin K → Fin m → ℝ) (ω : Fin T → Fin n) :
    (t s : ℕ) → s < t → CanonicalPt K m
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | t + 1, s, _ => if hst : s < t then canonicalPrefix I T hdiv η μInit ω t s hst
    else if ht : t < T then
      canonicalStep I T hdiv η μInit t ht (ω ⟨t, ht⟩) (canonicalPrefix I T hdiv η μInit ω t)
    else ⟨0, 0, 0, 0⟩

/-- Explicit deterministic causal trajectory implementing Algorithm 2. -/
noncomputable def canonicalProxyDualTraj {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (hdiv : K ∣ T) (η : ℝ) (μInit : Fin K → Fin m → ℝ) (ω : Fin T → Fin n) :
    ProxyDualTraj T K m where
  xtilde t := (canonicalPrefix I T hdiv η μInit ω (t.1 + 1) t.1 (Nat.lt_succ_self t.1)).xtilde
  x t := (canonicalPrefix I T hdiv η μInit ω (t.1 + 1) t.1 (Nat.lt_succ_self t.1)).x
  a t := (canonicalPrefix I T hdiv η μInit ω (t.1 + 1) t.1 (Nat.lt_succ_self t.1)).a
  μ t := (canonicalPrefix I T hdiv η μInit ω (t.1 + 1) t.1 (Nat.lt_succ_self t.1)).μ

private lemma canonicalPrefix_eq {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (hdiv : K ∣ T) (η : ℝ) (μInit : Fin K → Fin m → ℝ) (ω : Fin T → Fin n)
    {t₁ t₂ s : ℕ} (h1 : s < t₁) (h12 : t₁ ≤ t₂) :
    canonicalPrefix I T hdiv η μInit ω t₂ s (lt_of_lt_of_le h1 h12) =
      canonicalPrefix I T hdiv η μInit ω t₁ s h1 := by
  induction t₂ with
  | zero => omega
  | succ t ih =>
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · rfl
    · dsimp only [canonicalPrefix]
      simp only [show s < t from lt_of_lt_of_le h1 (Nat.le_of_lt_succ hlt), ↓reduceDIte]
      exact ih (Nat.le_of_lt_succ hlt)

private lemma canonicalPrefix_succ_eq {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (hdiv : K ∣ T) (η : ℝ) (μInit : Fin K → Fin m → ℝ) (ω : Fin T → Fin n)
    {t : ℕ} (ht : t < T) :
    canonicalPrefix I T hdiv η μInit ω (t + 1) t (Nat.lt_succ_self t) =
      canonicalStep I T hdiv η μInit t ht (ω ⟨t, ht⟩) (canonicalPrefix I T hdiv η μInit ω t) := by
  dsimp only [canonicalPrefix]; simp only [Nat.lt_irrefl, ↓reduceDIte, ht]

private lemma z_sum_eq_resPeriodCount {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (hdiv : K ∣ T) (η : ℝ) (μInit : Fin K → Fin m → ℝ) (ω : Fin T → Fin n)
    {t : ℕ} (k : Fin K) (hk : k.1 * (T / K) ≤ t) (i : Fin m) :
    (∑ s : Fin (k.1 * (T / K)),
        (canonicalPrefix I T hdiv η μInit ω t s.1 (lt_of_lt_of_le s.2 hk)).x i) =
      resPeriodCount (canonicalProxyDualTraj I T hdiv η μInit ω).x 0 (k.1 * (T / K)) i := by
  have hle : k.1 * (T / K) ≤ T :=
    (Nat.mul_le_mul_right _ (Nat.le_of_lt k.2)).trans_eq (Nat.mul_div_cancel' hdiv)
  rw [resPeriodCount_def]
  exact Finset.sum_bij (fun s _ ↦ ⟨s.1, lt_of_lt_of_le s.2 hle⟩) (fun s _ ↦ by simp [s.2])
    (fun _ _ _ _ h ↦ by simpa [Fin.ext_iff] using h)
    (fun r hr ↦ ⟨⟨r.1, (Finset.mem_filter.mp hr).2.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun s _ ↦ congrArg (fun p : CanonicalPt K m ↦ p.x i)
      (canonicalPrefix_eq I T hdiv η μInit ω (Nat.lt_succ_self s.1) (lt_of_lt_of_le s.2 hk)))

/-- `canonicalProxyDualTraj` satisfies `IsProxyDualTraj`. -/
theorem isProxyDualTraj_canonicalProxyDualTraj {K n m : ℕ} (I : AllocationInstance K n m)
    (T : ℕ) (hdiv : K ∣ T) (η : ℝ) (μInit : Fin K → Fin m → ℝ) (ω : Fin T → Fin n) :
    let traj := canonicalProxyDualTraj I T hdiv η μInit ω
    IsProxyDualTraj I T hdiv η μInit ω traj.xtilde traj.x traj.a traj.μ := by
  intro traj
  have hstep (s : Fin T) := canonicalPrefix_succ_eq I T hdiv η μInit ω s.2
  have hpx (t : Fin T) (k') : traj.xtilde t k' = proxyAssignChoice I (ω t) (traj.μ t k') := by
    dsimp only [traj, canonicalProxyDualTraj]; rw [hstep t]; rfl
  have hpr (t : Fin T) : traj.x t = traj.xtilde t (epochOfPeriod K T hdiv t) := by
    dsimp only [traj, canonicalProxyDualTraj]; rw [hstep t]; rfl
  refine ⟨fun t ht k' _ ↦ ?_,
    fun t k' _ ↦ by rw [hpx t k']; exact proxyAssignChoice_spec I _ _, hpr, fun t ↦ ?_, ?_⟩
  · dsimp only [traj, canonicalProxyDualTraj]; rw [hstep t]; dsimp only [canonicalStep]
    simp only [Fin.eta]; split_ifs; rfl
  · have hz : ∀ i, resPeriodCount traj.x 0 ((epochOfPeriod K T hdiv t).1 * (T / K)) i ≤
        (epochOfPeriod K T hdiv t).1 * (T / K) := fun i ↦ resPeriodCount_zero_le ω
      (fun r ↦ by rw [hpr r, hpx r]; exact (proxyAssignChoice_spec I _ _).1) _ i
    dsimp only [traj, canonicalProxyDualTraj]; rw [hstep t]; dsimp only [canonicalStep]
    simp only [Fin.eta, z_sum_eq_resPeriodCount I T hdiv η μInit ω _
      (mem_epoch_of_epochOfPeriod hdiv t).1]
    exact auxIdealChoice_spec I T _ hz _
  · intro t; dsimp only; intro hlt k' _ i
    let k := epochOfPeriod K T hdiv t
    let t1 : Fin T := ⟨t.1 + 1, lt_of_lt_of_le hlt
      ((Nat.mul_le_mul_right _ k.2).trans_eq (Nat.mul_div_cancel' hdiv))⟩
    have hm : k.1 * (T / K) ≤ t.1 ∧ t.1 < (k.1 + 1) * (T / K) := mem_epoch_of_epochOfPeriod hdiv t
    have hk1 : epochOfPeriod K T hdiv t1 = k :=
      (epochOfPeriod_eq_iff hdiv t1 k).mpr ⟨by change k.1 * (T / K) ≤ t.1 + 1; omega, hlt⟩
    dsimp only [traj, canonicalProxyDualTraj]; rw [hstep t1]; dsimp only [canonicalStep]
    simp only [Fin.eta]; split_ifs with h1 h0
    · exact absurd (hk1 ▸ h1 : t.1 + 1 = k.1 * (T / K)) (by omega)
    · rw [ogdUpdateStep_apply]; rfl
    · exact absurd (Nat.succ_pos t.1) h0

private lemma canonicalPrefix_prefix_lt {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (hdiv : K ∣ T) (η : ℝ) (μInit : Fin K → Fin m → ℝ) (ω₁ ω₂ : Fin T → Fin n) :
    ∀ t s : ℕ, ∀ hs : s < t, ∀ hsT : s < T, (∀ τ : Fin T, τ.1 < s → ω₁ τ = ω₂ τ) →
      (canonicalPrefix I T hdiv η μInit ω₁ t s hs).μ =
        (canonicalPrefix I T hdiv η μInit ω₂ t s hs).μ ∧
      (canonicalPrefix I T hdiv η μInit ω₁ t s hs).a =
        (canonicalPrefix I T hdiv η μInit ω₂ t s hs).a ∧
      (ω₁ ⟨s, hsT⟩ = ω₂ ⟨s, hsT⟩ → canonicalPrefix I T hdiv η μInit ω₁ t s hs =
        canonicalPrefix I T hdiv η μInit ω₂ t s hs) := by
  intro t; induction t with
  | zero => intro s hs; exact absurd hs (Nat.not_lt_zero _)
  | succ t ih =>
    intro s hs hsT hpref; by_cases hst : s < t
    · dsimp only [canonicalPrefix]; simp only [hst, ↓reduceDIte]; exact ih s hst hsT hpref
    · obtain rfl : s = t := by omega
      rw [canonicalPrefix_succ_eq _ _ _ _ _ _ hsT, canonicalPrefix_succ_eq _ _ _ _ _ _ hsT]
      have hprev : canonicalPrefix I T hdiv η μInit ω₁ s =
          canonicalPrefix I T hdiv η μInit ω₂ s := funext fun r ↦ funext fun hr ↦
        (ih r hr (hr.trans hsT) fun τ hτ ↦ hpref τ (hτ.trans hr)).2.2
          (hpref ⟨r, hr.trans hsT⟩ hr)
      rw [hprev]; exact ⟨rfl, rfl, fun hω ↦ by rw [hω]⟩

/-- Strict prefix causality: `μ t` and `a t` depend only on `ω τ` for `τ < t`. -/
theorem canonicalProxyDualTraj_mu_eq_of_lt {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (hdiv : K ∣ T) (η : ℝ) (μInit : Fin K → Fin m → ℝ) {ω₁ ω₂ : Fin T → Fin n} (t : Fin T)
    (hpref : ∀ τ : Fin T, τ.1 < t.1 → ω₁ τ = ω₂ τ) :
    (canonicalProxyDualTraj I T hdiv η μInit ω₁).μ t =
      (canonicalProxyDualTraj I T hdiv η μInit ω₂).μ t ∧
    (canonicalProxyDualTraj I T hdiv η μInit ω₁).a t =
      (canonicalProxyDualTraj I T hdiv η μInit ω₂).a t :=
  let h := canonicalPrefix_prefix_lt I T hdiv η μInit ω₁ ω₂ (t.1 + 1) t.1 (Nat.lt_succ_self _)
    t.2 hpref
  ⟨h.1, h.2.1⟩

/-- Prefix causality: `xtilde t`, `x t`, `a t`, and `μ t` depend only on `ω τ` for `τ ≤ t`. -/
theorem canonicalProxyDualTraj_eq_of_prefix_eq {K n m : ℕ} (I : AllocationInstance K n m)
    (T : ℕ) (hdiv : K ∣ T) (η : ℝ) (μInit : Fin K → Fin m → ℝ) {ω₁ ω₂ : Fin T → Fin n}
    (t : Fin T) (hpref : ∀ τ : Fin T, τ.1 ≤ t.1 → ω₁ τ = ω₂ τ) :
    (canonicalProxyDualTraj I T hdiv η μInit ω₁).xtilde t =
      (canonicalProxyDualTraj I T hdiv η μInit ω₂).xtilde t ∧
    (canonicalProxyDualTraj I T hdiv η μInit ω₁).x t =
      (canonicalProxyDualTraj I T hdiv η μInit ω₂).x t ∧
    (canonicalProxyDualTraj I T hdiv η μInit ω₁).a t =
      (canonicalProxyDualTraj I T hdiv η μInit ω₂).a t ∧
    (canonicalProxyDualTraj I T hdiv η μInit ω₁).μ t =
      (canonicalProxyDualTraj I T hdiv η μInit ω₂).μ t :=
  have hpt := (canonicalPrefix_prefix_lt I T hdiv η μInit ω₁ ω₂ (t.1 + 1) t.1 (Nat.lt_succ_self _)
    t.2 (fun τ hτ ↦ hpref τ hτ.le)).2.2 (hpref ⟨t.1, t.2⟩ le_rfl)
  ⟨congr_arg CanonicalPt.xtilde hpt, congr_arg CanonicalPt.x hpt,
    congr_arg CanonicalPt.a hpt, congr_arg CanonicalPt.μ hpt⟩

private lemma feedback_step_aux {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (hdiv : K ∣ T) (η : ℝ) (μInit : Fin K → Fin m → ℝ) (ω : Fin T → Fin n) (t : Fin T)
    (ht2 : (epochOfPeriod K T hdiv t).1 * (T / K) + 2 ≤ t.1) :
    let traj := canonicalProxyDualTraj I T hdiv η μInit ω
    let k := epochOfPeriod K T hdiv t
    let t1 : Fin T := ⟨t.1 - 1, by omega⟩
    let t2 : Fin T := ⟨t.1 - 2, by omega⟩
    (∀ s : Fin T, ∀ k', traj.xtilde s k' = proxyAssignChoice I (ω s) (traj.μ s k')) ∧
    (∀ k' : Fin K, k ≤ k' →
      traj.μ t k' = ogdUpdateStep η (traj.μ t1 k') (traj.a t1 k') (traj.xtilde t1 k') ∧
      traj.μ t1 k' = ogdUpdateStep η (traj.μ t2 k') (traj.a t2 k') (traj.xtilde t2 k')) ∧
    traj.a t1 = auxIdealChoice I T k
      (fun i ↦ resPeriodCount traj.x 0 (k.1 * (T / K)) i) (traj.μ t1) ∧
    traj.x t = traj.xtilde t k ∧ traj.x t1 = traj.xtilde t1 k ∧ traj.x t2 = traj.xtilde t2 k := by
  intro traj k t1 t2
  have htraj := isProxyDualTraj_canonicalProxyDualTraj I T hdiv η μInit ω
  have hm : k.1 * (T / K) ≤ t.1 ∧ t.1 < (k.1 + 1) * (T / K) := mem_epoch_of_epochOfPeriod hdiv t
  have ht2' : k.1 * (T / K) + 2 ≤ t.1 := ht2
  have hk1 : epochOfPeriod K T hdiv t1 = k := (epochOfPeriod_eq_iff hdiv t1 k).mpr
    ⟨by change k.1 * (T / K) ≤ t.1 - 1; omega, by change t.1 - 1 < (k.1 + 1) * (T / K); omega⟩
  have hk2 : epochOfPeriod K T hdiv t2 = k := (epochOfPeriod_eq_iff hdiv t2 k).mpr
    ⟨by change k.1 * (T / K) ≤ t.1 - 2; omega, by change t.1 - 2 < (k.1 + 1) * (T / K); omega⟩
  have hpx (s : Fin T) (k') : traj.xtilde s k' = proxyAssignChoice I (ω s) (traj.μ s k') := by
    dsimp only [traj, canonicalProxyDualTraj]; rw [canonicalPrefix_succ_eq _ _ _ _ _ _ s.2]; rfl
  have ha1 : traj.a t1 = auxIdealChoice I T k
      (fun i ↦ resPeriodCount traj.x 0 (k.1 * (T / K)) i) (traj.μ t1) := by
    have hz1 := funext fun i ↦ z_sum_eq_resPeriodCount I T hdiv η μInit ω (t := t1.1)
      (epochOfPeriod K T hdiv t1) (mem_epoch_of_epochOfPeriod hdiv t1).1 i
    dsimp only [traj, canonicalProxyDualTraj]
    rw [canonicalPrefix_succ_eq _ _ _ _ _ _ t1.2]; dsimp only [canonicalStep]
    simp only [Fin.eta]; rw [hz1, hk1]; rfl
  have hogd (s r : Fin T) (hs : epochOfPeriod K T hdiv s = k) (hr : s.1 + 1 = r.1)
      (hs1 : s.1 + 1 < (k.1 + 1) * (T / K)) (k' : Fin K) (hk' : k ≤ k') :
      traj.μ r k' = ogdUpdateStep η (traj.μ s k') (traj.a s k') (traj.xtilde s k') := by
    have hsr : (⟨s.1 + 1, lt_of_lt_of_le hs1
      ((Nat.mul_le_mul_right _ k.2).trans_eq (Nat.mul_div_cancel' hdiv))⟩ : Fin T) = r :=
      Fin.ext hr
    ext i; rw [← hsr, htraj.ogd_step s (hs ▸ hs1) k' (hs ▸ hk') i, ogdUpdateStep_apply]
  refine ⟨hpx, fun k' hk' ↦ ⟨hogd t1 t hk1 (by change t.1 - 1 + 1 = t.1; omega)
      (by change t.1 - 1 + 1 < (k.1 + 1) * (T / K); omega) k' hk',
    hogd t2 t1 hk2 (by change t.1 - 2 + 1 = t.1 - 1; omega)
      (by change t.1 - 2 + 1 < (k.1 + 1) * (T / K); omega) k' hk'⟩, ha1, htraj.primal_eq t,
    (htraj.primal_eq t1).trans (congr_arg _ hk1), (htraj.primal_eq t2).trans (congr_arg _ hk2)⟩

/-- Two-step feedback chain (`fig:feedback-loop-2`, `proxy-to-actual-tikz.tex`):
primal decision `x t` depends on past proxy decisions `xtilde (t - 2) k'` for `k' ≥ k`. -/
theorem feedback_proxy_to_actual {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (hdiv : K ∣ T) (η : ℝ) (μInit : Fin K → Fin m → ℝ) (ω : Fin T → Fin n) (t : Fin T)
    (ht2 : (epochOfPeriod K T hdiv t).1 * (T / K) + 2 ≤ t.1) :
    let traj := canonicalProxyDualTraj I T hdiv η μInit ω
    let k := epochOfPeriod K T hdiv t
    let t1 : Fin T := ⟨t.1 - 1, by omega⟩
    let t2 : Fin T := ⟨t.1 - 2, by omega⟩
    traj.x t = proxyAssignChoice I (ω t) (traj.μ t k) ∧
    traj.μ t k = ogdUpdateStep η (traj.μ t1 k) (traj.a t1 k) (traj.x t1) ∧
    traj.a t1 = auxIdealChoice I T k
      (fun i ↦ resPeriodCount traj.x 0 (k.1 * (T / K)) i) (traj.μ t1) ∧
    (∀ k' : Fin K, k ≤ k' →
      traj.μ t1 k' = ogdUpdateStep η (traj.μ t2 k') (traj.a t2 k') (traj.xtilde t2 k') ∧
      traj.xtilde t2 k' = proxyAssignChoice I (ω t2) (traj.μ t2 k')) :=
  let h := feedback_step_aux I T hdiv η μInit ω t ht2
  ⟨h.2.2.2.1.trans (h.1 t _), by rw [(h.2.1 _ le_rfl).1, h.2.2.2.2.1],
    h.2.2.1, fun k' hk' ↦ ⟨(h.2.1 k' hk').2, h.1 _ k'⟩⟩

/-- Two-step feedback chain (`fig:feedback-loop-1`, `actual-to-proxy-tikz.tex`):
future proxy decisions `xtilde t k'` for `k' > k` depend on past primal decision `x (t - 2)`. -/
theorem feedback_actual_to_proxy {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (hdiv : K ∣ T) (η : ℝ) (μInit : Fin K → Fin m → ℝ) (ω : Fin T → Fin n) (t : Fin T)
    (ht2 : (epochOfPeriod K T hdiv t).1 * (T / K) + 2 ≤ t.1) :
    let traj := canonicalProxyDualTraj I T hdiv η μInit ω
    let k := epochOfPeriod K T hdiv t
    let t1 : Fin T := ⟨t.1 - 1, by omega⟩
    let t2 : Fin T := ⟨t.1 - 2, by omega⟩
    (∀ k' : Fin K, k < k' →
      traj.xtilde t k' = proxyAssignChoice I (ω t) (traj.μ t k') ∧
      traj.μ t k' = ogdUpdateStep η (traj.μ t1 k') (traj.a t1 k') (traj.xtilde t1 k')) ∧
    traj.a t1 = auxIdealChoice I T k
      (fun i ↦ resPeriodCount traj.x 0 (k.1 * (T / K)) i) (traj.μ t1) ∧
    traj.μ t1 k = ogdUpdateStep η (traj.μ t2 k) (traj.a t2 k) (traj.x t2) ∧
    traj.x t2 = proxyAssignChoice I (ω t2) (traj.μ t2 k) :=
  let h := feedback_step_aux I T hdiv η μInit ω t ht2
  ⟨fun k' hk' ↦ ⟨h.1 t k', (h.2.1 k' hk'.le).1⟩, h.2.2.1,
    by rw [(h.2.1 _ le_rfl).2, h.2.2.2.2.2], h.2.2.2.2.2.trans (h.1 _ _)⟩

/-! ### Proxy counts, online cost (`def:proxy-online`), offline benchmark (`def:proxy-offline`) -/

/-- Number of proxy assignments of type `j` to resource `i` made during epoch `k` for epochs
`k' ∈ [k₁, k₂)`. -/
def proxyAssignTypeCount (K : ℕ) {T n m : ℕ} (ω : Fin T → Fin n)
    (xtilde : Fin T → Fin K → Fin m → ℕ) (k : Fin K) (k₁ k₂ : ℕ) (j : Fin n) (i : Fin m) : ℕ :=
  ∑ k' : Fin K, if k₁ ≤ k'.1 ∧ k'.1 < k₂ then ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦
    k.1 * (T / K) ≤ t.1 ∧ t.1 < (k.1 + 1) * (T / K) ∧ ω t = j), xtilde t k' i else 0

/-- Unfolding formula for `proxyAssignTypeCount`. -/
lemma proxyAssignTypeCount_def (K : ℕ) {T n m : ℕ} (ω : Fin T → Fin n)
    (xtilde : Fin T → Fin K → Fin m → ℕ) (k : Fin K) (k₁ k₂ : ℕ) (j : Fin n) (i : Fin m) :
    proxyAssignTypeCount K ω xtilde k k₁ k₂ j i =
      ∑ k' : Fin K, if k₁ ≤ k'.1 ∧ k'.1 < k₂ then ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦
        k.1 * (T / K) ≤ t.1 ∧ t.1 < (k.1 + 1) * (T / K) ∧ ω t = j), xtilde t k' i else 0 := by
  rfl

/-- Total proxy assignments to resource `i` made during epoch `k` for epochs `k' ∈ [k₁, k₂)`. -/
def proxyAssignResCount (K : ℕ) {T m : ℕ} (xtilde : Fin T → Fin K → Fin m → ℕ)
    (k : Fin K) (k₁ k₂ : ℕ) (i : Fin m) : ℕ :=
  ∑ k' : Fin K, if k₁ ≤ k'.1 ∧ k'.1 < k₂ then ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦
    k.1 * (T / K) ≤ t.1 ∧ t.1 < (k.1 + 1) * (T / K)), xtilde t k' i else 0

/-- Unfolding formula for `proxyAssignResCount`. -/
lemma proxyAssignResCount_def (K : ℕ) {T m : ℕ} (xtilde : Fin T → Fin K → Fin m → ℕ)
    (k : Fin K) (k₁ k₂ : ℕ) (i : Fin m) :
    proxyAssignResCount K xtilde k k₁ k₂ i =
      ∑ k' : Fin K, if k₁ ≤ k'.1 ∧ k'.1 < k₂ then ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦
        k.1 * (T / K) ≤ t.1 ∧ t.1 < (k.1 + 1) * (T / K)), xtilde t k' i else 0 := by rfl

private lemma proxyAssignResCount_eq_sum (K : ℕ) {T n m : ℕ} (ω : Fin T → Fin n)
    (xtilde : Fin T → Fin K → Fin m → ℕ) (k : Fin K) (k₁ k₂ : ℕ) (i : Fin m) :
    proxyAssignResCount K xtilde k k₁ k₂ i =
      ∑ j : Fin n, proxyAssignTypeCount K ω xtilde k k₁ k₂ j i := by
  simp only [proxyAssignResCount_def, proxyAssignTypeCount_def]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k' _ ↦ ?_; split_ifs
  · rw [← Finset.sum_biUnion]
    · congr 1; ext t; simp [Finset.mem_biUnion]
    · intro j₁ _ j₂ _ hj; rw [Function.onFun, Finset.disjoint_left]; intro t ht₁ ht₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      exact hj (ht₁.2.2.symm.trans ht₂.2.2)
  · simp

private lemma proxyAssignTypeCount_split (K : ℕ) {T n m : ℕ} (ω : Fin T → Fin n)
    (xtilde : Fin T → Fin K → Fin m → ℕ) (k : Fin K) {k₁ k₂ k₃ : ℕ}
    (h12 : k₁ ≤ k₂) (h23 : k₂ ≤ k₃) (j : Fin n) (i : Fin m) :
    proxyAssignTypeCount K ω xtilde k k₁ k₃ j i =
      proxyAssignTypeCount K ω xtilde k k₁ k₂ j i +
        proxyAssignTypeCount K ω xtilde k k₂ k₃ j i := by
  simp only [proxyAssignTypeCount_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> omega

private lemma proxyAssignResCount_split (K : ℕ) {T m : ℕ} (xtilde : Fin T → Fin K → Fin m → ℕ)
    (k : Fin K) {k₁ k₂ k₃ : ℕ} (h12 : k₁ ≤ k₂) (h23 : k₂ ≤ k₃) (i : Fin m) :
    proxyAssignResCount K xtilde k k₁ k₃ i =
      proxyAssignResCount K xtilde k k₁ k₂ i + proxyAssignResCount K xtilde k k₂ k₃ i := by
  simp only [proxyAssignResCount_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> omega

private lemma proxyAssignTypeCount_single {K T n m : ℕ} (ω : Fin T → Fin n)
    (xtilde : Fin T → Fin K → Fin m → ℕ) (k k' : Fin K) (j : Fin n) (i : Fin m) :
    proxyAssignTypeCount K ω xtilde k k'.1 (k'.1 + 1) j i =
      ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦
        k.1 * (T / K) ≤ t.1 ∧ t.1 < (k.1 + 1) * (T / K) ∧ ω t = j), xtilde t k' i := by
  rw [proxyAssignTypeCount_def, Finset.sum_eq_single k' (fun q _ hne ↦
    ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by omega)) hne) (by simp)]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨le_rfl, Nat.lt_succ_self _⟩ h

private lemma proxyAssignTypeCount_diag {K T n m : ℕ} (hdiv : K ∣ T) (ω : Fin T → Fin n)
    (xtilde : Fin T → Fin K → Fin m → ℕ) {x : Fin T → Fin m → ℕ}
    (hx : ∀ t : Fin T, x t = xtilde t (epochOfPeriod K T hdiv t)) (k : Fin K) (j : Fin n)
    (i : Fin m) : proxyAssignTypeCount K ω xtilde k k.1 (k.1 + 1) j i =
      typePeriodCount ω x (k.1 * (T / K)) ((k.1 + 1) * (T / K)) j i := by
  rw [proxyAssignTypeCount_single, typePeriodCount_def]; refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht' := (Finset.mem_filter.mp ht).2
  rw [hx t, (epochOfPeriod_eq_iff hdiv t k).mpr ⟨ht'.1, ht'.2.1⟩]

private lemma proxyAssignResCount_diag {K T n m : ℕ} (hdiv : K ∣ T) (ω : Fin T → Fin n)
    (xtilde : Fin T → Fin K → Fin m → ℕ) {x : Fin T → Fin m → ℕ}
    (hx : ∀ t : Fin T, x t = xtilde t (epochOfPeriod K T hdiv t)) (k : Fin K) (i : Fin m) :
    proxyAssignResCount K xtilde k k.1 (k.1 + 1) i =
      resPeriodCount x (k.1 * (T / K)) ((k.1 + 1) * (T / K)) i := by
  rw [proxyAssignResCount_eq_sum K ω, resPeriodCount_eq_sum_typePeriodCount ω]
  exact Finset.sum_congr rfl fun j _ ↦ proxyAssignTypeCount_diag hdiv ω xtilde hx k j i

/-- Cumulative proxy online cost `Ṽ^π_k[ω_k | z]` (`def:proxy-online`, `eq:proxy-cost`). -/
noncomputable def proxyOnlineCost {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (ω : Fin T → Fin n) (xtilde : Fin T → Fin K → Fin m → ℕ) (k : Fin K) (z : Fin m → ℕ) : ℝ :=
  (∑ j : Fin n, ∑ i : Fin m, I.cost j i * (proxyAssignTypeCount K ω xtilde k k.1 K j i : ℝ)) +
    ((T / K : ℕ) : ℝ) * ∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k ≤ k'), ∑ i : Fin m,
      (k'.1 + 1 : ℝ) * I.devCost k' i (((z i + proxyAssignResCount K xtilde k k.1
        (k'.1 + 1) i : ℕ) : ℝ) / (((k'.1 + 1) * (T / K) : ℕ) : ℝ))

/-- Unfolding formula for `proxyOnlineCost`. -/
lemma proxyOnlineCost_def {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (ω : Fin T → Fin n) (xtilde : Fin T → Fin K → Fin m → ℕ) (k : Fin K) (z : Fin m → ℕ) :
    proxyOnlineCost I T ω xtilde k z =
      (∑ j : Fin n, ∑ i : Fin m,
          I.cost j i * (proxyAssignTypeCount K ω xtilde k k.1 K j i : ℝ)) +
        ((T / K : ℕ) : ℝ) * ∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k ≤ k'), ∑ i : Fin m,
          (k'.1 + 1 : ℝ) * I.devCost k' i (((z i + proxyAssignResCount K xtilde k k.1
            (k'.1 + 1) i : ℕ) : ℝ) / (((k'.1 + 1) * (T / K) : ℕ) : ℝ)) := by rfl

/-- Feasibility of a proxy offline plan `Z : Fin K → Fin n → Fin m → ℕ` from epoch `k` onward. -/
def IsFeasibleProxyOfflinePlan {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (ω : Fin T → Fin n) (k : Fin K) (Z : Fin K → Fin n → Fin m → ℕ) : Prop :=
  (∀ k' : Fin K, k ≤ k' → ∀ j : Fin n, ∑ i : Fin m, Z k' j i ≤ epochArrivalCount K ω k j) ∧
  (∀ k' : Fin K, k ≤ k' → ∀ j : Fin n, ∀ i : Fin m, i ∉ I.allowed j → Z k' j i = 0) ∧
  (∀ k' : Fin K, k' < k → ∀ j : Fin n, ∀ i : Fin m, Z k' j i = 0)

/-- Characterization of `IsFeasibleProxyOfflinePlan`. -/
@[simp]
lemma isFeasibleProxyOfflinePlan_iff {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (ω : Fin T → Fin n) (k : Fin K) (Z : Fin K → Fin n → Fin m → ℕ) :
    IsFeasibleProxyOfflinePlan I T ω k Z ↔
      (∀ k' : Fin K, k ≤ k' → ∀ j : Fin n, ∑ i : Fin m, Z k' j i ≤ epochArrivalCount K ω k j) ∧
      (∀ k' : Fin K, k ≤ k' → ∀ j : Fin n, ∀ i : Fin m, i ∉ I.allowed j → Z k' j i = 0) ∧
      (∀ k' : Fin K, k' < k → ∀ j : Fin n, ∀ i : Fin m, Z k' j i = 0) := by rfl

/-- Objective value of a proxy offline plan `Z` from epoch `k` onward. -/
noncomputable def proxyOfflinePlanCost {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (k : Fin K) (z : Fin m → ℕ) (Z : Fin K → Fin n → Fin m → ℕ) : ℝ :=
  (∑ j : Fin n, ∑ i : Fin m, I.cost j i *
      ((∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k ≤ k'), Z k' j i : ℕ) : ℝ)) +
    ((T / K : ℕ) : ℝ) * ∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k ≤ k'), ∑ i : Fin m,
      (k'.1 + 1 : ℝ) * I.devCost k' i (((z i + ∑ k'' ∈ Finset.Icc k k',
        ∑ j : Fin n, Z k'' j i : ℕ) : ℝ) / (((k'.1 + 1) * (T / K) : ℕ) : ℝ))

/-- Unfolding formula for `proxyOfflinePlanCost`. -/
lemma proxyOfflinePlanCost_def {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (k : Fin K) (z : Fin m → ℕ) (Z : Fin K → Fin n → Fin m → ℕ) :
    proxyOfflinePlanCost I T k z Z =
      (∑ j : Fin n, ∑ i : Fin m, I.cost j i *
          ((∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k ≤ k'), Z k' j i : ℕ) : ℝ)) +
        ((T / K : ℕ) : ℝ) * ∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k ≤ k'), ∑ i : Fin m,
          (k'.1 + 1 : ℝ) * I.devCost k' i (((z i + ∑ k'' ∈ Finset.Icc k k',
            ∑ j : Fin n, Z k'' j i : ℕ) : ℝ) / (((k'.1 + 1) * (T / K) : ℕ) : ℝ)) := by rfl

/-- Proxy offline optimum `Ṽ^{off}_k[ω_k | z]` (`def:proxy-offline`). -/
noncomputable def proxyOfflineOpt {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (ω : Fin T → Fin n) (k : Fin K) (z : Fin m → ℕ) : ℝ :=
  sInf (proxyOfflinePlanCost I T k z '' {Z | IsFeasibleProxyOfflinePlan I T ω k Z})

/-- Unfolding formula for `proxyOfflineOpt`. -/
lemma proxyOfflineOpt_def {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (ω : Fin T → Fin n) (k : Fin K) (z : Fin m → ℕ) :
    proxyOfflineOpt I T ω k z =
      sInf (proxyOfflinePlanCost I T k z '' {Z | IsFeasibleProxyOfflinePlan I T ω k Z}) := by rfl

/-- The set of feasible proxy offline plans is finite. -/
lemma finite_isFeasibleProxyOfflinePlan {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (ω : Fin T → Fin n) (k : Fin K) :
    {Z : Fin K → Fin n → Fin m → ℕ | IsFeasibleProxyOfflinePlan I T ω k Z}.Finite := by
  refine (Set.Finite.pi' fun _ ↦ Set.Finite.pi' fun _ ↦
    Set.Finite.pi' fun _ ↦ Set.finite_Iic (T / K)).subset fun Z hZ k' j i ↦ ?_
  rw [Set.mem_ofPred_eq, isFeasibleProxyOfflinePlan_iff] at hZ
  rcases le_or_gt k k' with hle | hlt
  · exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
      ((hZ.1 k' hle j).trans (epochArrivalCount_le_epochLen K ω k j))
  · simp [hZ.2.2 k' hlt j i]

/-- Attainment of `proxyOfflineOpt` by a feasible proxy offline plan. -/
lemma exists_isMinOn_proxyOfflineOpt {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (ω : Fin T → Fin n) (k : Fin K) (z : Fin m → ℕ) :
    ∃ Z : Fin K → Fin n → Fin m → ℕ, IsFeasibleProxyOfflinePlan I T ω k Z ∧
      proxyOfflinePlanCost I T k z Z = proxyOfflineOpt I T ω k z := by
  classical
  have hfin := finite_isFeasibleProxyOfflinePlan I T ω k
  obtain ⟨Z, hZm, hmin⟩ := hfin.toFinset.exists_min_image (proxyOfflinePlanCost I T k z)
    ⟨0, hfin.mem_toFinset.mpr (by simp)⟩
  have hZf := hfin.mem_toFinset.mp hZm; rw [proxyOfflineOpt_def]
  exact ⟨Z, hZf, le_antisymm (le_csInf ⟨_, Z, hZf, rfl⟩ fun _ ⟨Z', hZ', h⟩ ↦
      h ▸ hmin Z' (hfin.mem_toFinset.mpr hZ'))
    (csInf_le (hfin.image _).bddBelow ⟨Z, hZf, rfl⟩)⟩

/-- Any feasible proxy offline plan upper bounds `proxyOfflineOpt`. -/
lemma proxyOfflineOpt_le_of_feasible {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (ω : Fin T → Fin n) (k : Fin K) (z : Fin m → ℕ)
    {Z : Fin K → Fin n → Fin m → ℕ} (hZ : IsFeasibleProxyOfflinePlan I T ω k Z) :
    proxyOfflineOpt I T ω k z ≤ proxyOfflinePlanCost I T k z Z := by
  rw [proxyOfflineOpt_def]
  exact csInf_le ((finite_isFeasibleProxyOfflinePlan I T ω k).image _).bddBelow ⟨Z, hZ, rfl⟩

/-- Proxy regret `Reg̃_k[ω_k]` in epoch `k`. -/
noncomputable def proxyRegret {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (ω : Fin T → Fin n) (xtilde : Fin T → Fin K → Fin m → ℕ) (x : Fin T → Fin m → ℕ)
    (k : Fin K) : ℝ :=
  proxyOnlineCost I T ω xtilde k (fun i ↦ resPeriodCount x 0 (k.1 * (T / K)) i) -
    proxyOfflineOpt I T ω k (fun i ↦ resPeriodCount x 0 (k.1 * (T / K)) i)

/-- Unfolding formula for `proxyRegret`. -/
lemma proxyRegret_def {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (ω : Fin T → Fin n) (xtilde : Fin T → Fin K → Fin m → ℕ) (x : Fin T → Fin m → ℕ)
    (k : Fin K) :
    proxyRegret I T ω xtilde x k =
      proxyOnlineCost I T ω xtilde k (fun i ↦ resPeriodCount x 0 (k.1 * (T / K)) i) -
        proxyOfflineOpt I T ω k (fun i ↦ resPeriodCount x 0 (k.1 * (T / K)) i) := by rfl

/-! ### Proposition 3 (`lem:alg-costs-to-proxy-costs`) -/

private lemma sum_epochs_typePeriodCount {K T n m : ℕ} (hdiv : K ∣ T) (ω : Fin T → Fin n)
    (x : Fin T → Fin m → ℕ) (j : Fin n) (i : Fin m) :
    (∑ k : Fin K, typePeriodCount ω x (k.1 * (T / K)) ((k.1 + 1) * (T / K)) j i) =
      typePeriodCount ω x 0 T j i := by
  have hKM := Nat.mul_div_cancel' hdiv; simp only [typePeriodCount_def]; rw [← Finset.sum_biUnion]
  · congr 1; ext t; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨fun ⟨k, _, hk2, hω⟩ ↦ ⟨Nat.zero_le _, lt_of_lt_of_le hk2
        ((Nat.mul_le_mul_right _ k.2).trans_eq hKM), hω⟩, fun ⟨_, _, hω⟩ ↦
      ⟨epochOfPeriod K T hdiv t, (mem_epoch_of_epochOfPeriod hdiv t).1,
        (mem_epoch_of_epochOfPeriod hdiv t).2, hω⟩⟩
  · intro k₁ _ k₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro t ht₁ ht₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
    exact hne (((epochOfPeriod_eq_iff hdiv t k₁).mpr ⟨ht₁.1, ht₁.2.1⟩).symm.trans
      ((epochOfPeriod_eq_iff hdiv t k₂).mpr ⟨ht₂.1, ht₂.2.1⟩))

/-- Proposition 3 (`lem:alg-costs-to-proxy-costs`): exact decomposition of `totalCost`. -/
theorem alg_costs_to_proxy_costs {K n m T : ℕ} (I : AllocationInstance K n m) (hdiv : K ∣ T)
    (ω : Fin T → Fin n) (xtilde : Fin T → Fin K → Fin m → ℕ) {x : Fin T → Fin m → ℕ}
    (hx : ∀ t : Fin T, x t = xtilde t (epochOfPeriod K T hdiv t)) :
    totalCost I T ω x =
      (∑ k : Fin K, proxyOnlineCost I T ω xtilde k
          (fun i ↦ resPeriodCount x 0 (k.1 * (T / K)) i)) -
        (∑ k : Fin K, ∑ j : Fin n, ∑ i : Fin m,
          I.cost j i * (proxyAssignTypeCount K ω xtilde k (k.1 + 1) K j i : ℝ)) -
        ∑ k : Fin K, ((T / K : ℕ) : ℝ) *
          ∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k < k'),
            ∑ i : Fin m, (k'.1 + 1 : ℝ) *
              I.devCost k' i
                (((resPeriodCount x 0 ((k.1 + 1) * (T / K)) i +
                    proxyAssignResCount K xtilde k (k.1 + 1) (k'.1 + 1) i : ℕ) : ℝ) /
                  (((k'.1 + 1) * (T / K) : ℕ) : ℝ)) := by
  have hres (k : Fin K) (i : Fin m) :
      resPeriodCount x 0 (k.1 * (T / K)) i + proxyAssignResCount K xtilde k k.1 (k.1 + 1) i =
        resPeriodCount x 0 ((k.1 + 1) * (T / K)) i := by
    rw [proxyAssignResCount_diag hdiv ω xtilde hx,
      ← resPeriodCount_split x (Nat.zero_le _) (Nat.mul_le_mul_right _ (Nat.le_succ _))]
  have hasg (k : Fin K) :
      (∑ j : Fin n, ∑ i : Fin m, I.cost j i * (proxyAssignTypeCount K ω xtilde k k.1 K j i : ℝ)) =
        (∑ j : Fin n, ∑ i : Fin m,
          I.cost j i * (typePeriodCount ω x (k.1 * (T / K)) ((k.1 + 1) * (T / K)) j i : ℝ)) +
        ∑ j : Fin n, ∑ i : Fin m,
          I.cost j i * (proxyAssignTypeCount K ω xtilde k (k.1 + 1) K j i : ℝ) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [proxyAssignTypeCount_split K ω xtilde k (Nat.le_succ _) k.2,
      proxyAssignTypeCount_diag hdiv ω xtilde hx]; push_cast; ring
  have hdev (k : Fin K) :
      ((T / K : ℕ) : ℝ) * ∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k ≤ k'),
        ∑ i : Fin m, (k'.1 + 1 : ℝ) * I.devCost k' i
          (((resPeriodCount x 0 (k.1 * (T / K)) i +
              proxyAssignResCount K xtilde k k.1 (k'.1 + 1) i : ℕ) : ℝ) /
            (((k'.1 + 1) * (T / K) : ℕ) : ℝ)) =
      (∑ i : Fin m, (((k.1 + 1) * (T / K) : ℕ) : ℝ) * I.devCost k i
        ((resPeriodCount x 0 ((k.1 + 1) * (T / K)) i : ℝ) / (((k.1 + 1) * (T / K) : ℕ) : ℝ))) +
      ((T / K : ℕ) : ℝ) * ∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k < k'),
        ∑ i : Fin m, (k'.1 + 1 : ℝ) * I.devCost k' i
          (((resPeriodCount x 0 ((k.1 + 1) * (T / K)) i +
              proxyAssignResCount K xtilde k (k.1 + 1) (k'.1 + 1) i : ℕ) : ℝ) /
            (((k'.1 + 1) * (T / K) : ℕ) : ℝ)) := by
    have hfilt : Finset.univ.filter (fun k' : Fin K ↦ k ≤ k') =
        insert k (Finset.univ.filter (fun k' : Fin K ↦ k < k')) := by
      ext k'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      rw [le_iff_eq_or_lt, eq_comm]
    rw [hfilt, Finset.sum_insert (by simp), mul_add]; congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, show ((T / K : ℕ) : ℝ) * (k.1 + 1 : ℝ) = (((k.1 + 1) * (T / K) : ℕ) : ℝ)
        by push_cast; ring, hres k i]
    · congr 1; refine Finset.sum_congr rfl fun k' hk' ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hlt : k.1 < k'.1 := (Finset.mem_filter.mp hk').2
      rw [proxyAssignResCount_split K xtilde k (Nat.le_succ _) (by omega), ← add_assoc, hres k i]
  have hasg_tot : (∑ k : Fin K, ∑ j : Fin n, ∑ i : Fin m,
      I.cost j i * (typePeriodCount ω x (k.1 * (T / K)) ((k.1 + 1) * (T / K)) j i : ℝ)) =
        ∑ j : Fin n, ∑ i : Fin m, I.cost j i * (typePeriodCount ω x 0 T j i : ℝ) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [← Finset.mul_sum]; congr 1; exact_mod_cast sum_epochs_typePeriodCount hdiv ω x j i
  simp_rw [proxyOnlineCost_def, hasg, hdev, Finset.sum_add_distrib]
  rw [totalCost_def, ← hasg_tot]; ring

/-! ### Shared rounding, Lipschitz bounds, and Lemma 1 -/

private noncomputable def roundAssign (a b p : ℕ) : ℕ :=
  if b = 0 then 0 else Nat.floor ((a : ℝ) * (p : ℝ) / (b : ℝ))

private lemma sum_roundAssign_le {m : ℕ} (a b : ℕ) (p : Fin m → ℕ)
    (hp : ∑ i : Fin m, p i ≤ b) : ∑ i : Fin m, roundAssign a b (p i) ≤ a := by
  by_cases hb : b = 0
  · simp [roundAssign, hb]
  · have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
    suffices h : (∑ i : Fin m, roundAssign a b (p i) : ℝ) ≤ (a : ℝ) by exact_mod_cast h
    calc (∑ i : Fin m, roundAssign a b (p i) : ℝ)
        ≤ ∑ i : Fin m, (a : ℝ) * (p i : ℝ) / (b : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          simp only [roundAssign, ite_eq_right_iff.mpr fun h ↦ absurd h hb]
          exact Nat.floor_le (by positivity)
      _ = (a : ℝ) * ((∑ i : Fin m, p i : ℕ) : ℝ) / (b : ℝ) := by
          rw [← Finset.sum_div, ← Finset.mul_sum]; push_cast; rfl
      _ ≤ (a : ℝ) * (b : ℝ) / (b : ℝ) := by gcongr
      _ = (a : ℝ) := by field_simp

private lemma abs_roundAssign_sub_le {a b p : ℕ} (hp : p ≤ b) :
    |(roundAssign a b p : ℝ) - (p : ℝ)| ≤ 1 + |(a : ℝ) - (b : ℝ)| := by
  by_cases hb : b = 0
  · have hp0 : p = 0 := by omega
    simp only [roundAssign, hb, ↓reduceIte, hp0, Nat.cast_zero, sub_self, abs_zero]; positivity
  · have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
    let q : ℝ := (a : ℝ) * (p : ℝ) / (b : ℝ)
    have h1 : |(roundAssign a b p : ℝ) - q| ≤ 1 := by
      simp only [roundAssign, ite_eq_right_iff.mpr fun h ↦ absurd h hb, abs_le]
      exact ⟨by linarith [Nat.sub_one_lt_floor q],
        by linarith [Nat.floor_le (by positivity : 0 ≤ q)]⟩
    have h2 : |q - (p : ℝ)| ≤ |(a : ℝ) - (b : ℝ)| := by
      rw [show q - (p : ℝ) = ((a : ℝ) - (b : ℝ)) * ((p : ℝ) / (b : ℝ)) by
        dsimp only [q]; field_simp, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (by
        rw [abs_of_nonneg (by positivity)]; exact (div_le_one hbpos).mpr (by exact_mod_cast hp))
    exact (abs_sub_le (roundAssign a b p : ℝ) q (p : ℝ)).trans (add_le_add h1 h2)

private lemma proxyPlanArg_mem_Icc {K n m : ℕ} (T : ℕ) {k₀ k' : Fin K} (hkk' : k₀ ≤ k')
    {z : Fin m → ℕ} (hz : ∀ i, z i ≤ k₀.1 * (T / K))
    {B : Fin K → Fin n → ℕ} (hB : ∀ k'', k₀ ≤ k'' → ∑ j, B k'' j ≤ T / K)
    {Q : Fin K → Fin n → Fin m → ℕ} (hQ : ∀ k'', k₀ ≤ k'' → ∀ j, ∑ i, Q k'' j i ≤ B k'' j)
    (i : Fin m) :
    ((z i + ∑ k'' ∈ Finset.Icc k₀ k', ∑ j : Fin n, Q k'' j i : ℕ) : ℝ) /
      (((k'.1 + 1) * (T / K) : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : ∑ k'' ∈ Finset.Icc k₀ k', ∑ j, Q k'' j i ≤ (k'.1 + 1 - k₀.1) * (T / K) :=
    (Finset.sum_le_sum fun k'' hk'' ↦ ((Finset.sum_le_sum fun j _ ↦ (Finset.single_le_sum
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
      (hQ k'' (Finset.mem_Icc.mp hk'').1 j)).trans (hB k'' (Finset.mem_Icc.mp hk'').1))).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul, finset_Icc_fin_card])
  have hle : z i + ∑ k'' ∈ Finset.Icc k₀ k', ∑ j, Q k'' j i ≤ (k'.1 + 1) * (T / K) :=
    (add_le_add (hz i) h1).trans_eq
      (by rw [← add_mul, show k₀.1 + (k'.1 + 1 - k₀.1) = k'.1 + 1 by omega])
  refine ⟨by positivity, ?_⟩
  by_cases hM : T / K = 0
  · have : z i + ∑ k'' ∈ Finset.Icc k₀ k', ∑ j, Q k'' j i = 0 := by
      rw [hM, mul_zero] at hle; omega
    simp [this, hM]
  · rw [div_le_one (by positivity)]; exact_mod_cast hle

private lemma roundProxyPlan_bound {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (k₀ : Fin K) (z : Fin m → ℕ) (hz : ∀ i : Fin m, z i ≤ k₀.1 * (T / K))
    (a : Fin n → ℕ) (ha : ∑ j : Fin n, a j ≤ T / K)
    (b : Fin K → Fin n → ℕ) (hb : ∀ k' : Fin K, k₀ ≤ k' → ∑ j : Fin n, b k' j ≤ T / K)
    (P : Fin K → Fin n → Fin m → ℕ)
    (hP1 : ∀ k' : Fin K, k₀ ≤ k' → ∀ j : Fin n, ∑ i : Fin m, P k' j i ≤ b k' j)
    (hP2 : ∀ k' : Fin K, k₀ ≤ k' → ∀ j i, i ∉ I.allowed j → P k' j i = 0) :
    let Z : Fin K → Fin n → Fin m → ℕ :=
      fun k' j i ↦ if k₀ ≤ k' then roundAssign (a j) (b k' j) (P k' j i) else 0
    let S_Δ : ℝ := ∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k₀ ≤ k'),
      ∑ j : Fin n, |(a j : ℝ) - (b k' j : ℝ)|
    ((∀ k' : Fin K, k₀ ≤ k' → ∀ j : Fin n, ∑ i : Fin m, Z k' j i ≤ a j) ∧
     (∀ k' : Fin K, k₀ ≤ k' → ∀ j : Fin n, ∀ i : Fin m, i ∉ I.allowed j → Z k' j i = 0) ∧
     (∀ k' : Fin K, k' < k₀ → ∀ j : Fin n, ∀ i : Fin m, Z k' j i = 0)) ∧
    proxyOfflinePlanCost I T k₀ z Z - proxyOfflinePlanCost I T k₀ z P ≤
      (I.lipschitzBound * m + m * cMax I + 1) * (K : ℝ) * ((n : ℝ) * (K : ℝ) + S_Δ) := by
  intro Z S_Δ
  have hZ1 : ∀ k', k₀ ≤ k' → ∀ j, ∑ i, Z k' j i ≤ a j := fun k' hk' j ↦ by
    simp only [Z, ite_eq_left_iff.mpr fun h ↦ absurd hk' h]
    exact sum_roundAssign_le _ _ _ (hP1 k' hk' j)
  refine ⟨⟨hZ1, fun k' hk' j i hi ↦ by
    simp only [Z, ite_eq_left_iff.mpr fun h ↦ absurd hk' h, hP2 k' hk' j i hi,
      roundAssign, Nat.cast_zero, mul_zero, zero_div, Nat.floor_zero, ite_self],
    fun k' hk' _ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hk')⟩, ?_⟩
  let S := Finset.univ.filter (fun k' : Fin K ↦ k₀ ≤ k')
  let E : ℝ := (n : ℝ) * (K : ℝ) + S_Δ
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) k₀.2
  have hScard : (S.card : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_fin K)
  have hEnn : 0 ≤ E := add_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have herr_sum (s : Finset (Fin K)) (hs : ∀ k' ∈ s, k₀ ≤ k') (i : Fin m) :
      ∑ k' ∈ s, ∑ j : Fin n, |(Z k' j i : ℝ) - (P k' j i : ℝ)| ≤ E :=
    calc ∑ k' ∈ s, ∑ j : Fin n, |(Z k' j i : ℝ) - (P k' j i : ℝ)|
        ≤ ∑ k' ∈ S, ∑ j : Fin n, (1 + |(a j : ℝ) - (b k' j : ℝ)|) :=
          (Finset.sum_le_sum fun k' hk' ↦ Finset.sum_le_sum fun j _ ↦ by
            simp only [Z, ite_eq_left_iff.mpr fun h ↦ absurd (hs k' hk') h]
            exact abs_roundAssign_sub_le ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ i)).trans (hP1 k' (hs k' hk') j))).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (fun k' hk' ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hs k' hk'⟩) fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
      _ = (S.card : ℝ) * (n : ℝ) + S_Δ := by
          dsimp only [S_Δ, S]; simp only [Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ ≤ E := by dsimp only [E]; linarith [mul_le_mul_of_nonneg_right hScard (Nat.cast_nonneg n)]
  let asgTerm (Q : Fin K → Fin n → Fin m → ℕ) : ℝ :=
    ∑ j : Fin n, ∑ i : Fin m, I.cost j i * ((∑ k' ∈ S, Q k' j i : ℕ) : ℝ)
  let devTerm (Q : Fin K → Fin n → Fin m → ℕ) : ℝ :=
    ((T / K : ℕ) : ℝ) * ∑ k' ∈ S, ∑ i : Fin m, (k'.1 + 1 : ℝ) *
      I.devCost k' i (((z i + ∑ k'' ∈ Finset.Icc k₀ k', ∑ j, Q k'' j i : ℕ) : ℝ) /
        (((k'.1 + 1) * (T / K) : ℕ) : ℝ))
  have hasg : asgTerm Z - asgTerm P ≤ (m : ℝ) * cMax I * E := by
    dsimp only [asgTerm]; rw [← Finset.sum_sub_distrib]; push_cast
    calc ∑ j : Fin n, (∑ i : Fin m, I.cost j i * ∑ k' ∈ S, (Z k' j i : ℝ) -
            ∑ i : Fin m, I.cost j i * ∑ k' ∈ S, (P k' j i : ℝ))
        ≤ ∑ j : Fin n, ∑ i : Fin m, cMax I * ∑ k' ∈ S, |(Z k' j i : ℝ) - (P k' j i : ℝ)| :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [← mul_sub]; refine (le_abs_self _).trans ((abs_mul _ _).trans_le
              (mul_le_mul (abs_cost_le_cMax I j i) ?_ (abs_nonneg _) (cMax_nonneg I)))
            rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
      _ = cMax I * ∑ i : Fin m, ∑ k' ∈ S, ∑ j : Fin n, |(Z k' j i : ℝ) - (P k' j i : ℝ)| := by
          simp_rw [← Finset.mul_sum]; rw [Finset.sum_comm]
          exact congrArg (cMax I * ·) (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
      _ ≤ cMax I * ∑ _i : Fin m, E := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          herr_sum S (fun _ hk' ↦ (Finset.mem_filter.mp hk').2) i) (cMax_nonneg I)
      _ = (m : ℝ) * cMax I * E := by simp; ring
  have hdev : devTerm Z - devTerm P ≤ I.lipschitzBound * (m : ℝ) * (K : ℝ) * E := by
    dsimp only [devTerm]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum (g := fun _ ↦ (m : ℝ) * (I.lipschitzBound * E)) fun k' hk' ↦
        ?_).trans ?_
    · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (Finset.sum_le_sum (g := fun _ ↦ I.lipschitzBound * E) fun i _ ↦ ?_).trans_eq
        (by simp)
      rw [← mul_assoc, ← mul_assoc, show ((T / K : ℕ) : ℝ) * (k'.1 + 1 : ℝ) =
        (((k'.1 + 1) * (T / K) : ℕ) : ℝ) by push_cast; ring, ← mul_sub]
      by_cases hM : T / K = 0
      · simp only [hM, mul_zero, Nat.cast_zero, zero_mul]
        exact mul_nonneg I.lipschitzBound_nonneg hEnn
      · let D : ℝ := (((k'.1 + 1) * (T / K) : ℕ) : ℝ)
        have hD : 0 < D := by dsimp only [D]; positivity
        have hkk' := (Finset.mem_filter.mp hk').2
        have hLip := (abs_le.mp (abs_devCost_sub_le I k' i
          (proxyPlanArg_mem_Icc T hkk' hz (fun _ _ ↦ ha) hZ1 i)
          (proxyPlanArg_mem_Icc T hkk' hz hb hP1 i))).2
        have hid : (((z i + ∑ k'' ∈ Finset.Icc k₀ k', ∑ j, Z k'' j i : ℕ) : ℝ) / D) -
            (((z i + ∑ k'' ∈ Finset.Icc k₀ k', ∑ j, P k'' j i : ℕ) : ℝ) / D) =
            (∑ k'' ∈ Finset.Icc k₀ k', ∑ j, ((Z k'' j i : ℝ) - (P k'' j i : ℝ))) / D := by
          rw [← sub_div]; push_cast; rw [add_sub_add_left_eq_sub]
          simp_rw [← Finset.sum_sub_distrib]
        rw [hid, abs_div, abs_of_pos hD] at hLip
        have habs := ((Finset.abs_sum_le_sum_abs _ (Finset.Icc k₀ k')).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ Finset.univ)).trans
          (herr_sum (Finset.Icc k₀ k') (fun _ h ↦ (Finset.mem_Icc.mp h).1) i)
        exact ((mul_le_mul_of_nonneg_left hLip hD.le).trans_eq (by field_simp)).trans
          (mul_le_mul_of_nonneg_left habs I.lipschitzBound_nonneg)
    · simp only [Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hScard (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg I.lipschitzBound_nonneg hEnn))).trans_eq (by ring)
  have hmc := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hEnn hK1)
    (mul_nonneg (Nat.cast_nonneg m) (cMax_nonneg I))
  rw [proxyOfflinePlanCost_def, proxyOfflinePlanCost_def]
  change asgTerm Z + devTerm Z - (asgTerm P + devTerm P) ≤ _
  have hKnn : 0 ≤ (K : ℝ) := Nat.cast_nonneg _; nlinarith [mul_nonneg hKnn hEnn]

private lemma proxyAssignTypeCount_single_sum_le {K T n m : ℕ} (I : AllocationInstance K n m)
    (hdiv : K ∣ T) (ω : Fin T → Fin n) (xtilde : Fin T → Fin K → Fin m → ℕ)
    (hxtilde : ∀ t : Fin T, ∀ k' : Fin K, epochOfPeriod K T hdiv t ≤ k' →
      IsFeasibleAssign I.allowed (ω t) (xtilde t k')) {k k' : Fin K} (hkk' : k ≤ k') (j : Fin n) :
    ∑ i : Fin m, proxyAssignTypeCount K ω xtilde k k'.1 (k'.1 + 1) j i ≤
      epochArrivalCount K ω k j := by
  simp_rw [proxyAssignTypeCount_single]
  rw [Finset.sum_comm, epochArrivalCount_def, arrivalCount_def]
  calc ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦
          k.1 * (T / K) ≤ t.1 ∧ t.1 < (k.1 + 1) * (T / K) ∧ ω t = j), ∑ i : Fin m, xtilde t k' i
      ≤ ∑ _t ∈ Finset.univ.filter (fun t : Fin T ↦
          k.1 * (T / K) ≤ t.1 ∧ t.1 < (k.1 + 1) * (T / K) ∧ ω t = j), 1 :=
        Finset.sum_le_sum fun t ht ↦ (isFeasibleAssign_iff.mp (hxtilde t k'
          (((epochOfPeriod_eq_iff hdiv t k).mpr ⟨(Finset.mem_filter.mp ht).2.1,
            (Finset.mem_filter.mp ht).2.2.1⟩).symm ▸ hkk'))).1
    _ = _ := by simp

private lemma proxyAssignTypeCount_single_eq_zero {K T n m : ℕ} (I : AllocationInstance K n m)
    (hdiv : K ∣ T) (ω : Fin T → Fin n) (xtilde : Fin T → Fin K → Fin m → ℕ)
    (hxtilde : ∀ t : Fin T, ∀ k' : Fin K, epochOfPeriod K T hdiv t ≤ k' →
      IsFeasibleAssign I.allowed (ω t) (xtilde t k'))
    {k k' : Fin K} (hkk' : k ≤ k') {j : Fin n} {i : Fin m} (hi : i ∉ I.allowed j) :
    proxyAssignTypeCount K ω xtilde k k'.1 (k'.1 + 1) j i = 0 := by
  rw [proxyAssignTypeCount_single]; refine Finset.sum_eq_zero fun t ht ↦ ?_
  have ht' := (Finset.mem_filter.mp ht).2
  exact (isFeasibleAssign_iff.mp (hxtilde t k'
    (((epochOfPeriod_eq_iff hdiv t k).mpr ⟨ht'.1, ht'.2.1⟩).symm ▸ hkk'))).2 i (ht'.2.2.symm ▸ hi)

private lemma proxyAssignResCount_gt_eq {K T n m : ℕ} (ω : Fin T → Fin n)
    (xtilde : Fin T → Fin K → Fin m → ℕ) (k : Fin K) (hk : k.1 + 1 < K) (k' : Fin K)
    (i : Fin m) :
    proxyAssignResCount K xtilde k (k.1 + 1) (k'.1 + 1) i =
      ∑ k'' ∈ Finset.Icc ⟨k.1 + 1, hk⟩ k',
        ∑ j : Fin n, proxyAssignTypeCount K ω xtilde k k''.1 (k''.1 + 1) j i := by
  rw [proxyAssignResCount_eq_sum K ω, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [proxyAssignTypeCount_def, ← Finset.sum_filter]
  have hflt : Finset.univ.filter (fun k'' : Fin K ↦ k.1 + 1 ≤ k''.1 ∧ k''.1 < k'.1 + 1) =
      Finset.Icc ⟨k.1 + 1, hk⟩ k' := by
    ext k''; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc, Fin.le_def]
    omega
  rw [hflt]
  exact Finset.sum_congr rfl fun k'' _ ↦ (proxyAssignTypeCount_single ω xtilde k k'' j i).symm

private lemma sum_epochArrivalCount_le_epochLen {K T n : ℕ} (ω : Fin T → Fin n) (k : Fin K) :
    ∑ j : Fin n, epochArrivalCount K ω k j ≤ T / K := by
  simpa only [epochArrivalCount_def, add_mul, one_mul, Nat.add_sub_cancel_left] using
    sum_arrivalCount_le ω (k.1 * (T / K)) ((k.1 + 1) * (T / K))

private lemma proxyOfflinePlanCost_proxySingle {K n m T : ℕ} (I : AllocationInstance K n m)
    (ω : Fin T → Fin n) (xtilde : Fin T → Fin K → Fin m → ℕ) (k : Fin K) (hk : k.1 + 1 < K)
    (z : Fin m → ℕ) :
    proxyOfflinePlanCost I T ⟨k.1 + 1, hk⟩ z
        (fun k' j i ↦ proxyAssignTypeCount K ω xtilde k k'.1 (k'.1 + 1) j i) =
      (∑ j : Fin n, ∑ i : Fin m,
          I.cost j i * (proxyAssignTypeCount K ω xtilde k (k.1 + 1) K j i : ℝ)) +
        ((T / K : ℕ) : ℝ) * ∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k < k'),
          ∑ i : Fin m, (k'.1 + 1 : ℝ) * I.devCost k' i (((z i +
            proxyAssignResCount K xtilde k (k.1 + 1) (k'.1 + 1) i : ℕ) : ℝ) /
              (((k'.1 + 1) * (T / K) : ℕ) : ℝ)) := by
  have hfilt : Finset.univ.filter (fun k' : Fin K ↦ (⟨k.1 + 1, hk⟩ : Fin K) ≤ k') =
      Finset.univ.filter (fun k' : Fin K ↦ k < k') := by
    ext k'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  rw [proxyOfflinePlanCost_def, hfilt]; congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2; exact_mod_cast by
      rw [proxyAssignTypeCount_def, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_; split_ifs with h1 h2 h2
      · exact proxyAssignTypeCount_single ω xtilde k k' j i
      · exact absurd ⟨Nat.succ_le_of_lt (Fin.lt_def.mp h1), k'.2⟩ h2
      · exact absurd (Fin.lt_def.mpr h2.1) h1
      · rfl
  · congr 1; exact Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun i _ ↦
      by rw [proxyAssignResCount_gt_eq ω xtilde k hk k' i]

/-- Lemma 1 (`lem:unimplemented-costs-to-proxy-offline`): unimplemented future proxy costs in
epoch `k` lower-bound `proxyOfflineOpt` at epoch `k + 1` up to `O(K^2)` arrival-count gap and
rounding loss. -/
theorem unimplemented_costs_to_proxy_offline {K n m T : ℕ} (I : AllocationInstance K n m)
    (hdiv : K ∣ T) (ω : Fin T → Fin n) (xtilde : Fin T → Fin K → Fin m → ℕ)
    (x : Fin T → Fin m → ℕ)
    (hxtilde : ∀ t : Fin T, ∀ k' : Fin K, epochOfPeriod K T hdiv t ≤ k' →
      IsFeasibleAssign I.allowed (ω t) (xtilde t k'))
    (hx : ∀ t : Fin T, IsFeasibleAssign I.allowed (ω t) (x t))
    (k : Fin K) (hk : k.1 + 1 < K) :
    let kSucc : Fin K := ⟨k.1 + 1, hk⟩
    let C : ℝ := I.lipschitzBound * m + m * cMax I + 1
    proxyOfflineOpt I T ω kSucc (fun i ↦ resPeriodCount x 0 ((k.1 + 1) * (T / K)) i) -
      (C * (K : ℝ) ^ 2 * ∑ j : Fin n,
          |(epochArrivalCount K ω kSucc j : ℝ) - (epochArrivalCount K ω k j : ℝ)| +
        (n : ℝ) * C * (K : ℝ) ^ 2) ≤
      (∑ j : Fin n, ∑ i : Fin m,
          I.cost j i * (proxyAssignTypeCount K ω xtilde k (k.1 + 1) K j i : ℝ)) +
        ((T / K : ℕ) : ℝ) * ∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k < k'),
          ∑ i : Fin m, (k'.1 + 1 : ℝ) *
            I.devCost k' i
              (((resPeriodCount x 0 ((k.1 + 1) * (T / K)) i +
                  proxyAssignResCount K xtilde k (k.1 + 1) (k'.1 + 1) i : ℕ) : ℝ) /
                (((k'.1 + 1) * (T / K) : ℕ) : ℝ)) := by
  intro kSucc C
  let p (k' : Fin K) (j : Fin n) (i : Fin m) :=
    proxyAssignTypeCount K ω xtilde k k'.1 (k'.1 + 1) j i
  let z (i : Fin m) := resPeriodCount x 0 ((k.1 + 1) * (T / K)) i
  have hb := roundProxyPlan_bound I T kSucc z (fun i ↦ resPeriodCount_zero_le ω hx _ i)
    (epochArrivalCount K ω kSucc) (sum_epochArrivalCount_le_epochLen ω kSucc)
    (fun _ ↦ epochArrivalCount K ω k) (fun _ _ ↦ sum_epochArrivalCount_le_epochLen ω k) p
    (fun k' hk' j ↦ proxyAssignTypeCount_single_sum_le I hdiv ω xtilde hxtilde
      (le_trans (Nat.le_succ _) hk') j)
    (fun k' hk' j i hi ↦ proxyAssignTypeCount_single_eq_zero I hdiv ω xtilde hxtilde
      (le_trans (Nat.le_succ _) hk') hi)
  have hopt := proxyOfflineOpt_le_of_feasible I T ω kSucc z
    ((isFeasibleProxyOfflinePlan_iff I T ω kSucc _).mpr hb.1)
  have hcard : ((Finset.univ.filter (fun k' : Fin K ↦ kSucc ≤ k')).card : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_fin K)
  have hS : (∑ _k' ∈ Finset.univ.filter (fun k' : Fin K ↦ kSucc ≤ k'), ∑ j : Fin n,
      |(epochArrivalCount K ω kSucc j : ℝ) - (epochArrivalCount K ω k j : ℝ)|) ≤
      (K : ℝ) * ∑ j : Fin n,
        |(epochArrivalCount K ω kSucc j : ℝ) - (epochArrivalCount K ω k j : ℝ)| := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hC : 0 ≤ C := by
    dsimp only [C]; have := I.lipschitzBound_nonneg; have := cMax_nonneg I; positivity
  have hbnd := hb.2; rw [proxyOfflinePlanCost_proxySingle I ω xtilde k hk z] at hbnd
  have hmul : C * (K : ℝ) * ((n : ℝ) * (K : ℝ) + ∑ _k' ∈ Finset.univ.filter (fun k' : Fin K ↦
        kSucc ≤ k'), ∑ j : Fin n,
        |(epochArrivalCount K ω kSucc j : ℝ) - (epochArrivalCount K ω k j : ℝ)|) ≤
      C * (K : ℝ) ^ 2 * ∑ j : Fin n,
        |(epochArrivalCount K ω kSucc j : ℝ) - (epochArrivalCount K ω k j : ℝ)| +
      (n : ℝ) * C * (K : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hS)
      (mul_nonneg hC (Nat.cast_nonneg K))).trans_eq (by ring)
  linarith

/-! ### Multinomial variance and Jensen bounds -/

private lemma integrable_comp_arrivals {Ω : Type*} [MeasurableSpace Ω] {n T : ℕ}
    {P : Measure Ω} {p : Fin n → ℝ} {hp : IsProbDist p} {arr : Fin T → Ω → Fin n}
    (hind : iIndepFun arr P) (harr : ∀ t : Fin T,
      HasLaw (arr t) (TauCeti.Probability.categoricalMeasure (toStdSimplexNNReal hp)) P)
    (f : (Fin T → Fin n) → ℝ) : Integrable (fun s ↦ f (fun t ↦ arr t s)) P := by
  have := hind.isProbabilityMeasure
  have hne : Nonempty (Fin T → Fin n) := if hT : T = 0 then ⟨hT ▸ Fin.elim0⟩ else
    ⟨fun _ ↦ ⟨0, Nat.pos_of_ne_zero fun h ↦ by subst h; have hs := hp.sum_eq_one; simp at hs⟩⟩
  exact Integrable.of_bound ((measurable_of_finite f).comp_aemeasurable
    (aemeasurable_pi_iff.mpr fun t ↦ (harr t).aemeasurable)).aestronglyMeasurable
    ((Finset.univ.sup' Finset.univ_nonempty fun ω ↦ ‖f ω‖₊ : ℝ≥0) : ℝ)
    (Filter.Eventually.of_forall fun _ ↦ by
      exact_mod_cast Finset.le_sup' (fun ω ↦ ‖f ω‖₊) (Finset.mem_univ _))

private lemma epochIndexSet_card {K T : ℕ} (hdiv : K ∣ T) (k : Fin K) :
    (Finset.univ.filter fun t : Fin T ↦
      k.1 * (T / K) ≤ t.1 ∧ t.1 < (k.1 + 1) * (T / K)).card = T / K := by
  have hle : (k.1 + 1) * (T / K) ≤ T :=
    (Nat.mul_le_mul_right _ k.2).trans_eq (Nat.mul_div_cancel' hdiv)
  have him : Finset.image Fin.val (Finset.univ.filter fun t : Fin T ↦
        k.1 * (T / K) ≤ t.1 ∧ t.1 < (k.1 + 1) * (T / K)) =
      Finset.Ico (k.1 * (T / K)) ((k.1 + 1) * (T / K)) := by
    ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Ico]
    exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ht, fun ⟨h1, h2⟩ ↦ ⟨⟨x, lt_of_lt_of_le h2 hle⟩, ⟨h1, h2⟩, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, him, Nat.card_Ico,
    add_mul, one_mul, Nat.add_sub_cancel_left]

/-- Multinomial variance + Jensen bound for single-epoch arrival counts around `(T / K) * p j`. -/
theorem integral_abs_epochArrivalCount_sub_mean_le {Ω : Type*} [MeasurableSpace Ω]
    {K T n : ℕ} (hdiv : K ∣ T) {P : Measure Ω} {p : Fin n → ℝ} (hp : IsProbDist p)
    {arr : Fin T → Ω → Fin n} (hind : iIndepFun arr P)
    (harr : ∀ t : Fin T,
      HasLaw (arr t) (TauCeti.Probability.categoricalMeasure (toStdSimplexNNReal hp)) P)
    (k : Fin K) (j : Fin n) :
    ∫ s, |(epochArrivalCount K (fun t ↦ arr t s) k j : ℝ) - ((T / K : ℕ) : ℝ) * p j| ∂P ≤
      Real.sqrt ((T / K : ℕ) : ℝ) := by
  have := hind.isProbabilityMeasure
  let sK := Finset.univ.filter fun t : Fin T ↦ k.1 * (T / K) ≤ t.1 ∧ t.1 < (k.1 + 1) * (T / K)
  let Φ : Ω → (Fin n → ℕ) := fun s j' ↦ epochArrivalCount K (fun t ↦ arr t s) k j'
  have hLawVec : HasLaw Φ
      (TauCeti.Probability.multinomialMeasure (T / K) (toStdSimplexNNReal hp)) P := by
    have h0 := hind.hasLaw_card_filter_multinomialMeasure harr sK
    rw [epochIndexSet_card hdiv k] at h0
    refine h0.congr (Filter.Eventually.of_forall fun s ↦ ?_); ext j'
    simp only [Φ, epochArrivalCount_def, arrivalCount_def, sK, Finset.filter_filter]
    congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  let g : (Fin n → ℕ) → ℝ := fun v ↦ (v j : ℝ)
  have hg_meas : Measurable g :=
    (measurable_of_countable (fun m : ℕ ↦ (m : ℝ))).comp (measurable_pi_apply j)
  have hmean : ∫ s, g (Φ s) ∂P = ((T / K : ℕ) : ℝ) * p j := by
    rw [← integral_map hLawVec.aemeasurable hg_meas.aestronglyMeasurable, hLawVec.map_eq,
      TauCeti.Probability.integral_cast_apply_multinomialMeasure, toStdSimplexNNReal_weights]
  have hvar : Var[fun s ↦ g (Φ s); P] ≤ ((T / K : ℕ) : ℝ) := by
    have hv := variance_map hg_meas.aemeasurable hLawVec.aemeasurable
    rw [hLawVec.map_eq] at hv; change Var[g ∘ Φ; P] ≤ _
    rw [← hv, ← ProbabilityTheory.covariance_self hg_meas.aemeasurable,
      TauCeti.Probability.covariance_cast_apply_multinomialMeasure, toStdSimplexNNReal_weights]
    have hp0 := hp.nonneg j
    have hp1 : p j ≤ 1 :=
      (Finset.single_le_sum (fun j' _ ↦ hp.nonneg j') (Finset.mem_univ j)).trans_eq hp.sum_eq_one
    split_ifs with hj
    · exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by nlinarith)
    · exact absurd rfl hj
  have hJ := (Even.convexOn_pow (by decide : Even 2) :
      ConvexOn ℝ Set.univ fun x : ℝ ↦ x ^ 2).map_integral_le (continuous_pow 2).continuousOn
      isClosed_univ (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)
      (integrable_comp_arrivals hind harr fun ω ↦
        |(epochArrivalCount K ω k j : ℝ) - ((T / K : ℕ) : ℝ) * p j|)
      (integrable_comp_arrivals hind harr fun ω ↦
        |(epochArrivalCount K ω k j : ℝ) - ((T / K : ℕ) : ℝ) * p j| ^ 2)
  have hZ2 : ∫ s, |g (Φ s) - ((T / K : ℕ) : ℝ) * p j| ^ 2 ∂P = Var[fun s ↦ g (Φ s); P] := by
    simp only [sq_abs, ← hmean]
    exact (ProbabilityTheory.variance_eq_integral
      (hg_meas.comp_aemeasurable hLawVec.aemeasurable)).symm
  exact Real.le_sqrt_of_sq_le (hJ.trans (hZ2 ▸ hvar))

/-- Expected absolute difference between arrival counts of type `j` in two epochs `k₁, k₂`. -/
theorem integral_abs_epochArrivalCount_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {K T n : ℕ} (hdiv : K ∣ T) {P : Measure Ω} {p : Fin n → ℝ} (hp : IsProbDist p)
    {arr : Fin T → Ω → Fin n} (hind : iIndepFun arr P)
    (harr : ∀ t : Fin T,
      HasLaw (arr t) (TauCeti.Probability.categoricalMeasure (toStdSimplexNNReal hp)) P)
    (k₁ k₂ : Fin K) (j : Fin n) :
    ∫ s, |(epochArrivalCount K (fun t ↦ arr t s) k₁ j : ℝ) -
        (epochArrivalCount K (fun t ↦ arr t s) k₂ j : ℝ)| ∂P ≤
      2 * Real.sqrt ((T / K : ℕ) : ℝ) := by
  let μ := ((T / K : ℕ) : ℝ) * p j
  have hi := integrable_comp_arrivals hind harr
  have h1 := hi fun ω ↦ |(epochArrivalCount K ω k₁ j : ℝ) - μ|
  have h2 := hi fun ω ↦ |(epochArrivalCount K ω k₂ j : ℝ) - μ|
  have hd := hi fun ω ↦ |(epochArrivalCount K ω k₁ j : ℝ) - (epochArrivalCount K ω k₂ j : ℝ)|
  have hm := (integral_mono hd (h1.add h2) fun s ↦ by
    dsimp only [Pi.add_apply]; simpa only [abs_sub_comm μ _] using abs_sub_le _ μ _).trans_eq
    (integral_add h1 h2)
  exact hm.trans ((add_le_add (integral_abs_epochArrivalCount_sub_mean_le hdiv hp hind harr k₁ j)
    (integral_abs_epochArrivalCount_sub_mean_le hdiv hp hind harr k₂ j)).trans_eq (by ring))

private lemma integral_scale_sum_abs_add {Ω : Type*} [MeasurableSpace Ω] {K T n : ℕ}
    (hdiv : K ∣ T) {P : Measure Ω} {p : Fin n → ℝ} (hp : IsProbDist p)
    {arr : Fin T → Ω → Fin n} (hind : iIndepFun arr P) (harr : ∀ t : Fin T,
      HasLaw (arr t) (TauCeti.Probability.categoricalMeasure (toStdSimplexNNReal hp)) P)
    {c b : ℝ} (hc : 0 ≤ c) (k₁ k₂ : Fin K) :
    ∫ s, (c * ∑ j : Fin n, |(epochArrivalCount K (fun t ↦ arr t s) k₁ j : ℝ) -
      (epochArrivalCount K (fun t ↦ arr t s) k₂ j : ℝ)| + b) ∂P ≤
      c * (2 * (n : ℝ) * Real.sqrt ((T / K : ℕ) : ℝ)) + b := by
  have := hind.isProbabilityMeasure
  have hi := integrable_comp_arrivals hind harr
  have hint := hi fun ω ↦ ∑ j : Fin n,
    |(epochArrivalCount K ω k₁ j : ℝ) - (epochArrivalCount K ω k₂ j : ℝ)|
  have hsum : (∫ s, ∑ j : Fin n, |(epochArrivalCount K (fun t ↦ arr t s) k₁ j : ℝ) -
      (epochArrivalCount K (fun t ↦ arr t s) k₂ j : ℝ)| ∂P) ≤
      2 * (n : ℝ) * Real.sqrt ((T / K : ℕ) : ℝ) := by
    rw [integral_finsetSum Finset.univ fun j _ ↦
      hi fun ω ↦ |(epochArrivalCount K ω k₁ j : ℝ) - (epochArrivalCount K ω k₂ j : ℝ)|]
    exact (Finset.sum_le_sum fun j _ ↦
      integral_abs_epochArrivalCount_sub_le hdiv hp hind harr k₁ k₂ j).trans_eq (by simp; ring)
  rw [integral_add (hint.const_mul c) (integrable_const b), integral_const_mul,
    integral_const, smul_eq_mul, probReal_univ, one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hsum hc) le_rfl

/-! ### Lemmas 2 and 3 (`lem:alg-costs-vs-proxy-regret`, `lem:proxy-cost-epoch-1`) -/

private lemma scale_pow_sqrt_bound {K T n e : ℕ} {C : ℝ} (hC : 0 ≤ C) (hdiv : K ∣ T)
    (hK : 0 < K) (hT : 0 < T) :
    2 * (n : ℝ) * C * ((K : ℝ) ^ (e + 1) * Real.sqrt ((T / K : ℕ) : ℝ)) +
        (n : ℝ) * C * (K : ℝ) ^ (e + 1) ≤
      3 * (n : ℝ) * C * (K : ℝ) ^ ((e : ℝ) + 1 / 2) * Real.sqrt (T : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hKT : (K : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.le_of_dvd hT hdiv
  have hdiv_cast : ((T / K : ℕ) : ℝ) = (T : ℝ) / (K : ℝ) := by
    have hKM : (K : ℝ) * ((T / K : ℕ) : ℝ) = (T : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdiv
    field_simp; linarith
  have he : (K : ℝ) ^ ((e : ℝ) + 1 / 2) = (K : ℝ) ^ e * Real.sqrt (K : ℝ) := by
    rw [Real.rpow_add hKpos, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hsq := Real.mul_self_sqrt hKpos.le
  have hs_div : Real.sqrt (K : ℝ) * Real.sqrt ((T : ℝ) / (K : ℝ)) = Real.sqrt (T : ℝ) := by
    rw [← Real.sqrt_mul hKpos.le, mul_div_cancel₀ _ hKpos.ne']
  have h1 : (K : ℝ) ^ (e + 1) * Real.sqrt ((T / K : ℕ) : ℝ) =
      (K : ℝ) ^ ((e : ℝ) + 1 / 2) * Real.sqrt (T : ℝ) := by
    rw [hdiv_cast, he, pow_succ, ← hs_div]; nth_rw 2 [← hsq]; ring
  have h2 : (K : ℝ) ^ (e + 1) ≤ (K : ℝ) ^ ((e : ℝ) + 1 / 2) * Real.sqrt (T : ℝ) := by
    rw [he, pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hsq.symm.trans_le (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt hKT) (Real.sqrt_nonneg _))) (by positivity)
  rw [h1]; have : (n : ℝ) * C * (K : ℝ) ^ (e + 1) ≤
    (n : ℝ) * C * ((K : ℝ) ^ ((e : ℝ) + 1 / 2) * Real.sqrt (T : ℝ)) := by gcongr
  linarith

private lemma proxyOfflineOpt_zero {K n m : ℕ} (I : AllocationInstance K n m)
    (ω : Fin 0 → Fin n) (k : Fin K) : proxyOfflineOpt I 0 ω k 0 = 0 := by
  have him : (proxyOfflinePlanCost I 0 k 0 '' {Z | IsFeasibleProxyOfflinePlan I 0 ω k Z}) =
      {0} := by
    ext r; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, fun hr ↦ ⟨0, by simp, by subst hr; simp [proxyOfflinePlanCost_def]⟩⟩
    rintro ⟨Z, hZ, rfl⟩; rw [isFeasibleProxyOfflinePlan_iff] at hZ
    have hZ0 (k' : Fin K) (hk' : k ≤ k') (j i) : Z k' j i = 0 := by
      have hle := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
        (hZ.1 k' hk' j)
      simp [epochArrivalCount_def, arrivalCount_def] at hle; omega
    simp [proxyOfflinePlanCost_def, Finset.sum_eq_zero fun k' hk' ↦
      hZ0 k' (Finset.mem_filter.mp hk').2 _ _]
  rw [proxyOfflineOpt_def, him, csInf_singleton]

private lemma offlineOpt_zero {K n m : ℕ} (I : AllocationInstance K n m)
    (ω : Fin 0 → Fin n) : offlineOpt I 0 ω = 0 := by
  obtain ⟨Z, hZ, hcost⟩ := exists_isMinOn_offlineOpt I 0 ω
  rw [← hcost, epochPlanTotalCost_def]; rw [isFeasibleOfflinePlan_iff] at hZ
  have hZ0 (k j i) : Z k j i = 0 := by
    have hle := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
      (hZ.1 k j)
    simp [epochArrivalCount_def, arrivalCount_def] at hle; omega
  simp [hZ0]

private lemma sum_shift_succ_fin {K : ℕ} (hK : 0 < K) (F : Fin K → ℝ) :
    (∑ k : Fin K, if hk : k.1 + 1 < K then F ⟨k.1 + 1, hk⟩ else 0) + F ⟨0, hK⟩ =
      ∑ k' : Fin K, F k' := by
  obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have h1 : (∑ k : Fin K', if hk : k.castSucc.1 + 1 < K' + 1 then
      F ⟨k.castSucc.1 + 1, hk⟩ else 0) = ∑ k : Fin K', F k.succ :=
    Finset.sum_congr rfl fun k _ ↦ by
      have hk : k.castSucc.1 + 1 < K' + 1 := Nat.succ_lt_succ k.2
      simp only [hk, ↓reduceDIte]; rfl
  have hlast : (if hk : (Fin.last K').1 + 1 < K' + 1 then
      F ⟨(Fin.last K').1 + 1, hk⟩ else 0) = 0 :=
    dite_eq_right_iff.mpr fun h ↦ absurd h (by simp)
  rw [h1, hlast]; change _ + 0 + F 0 = _; ring

/-- Lemma 2 (`lem:alg-costs-vs-proxy-regret`): expected algorithm cost bounded by epoch-0 proxy
offline optimum, sum of expected proxy regrets, and `O(K^{5/2} √T)`. -/
theorem alg_costs_vs_proxy_regret {Ω : Type*} [MeasurableSpace Ω] {K n m T : ℕ}
    (I : AllocationInstance K n m) (hdiv : K ∣ T) (hK : 0 < K)
    {P : Measure Ω} {p : Fin n → ℝ} (hp : IsProbDist p) {arr : Fin T → Ω → Fin n}
    (hind : iIndepFun arr P) (harr : ∀ t : Fin T,
      HasLaw (arr t) (TauCeti.Probability.categoricalMeasure (toStdSimplexNNReal hp)) P)
    (xtilde : (Fin T → Fin n) → Fin T → Fin K → Fin m → ℕ)
    (x : (Fin T → Fin n) → Fin T → Fin m → ℕ)
    (hxtilde : ∀ ω t k', epochOfPeriod K T hdiv t ≤ k' →
      IsFeasibleAssign I.allowed (ω t) (xtilde ω t k'))
    (hx_eq : ∀ ω t, x ω t = xtilde ω t (epochOfPeriod K T hdiv t)) :
    let C : ℝ := I.lipschitzBound * m + m * cMax I + 1
    ∫ s, totalCost I T (fun t ↦ arr t s) (x (fun t ↦ arr t s)) ∂P ≤
      ∫ s, proxyOfflineOpt I T (fun t ↦ arr t s) ⟨0, hK⟩ 0 ∂P +
        (∑ k : Fin K, ∫ s, proxyRegret I T (fun t ↦ arr t s)
          (xtilde (fun t ↦ arr t s)) (x (fun t ↦ arr t s)) k ∂P) +
        3 * (n : ℝ) * C * (K : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt (T : ℝ) := by
  intro C; by_cases hT : T = 0
  · subst hT; have hreg0 (ω k) : proxyRegret I 0 ω (xtilde ω) (x ω) k = 0 := by
      have hz : (fun i ↦ resPeriodCount (x ω) 0 (k.1 * (0 / K)) i) = 0 :=
        funext fun i ↦ by simp [resPeriodCount_def]
      rw [proxyRegret_def, hz, proxyOnlineCost_def, proxyOfflineOpt_zero]
      simp [proxyAssignTypeCount_def]
    simp [totalCost_def, typePeriodCount_def, proxyOfflineOpt_zero, hreg0]
  · have hTpos : 0 < T := Nat.pos_of_ne_zero hT
    let Δ (ω : Fin T → Fin n) (k : Fin K) (hk : k.1 + 1 < K) : ℝ :=
      C * (K : ℝ) ^ 2 * ∑ j : Fin n, |(epochArrivalCount K ω ⟨k.1 + 1, hk⟩ j : ℝ) -
        (epochArrivalCount K ω k j : ℝ)| + (n : ℝ) * C * (K : ℝ) ^ 2
    have hpath (ω : Fin T → Fin n) : totalCost I T ω (x ω) ≤ proxyOfflineOpt I T ω ⟨0, hK⟩ 0 +
        (∑ k : Fin K, proxyRegret I T ω (xtilde ω) (x ω) k) +
        ∑ k : Fin K, if hk : k.1 + 1 < K then Δ ω k hk else 0 := by
      have hx_feas (t : Fin T) : IsFeasibleAssign I.allowed (ω t) (x ω t) :=
        (hx_eq ω t) ▸ hxtilde ω t _ le_rfl
      have hdecomp := alg_costs_to_proxy_costs I hdiv ω (xtilde ω) (hx_eq ω)
      let z (k : Fin K) (i : Fin m) : ℕ := resPeriodCount (x ω) 0 (k.1 * (T / K)) i
      have hz0 : z ⟨0, hK⟩ = 0 := funext fun i ↦ by simp [z, resPeriodCount_def]
      let rem (k : Fin K) : ℝ :=
        (∑ j : Fin n, ∑ i : Fin m, I.cost j i *
          (proxyAssignTypeCount K ω (xtilde ω) k (k.1 + 1) K j i : ℝ)) +
        ((T / K : ℕ) : ℝ) * ∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k < k'), ∑ i : Fin m,
          (k'.1 + 1 : ℝ) * I.devCost k' i (((resPeriodCount (x ω) 0 ((k.1 + 1) * (T / K)) i +
            proxyAssignResCount K (xtilde ω) k (k.1 + 1) (k'.1 + 1) i : ℕ) : ℝ) /
            (((k'.1 + 1) * (T / K) : ℕ) : ℝ))
      have hsub_lb : (∑ k : Fin K, if hk : k.1 + 1 < K then
            proxyOfflineOpt I T ω ⟨k.1 + 1, hk⟩ (z ⟨k.1 + 1, hk⟩) else 0) -
          (∑ k : Fin K, if hk : k.1 + 1 < K then Δ ω k hk else 0) ≤ ∑ k : Fin K, rem k := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun k _ ↦ ?_
        by_cases hk : k.1 + 1 < K
        · simp only [hk, ↓reduceDIte, rem]
          exact unimplemented_costs_to_proxy_offline I hdiv ω (xtilde ω) (x ω)
            (hxtilde ω) hx_feas k hk
        · simp only [hk, ↓reduceDIte, sub_self, rem]
          have h1 (j i) : proxyAssignTypeCount K ω (xtilde ω) k (k.1 + 1) K j i = 0 := by
            rw [proxyAssignTypeCount_def]; exact Finset.sum_eq_zero fun k' _ ↦
              ite_eq_right_iff.mpr fun ⟨ha, _⟩ ↦ absurd (ha.trans_lt k'.2) hk
          have h2 : Finset.univ.filter (fun k' : Fin K ↦ k < k') = ∅ := by
            ext k'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]; intro (h : k.1 < k'.1); omega
          simp [h1, h2]
      dsimp only [rem] at hsub_lb; rw [Finset.sum_add_distrib] at hsub_lb
      have htele := sum_shift_succ_fin hK (fun k ↦ proxyOfflineOpt I T ω k (z k))
      rw [hz0] at htele; simp_rw [proxyRegret_def]; rw [Finset.sum_sub_distrib]; linarith
    have hi := integrable_comp_arrivals hind harr
    have hint_off := hi fun ω ↦ proxyOfflineOpt I T ω ⟨0, hK⟩ 0
    have hint_reg (k : Fin K) := hi fun ω ↦ proxyRegret I T ω (xtilde ω) (x ω) k
    have hint_Δ (k : Fin K) := hi fun ω ↦ if hk : k.1 + 1 < K then Δ ω k hk else 0
    have hint_mono := integral_mono (hi fun ω ↦ totalCost I T ω (x ω))
      ((hint_off.add (integrable_finsetSum Finset.univ fun k _ ↦ hint_reg k)).add
        (integrable_finsetSum Finset.univ fun k _ ↦ hint_Δ k)) fun s ↦ hpath (fun t ↦ arr t s)
    have hadd1 := integral_add
      (hint_off.add (integrable_finsetSum Finset.univ fun k _ ↦ hint_reg k))
      (integrable_finsetSum Finset.univ fun k _ ↦ hint_Δ k)
    have hadd2 := integral_add hint_off (integrable_finsetSum Finset.univ fun k _ ↦ hint_reg k)
    dsimp only [Pi.add_apply] at hint_mono hadd1 hadd2
    rw [hadd1, hadd2, integral_finsetSum Finset.univ fun k _ ↦ hint_reg k,
      integral_finsetSum Finset.univ fun k _ ↦ hint_Δ k] at hint_mono
    have hC_nn : 0 ≤ C := by
      dsimp only [C]; have := I.lipschitzBound_nonneg; have := cMax_nonneg I; positivity
    have hΔ_bnd (k : Fin K) :
        (∫ s, (if hk : k.1 + 1 < K then Δ (fun t ↦ arr t s) k hk else 0) ∂P) ≤
        2 * (n : ℝ) * C * (K : ℝ) ^ 2 * Real.sqrt ((T / K : ℕ) : ℝ) +
          (n : ℝ) * C * (K : ℝ) ^ 2 := by
      by_cases hk : k.1 + 1 < K
      · simp only [hk, ↓reduceDIte, Δ]
        exact (integral_scale_sum_abs_add hdiv hp hind harr (by positivity)
          ⟨k.1 + 1, hk⟩ k).trans_eq (by ring)
      · simp only [hk, ↓reduceDIte, integral_zero]; positivity
    have hpow := scale_pow_sqrt_bound (n := n) (e := 2) hC_nn hdiv hK hTpos; norm_num at hpow
    have hsum_Δ :
        (∑ k : Fin K, ∫ s, (if hk : k.1 + 1 < K then Δ (fun t ↦ arr t s) k hk else 0) ∂P) ≤
        3 * (n : ℝ) * C * (K : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt (T : ℝ) :=
      ((Finset.sum_le_sum fun k _ ↦ hΔ_bnd k).trans_eq (by simp; ring)).trans hpow
    linarith

/-- Lemma 3 (`lem:proxy-cost-epoch-1`): expected epoch-0 proxy offline optimum bounded by
expected offline optimum plus `O(K^{3/2} √T)`. -/
theorem proxy_cost_epoch_1 {Ω : Type*} [MeasurableSpace Ω] {K n m T : ℕ}
    (I : AllocationInstance K n m) (hdiv : K ∣ T) (hK : 0 < K)
    {P : Measure Ω} {p : Fin n → ℝ} (hp : IsProbDist p) {arr : Fin T → Ω → Fin n}
    (hind : iIndepFun arr P) (harr : ∀ t : Fin T,
      HasLaw (arr t) (TauCeti.Probability.categoricalMeasure (toStdSimplexNNReal hp)) P) :
    let C : ℝ := I.lipschitzBound * m + m * cMax I + 1
    ∫ s, proxyOfflineOpt I T (fun t ↦ arr t s) ⟨0, hK⟩ 0 ∂P ≤
      ∫ s, offlineOpt I T (fun t ↦ arr t s) ∂P +
        3 * (n : ℝ) * C * (K : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (T : ℝ) := by
  intro C; by_cases hT : T = 0
  · subst hT; simp [proxyOfflineOpt_zero, offlineOpt_zero]
  · have hTpos : 0 < T := Nat.pos_of_ne_zero hT
    let k0 : Fin K := ⟨0, hK⟩
    let Δk (k : Fin K) (ω : Fin T → Fin n) : ℝ := C * (K : ℝ) * ∑ j : Fin n,
      |(epochArrivalCount K ω k0 j : ℝ) - (epochArrivalCount K ω k j : ℝ)| +
        (n : ℝ) * C * (K : ℝ)
    have hpath (ω : Fin T → Fin n) :
        proxyOfflineOpt I T ω k0 0 ≤ offlineOpt I T ω + ∑ k : Fin K, Δk k ω := by
      obtain ⟨Zoff, hZoff_feas, hZoff_cost⟩ := exists_isMinOn_offlineOpt I T ω
      rw [isFeasibleOfflinePlan_iff] at hZoff_feas
      have hb := roundProxyPlan_bound I T k0 0 (fun _ ↦ Nat.zero_le _)
        (epochArrivalCount K ω k0) (sum_epochArrivalCount_le_epochLen ω k0)
        (epochArrivalCount K ω) (fun k' _ ↦ sum_epochArrivalCount_le_epochLen ω k')
        Zoff (fun k' _ j ↦ hZoff_feas.1 k' j) (fun k' _ j i hi ↦ hZoff_feas.2 k' j i hi)
      have hopt := proxyOfflineOpt_le_of_feasible I T ω k0 0
        ((isFeasibleProxyOfflinePlan_iff I T ω k0 _).mpr hb.1)
      have hfilt_univ : Finset.univ.filter (fun k' : Fin K ↦ k0 ≤ k') = Finset.univ := by
        ext k'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def, k0]
        exact Nat.zero_le _
      have hcost_eq : proxyOfflinePlanCost I T k0 0 Zoff = epochPlanTotalCost I T Zoff := by
        rw [proxyOfflinePlanCost_def, epochPlanTotalCost_def, hfilt_univ]; congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          push_cast; rfl
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k' _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hIcc : Finset.Icc k0 k' = Finset.univ.filter (fun k'' : Fin K ↦ k''.1 ≤ k'.1) := by
            ext k''; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ, true_and,
              Fin.le_def, k0]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.zero_le _, h⟩⟩
          rw [← mul_assoc, show ((T / K : ℕ) : ℝ) * (k'.1 + 1 : ℝ) =
            (((k'.1 + 1) * (T / K) : ℕ) : ℝ) by push_cast; ring, hIcc, Finset.sum_filter]
          simp only [Pi.zero_apply, Nat.zero_add, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
      have hbnd := hb.2; rw [hfilt_univ, hcost_eq, hZoff_cost] at hbnd
      have hΔ_eq : C * (K : ℝ) * ((n : ℝ) * (K : ℝ) + ∑ k', ∑ j,
          |(epochArrivalCount K ω k0 j : ℝ) - (epochArrivalCount K ω k' j : ℝ)|) =
          ∑ k : Fin K, Δk k ω := by
        simp only [Δk, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; rw [mul_add]; simp_rw [Finset.mul_sum]; ring
      linarith
    have hi := integrable_comp_arrivals hind harr
    have hint_off := hi fun ω ↦ offlineOpt I T ω
    have hint_Δ (k : Fin K) := hi (Δk k)
    have hmono := integral_mono (hi fun ω ↦ proxyOfflineOpt I T ω k0 0)
      (hint_off.add (integrable_finsetSum Finset.univ fun k _ ↦ hint_Δ k))
      fun s ↦ hpath (fun t ↦ arr t s)
    have hadd := integral_add hint_off (integrable_finsetSum Finset.univ fun k _ ↦ hint_Δ k)
    dsimp only [Pi.add_apply] at hmono hadd
    rw [hadd, integral_finsetSum Finset.univ fun k _ ↦ hint_Δ k] at hmono
    have hC_pos : 0 ≤ C := by
      dsimp only [C]; have := I.lipschitzBound_nonneg; have := cMax_nonneg I; positivity
    have hpow := scale_pow_sqrt_bound (n := n) (e := 1) hC_pos hdiv hK hTpos; norm_num at hpow
    have hΔ_int : (∑ k : Fin K, ∫ s, Δk k (fun t ↦ arr t s) ∂P) ≤
        3 * (n : ℝ) * C * (K : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (T : ℝ) :=
      ((Finset.sum_le_sum fun k _ ↦ integral_scale_sum_abs_add hdiv hp hind harr
        (by positivity) k0 k).trans_eq (by simp; ring)).trans hpow
    linarith

end Papers.arxiv_2412_12321
