module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jayanth Bhargav, Mahsa Ghasemi, Shreyas Sundaram, "Optimal Sensor and Actuator Selection for
   Factored Markov Decision Processes: Complexity, Approximability and Algorithms", arXiv:2407.07310
   (v3), https://arxiv.org/abs/2407.07310. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Papers.arxiv_2407_07310.BellmanDecoder

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Product Distributions, Observation-Space Maps, and Equivalence Invariance

Provides finite product probability mass functions (`piPMF`, `prodPMF`), observation and action
history transformations (`mapObsHistory`, `mapActObsHistory`, `mapHistoryPolicy`), observation
dominance (`optPolicyReturn_le_of_map`), and simultaneous `(S, A, O)` equivalence invariance
(`policyReturn_map_equiv`, `optPolicyReturn_congr_equiv`) for `arXiv:2407.07310v3`.

## Main declarations

* `Papers.arxiv_2407_07310.piPMF`, `Papers.arxiv_2407_07310.prodPMF`
* `Papers.arxiv_2407_07310.mapObsHistory`, `Papers.arxiv_2407_07310.mapActObsHistory`,
  `Papers.arxiv_2407_07310.mapHistoryPolicy`
* `Papers.arxiv_2407_07310.optPolicyReturn_le_of_map`
* `Papers.arxiv_2407_07310.policyReturn_map_equiv`
* `Papers.arxiv_2407_07310.optPolicyReturn_congr_equiv`
* `Papers.arxiv_2407_07310.truncatedReturn_bind`

## Source correspondence

* `main.tex` (`arXiv:2407.07310v3`, Sections 2–3 and
  Appendices B–C):
  product transition kernels $\mathcal{T}(\mathbf{s}' \mid \mathbf{s}, \mathbf{a}) =
  \prod_{i=1}^N \mathcal{T}_i(s_i' \mid s_i, a_i)$, joint sensor observations
  $y_\Gamma(t) = \{o_i(t) \mid \omega_i \in \Gamma\}$, and monotonicity of $V_\Gamma^*$ in $\Gamma$.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_07310

open scoped BigOperators ENNReal NNReal Topology
open Filter ProbabilityTheory

universe u

private lemma pmf_map_eq_bind_pd {α β : Type*} (p : PMF α) (f : α → β) :
    p.map f = p.bind (fun a ↦ PMF.pure (f a)) := rfl

private lemma pmf_bind_const_pd {α β : Type*} (p : PMF α) (q : PMF β) :
    p.bind (fun _ ↦ q) = q := by
  ext b
  rw [PMF.bind_apply, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

private lemma toReal_bind_fintype_pd {α β : Type*} [Fintype α]
    (p : PMF α) (f : α → PMF β) (b : β) :
    ((p.bind f) b).toReal = ∑ a : α, (p a).toReal * (f a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
  · intro a _
    exact ENNReal.mul_ne_top (p.apply_ne_top a) ((f a).apply_ne_top b)

section ProductDistributions

/-- Independent finite product probability mass function `∏ i, p i (x i)`. -/
noncomputable def piPMF {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) : PMF (∀ i, α i) :=
  ⟨fun x ↦ ∏ i, p i (x i), by
    have hsum : (∑ x : ∀ i, α i, ∏ i, p i (x i)) = 1 := by
      rw [← Fintype.prod_sum]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have hp := (p i).tsum_coe
      rwa [tsum_fintype] at hp
    simpa [← hsum] using hasSum_fintype (fun x : ∀ i, α i ↦ ∏ i, p i (x i))⟩

lemma piPMF_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) :
    piPMF p = ⟨fun x ↦ ∏ i, p i (x i), by
      have hsum : (∑ x : ∀ i, α i, ∏ i, p i (x i)) = 1 := by
        rw [← Fintype.prod_sum]
        refine Finset.prod_eq_one fun i _ ↦ ?_
        have hp := (p i).tsum_coe
        rwa [tsum_fintype] at hp
      simpa [← hsum] using hasSum_fintype (fun x : ∀ i, α i ↦ ∏ i, p i (x i))⟩ := rfl

@[simp, grind =]
lemma piPMF_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (x : ∀ i, α i) :
    piPMF p x = ∏ i, p i (x i) := rfl

lemma toReal_piPMF_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (x : ∀ i, α i) :
    (piPMF p x).toReal = ∏ i, (p i (x i)).toReal := by
  simp [ENNReal.toReal_prod]

@[grind =]
lemma mem_support_piPMF_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (x : ∀ i, α i) :
    x ∈ (piPMF p).support ↔ ∀ i, x i ∈ (p i).support := by
  simp only [PMF.mem_support_iff, piPMF_apply, ne_eq, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and, not_exists]

/-- Expected value of a product function under `piPMF` factors across coordinates. -/
lemma sum_toReal_piPMF_mul_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (f : ∀ i, α i → ℝ) :
    (∑ x : ∀ i, α i, (piPMF p x).toReal * ∏ i, f i (x i)) =
      ∏ i, ∑ a : α i, (p i a).toReal * f i a := by
  simp only [toReal_piPMF_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i a ↦ (p i a).toReal * f i a).symm

/-- Product of two probability mass functions on `S₁ × S₂`. -/
noncomputable def prodPMF {S₁ S₂ : Type*} (p : PMF S₁) (q : PMF S₂) : PMF (S₁ × S₂) :=
  p.bind fun s₁ ↦ q.map fun s₂ ↦ (s₁, s₂)

lemma prodPMF_def {S₁ S₂ : Type*} (p : PMF S₁) (q : PMF S₂) :
    prodPMF p q = p.bind fun s₁ ↦ q.map fun s₂ ↦ (s₁, s₂) := rfl

@[simp, grind =]
lemma prodPMF_apply {S₁ S₂ : Type*}
    (p : PMF S₁) (q : PMF S₂) (s₁ : S₁) (s₂ : S₂) :
    prodPMF p q (s₁, s₂) = p s₁ * q s₂ := by
  classical
  rw [prodPMF_def, PMF.bind_apply, tsum_eq_single s₁]
  · simp [PMF.map_apply]
  · intro x hx
    have h0 : (q.map fun s₂ ↦ (x, s₂)) (s₁, s₂) = 0 := by
      simp [PMF.map_apply, Ne.symm hx]
    simp [h0]

@[grind =]
lemma mem_support_prodPMF_iff {S₁ S₂ : Type*}
    (p : PMF S₁) (q : PMF S₂) (s : S₁ × S₂) :
    s ∈ (prodPMF p q).support ↔ s.1 ∈ p.support ∧ s.2 ∈ q.support := by
  rcases s with ⟨s₁, s₂⟩
  simp only [PMF.mem_support_iff, prodPMF_apply, ne_eq, mul_eq_zero, not_or]

lemma toReal_prodPMF_apply {S₁ S₂ : Type*}
    (p : PMF S₁) (q : PMF S₂) (s₁ : S₁) (s₂ : S₂) :
    (prodPMF p q (s₁, s₂)).toReal = (p s₁).toReal * (q s₂).toReal := by
  rw [prodPMF_apply, ENNReal.toReal_mul]

lemma bind_prodPMF_const_right {S₁ S₂ : Type*}
    (b₁ : PMF S₁) (P₁ : S₁ → PMF S₁) (q : PMF S₂)
    (hstay : b₁.bind P₁ = b₁) :
    (b₁.bind fun s₁ ↦ prodPMF (P₁ s₁) q) = prodPMF b₁ q := by
  classical
  ext ⟨s₁', s₂'⟩
  simp only [prodPMF_apply, PMF.bind_apply]
  conv_rhs => rw [← hstay, PMF.bind_apply, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun s₁ ↦ (mul_assoc _ _ _).symm

lemma prodPMF_sum_toReal {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂]
    (b₁ : PMF S₁) (b₂ : PMF S₂) (f : S₁ → S₂ → ℝ) :
    (∑ s : S₁ × S₂, (prodPMF b₁ b₂ s).toReal * f s.1 s.2) =
      ∑ s₂ : S₂, (b₂ s₂).toReal * ∑ s₁ : S₁, (b₁ s₁).toReal * f s₁ s₂ := by
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  rw [toReal_prodPMF_apply]
  ring

end ProductDistributions

section HistoryMapsAndEquivalences

/-- Mapping actions along `fA : A₁ → A₂` and observations along `fO : O₁ → O₂` transforms
`ObsHistory A₁ O₁ t` into `ObsHistory A₂ O₂ t`. -/
def mapActObsHistory {A₁ A₂ O₁ O₂ : Type*} (fA : A₁ → A₂) (fO : O₁ → O₂) :
    ∀ {t : ℕ}, ObsHistory A₁ O₁ t → ObsHistory A₂ O₂ t
  | 0, o => initObs (fO o.obs)
  | _ + 1, (h, a, rw, o) => stepObsHistory (mapActObsHistory fA fO h) (fA a) rw (fO o)

@[simp, grind =]
lemma mapActObsHistory_initObs {A₁ A₂ O₁ O₂ : Type*} (fA : A₁ → A₂) (fO : O₁ → O₂)
    (o : O₁) :
    mapActObsHistory fA fO (t := 0) (initObs o) = initObs (fO o) := rfl

@[simp, grind =]
lemma mapActObsHistory_stepObsHistory {A₁ A₂ O₁ O₂ : Type*} (fA : A₁ → A₂) (fO : O₁ → O₂)
    {t : ℕ} (h : ObsHistory A₁ O₁ t) (a : A₁) (rw : ℝ) (o : O₁) :
    mapActObsHistory fA fO (t := t + 1) (stepObsHistory h a rw o) =
      stepObsHistory (mapActObsHistory fA fO h) (fA a) rw (fO o) := rfl

@[simp, grind =]
lemma mapActObsHistory_comp {A₁ A₂ A₃ O₁ O₂ O₃ : Type*}
    (gA : A₂ → A₃) (gO : O₂ → O₃) (fA : A₁ → A₂) (fO : O₁ → O₂) :
    ∀ {t : ℕ} (h : ObsHistory A₁ O₁ t),
      mapActObsHistory gA gO (mapActObsHistory fA fO h) =
        mapActObsHistory (gA ∘ fA) (gO ∘ fO) h
  | 0, _ => rfl
  | _ + 1, (h, a, rw, o) => by
    change mapActObsHistory gA gO (mapActObsHistory fA fO (stepObsHistory h a rw o)) =
      mapActObsHistory (gA ∘ fA) (gO ∘ fO) (stepObsHistory h a rw o)
    rw [mapActObsHistory_stepObsHistory, mapActObsHistory_stepObsHistory,
      mapActObsHistory_stepObsHistory, mapActObsHistory_comp gA gO fA fO h]
    rfl

@[simp, grind =]
lemma mapActObsHistory_id {A O : Type*} :
    ∀ {t : ℕ} (h : ObsHistory A O t), mapActObsHistory (id : A → A) (id : O → O) h = h
  | 0, _ => rfl
  | _ + 1, (h, a, rw, o) => by
    change mapActObsHistory (id : A → A) (id : O → O) (stepObsHistory h a rw o) =
      stepObsHistory h a rw o
    rw [mapActObsHistory_stepObsHistory, mapActObsHistory_id h]
    rfl

/-- Mapping observations along `f : O₂ → O₁` transforms
`ObsHistory A O₂ t` into `ObsHistory A O₁ t`. -/
def mapObsHistory {A : Type u} {O₁ O₂ : Type*} (f : O₂ → O₁) :
    ∀ {t : ℕ}, ObsHistory A O₂ t → ObsHistory A O₁ t
  | 0, o => initObs (f o.obs)
  | _ + 1, (h, a, rw, o) => stepObsHistory (mapObsHistory f h) a rw (f o)

@[simp, grind =]
lemma mapObsHistory_initObs {A : Type u} {O₁ O₂ : Type*} (f : O₂ → O₁) (o : O₂) :
    mapObsHistory (A := A) f (t := 0) (initObs o) = initObs (f o) := rfl

@[simp, grind =]
lemma mapObsHistory_stepObsHistory {A : Type u} {O₁ O₂ : Type*} (f : O₂ → O₁) {t : ℕ}
    (h : ObsHistory A O₂ t) (a : A) (rw : ℝ) (o : O₂) :
    mapObsHistory f (t := t + 1) (stepObsHistory h a rw o) =
      stepObsHistory (mapObsHistory f h) a rw (f o) := rfl

@[simp, grind =]
lemma mapObsHistory_comp {A : Type u} {O₁ O₂ O₃ : Type*} (g : O₂ → O₃) (f : O₁ → O₂) :
    ∀ {t : ℕ} (h : ObsHistory A O₁ t),
      mapObsHistory g (mapObsHistory f h) = mapObsHistory (g ∘ f) h
  | 0, _ => rfl
  | _ + 1, (h, a, rw, o) => by
    change mapObsHistory g (mapObsHistory f (stepObsHistory h a rw o)) =
      mapObsHistory (g ∘ f) (stepObsHistory h a rw o)
    rw [mapObsHistory_stepObsHistory, mapObsHistory_stepObsHistory,
      mapObsHistory_stepObsHistory, mapObsHistory_comp g f h]
    rfl

@[simp, grind =]
lemma mapObsHistory_id {A : Type u} {O : Type*} :
    ∀ {t : ℕ} (h : ObsHistory A O t), mapObsHistory (id : O → O) h = h
  | 0, _ => rfl
  | _ + 1, (h, a, rw, o) => by
    change mapObsHistory (id : O → O) (stepObsHistory h a rw o) = stepObsHistory h a rw o
    rw [mapObsHistory_stepObsHistory, mapObsHistory_id h]
    rfl

private lemma stateHistoryPMF_map_obs {S A O₁ O₂ : Type*} (b₀ : PMF S) (P : S → A → PMF S)
    (r : S → A → ℝ) (Z₂ : S → PMF O₂) (f : O₂ → O₁) (π₁ : RandHistoryPolicy A O₁) :
    ∀ t : ℕ,
      stateHistoryPMF b₀ P r (fun s ↦ (Z₂ s).map f) π₁ t =
        (stateHistoryPMF b₀ P r Z₂ (fun k h₂ ↦ π₁ k (mapObsHistory f h₂)) t).map
          fun ⟨s, h₂⟩ ↦ (s, mapObsHistory f h₂)
  | 0 => by
    simp only [stateHistoryPMF_zero, pmf_map_eq_bind_pd, PMF.bind_bind, PMF.pure_bind,
      mapObsHistory_initObs]
  | t + 1 => by
    rw [stateHistoryPMF_succ, stateHistoryPMF_map_obs b₀ P r Z₂ f π₁ t, stateHistoryPMF_succ]
    simp only [pmf_map_eq_bind_pd, PMF.bind_bind, PMF.pure_bind, mapObsHistory_stepObsHistory]

/-- Observation dominance: if `Z₁` is a deterministic coarsening `s ↦ (Z₂ s).map f` of `Z₂`,
then `optPolicyReturn` under `Z₁` is at most `optPolicyReturn` under `Z₂`. -/
theorem optPolicyReturn_le_of_map {S A O₁ O₂ : Type*}
    [Fintype S] [Fintype A] [Nonempty A] [Finite O₂]
    (b₀ : PMF S) (P : S → A → PMF S) (r : S → A → ℝ)
    (Z₁ : S → PMF O₁) (Z₂ : S → PMF O₂) (f : O₂ → O₁)
    (hZ : ∀ s, Z₁ s = (Z₂ s).map f)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    optPolicyReturn b₀ P r Z₁ γ ≤ optPolicyReturn b₀ P r Z₂ γ := by
  have hZeq : Z₁ = fun s ↦ (Z₂ s).map f := funext hZ
  subst hZeq
  rw [optPolicyReturn_def, optPolicyReturn_def]
  have hret : ∀ π₁ : RandHistoryPolicy A O₁,
      policyReturn b₀ P r (fun s ↦ (Z₂ s).map f) γ π₁ =
        policyReturn b₀ P r Z₂ γ (fun k h₂ ↦ π₁ k (mapObsHistory f h₂)) := by
    intro π₁
    rw [policyReturn_def, policyReturn_def]
    refine tsum_congr fun t ↦ congrArg (γ ^ t * ·) ?_
    rw [stepExpectedReward_def, stepExpectedReward_def]
    refine Finset.sum_congr rfl fun sa _ ↦ congrArg (· * r sa.1 sa.2) ?_
    rw [stateActionPMF_def, stateHistoryPMF_map_obs, stateActionPMF_def]
    simp only [pmf_map_eq_bind_pd, PMF.bind_bind, PMF.pure_bind]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨π₁, rfl⟩
  dsimp only
  rw [hret π₁]
  refine le_csSup ?_ ⟨fun k h₂ ↦ π₁ k (mapObsHistory f h₂), rfl⟩
  refine ⟨∑ s : S, (b₀ s).toReal * optValue P r hγ₀ hγ₁ s, ?_⟩
  rintro _ ⟨π₂, rfl⟩
  exact policyReturn_le_optValue b₀ P r Z₂ hγ₀ hγ₁ π₂

/-- Observation equivalence invariance: equivalent observation spaces yield identical optimal
returns. -/
theorem optPolicyReturn_congr_obs {S A O₁ O₂ : Type*}
    [Fintype S] [Fintype A] [Nonempty A] [Finite O₁] [Finite O₂]
    (b₀ : PMF S) (P : S → A → PMF S) (r : S → A → ℝ)
    (Z₁ : S → PMF O₁) (Z₂ : S → PMF O₂) (e : O₂ ≃ O₁)
    (hZ : ∀ s, Z₁ s = (Z₂ s).map e)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    optPolicyReturn b₀ P r Z₁ γ = optPolicyReturn b₀ P r Z₂ γ :=
  le_antisymm (optPolicyReturn_le_of_map b₀ P r Z₁ Z₂ e hZ hγ₀ hγ₁)
    (optPolicyReturn_le_of_map b₀ P r Z₂ Z₁ e.symm
      (fun s ↦ by
        rw [hZ s, PMF.map_comp]
        convert (PMF.map_id (Z₂ s)).symm using 1
        ext x
        simp)
      hγ₀ hγ₁)

/-- Transports a randomized history policy along action equivalence `eA : A₁ ≃ A₂` and observation
equivalence `eO : O₁ ≃ O₂`. -/
noncomputable def mapHistoryPolicy {A₁ A₂ O₁ O₂ : Type*} (eA : A₁ ≃ A₂) (eO : O₁ ≃ O₂)
    (π : RandHistoryPolicy A₁ O₁) : RandHistoryPolicy A₂ O₂ :=
  fun t h₂ ↦ (π t (mapActObsHistory eA.symm eO.symm h₂)).map eA

lemma mapHistoryPolicy_def {A₁ A₂ O₁ O₂ : Type*} (eA : A₁ ≃ A₂) (eO : O₁ ≃ O₂)
    (π : RandHistoryPolicy A₁ O₁) :
    mapHistoryPolicy eA eO π = fun t h₂ ↦ (π t (mapActObsHistory eA.symm eO.symm h₂)).map eA := rfl

@[simp, grind =]
lemma mapHistoryPolicy_apply {A₁ A₂ O₁ O₂ : Type*} (eA : A₁ ≃ A₂) (eO : O₁ ≃ O₂)
    (π : RandHistoryPolicy A₁ O₁) (t : ℕ) (h₂ : ObsHistory A₂ O₂ t) :
    mapHistoryPolicy eA eO π t h₂ = (π t (mapActObsHistory eA.symm eO.symm h₂)).map eA := rfl

private lemma stateHistoryPMF_map_equiv {S₁ S₂ A₁ A₂ O₁ O₂ : Type*}
    (eS : S₁ ≃ S₂) (eA : A₁ ≃ A₂) (eO : O₁ ≃ O₂)
    (b₀ : PMF S₁) (P₁ : S₁ → A₁ → PMF S₁) (r₁ : S₁ → A₁ → ℝ) (Z₁ : S₁ → PMF O₁)
    (P₂ : S₂ → A₂ → PMF S₂) (r₂ : S₂ → A₂ → ℝ) (Z₂ : S₂ → PMF O₂)
    (hP : ∀ s a, P₂ (eS s) (eA a) = (P₁ s a).map eS)
    (hr : ∀ s a, r₂ (eS s) (eA a) = r₁ s a)
    (hZ : ∀ s, Z₂ (eS s) = (Z₁ s).map eO)
    (π₁ : RandHistoryPolicy A₁ O₁) :
    ∀ t : ℕ,
      stateHistoryPMF (b₀.map eS) P₂ r₂ Z₂ (mapHistoryPolicy eA eO π₁) t =
        (stateHistoryPMF b₀ P₁ r₁ Z₁ π₁ t).map fun ⟨s, h⟩ ↦ (eS s, mapActObsHistory eA eO h)
  | 0 => by
    simp only [stateHistoryPMF_zero, pmf_map_eq_bind_pd, PMF.bind_bind, PMF.pure_bind, hZ,
      mapActObsHistory_initObs]
  | t + 1 => by
    rw [stateHistoryPMF_succ, stateHistoryPMF_map_equiv eS eA eO b₀ P₁ r₁ Z₁ P₂ r₂ Z₂ hP hr hZ π₁ t,
      stateHistoryPMF_succ]
    simp only [pmf_map_eq_bind_pd, PMF.bind_bind, PMF.pure_bind]
    refine congrArg (PMF.bind _) (funext fun ⟨s, h⟩ ↦ ?_)
    have hact : mapHistoryPolicy eA eO π₁ t (mapActObsHistory eA eO h) = (π₁ t h).map eA := by
      simp [mapHistoryPolicy_apply, mapActObsHistory_comp]
    rw [hact, pmf_map_eq_bind_pd, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun a ↦ ?_)
    simp only [PMF.pure_bind, hP, hr, hZ, pmf_map_eq_bind_pd, PMF.bind_bind,
      mapActObsHistory_stepObsHistory]

lemma stateDist_map_equiv {S₁ S₂ A₁ A₂ O₁ O₂ : Type*}
    (eS : S₁ ≃ S₂) (eA : A₁ ≃ A₂) (eO : O₁ ≃ O₂)
    (b₀ : PMF S₁) (P₁ : S₁ → A₁ → PMF S₁) (r₁ : S₁ → A₁ → ℝ) (Z₁ : S₁ → PMF O₁)
    (P₂ : S₂ → A₂ → PMF S₂) (r₂ : S₂ → A₂ → ℝ) (Z₂ : S₂ → PMF O₂)
    (hP : ∀ s a, P₂ (eS s) (eA a) = (P₁ s a).map eS)
    (hr : ∀ s a, r₂ (eS s) (eA a) = r₁ s a)
    (hZ : ∀ s, Z₂ (eS s) = (Z₁ s).map eO)
    (π₁ : RandHistoryPolicy A₁ O₁) (t : ℕ) :
    stateDist (b₀.map eS) P₂ r₂ Z₂ (mapHistoryPolicy eA eO π₁) t =
      (stateDist b₀ P₁ r₁ Z₁ π₁ t).map eS := by
  rw [stateDist_def, stateActionPMF_def,
    stateHistoryPMF_map_equiv eS eA eO b₀ P₁ r₁ Z₁ P₂ r₂ Z₂ hP hr hZ π₁ t,
    stateDist_def, stateActionPMF_def]
  simp only [pmf_map_eq_bind_pd, PMF.bind_bind, PMF.pure_bind, pmf_bind_const_pd]

/-- Policy return is invariant under simultaneous equivalences `(eS, eA, eO)` of state, action,
and observation spaces. -/
theorem policyReturn_map_equiv {S₁ S₂ A₁ A₂ O₁ O₂ : Type*}
    [Fintype S₁] [Fintype S₂] [Fintype A₁] [Fintype A₂]
    (eS : S₁ ≃ S₂) (eA : A₁ ≃ A₂) (eO : O₁ ≃ O₂)
    (b₀ : PMF S₁) (P₁ : S₁ → A₁ → PMF S₁) (r₁ : S₁ → A₁ → ℝ) (Z₁ : S₁ → PMF O₁)
    (P₂ : S₂ → A₂ → PMF S₂) (r₂ : S₂ → A₂ → ℝ) (Z₂ : S₂ → PMF O₂)
    (hP : ∀ s a, P₂ (eS s) (eA a) = (P₁ s a).map eS)
    (hr : ∀ s a, r₂ (eS s) (eA a) = r₁ s a)
    (hZ : ∀ s, Z₂ (eS s) = (Z₁ s).map eO)
    (γ : ℝ) (π₁ : RandHistoryPolicy A₁ O₁) :
    policyReturn (b₀.map eS) P₂ r₂ Z₂ γ (mapHistoryPolicy eA eO π₁) =
      policyReturn b₀ P₁ r₁ Z₁ γ π₁ := by
  classical
  rw [policyReturn_def, policyReturn_def]
  refine tsum_congr fun t ↦ congrArg (γ ^ t * ·) ?_
  rw [stepExpectedReward_def, stepExpectedReward_def]
  let eSA : (S₁ × A₁) ≃ (S₂ × A₂) := Equiv.prodCongr eS eA
  refine (Fintype.sum_equiv eSA
    (fun sa ↦ ((stateActionPMF b₀ P₁ r₁ Z₁ π₁ t sa).toReal * r₁ sa.1 sa.2))
    (fun sa ↦ ((stateActionPMF (b₀.map eS) P₂ r₂ Z₂ (mapHistoryPolicy eA eO π₁) t sa).toReal *
      r₂ sa.1 sa.2)) ?_).symm
  rintro ⟨s, a⟩
  have hmap :
      stateActionPMF (b₀.map eS) P₂ r₂ Z₂ (mapHistoryPolicy eA eO π₁) t =
        (stateActionPMF b₀ P₁ r₁ Z₁ π₁ t).map fun ⟨s, a⟩ ↦ (eS s, eA a) := by
    rw [stateActionPMF_def, stateHistoryPMF_map_equiv eS eA eO b₀ P₁ r₁ Z₁ P₂ r₂ Z₂ hP hr hZ π₁ t,
      stateActionPMF_def]
    simp only [pmf_map_eq_bind_pd, PMF.bind_bind, PMF.pure_bind]
    refine congrArg (PMF.bind _) (funext fun x ↦ ?_)
    have hact : mapHistoryPolicy eA eO π₁ t (mapActObsHistory eA eO x.2) = (π₁ t x.2).map eA := by
      simp [mapHistoryPolicy_apply, mapActObsHistory_comp]
    rw [hact, pmf_map_eq_bind_pd, PMF.bind_bind]
    simp only [PMF.pure_bind]
  rw [hmap]
  have happ :
      ((stateActionPMF b₀ P₁ r₁ Z₁ π₁ t).map fun ⟨u, v⟩ ↦ (eS u, eA v)) (eSA (s, a)) =
        stateActionPMF b₀ P₁ r₁ Z₁ π₁ t (s, a) := by
    rw [PMF.map_apply, tsum_eq_single (s, a)]
    · simp [eSA]
    · rintro ⟨u, v⟩ huv
      have hne : (eS u, eA v) ≠ eSA (s, a) := fun h ↦ huv (eSA.injective (by simpa [eSA] using h))
      simp [Ne.symm hne]
  rw [happ]
  simp [eSA, hr]

/-- Optimal policy return is invariant under simultaneous equivalences `(eS, eA, eO)` of state,
action, and observation spaces. -/
theorem optPolicyReturn_congr_equiv {S₁ S₂ A₁ A₂ O₁ O₂ : Type*}
    [Fintype S₁] [Fintype S₂] [Fintype A₁] [Fintype A₂]
    (eS : S₁ ≃ S₂) (eA : A₁ ≃ A₂) (eO : O₁ ≃ O₂)
    (b₀ : PMF S₁) (P₁ : S₁ → A₁ → PMF S₁) (r₁ : S₁ → A₁ → ℝ) (Z₁ : S₁ → PMF O₁)
    (P₂ : S₂ → A₂ → PMF S₂) (r₂ : S₂ → A₂ → ℝ) (Z₂ : S₂ → PMF O₂)
    (hP : ∀ s a, P₂ (eS s) (eA a) = (P₁ s a).map eS)
    (hr : ∀ s a, r₂ (eS s) (eA a) = r₁ s a)
    (hZ : ∀ s, Z₂ (eS s) = (Z₁ s).map eO)
    (γ : ℝ) :
    optPolicyReturn (b₀.map eS) P₂ r₂ Z₂ γ = optPolicyReturn b₀ P₁ r₁ Z₁ γ := by
  rw [optPolicyReturn_def, optPolicyReturn_def]
  congr 1
  ext x
  constructor
  · rintro ⟨π₂, rfl⟩
    refine ⟨mapHistoryPolicy eA.symm eO.symm π₂, ?_⟩
    have hP' : ∀ s' a', P₁ (eS.symm s') (eA.symm a') = (P₂ s' a').map eS.symm := fun s' a' ↦ by
      have h1 := hP (eS.symm s') (eA.symm a')
      simp only [eS.apply_symm_apply, eA.apply_symm_apply] at h1
      rw [h1, PMF.map_comp]
      convert (PMF.map_id (P₁ (eS.symm s') (eA.symm a'))).symm using 1
      ext u
      simp
    have hr' : ∀ s' a', r₁ (eS.symm s') (eA.symm a') = r₂ s' a' := fun s' a' ↦ by
      simpa using (hr (eS.symm s') (eA.symm a')).symm
    have hZ' : ∀ s', Z₁ (eS.symm s') = (Z₂ s').map eO.symm := fun s' ↦ by
      have h1 := hZ (eS.symm s')
      simp only [eS.apply_symm_apply] at h1
      rw [h1, PMF.map_comp]
      convert (PMF.map_id (Z₁ (eS.symm s'))).symm using 1
      ext u
      simp
    have hb₀' : (b₀.map eS).map eS.symm = b₀ := by
      rw [PMF.map_comp]
      convert PMF.map_id b₀ using 1
      ext u
      simp
    have hres := policyReturn_map_equiv eS.symm eA.symm eO.symm (b₀.map eS) P₂ r₂ Z₂ P₁ r₁ Z₁
      hP' hr' hZ' γ π₂
    rw [hb₀'] at hres
    exact hres
  · rintro ⟨π₁, rfl⟩
    exact ⟨mapHistoryPolicy eA eO π₁,
      policyReturn_map_equiv eS eA eO b₀ P₁ r₁ Z₁ P₂ r₂ Z₂ hP hr hZ γ π₁⟩

/-- Finite-horizon discounted return `truncatedReturn` is linear in mixtures `p.bind f` of the
initial state distribution over a finite index type `ι`. -/
lemma truncatedReturn_bind {S A O ι : Type*} [Fintype S] [Fintype A] [Fintype ι]
    (p : PMF ι) (f : ι → PMF S) (P : S → A → PMF S) (r : S → A → ℝ) (Z : S → PMF O)
    (γ : ℝ) (π : RandHistoryPolicy A O) (n : ℕ) :
    truncatedReturn (p.bind f) P r Z γ π n =
      ∑ x : ι, (p x).toReal * truncatedReturn (f x) P r Z γ π n := by
  have hstep : ∀ t : ℕ,
      stepExpectedReward (p.bind f) P r Z π t =
        ∑ x : ι, (p x).toReal * stepExpectedReward (f x) P r Z π t := fun t ↦ by
    simp only [stepExpectedReward_def, stateActionPMF_bind, toReal_bind_fintype_pd,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun sa _ ↦ ?_
    ring
  simp only [truncatedReturn_def, hstep, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  ring

end HistoryMapsAndEquivalences

end Papers.arxiv_2407_07310
