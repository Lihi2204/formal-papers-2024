module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arsenii Mustafin, Aleksei Pakharev, Alex
   Olshevsky, Ioannis Ch. Paschalidis, "MDP Geometry, Normalization and Reward Balancing
   Solvers", arXiv:2407.06712 (v1), https://arxiv.org/abs/2407.06712. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06712.StochasticRB
public import Papers.arxiv_2407_06712.StochasticConcentration

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Stochastic Reward Balancing: Martingale Noise, Filtration, and Sub-Gaussian Concentration

Martingale difference decomposition, flattened per-sample filtration, conditional-expectation
centering, predictable Azuma–Hoeffding sub-Gaussian MGF bounds, and $\ell^\infty$ tail and
integrability estimates for cumulative Stochastic RB-S noise in *MDP Geometry, Normalization and
Reward Balancing Solvers* (`arXiv:2407.06712v1`), proved under standard Lean axioms.

## Main declarations

* Noise & martingale difference representation: `stochNoise`,
  `stochRbsReward_succ_eq_policy_add_noise`, `cumStochNoise`, `stochNoiseDiff`,
  `cumStochNoise_eq_sum_range_mul`.
* Flattened filtration & measurability: `stochFiltration`, `stronglyMeasurable_finset_sup'`,
  `stateMaxReward_stronglyMeasurable`, `stochRbsReward_stronglyMeasurable`,
  `stochNoiseDiff_stronglyMeasurable`, `stochNoiseDiff_abs_le`, `stochNoiseDiff_integrable`.
* Conditional centering & sub-Gaussian concentration: `condExp_stochNoiseDiff_eq_zero`,
  `hasSubgaussianMGF_cumStochNoise`, `hasSubgaussianMGF_cumStochNoise_paper`,
  `measureReal_norm_cumStochNoise_ge_le`, `cumStochNoise_stronglyMeasurable`,
  `norm_cumStochNoise_stronglyMeasurable`, `integrable_norm_cumStochNoise`.

## Source correspondence

* Appendix B.4, Proposition B.4 (`main.tex`, lines 854–897,
  statement and proof in `main.tex`, lines 869–897): martingale noise decomposition
  $Z_t = \sum_{l=0}^{t-1} z_l$ and sub-Gaussian variance proxy
  $\sigma^2 = r_{\max}^2 / (k (1 - \gamma^2))$ (plus the tighter proxy
  $\gamma^2 r_{\max}^2 / (4 k (1 - \gamma^2))$).
* Appendix B.4, Proposition B.6 (`prop:subg_max`, lines 966–996) applied to $\|Z_t\|_\infty$:
  `measureReal_norm_cumStochNoise_ge_le`.
-/

public section

namespace Papers.arxiv_2407_06712

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

/-! ### Martingale Noise, Step Filtration, and Sub-Gaussian Concentration -/

section MartingaleConcentration

variable {S A : Type*}

/-- One-step martingale noise $z_l = \gamma (P_l - P_{\pi_l}) R_l \in \mathbb{R}^A$. -/
noncomputable def stochNoise [Fintype S] [Fintype A] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (r₀ : A → ℝ) (k T l : ℕ)
    (ω : SampleSpace S A k T) (a : A) : ℝ :=
  if hl : l < T then
    let R := stateMaxReward st hst (stochRbsReward st hst γ r₀ k T l ω)
    γ * ((∑ i : Fin k, R (ω (⟨l, hl⟩, i, a))) / k - ∑ s' : S, (P a s').toReal * R s')
  else 0

lemma stochNoise_def [Fintype S] [Fintype A] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (r₀ : A → ℝ) (k T l : ℕ) :
    stochNoise st P hst γ r₀ k T l = fun ω a ↦
      if hl : l < T then
        let R := stateMaxReward st hst (stochRbsReward st hst γ r₀ k T l ω)
        γ * ((∑ i : Fin k, R (ω (⟨l, hl⟩, i, a))) / k - ∑ s' : S, (P a s').toReal * R s')
      else 0 := by rfl

lemma stochNoise_apply_lt [Fintype S] [Fintype A] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (r₀ : A → ℝ) (k T : ℕ) {l : ℕ} (hl : l < T)
    (ω : SampleSpace S A k T) (a : A) :
    stochNoise st P hst γ r₀ k T l ω a =
      γ * ((∑ i : Fin k,
          stateMaxReward st hst (stochRbsReward st hst γ r₀ k T l ω) (ω (⟨l, hl⟩, i, a))) / k -
        ∑ s' : S, (P a s').toReal *
          stateMaxReward st hst (stochRbsReward st hst γ r₀ k T l ω) s') := by
  simp [stochNoise_def, hl]

lemma stochNoise_apply_ge [Fintype S] [Fintype A] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (r₀ : A → ℝ) (k T : ℕ) {l : ℕ} (hl : T ≤ l)
    (ω : SampleSpace S A k T) (a : A) : stochNoise st P hst γ r₀ k T l ω a = 0 := by
  simp [stochNoise_def, Nat.not_lt.mpr hl]

/-- One-step `stochRbsReward` decomposition into policy Bellman drift plus `stochNoise`. -/
theorem stochRbsReward_succ_eq_policy_add_noise [Fintype S] [Fintype A] [DecidableEq A]
    (st : A → S) (P : A → PMF S) (hst : Function.Surjective st) (γ : ℝ) (r₀ : A → ℝ)
    (k T : ℕ) {l : ℕ} (hl : l < T) (ω : SampleSpace S A k T) (π : Policy st) :
    stochRbsReward st hst γ r₀ k T (l + 1) ω =
      stochRbsReward st hst γ r₀ k T l ω -
        (1 - γ • actionPolicyMatrix P π) *ᵥ
          actionStateMax st hst (stochRbsReward st hst γ r₀ k T l ω) +
        stochNoise st P hst γ r₀ k T l ω := by
  ext a
  rw [stochRbsReward_succ_lt st hst γ r₀ k T hl, Pi.add_apply, Pi.sub_apply, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    actionPolicyMatrix_mulVec_const_fiber P π (fun b ↦ actionStateMax_apply st hst _ b) a,
    stochNoise_apply_lt st P hst γ r₀ k T hl]
  ring

/-- Cumulative stochastic noise $Z_t = \sum_{l=0}^{t-1} z_l \in \mathbb{R}^A$. -/
noncomputable def cumStochNoise [Fintype S] [Fintype A] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (r₀ : A → ℝ) (k T t : ℕ)
    (ω : SampleSpace S A k T) (a : A) : ℝ :=
  ∑ l ∈ Finset.range t, stochNoise st P hst γ r₀ k T l ω a

lemma cumStochNoise_def [Fintype S] [Fintype A] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (r₀ : A → ℝ) (k T t : ℕ) :
    cumStochNoise st P hst γ r₀ k T t =
      fun ω a ↦ ∑ l ∈ Finset.range t, stochNoise st P hst γ r₀ k T l ω a := by rfl

@[simp, grind =]
lemma cumStochNoise_apply [Fintype S] [Fintype A] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (r₀ : A → ℝ) (k T t : ℕ)
    (ω : SampleSpace S A k T) (a : A) :
    cumStochNoise st P hst γ r₀ k T t ω a =
      ∑ l ∈ Finset.range t, stochNoise st P hst γ r₀ k T l ω a := by rfl

lemma cumStochNoise_zero_fun [Fintype S] [Fintype A] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (r₀ : A → ℝ) (k T : ℕ)
    (ω : SampleSpace S A k T) : cumStochNoise st P hst γ r₀ k T 0 ω = 0 := by
  ext a; simp

lemma cumStochNoise_succ [Fintype S] [Fintype A] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (r₀ : A → ℝ) (k T t : ℕ)
    (ω : SampleSpace S A k T) (a : A) :
    cumStochNoise st P hst γ r₀ k T (t + 1) ω a =
      cumStochNoise st P hst γ r₀ k T t ω a + stochNoise st P hst γ r₀ k T t ω a := by
  simp [Finset.sum_range_succ]

/-- Flattened per-sample martingale difference $e_l^i(a) / k$ indexed by `j = l * k + i`. -/
noncomputable def stochNoiseDiff [Fintype S] [Fintype A] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (r₀ : A → ℝ) (k T j : ℕ)
    (ω : SampleSpace S A k T) (a : A) : ℝ :=
  if h : 0 < k ∧ j < T * k then
    let l : ℕ := j / k
    let hl : l < T := Nat.div_lt_of_lt_mul (mul_comm T k ▸ h.2)
    let R := stateMaxReward st hst (stochRbsReward st hst γ r₀ k T l ω)
    (γ / k) * (R (ω (⟨l, hl⟩, ⟨j % k, Nat.mod_lt j h.1⟩, a)) - ∑ s' : S, (P a s').toReal * R s')
  else 0

lemma stochNoiseDiff_def [Fintype S] [Fintype A] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (r₀ : A → ℝ) (k T j : ℕ) :
    stochNoiseDiff st P hst γ r₀ k T j = fun ω a ↦
      if h : 0 < k ∧ j < T * k then
        let l : ℕ := j / k
        let hl : l < T := Nat.div_lt_of_lt_mul (mul_comm T k ▸ h.2)
        let R := stateMaxReward st hst (stochRbsReward st hst γ r₀ k T l ω)
        (γ / k) * (R (ω (⟨l, hl⟩, ⟨j % k, Nat.mod_lt j h.1⟩, a)) -
          ∑ s' : S, (P a s').toReal * R s')
      else 0 := by rfl

lemma stochNoiseDiff_apply_of_lt [Fintype S] [Fintype A] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (r₀ : A → ℝ) {k T j : ℕ} (hk : 0 < k)
    (hj : j < T * k) (ω : SampleSpace S A k T) (a : A) :
    stochNoiseDiff st P hst γ r₀ k T j ω a =
      (γ / k) *
        (stateMaxReward st hst (stochRbsReward st hst γ r₀ k T (j / k) ω)
            (ω (⟨j / k, Nat.div_lt_of_lt_mul (mul_comm T k ▸ hj)⟩,
              ⟨j % k, Nat.mod_lt j hk⟩, a)) -
          ∑ s' : S, (P a s').toReal *
            stateMaxReward st hst (stochRbsReward st hst γ r₀ k T (j / k) ω) s') := by
  simp [stochNoiseDiff_def, hk, hj]

/-- Flattening `cumStochNoise` at `t ≤ T` into `t * k` per-sample terms `stochNoiseDiff`. -/
theorem cumStochNoise_eq_sum_range_mul [Fintype S] [Fintype A] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (r₀ : A → ℝ) {k T t : ℕ} (hk : 0 < k)
    (htT : t ≤ T) (ω : SampleSpace S A k T) (a : A) :
    cumStochNoise st P hst γ r₀ k T t ω a =
      ∑ j ∈ Finset.range (t * k), stochNoiseDiff st P hst γ r₀ k T j ω a := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht : t < T := htT
    rw [cumStochNoise_succ, ih ht.le, Nat.succ_mul, Finset.sum_range_add]
    congr 1
    have hstep : ∑ i ∈ Finset.range k, stochNoiseDiff st P hst γ r₀ k T (t * k + i) ω a =
        ∑ i : Fin k, (γ / k) *
          (stateMaxReward st hst (stochRbsReward st hst γ r₀ k T t ω) (ω (⟨t, ht⟩, i, a)) -
            ∑ s' : S, (P a s').toReal *
              stateMaxReward st hst (stochRbsReward st hst γ r₀ k T t ω) s') := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hj : t * k + i.1 < T * k :=
        (Nat.add_lt_add_left i.2 (t * k)).trans_le (Nat.succ_mul t k ▸ Nat.mul_le_mul_right k htT)
      have hdiv : (t * k + i.1) / k = t := by
        rw [mul_comm t k, Nat.mul_add_div hk, Nat.div_eq_of_lt i.2, add_zero]
      have hmod : (t * k + i.1) % k = i.1 := by
        rw [mul_comm t k, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
      rw [stochNoiseDiff_apply_of_lt st P hst γ r₀ hk hj]
      simp_rw [hdiv, hmod]
    rw [hstep]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, stochNoise_apply_lt st P hst γ r₀ k T ht]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    field_simp [hk0]

/-- Flattened filtration on `SampleSpace S A k T` generated at step `j` by all coordinates
`(l, i, a)` with `l * k + i < j`. -/
def stochFiltration (S A : Type*) [MeasurableSpace S] (k T : ℕ) :
    Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (SampleSpace S A k T)) where
  seq j := ⨆ p ∈ {p : Fin T × Fin k × A | p.1.1 * k + p.2.1.1 < j},
    MeasurableSpace.comap (fun ω : SampleSpace S A k T ↦ ω p) inferInstance
  mono' _ _ hij := iSup₂_mono' fun p hp ↦ ⟨p, Nat.lt_of_lt_of_le hp hij, le_rfl⟩
  le' _ := iSup₂_le fun p _ ↦ (measurable_pi_apply p).comap_le

@[simp, grind =]
lemma stochFiltration_apply (S A : Type*) [MeasurableSpace S] (k T j : ℕ) :
    stochFiltration S A k T j =
      ⨆ p ∈ {p : Fin T × Fin k × A | p.1.1 * k + p.2.1.1 < j},
        MeasurableSpace.comap (fun ω : SampleSpace S A k T ↦ ω p) inferInstance := by rfl

private lemma measurable_coord_stochFiltration {S A : Type*} [MeasurableSpace S] {k T j : ℕ}
    {p : Fin T × Fin k × A} (hp : p.1.1 * k + p.2.1.1 < j) :
    Measurable[stochFiltration S A k T j] (fun ω : SampleSpace S A k T ↦ ω p) :=
  (comap_measurable (fun ω : SampleSpace S A k T ↦ ω p)).mono
    (le_iSup₂ (f := fun q (_ : q ∈ {q : Fin T × Fin k × A | q.1.1 * k + q.2.1.1 < j}) ↦
      MeasurableSpace.comap (fun ω : SampleSpace S A k T ↦ ω q) inferInstance) p hp)
    le_rfl

private lemma stronglyMeasurable_eval_of_measurable [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {Ω : Type*} {m : MeasurableSpace Ω} {X : Ω → S}
    (hX : Measurable[m] X) {f : Ω → S → ℝ}
    (hf : ∀ s' : S, StronglyMeasurable[m] (fun ω ↦ f ω s')) :
    StronglyMeasurable[m] (fun ω ↦ f ω (X ω)) := by
  let := Fintype.ofFinite S; classical
  have heq : (fun ω ↦ f ω (X ω)) =
      fun ω ↦ ∑ s' : S, (if X ω = s' then (1 : ℝ) else 0) * f ω s' :=
    funext fun ω ↦ by simp
  rw [heq]
  refine Finset.stronglyMeasurable_fun_sum Finset.univ fun s' _ ↦ ?_
  have hind : (fun ω ↦ if X ω = s' then (1 : ℝ) else 0) =
      (Set.indicator {s'} (fun _ ↦ (1 : ℝ))) ∘ X := by
    ext ω; by_cases h : X ω = s' <;> simp [h]
  exact (hind ▸ ((measurable_const.indicator (measurableSet_singleton s')).comp
    hX).stronglyMeasurable).mul (hf s')

/-- Strong measurability of a pointwise `Finset.sup'` of real-valued random variables. -/
lemma stronglyMeasurable_finset_sup' {Ω ι : Type*} {m : MeasurableSpace Ω}
    {s : Finset ι} (hs : s.Nonempty) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, StronglyMeasurable[m] (f i)) :
    StronglyMeasurable[m] (fun ω ↦ s.sup' hs (fun i ↦ f i ω)) := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_singleton_self a)
    · have heq : (fun ω ↦ (insert a t).sup' (Finset.insert_nonempty a t) (fun i ↦ f i ω)) =
          f a ⊔ (fun ω ↦ t.sup' ht (fun i ↦ f i ω)) := by ext ω; simp [Finset.sup'_insert ht]
      exact heq ▸ (hf a (Finset.mem_insert_self a t)).sup
        (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Strong measurability of `stateMaxReward` when all action reward processes are measurable. -/
lemma stateMaxReward_stronglyMeasurable {Ω : Type*} [Fintype A] {m : MeasurableSpace Ω}
    (st : A → S) (hst : Function.Surjective st) {r : Ω → A → ℝ}
    (hr : ∀ a : A, StronglyMeasurable[m] (fun ω ↦ r ω a)) (s : S) :
    StronglyMeasurable[m] (fun ω ↦ stateMaxReward st hst (r ω) s) := by
  classical
  simp_rw [stateMaxReward_eq_sup']
  exact stronglyMeasurable_finset_sup' (state_fiber_nonempty st hst s) (fun a _ ↦ hr a)

/-- Adaptation of `stochRbsReward` at step `l` to `stochFiltration S A k T (l * k)`. -/
theorem stochRbsReward_stronglyMeasurable [Finite S] [Fintype A] [MeasurableSpace S]
    [MeasurableSingletonClass S] (st : A → S) (hst : Function.Surjective st) (γ : ℝ)
    (r₀ : A → ℝ) (k T l : ℕ) (a : A) :
    StronglyMeasurable[stochFiltration S A k T (l * k)]
      (fun ω ↦ stochRbsReward st hst γ r₀ k T l ω a) := by
  induction l generalizing a with
  | zero => simp [stochRbsReward_zero, stronglyMeasurable_const]
  | succ l ih =>
    have hm : l * k ≤ (l + 1) * k := Nat.mul_le_mul_right k (Nat.le_succ l)
    have hR : ∀ s' : S, StronglyMeasurable[stochFiltration S A k T ((l + 1) * k)]
        (fun ω ↦ stateMaxReward st hst (stochRbsReward st hst γ r₀ k T l ω) s') := fun s' ↦
      (stateMaxReward_stronglyMeasurable st hst ih s').mono ((stochFiltration S A k T).mono hm)
    by_cases hl : l < T
    · simp_rw [stochRbsReward_succ_lt st hst γ r₀ k T hl, actionStateMax_apply, div_eq_mul_inv]
      refine (((ih a).mono ((stochFiltration S A k T).mono hm)).sub (hR (st a))).add
        (((Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_).const_mul γ).mul_const _)
      exact stronglyMeasurable_eval_of_measurable (measurable_coord_stochFiltration
        (Nat.succ_mul l k ▸ Nat.add_lt_add_left i.2 (l * k) :
          (⟨l, hl⟩ : Fin T).1 * k + i.1 < _)) hR
    · simp_rw [stochRbsReward_succ_ge st hst γ r₀ k T (Nat.not_lt.mp hl)]
      exact (ih a).mono ((stochFiltration S A k T).mono hm)

/-- Strong measurability of `stochNoiseDiff` at index `j` with respect to
`stochFiltration S A k T (j + 1)`. -/
theorem stochNoiseDiff_stronglyMeasurable [Fintype S] [Fintype A] [MeasurableSpace S]
    [MeasurableSingletonClass S] (st : A → S) (P : A → PMF S) (hst : Function.Surjective st)
    (γ : ℝ) (r₀ : A → ℝ) (k T j : ℕ) (a : A) :
    StronglyMeasurable[stochFiltration S A k T (j + 1)]
      (fun ω ↦ stochNoiseDiff st P hst γ r₀ k T j ω a) := by
  by_cases h : 0 < k ∧ j < T * k
  · simp_rw [stochNoiseDiff_apply_of_lt st P hst γ r₀ h.1 h.2]
    have hm : (j / k) * k ≤ j + 1 := (Nat.div_mul_le_self j k).trans (Nat.le_succ j)
    have hR : ∀ s' : S, StronglyMeasurable[stochFiltration S A k T (j + 1)]
        (fun ω ↦ stateMaxReward st hst (stochRbsReward st hst γ r₀ k T (j / k) ω) s') := fun s' ↦
      (stateMaxReward_stronglyMeasurable st hst
        (stochRbsReward_stronglyMeasurable st hst γ r₀ k T (j / k)) s').mono
        ((stochFiltration S A k T).mono hm)
    have hp : (⟨j / k, Nat.div_lt_of_lt_mul (mul_comm T k ▸ h.2)⟩ : Fin T).1 * k +
        (⟨j % k, Nat.mod_lt j h.1⟩ : Fin k).1 < j + 1 := by
      change (j / k) * k + j % k < j + 1; rw [mul_comm (j / k) k, Nat.div_add_mod]; omega
    exact ((stronglyMeasurable_eval_of_measurable (measurable_coord_stochFiltration hp) hR).sub
      (Finset.stronglyMeasurable_fun_sum Finset.univ fun s' _ ↦
        (hR s').const_mul _)).const_mul (γ / k)
  · have hzero : (fun ω ↦ stochNoiseDiff st P hst γ r₀ k T j ω a) = 0 := by
      ext ω; simp [stochNoiseDiff_def, h]
    exact hzero ▸ stronglyMeasurable_const

/-- Uniform bound `|stochNoiseDiff ... j ω a| ≤ rMax st hst r₀` for nonpositive `r₀`. -/
theorem stochNoiseDiff_abs_le [Fintype S] [Nonempty S] [Fintype A] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₀ : A → ℝ}
    (hr₀ : ∀ a : A, r₀ a ≤ 0) (k T j : ℕ) (ω : SampleSpace S A k T) (a : A) :
    |stochNoiseDiff st P hst γ r₀ k T j ω a| ≤ rMax st hst r₀ := by
  have hrMax0 : 0 ≤ rMax st hst r₀ := rMax_nonneg_of_nonpos hst hr₀
  by_cases h : 0 < k ∧ j < T * k
  · rw [stochNoiseDiff_apply_of_lt st P hst γ r₀ h.1 h.2]
    set l := j / k
    have hlT : l ≤ T := (Nat.div_lt_of_lt_mul (mul_comm T k ▸ h.2)).le
    set R := stateMaxReward st hst (stochRbsReward st hst γ r₀ k T l ω)
    have hR_le : ∀ s', R s' ≤ 0 := fun s' ↦ by
      obtain ⟨b, -, hb⟩ := exists_action_stateMaxReward_eq hst
        (stochRbsReward st hst γ r₀ k T l ω) s'
      exact show stateMaxReward st hst (stochRbsReward st hst γ r₀ k T l ω) s' ≤ 0 from
        hb ▸ stochRbsReward_nonpos st hst hγ₀ hr₀ k T l ω b
    have hR_ge : ∀ s', -(γ ^ l * rMax st hst r₀) ≤ R s' := fun s' ↦
      neg_pow_mul_rMax_le_stateMaxReward st hst hγ₀ hr₀ hlT ω s'
    have hsum_le : ∑ s' : S, (P a s').toReal * R s' ≤ 0 :=
      Finset.sum_nonpos fun s' _ ↦ mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg (hR_le s')
    have hsum_ge : -(γ ^ l * rMax st hst r₀) ≤ ∑ s' : S, (P a s').toReal * R s' :=
      (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul] :
        -(γ ^ l * rMax st hst r₀) = ∑ s' : S, (P a s').toReal * -(γ ^ l * rMax st hst r₀)).trans_le
        (Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hR_ge s') ENNReal.toReal_nonneg)
    have hdiff_abs : |R (ω (⟨l, Nat.div_lt_of_lt_mul (mul_comm T k ▸ h.2)⟩,
        ⟨j % k, Nat.mod_lt j h.1⟩, a)) - ∑ s' : S, (P a s').toReal * R s'| ≤
        γ ^ l * rMax st hst r₀ :=
      abs_le.mpr ⟨by linarith [hR_ge (ω (⟨l, Nat.div_lt_of_lt_mul (mul_comm T k ▸ h.2)⟩,
        ⟨j % k, Nat.mod_lt j h.1⟩, a)), hsum_le],
        by linarith [hR_le (ω (⟨l, Nat.div_lt_of_lt_mul (mul_comm T k ▸ h.2)⟩,
        ⟨j % k, Nat.mod_lt j h.1⟩, a)), hsum_ge]⟩
    have hdiv_le : γ / (k : ℝ) ≤ 1 :=
      (div_le_one (by exact_mod_cast h.1)).mpr (hγ₁.le.trans (by exact_mod_cast h.1))
    rw [abs_mul, abs_of_nonneg (div_nonneg hγ₀ (Nat.cast_nonneg k))]
    calc γ / k * |R _ - ∑ s' : S, (P a s').toReal * R s'|
        ≤ 1 * (γ ^ l * rMax st hst r₀) :=
          mul_le_mul hdiv_le hdiff_abs (abs_nonneg _) zero_le_one
      _ ≤ 1 * (1 * rMax st hst r₀) := by gcongr; exact pow_le_one₀ hγ₀ hγ₁.le
      _ = rMax st hst r₀ := by ring
  · simp [stochNoiseDiff_def, h, hrMax0]

/-- Integrability of each per-sample martingale difference `stochNoiseDiff` under
`sampleMeasure`. -/
theorem stochNoiseDiff_integrable [Fintype S] [Nonempty S] [Fintype A] [MeasurableSpace S]
    [MeasurableSingletonClass S] (st : A → S) (P : A → PMF S) (hst : Function.Surjective st)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₀ : A → ℝ} (hr₀ : ∀ a : A, r₀ a ≤ 0)
    (k T j : ℕ) (a : A) :
    Integrable (fun ω ↦ stochNoiseDiff st P hst γ r₀ k T j ω a) (sampleMeasure P k T) :=
  Integrable.of_bound
    ((stochNoiseDiff_stronglyMeasurable st P hst γ r₀ k T j a).mono
      ((stochFiltration S A k T).le (j + 1))).aestronglyMeasurable (rMax st hst r₀)
    (ae_of_all _ fun ω ↦ by
      simpa only [Real.norm_eq_abs] using stochNoiseDiff_abs_le st P hst hγ₀ hγ₁ hr₀ k T j ω a)

private lemma indep_coord_stochFiltration [Fintype A] [MeasurableSpace S] (P : A → PMF S)
    {k T j : ℕ} {p₀ : Fin T × Fin k × A} (hp₀ : ¬ (p₀.1.1 * k + p₀.2.1.1 < j)) :
    Indep (MeasurableSpace.comap (fun ω : SampleSpace S A k T ↦ ω p₀) inferInstance)
      (stochFiltration S A k T j) (sampleMeasure P k T) := by
  have hi : iIndepFun (fun p (ω : SampleSpace S A k T) ↦ ω p) (sampleMeasure P k T) :=
    sampleMeasure_def P k T ▸ iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hind := indep_iSup_of_disjoint
    (m := fun p ↦ MeasurableSpace.comap (fun ω : SampleSpace S A k T ↦ ω p) inferInstance)
    (fun p ↦ (measurable_pi_apply p).comap_le) hi
    (Set.disjoint_singleton_left.mpr (show p₀ ∉ {p : Fin T × Fin k × A | p.1.1 * k + p.2.1.1 < j}
      from hp₀))
  simpa only [Set.mem_singleton_iff, iSup_iSup_eq_left, stochFiltration_apply] using hind

/-- Martingale difference centering: the conditional expectation of `stochNoiseDiff` at `j`
given `stochFiltration S A k T j` vanishes almost everywhere. -/
theorem condExp_stochNoiseDiff_eq_zero [Fintype S] [Nonempty S] [Fintype A] [MeasurableSpace S]
    [MeasurableSingletonClass S] (st : A → S) (P : A → PMF S) (hst : Function.Surjective st)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₀ : A → ℝ} (hr₀ : ∀ a : A, r₀ a ≤ 0)
    (k T j : ℕ) (a : A) :
    (sampleMeasure P k T)[fun ω ↦ stochNoiseDiff st P hst γ r₀ k T j ω a |
        stochFiltration S A k T j] =ᵐ[sampleMeasure P k T] 0 := by
  classical
  set μ := sampleMeasure P k T
  set ℱ := stochFiltration S A k T
  by_cases h : 0 < k ∧ j < T * k
  swap
  · have hz : (fun ω ↦ stochNoiseDiff st P hst γ r₀ k T j ω a) = 0 := by
      ext ω; simp [stochNoiseDiff_def, h]
    rw [hz, condExp_zero]
  let l : ℕ := j / k
  have hl : l < T := Nat.div_lt_of_lt_mul (mul_comm T k ▸ h.2)
  let p₀ : Fin T × Fin k × A := (⟨l, hl⟩, ⟨j % k, Nat.mod_lt j h.1⟩, a)
  have hp₀_not : ¬ (p₀.1.1 * k + p₀.2.1.1 < j) := by
    have heq : p₀.1.1 * k + p₀.2.1.1 = j := by
      change l * k + j % k = j; rw [mul_comm l k, Nat.div_add_mod]
    exact heq ▸ lt_irrefl j
  have hind := indep_coord_stochFiltration P hp₀_not
  let L : S → SampleSpace S A k T → ℝ := fun s' ω ↦
    (γ / k) * stateMaxReward st hst (stochRbsReward st hst γ r₀ k T l ω) s'
  let U : S → SampleSpace S A k T → ℝ := fun s' ω ↦
    (if ω p₀ = s' then (1 : ℝ) else 0) - (P a s').toReal
  have hdecomp : (fun ω ↦ stochNoiseDiff st P hst γ r₀ k T j ω a) =
      ∑ s' ∈ Finset.univ, fun ω ↦ L s' ω * U s' ω := by
    ext ω
    rw [Finset.sum_apply, stochNoiseDiff_apply_of_lt st P hst γ r₀ h.1 h.2]
    have h1 : ∑ s' : S, L s' ω * (if ω p₀ = s' then (1 : ℝ) else 0) = L (ω p₀) ω := by
      rw [Fintype.sum_eq_single (ω p₀) (fun s' hs' ↦ by simp [hs'.symm])]; simp
    have h2 : ∑ s' : S, L s' ω * (P a s').toReal = (γ / k) * ∑ s' : S, (P a s').toReal *
        stateMaxReward st hst (stochRbsReward st hst γ r₀ k T l ω) s' := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s' _ ↦ ?_; dsimp [L]; ring
    dsimp only [U]; simp only [mul_sub, Finset.sum_sub_distrib]; rw [h1, h2]
  have hL_sm : ∀ s' : S, StronglyMeasurable[ℱ j] (L s') := fun s' ↦
    ((stateMaxReward_stronglyMeasurable st hst
      (stochRbsReward_stronglyMeasurable st hst γ r₀ k T l) s').mono
      (ℱ.mono (Nat.div_mul_le_self j k))).const_mul (γ / k)
  have hU_sm : ∀ s' : S, StronglyMeasurable[
      MeasurableSpace.comap (fun ω : SampleSpace S A k T ↦ ω p₀) inferInstance] (U s') :=
    fun s' ↦ by
      have hind_eq : (fun ω : SampleSpace S A k T ↦ if ω p₀ = s' then (1 : ℝ) else 0) =
          (Set.indicator {s'} (fun _ ↦ (1 : ℝ))) ∘ (fun ω ↦ ω p₀) := by
        ext ω; by_cases hw : ω p₀ = s' <;> simp [hw]
      exact (hind_eq ▸ ((measurable_const.indicator (measurableSet_singleton s')).comp
        (comap_measurable _)).stronglyMeasurable).sub stronglyMeasurable_const
  have hU_int : ∀ s' : S, Integrable (U s') μ := fun s' ↦
    Integrable.of_bound ((hU_sm s').mono (measurable_pi_apply p₀).comap_le).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ by
        have hp1 : (P a s').toReal ≤ 1 :=
          ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one (P a) s')
        rw [Real.norm_eq_abs, abs_le]; dsimp [U]
        split_ifs <;> constructor <;> linarith [ENNReal.toReal_nonneg (a := P a s')])
  have hLU_int : ∀ s' : S, Integrable (fun ω ↦ L s' ω * U s' ω) μ := fun s' ↦ by
    refine Integrable.of_bound
      (((hL_sm s').mono (ℱ.le j)).aestronglyMeasurable.mul (hU_int s').aestronglyMeasurable)
      ((γ / k) * rMax st hst r₀) (ae_of_all _ fun ω ↦ ?_)
    have hR_le : stateMaxReward st hst (stochRbsReward st hst γ r₀ k T l ω) s' ≤ 0 := by
      obtain ⟨b, -, hb⟩ := exists_action_stateMaxReward_eq hst _ s'
      exact hb ▸ stochRbsReward_nonpos st hst hγ₀ hr₀ k T l ω b
    have hR_ge := neg_pow_mul_rMax_le_stateMaxReward st hst hγ₀ hr₀ hl.le ω s'
    have hL_abs : |L s' ω| ≤ (γ / k) * rMax st hst r₀ := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hγ₀ (Nat.cast_nonneg k))]
      refine mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨?_, hR_le.trans (rMax_nonneg_of_nonpos hst hr₀)⟩)
        (div_nonneg hγ₀ (Nat.cast_nonneg k))
      have := mul_le_of_le_one_left (rMax_nonneg_of_nonpos hst hr₀)
        (pow_le_one₀ hγ₀ hγ₁.le (n := l))
      linarith
    have hU_abs : |U s' ω| ≤ 1 := by
      have hp1 : (P a s').toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one (P a) s')
      exact abs_le.mpr (by dsimp [U]; split_ifs <;> constructor <;>
        linarith [ENNReal.toReal_nonneg (a := P a s')])
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul hL_abs hU_abs (abs_nonneg _)
      (mul_nonneg (div_nonneg hγ₀ (Nat.cast_nonneg k)) (rMax_nonneg_of_nonpos hst hr₀))).trans_eq
      (mul_one _)
  have hterm_zero : ∀ s' : S, μ[fun ω ↦ L s' ω * U s' ω | ℱ j] =ᵐ[μ] 0 := fun s' ↦ by
    have hpull := condExp_mul_of_stronglyMeasurable_left (hL_sm s') (hLU_int s') (hU_int s')
    have hind_ce := condExp_indep_eq (measurable_pi_apply p₀).comap_le (ℱ.le j) (hU_sm s') hind
    have hint_U : ∫ ω, U s' ω ∂μ = 0 := by
      have h1 : (fun ω : SampleSpace S A k T ↦ if ω p₀ = s' then (1 : ℝ) else 0) =
          {ω : SampleSpace S A k T | ω p₀ = s'}.indicator 1 := by
        ext ω; by_cases hw : ω p₀ = s' <;> simp [hw]
      have hm_set : MeasurableSet {ω : SampleSpace S A k T | ω p₀ = s'} :=
        (measurableSet_singleton s').preimage (measurable_pi_apply p₀)
      have hint1 : Integrable (fun ω : SampleSpace S A k T ↦ if ω p₀ = s' then (1 : ℝ) else 0) μ :=
        h1 ▸ (integrable_const (1 : ℝ)).indicator hm_set
      rw [show (fun ω ↦ U s' ω) = (fun ω ↦ (if ω p₀ = s' then (1 : ℝ) else 0) - (P a s').toReal)
        from rfl, integral_sub hint1 (integrable_const _), h1, integral_indicator_one hm_set,
        integral_const, probReal_univ, smul_eq_mul, one_mul, Measure.real,
        sampleMeasure_eval_singleton P k T p₀ s']
      change (P a s').toReal - (P a s').toReal = 0; ring
    filter_upwards [hpull, hind_ce] with ω hω₁ hω₂
    change μ[L s' * U s' | ℱ j] ω = 0
    rw [hω₁, Pi.mul_apply, hω₂, hint_U, mul_zero]
  rw [hdecomp]
  have hsum := condExp_finsetSum (μ := μ) (s := Finset.univ) (fun s' _ ↦ hLU_int s') (ℱ j)
  have hsum_ae : (∑ s' ∈ Finset.univ, μ[fun ω ↦ L s' ω * U s' ω | ℱ j]) =ᵐ[μ] 0 := by
    filter_upwards [(ae_ball_iff Finset.univ.countable_toSet).mpr fun s' _ ↦ hterm_zero s']
      with ω hω
    simp only [Finset.sum_apply, Pi.zero_apply]
    exact Finset.sum_eq_zero fun s' hs' ↦ hω s' hs'
  exact hsum.trans hsum_ae

private lemma hasSubgaussianMGF_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X : Ω → ℝ} {c₁ c₂ : ℝ≥0} (h : HasSubgaussianMGF X c₁ μ) (hc : c₁ ≤ c₂) :
    HasSubgaussianMGF X c₂ μ :=
  ⟨h.integrable_exp_mul, fun t ↦ (h.mgf_le t).trans (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hc)
      (sq_nonneg t)) (by norm_num)))⟩

/-- Sub-Gaussian MGF bound for the cumulative noise $Z_t(a)$ with sharp variance proxy
$\gamma^2 r_{\max}^2 / (4 k (1 - \gamma^2))$. -/
theorem hasSubgaussianMGF_cumStochNoise [Fintype S] [Nonempty S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₀ : A → ℝ}
    (hr₀ : ∀ a : A, r₀ a ≤ 0) {k T t : ℕ} (hk : 0 < k) (htT : t ≤ T) (a : A) :
    HasSubgaussianMGF (fun ω ↦ cumStochNoise st P hst γ r₀ k T t ω a)
      (Real.toNNReal (γ ^ 2 * (rMax st hst r₀) ^ 2 / (4 * k * (1 - γ ^ 2))))
      (sampleMeasure P k T) := by
  set μ := sampleMeasure P k T
  set ℱ := stochFiltration S A k T
  let aB : ℕ → SampleSpace S A k T → ℝ := fun j ω ↦
    if hj : j < T * k then (γ / k) * (-(γ ^ (j / k) * rMax st hst r₀) - ∑ s' : S,
      (P a s').toReal * stateMaxReward st hst (stochRbsReward st hst γ r₀ k T (j / k) ω) s')
    else 0
  let bB : ℕ → SampleSpace S A k T → ℝ := fun j ω ↦
    if hj : j < T * k then (γ / k) * (0 - ∑ s' : S, (P a s').toReal *
      stateMaxReward st hst (stochRbsReward st hst γ r₀ k T (j / k) ω) s')
    else 0
  let w : ℕ → ℝ := fun j ↦ (γ * rMax st hst r₀) * γ ^ (j / k) / k
  have hsm : ∀ j < t * k, StronglyMeasurable[ℱ j] (fun ω ↦
      ∑ s' : S, (P a s').toReal *
        stateMaxReward st hst (stochRbsReward st hst γ r₀ k T (j / k) ω) s') := fun j _ ↦
    Finset.stronglyMeasurable_fun_sum Finset.univ fun s' _ ↦
      ((stateMaxReward_stronglyMeasurable st hst
        (stochRbsReward_stronglyMeasurable st hst γ r₀ k T (j / k)) s').mono
        (ℱ.mono (Nat.div_mul_le_self j k))).const_mul _
  have ha_sm : ∀ j < t * k, StronglyMeasurable[ℱ j] (aB j) := fun j hj ↦ by
    have hjT : j < T * k := lt_of_lt_of_le hj (Nat.mul_le_mul_right k htT)
    simp only [aB, hjT, ↓reduceDIte]
    exact (stronglyMeasurable_const.sub (hsm j hj)).const_mul _
  have hb_sm : ∀ j < t * k, StronglyMeasurable[ℱ j] (bB j) := fun j hj ↦ by
    have hjT : j < T * k := lt_of_lt_of_le hj (Nat.mul_le_mul_right k htT)
    simp only [bB, hjT, ↓reduceDIte]
    exact (stronglyMeasurable_const.sub (hsm j hj)).const_mul _
  have hbound : ∀ j < t * k, ∀ᵐ ω ∂μ,
      stochNoiseDiff st P hst γ r₀ k T j ω a ∈ Set.Icc (aB j ω) (bB j ω) := fun j hj ↦
    ae_of_all _ fun ω ↦ by
      have hjT : j < T * k := lt_of_lt_of_le hj (Nat.mul_le_mul_right k htT)
      have hl : j / k < T := Nat.div_lt_of_lt_mul (mul_comm T k ▸ hjT)
      simp only [aB, bB, hjT, ↓reduceDIte, stochNoiseDiff_apply_of_lt st P hst γ r₀ hk hjT,
        Set.mem_Icc]
      have hlo := neg_pow_mul_rMax_le_stateMaxReward st hst hγ₀ hr₀ hl.le ω
        (ω (⟨j / k, hl⟩, ⟨j % k, Nat.mod_lt j hk⟩, a))
      have hhi : stateMaxReward st hst (stochRbsReward st hst γ r₀ k T (j / k) ω)
          (ω (⟨j / k, hl⟩, ⟨j % k, Nat.mod_lt j hk⟩, a)) ≤ 0 := by
        obtain ⟨b, -, hb⟩ := exists_action_stateMaxReward_eq hst
          (stochRbsReward st hst γ r₀ k T (j / k) ω) _
        exact hb ▸ stochRbsReward_nonpos st hst hγ₀ hr₀ k T (j / k) ω b
      exact ⟨mul_le_mul_of_nonneg_left (sub_le_sub_right hlo _)
          (div_nonneg hγ₀ (Nat.cast_nonneg k)),
        mul_le_mul_of_nonneg_left (sub_le_sub_right hhi _)
          (div_nonneg hγ₀ (Nat.cast_nonneg k))⟩
  have hwidth : ∀ j < t * k, ∀ᵐ ω ∂μ, bB j ω - aB j ω ≤ w j := fun j hj ↦
    ae_of_all _ fun ω ↦ by
      have hjT : j < T * k := lt_of_lt_of_le hj (Nat.mul_le_mul_right k htT)
      simp only [aB, bB, w, hjT, ↓reduceDIte]; apply le_of_eq; ring
  have hsub := hasSubgaussianMGF_sum_range_of_predictable_Icc ℱ (t * k)
    (fun j _ ↦ stochNoiseDiff_stronglyMeasurable st P hst γ r₀ k T j a)
    (fun j _ ↦ stochNoiseDiff_integrable st P hst hγ₀ hγ₁ hr₀ k T j a)
    (fun j _ ↦ condExp_stochNoiseDiff_eq_zero st P hst hγ₀ hγ₁ hr₀ k T j a)
    ha_sm hb_sm hbound hwidth
  have hcongr : (fun ω ↦ ∑ j ∈ Finset.range (t * k), stochNoiseDiff st P hst γ r₀ k T j ω a) =ᵐ[μ]
      (fun ω ↦ cumStochNoise st P hst γ r₀ k T t ω a) :=
    ae_of_all _ fun ω ↦ (cumStochNoise_eq_sum_range_mul st P hst γ r₀ hk htT ω a).symm
  have hproxy : ∑ j ∈ Finset.range (t * k), Real.toNNReal (w j ^ 2 / 4) ≤
      Real.toNNReal (γ ^ 2 * (rMax st hst r₀) ^ 2 / (4 * k * (1 - γ ^ 2))) := by
    have heq : (∑ j ∈ Finset.range (t * k), Real.toNNReal (w j ^ 2 / 4)) =
        ∑ j ∈ Finset.range (t * k),
          Real.toNNReal (((γ * rMax st hst r₀ / 2) * γ ^ (j / k) / k) ^ 2) :=
      Finset.sum_congr rfl fun j _ ↦ by simp only [w]; congr 1; ring
    have hle := sum_range_mul_div_sq_pow_nnreal_le hγ₀ hγ₁ (γ * rMax st hst r₀ / 2) t k
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have h1γ2 : 1 - γ ^ 2 ≠ 0 := by nlinarith
    have hrhs : (γ * rMax st hst r₀ / 2) ^ 2 / ((k : ℝ) * (1 - γ ^ 2)) =
        γ ^ 2 * (rMax st hst r₀) ^ 2 / (4 * k * (1 - γ ^ 2)) := by
      field_simp [hk0, h1γ2]; ring
    rwa [heq, ← hrhs]
  exact hasSubgaussianMGF_le (hsub.congr hcongr) hproxy

/-- Sub-Gaussian MGF bound for the cumulative noise $Z_t(a)$ with variance proxy
$\sigma^2 = r_{\max}^2 / (k (1 - \gamma^2))$. -/
theorem hasSubgaussianMGF_cumStochNoise_paper [Fintype S] [Nonempty S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₀ : A → ℝ}
    (hr₀ : ∀ a : A, r₀ a ≤ 0) {k T t : ℕ} (hk : 0 < k) (htT : t ≤ T) (a : A) :
    HasSubgaussianMGF (fun ω ↦ cumStochNoise st P hst γ r₀ k T t ω a)
      (Real.toNNReal ((rMax st hst r₀) ^ 2 / (k * (1 - γ ^ 2))))
      (sampleMeasure P k T) := by
  refine hasSubgaussianMGF_le (hasSubgaussianMGF_cumStochNoise st P hst hγ₀ hγ₁ hr₀ hk htT a)
    (Real.toNNReal_le_toNNReal ?_)
  have hden : 0 < (k : ℝ) * (1 - γ ^ 2) := mul_pos (Nat.cast_pos.mpr hk) (by nlinarith)
  calc γ ^ 2 * (rMax st hst r₀) ^ 2 / (4 * k * (1 - γ ^ 2))
      ≤ (rMax st hst r₀) ^ 2 / (4 * k * (1 - γ ^ 2)) :=
          div_le_div_of_nonneg_right
            (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)) (by linarith)
    _ ≤ (rMax st hst r₀) ^ 2 / (k * (1 - γ ^ 2)) := by
          rw [show (4 : ℝ) * k * (1 - γ ^ 2) = 4 * (k * (1 - γ ^ 2)) by ring]
          exact div_le_div_of_nonneg_left (sq_nonneg _) hden (by linarith)

/-- Finite-maximum sub-Gaussian tail bound for the $\ell^\infty$ norm of `cumStochNoise`. -/
theorem measureReal_norm_cumStochNoise_ge_le [Fintype S] [Nonempty S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₀ : A → ℝ}
    (hr₀ : ∀ a : A, r₀ a ≤ 0) {k T t : ℕ} (hk : 0 < k) (htT : t ≤ T) {δ : ℝ} (hδ : 0 ≤ δ) :
    (sampleMeasure P k T).real {ω | δ ≤ ‖cumStochNoise st P hst γ r₀ k T t ω‖} ≤
      2 * Fintype.card A *
        Real.exp (-δ ^ 2 / (2 * (Real.toNNReal (γ ^ 2 * (rMax st hst r₀) ^ 2 /
          (4 * k * (1 - γ ^ 2))) : ℝ))) := by
  have := nonempty_of_surjective hst
  exact measureReal_pi_norm_ge_le_of_hasSubgaussianMGF
    (fun a ↦ hasSubgaussianMGF_cumStochNoise st P hst hγ₀ hγ₁ hr₀ hk htT a) hδ

/-- Coordinatewise strong measurability of `cumStochNoise` on the product sample space. -/
theorem cumStochNoise_stronglyMeasurable [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (r₀ : A → ℝ) (k T t : ℕ) (a : A) :
    StronglyMeasurable (fun ω ↦ cumStochNoise st P hst γ r₀ k T t ω a) := by
  refine Finset.stronglyMeasurable_fun_sum (Finset.range t) fun l _ ↦ ?_
  by_cases hl : l < T
  · have hR : ∀ s' : S, StronglyMeasurable (fun ω : SampleSpace S A k T ↦
        stateMaxReward st hst (stochRbsReward st hst γ r₀ k T l ω) s') := fun s' ↦
      (stateMaxReward_stronglyMeasurable st hst
        (stochRbsReward_stronglyMeasurable st hst γ r₀ k T l) s').mono
        ((stochFiltration S A k T).le (l * k))
    simp_rw [stochNoise_apply_lt st P hst γ r₀ k T hl, div_eq_mul_inv]
    refine (((Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_).mul_const
      (k : ℝ)⁻¹).sub (Finset.stronglyMeasurable_fun_sum Finset.univ fun s' _ ↦
        (hR s').const_mul _)).const_mul γ
    exact stronglyMeasurable_eval_of_measurable (measurable_pi_apply ((⟨l, hl⟩ : Fin T), i, a)) hR
  · have hzero : (fun ω : SampleSpace S A k T ↦ stochNoise st P hst γ r₀ k T l ω a) = 0 := by
      ext ω; exact stochNoise_apply_ge st P hst γ r₀ k T (Nat.not_lt.mp hl) ω a
    exact hzero ▸ stronglyMeasurable_const

/-- Strong measurability of the $\ell^\infty$ norm of `cumStochNoise`. -/
lemma norm_cumStochNoise_stronglyMeasurable [Fintype S] [Nonempty S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (r₀ : A → ℝ) (k T t : ℕ) :
    StronglyMeasurable (fun ω ↦ ‖cumStochNoise st P hst γ r₀ k T t ω‖) := by
  have := nonempty_of_surjective hst
  have heq : (fun ω : SampleSpace S A k T ↦ ‖cumStochNoise st P hst γ r₀ k T t ω‖) =
      fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun a ↦ |cumStochNoise st P hst γ r₀ k T t ω a|) := by
    ext ω
    refine le_antisymm ?_ (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (cumStochNoise st P hst γ r₀ k T t ω) a)
    refine (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans
      (Finset.le_sup' (fun b ↦ |cumStochNoise st P hst γ r₀ k T t ω b|)
        (Finset.mem_univ (Classical.arbitrary A))))).mpr fun a ↦ ?_
    rw [Real.norm_eq_abs]
    exact Finset.le_sup' (fun b ↦ |cumStochNoise st P hst γ r₀ k T t ω b|) (Finset.mem_univ a)
  rw [heq]
  exact stronglyMeasurable_finset_sup' Finset.univ_nonempty fun a _ ↦
    continuous_abs.comp_stronglyMeasurable (cumStochNoise_stronglyMeasurable st P hst γ r₀ k T t a)

/-- Integrability of the $\ell^\infty$ norm of `cumStochNoise` under `sampleMeasure`. -/
theorem integrable_norm_cumStochNoise [Fintype S] [Nonempty S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₀ : A → ℝ}
    (hr₀ : ∀ a : A, r₀ a ≤ 0) {k T t : ℕ} (hk : 0 < k) (htT : t ≤ T) :
    Integrable (fun ω ↦ ‖cumStochNoise st P hst γ r₀ k T t ω‖) (sampleMeasure P k T) := by
  have hsum_int : Integrable (fun ω ↦ ∑ a : A, |cumStochNoise st P hst γ r₀ k T t ω a|)
      (sampleMeasure P k T) :=
    integrable_finsetSum Finset.univ fun a _ ↦
      (hasSubgaussianMGF_cumStochNoise st P hst hγ₀ hγ₁ hr₀ hk htT a).integrable.abs
  refine hsum_int.mono'
    (norm_cumStochNoise_stronglyMeasurable st P hst γ r₀ k T t).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mpr fun a ↦ ?_
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun b ↦ |cumStochNoise st P hst γ r₀ k T t ω b|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)

end MartingaleConcentration

end Papers.arxiv_2407_06712
