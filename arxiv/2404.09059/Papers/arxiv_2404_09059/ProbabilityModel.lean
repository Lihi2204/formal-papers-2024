module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prajakta Bedekar, Rayanne A. Luke, Anthony
   J. Kearsley, "Prevalence estimation methods for time-dependent antibody kinetics of infected
   and vaccinated individuals: a graph-theoretic approach", arXiv:2404.09059 (v1),
   https://arxiv.org/abs/2404.09059. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09059.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Probability Models and Recursive Prevalence Estimators

Formalization of Section 3 (`sec:prob_models` and `sec:prev_est`) of `arXiv:2404.09059v1`:
rearranged measurement probability densities, nonnegativity and unit normalization of $Q(\mathbf{r},
T)$, measurable 3-partition subdomain probability identities, the $2 \times 2$ subdomain linear
system, and the recursive incidence and prevalence estimators $\hat{\mathbf{f}}$,
$\hat{\mathbf{q}}$, and $\hat{q}_N$ with exact recovery under noiseless subdomain probabilities.

## Main declarations

- `Papers.«arxiv-2404.09059».measDensity_eq_rearranged`: rearranged measurement density in terms of
  $N(\mathbf{r})$ and excess personal-timeline densities $R(\mathbf{r}, T - t) - N(\mathbf{r})$ and
  $W(\mathbf{r}, T - t) - N(\mathbf{r})$.
- `Papers.«arxiv-2404.09059».measDensity_nonneg`,
  `Papers.«arxiv-2404.09059».integrable_measDensity`,
  `Papers.«arxiv-2404.09059».integral_measDensity_eq_one`: nonnegativity, integrability, and unit
  total mass of $Q(\cdot, T)$.
- `Papers.«arxiv-2404.09059».subdomainProb_partition_sum`,
  `Papers.«arxiv-2404.09059».subdomainMeasProb_eq`: subdomain additivity over measurable
  3-partitions and linear subdomain measurement equations.
- `Papers.«arxiv-2404.09059».measVec_eq_linearSystem`,
  `Papers.«arxiv-2404.09059».incVec_eq_inv_mulVec`: $2 \times 2$ matrix equation and inversion for
  incidence vectors $\mathbf{f}(T)$.
- `Papers.«arxiv-2404.09059».estIncVec`, `Papers.«arxiv-2404.09059».estPrevVec`,
  `Papers.«arxiv-2404.09059».estNaivePrev`: recursive incidence and prevalence estimators and
  exact recovery theorems (`estIncVec_of_exact`, `estPrevVec_of_exact`, `estNaivePrev_of_exact`).

## Source correspondence

- `main.tex`, Section 3.1 (`sec:prob_models`,
  Eqs. `eq:Q`--`eq:Q_orig`) and Section 3.2 (`sec:prev_est`, Eqs. `eq:partition`--`eq:f0_est` and
  surrounding equations).
-/

public section

namespace Papers.arxiv_2404_09059

open MeasureTheory Finset
open scoped Matrix

private lemma integrable_sum_range {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (n : ℕ) (f : ℕ → Ω → ℝ) (hf : ∀ t < n, Integrable (f t) μ) :
    Integrable (fun r ↦ ∑ t ∈ range n, f t r) μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have heq : (fun r ↦ ∑ t ∈ range (n + 1), f t r) =
        fun r ↦ (∑ t ∈ range n, f t r) + f n r :=
      funext fun r ↦ sum_range_succ _ n
    rw [heq]
    exact (ih fun t ht ↦ hf t (Nat.lt_succ_of_lt ht)).add (hf n (Nat.lt_succ_self n))

private lemma integral_sum_range {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (n : ℕ) (f : ℕ → Ω → ℝ) (hf : ∀ t < n, Integrable (f t) μ) :
    ∫ r, (∑ t ∈ range n, f t r) ∂μ = ∑ t ∈ range n, ∫ r, f t r ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have heq : (fun r ↦ ∑ t ∈ range (n + 1), f t r) =
        fun r ↦ (∑ t ∈ range n, f t r) + f n r :=
      funext fun r ↦ sum_range_succ _ n
    rw [heq,
      integral_add (integrable_sum_range n f fun t ht ↦ hf t (Nat.lt_succ_of_lt ht))
        (hf n (Nat.lt_succ_self n)),
      ih fun t ht ↦ hf t (Nat.lt_succ_of_lt ht), sum_range_succ]

/-! ### Rearranged measurement density, nonnegativity, and normalization -/

/-- Clearing the denominator $q_I(T)$ in $q_I(T) I(\mathbf{r}, T)$, including when $q_I(T) = 0$. -/
theorem qI_mul_condInfectedDensity {Ω : Type*} {fI fV : ℕ → ℝ}
    (hf : IsValidIncidence fI fV) (R : Ω → ℕ → ℝ) (r : Ω) (T : ℕ) :
    qI fI T * condInfectedDensity R fI r T = ∑ t ∈ range (T + 1), R r (T - t) * fI t := by
  rw [condInfectedDensity_def, mul_sum]
  refine sum_congr rfl fun t ht ↦ ?_
  by_cases hq : qI fI T = 0
  · have hle : t ≤ T := Nat.le_of_lt_succ (mem_range.mp ht)
    have hft : fI t = 0 := hf.fI_eq_zero_of_qI_eq_zero hq hle
    simp [hq, hft]
  · rw [← mul_assoc, mul_comm (qI fI T), mul_assoc, mul_div_cancel₀ _ hq]

/-- Clearing the denominator $q_V(T)$ in $q_V(T) V(\mathbf{r}, T)$, including when $q_V(T) = 0$. -/
theorem qV_mul_condVaccinatedDensity {Ω : Type*} {fI fV : ℕ → ℝ}
    (hf : IsValidIncidence fI fV) (W : Ω → ℕ → ℝ) (r : Ω) (T : ℕ) :
    qV fV T * condVaccinatedDensity W fV r T = ∑ t ∈ range (T + 1), W r (T - t) * fV t := by
  rw [condVaccinatedDensity_def, mul_sum]
  refine sum_congr rfl fun t ht ↦ ?_
  by_cases hq : qV fV T = 0
  · have hle : t ≤ T := Nat.le_of_lt_succ (mem_range.mp ht)
    have hft : fV t = 0 := hf.fV_eq_zero_of_qV_eq_zero hq hle
    simp [hq, hft]
  · rw [← mul_assoc, mul_comm (qV fV T), mul_assoc, mul_div_cancel₀ _ hq]

/-- Unrearranged linear combination form of $Q(\mathbf{r}, T)$ over $t \in \{0, \dots, T\}$. -/
theorem measDensity_eq_sum {Ω : Type*} {fI fV : ℕ → ℝ}
    (hf : IsValidIncidence fI fV) (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) (r : Ω) (T : ℕ) :
    measDensity N R W fI fV r T =
      qN fI fV T * N r + ∑ t ∈ range (T + 1), R r (T - t) * fI t +
        ∑ t ∈ range (T + 1), W r (T - t) * fV t := by
  rw [measDensity_def, qI_mul_condInfectedDensity hf, qV_mul_condVaccinatedDensity hf]

/-- Previous-step naive form of $Q(\mathbf{r}, T)$ separating $q_N(T - 1) N(\mathbf{r})$ and
personal-timeline responses for $t < T$. -/
theorem measDensity_eq_qNPrev_add {Ω : Type*} {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ}
    (hf : IsValidIncidence fI fV) (hR0 : ∀ r, R r 0 = N r) (hW0 : ∀ r, W r 0 = N r)
    (r : Ω) (T : ℕ) :
    measDensity N R W fI fV r T =
      qNPrev fI fV T * N r + ∑ t ∈ range T, R r (T - t) * fI t +
        ∑ t ∈ range T, W r (T - t) * fV t := by
  rw [measDensity_eq_sum hf, sum_range_succ, sum_range_succ, Nat.sub_self, hR0, hW0,
    qNPrev_eq_qN_add]
  ring

/-- Rearranged measurement density $Q(\mathbf{r}, T)$ (Eq. `eq:Q_orig` of `arXiv:2404.09059v1`). -/
theorem measDensity_eq_rearranged {Ω : Type*} {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ}
    (hf : IsValidIncidence fI fV) (hR0 : ∀ r, R r 0 = N r) (hW0 : ∀ r, W r 0 = N r)
    (r : Ω) (T : ℕ) :
    measDensity N R W fI fV r T =
      N r + ∑ t ∈ range T, (R r (T - t) - N r) * fI t +
        ∑ t ∈ range T, (W r (T - t) - N r) * fV t := by
  rw [measDensity_eq_qNPrev_add hf hR0 hW0, qNPrev_def, qIPrev_def, qVPrev_def]
  simp only [sub_mul, sum_sub_distrib, ← mul_sum]
  ring

/-- At $T = 0$, the measurement density equals the naive density $N(\mathbf{r})$. -/
theorem measDensity_zero {Ω : Type*} {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ}
    (hf : IsValidIncidence fI fV) (hR0 : ∀ r, R r 0 = N r) (hW0 : ∀ r, W r 0 = N r)
    (r : Ω) :
    measDensity N R W fI fV r 0 = N r := by
  simp [measDensity_eq_rearranged hf hR0 hW0]

/-- Pointwise nonnegativity of the measurement density $Q(\mathbf{r}, T)$. -/
theorem measDensity_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ}
    (hf : IsValidIncidence fI fV) (hk : IsValidKineticsModel μ N R W) (r : Ω) (T : ℕ) :
    0 ≤ measDensity N R W fI fV r T := by
  rw [measDensity_eq_sum hf]
  have h0 : 0 ≤ qN fI fV T * N r := mul_nonneg (hf.qN_nonneg T) (hk.N_nonneg r)
  have hI : 0 ≤ ∑ t ∈ range (T + 1), R r (T - t) * fI t :=
    sum_nonneg fun t _ ↦ mul_nonneg (hk.R_nonneg r (T - t)) (hf.fI_nonneg t)
  have hV : 0 ≤ ∑ t ∈ range (T + 1), W r (T - t) * fV t :=
    sum_nonneg fun t _ ↦ mul_nonneg (hk.W_nonneg r (T - t)) (hf.fV_nonneg t)
  linarith

/-- Bochner integrability of $r \mapsto Q(r, T)$ when $N$, $R(\cdot, k)$, and $W(\cdot, k)$ are
integrable. -/
theorem integrable_measDensity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ}
    (hf : IsValidIncidence fI fV)
    (hN : Integrable N μ)
    (hR : ∀ t, Integrable (fun r ↦ R r t) μ)
    (hW : ∀ t, Integrable (fun r ↦ W r t) μ)
    (T : ℕ) :
    Integrable (fun r ↦ measDensity N R W fI fV r T) μ := by
  have heq : (fun r ↦ measDensity N R W fI fV r T) =
      fun r ↦ qN fI fV T * N r + ∑ t ∈ range (T + 1), R r (T - t) * fI t +
        ∑ t ∈ range (T + 1), W r (T - t) * fV t :=
    funext fun r ↦ measDensity_eq_sum hf N R W r T
  rw [heq]
  refine ((hN.const_mul _).add ?_).add ?_
  · exact integrable_sum_range (T + 1) (fun t r ↦ R r (T - t) * fI t)
      fun t _ ↦ (hR (T - t)).mul_const _
  · exact integrable_sum_range (T + 1) (fun t r ↦ W r (T - t) * fV t)
      fun t _ ↦ (hW (T - t)).mul_const _

/-- Total probability mass normalization $\int_\Omega Q(r, T) \, d\mu(r) = 1$. -/
theorem integral_measDensity_eq_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ}
    (hf : IsValidIncidence fI fV) (hk : IsValidKineticsModel μ N R W)
    (hN : Integrable N μ)
    (hR : ∀ t, Integrable (fun r ↦ R r t) μ)
    (hW : ∀ t, Integrable (fun r ↦ W r t) μ)
    (T : ℕ) :
    ∫ r, measDensity N R W fI fV r T ∂μ = 1 := by
  have heq : (fun r ↦ measDensity N R W fI fV r T) =
      fun r ↦ qN fI fV T * N r + ∑ t ∈ range (T + 1), R r (T - t) * fI t +
        ∑ t ∈ range (T + 1), W r (T - t) * fV t :=
    funext fun r ↦ measDensity_eq_sum hf N R W r T
  have hIint : Integrable (fun r ↦ ∑ t ∈ range (T + 1), R r (T - t) * fI t) μ :=
    integrable_sum_range (T + 1) (fun t r ↦ R r (T - t) * fI t)
      fun t _ ↦ (hR (T - t)).mul_const _
  have hVint : Integrable (fun r ↦ ∑ t ∈ range (T + 1), W r (T - t) * fV t) μ :=
    integrable_sum_range (T + 1) (fun t r ↦ W r (T - t) * fV t)
      fun t _ ↦ (hW (T - t)).mul_const _
  rw [heq,
    integral_add
      (f := fun r ↦ qN fI fV T * N r + ∑ t ∈ range (T + 1), R r (T - t) * fI t)
      (g := fun r ↦ ∑ t ∈ range (T + 1), W r (T - t) * fV t)
      ((hN.const_mul _).add hIint) hVint,
    integral_add (f := fun r ↦ qN fI fV T * N r)
      (g := fun r ↦ ∑ t ∈ range (T + 1), R r (T - t) * fI t)
      (hN.const_mul _) hIint,
    integral_const_mul,
    integral_sum_range (T + 1) (fun t r ↦ R r (T - t) * fI t)
      fun t _ ↦ (hR (T - t)).mul_const _,
    integral_sum_range (T + 1) (fun t r ↦ W r (T - t) * fV t)
      fun t _ ↦ (hW (T - t)).mul_const _]
  simp only [integral_mul_const, hk.N_integral, hk.R_integral, hk.W_integral, mul_one, one_mul]
  rw [← qI_def, ← qV_def, qN_add_qI_add_qV]

/-! ### Measurable 3-partition subdomain sums and linear subdomain equations -/

/-- Additivity of subdomain probability mass over a measurable 3-partition $\{D_1, D_2, D_3\}$. -/
theorem subdomainProb_partition_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D₁ D₂ D₃ : Set Ω} (hp : MeasurablePartition3 Ω D₁ D₂ D₃)
    {g : Ω → ℝ} (hg : Integrable g μ) :
    subdomainProb μ D₁ g + subdomainProb μ D₂ g + subdomainProb μ D₃ g = ∫ r, g r ∂μ := by
  have h12_3 : Disjoint (D₁ ∪ D₂) D₃ := Set.disjoint_union_left.mpr ⟨hp.disjoint_13, hp.disjoint_23⟩
  rw [subdomainProb_def, subdomainProb_def, subdomainProb_def,
    ← setIntegral_union hp.disjoint_12 hp.measurable_D₂ hg.integrableOn hg.integrableOn,
    ← setIntegral_union h12_3 hp.measurable_D₃ hg.integrableOn hg.integrableOn,
    hp.union_eq, setIntegral_univ]

/-- Corollary of `subdomainProb_partition_sum` when $\int_\Omega g \, d\mu = 1$
(Eq. `eq:totalTo1`). -/
theorem subdomainProb_partition_sum_eq_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D₁ D₂ D₃ : Set Ω} (hp : MeasurablePartition3 Ω D₁ D₂ D₃)
    {g : Ω → ℝ} (hg : Integrable g μ) (hg1 : ∫ r, g r ∂μ = 1) :
    subdomainProb μ D₁ g + subdomainProb μ D₂ g + subdomainProb μ D₃ g = 1 := by
  rw [subdomainProb_partition_sum hp hg, hg1]

/-- Time-indexed version of `subdomainProb_partition_sum` (Eq. `eq:totalTo1`). -/
theorem subdomainTimeProb_partition_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D₁ D₂ D₃ : Set Ω} (hp : MeasurablePartition3 Ω D₁ D₂ D₃)
    {G : Ω → ℕ → ℝ} (t : ℕ) (hG : Integrable (fun r ↦ G r t) μ) :
    subdomainTimeProb μ D₁ G t + subdomainTimeProb μ D₂ G t + subdomainTimeProb μ D₃ G t =
      ∫ r, G r t ∂μ := by
  rw [subdomainTimeProb_def, subdomainTimeProb_def, subdomainTimeProb_def,
    ← subdomainProb_def, ← subdomainProb_def, ← subdomainProb_def]
  exact subdomainProb_partition_sum hp hG

/-- Subdomain measurement probability equation (Eq. `eq:Q_j` of `arXiv:2404.09059v1`). -/
theorem subdomainMeasProb_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ}
    (hf : IsValidIncidence fI fV) (hk : IsValidKineticsModel μ N R W)
    (hN : Integrable N μ)
    (hR : ∀ t, Integrable (fun r ↦ R r t) μ)
    (hW : ∀ t, Integrable (fun r ↦ W r t) μ)
    (D : Set Ω) (T : ℕ) :
    subdomainTimeProb μ D (measDensity N R W fI fV) T =
      subdomainProb μ D N +
        ∑ t ∈ range T, (subdomainTimeProb μ D R (T - t) - subdomainProb μ D N) * fI t +
        ∑ t ∈ range T, (subdomainTimeProb μ D W (T - t) - subdomainProb μ D N) * fV t := by
  rw [subdomainTimeProb_def]
  have heq : (fun r ↦ measDensity N R W fI fV r T) =
      fun r ↦ N r + ∑ t ∈ range T, (R r (T - t) - N r) * fI t +
        ∑ t ∈ range T, (W r (T - t) - N r) * fV t :=
    funext fun r ↦ measDensity_eq_rearranged hf hk.R_zero hk.W_zero r T
  have hIint : IntegrableOn (fun r ↦ ∑ t ∈ range T, (R r (T - t) - N r) * fI t) D μ :=
    integrable_sum_range T (fun t r ↦ (R r (T - t) - N r) * fI t)
      fun t _ ↦ (((hR (T - t)).sub hN).mul_const _).integrableOn
  have hVint : IntegrableOn (fun r ↦ ∑ t ∈ range T, (W r (T - t) - N r) * fV t) D μ :=
    integrable_sum_range T (fun t r ↦ (W r (T - t) - N r) * fV t)
      fun t _ ↦ (((hW (T - t)).sub hN).mul_const _).integrableOn
  rw [heq,
    integral_add
      (f := fun r ↦ N r + ∑ t ∈ range T, (R r (T - t) - N r) * fI t)
      (g := fun r ↦ ∑ t ∈ range T, (W r (T - t) - N r) * fV t)
      (hN.integrableOn.add hIint) hVint,
    integral_add (f := N)
      (g := fun r ↦ ∑ t ∈ range T, (R r (T - t) - N r) * fI t)
      hN.integrableOn hIint,
    integral_sum_range T (fun t r ↦ (R r (T - t) - N r) * fI t)
      fun t _ ↦ (((hR (T - t)).sub hN).mul_const _).integrableOn,
    integral_sum_range T (fun t r ↦ (W r (T - t) - N r) * fV t)
      fun t _ ↦ (((hW (T - t)).sub hN).mul_const _).integrableOn]
  simp only [integral_mul_const]
  simp_rw [integral_sub (hR _).integrableOn hN.integrableOn,
    integral_sub (hW _).integrableOn hN.integrableOn]
  simp_rw [← subdomainTimeProb_def]
  simp only [← subdomainProb_def]

/-- Previous-step naive form of the subdomain measurement probability (Eq. `eq:totalProb`). -/
theorem subdomainTimeProb_measDensity_eq_qNPrev_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ}
    (hf : IsValidIncidence fI fV) (hk : IsValidKineticsModel μ N R W)
    (hN : Integrable N μ)
    (hR : ∀ t, Integrable (fun r ↦ R r t) μ)
    (hW : ∀ t, Integrable (fun r ↦ W r t) μ)
    (D : Set Ω) (T : ℕ) :
    subdomainTimeProb μ D (measDensity N R W fI fV) T =
      qNPrev fI fV T * subdomainProb μ D N +
        ∑ t ∈ range T, subdomainTimeProb μ D R (T - t) * fI t +
        ∑ t ∈ range T, subdomainTimeProb μ D W (T - t) * fV t := by
  rw [subdomainMeasProb_eq hf hk hN hR hW, qNPrev_def, qIPrev_def, qVPrev_def]
  simp only [sub_mul, sum_sub_distrib, ← mul_sum]
  ring

/-! ### $2 \times 2$ linear system and recursive prevalence estimators -/

private lemma response_sub_naive_mulVec_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) (fI fV : ℕ → ℝ) (D₁ D₂ : Set Ω) (k t : ℕ) (i : Fin 2) :
    ((responseMat μ R W D₁ D₂ k - naiveMat μ N D₁ D₂) *ᵥ incVec fI fV t) i =
      (subdomainTimeProb μ (if i = 0 then D₁ else D₂) R k -
        subdomainProb μ (if i = 0 then D₁ else D₂) N) * fI t +
      (subdomainTimeProb μ (if i = 0 then D₁ else D₂) W k -
        subdomainProb μ (if i = 0 then D₁ else D₂) N) * fV t := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp only [Matrix.sub_apply, responseMat_apply, naiveMat_apply, incVec_apply,
    Fin.isValue, ↓reduceIte, one_ne_zero]
  split_ifs <;> rfl

/-- $2 \times 2$ subdomain linear system relating $\mathbf{Q}(T + 1)$ to $\mathbf{f}(T)$ and
earlier incidences $\mathbf{f}(0), \dots, \mathbf{f}(T - 1)$ (Section 3.2 of
`arXiv:2404.09059v1`). -/
theorem measVec_eq_linearSystem {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ}
    (hf : IsValidIncidence fI fV) (hk : IsValidKineticsModel μ N R W)
    (hN : Integrable N μ)
    (hR : ∀ t, Integrable (fun r ↦ R r t) μ)
    (hW : ∀ t, Integrable (fun r ↦ W r t) μ)
    (D₁ D₂ : Set Ω) (T : ℕ) :
    measVec μ N R W fI fV D₁ D₂ (T + 1) =
      (responseMat μ R W D₁ D₂ 1 - naiveMat μ N D₁ D₂) *ᵥ incVec fI fV T +
        naiveVec μ N D₁ D₂ +
        ∑ t ∈ range T,
          (responseMat μ R W D₁ D₂ (T + 1 - t) - naiveMat μ N D₁ D₂) *ᵥ incVec fI fV t := by
  ext i
  simp only [Pi.add_apply, Finset.sum_apply, measVec_apply, naiveVec_apply,
    response_sub_naive_mulVec_apply]
  rw [subdomainMeasProb_eq hf hk hN hR hW, sum_range_succ, sum_range_succ, sum_add_distrib]
  have hsub : T + 1 - T = 1 := by omega
  rw [hsub]
  have hite : (if i = 0 then subdomainProb μ D₁ N else subdomainProb μ D₂ N) =
      subdomainProb μ (if i = 0 then D₁ else D₂) N := by
    split_ifs <;> rfl
  rw [hite]
  ring

/-- Inversion of the $2 \times 2$ linear system when $\mathbf{M}(1) - \mathbf{N}^*$ is
invertible. -/
theorem incVec_eq_inv_mulVec {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ}
    (hf : IsValidIncidence fI fV) (hk : IsValidKineticsModel μ N R W)
    (hN : Integrable N μ)
    (hR : ∀ t, Integrable (fun r ↦ R r t) μ)
    (hW : ∀ t, Integrable (fun r ↦ W r t) μ)
    {D₁ D₂ : Set Ω}
    (hinv : IsUnit (responseMat μ R W D₁ D₂ 1 - naiveMat μ N D₁ D₂))
    (T : ℕ) :
    incVec fI fV T =
      (responseMat μ R W D₁ D₂ 1 - naiveMat μ N D₁ D₂)⁻¹ *ᵥ
        (measVec μ N R W fI fV D₁ D₂ (T + 1) - naiveVec μ N D₁ D₂ -
          ∑ t ∈ range T,
            (responseMat μ R W D₁ D₂ (T + 1 - t) - naiveMat μ N D₁ D₂) *ᵥ incVec fI fV t) := by
  have hrhs : measVec μ N R W fI fV D₁ D₂ (T + 1) - naiveVec μ N D₁ D₂ -
      ∑ t ∈ range T,
        (responseMat μ R W D₁ D₂ (T + 1 - t) - naiveMat μ N D₁ D₂) *ᵥ incVec fI fV t =
      (responseMat μ R W D₁ D₂ 1 - naiveMat μ N D₁ D₂) *ᵥ incVec fI fV T := by
    rw [measVec_eq_linearSystem hf hk hN hR hW]
    ring
  rw [hrhs, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hinv), Matrix.one_mulVec]

/-- Recursive incidence estimator $\hat{\mathbf{f}}(k) = [\hat{f}_I(k), \hat{f}_V(k)]^T$ from
estimated subdomain measurement vectors $\hat{\mathbf{Q}}(t + 1)$ (Eq. `eq:f0_est` and the
general recursion in Section 3.2 of `arXiv:2404.09059v1`). -/
noncomputable def estIncVec {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) (D₁ D₂ : Set Ω)
    (Qhat : ℕ → Fin 2 → ℝ) (k : ℕ) : Fin 2 → ℝ :=
  (responseMat μ R W D₁ D₂ 1 - naiveMat μ N D₁ D₂)⁻¹ *ᵥ
    (Qhat (k + 1) - naiveVec μ N D₁ D₂ -
      ∑ t ∈ (range k).attach,
        (responseMat μ R W D₁ D₂ (k + 1 - t.1) - naiveMat μ N D₁ D₂) *ᵥ
          estIncVec μ N R W D₁ D₂ Qhat t.1)
termination_by k
decreasing_by
  exact mem_range.mp t.2

/-- Unfolding identity for `estIncVec`. -/
theorem estIncVec_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) (D₁ D₂ : Set Ω)
    (Qhat : ℕ → Fin 2 → ℝ) (k : ℕ) :
    estIncVec μ N R W D₁ D₂ Qhat k =
      (responseMat μ R W D₁ D₂ 1 - naiveMat μ N D₁ D₂)⁻¹ *ᵥ
        (Qhat (k + 1) - naiveVec μ N D₁ D₂ -
          ∑ t ∈ range k,
            (responseMat μ R W D₁ D₂ (k + 1 - t) - naiveMat μ N D₁ D₂) *ᵥ
              estIncVec μ N R W D₁ D₂ Qhat t) := by
  rw [estIncVec, sum_attach (range k) fun t ↦
    (responseMat μ R W D₁ D₂ (k + 1 - t) - naiveMat μ N D₁ D₂) *ᵥ
      estIncVec μ N R W D₁ D₂ Qhat t]

/-- Base case $\hat{\mathbf{f}}(0) = [\mathbf{M}(1) - \mathbf{N}^*]^{-1} [\hat{\mathbf{Q}}(1) -
\mathbf{N}]$ (Eq. `eq:f0_est` of `arXiv:2404.09059v1`). -/
theorem estIncVec_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) (D₁ D₂ : Set Ω)
    (Qhat : ℕ → Fin 2 → ℝ) :
    estIncVec μ N R W D₁ D₂ Qhat 0 =
      (responseMat μ R W D₁ D₂ 1 - naiveMat μ N D₁ D₂)⁻¹ *ᵥ
        (Qhat 1 - naiveVec μ N D₁ D₂) := by
  rw [estIncVec_def]
  simp

/-- Recursive cumulative prevalence estimator $\hat{\mathbf{q}}(T) = \sum_{t = 0}^T
\hat{\mathbf{f}}(t)$ for infected and vaccinated classes. -/
noncomputable def estPrevVec {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) (D₁ D₂ : Set Ω)
    (Qhat : ℕ → Fin 2 → ℝ) (T : ℕ) : Fin 2 → ℝ :=
  ∑ t ∈ range (T + 1), estIncVec μ N R W D₁ D₂ Qhat t

/-- Unfolding identity for `estPrevVec`. -/
theorem estPrevVec_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) (D₁ D₂ : Set Ω)
    (Qhat : ℕ → Fin 2 → ℝ) (T : ℕ) :
    estPrevVec μ N R W D₁ D₂ Qhat T =
      ∑ t ∈ range (T + 1), estIncVec μ N R W D₁ D₂ Qhat t := by
  unfold estPrevVec; rfl

/-- Recursive naive prevalence estimator $\hat{q}_N(T) = 1 - \hat{q}_I(T) - \hat{q}_V(T)$. -/
noncomputable def estNaivePrev {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) (D₁ D₂ : Set Ω)
    (Qhat : ℕ → Fin 2 → ℝ) (T : ℕ) : ℝ :=
  1 - estPrevVec μ N R W D₁ D₂ Qhat T 0 - estPrevVec μ N R W D₁ D₂ Qhat T 1

/-- Unfolding identity for `estNaivePrev`. -/
theorem estNaivePrev_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) (D₁ D₂ : Set Ω)
    (Qhat : ℕ → Fin 2 → ℝ) (T : ℕ) :
    estNaivePrev μ N R W D₁ D₂ Qhat T =
      1 - estPrevVec μ N R W D₁ D₂ Qhat T 0 - estPrevVec μ N R W D₁ D₂ Qhat T 1 := by
  unfold estNaivePrev; rfl

/-- Exact recovery of the incidence vector $\mathbf{f}(T)$ when $\hat{\mathbf{Q}}(t + 1) =
\mathbf{Q}(t + 1)$ for all $t \le T$. -/
theorem estIncVec_of_exact {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ} {D₁ D₂ : Set Ω}
    {Qhat : ℕ → Fin 2 → ℝ}
    (hf : IsValidIncidence fI fV) (hk : IsValidKineticsModel μ N R W)
    (hN : Integrable N μ)
    (hR : ∀ t, Integrable (fun r ↦ R r t) μ)
    (hW : ∀ t, Integrable (fun r ↦ W r t) μ)
    (hinv : IsUnit (responseMat μ R W D₁ D₂ 1 - naiveMat μ N D₁ D₂))
    {T : ℕ}
    (hQ : ∀ t ≤ T, Qhat (t + 1) = measVec μ N R W fI fV D₁ D₂ (t + 1)) :
    estIncVec μ N R W D₁ D₂ Qhat T = incVec fI fV T := by
  induction T using Nat.strong_induction_on with
  | ind k ih =>
    rw [estIncVec_def, hQ k le_rfl]
    have hsum :
        ∑ t ∈ range k,
          (responseMat μ R W D₁ D₂ (k + 1 - t) - naiveMat μ N D₁ D₂) *ᵥ
            estIncVec μ N R W D₁ D₂ Qhat t =
        ∑ t ∈ range k,
          (responseMat μ R W D₁ D₂ (k + 1 - t) - naiveMat μ N D₁ D₂) *ᵥ
            incVec fI fV t := by
      refine sum_congr rfl fun t ht ↦ ?_
      have htk : t < k := mem_range.mp ht
      rw [ih t htk fun s hs ↦ hQ s (le_trans hs (Nat.le_of_lt htk))]
    rw [hsum, ← incVec_eq_inv_mulVec hf hk hN hR hW hinv k]

/-- Exact recovery of the cumulative infected and vaccinated prevalences $q_I(T), q_V(T)$ when
$\hat{\mathbf{Q}}(t + 1) = \mathbf{Q}(t + 1)$ for all $t \le T$. -/
theorem estPrevVec_of_exact {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ} {D₁ D₂ : Set Ω}
    {Qhat : ℕ → Fin 2 → ℝ}
    (hf : IsValidIncidence fI fV) (hk : IsValidKineticsModel μ N R W)
    (hN : Integrable N μ)
    (hR : ∀ t, Integrable (fun r ↦ R r t) μ)
    (hW : ∀ t, Integrable (fun r ↦ W r t) μ)
    (hinv : IsUnit (responseMat μ R W D₁ D₂ 1 - naiveMat μ N D₁ D₂))
    {T : ℕ}
    (hQ : ∀ t ≤ T, Qhat (t + 1) = measVec μ N R W fI fV D₁ D₂ (t + 1)) :
    estPrevVec μ N R W D₁ D₂ Qhat T 0 = qI fI T ∧
      estPrevVec μ N R W D₁ D₂ Qhat T 1 = qV fV T := by
  have hsum : estPrevVec μ N R W D₁ D₂ Qhat T = ∑ t ∈ range (T + 1), incVec fI fV t := by
    rw [estPrevVec_def]
    refine sum_congr rfl fun t ht ↦ ?_
    have htT : t ≤ T := Nat.le_of_lt_succ (mem_range.mp ht)
    exact estIncVec_of_exact hf hk hN hR hW hinv fun s hs ↦ hQ s (le_trans hs htT)
  constructor
  · rw [hsum, Finset.sum_apply, qI_def]
    refine sum_congr rfl fun t _ ↦ ?_
    simp [incVec_apply]
  · rw [hsum, Finset.sum_apply, qV_def]
    refine sum_congr rfl fun t _ ↦ ?_
    simp [incVec_apply]

/-- Exact recovery of the naive prevalence $q_N(T)$ when $\hat{\mathbf{Q}}(t + 1) =
\mathbf{Q}(t + 1)$ for all $t \le T$. -/
theorem estNaivePrev_of_exact {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ} {D₁ D₂ : Set Ω}
    {Qhat : ℕ → Fin 2 → ℝ}
    (hf : IsValidIncidence fI fV) (hk : IsValidKineticsModel μ N R W)
    (hN : Integrable N μ)
    (hR : ∀ t, Integrable (fun r ↦ R r t) μ)
    (hW : ∀ t, Integrable (fun r ↦ W r t) μ)
    (hinv : IsUnit (responseMat μ R W D₁ D₂ 1 - naiveMat μ N D₁ D₂))
    {T : ℕ}
    (hQ : ∀ t ≤ T, Qhat (t + 1) = measVec μ N R W fI fV D₁ D₂ (t + 1)) :
    estNaivePrev μ N R W D₁ D₂ Qhat T = qN fI fV T := by
  have hprev := estPrevVec_of_exact hf hk hN hR hW hinv hQ
  rw [estNaivePrev_def, hprev.1, hprev.2, qN_def]

end Papers.arxiv_2404_09059
