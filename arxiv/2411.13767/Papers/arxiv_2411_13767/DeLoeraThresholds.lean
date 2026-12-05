module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristram Bogart, Santiago Morales,
   "Improved Upper Bounds on Key Invariants of Erdős-Rényi Numerical Semigroups",
   arXiv:2411.13767, https://arxiv.org/abs/2411.13767. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13767.DeLoeraConstantProb

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Threshold Regimes for Bounded Erdős–Rényi Random Numerical Semigroups

Complete proofs under standard Lean axioms of the cofiniteness threshold at `p(M) = 1 / M` and
the asymptotic expectation regimes for bounded Erdős–Rényi random numerical semigroups
`S ~ S(M, p(M))` (`erSemigroupMeasure M (p M)`) from Section 1 of Bogart and Morales,
*Improved Upper Bounds on Key Invariants of Erdős-Rényi Numerical Semigroups* (`arXiv:2411.13767`),
originally proved via shellable simplicial complexes by De Loera, O'Neill, and Wilburne (2018).

## Main declarations

- `setGcd_coe_finset_eq_gcd`, `isNumericalSemigroup_closure_finset_iff`,
  `erSemigroupMeasure_real_bot`: finite-generator `Finset.gcd` characterization of numerical
  semigroups and closed-form probability `P(S(M, p) = {0}) = (1 - p) ^ M`.
- `deLoera_threshold_subcritical`, `erSemigroupMeasure_real_isNumericalSemigroup_tendsto_zero`,
  `erSemigroupMeasure_real_isNumericalSemigroup_tendsto_one`: subcritical trivial-semigroup regime
  `p(M) ∈ o(1 / M)` (`P(S = {0}) → 1`, `P(S cofinite) → 0`) and sharp supercritical cofiniteness
  `1 / M ∈ o(p(M))` (`P(S cofinite) → 1`).
- `tendsto_integral_embeddingDimension_erSemigroup_atTop`,
  `tendsto_integral_numericalGenus_erSemigroup_atTop`,
  `tendsto_integral_frobeniusNat_erSemigroup_atTop`, `deLoera_threshold_supercritical`:
  divergence `E[e(S)] → ∞`, `E[g(S)] → ∞`, and `E[F(S)] → ∞` along with cofiniteness with high
  probability when `1 / M ∈ o(p(M))` and `p(M) → 0`.
- `deLoera_threshold_pos_limit`, `deLoera_threshold_pos_ciInf`, `deLoera_threshold_theorem`:
  finite-limit expectation convergence in the positive-limit regime `lim_{M → ∞} p(M) > 0` and the
  combined three-regime threshold theorem for monotone decreasing `p(M) ∈ (0, 1)`.

## Source correspondence

Source paper: `paper.tex` (`arXiv:2411.13767`).
- Section 1 (`lines 148–158`): three-regime threshold theorem for `S ~ S(M, p(M))` with monotone
  decreasing `p(M)` (`deLoera_threshold_subcritical`, `deLoera_threshold_supercritical`,
  `deLoera_threshold_pos_limit`, `deLoera_threshold_pos_ciInf`, `deLoera_threshold_theorem`),
  together with the threshold-function remark at `p(M) = 1 / M`
  (`erSemigroupMeasure_real_isNumericalSemigroup_tendsto_zero`,
  `erSemigroupMeasure_real_isNumericalSemigroup_tendsto_one`).
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2411_13767

/-! ### 1. Finite-Generator `gcd = 1` Characterization and Bounded-Model Powerset Expansion -/

private lemma measureReal_compl_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {E : Set α} (hE : MeasurableSet E) :
    μ.real Eᶜ = 1 - μ.real E := by
  have h1 := measureReal_union (μ := μ) disjoint_compl_right hE.compl
  have huniv : μ.real Set.univ = 1 := by simp [measureReal_def]
  rw [Set.union_compl_self, huniv] at h1; linarith

private lemma measureReal_congr_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (h : ∀ᵐ x ∂μ, x ∈ s ↔ x ∈ t) : μ.real s = μ.real t := by
  have hEq : (s : Set α) =ᵐ[μ] t := by filter_upwards [h] with x hx; exact hx
  simp only [measureReal_def, measure_congr hEq]

private lemma measureReal_biUnion_finset_le {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (E : ι → Set α) :
    μ.real (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, μ.real (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    linarith [measureReal_union_le (μ := μ) (E a) (⋃ i ∈ s, E i), ih]

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α}
    {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) :
    ∑ x ∈ s₁ ∪ s₂, w x ≤ (∑ x ∈ s₁, w x) + (∑ x ∈ s₂, w x) := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := w)
  have hnn : 0 ≤ ∑ x ∈ s₁ ∩ s₂, w x := Finset.sum_nonneg fun x _ ↦ hw x
  linarith

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) {w : β → ℝ} (hw : ∀ x, 0 ≤ w x) :
    ∑ x ∈ s.biUnion t, w x ≤ ∑ a ∈ s, ∑ x ∈ t a, w x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    linarith [sum_union_le_of_nonneg (s₁ := t a) (s₂ := s.biUnion t) hw, ih]

/-- For every finite set `D : Finset ℕ`, `Nat.setGcd (D : Set ℕ)` agrees with `D.gcd id`. -/
theorem setGcd_coe_finset_eq_gcd (D : Finset ℕ) : Nat.setGcd (D : Set ℕ) = D.gcd id :=
  Nat.dvd_antisymm
    (Finset.dvd_gcd fun _ hx ↦ Nat.setGcd_dvd_of_mem hx)
    (Nat.dvd_setGcd_iff.mpr fun _ hx ↦ Finset.gcd_dvd hx)

/-- The additive submonoid generated by `D : Finset ℕ` is a numerical semigroup if and only if
`D.gcd id = 1`. -/
theorem isNumericalSemigroup_closure_finset_iff (D : Finset ℕ) :
    (AddSubmonoid.closure (D : Set ℕ)).IsNumericalSemigroup ↔ D.gcd id = 1 := by
  rw [AddSubmonoid.isNumericalSemigroup_closure_iff, setGcd_coe_finset_eq_gcd]

private lemma exists_prime_dvd_of_not_isNumericalSemigroup_closure {M : ℕ} {D : Finset ℕ}
    (hDM : D ⊆ Finset.Icc 1 M) (hne : D.Nonempty)
    (hnot : ¬ (AddSubmonoid.closure (D : Set ℕ)).IsNumericalSemigroup) :
    ∃ r : ℕ, r.Prime ∧ r ≤ M ∧ ∀ x ∈ D, r ∣ x := by
  have hgcd_ne : Nat.setGcd (D : Set ℕ) ≠ 1 :=
    fun h1 ↦ hnot ((AddSubmonoid.isNumericalSemigroup_closure_iff _).mpr h1)
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀_Icc := Finset.mem_Icc.mp (hDM hx₀)
  have hdvd₀ : Nat.setGcd (D : Set ℕ) ∣ x₀ := Nat.setGcd_dvd_of_mem hx₀
  have hgcd_pos : 0 < Nat.setGcd (D : Set ℕ) :=
    Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_dvd_iff] at hdvd₀; omega
  obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd hgcd_ne
  refine ⟨r, hr_prime, ?_, fun x hx ↦ hr_dvd.trans (Nat.setGcd_dvd_of_mem hx)⟩
  exact (Nat.le_of_dvd (by omega) (hr_dvd.trans hdvd₀)).trans hx₀_Icc.2

private lemma not_isNumericalSemigroup_bot : ¬ (⊥ : AddSubmonoid ℕ).IsNumericalSemigroup := by
  intro hbot
  have hinf : ((⊥ : AddSubmonoid ℕ) : Set ℕ)ᶜ.Infinite :=
    (Set.Ici_infinite 1).mono fun n hn ↦ by
      simp only [Set.mem_compl_iff, SetLike.mem_coe, AddSubmonoid.mem_bot]
      have : 1 ≤ n := hn; omega
  exact hinf ((AddSubmonoid.isNumericalSemigroup_def _).mp hbot)

private lemma ae_subset_Icc_erGeneratorMeasure (M : ℕ) (p : ℝ) :
    ∀ᵐ A ∂erGeneratorMeasure M p, A ⊆ Set.Icc 1 M := by
  rw [erGeneratorMeasure_def]
  exact ProbabilityTheory.setBernoulli_ae_subset

private lemma erGeneratorMeasure_real_singleton {M : ℕ} {D : Finset ℕ}
    (hDM : D ⊆ Finset.Icc 1 M) {q : ℝ} (hq : q ∈ Set.Icc 0 1) :
    (erGeneratorMeasure M q).real {(D : Set ℕ)} = q ^ D.card * (1 - q) ^ (M - D.card) := by
  have hae : ∀ᵐ A ∂erGeneratorMeasure M q,
      A ∈ ({(D : Set ℕ)} : Set (Set ℕ)) ↔
        A ∈ {B : Set ℕ | (∀ i ∈ D, i ∈ B) ∧ (∀ j ∈ Finset.Icc 1 M \ D, j ∉ B)} := by
    filter_upwards [ae_subset_Icc_erGeneratorMeasure M q] with A hA
    simp only [Set.mem_singleton_iff, Finset.mem_sdiff]
    refine ⟨fun hEq ↦ ?_, fun ⟨hD, hcompl⟩ ↦ Set.ext fun x ↦ ⟨fun hxA ↦ ?_, fun hxD ↦ hD x hxD⟩⟩
    · subst hEq
      exact ⟨fun i hi ↦ hi, fun j hj hjD ↦ hj.2 hjD⟩
    · have hxM : x ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr (Set.mem_Icc.mp (hA hxA))
      exact by_contra fun hxD ↦ hcompl x ⟨hxM, hxD⟩ hxA
  rw [measureReal_congr_ae hae, erGeneratorMeasure_real_cylinder
    (fun i hi ↦ Set.mem_Icc.mpr (Finset.mem_Icc.mp (hDM hi)))
    (fun j hj ↦ Set.mem_Icc.mpr (Finset.mem_Icc.mp (Finset.sdiff_subset hj)))
    disjoint_sdiff_self_right hq, Finset.card_sdiff_of_subset hDM, Nat.card_Icc]
  have : M + 1 - 1 = M := by omega
  rw [this]

private lemma erGeneratorMeasure_real_eq_sum_powerset (M : ℕ) {q : ℝ} (hq : q ∈ Set.Icc 0 1)
    {E : Set (Set ℕ)} (hE : MeasurableSet E)
    [DecidablePred (fun D : Finset ℕ ↦ (D : Set ℕ) ∈ E)] :
    (erGeneratorMeasure M q).real E =
      ∑ D ∈ (Finset.Icc 1 M).powerset.filter (fun D : Finset ℕ ↦ (D : Set ℕ) ∈ E),
        q ^ D.card * (1 - q) ^ (M - D.card) := by
  have hint := integral_erGeneratorMeasure_eq_sum M q (E.indicator fun _ : Set ℕ ↦ (1 : ℝ))
  rw [integral_indicator_const (1 : ℝ) hE, smul_eq_mul, mul_one] at hint
  rw [hint, Finset.sum_filter]
  refine Finset.sum_congr rfl fun D hD ↦ ?_
  have hDM : D ⊆ Finset.Icc 1 M := Finset.mem_powerset.mp hD
  split_ifs with hDE
  · rw [Set.indicator_of_mem hDE, one_mul, erGeneratorMeasure_real_singleton hDM hq]
  · rw [Set.indicator_of_notMem hDE, zero_mul]

/-- Closed-form probability of the trivial submonoid `{0} = ⊥` under `erSemigroupMeasure M p` for
every `M : ℕ` and `p ∈ [0, 1]`. -/
theorem erSemigroupMeasure_real_bot (M : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (erSemigroupMeasure M p).real {(⊥ : AddSubmonoid ℕ)} = (1 - p) ^ M := by
  rw [erSemigroupMeasure_def,
    map_measureReal_apply measurable_addSubmonoid_closure (measurableSet_singleton ⊥)]
  have hae : ∀ᵐ A ∂erGeneratorMeasure M p,
      A ∈ AddSubmonoid.closure ⁻¹' {(⊥ : AddSubmonoid ℕ)} ↔
        A ∈ ({((∅ : Finset ℕ) : Set ℕ)} : Set (Set ℕ)) := by
    filter_upwards [ae_subset_Icc_erGeneratorMeasure M p] with A hA
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_empty]
    refine ⟨fun hbot ↦ Set.eq_empty_iff_forall_notMem.mpr fun x hxA ↦ ?_,
      fun hEq ↦ by rw [hEq, AddSubmonoid.closure_empty]⟩
    have hx_bot : x ∈ (⊥ : AddSubmonoid ℕ) := hbot ▸ AddSubmonoid.subset_closure hxA
    have hx0 : x = 0 := AddSubmonoid.mem_bot.mp hx_bot
    have hx1 : 1 ≤ x := (Set.mem_Icc.mp (hA hxA)).1
    omega
  rw [measureReal_congr_ae hae, erGeneratorMeasure_real_singleton (Finset.empty_subset _) hp]
  simp

/-! ### 2. Subcritical Regime (`p(M) ∈ o(1 / M)`) and Sharp Cofiniteness Threshold at `1 / M` -/

private lemma one_sub_mul_le_pow_one_sub (M : ℕ) {q : ℝ} (hq1 : q ≤ 1) :
    1 - (M : ℝ) * q ≤ (1 - q) ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hstep : 1 - ((M : ℝ) + 1) * q ≤ (1 - (M : ℝ) * q) * (1 - q) := by
      nlinarith [sq_nonneg q]
    exact hstep.trans (mul_le_mul_of_nonneg_right ih (by linarith))

private lemma pow_one_sub_le_exp_neg (k : ℕ) {q : ℝ} (hq1 : q ≤ 1) :
    (1 - q) ^ k ≤ Real.exp (-(k : ℝ) * q) := by
  have h1 : 1 - q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
  calc (1 - q) ^ k
      ≤ (Real.exp (-q)) ^ k := pow_le_pow_left₀ (by linarith) h1 k
    _ = Real.exp ((k : ℝ) * (-q)) := (Real.exp_nat_mul (-q) k).symm
    _ = Real.exp (-(k : ℝ) * q) := by ring_nf

private lemma exp_neg_le_one_div {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ 1 / y := by
  have h1 : y + 1 ≤ Real.exp y := Real.add_one_le_exp y
  have hprod : Real.exp y * Real.exp (-y) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : y * Real.exp (-y) ≤ 1 := by
    calc y * Real.exp (-y)
        ≤ (y + 1) * Real.exp (-y) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos (-y)).le
      _ ≤ Real.exp y * Real.exp (-y) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-y)).le
      _ = 1 := hprod
  rw [le_div_iff₀ hy, mul_comm]
  exact h2

private lemma mul_exp_neg_half_le {y : ℝ} (hy : 0 < y) :
    y * Real.exp (-y / 2) ≤ 16 / y := by
  have h1 : y / 4 + 1 ≤ Real.exp (y / 4) := Real.add_one_le_exp (y / 4)
  have h2 : y ^ 2 / 16 ≤ (y / 4 + 1) ^ 2 := by nlinarith
  have h3 : (Real.exp (y / 4)) ^ 2 = Real.exp (y / 2) := by
    rw [sq, ← Real.exp_add]; ring_nf
  have h4 : y ^ 2 / 16 ≤ Real.exp (y / 2) :=
    h2.trans ((pow_le_pow_left₀ (by linarith) h1 2).trans_eq h3)
  have hprod : Real.exp (y / 2) * Real.exp (-y / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have h5 : (y ^ 2 / 16) * Real.exp (-y / 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le).trans_eq hprod
  rw [le_div_iff₀ hy]
  nlinarith

private lemma exp_neg_two_mul_le_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq2 : q ≤ 1 / 2) :
    Real.exp (-2 * q) ≤ 1 - q := by
  have h1 : 2 * q + 1 ≤ Real.exp (2 * q) := Real.add_one_le_exp (2 * q)
  have h2 : 1 ≤ (1 - q) * (2 * q + 1) := by nlinarith
  have h3 : 1 ≤ (1 - q) * Real.exp (2 * q) :=
    h2.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
  have hprod : Real.exp (2 * q) * Real.exp (-2 * q) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc Real.exp (-2 * q)
      = 1 * Real.exp (-2 * q) := (one_mul _).symm
    _ ≤ ((1 - q) * Real.exp (2 * q)) * Real.exp (-2 * q) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = (1 - q) * (Real.exp (2 * q) * Real.exp (-2 * q)) := by ring
    _ = 1 - q := by rw [hprod, mul_one]

private lemma tendsto_mul_nat_of_isLittleO_inv {p : ℕ → ℝ}
    (hp_nn : ∀ M : ℕ, 0 ≤ p M) (hp_sub : p =o[atTop] fun M : ℕ ↦ 1 / (M : ℝ)) :
    Tendsto (fun M : ℕ ↦ (M : ℝ) * p M) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  filter_upwards [eventually_ge_atTop 1, hp_sub.bound hε2] with M hM1 hbound
  have hM_pos : 0 < (M : ℝ) := by exact_mod_cast hM1
  rw [Real.norm_of_nonneg (hp_nn M), Real.norm_of_nonneg (by positivity)] at hbound
  have hmul : (M : ℝ) * p M ≤ ε / 2 := by
    have h := mul_le_mul_of_nonneg_left hbound hM_pos.le
    have hcancel : (M : ℝ) * (ε / 2 * (1 / (M : ℝ))) = ε / 2 := by field_simp
    rwa [hcancel] at h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hM_pos.le (hp_nn M))]
  linarith

private lemma tendsto_mul_nat_atTop_of_inv_isLittleO {p : ℕ → ℝ}
    (hp_pos : ∀ M : ℕ, 0 ≤ p M) (hp_sup : (fun M : ℕ ↦ 1 / (M : ℝ)) =o[atTop] p) :
    Tendsto (fun M : ℕ ↦ (M : ℝ) * p M) atTop atTop := by
  rw [tendsto_atTop]
  intro B
  let B' : ℝ := max B 1
  have hB'_pos : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hinv_pos : 0 < 1 / B' := one_div_pos.mpr hB'_pos
  filter_upwards [eventually_ge_atTop 1, hp_sup.bound hinv_pos] with M hM1 hbound
  have hM_pos : 0 < (M : ℝ) := by exact_mod_cast hM1
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (hp_pos M)] at hbound
  have hmul := mul_le_mul_of_nonneg_left hbound (mul_pos hM_pos hB'_pos).le
  have hL : (M : ℝ) * B' * (1 / (M : ℝ)) = B' := by field_simp
  have hR : (M : ℝ) * B' * (1 / B' * p M) = (M : ℝ) * p M := by field_simp
  rw [hL, hR] at hmul
  exact (le_max_left B 1).trans hmul

/-- Subcritical threshold regime (`p(M) ∈ o(1 / M)`): for any `p : ℕ → ℝ` with `p(M) ∈ [0, 1]` and
`p =o[atTop] (1 / M)`, the bounded Erdős–Rényi random submonoid `S(M, p(M))` equals `{0} = ⊥` with
probability tending to `1` as `M → ∞`. -/
theorem deLoera_threshold_subcritical {p : ℕ → ℝ}
    (hp_mem : ∀ M : ℕ, p M ∈ Set.Icc 0 1)
    (hp_sub : p =o[atTop] fun M : ℕ ↦ 1 / (M : ℝ)) :
    Tendsto (fun M : ℕ ↦ (erSemigroupMeasure M (p M)).real {(⊥ : AddSubmonoid ℕ)}) atTop
      (𝓝 1) := by
  have hEq : (fun M : ℕ ↦ (erSemigroupMeasure M (p M)).real {(⊥ : AddSubmonoid ℕ)}) =
      fun M : ℕ ↦ (1 - p M) ^ M := funext fun M ↦ erSemigroupMeasure_real_bot M (hp_mem M)
  rw [hEq]
  have hMp : Tendsto (fun M : ℕ ↦ (M : ℝ) * p M) atTop (𝓝 0) :=
    tendsto_mul_nat_of_isLittleO_inv (fun M ↦ (hp_mem M).1) hp_sub
  have hlow : Tendsto (fun M : ℕ ↦ 1 - (M : ℝ) * p M) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hMp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun M ↦ one_sub_mul_le_pow_one_sub M (hp_mem M).2)
    (fun M ↦ pow_le_one₀ (by linarith [(hp_mem M).2]) (by linarith [(hp_mem M).1]))

/-- In the subcritical regime `p(M) ∈ o(1 / M)`, the probability that `S(M, p(M))` is a numerical
semigroup (cofinite in `ℕ`) tends to `0` as `M → ∞`. -/
theorem erSemigroupMeasure_real_isNumericalSemigroup_tendsto_zero {p : ℕ → ℝ}
    (hp_mem : ∀ M : ℕ, p M ∈ Set.Icc 0 1)
    (hp_sub : p =o[atTop] fun M : ℕ ↦ 1 / (M : ℝ)) :
    Tendsto
      (fun M : ℕ ↦ (erSemigroupMeasure M (p M)).real {S : AddSubmonoid ℕ | S.IsNumericalSemigroup})
      atTop (𝓝 0) := by
  have hbot := deLoera_threshold_subcritical hp_mem hp_sub
  have hupper : Tendsto
      (fun M : ℕ ↦ 1 - (erSemigroupMeasure M (p M)).real {(⊥ : AddSubmonoid ℕ)}) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hbot
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun M ↦ ?_) hupper
  have hsub : {S : AddSubmonoid ℕ | S.IsNumericalSemigroup} ⊆ ({(⊥ : AddSubmonoid ℕ)} : Set _)ᶜ :=
    fun S hS hEq ↦ not_isNumericalSemigroup_bot (Set.mem_singleton_iff.mp hEq ▸ hS)
  exact (measureReal_mono hsub).trans_eq
    (measureReal_compl_prob (erSemigroupMeasure M (p M)) (measurableSet_singleton ⊥))

private lemma card_filter_dvd_Icc (M : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ((Finset.Icc 1 M).filter (r ∣ ·)).card = M / r := by
  have hcard : (Finset.Icc 1 (M / r)).card = M / r := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
  rw [← hcard]
  refine Finset.card_bij (fun x _ ↦ x / r)
    (fun x hx ↦ ?_)
    (fun x₁ hx₁ x₂ hx₂ hEq ↦ ?_)
    (fun j hj ↦ ?_)
  · obtain ⟨hx_Icc, hdvd⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx1, hxM⟩ := Finset.mem_Icc.mp hx_Icc
    obtain ⟨k, rfl⟩ := hdvd
    have hk1 : 1 ≤ k := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp at hx1
      · omega
    rw [Nat.mul_div_right k hr]
    exact Finset.mem_Icc.mpr ⟨hk1, by rw [← Nat.mul_div_right k hr]; exact Nat.div_le_div_right hxM⟩
  · obtain ⟨_, k₁, rfl⟩ := Finset.mem_filter.mp hx₁
    obtain ⟨_, k₂, rfl⟩ := Finset.mem_filter.mp hx₂
    rw [Nat.mul_div_right k₁ hr, Nat.mul_div_right k₂ hr] at hEq
    rw [hEq]
  · obtain ⟨hj1, hjM⟩ := Finset.mem_Icc.mp hj
    refine ⟨r * j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right r j⟩,
      Nat.mul_div_right j hr⟩
    · exact hj1.trans (Nat.le_mul_of_pos_left j hr)
    · exact (Nat.mul_le_mul_left r hjM).trans (Nat.mul_div_le M r)

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    rcases n with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]; ring

private lemma pow_two_mul_choose_div_le_choose (M : ℕ) {r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k) :
    r ^ 2 * (M / r).choose k ≤ M.choose k := by
  let t : ℕ := M / r
  by_cases ht : t < 2
  · rw [Nat.choose_eq_zero_of_lt (ht.trans_le hk), mul_zero]; exact Nat.zero_le _
  · push Not at ht
    have hrt : r * t ≤ M := Nat.mul_div_le M r
    have hrt1 : r * (t - 1) ≤ M - 1 := by
      have : r * (t - 1) + r = r * t := by
        rcases t with _ | t'
        · omega
        · simp [Nat.mul_add]
      omega
    have hsq_t : r ^ 2 * t.choose 2 ≤ M.choose 2 := by
      have hmul : (r * t) * (r * (t - 1)) ≤ M * (M - 1) := Nat.mul_le_mul hrt hrt1
      have hL : (r * t) * (r * (t - 1)) = 2 * (r ^ 2 * t.choose 2) := by
        calc (r * t) * (r * (t - 1))
            = r ^ 2 * (t * (t - 1)) := by ring
          _ = r ^ 2 * (2 * t.choose 2) := by rw [two_mul_choose_two t]
          _ = 2 * (r ^ 2 * t.choose 2) := by ring
      rw [hL, ← two_mul_choose_two M] at hmul
      omega
    have hId_t := Nat.choose_mul (n := t) hk
    have hId_M := Nat.choose_mul (n := M) hk
    have hsub : (t - 2).choose (k - 2) ≤ (M - 2).choose (k - 2) :=
      Nat.choose_le_choose (k - 2) (Nat.sub_le_sub_right (Nat.div_le_self M r) 2)
    have hprod : (r ^ 2 * t.choose k) * k.choose 2 ≤ M.choose k * k.choose 2 := by
      calc (r ^ 2 * t.choose k) * k.choose 2
          = r ^ 2 * (t.choose k * k.choose 2) := by ring
        _ = (r ^ 2 * t.choose 2) * (t - 2).choose (k - 2) := by rw [hId_t]; ring
        _ ≤ M.choose 2 * (M - 2).choose (k - 2) := Nat.mul_le_mul hsq_t hsub
        _ = M.choose k * k.choose 2 := hId_M.symm
    exact Nat.le_of_mul_le_mul_right hprod (Nat.choose_pos hk)

private lemma sum_powerset_dvd_card_ge_two_le (M : ℕ) {r : ℕ} (hr : 1 ≤ r)
    {q : ℝ} (hq : q ∈ Set.Icc 0 1) :
    (∑ D ∈ (Finset.Icc 1 M).powerset.filter (fun D : Finset ℕ ↦ 2 ≤ D.card ∧ ∀ x ∈ D, r ∣ x),
        q ^ D.card * (1 - q) ^ (M - D.card)) ≤ 1 / (r : ℝ) ^ 2 := by
  let S : Finset ℕ := (Finset.Icc 1 M).filter (r ∣ ·)
  have hS_sub : S ⊆ Finset.Icc 1 M := Finset.filter_subset _ _
  have hpart : (Finset.Icc 1 M).powerset.filter
        (fun D : Finset ℕ ↦ 2 ≤ D.card ∧ ∀ x ∈ D, r ∣ x) =
      (Finset.Icc 2 M).biUnion (fun k ↦ S.powersetCard k) := by
    ext D
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_powersetCard, S]
    refine ⟨fun ⟨hDM, hk2, hdvd⟩ ↦ ⟨D.card, ⟨hk2, ?_⟩, fun x hx ↦
        Finset.mem_filter.mpr ⟨hDM hx, hdvd x hx⟩, rfl⟩,
      fun ⟨k, ⟨hk2, _⟩, hDS, hkEq⟩ ↦
        ⟨hDS.trans hS_sub, hkEq ▸ hk2, fun x hx ↦ (Finset.mem_filter.mp (hDS hx)).2⟩⟩
    have := Finset.card_le_card hDM; rw [Nat.card_Icc] at this; omega
  have hdisj : (Finset.Icc 2 M : Set ℕ).PairwiseDisjoint (fun k ↦ S.powersetCard k) :=
    fun k₁ _ k₂ _ hne ↦ Finset.disjoint_left.mpr fun D h1 h2 ↦
      hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  rw [hpart, Finset.sum_biUnion hdisj]
  have hinner : ∀ k ∈ Finset.Icc 2 M,
      (∑ D ∈ S.powersetCard k, q ^ D.card * (1 - q) ^ (M - D.card)) ≤
        (1 / (r : ℝ) ^ 2) * (q ^ k * (1 - q) ^ (M - k) * (M.choose k : ℝ)) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hconst : (∑ D ∈ S.powersetCard k, q ^ D.card * (1 - q) ^ (M - D.card)) =
        (S.card.choose k : ℝ) * (q ^ k * (1 - q) ^ (M - k)) := by
      have hc : ∀ D ∈ S.powersetCard k,
          q ^ D.card * (1 - q) ^ (M - D.card) = q ^ k * (1 - q) ^ (M - k) :=
        fun D hD ↦ by rw [(Finset.mem_powersetCard.mp hD).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    rw [hconst, card_filter_dvd_Icc M hr]
    have hbin_nat := pow_two_mul_choose_div_le_choose M hr hk2
    have hbin_real : ((M / r).choose k : ℝ) ≤ (1 / (r : ℝ) ^ 2) * (M.choose k : ℝ) := by
      have hr_pos : 0 < (r : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        positivity
      rw [one_div_mul_eq_div, le_div_iff₀ hr_pos, mul_comm]
      exact_mod_cast hbin_nat
    have hw_nn : 0 ≤ q ^ k * (1 - q) ^ (M - k) :=
      mul_nonneg (pow_nonneg hq.1 _) (pow_nonneg (sub_nonneg.mpr hq.2) _)
    exact (mul_le_mul_of_nonneg_right hbin_real hw_nn).trans_eq (by ring)
  calc (∑ x ∈ Finset.Icc 2 M, ∑ D ∈ S.powersetCard x, q ^ D.card * (1 - q) ^ (M - D.card))
      ≤ ∑ k ∈ Finset.Icc 2 M,
          (1 / (r : ℝ) ^ 2) * (q ^ k * (1 - q) ^ (M - k) * (M.choose k : ℝ)) :=
        Finset.sum_le_sum hinner
    _ = (1 / (r : ℝ) ^ 2) *
          ∑ k ∈ Finset.Icc 2 M, q ^ k * (1 - q) ^ (M - k) * (M.choose k : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ (1 / (r : ℝ) ^ 2) *
          ∑ k ∈ Finset.range (M + 1), q ^ k * (1 - q) ^ (M - k) * (M.choose k : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega))
          fun k _ _ ↦ mul_nonneg (mul_nonneg (pow_nonneg hq.1 _)
            (pow_nonneg (sub_nonneg.mpr hq.2) _)) (Nat.cast_nonneg _)) (by positivity)
    _ = 1 / (r : ℝ) ^ 2 := by
        rw [← add_pow q (1 - q) M, add_sub_cancel, one_pow, mul_one]

private lemma sum_Icc_one_div_sq_le (R M : ℕ) :
    (∑ r ∈ Finset.Icc (R + 2) M, 1 / (r : ℝ) ^ 2) ≤ 1 / ((R + 1 : ℕ) : ℝ) := by
  by_cases hle : R + 2 ≤ M
  · let N : ℕ := M + 1 - (R + 2)
    have hbij : (∑ r ∈ Finset.Icc (R + 2) M, 1 / (r : ℝ) ^ 2) =
        ∑ j ∈ Finset.range N, 1 / ((R + 2 + j : ℕ) : ℝ) ^ 2 := by
      refine Finset.sum_bij (fun r _ ↦ r - (R + 2))
        (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; dsimp [N]; omega))
        (fun r₁ hr₁ r₂ hr₂ hEq ↦ by
          have := Finset.mem_Icc.mp hr₁; have := Finset.mem_Icc.mp hr₂; omega)
        (fun j hj ↦ ⟨R + 2 + j, Finset.mem_Icc.mpr ⟨by omega,
          by have := Finset.mem_range.mp hj; dsimp [N] at this; omega⟩, by omega⟩)
        fun r hr ↦ by rw [Nat.add_sub_of_le (Finset.mem_Icc.mp hr).1]
    have hterm : ∀ j : ℕ, 1 / ((R + 2 + j : ℕ) : ℝ) ^ 2 ≤
        1 / ((R + 1 + j : ℕ) : ℝ) - 1 / ((R + 1 + (j + 1) : ℕ) : ℝ) := by
      intro j
      have ha_pos : 0 < ((R + 1 + j : ℕ) : ℝ) := by positivity
      have hb_pos : 0 < ((R + 1 + (j + 1) : ℕ) : ℝ) := by positivity
      have hEq_b : ((R + 1 + (j + 1) : ℕ) : ℝ) = ((R + 2 + j : ℕ) : ℝ) := by
        exact_mod_cast (by omega : R + 1 + (j + 1) = R + 2 + j)
      have hdiff : 1 / ((R + 1 + j : ℕ) : ℝ) - 1 / ((R + 1 + (j + 1) : ℕ) : ℝ) =
          1 / (((R + 1 + j : ℕ) : ℝ) * ((R + 1 + (j + 1) : ℕ) : ℝ)) := by
        have hsub1 : ((R + 1 + (j + 1) : ℕ) : ℝ) - ((R + 1 + j : ℕ) : ℝ) = 1 := by
          push_cast; ring
        rw [div_sub_div _ _ ha_pos.ne' hb_pos.ne', one_mul, mul_one, hsub1]
      rw [hdiff, hEq_b]
      have hpos : 0 < ((R + 1 + j : ℕ) : ℝ) * ((R + 2 + j : ℕ) : ℝ) := by positivity
      refine one_div_le_one_div_of_le hpos ?_
      have hle_ab : ((R + 1 + j : ℕ) : ℝ) ≤ ((R + 2 + j : ℕ) : ℝ) := by
        exact_mod_cast (by omega : R + 1 + j ≤ R + 2 + j)
      simpa [sq] using mul_le_mul_of_nonneg_right hle_ab (by positivity)
    have htel : ∀ n : ℕ,
        (∑ j ∈ Finset.range n,
          (1 / ((R + 1 + j : ℕ) : ℝ) - 1 / ((R + 1 + (j + 1) : ℕ) : ℝ))) =
          1 / ((R + 1 : ℕ) : ℝ) - 1 / ((R + 1 + n : ℕ) : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    rw [hbij]
    refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
    rw [htel N]
    have : 0 ≤ 1 / ((R + 1 + N : ℕ) : ℝ) := by positivity
    linarith
  · rw [Finset.Icc_eq_empty hle, Finset.sum_empty]
    positivity

/-- Sharp supercritical cofiniteness threshold (`1 / M ∈ o(p(M))`): for any `p : ℕ → ℝ` with
`p(M) ∈ [0, 1]` and `(fun M ↦ 1 / (M : ℝ)) =o[atTop] p`, the probability that `S(M, p(M))` is a
numerical semigroup tends to `1` as `M → ∞`. -/
theorem erSemigroupMeasure_real_isNumericalSemigroup_tendsto_one {p : ℕ → ℝ}
    (hp_mem : ∀ M : ℕ, p M ∈ Set.Icc 0 1)
    (hp_sup : (fun M : ℕ ↦ 1 / (M : ℝ)) =o[atTop] p) :
    Tendsto
      (fun M : ℕ ↦ (erSemigroupMeasure M (p M)).real {S : AddSubmonoid ℕ | S.IsNumericalSemigroup})
      atTop (𝓝 1) := by
  suffices hcompl : Tendsto
      (fun M : ℕ ↦
        (erSemigroupMeasure M (p M)).real ({S : AddSubmonoid ℕ | S.IsNumericalSemigroup}ᶜ))
      atTop (𝓝 0) by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hcompl
    simp only [sub_zero] at hsub
    refine hsub.congr fun M ↦ ?_
    linarith [measureReal_compl_prob (erSemigroupMeasure M (p M))
      measurableSet_isNumericalSemigroup]
  have hMp : Tendsto (fun M : ℕ ↦ (M : ℝ) * p M) atTop atTop :=
    tendsto_mul_nat_atTop_of_inv_isLittleO (fun M ↦ (hp_mem M).1) hp_sup
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, hR_gt⟩ := exists_nat_gt (3 / ε)
  have hR_tail : 1 / ((R + 1 : ℕ) : ℝ) < ε / 3 := by
    have hR1_pos : 0 < ((R + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ hR1_pos]
    have h1 : 3 / ε < ((R + 1 : ℕ) : ℝ) := hR_gt.trans_le (by exact_mod_cast Nat.le_succ R)
    have := (div_lt_iff₀ hε).mp h1
    linarith
  let C_R : ℝ := 17 + 3 * (R : ℝ)
  have hCR_pos : 0 < C_R := by dsimp [C_R]; positivity
  filter_upwards [eventually_ge_atTop 2,
      (tendsto_atTop.mp hMp) (3 * C_R / ε + 1)] with M hM2 hy_ge
  let q : ℝ := p M
  have hq : q ∈ Set.Icc 0 1 := hp_mem M
  let y : ℝ := (M : ℝ) * q
  have hy_pos : 0 < y := by
    have : 0 < 3 * C_R / ε + 1 := by positivity
    exact this.trans_le hy_ge
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg, erSemigroupMeasure_def,
    map_measureReal_apply measurable_addSubmonoid_closure measurableSet_isNumericalSemigroup.compl]
  classical
  have hmeas_bad : MeasurableSet
      (AddSubmonoid.closure ⁻¹' ({S : AddSubmonoid ℕ | S.IsNumericalSemigroup}ᶜ)) :=
    measurableSet_isNumericalSemigroup.compl.preimage measurable_addSubmonoid_closure
  rw [erGeneratorMeasure_real_eq_sum_powerset M hq hmeas_bad]
  let w : Finset ℕ → ℝ := fun D ↦ q ^ D.card * (1 - q) ^ (M - D.card)
  have hw_nn : ∀ D : Finset ℕ, 0 ≤ w D :=
    fun D ↦ mul_nonneg (pow_nonneg hq.1 _) (pow_nonneg (sub_nonneg.mpr hq.2) _)
  let P₀ : Finset (Finset ℕ) := (Finset.Icc 1 M).powersetCard 0
  let P₁ : Finset (Finset ℕ) := (Finset.Icc 1 M).powersetCard 1
  let Q_small : Finset (Finset ℕ) := (Finset.Icc 2 (R + 1)).biUnion fun r ↦
    (Finset.Icc 1 M).powerset.filter (fun D : Finset ℕ ↦ ∀ x ∈ D, r ∣ x)
  let Q_large : Finset (Finset ℕ) := (Finset.Icc (R + 2) M).biUnion fun r ↦
    (Finset.Icc 1 M).powerset.filter (fun D : Finset ℕ ↦ 2 ≤ D.card ∧ ∀ x ∈ D, r ∣ x)
  have hsub_bad : (Finset.Icc 1 M).powerset.filter
        (fun D : Finset ℕ ↦
          (D : Set ℕ) ∈ AddSubmonoid.closure ⁻¹' ({S : AddSubmonoid ℕ | S.IsNumericalSemigroup}ᶜ))
      ⊆ (P₀ ∪ P₁) ∪ (Q_small ∪ Q_large) := by
    intro D hD
    obtain ⟨hDM_pow, hnotS⟩ := Finset.mem_filter.mp hD
    have hDM : D ⊆ Finset.Icc 1 M := Finset.mem_powerset.mp hDM_pow
    rcases lt_or_ge D.card 2 with hlt2 | hge2
    · have h01 : D.card = 0 ∨ D.card = 1 := by omega
      rcases h01 with h0 | h1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_powersetCard.mpr ⟨hDM, h0⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_powersetCard.mpr ⟨hDM, h1⟩))
    · have hne : D.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨r, hr_prime, hrM, hdvd⟩ :=
        exists_prime_dvd_of_not_isNumericalSemigroup_closure hDM hne hnotS
      have hr2 : 2 ≤ r := hr_prime.two_le
      by_cases hrR : r ≤ R + 1
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr2, hrR⟩,
            Finset.mem_filter.mpr ⟨hDM_pow, hdvd⟩⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨r, Finset.mem_Icc.mpr ⟨by omega, hrM⟩,
            Finset.mem_filter.mpr ⟨hDM_pow, hge2, hdvd⟩⟩))
  have hP₀_le : ∑ D ∈ P₀, w D ≤ 1 / y := by
    have hP₀_eq : P₀ = {∅} := Finset.powersetCard_zero _
    rw [hP₀_eq, Finset.sum_singleton]
    dsimp only [w]; simp only [Finset.card_empty, pow_zero, Nat.sub_zero, one_mul]
    exact (pow_one_sub_le_exp_neg M hq.2).trans
      (by simpa [y, neg_mul] using exp_neg_le_one_div hy_pos)
  have hP₁_le : ∑ D ∈ P₁, w D ≤ 16 / y := by
    have hc : ∀ D ∈ P₁, w D = q * (1 - q) ^ (M - 1) := fun D hD ↦ by
      dsimp only [w]; rw [(Finset.mem_powersetCard.mp hD).2, pow_one]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_powersetCard, Nat.card_Icc,
      nsmul_eq_mul]
    have hM_card : (M + 1 - 1).choose 1 = M := by simp
    rw [hM_card]
    have hpow : (1 - q) ^ (M - 1) ≤ Real.exp (-y / 2) := by
      refine (pow_one_sub_le_exp_neg (M - 1) hq.2).trans (Real.exp_le_exp.mpr ?_)
      have hM_sub : (M : ℝ) ≤ 2 * ((M - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : M ≤ 2 * (M - 1))
      have hmul := mul_le_mul_of_nonneg_right hM_sub hq.1
      dsimp only [y]; linarith
    calc (M : ℝ) * (q * (1 - q) ^ (M - 1))
        = y * (1 - q) ^ (M - 1) := by dsimp [y]; ring
      _ ≤ y * Real.exp (-y / 2) := mul_le_mul_of_nonneg_left hpow hy_pos.le
      _ ≤ 16 / y := mul_exp_neg_half_le hy_pos
  have hQ_small_le : ∑ D ∈ Q_small, w D ≤ 3 * (R : ℝ) / y := by
    refine (sum_biUnion_le_of_nonneg _ _ hw_nn).trans ?_
    have hr_bound : ∀ r ∈ Finset.Icc 2 (R + 1),
        (∑ D ∈ (Finset.Icc 1 M).powerset.filter (fun D : Finset ℕ ↦ ∀ x ∈ D, r ∣ x), w D) ≤
          3 / y := by
      intro r hr
      have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
      let Er : Set (Set ℕ) :=
        {A : Set ℕ | (∀ i ∈ (∅ : Finset ℕ), i ∈ A) ∧
          (∀ j ∈ Finset.Icc 1 M \ (Finset.Icc 1 M).filter (r ∣ ·), j ∉ A)}
      have hEr_meas : MeasurableSet Er :=
        measurableSet_setOfPred.mpr <|
          (Measurable.forall fun i ↦ measurable_const.imp (measurable_set_mem i)).and
            (Measurable.forall fun j ↦ measurable_const.imp (measurable_set_notMem j))
      have hEr_prob : (erGeneratorMeasure M q).real Er = (1 - q) ^ (M - M / r) := by
        rw [erGeneratorMeasure_real_cylinder (by simp)
          (fun j hj ↦ Set.mem_Icc.mpr (Finset.mem_Icc.mp (Finset.sdiff_subset hj))) (by simp) hq,
          Finset.card_empty, pow_zero, one_mul,
          Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Nat.card_Icc,
          card_filter_dvd_Icc M (by omega)]
        have : M + 1 - 1 = M := by omega
        rw [this]
      have hsum_eq : (∑ D ∈ (Finset.Icc 1 M).powerset.filter (fun D : Finset ℕ ↦ ∀ x ∈ D, r ∣ x),
          w D) = (erGeneratorMeasure M q).real Er := by
        rw [erGeneratorMeasure_real_eq_sum_powerset M hq hEr_meas]
        congr 1; ext D
        simp only [Finset.mem_filter, Finset.mem_powerset, Er, Set.mem_ofPred_eq,
          Finset.mem_sdiff, Finset.mem_coe]
        refine and_congr_right fun hDM ↦ ⟨fun hdvd ↦ ⟨by simp, fun j hj hjD ↦
          hj.2 ⟨hDM hjD, hdvd j hjD⟩⟩,
          fun hno x hxD ↦ by_contra fun hndvd ↦
            hno.2 x ⟨hDM hxD, fun hmem ↦ hndvd hmem.2⟩ hxD⟩
      rw [hsum_eq, hEr_prob]
      have hdiv_le : M / 2 ≤ M - M / r := by
        have : M / r ≤ M / 2 := Nat.div_le_div_left hr2 (by omega)
        omega
      have hpow1 : (1 - q) ^ (M - M / r) ≤ (1 - q) ^ (M / 2) :=
        pow_le_pow_of_le_one (sub_nonneg.mpr hq.2) (by linarith [hq.1]) hdiv_le
      have hpow2 : (1 - q) ^ (M / 2) ≤ Real.exp (- (y / 3)) := by
        refine (pow_one_sub_le_exp_neg (M / 2) hq.2).trans (Real.exp_le_exp.mpr ?_)
        have hM3 : (M : ℝ) ≤ 3 * ((M / 2 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : M ≤ 3 * (M / 2))
        have hmul := mul_le_mul_of_nonneg_right hM3 hq.1
        dsimp only [y]; linarith
      have hexp3 : Real.exp (-(y / 3)) ≤ 3 / y := by
        have := exp_neg_le_one_div (by positivity : 0 < y / 3)
        have hEq : 1 / (y / 3) = 3 / y := by field_simp
        rwa [hEq] at this
      exact (hpow1.trans hpow2).trans hexp3
    calc (∑ r ∈ Finset.Icc 2 (R + 1),
            ∑ D ∈ (Finset.Icc 1 M).powerset.filter (fun D : Finset ℕ ↦ ∀ x ∈ D, r ∣ x), w D)
        ≤ ∑ _r ∈ Finset.Icc 2 (R + 1), (3 / y) := Finset.sum_le_sum hr_bound
      _ = ((Finset.Icc 2 (R + 1)).card : ℝ) * (3 / y) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 3 * (R : ℝ) / y := by
          rw [Nat.card_Icc]
          have : R + 1 + 1 - 2 = R := by omega
          rw [this]; ring
  have hQ_large_le : ∑ D ∈ Q_large, w D ≤ 1 / ((R + 1 : ℕ) : ℝ) := by
    refine (sum_biUnion_le_of_nonneg _ _ hw_nn).trans ?_
    refine (Finset.sum_le_sum fun r hr ↦ sum_powerset_dvd_card_ge_two_le M
      (by have := (Finset.mem_Icc.mp hr).1; omega) hq).trans (sum_Icc_one_div_sq_le R M)
  have htot_le : (∑ D ∈ (Finset.Icc 1 M).powerset.filter
      (fun D : Finset ℕ ↦
        (D : Set ℕ) ∈ AddSubmonoid.closure ⁻¹' ({S : AddSubmonoid ℕ | S.IsNumericalSemigroup}ᶜ)),
      w D) ≤ C_R / y + 1 / ((R + 1 : ℕ) : ℝ) := by
    calc _ ≤ ∑ D ∈ (P₀ ∪ P₁) ∪ (Q_small ∪ Q_large), w D :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_bad (fun D _ _ ↦ hw_nn D)
      _ ≤ (∑ D ∈ P₀ ∪ P₁, w D) + (∑ D ∈ Q_small ∪ Q_large, w D) :=
            sum_union_le_of_nonneg hw_nn
      _ ≤ ((∑ D ∈ P₀, w D) + (∑ D ∈ P₁, w D)) +
            ((∑ D ∈ Q_small, w D) + (∑ D ∈ Q_large, w D)) :=
            add_le_add (sum_union_le_of_nonneg hw_nn) (sum_union_le_of_nonneg hw_nn)
      _ ≤ (1 / y + 16 / y) + (3 * (R : ℝ) / y + 1 / ((R + 1 : ℕ) : ℝ)) :=
            add_le_add (add_le_add hP₀_le hP₁_le) (add_le_add hQ_small_le hQ_large_le)
      _ = C_R / y + 1 / ((R + 1 : ℕ) : ℝ) := by dsimp [C_R]; ring
  have hhead_lt : C_R / y < ε / 3 := by
    rw [div_lt_iff₀ hy_pos]
    have h1 : 3 * C_R / ε < y := by linarith
    have := (div_lt_iff₀ hε).mp h1
    linarith
  linarith

/-! ### 3. Supercritical Vanishing-Probability Divergence of Expected Invariants -/

/-- Supercritical vanishing-probability divergence of expected genus: when `1 / M ∈ o(p(M))` and
`p(M) → 0` with `p(M) ∈ [0, 1]`, `E[g(S(M, p(M)))] → ∞` as `M → ∞`. -/
theorem tendsto_integral_numericalGenus_erSemigroup_atTop {p : ℕ → ℝ}
    (hp_mem : ∀ M : ℕ, p M ∈ Set.Icc 0 1)
    (hp_sup : (fun M : ℕ ↦ 1 / (M : ℝ)) =o[atTop] p)
    (hp_zero : Tendsto p atTop (𝓝 0)) :
    Tendsto (fun M : ℕ ↦ ∫ S, (S.numericalGenus : ℝ) ∂erSemigroupMeasure M (p M)) atTop atTop := by
  rw [tendsto_atTop]
  intro B
  let K : ℕ := max 1 (⌈2 * B⌉₊ + 1)
  have hK1 : 1 ≤ K := le_max_left _ _
  have h2B_le : 2 * B ≤ (K : ℝ) := by
    have hceil := Nat.le_ceil (2 * B)
    have hle : (⌈2 * B⌉₊ : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast ((Nat.le_succ _).trans (le_max_right 1 _))
    linarith
  let C_ev : Set (Set ℕ) := AddSubmonoid.closure ⁻¹' {S : AddSubmonoid ℕ | S.IsNumericalSemigroup}
  let E_K : Set (Set ℕ) :=
    {A : Set ℕ | (∀ i ∈ (∅ : Finset ℕ), i ∈ A) ∧ (∀ j ∈ Finset.Icc 1 K, j ∉ A)}
  have hC_meas : MeasurableSet C_ev :=
    measurableSet_isNumericalSemigroup.preimage measurable_addSubmonoid_closure
  have hEK_meas : MeasurableSet E_K :=
    measurableSet_setOfPred.mpr <|
      (Measurable.forall fun i ↦ measurable_const.imp (measurable_set_mem i)).and
        (Measurable.forall fun j ↦ measurable_const.imp (measurable_set_notMem j))
  have hC_tend : Tendsto (fun M : ℕ ↦ (erGeneratorMeasure M (p M)).real C_ev) atTop (𝓝 1) := by
    refine (erSemigroupMeasure_real_isNumericalSemigroup_tendsto_one hp_mem hp_sup).congr fun M ↦ ?_
    rw [erSemigroupMeasure_def,
      map_measureReal_apply measurable_addSubmonoid_closure measurableSet_isNumericalSemigroup]
  have h1pK_tend : Tendsto (fun M : ℕ ↦ (1 - p M) ^ K) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hp_zero).pow K
  have hC_ge : ∀ᶠ M in atTop, 3 / 4 ≤ (erGeneratorMeasure M (p M)).real C_ev :=
    ((tendsto_order.mp hC_tend).1 (3 / 4) (by norm_num)).mono fun _ h ↦ h.le
  have h1pK_ge : ∀ᶠ M in atTop, 3 / 4 ≤ (1 - p M) ^ K :=
    ((tendsto_order.mp h1pK_tend).1 (3 / 4) (by norm_num)).mono fun _ h ↦ h.le
  filter_upwards [eventually_ge_atTop K, hC_ge, h1pK_ge] with M hMK hCM h1pM
  have hEK_prob : (erGeneratorMeasure M (p M)).real E_K = (1 - p M) ^ K := by
    rw [erGeneratorMeasure_real_cylinder (by simp)
      (fun j hj ↦ Set.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
        (Finset.mem_Icc.mp hj).2.trans hMK⟩) (by simp) (hp_mem M),
      Finset.card_empty, pow_zero, one_mul, Nat.card_Icc]
    have : K + 1 - 1 = K := by omega
    rw [this]
  have hinter_ge : 1 / 2 ≤ (erGeneratorMeasure M (p M)).real (C_ev ∩ E_K) := by
    have hcompl_eq : (C_ev ∩ E_K)ᶜ = C_evᶜ ∪ E_Kᶜ := Set.compl_inter C_ev E_K
    have hu := measureReal_union_le (μ := erGeneratorMeasure M (p M)) C_evᶜ E_Kᶜ
    rw [← hcompl_eq, measureReal_compl_prob _ (hC_meas.inter hEK_meas),
      measureReal_compl_prob _ hC_meas, measureReal_compl_prob _ hEK_meas, hEK_prob] at hu
    linarith
  have hae_le : (C_ev ∩ E_K).indicator (fun _ : Set ℕ ↦ (K : ℝ))
      ≤ᵐ[erGeneratorMeasure M (p M)]
      fun A : Set ℕ ↦ ((AddSubmonoid.closure A).numericalGenus : ℝ) := by
    filter_upwards [ae_subset_Icc_erGeneratorMeasure M (p M)] with A hA_sub
    by_cases hAE : A ∈ C_ev ∩ E_K
    · rw [Set.indicator_of_mem hAE]
      obtain ⟨hS, -, hnoK⟩ := hAE
      have hsub_gaps : Set.Icc 1 K ⊆ (AddSubmonoid.closure A).numericalGaps := by
        intro x hx
        rw [AddSubmonoid.mem_numericalGaps, mem_closure_iff_mem_closure_inter_Iic]
        have hemp : A ∩ Set.Iic x = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y ⟨hyA, hyx⟩ ↦
          hnoK y (Finset.mem_Icc.mpr ⟨(Set.mem_Icc.mp (hA_sub hyA)).1, hyx.trans hx.2⟩) hyA
        rw [hemp, AddSubmonoid.closure_empty, AddSubmonoid.mem_bot]
        have : 1 ≤ x := hx.1; omega
      have hcardK : (Set.Icc 1 K).ncard = K := by
        rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega
      have hle_nat : K ≤ (AddSubmonoid.closure A).numericalGenus := by
        rw [AddSubmonoid.numericalGenus_def, ← hcardK]
        exact Set.ncard_le_ncard hsub_gaps hS.finite_numericalGaps
      exact_mod_cast hle_nat
    · rw [Set.indicator_of_notMem hAE]; exact Nat.cast_nonneg _
  rw [integral_erSemigroupMeasure_eq]
  have hint_le := integral_mono_ae (integrable_of_erGeneratorMeasure M (p M) _)
    (integrable_of_erGeneratorMeasure M (p M) _) hae_le
  rw [integral_indicator_const _ (hC_meas.inter hEK_meas), smul_eq_mul] at hint_le
  have hK_nn : 0 ≤ (K : ℝ) := by positivity
  have hmul : (1 / 2 : ℝ) * (K : ℝ) ≤ (erGeneratorMeasure M (p M)).real (C_ev ∩ E_K) * (K : ℝ) :=
    mul_le_mul_of_nonneg_right hinter_ge hK_nn
  linarith

/-- Supercritical vanishing-probability divergence of expected Frobenius number: when
`1 / M ∈ o(p(M))` and `p(M) → 0` with `p(M) ∈ [0, 1]`, `E[F(S(M, p(M)))] → ∞` as `M → ∞`. -/
theorem tendsto_integral_frobeniusNat_erSemigroup_atTop {p : ℕ → ℝ}
    (hp_mem : ∀ M : ℕ, p M ∈ Set.Icc 0 1)
    (hp_sup : (fun M : ℕ ↦ 1 / (M : ℝ)) =o[atTop] p)
    (hp_zero : Tendsto p atTop (𝓝 0)) :
    Tendsto (fun M : ℕ ↦ ∫ S, (frobeniusNat S : ℝ) ∂erSemigroupMeasure M (p M)) atTop atTop :=
  tendsto_atTop_mono (fun M ↦ integral_mono
      (integrable_of_erSemigroupMeasure M (p M) _)
      (integrable_of_erSemigroupMeasure M (p M) _)
      fun S ↦ by exact_mod_cast numericalGenus_le_frobeniusNat S)
    (tendsto_integral_numericalGenus_erSemigroup_atTop hp_mem hp_sup hp_zero)

private lemma list_sum_eq_sum_count :
    ∀ (L : List ℕ) (S : Finset ℕ), (∀ y ∈ L, y ∈ S) → L.sum = ∑ x ∈ S, L.count x * x
  | [], S, _ => by simp
  | a :: xs, S, hS => by
    have ha : a ∈ S := hS a List.mem_cons_self
    have hxs : ∀ y ∈ xs, y ∈ S := fun y hy ↦ hS y (List.mem_cons_of_mem a hy)
    rw [List.sum_cons, list_sum_eq_sum_count xs S hxs]
    have hcongr : (∑ x ∈ S, (a :: xs).count x * x) =
        ∑ x ∈ S, (xs.count x * x + if x = a then a else 0) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hxa : x = a
      · subst hxa
        simp [List.count_cons_self, add_mul]
      · simp [List.count_cons_of_ne (Ne.symm hxa), hxa]
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_ite_eq' S a (fun _ ↦ a)]
    simp only [ha, ↓reduceIte]
    omega

private def candBox (n r t : ℕ) :
    Finset ((Fin (t - 1) → ℕ) × ((Fin (t - 1) → ℕ) × ℕ)) :=
  (Fintype.piFinset fun _ : Fin (t - 1) ↦ Finset.Icc 1 n) ×ˢ
    ((Fintype.piFinset fun _ : Fin (t - 1) ↦ Finset.Icc 1 (r - 1)) ×ˢ Finset.Icc 1 (r - 1))

private def candMap (n t : ℕ)
    (u : (Fin (t - 1) → ℕ) × ((Fin (t - 1) → ℕ) × ℕ)) : Finset ℕ :=
  insert ((n - ∑ i : Fin (t - 1), u.2.1 i * u.1 i) / u.2.2) (Finset.univ.image u.1)

private def candSubsets (n r t : ℕ) : Finset (Finset ℕ) :=
  (candBox n r t).image (candMap n t) ∩ (Finset.Icc (n / r + 1) (n - 1)).powersetCard t

private lemma card_candSubsets_le {n r t : ℕ} (hr : 2 ≤ r) (ht : 1 ≤ t) :
    (candSubsets n r t).card ≤ r ^ t * n ^ (t - 1) := by
  have h1 : (candSubsets n r t).card ≤ ((candBox n r t).image (candMap n t)).card :=
    Finset.card_le_card Finset.inter_subset_left
  have h2 : ((candBox n r t).image (candMap n t)).card ≤ (candBox n r t).card :=
    Finset.card_image_le
  have hbox : (candBox n r t).card = n ^ (t - 1) * (r - 1) ^ t := by
    simp only [candBox, Finset.card_product, Fintype.card_piFinset, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Nat.card_Icc]
    have hn_card : n + 1 - 1 = n := by omega
    have hr_card : r - 1 + 1 - 1 = r - 1 := by omega
    have ht_eq : (t - 1) + 1 = t := by omega
    rw [hn_card, hr_card, ← pow_succ, ht_eq]
  have hpow : (r - 1) ^ t ≤ r ^ t := Nat.pow_le_pow_left (Nat.sub_le r 1) t
  exact (h1.trans h2).trans (hbox ▸ (Nat.mul_le_mul_left _ hpow).trans_eq (Nat.mul_comm _ _))

private lemma exists_mem_candSubsets_of_not_unspanned {n r : ℕ} (hr : 2 ≤ r) (hn1 : 1 ≤ n)
    {A : Set ℕ} (hlow : ∀ x ∈ Finset.Icc 1 (n / r), x ∉ A)
    (hnot : A ∉ unspannedBelowEvent n) :
    ∃ t ∈ Finset.Icc 1 (r - 1), ∃ B ∈ candSubsets n r t, ∀ y ∈ B, y ∈ A := by
  rw [mem_unspannedBelowEvent_iff] at hnot
  push Not at hnot
  let I : Finset ℕ := Finset.Icc (n / r + 1) (n - 1)
  have hsub_AI : A ∩ Set.Icc 1 (n - 1) ⊆ A ∩ (I : Set ℕ) := by
    rintro y ⟨hyA, hy1, hyn1⟩
    refine ⟨hyA, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨?_, hyn1⟩)⟩
    by_contra! hlt
    exact hlow y (Finset.mem_Icc.mpr ⟨hy1, by omega⟩) hyA
  have hn_mem : n ∈ AddSubmonoid.closure (A ∩ (I : Set ℕ)) :=
    AddSubmonoid.closure_mono hsub_AI hnot
  obtain ⟨L, hLA, hLsum⟩ := exists_list_sum_eq_of_mem_closure hn_mem
  have hL_pos : 1 ≤ L.length := by
    rcases L with _ | ⟨y, ys⟩
    · simp at hLsum; omega
    · simp
  have hL_lt_r : L.length ≤ r - 1 := by
    by_contra! hge
    have hge_r : r ≤ L.length := by omega
    have hmin_sum : L.length * (n / r + 1) ≤ L.sum := by
      have hbound : ∀ y ∈ L, n / r + 1 ≤ y :=
        fun y hy ↦ (Finset.mem_Icc.mp (hLA y hy).2).1
      clear hLsum hLA hL_pos hge hge_r
      induction L with
      | nil => simp
      | cons y ys ih =>
        rw [List.length_cons, List.sum_cons, add_mul, one_mul, add_comm (ys.length * _)]
        exact Nat.add_le_add (hbound y List.mem_cons_self)
          (ih fun z hz ↦ hbound z (List.mem_cons_of_mem y hz))
    have hr_mul : r * (n / r + 1) ≤ n :=
      (Nat.mul_le_mul_right _ hge_r).trans (hmin_sum.trans_eq hLsum)
    rw [mul_add, mul_one] at hr_mul
    have hdiv := Nat.div_add_mod n r
    have hmod := Nat.mod_lt n (by omega : 0 < r)
    omega
  classical
  let B : Finset ℕ := L.toFinset
  have hBI : B ⊆ I := fun y hy ↦ (hLA y (List.mem_toFinset.mp hy)).2
  have hBA : ∀ y ∈ B, y ∈ A := fun y hy ↦ (hLA y (List.mem_toFinset.mp hy)).1
  have hB_ne : B.Nonempty := by
    rcases L with _ | ⟨y, ys⟩
    · simp at hL_pos
    · exact ⟨y, List.mem_toFinset.mpr List.mem_cons_self⟩
  let t : ℕ := B.card
  have ht1 : 1 ≤ t := Finset.card_pos.mpr hB_ne
  have ht_le : t ≤ r - 1 := (List.toFinset_card_le L).trans hL_lt_r
  obtain ⟨m, hmB⟩ := hB_ne
  let B' : Finset ℕ := B.erase m
  have hB'_card : B'.card = t - 1 := Finset.card_erase_of_mem hmB
  let e : Fin (t - 1) ≃ B' :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hB'_card])
  let x_tup : Fin (t - 1) → ℕ := fun i ↦ (e i : ℕ)
  let a_tup : Fin (t - 1) → ℕ := fun i ↦ L.count (x_tup i)
  let a_last : ℕ := L.count m
  have hx_Icc : ∀ i : Fin (t - 1), x_tup i ∈ Finset.Icc 1 n := by
    intro i
    have hiI : x_tup i ∈ I := hBI (Finset.erase_subset m B (e i).2)
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hiI
    exact Finset.mem_Icc.mpr ⟨(Nat.le_add_left 1 (n / r)).trans h1, h2.trans (Nat.sub_le n 1)⟩
  have ha_Icc : ∀ i : Fin (t - 1), a_tup i ∈ Finset.Icc 1 (r - 1) := by
    intro i
    have hiL : x_tup i ∈ L := List.mem_toFinset.mp (Finset.erase_subset m B (e i).2)
    exact Finset.mem_Icc.mpr ⟨List.count_pos_iff.mpr hiL,
      (List.count_le_length).trans hL_lt_r⟩
  have halast_Icc : a_last ∈ Finset.Icc 1 (r - 1) := by
    have hmL : m ∈ L := List.mem_toFinset.mp hmB
    exact Finset.mem_Icc.mpr ⟨List.count_pos_iff.mpr hmL,
      (List.count_le_length).trans hL_lt_r⟩
  have himg_eq : Finset.univ.image x_tup = B' := by
    ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, x_tup]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hy ↦ ⟨e.symm ⟨y, hy⟩, by simp⟩⟩
  have hsum_tup : (∑ i : Fin (t - 1), a_tup i * x_tup i) = ∑ y ∈ B', L.count y * y := by
    have h1 := Fintype.sum_equiv e (fun i ↦ L.count (e i : ℕ) * (e i : ℕ))
      (fun y : B' ↦ L.count (y : ℕ) * (y : ℕ)) (fun _ ↦ rfl)
    exact h1.trans (Finset.sum_coe_sort B' (fun y ↦ L.count y * y))
  have hsum_B : a_last * m + (∑ i : Fin (t - 1), a_tup i * x_tup i) = n := by
    dsimp only [a_last, B'] at hsum_tup ⊢
    rw [hsum_tup, Finset.add_sum_erase B (fun y ↦ L.count y * y) hmB,
      ← list_sum_eq_sum_count L B (fun y hy ↦ List.mem_toFinset.mpr hy), hLsum]
  have halast_pos : 0 < a_last := (Finset.mem_Icc.mp halast_Icc).1
  have hm_recover : (n - ∑ i : Fin (t - 1), a_tup i * x_tup i) / a_last = m := by
    have hsub : n - ∑ i : Fin (t - 1), a_tup i * x_tup i = a_last * m := by omega
    rw [hsub, Nat.mul_div_right m halast_pos]
  have hmem_box : (x_tup, (a_tup, a_last)) ∈ candBox n r t := by
    simp only [candBox, Finset.mem_product, Fintype.mem_piFinset]
    exact ⟨hx_Icc, ha_Icc, halast_Icc⟩
  have hmap_eq : candMap n t (x_tup, (a_tup, a_last)) = B := by
    simp only [candMap, hm_recover, himg_eq]
    exact Finset.insert_erase hmB
  refine ⟨t, Finset.mem_Icc.mpr ⟨ht1, ht_le⟩, B,
    Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨_, hmem_box, hmap_eq⟩,
      Finset.mem_powersetCard.mpr ⟨hBI, rfl⟩⟩, hBA⟩

private lemma unconstrainedEr_real_unspannedBelowEvent_ge {r n : ℕ} (hr : 2 ≤ r) (hn1 : 1 ≤ n)
    {q : ℝ} (hq0 : 0 < q) (hq2 : q ≤ 1 / 2) (hnq : (n : ℝ) * q ≤ (r : ℝ)) :
    Real.exp (-2) * (1 - q * (r : ℝ) ^ (2 * r + 2)) ≤
      (unconstrainedErGeneratorMeasure q).real (unspannedBelowEvent n) := by
  have hq_Icc : q ∈ Set.Icc 0 1 := ⟨hq0.le, by linarith⟩
  let U₁ : Finset ℕ := Finset.Icc 1 (n / r)
  let U₂ : Finset ℕ := Finset.Icc (n / r + 1) (n - 1)
  let E_low : Set (Set ℕ) :=
    {A : Set ℕ | (∀ i ∈ (∅ : Finset ℕ), i ∈ A) ∧ (∀ x ∈ U₁, x ∉ A)}
  let E_high : Set (Set ℕ) :=
    ⋃ t ∈ Finset.Icc 1 (r - 1), ⋃ B ∈ candSubsets n r t,
      {A : Set ℕ | (∀ y ∈ B, y ∈ A) ∧ (∀ j ∈ (∅ : Finset ℕ), j ∉ A)}
  have hU₁ : ∀ x ∈ U₁, 1 ≤ x := fun x hx ↦ (Finset.mem_Icc.mp hx).1
  have hU₂ : ∀ x ∈ U₂, 1 ≤ x :=
    fun x hx ↦ (Nat.le_add_left 1 (n / r)).trans (Finset.mem_Icc.mp hx).1
  have hdisj : Disjoint U₁ U₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    have := (Finset.mem_Icc.mp hx1).2; have := (Finset.mem_Icc.mp hx2).1; omega
  have hE_low_supp : ∀ A : Set ℕ, A ∈ E_low ↔ A ∩ (U₁ : Set ℕ) ∈ E_low := by
    intro A
    exact ⟨fun ⟨_, h2⟩ ↦ ⟨by simp, fun x hx hxAU ↦ h2 x hx hxAU.1⟩,
      fun ⟨_, h2⟩ ↦ ⟨by simp, fun x hx hxA ↦ h2 x hx ⟨hxA, hx⟩⟩⟩
  have hE_high_supp : ∀ A : Set ℕ, A ∈ E_high ↔ A ∩ (U₂ : Set ℕ) ∈ E_high := by
    intro A; simp only [E_high, Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun ⟨t, ht, B, hB, hBA, _⟩ ↦ ⟨t, ht, B, hB, fun y hy ↦ ⟨hBA y hy,
        (Finset.mem_powersetCard.mp (Finset.mem_inter.mp hB).2).1 hy⟩, by simp⟩,
      fun ⟨t, ht, B, hB, hBA, _⟩ ↦ ⟨t, ht, B, hB, fun y hy ↦ (hBA y hy).1, by simp⟩⟩
  have hE_high_meas : MeasurableSet E_high := measurableSet_of_inter_finset_iff hE_high_supp
  have hE_compl_supp : ∀ A : Set ℕ, A ∈ E_highᶜ ↔ A ∩ (U₂ : Set ℕ) ∈ E_highᶜ :=
    fun A ↦ not_congr (hE_high_supp A)
  have hsub_ev : E_low ∩ E_highᶜ ⊆ unspannedBelowEvent n := by
    rintro A ⟨hA_low, hA_nHigh⟩
    by_contra hnot
    obtain ⟨t, ht, B, hB, hBA⟩ :=
      exists_mem_candSubsets_of_not_unspanned hr hn1 hA_low.2 hnot
    exact hA_nHigh (Set.mem_biUnion ht (Set.mem_biUnion hB ⟨hBA, by simp⟩))
  have hprob_low : Real.exp (-2) ≤ (unconstrainedErGeneratorMeasure q).real E_low := by
    rw [unconstrainedErGeneratorMeasure_real_cylinder (by simp) hU₁ (by simp) hq_Icc,
      Finset.card_empty, pow_zero, one_mul, Nat.card_Icc, Nat.add_sub_cancel]
    have hexp_q : Real.exp (-2 * q) ≤ 1 - q := exp_neg_two_mul_le_one_sub hq0.le hq2
    have hpow_ge : Real.exp ((n / r : ℕ) * (-2 * q)) ≤ (1 - q) ^ (n / r) :=
      (Real.exp_nat_mul (-2 * q) (n / r)).trans_le
        (pow_le_pow_left₀ (Real.exp_pos _).le hexp_q _)
    refine (Real.exp_le_exp.mpr ?_).trans hpow_ge
    have hr_div_nat : r * (n / r) ≤ n := Nat.mul_div_le n r
    have hr_div_real : (r : ℝ) * ((n / r : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hr_div_nat
    have hmul_q : (r : ℝ) * (((n / r : ℕ) : ℝ) * q) ≤ (r : ℝ) := by
      calc (r : ℝ) * (((n / r : ℕ) : ℝ) * q)
          = ((r : ℝ) * ((n / r : ℕ) : ℝ)) * q := by ring
        _ ≤ (n : ℝ) * q := mul_le_mul_of_nonneg_right hr_div_real hq0.le
        _ ≤ (r : ℝ) := hnq
    have hr_pos : 0 < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hdiv_q_le : ((n / r : ℕ) : ℝ) * q ≤ 1 := by nlinarith
    linarith
  have hprob_high : (unconstrainedErGeneratorMeasure q).real E_high ≤
      q * (r : ℝ) ^ (2 * r + 2) := by
    refine (measureReal_biUnion_finset_le _ (Finset.Icc 1 (r - 1)) _).trans ?_
    have ht_bound : ∀ t ∈ Finset.Icc 1 (r - 1),
        (unconstrainedErGeneratorMeasure q).real
          (⋃ B ∈ candSubsets n r t,
            {A : Set ℕ | (∀ y ∈ B, y ∈ A) ∧ (∀ j ∈ (∅ : Finset ℕ), j ∉ A)}) ≤
          q * (r : ℝ) ^ (2 * r + 1) := by
      intro t ht
      obtain ⟨ht1, htr1⟩ := Finset.mem_Icc.mp ht
      refine (measureReal_biUnion_finset_le _ (candSubsets n r t) _).trans ?_
      have hB_eq : ∀ B ∈ candSubsets n r t,
          (unconstrainedErGeneratorMeasure q).real
            {A : Set ℕ | (∀ y ∈ B, y ∈ A) ∧ (∀ j ∈ (∅ : Finset ℕ), j ∉ A)} = q ^ t := by
        intro B hB
        obtain ⟨hBU₂, hBcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_inter.mp hB).2
        rw [unconstrainedErGeneratorMeasure_real_cylinder
          (fun y hy ↦ hU₂ y (hBU₂ hy)) (by simp) (by simp) hq_Icc,
          hBcard, Finset.card_empty, pow_zero, mul_one]
      rw [Finset.sum_congr rfl hB_eq, Finset.sum_const, nsmul_eq_mul]
      have hcard_real : ((candSubsets n r t).card : ℝ) ≤ (r : ℝ) ^ t * (n : ℝ) ^ (t - 1) := by
        exact_mod_cast card_candSubsets_le hr ht1
      have ht_split : q ^ t = q * q ^ (t - 1) := by
        have : t = (t - 1) + 1 := by omega
        conv_lhs => rw [this]
        rw [pow_succ, mul_comm]
      have hr_split : (r : ℝ) ^ t = (r : ℝ) * (r : ℝ) ^ (t - 1) := by
        have : t = (t - 1) + 1 := by omega
        conv_lhs => rw [this]
        rw [pow_succ, mul_comm]
      have hnq_pow : ((n : ℝ) * q) ^ (t - 1) ≤ (r : ℝ) ^ (t - 1) :=
        pow_le_pow_left₀ (by positivity) hnq (t - 1)
      have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
      have hr_pow_le : (r : ℝ) ^ (2 * (t - 1) + 1) ≤ (r : ℝ) ^ (2 * r + 1) :=
        pow_le_pow_right₀ hr_ge1 (by omega)
      calc ((candSubsets n r t).card : ℝ) * q ^ t
          ≤ ((r : ℝ) ^ t * (n : ℝ) ^ (t - 1)) * q ^ t :=
            mul_le_mul_of_nonneg_right hcard_real (by positivity)
        _ = q * (r : ℝ) * (r : ℝ) ^ (t - 1) * ((n : ℝ) * q) ^ (t - 1) := by
            rw [ht_split, hr_split, mul_pow]; ring
        _ ≤ q * (r : ℝ) * (r : ℝ) ^ (t - 1) * (r : ℝ) ^ (t - 1) :=
            mul_le_mul_of_nonneg_left hnq_pow (by positivity)
        _ = q * (r : ℝ) ^ (2 * (t - 1) + 1) := by
            have hpow_eq : (r : ℝ) * (r : ℝ) ^ (t - 1) * (r : ℝ) ^ (t - 1) =
                (r : ℝ) ^ (2 * (t - 1) + 1) := by
              rw [show 2 * (t - 1) + 1 = (t - 1) + (t - 1) + 1 by omega, pow_add, pow_add,
                pow_one]
              ring
            rw [mul_assoc, mul_assoc, ← mul_assoc (r : ℝ), hpow_eq]
        _ ≤ q * (r : ℝ) ^ (2 * r + 1) :=
            mul_le_mul_of_nonneg_left hr_pow_le hq0.le
    calc (∑ t ∈ Finset.Icc 1 (r - 1), (unconstrainedErGeneratorMeasure q).real
            (⋃ B ∈ candSubsets n r t,
              {A : Set ℕ | (∀ y ∈ B, y ∈ A) ∧ (∀ j ∈ (∅ : Finset ℕ), j ∉ A)}))
        ≤ ∑ _t ∈ Finset.Icc 1 (r - 1), q * (r : ℝ) ^ (2 * r + 1) :=
          Finset.sum_le_sum ht_bound
      _ = ((Finset.Icc 1 (r - 1)).card : ℝ) * (q * (r : ℝ) ^ (2 * r + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (r : ℝ) * (q * (r : ℝ) ^ (2 * r + 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [Nat.card_Icc]
          exact_mod_cast (by omega : r - 1 + 1 - 1 ≤ r)
      _ = q * (r : ℝ) ^ (2 * r + 2) := by
          rw [show 2 * r + 2 = (2 * r + 1) + 1 by omega, pow_succ]; ring
  have hinter_prob := unconstrainedEr_real_inter_of_disjoint hU₁ hU₂ hdisj
    hE_low_supp hE_compl_supp hq_Icc
  have hcompl_ge : 1 - q * (r : ℝ) ^ (2 * r + 2) ≤
      (unconstrainedErGeneratorMeasure q).real E_highᶜ := by
    rw [measureReal_compl_prob _ hE_high_meas]; linarith
  by_cases hpos_rhs : 0 ≤ 1 - q * (r : ℝ) ^ (2 * r + 2)
  · calc Real.exp (-2) * (1 - q * (r : ℝ) ^ (2 * r + 2))
        ≤ (unconstrainedErGeneratorMeasure q).real E_low *
            (unconstrainedErGeneratorMeasure q).real E_highᶜ :=
          mul_le_mul hprob_low hcompl_ge hpos_rhs measureReal_nonneg
      _ = (unconstrainedErGeneratorMeasure q).real (E_low ∩ E_highᶜ) := hinter_prob.symm
      _ ≤ (unconstrainedErGeneratorMeasure q).real (unspannedBelowEvent n) :=
          measureReal_mono hsub_ev
  · push Not at hpos_rhs
    have hneg : Real.exp (-2) * (1 - q * (r : ℝ) ^ (2 * r + 2)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hpos_rhs.le
    exact hneg.trans measureReal_nonneg

/-- Supercritical vanishing-probability divergence of expected embedding dimension: when
`1 / M ∈ o(p(M))` and `p(M) → 0` with `p(M) ∈ (0, 1)`, `E[e(S(M, p(M)))] → ∞` as `M → ∞`. -/
theorem tendsto_integral_embeddingDimension_erSemigroup_atTop {p : ℕ → ℝ}
    (hp_mem : ∀ M : ℕ, p M ∈ Set.Ioo 0 1)
    (hp_sup : (fun M : ℕ ↦ 1 / (M : ℝ)) =o[atTop] p)
    (hp_zero : Tendsto p atTop (𝓝 0)) :
    Tendsto (fun M : ℕ ↦ ∫ S, (S.embeddingDimension : ℝ) ∂erSemigroupMeasure M (p M))
      atTop atTop := by
  have hMp : Tendsto (fun M : ℕ ↦ (M : ℝ) * p M) atTop atTop :=
    tendsto_mul_nat_atTop_of_inv_isLittleO (fun M ↦ (hp_mem M).1.le) hp_sup
  rw [tendsto_atTop]
  intro B
  let c₀ : ℝ := Real.exp (-2) / 2
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  obtain ⟨r₀, hr₀⟩ := exists_nat_gt (B / c₀ + 1)
  let r : ℕ := max 2 r₀
  have hr2 : 2 ≤ r := le_max_left 2 r₀
  have hr_bound : B ≤ ((r : ℝ) - 1) * c₀ := by
    have hr_gt : B / c₀ + 1 < (r : ℝ) := hr₀.trans_le (by exact_mod_cast le_max_right 2 r₀)
    have h1 : B / c₀ < (r : ℝ) - 1 := by linarith
    exact ((div_lt_iff₀ hc₀_pos).mp h1).le
  have hp_le_half : ∀ᶠ M in atTop, p M ≤ 1 / 2 :=
    ((tendsto_order.mp hp_zero).2 (1 / 2) (by norm_num)).mono fun _ h ↦ h.le
  have hpow_pos : 0 < (r : ℝ) ^ (2 * r + 2) := by
    have : 0 < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    positivity
  have hp_small : ∀ᶠ M in atTop, p M ≤ 1 / (2 * (r : ℝ) ^ (2 * r + 2)) :=
    ((tendsto_order.mp hp_zero).2 (1 / (2 * (r : ℝ) ^ (2 * r + 2)))
      (by positivity)).mono fun _ h ↦ h.le
  filter_upwards [hp_le_half, hp_small, (tendsto_atTop.mp hMp) (r : ℝ)]
    with M hM_half hM_small hMr
  have hq0 : 0 < p M := (hp_mem M).1
  have hq_Icc : p M ∈ Set.Icc 0 1 := ⟨hq0.le, (hp_mem M).2.le⟩
  have hfac_ge : 1 / 2 ≤ 1 - p M * (r : ℝ) ^ (2 * r + 2) := by
    have hmul := mul_le_mul_of_nonneg_right hM_small hpow_pos.le
    have hcancel : 1 / (2 * (r : ℝ) ^ (2 * r + 2)) * (r : ℝ) ^ (2 * r + 2) = 1 / 2 := by
      field_simp
    rw [hcancel] at hmul; linarith
  let N : ℕ := ⌊(r : ℝ) / p M⌋₊
  have hNM : N ≤ M := Nat.floor_le_of_le ((div_le_iff₀ hq0).mpr hMr)
  rw [integral_embeddingDimension_erSemigroup_eq_sum M hq_Icc]
  have hsub_sum :
      (∑ n ∈ Finset.Icc 1 N,
        p M * (unconstrainedErGeneratorMeasure (p M)).real (unspannedBelowEvent n)) ≤
      ∑ n ∈ Finset.Icc 1 M,
        p M * (unconstrainedErGeneratorMeasure (p M)).real (unspannedBelowEvent n) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right hNM)
      (fun _ _ _ ↦ mul_nonneg hq0.le measureReal_nonneg)
  have hterm_ge : ∀ n ∈ Finset.Icc 1 N,
      p M * c₀ ≤ p M * (unconstrainedErGeneratorMeasure (p M)).real (unspannedBelowEvent n) := by
    intro n hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    have hn_real : (n : ℝ) ≤ (r : ℝ) / p M :=
      (by exact_mod_cast hnN : (n : ℝ) ≤ (N : ℝ)).trans (Nat.floor_le (by positivity))
    have hnq : (n : ℝ) * p M ≤ (r : ℝ) := (le_div_iff₀ hq0).mp hn_real
    have huns := unconstrainedEr_real_unspannedBelowEvent_ge hr2 hn1 hq0 hM_half hnq
    have hc₀_le : c₀ ≤ Real.exp (-2) * (1 - p M * (r : ℝ) ^ (2 * r + 2)) := by
      dsimp only [c₀]
      calc Real.exp (-2) / 2
          = Real.exp (-2) * (1 / 2) := by ring
        _ ≤ Real.exp (-2) * (1 - p M * (r : ℝ) ^ (2 * r + 2)) :=
            mul_le_mul_of_nonneg_left hfac_ge (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_left (hc₀_le.trans huns) hq0.le
  have hNp_ge : (r : ℝ) - 1 ≤ (N : ℝ) * p M := by
    have hlt : (r : ℝ) / p M < (N : ℝ) + 1 := Nat.lt_floor_add_one ((r : ℝ) / p M)
    have hmul := mul_lt_mul_of_pos_right hlt hq0
    rw [div_mul_cancel₀ _ hq0.ne', add_mul, one_mul] at hmul
    linarith
  have hN_sum : ((r : ℝ) - 1) * c₀ ≤ ∑ _n ∈ Finset.Icc 1 N, p M * c₀ := by
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcardN : N + 1 - 1 = N := by omega
    rw [hcardN]
    calc ((r : ℝ) - 1) * c₀
        ≤ ((N : ℝ) * p M) * c₀ := mul_le_mul_of_nonneg_right hNp_ge hc₀_pos.le
      _ = (N : ℝ) * (p M * c₀) := by ring
  exact hr_bound.trans (hN_sum.trans ((Finset.sum_le_sum hterm_ge).trans hsub_sum))

/-- Supercritical vanishing-probability regime (`1 / M ∈ o(p(M))` and `lim_{M → ∞} p(M) = 0`):
`S ~ S(M, p(M))` is a numerical semigroup with probability tending to `1`, and the expected
embedding dimension, genus, and Frobenius number all tend to `+∞` as `M → ∞`. -/
theorem deLoera_threshold_supercritical {p : ℕ → ℝ}
    (hp_mem : ∀ M : ℕ, p M ∈ Set.Ioo 0 1)
    (hp_sup : (fun M : ℕ ↦ 1 / (M : ℝ)) =o[atTop] p)
    (hp_zero : Tendsto p atTop (𝓝 0)) :
    Tendsto
      (fun M : ℕ ↦ (erSemigroupMeasure M (p M)).real {S : AddSubmonoid ℕ | S.IsNumericalSemigroup})
      atTop (𝓝 1) ∧
    Tendsto (fun M : ℕ ↦ ∫ S, (S.embeddingDimension : ℝ) ∂erSemigroupMeasure M (p M))
      atTop atTop ∧
    Tendsto (fun M : ℕ ↦ ∫ S, (S.numericalGenus : ℝ) ∂erSemigroupMeasure M (p M))
      atTop atTop ∧
    Tendsto (fun M : ℕ ↦ ∫ S, (frobeniusNat S : ℝ) ∂erSemigroupMeasure M (p M))
      atTop atTop := by
  have hp_Icc : ∀ M : ℕ, p M ∈ Set.Icc 0 1 := fun M ↦ ⟨(hp_mem M).1.le, (hp_mem M).2.le⟩
  exact ⟨erSemigroupMeasure_real_isNumericalSemigroup_tendsto_one hp_Icc hp_sup,
    tendsto_integral_embeddingDimension_erSemigroup_atTop hp_mem hp_sup hp_zero,
    tendsto_integral_numericalGenus_erSemigroup_atTop hp_Icc hp_sup hp_zero,
    tendsto_integral_frobeniusNat_erSemigroup_atTop hp_Icc hp_sup hp_zero⟩

/-! ### 4. Positive-Limit Regime and Combined Three-Regime Threshold Theorem -/

/-- Positive-limit threshold regime (`lim_{M → ∞} p(M) = c > 0`) for monotone decreasing
`p : ℕ → ℝ` in `(0, 1)`: the limit satisfies `c ∈ (0, 1)`, and the expected embedding dimension,
genus, and Frobenius number of `S(M, p(M))` converge to finite real limits (given explicitly by
their expectations under `unconstrainedErSemigroupMeasure c`). -/
theorem deLoera_threshold_pos_limit {p : ℕ → ℝ} {c : ℝ}
    (hp_mem : ∀ M : ℕ, p M ∈ Set.Ioo 0 1) (hp_anti : Antitone p)
    (hc_pos : 0 < c) (hp_lim : Tendsto p atTop (𝓝 c)) :
    c ∈ Set.Ioo 0 1 ∧
      ∃ Le Lg LF : ℝ,
        Tendsto (fun M : ℕ ↦ ∫ S, (S.embeddingDimension : ℝ) ∂erSemigroupMeasure M (p M))
          atTop (𝓝 Le) ∧
        Tendsto (fun M : ℕ ↦ ∫ S, (S.numericalGenus : ℝ) ∂erSemigroupMeasure M (p M))
          atTop (𝓝 Lg) ∧
        Tendsto (fun M : ℕ ↦ ∫ S, (frobeniusNat S : ℝ) ∂erSemigroupMeasure M (p M))
          atTop (𝓝 LF) := by
  have hc_le_p0 : c ≤ p 0 := le_of_tendsto' hp_lim fun M ↦ hp_anti (Nat.zero_le M)
  have hc_Ioo : c ∈ Set.Ioo 0 1 := ⟨hc_pos, hc_le_p0.trans_lt (hp_mem 0).2⟩
  exact ⟨hc_Ioo, _, _, _,
    tendsto_integral_embeddingDimension_erSemigroup_of_tendsto hc_Ioo hp_lim,
    tendsto_integral_numericalGenus_erSemigroup_of_tendsto hc_Ioo hp_lim,
    tendsto_integral_frobeniusNat_erSemigroup_of_tendsto hc_Ioo hp_lim⟩

/-- Infimum-limit formulation of the positive-limit regime for monotone decreasing `p : ℕ → ℝ` in
`(0, 1)`: since `p` automatically converges to `⨅ M : ℕ, p M`, positivity `0 < ⨅ M : ℕ, p M` yields
finite real limits for `E[e(S)]`, `E[g(S)]`, and `E[F(S)]`. -/
theorem deLoera_threshold_pos_ciInf {p : ℕ → ℝ}
    (hp_mem : ∀ M : ℕ, p M ∈ Set.Ioo 0 1) (hp_anti : Antitone p)
    (hpos : 0 < ⨅ M : ℕ, p M) :
    (⨅ M : ℕ, p M) ∈ Set.Ioo 0 1 ∧
      ∃ Le Lg LF : ℝ,
        Tendsto (fun M : ℕ ↦ ∫ S, (S.embeddingDimension : ℝ) ∂erSemigroupMeasure M (p M))
          atTop (𝓝 Le) ∧
        Tendsto (fun M : ℕ ↦ ∫ S, (S.numericalGenus : ℝ) ∂erSemigroupMeasure M (p M))
          atTop (𝓝 Lg) ∧
        Tendsto (fun M : ℕ ↦ ∫ S, (frobeniusNat S : ℝ) ∂erSemigroupMeasure M (p M))
          atTop (𝓝 LF) := by
  have hbdd : BddBelow (Set.range p) := ⟨0, Set.forall_mem_range.mpr fun M ↦ (hp_mem M).1.le⟩
  exact deLoera_threshold_pos_limit hp_mem hp_anti hpos (tendsto_atTop_ciInf hp_anti hbdd)

/-- Combined three-regime threshold theorem of De Loera, O'Neill, and Wilburne for bounded
Erdős–Rényi random numerical semigroups `S ~ S(M, p(M))` with monotone decreasing `p : ℕ → ℝ` in
`(0, 1)`:
- (a) if `p(M) ∈ o(1 / M)`, then `P(S = {0}) → 1`;
- (b) if `1 / M ∈ o(p(M))` and `lim_{M → ∞} p(M) = 0`, then `S` is cofinite with probability
  tending to `1` and `E[e(S)] → ∞`, `E[g(S)] → ∞`, and `E[F(S)] → ∞`;
- (c) if `lim_{M → ∞} p(M) > 0` (stated both for an explicit positive limit `c` and for
  `0 < ⨅ M, p M`), then `E[e(S)]`, `E[g(S)]`, and `E[F(S)]` converge to finite real limits. -/
theorem deLoera_threshold_theorem {p : ℕ → ℝ}
    (hp_mem : ∀ M : ℕ, p M ∈ Set.Ioo 0 1) (hp_anti : Antitone p) :
    ((p =o[atTop] fun M : ℕ ↦ 1 / (M : ℝ)) →
      Tendsto (fun M : ℕ ↦ (erSemigroupMeasure M (p M)).real {(⊥ : AddSubmonoid ℕ)})
        atTop (𝓝 1)) ∧
    (((fun M : ℕ ↦ 1 / (M : ℝ)) =o[atTop] p) → Tendsto p atTop (𝓝 0) →
      Tendsto
        (fun M : ℕ ↦
          (erSemigroupMeasure M (p M)).real {S : AddSubmonoid ℕ | S.IsNumericalSemigroup})
        atTop (𝓝 1) ∧
      Tendsto (fun M : ℕ ↦ ∫ S, (S.embeddingDimension : ℝ) ∂erSemigroupMeasure M (p M))
        atTop atTop ∧
      Tendsto (fun M : ℕ ↦ ∫ S, (S.numericalGenus : ℝ) ∂erSemigroupMeasure M (p M))
        atTop atTop ∧
      Tendsto (fun M : ℕ ↦ ∫ S, (frobeniusNat S : ℝ) ∂erSemigroupMeasure M (p M))
        atTop atTop) ∧
    ((∀ c : ℝ, 0 < c → Tendsto p atTop (𝓝 c) →
        ∃ Le Lg LF : ℝ,
          Tendsto (fun M : ℕ ↦ ∫ S, (S.embeddingDimension : ℝ) ∂erSemigroupMeasure M (p M))
            atTop (𝓝 Le) ∧
          Tendsto (fun M : ℕ ↦ ∫ S, (S.numericalGenus : ℝ) ∂erSemigroupMeasure M (p M))
            atTop (𝓝 Lg) ∧
          Tendsto (fun M : ℕ ↦ ∫ S, (frobeniusNat S : ℝ) ∂erSemigroupMeasure M (p M))
            atTop (𝓝 LF)) ∧
      (0 < ⨅ M : ℕ, p M →
        ∃ Le Lg LF : ℝ,
          Tendsto (fun M : ℕ ↦ ∫ S, (S.embeddingDimension : ℝ) ∂erSemigroupMeasure M (p M))
            atTop (𝓝 Le) ∧
          Tendsto (fun M : ℕ ↦ ∫ S, (S.numericalGenus : ℝ) ∂erSemigroupMeasure M (p M))
            atTop (𝓝 Lg) ∧
          Tendsto (fun M : ℕ ↦ ∫ S, (frobeniusNat S : ℝ) ∂erSemigroupMeasure M (p M))
            atTop (𝓝 LF))) :=
  ⟨fun hsub ↦ deLoera_threshold_subcritical (fun M ↦ ⟨(hp_mem M).1.le, (hp_mem M).2.le⟩) hsub,
    fun hsup hzero ↦ deLoera_threshold_supercritical hp_mem hsup hzero,
    ⟨fun _ hc hlim ↦ (deLoera_threshold_pos_limit hp_mem hp_anti hc hlim).2,
      fun hpos ↦ (deLoera_threshold_pos_ciInf hp_mem hp_anti hpos).2⟩⟩

end Papers.arxiv_2411_13767
