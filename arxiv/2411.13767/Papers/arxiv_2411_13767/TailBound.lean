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

public import Papers.arxiv_2411_13767.Defs

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional Frobenius Tail Bounds and Moment Integrability for Erdős–Rényi Semigroups

Almost-sure cofiniteness, moment integrability, tail-event positivity, and upper bounds on the
conditional expectation `E[F(S) | F(S) ≥ u]` for unconstrained Erdős–Rényi random numerical
semigroups `S ~ S(p)`, formalized under standard Lean axioms from Bogart and Morales,
*Improved Upper Bounds on Key Invariants of Erdős-Rényi Numerical Semigroups* (`arXiv:2411.13767`).

## Main declarations

- `ae_exists_two_mul_consecutive_mem_unconstrainedEr`, `ae_isNumericalSemigroup_unconstrainedEr`:
  for every `p ∈ Set.Ioo 0 1`, almost every generator set `A` contains a consecutive pair
  `{2 * M, 2 * M + 1}` with `1 ≤ M`, so almost every `S` under `unconstrainedErSemigroupMeasure p`
  is a numerical semigroup.
- `integrable_frobeniusNat_unconstrainedEr`, `integrable_numericalGenus_unconstrainedEr`,
  `integrable_embeddingDimension_unconstrainedEr`: integrability of the Frobenius number, genus,
  and embedding dimension under `unconstrainedErSemigroupMeasure p` for all `p ∈ Set.Ioo 0 1`.
- `measureReal_frobeniusNat_ge_pos`, `isProbabilityMeasure_cond_frobeniusNat_ge`: for every
  `p ∈ Set.Ioo 0 1` and `u : ℝ`, the tail event `{S | u ≤ (frobeniusNat S : ℝ)}` has strictly
  positive probability, so the conditional measure is a genuine probability measure.
- `setIntegral_frobeniusNat_ge_le`, `integral_cond_frobeniusNat_ge_le`: upper bound
  `E[F(S) | F(S) ≥ u] ≤ 8 / p ^ 4 + 4 * u / p ^ 2 + u ^ 2` for all `p ∈ Set.Ioo 0 1` and `0 ≤ u`
  (together with strict inequality `setIntegral_frobeniusNat_ge_lt` and
  `integral_cond_frobeniusNat_ge_lt`).
- `counterexample_lem_unlikelycase_eq`, `counterexample_lem_unlikelycase_pos_u`: compiling
  refutations of literal equality `=` in the source tail-expectation formula on
  `unconstrainedErSemigroupMeasure (1 / 2)` at `u = 0` and `u = 1`.

## Source correspondence

Source paper: `paper.tex` (`arXiv:2411.13767`).
- Section 4, Equation (5) (`lines 417–419`): consecutive-generator Frobenius bound
  `F(S) ≤ F(⟨2n, 2n + 1⟩) = (2n - 1)(2n) - 1 < 4n^2` and almost-sure finiteness.
- Section 4, Lemma 4.1 (`lem:unlikelycase`, `lines 420–435`): conditional tail expectation bound
  `E[F(S) | F(S) ≥ u] ≤ 8 / p ^ 4 + 4 * u / p ^ 2 + u ^ 2`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2411_13767

/-! ### 1. Discrete Expectations, Coordinate-Split Independence, and Geometric Series -/

private lemma integrable_and_integral_comp_nat {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℕ} (hX : Measurable X) {g : ℕ → ℝ}
    (hsum : Summable (fun k : ℕ ↦ μ.real (X ⁻¹' {k}) * ‖g k‖)) :
    Integrable (fun ω ↦ g (X ω)) μ ∧
      ∫ ω, g (X ω) ∂μ = ∑' k : ℕ, μ.real (X ⁻¹' {k}) * g k := by
  let ν : Measure ℕ := μ.map X
  have hmass (k : ℕ) : ν.real {k} = μ.real (X ⁻¹' {k}) := by
    rw [measureReal_def, Measure.map_apply hX (.singleton k), ← measureReal_def]
  have hfin (k : ℕ) : ν {k} ≠ ∞ := by
    rw [Measure.map_apply hX (.singleton k)]
    exact measure_ne_top μ _
  have hsum' : Summable (fun k : ℕ ↦ (ν {k}).toReal * ‖g k‖) := by
    refine hsum.congr fun k ↦ ?_
    rw [← measureReal_def, hmass k]
  have hg_ν : Integrable g ν := by
    rw [← Measure.sum_smul_dirac ν]
    exact integrable_sum_dirac hfin hsum'
  have hg_meas : AEStronglyMeasurable g ν := (Measurable.of_discrete (f := g)).aestronglyMeasurable
  have hgX : Integrable (fun ω ↦ g (X ω)) μ :=
    (integrable_map_measure hg_meas hX.aemeasurable).mp hg_ν
  refine ⟨hgX, ?_⟩
  rw [← integral_map hX.aemeasurable hg_meas, integral_countable hg_ν]
  refine tsum_congr fun k ↦ ?_
  rw [hmass k, smul_eq_mul]

private lemma measurable_reconstruct_subset (S : Set ℕ) :
    Measurable (fun f : S → Prop ↦ {n : ℕ | ∃ h : n ∈ S, f ⟨n, h⟩}) := by
  rw [measurable_set_iff]
  intro n
  by_cases hn : n ∈ S
  · have hEq : (fun f : S → Prop ↦ n ∈ {k : ℕ | ∃ h : k ∈ S, f ⟨k, h⟩}) =
        fun f : S → Prop ↦ f ⟨n, hn⟩ := by
      ext f
      simp [hn]
    rw [hEq]
    exact measurable_pi_apply (⟨n, hn⟩ : S)
  · have hEq : (fun f : S → Prop ↦ n ∈ {k : ℕ | ∃ h : k ∈ S, f ⟨k, h⟩}) = fun _ ↦ False := by
      ext f
      simp [hn]
    rw [hEq]
    exact measurable_const

private lemma indepFun_inter_Iic_inter_Ioi (N : ℕ) (p : ℝ) :
    IndepFun (fun A : Set ℕ ↦ A ∩ Set.Iic N) (fun A : Set ℕ ↦ A ∩ Set.Ioi N)
      (unconstrainedErGeneratorMeasure p) := by
  have hdisj : Disjoint (Set.Iic N) (Set.Ioi N) :=
    Set.disjoint_left.mpr fun _ (hle : _ ≤ N) (hgt : N < _) ↦ not_lt_of_ge hle hgt
  have hind := (iIndepFun_mem_unconstrainedErGeneratorMeasure p).indepFun_set
    (Set.Iic N) (Set.Ioi N) hdisj measurable_set_mem
  have hcomp := hind.comp (measurable_reconstruct_subset (Set.Iic N))
    (measurable_reconstruct_subset (Set.Ioi N))
  have hL : ((fun f : Set.Iic N → Prop ↦ {n : ℕ | ∃ h : n ∈ Set.Iic N, f ⟨n, h⟩}) ∘
      fun (A : Set ℕ) (i : Set.Iic N) ↦ (i : ℕ) ∈ A) = fun A : Set ℕ ↦ A ∩ Set.Iic N := by
    ext A n
    simp [Set.mem_inter_iff, and_comm]
  have hR : ((fun f : Set.Ioi N → Prop ↦ {n : ℕ | ∃ h : n ∈ Set.Ioi N, f ⟨n, h⟩}) ∘
      fun (A : Set ℕ) (j : Set.Ioi N) ↦ (j : ℕ) ∈ A) = fun A : Set ℕ ↦ A ∩ Set.Ioi N := by
    ext A n
    simp [Set.mem_inter_iff, and_comm]
  rwa [hL, hR] at hcomp

private lemma measureReal_inter_of_split (N : ℕ) (p : ℝ) {B₁ B₂ : Set (Set ℕ)}
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) :
    (unconstrainedErGeneratorMeasure p).real
        (((fun A : Set ℕ ↦ A ∩ Set.Iic N) ⁻¹' B₁) ∩ ((fun A : Set ℕ ↦ A ∩ Set.Ioi N) ⁻¹' B₂)) =
      (unconstrainedErGeneratorMeasure p).real ((fun A : Set ℕ ↦ A ∩ Set.Iic N) ⁻¹' B₁) *
        (unconstrainedErGeneratorMeasure p).real ((fun A : Set ℕ ↦ A ∩ Set.Ioi N) ⁻¹' B₂) := by
  rw [measureReal_def,
    (indepFun_inter_Iic_inter_Ioi N p).measure_inter_preimage_eq_mul B₁ B₂ hB₁ hB₂,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]

private lemma setIntegral_eq_measureReal_mul_integral_of_split (N : ℕ) (p : ℝ)
    {B : Set (Set ℕ)} (hB : MeasurableSet B) {g : Set ℕ → ℝ} (hg : Measurable g) :
    ∫ A in (fun A : Set ℕ ↦ A ∩ Set.Iic N) ⁻¹' B, g (A ∩ Set.Ioi N)
        ∂unconstrainedErGeneratorMeasure p =
      (unconstrainedErGeneratorMeasure p).real ((fun A : Set ℕ ↦ A ∩ Set.Iic N) ⁻¹' B) *
        ∫ A, g (A ∩ Set.Ioi N) ∂unconstrainedErGeneratorMeasure p := by
  let P := unconstrainedErGeneratorMeasure p
  let s : Set (Set ℕ) := (fun A : Set ℕ ↦ A ∩ Set.Iic N) ⁻¹' B
  have hs : MeasurableSet s := hB.preimage (by fun_prop)
  let φ : Set ℕ → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
  have hφ : Measurable φ := measurable_const.indicator hB
  have hind : IndepFun (φ ∘ fun A : Set ℕ ↦ A ∩ Set.Iic N)
      (g ∘ fun A : Set ℕ ↦ A ∩ Set.Ioi N) P :=
    (indepFun_inter_Iic_inter_Ioi N p).comp hφ hg
  have hpt (A : Set ℕ) :
      s.indicator (fun C : Set ℕ ↦ g (C ∩ Set.Ioi N)) A =
        (φ ∘ fun C : Set ℕ ↦ C ∩ Set.Iic N) A * (g ∘ fun C : Set ℕ ↦ C ∩ Set.Ioi N) A := by
    by_cases hA : A ∈ s
    · have hAB : A ∩ Set.Iic N ∈ B := hA
      simp [φ, hA, hAB]
    · have hAB : A ∩ Set.Iic N ∉ B := hA
      simp [φ, hA, hAB]
  have hind_eq : (φ ∘ fun C : Set ℕ ↦ C ∩ Set.Iic N) = s.indicator (1 : Set ℕ → ℝ) := by
    ext A
    by_cases hA : A ∈ s
    · have hAB : A ∩ Set.Iic N ∈ B := hA
      simp [φ, hA, hAB]
    · have hAB : A ∩ Set.Iic N ∉ B := hA
      simp [φ, hA, hAB]
  calc
    ∫ A in s, g (A ∩ Set.Ioi N) ∂P
      = ∫ A, s.indicator (fun C : Set ℕ ↦ g (C ∩ Set.Ioi N)) A ∂P := (integral_indicator hs).symm
    _ = ∫ A, (φ ∘ fun C : Set ℕ ↦ C ∩ Set.Iic N) A * (g ∘ fun C : Set ℕ ↦ C ∩ Set.Ioi N) A ∂P := by
        simp_rw [hpt]
    _ = (∫ A, (φ ∘ fun C : Set ℕ ↦ C ∩ Set.Iic N) A ∂P) *
          ∫ A, (g ∘ fun C : Set ℕ ↦ C ∩ Set.Ioi N) A ∂P :=
        hind.integral_fun_mul_eq_mul_integral
          (hφ.comp (by fun_prop)).aestronglyMeasurable
          (hg.comp (by fun_prop)).aestronglyMeasurable
    _ = P.real s * ∫ A, g (A ∩ Set.Ioi N) ∂P := by
        rw [hind_eq, integral_indicator_one hs]
        rfl

private lemma summable_geom_shift_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (d : ℕ) :
    Summable (fun k : ℕ ↦ (r ^ k * (1 - r)) * ‖((k + 1 : ℕ) : ℝ) ^ d‖) := by
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have h1 : Summable (fun k : ℕ ↦ (k : ℝ) ^ d * r ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one d hr_norm
  have hshift : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ d * r ^ (k + 1)) :=
    (summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ) ^ d * r ^ k) 1).mpr h1
  by_cases hr_zero : r = 0
  · subst hr_zero
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by simpa using hk
    simp [zero_pow hk0]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
    have hmul := hshift.mul_left ((1 - r) / r)
    refine hmul.congr fun k ↦ ?_
    rw [Real.norm_of_nonneg (by positivity), pow_succ]
    field_simp [hr_pos.ne']

private lemma tsum_geom_shift_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, (r ^ k * (1 - r)) * ((k + 1 : ℕ) : ℝ)) = 1 / (1 - r) := by
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hsub : 0 < 1 - r := sub_pos.mpr hr1
  have hs0 : HasSum (fun k : ℕ ↦ r ^ k) ((1 - r)⁻¹) := hasSum_geometric_of_lt_one hr0 hr1
  have hs1 : HasSum (fun k : ℕ ↦ (k : ℝ) * r ^ k) (r / (1 - r) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hr_norm
  have hcomb : HasSum (fun k : ℕ ↦ (1 - r) * ((k : ℝ) * r ^ k + r ^ k))
      ((1 - r) * (r / (1 - r) ^ 2 + (1 - r)⁻¹)) := (hs1.add hs0).mul_left (1 - r)
  have hEq : (fun k : ℕ ↦ (r ^ k * (1 - r)) * ((k + 1 : ℕ) : ℝ)) =
      fun k : ℕ ↦ (1 - r) * ((k : ℝ) * r ^ k + r ^ k) := by
    ext k; push_cast; ring
  rw [hEq, hcomb.tsum_eq]
  field_simp [hsub.ne']
  ring

private lemma tsum_geom_shift_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, (r ^ k * (1 - r)) * ((k + 1 : ℕ) : ℝ) ^ 2) = (2 - (1 - r)) / (1 - r) ^ 2 := by
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hsub : 0 < 1 - r := sub_pos.mpr hr1
  have hs0 : HasSum (fun k : ℕ ↦ r ^ k) ((1 - r)⁻¹) := hasSum_geometric_of_lt_one hr0 hr1
  have hs1 : HasSum (fun k : ℕ ↦ (k : ℝ) * r ^ k) (r / (1 - r) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hr_norm
  have hs2 : HasSum (fun k : ℕ ↦ (k : ℝ) ^ 2 * r ^ k) (r * (1 + r) / (1 - r) ^ 3) :=
    hasSum_sq_mul_geometric_of_norm_lt_one hr_norm
  have hcomb :
      HasSum (fun k : ℕ ↦ (1 - r) * ((k : ℝ) ^ 2 * r ^ k + 2 * ((k : ℝ) * r ^ k) + r ^ k))
        ((1 - r) * (r * (1 + r) / (1 - r) ^ 3 + 2 * (r / (1 - r) ^ 2) + (1 - r)⁻¹)) :=
    ((hs2.add (hs1.mul_left 2)).add hs0).mul_left (1 - r)
  have hEq : (fun k : ℕ ↦ (r ^ k * (1 - r)) * ((k + 1 : ℕ) : ℝ) ^ 2) =
      fun k : ℕ ↦ (1 - r) * ((k : ℝ) ^ 2 * r ^ k + 2 * ((k : ℝ) * r ^ k) + r ^ k) := by
    ext k; push_cast; ring
  rw [hEq, hcomb.tsum_eq]
  field_simp [hsub.ne']
  ring

private lemma tsum_geom_sq {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    (∑' k : ℕ, (p * (1 - p) ^ k) * (k : ℝ) ^ 2) = (1 - p) * (2 - p) / p ^ 2 := by
  have hr0 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2.le
  have hr_norm : ‖1 - p‖ < 1 := by
    rw [Real.norm_of_nonneg hr0]
    linarith [hp.1]
  have hs2 := (hasSum_sq_mul_geometric_of_norm_lt_one hr_norm).mul_left p
  have hEq : (fun k : ℕ ↦ (p * (1 - p) ^ k) * (k : ℝ) ^ 2) =
      fun k : ℕ ↦ p * ((k : ℝ) ^ 2 * (1 - p) ^ k) := by
    ext k; ring
  rw [hEq, hs2.tsum_eq]
  have hp0 : p ≠ 0 := hp.1.ne'
  field_simp [hp0]
  ring

/-! ### 2. Shifted Consecutive-Pair Waiting Times, Cofiniteness, and Integrability -/

private def goodPairEvent (m : ℕ) : Set (Set ℕ) :=
  {A : Set ℕ | ∃ j : ℕ, m + 2 * j + 1 ∈ A ∧ m + 2 * j + 2 ∈ A}

private noncomputable def firstConsecutivePair (m : ℕ) (A : Set ℕ) : ℕ :=
  sInf {j : ℕ | m + 2 * j + 1 ∈ A ∧ m + 2 * j + 2 ∈ A}

private def pairFailUpTo (m k : ℕ) : Set (Set ℕ) :=
  {A : Set ℕ | ∀ j < k, ¬ (m + 2 * j + 1 ∈ A ∧ m + 2 * j + 2 ∈ A)}

private lemma measurableSet_goodPairEvent (m : ℕ) : MeasurableSet (goodPairEvent m) :=
  measurableSet_setOfPred.mpr <| Measurable.exists fun j ↦
    (measurable_set_mem (m + 2 * j + 1)).and (measurable_set_mem (m + 2 * j + 2))

private lemma measurableSet_pairFailUpTo (m k : ℕ) : MeasurableSet (pairFailUpTo m k) :=
  measurableSet_setOfPred.mpr <| Measurable.forall fun j ↦ measurable_const.imp
    ((measurable_set_mem (m + 2 * j + 1)).and (measurable_set_mem (m + 2 * j + 2))).not

private lemma firstConsecutivePair_preimage_zero (m : ℕ) :
    firstConsecutivePair m ⁻¹' {0} =
      {A : Set ℕ | m + 1 ∈ A ∧ m + 2 ∈ A} ∪ (goodPairEvent m)ᶜ := by
  ext A
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq,
    Set.mem_compl_iff, firstConsecutivePair, goodPairEvent]
  constructor
  · intro h0
    by_cases hex : ∃ j : ℕ, m + 2 * j + 1 ∈ A ∧ m + 2 * j + 2 ∈ A
    · left
      have hmem := Nat.sInf_mem (s := {j : ℕ | m + 2 * j + 1 ∈ A ∧ m + 2 * j + 2 ∈ A}) hex
      rw [h0] at hmem
      simpa using hmem
    · exact Or.inr hex
  · rintro (⟨h1, h2⟩ | hnot)
    · exact Nat.le_zero.mp (Nat.sInf_le (s := {j : ℕ | m + 2 * j + 1 ∈ A ∧ m + 2 * j + 2 ∈ A})
        (by simpa using And.intro h1 h2))
    · have hemp : {j : ℕ | m + 2 * j + 1 ∈ A ∧ m + 2 * j + 2 ∈ A} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun j hj ↦ hnot ⟨j, hj⟩
      rw [hemp, Nat.sInf_empty]

private lemma firstConsecutivePair_preimage_succ (m k : ℕ) :
    firstConsecutivePair m ⁻¹' {k + 1} =
      pairFailUpTo m (k + 1) ∩
        {A : Set ℕ | m + 2 * (k + 1) + 1 ∈ A ∧ m + 2 * (k + 1) + 2 ∈ A} := by
  ext A
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
    firstConsecutivePair, pairFailUpTo]
  let S : Set ℕ := {j : ℕ | m + 2 * j + 1 ∈ A ∧ m + 2 * j + 2 ∈ A}
  change sInf S = k + 1 ↔ (∀ j < k + 1, j ∉ S) ∧ k + 1 ∈ S
  constructor
  · intro hs
    have hne : S.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty.mp hemp, Nat.sInf_empty] at hs
      omega
    refine ⟨fun j hj hjS ↦ ?_, hs ▸ Nat.sInf_mem hne⟩
    have hle := Nat.sInf_le hjS
    omega
  · rintro ⟨hmin, hkS⟩
    refine le_antisymm (Nat.sInf_le hkS) (le_csInf ⟨k + 1, hkS⟩ fun j hjS ↦ ?_)
    by_contra hlt
    exact hmin j (not_le.mp hlt) hjS

private lemma measurable_firstConsecutivePair (m : ℕ) : Measurable (firstConsecutivePair m) := by
  refine measurable_to_countable' fun n ↦ ?_
  rcases n with _ | k
  · rw [firstConsecutivePair_preimage_zero]
    exact ((measurable_set_mem (m + 1)).and (measurable_set_mem (m + 2))).setOf.union
      (measurableSet_goodPairEvent m).compl
  · rw [firstConsecutivePair_preimage_succ]
    exact (measurableSet_pairFailUpTo m (k + 1)).inter
      ((measurable_set_mem _).and (measurable_set_mem _)).setOf

private lemma firstConsecutivePair_inter_Ioi (m : ℕ) (A : Set ℕ) :
    firstConsecutivePair m (A ∩ Set.Ioi m) = firstConsecutivePair m A := by
  change sInf {j : ℕ | m + 2 * j + 1 ∈ A ∩ Set.Ioi m ∧ m + 2 * j + 2 ∈ A ∩ Set.Ioi m} =
    sInf {j : ℕ | m + 2 * j + 1 ∈ A ∧ m + 2 * j + 2 ∈ A}
  congr 1
  ext j
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ioi]
  exact ⟨fun h ↦ ⟨h.1.1, h.2.1⟩, fun h ↦ ⟨⟨h.1, by omega⟩, ⟨h.2, by omega⟩⟩⟩

private lemma measureReal_pairHit (m k : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (unconstrainedErGeneratorMeasure p).real
        {A : Set ℕ | m + 2 * k + 1 ∈ A ∧ m + 2 * k + 2 ∈ A} = p ^ 2 := by
  let I : Finset ℕ := {m + 2 * k + 1, m + 2 * k + 2}
  have hcard : I.card = 2 := Finset.card_pair (by omega)
  have hEq : {A : Set ℕ | m + 2 * k + 1 ∈ A ∧ m + 2 * k + 2 ∈ A} =
      {A : Set ℕ | (∀ i ∈ I, i ∈ A) ∧ (∀ j ∈ (∅ : Finset ℕ), j ∉ A)} := by
    ext A; simp [I]
  rw [hEq, unconstrainedErGeneratorMeasure_real_cylinder
    (fun i hi ↦ by simp [I] at hi; omega) (by simp) (by simp) hp, hcard]
  simp

private lemma measureReal_pairFailUpTo (m k : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (unconstrainedErGeneratorMeasure p).real (pairFailUpTo m k) = (1 - p ^ 2) ^ k := by
  induction k with
  | zero =>
    have huniv : pairFailUpTo m 0 = Set.univ := by ext A; simp [pairFailUpTo]
    rw [huniv, probReal_univ, pow_zero]
  | succ k ih =>
    let N := m + 2 * k
    let H : Set (Set ℕ) := {B : Set ℕ | m + 2 * k + 1 ∈ B ∧ m + 2 * k + 2 ∈ B}
    have hH_meas : MeasurableSet H :=
      ((measurable_set_mem _).and (measurable_set_mem _)).setOf
    have hpreL : (fun A : Set ℕ ↦ A ∩ Set.Iic N) ⁻¹' pairFailUpTo m k = pairFailUpTo m k := by
      ext A
      simp only [Set.mem_preimage, pairFailUpTo, Set.mem_ofPred_eq, Set.mem_inter_iff,
        Set.mem_Iic, N]
      refine ⟨fun h j hj hjA ↦ h j hj ⟨⟨hjA.1, by omega⟩, ⟨hjA.2, by omega⟩⟩,
        fun h j hj hjA ↦ h j hj ⟨hjA.1.1, hjA.2.1⟩⟩
    have hpreR : (fun A : Set ℕ ↦ A ∩ Set.Ioi N) ⁻¹' Hᶜ = Hᶜ := by
      ext A
      simp only [Set.mem_preimage, Set.mem_compl_iff, H, Set.mem_ofPred_eq, Set.mem_inter_iff,
        Set.mem_Ioi, N]
      exact not_congr ⟨fun h ↦ ⟨h.1.1, h.2.1⟩, fun h ↦ ⟨⟨h.1, by omega⟩, ⟨h.2, by omega⟩⟩⟩
    have hstep : pairFailUpTo m (k + 1) = pairFailUpTo m k ∩ Hᶜ := by
      ext A
      simp only [pairFailUpTo, H, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
        Nat.lt_succ_iff_lt_or_eq]
      exact ⟨fun h ↦ ⟨fun j hj ↦ h j (Or.inl hj), h k (Or.inr rfl)⟩,
        fun ⟨h1, h2⟩ j hj ↦ hj.elim (h1 j) (fun hjk ↦ hjk ▸ h2)⟩
    have split := measureReal_inter_of_split N p (measurableSet_pairFailUpTo m k) hH_meas.compl
    rw [hpreL, hpreR] at split
    rw [hstep, split, ih, probReal_compl_eq_one_sub hH_meas, measureReal_pairHit m k hp,
      pow_succ (1 - p ^ 2) k]

private lemma ae_goodPairEvent (m : ℕ) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∀ᵐ A ∂unconstrainedErGeneratorMeasure p, A ∈ goodPairEvent m := by
  let P := unconstrainedErGeneratorMeasure p
  have hp_Icc : p ∈ Set.Icc 0 1 := ⟨hp.1.le, hp.2.le⟩
  have hle_pow (N : ℕ) : P.real (goodPairEvent m)ᶜ ≤ (1 - p ^ 2) ^ N := by
    rw [← measureReal_pairFailUpTo m N hp_Icc]
    refine measureReal_mono ?_
    intro A hA j _ hjA
    exact hA ⟨j, hjA⟩
  have hr0 : 0 ≤ 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
  have hr1 : 1 - p ^ 2 < 1 := by nlinarith [hp.1]
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hle0 : P.real (goodPairEvent m)ᶜ ≤ 0 :=
    ge_of_tendsto htend (Eventually.of_forall hle_pow)
  have hEq0 : P.real (goodPairEvent m)ᶜ = 0 := le_antisymm hle0 measureReal_nonneg
  exact (mem_ae_iff (s := goodPairEvent m)).mpr ((measureReal_eq_zero_iff (μ := P)).mp hEq0)

private lemma measureReal_firstConsecutivePair_eq (m k : ℕ) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    (unconstrainedErGeneratorMeasure p).real (firstConsecutivePair m ⁻¹' {k}) =
      (1 - p ^ 2) ^ k * p ^ 2 := by
  let P := unconstrainedErGeneratorMeasure p
  have hp_Icc : p ∈ Set.Icc 0 1 := ⟨hp.1.le, hp.2.le⟩
  rcases k with _ | k
  · have h0 : firstConsecutivePair m ⁻¹' {0} =ᵐ[P] {A : Set ℕ | m + 1 ∈ A ∧ m + 2 ∈ A} := by
      filter_upwards [ae_goodPairEvent m hp] with A hA
      change A ∈ firstConsecutivePair m ⁻¹' {0} ↔ A ∈ {A : Set ℕ | m + 1 ∈ A ∧ m + 2 ∈ A}
      rw [firstConsecutivePair_preimage_zero]
      simp [hA]
    rw [measureReal_congr h0]
    simpa using measureReal_pairHit m 0 hp_Icc
  · let N := m + 2 * (k + 1)
    let H : Set (Set ℕ) :=
      {B : Set ℕ | m + 2 * (k + 1) + 1 ∈ B ∧ m + 2 * (k + 1) + 2 ∈ B}
    have hH_meas : MeasurableSet H :=
      ((measurable_set_mem _).and (measurable_set_mem _)).setOf
    have hpreL :
        (fun A : Set ℕ ↦ A ∩ Set.Iic N) ⁻¹' pairFailUpTo m (k + 1) = pairFailUpTo m (k + 1) := by
      ext A
      simp only [Set.mem_preimage, pairFailUpTo, Set.mem_ofPred_eq, Set.mem_inter_iff,
        Set.mem_Iic, N]
      refine ⟨fun h j hj hjA ↦ h j hj ⟨⟨hjA.1, by omega⟩, ⟨hjA.2, by omega⟩⟩,
        fun h j hj hjA ↦ h j hj ⟨hjA.1.1, hjA.2.1⟩⟩
    have hpreR : (fun A : Set ℕ ↦ A ∩ Set.Ioi N) ⁻¹' H = H := by
      ext A
      simp only [Set.mem_preimage, H, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ioi, N]
      exact ⟨fun h ↦ ⟨h.1.1, h.2.1⟩, fun h ↦ ⟨⟨h.1, by omega⟩, ⟨h.2, by omega⟩⟩⟩
    have split := measureReal_inter_of_split N p (measurableSet_pairFailUpTo m (k + 1)) hH_meas
    rw [hpreL, hpreR] at split
    rw [firstConsecutivePair_preimage_succ, split, measureReal_pairFailUpTo m (k + 1) hp_Icc,
      measureReal_pairHit m (k + 1) hp_Icc]

private lemma integrable_and_integral_firstConsecutivePair_succ (m : ℕ) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) :
    Integrable (fun A : Set ℕ ↦ ((firstConsecutivePair m A + 1 : ℕ) : ℝ))
        (unconstrainedErGeneratorMeasure p) ∧
      ∫ A, ((firstConsecutivePair m A + 1 : ℕ) : ℝ) ∂unconstrainedErGeneratorMeasure p =
        1 / p ^ 2 := by
  have hr0 : 0 ≤ 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
  have hr1 : 1 - p ^ 2 < 1 := by nlinarith [hp.1]
  have hsub : 1 - (1 - p ^ 2) = p ^ 2 := by ring
  have hsum : Summable (fun k : ℕ ↦
      (unconstrainedErGeneratorMeasure p).real (firstConsecutivePair m ⁻¹' {k}) *
        ‖((k + 1 : ℕ) : ℝ)‖) := by
    refine (summable_geom_shift_pow hr0 hr1 1).congr fun k ↦ ?_
    rw [measureReal_firstConsecutivePair_eq m k hp, hsub, pow_one]
  obtain ⟨hint, heq⟩ := integrable_and_integral_comp_nat (measurable_firstConsecutivePair m) hsum
  refine ⟨hint, ?_⟩
  rw [heq]
  have htsum := tsum_geom_shift_one hr0 hr1
  rw [hsub] at htsum
  simpa [measureReal_firstConsecutivePair_eq m _ hp] using htsum

private lemma integrable_and_integral_firstConsecutivePair_succ_sq (m : ℕ) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) :
    Integrable (fun A : Set ℕ ↦ ((firstConsecutivePair m A + 1 : ℕ) : ℝ) ^ 2)
        (unconstrainedErGeneratorMeasure p) ∧
      ∫ A, ((firstConsecutivePair m A + 1 : ℕ) : ℝ) ^ 2 ∂unconstrainedErGeneratorMeasure p =
        (2 - p ^ 2) / p ^ 4 := by
  have hr0 : 0 ≤ 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
  have hr1 : 1 - p ^ 2 < 1 := by nlinarith [hp.1]
  have hsub : 1 - (1 - p ^ 2) = p ^ 2 := by ring
  have hsum : Summable (fun k : ℕ ↦
      (unconstrainedErGeneratorMeasure p).real (firstConsecutivePair m ⁻¹' {k}) *
        ‖((k + 1 : ℕ) : ℝ) ^ 2‖) := by
    refine (summable_geom_shift_pow hr0 hr1 2).congr fun k ↦ ?_
    rw [measureReal_firstConsecutivePair_eq m k hp, hsub]
  obtain ⟨hint, heq⟩ := integrable_and_integral_comp_nat (measurable_firstConsecutivePair m) hsum
  refine ⟨hint, ?_⟩
  rw [heq]
  have htsum := tsum_geom_shift_sq hr0 hr1
  rw [hsub, show (p ^ 2) ^ 2 = p ^ 4 by ring] at htsum
  simpa [measureReal_firstConsecutivePair_eq m _ hp] using htsum

private lemma frobeniusNat_closure_lt_sq_firstConsecutivePair {m : ℕ} (hm : 1 ≤ m) {A : Set ℕ}
    (hA : A ∈ goodPairEvent m) :
    (AddSubmonoid.closure A).IsNumericalSemigroup ∧
      frobeniusNat (AddSubmonoid.closure A) <
        ((m - 1) + 2 * (firstConsecutivePair m A + 1)) ^ 2 := by
  let j := firstConsecutivePair m A
  have hj_mem : m + 2 * j + 1 ∈ A ∧ m + 2 * j + 2 ∈ A :=
    Nat.sInf_mem (s := {k : ℕ | m + 2 * k + 1 ∈ A ∧ m + 2 * k + 2 ∈ A}) hA
  let a := m + 2 * j + 1
  have ha1 : 1 ≤ a := by omega
  have hpair_nsg : (AddSubmonoid.closure ({a, a + 1} : Set ℕ)).IsNumericalSemigroup :=
    (AddSubmonoid.isNumericalSemigroup_closure_pair_iff a (a + 1)).mpr (by simp)
  have hle : AddSubmonoid.closure ({a, a + 1} : Set ℕ) ≤ AddSubmonoid.closure A := by
    refine AddSubmonoid.closure_le.mpr fun x hx ↦ ?_
    rcases hx with rfl | rfl
    · exact AddSubmonoid.subset_closure hj_mem.1
    · exact AddSubmonoid.subset_closure (by simpa [a, add_assoc] using hj_mem.2)
  have hF_le : frobeniusNat (AddSubmonoid.closure A) ≤ (a - 1) * a - 1 := by
    rw [← frobeniusNat_closure_consecutive ha1]
    exact frobeniusNat_anti hle hpair_nsg
  have hlt : (a - 1) * a - 1 < ((m - 1) + 2 * (j + 1)) ^ 2 := by
    have ha_eq : (m - 1) + 2 * (j + 1) = a := by omega
    rw [ha_eq]
    have hmul : (a - 1) * a < a * a := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have hsq : a * a = a ^ 2 := (sq a).symm
    omega
  exact ⟨isNumericalSemigroup_of_le hle hpair_nsg, lt_of_le_of_lt hF_le hlt⟩

/-- For every `p ∈ Set.Ioo 0 1`, almost every generator set `A` under
`unconstrainedErGeneratorMeasure p` contains `2 * M` and `2 * M + 1` for some `1 ≤ M`. -/
theorem ae_exists_two_mul_consecutive_mem_unconstrainedEr {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∀ᵐ A ∂unconstrainedErGeneratorMeasure p, ∃ M : ℕ, 1 ≤ M ∧ 2 * M ∈ A ∧ 2 * M + 1 ∈ A := by
  filter_upwards [ae_goodPairEvent 1 hp] with A ⟨j, hj1, hj2⟩
  refine ⟨j + 1, Nat.succ_le_succ (Nat.zero_le j), ?_, ?_⟩
  · simpa [ (by omega : 2 * (j + 1) = 1 + 2 * j + 1) ] using hj1
  · simpa [ (by omega : 2 * (j + 1) + 1 = 1 + 2 * j + 2) ] using hj2

/-- For every `p ∈ Set.Ioo 0 1`, almost every submonoid `S` under
`unconstrainedErSemigroupMeasure p` is a numerical semigroup. -/
theorem ae_isNumericalSemigroup_unconstrainedEr {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∀ᵐ S ∂unconstrainedErSemigroupMeasure p, S.IsNumericalSemigroup := by
  rw [unconstrainedErSemigroupMeasure_def,
    ae_map_iff measurable_addSubmonoid_closure.aemeasurable measurableSet_isNumericalSemigroup]
  filter_upwards [ae_goodPairEvent 1 hp] with A hA
  exact (frobeniusNat_closure_lt_sq_firstConsecutivePair le_rfl hA).1

/-- For every `p ∈ Set.Ioo 0 1`, `(frobeniusNat S : ℝ)` is integrable under
`unconstrainedErSemigroupMeasure p`. -/
theorem integrable_frobeniusNat_unconstrainedEr {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    Integrable (fun S : AddSubmonoid ℕ ↦ (frobeniusNat S : ℝ))
      (unconstrainedErSemigroupMeasure p) := by
  let P := unconstrainedErGeneratorMeasure p
  have hK2 := ((integrable_and_integral_firstConsecutivePair_succ_sq 1 hp).1).const_mul (4 : ℝ)
  have hF_meas : Measurable (fun S : AddSubmonoid ℕ ↦ (frobeniusNat S : ℝ)) :=
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp measurable_frobeniusNat
  have hF_P : Integrable (fun A : Set ℕ ↦ (frobeniusNat (AddSubmonoid.closure A) : ℝ)) P := by
    refine hK2.mono' (hF_meas.comp measurable_addSubmonoid_closure).aestronglyMeasurable ?_
    filter_upwards [ae_goodPairEvent 1 hp] with A hA
    have hlt := (frobeniusNat_closure_lt_sq_firstConsecutivePair le_rfl hA).2
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hcast : (frobeniusNat (AddSubmonoid.closure A) : ℝ) ≤
        (((1 - 1) + 2 * (firstConsecutivePair 1 A + 1) : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast hlt.le
    refine hcast.trans_eq ?_
    push_cast
    ring
  rw [unconstrainedErSemigroupMeasure_def]
  exact (integrable_map_measure hF_meas.aestronglyMeasurable
    measurable_addSubmonoid_closure.aemeasurable).mpr hF_P

/-- For every `p ∈ Set.Ioo 0 1`, `(S.numericalGenus : ℝ)` is integrable under
`unconstrainedErSemigroupMeasure p`. -/
theorem integrable_numericalGenus_unconstrainedEr {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    Integrable (fun S : AddSubmonoid ℕ ↦ (S.numericalGenus : ℝ))
      (unconstrainedErSemigroupMeasure p) := by
  have hmeas : Measurable (fun S : AddSubmonoid ℕ ↦ (S.numericalGenus : ℝ)) :=
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp measurable_numericalGenus
  refine (integrable_frobeniusNat_unconstrainedEr hp).mono' hmeas.aestronglyMeasurable ?_
  refine Eventually.of_forall fun S ↦ ?_
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast numericalGenus_le_frobeniusNat S

/-- For every `p ∈ Set.Ioo 0 1`, `(S.embeddingDimension : ℝ)` is integrable under
`unconstrainedErSemigroupMeasure p`. -/
theorem integrable_embeddingDimension_unconstrainedEr {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    Integrable (fun S : AddSubmonoid ℕ ↦ (S.embeddingDimension : ℝ))
      (unconstrainedErSemigroupMeasure p) := by
  have hmeas : Measurable (fun S : AddSubmonoid ℕ ↦ (S.embeddingDimension : ℝ)) :=
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp measurable_embeddingDimension
  have hdom : Integrable (fun S : AddSubmonoid ℕ ↦ 2 * (frobeniusNat S : ℝ) + 1)
      (unconstrainedErSemigroupMeasure p) :=
    ((integrable_frobeniusNat_unconstrainedEr hp).const_mul 2).add (integrable_const 1)
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_isNumericalSemigroup_unconstrainedEr hp] with S hS
  have hsub : S.minimalGenerators ⊆ Set.Icc 1 (2 * frobeniusNat S + 1) :=
    (minimalGenerators_subset_inter_Icc_two_mul_frobeniusNat_add_one S.closure_eq.symm hS).trans
      Set.inter_subset_right
  have hcard : (Set.Icc 1 (2 * frobeniusNat S + 1)).ncard = 2 * frobeniusNat S + 1 := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
    omega
  have hle : S.embeddingDimension ≤ 2 * frobeniusNat S + 1 := by
    rw [AddSubmonoid.embeddingDimension_def, ← hcard]
    exact Set.ncard_le_ncard hsub (Set.finite_Icc _ _)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hle

/-- Unconditional upper bound `E[F(S)] ≤ 4 * (2 - p ^ 2) / p ^ 4` for all `p ∈ Set.Ioo 0 1`. -/
theorem integral_frobeniusNat_unconstrainedEr_le {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∫ S, (frobeniusNat S : ℝ) ∂unconstrainedErSemigroupMeasure p ≤
      4 * (2 - p ^ 2) / p ^ 4 := by
  let P := unconstrainedErGeneratorMeasure p
  have hF_meas : Measurable (fun S : AddSubmonoid ℕ ↦ (frobeniusNat S : ℝ)) :=
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp measurable_frobeniusNat
  obtain ⟨hK_int, hK_eq⟩ := integrable_and_integral_firstConsecutivePair_succ_sq 1 hp
  have hF_int : Integrable (fun A : Set ℕ ↦ (frobeniusNat (AddSubmonoid.closure A) : ℝ)) P :=
    (integrable_map_measure hF_meas.aestronglyMeasurable
      measurable_addSubmonoid_closure.aemeasurable).mp
      (unconstrainedErSemigroupMeasure_def p ▸ integrable_frobeniusNat_unconstrainedEr hp)
  rw [unconstrainedErSemigroupMeasure_def,
    integral_map measurable_addSubmonoid_closure.aemeasurable hF_meas.aestronglyMeasurable]
  calc
    ∫ A, (frobeniusNat (AddSubmonoid.closure A) : ℝ) ∂P
      ≤ ∫ A, 4 * ((firstConsecutivePair 1 A + 1 : ℕ) : ℝ) ^ 2 ∂P := by
        refine integral_mono_ae hF_int (hK_int.const_mul 4) ?_
        filter_upwards [ae_goodPairEvent 1 hp] with A hA
        have hlt := (frobeniusNat_closure_lt_sq_firstConsecutivePair le_rfl hA).2
        have hcast : (frobeniusNat (AddSubmonoid.closure A) : ℝ) ≤
            (((1 - 1) + 2 * (firstConsecutivePair 1 A + 1) : ℕ) : ℝ) ^ 2 := by
          exact_mod_cast hlt.le
        refine hcast.trans_eq ?_
        push_cast
        ring
    _ = 4 * ∫ A, ((firstConsecutivePair 1 A + 1 : ℕ) : ℝ) ^ 2 ∂P := integral_const_mul 4 _
    _ = 4 * (2 - p ^ 2) / p ^ 4 := by
        rw [hK_eq]
        ring

/-! ### 3. Strictly Positive Frobenius Tail Probability -/

/-- Measurability of the Frobenius tail event `{S : AddSubmonoid ℕ | u ≤ (frobeniusNat S : ℝ)}`. -/
theorem measurableSet_frobeniusNat_ge (u : ℝ) :
    MeasurableSet {S : AddSubmonoid ℕ | u ≤ (frobeniusNat S : ℝ)} :=
  measurableSet_Ici.preimage
    ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp measurable_frobeniusNat)

/-- For every `p ∈ Set.Ioo 0 1` and every real threshold `u : ℝ`, the Frobenius tail event
`{S : AddSubmonoid ℕ | u ≤ (frobeniusNat S : ℝ)}` has strictly positive probability under
`unconstrainedErSemigroupMeasure p`. -/
theorem measureReal_frobeniusNat_ge_pos {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (u : ℝ) :
    0 < (unconstrainedErSemigroupMeasure p).real
      {S : AddSubmonoid ℕ | u ≤ (frobeniusNat S : ℝ)} := by
  let m : ℕ := max 1 ⌈u⌉₊
  have hm1 : 1 ≤ m := le_max_left 1 ⌈u⌉₊
  have hu_le : u ≤ (m : ℝ) :=
    (Nat.le_ceil u).trans (Nat.cast_le.mpr (le_max_right 1 ⌈u⌉₊))
  let I : Finset ℕ := {2 * m, 2 * m + 1}
  let J : Finset ℕ := Finset.Icc 1 m
  have hI_card : I.card = 2 := Finset.card_pair (by omega)
  have hJ_card : J.card = m := by rw [Nat.card_Icc]; omega
  have hdisj : Disjoint I J := by
    refine Finset.disjoint_left.mpr fun x hxI hxJ ↦ ?_
    simp only [I, J, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hxI hxJ
    omega
  let C : Set (Set ℕ) := {A : Set ℕ | (∀ i ∈ I, i ∈ A) ∧ (∀ j ∈ J, j ∉ A)}
  have hsub : C ⊆ AddSubmonoid.closure ⁻¹' {S : AddSubmonoid ℕ | u ≤ (frobeniusNat S : ℝ)} := by
    rintro A ⟨hIA, hJA⟩
    have h2m : 2 * m ∈ AddSubmonoid.closure A :=
      AddSubmonoid.subset_closure (hIA (2 * m) (by simp [I]))
    have h2m1 : 2 * m + 1 ∈ AddSubmonoid.closure A :=
      AddSubmonoid.subset_closure (hIA (2 * m + 1) (by simp [I]))
    have hnsg : (AddSubmonoid.closure A).IsNumericalSemigroup :=
      (frobeniusNat_lt_four_mul_sq_of_mem_consecutive hm1 h2m h2m1).1
    have hm_not : m ∉ AddSubmonoid.closure A := by
      rw [mem_closure_iff_mem_closure_inter_Iic]
      intro hm_mem
      have hsub0 : A ∩ Set.Iic m ⊆ ({0} : Set ℕ) := by
        rintro x ⟨hxA, hxm⟩
        rw [Set.mem_Iic] at hxm
        rw [Set.mem_singleton_iff]
        by_contra hx0
        exact hJA x (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hx0, hxm⟩) hxA
      have hbot : AddSubmonoid.closure ({0} : Set ℕ) = ⊥ :=
        le_bot_iff.mp (AddSubmonoid.closure_le.mpr fun x hx ↦ by
          rw [Set.mem_singleton_iff.mp hx]; exact AddSubmonoid.zero_mem ⊥)
      have hm_zero : m ∈ (⊥ : AddSubmonoid ℕ) :=
        hbot ▸ AddSubmonoid.closure_mono hsub0 hm_mem
      rw [AddSubmonoid.mem_bot] at hm_zero
      omega
    have hm_le_F : m ≤ frobeniusNat (AddSubmonoid.closure A) := by
      by_contra hlt
      exact hm_not (mem_of_frobeniusNat_lt hnsg (not_le.mp hlt))
    exact hu_le.trans (Nat.cast_le.mpr hm_le_F)
  rw [unconstrainedErSemigroupMeasure_def, measureReal_def,
    Measure.map_apply measurable_addSubmonoid_closure (measurableSet_frobeniusNat_ge u),
    ← measureReal_def]
  have hC_prob : (unconstrainedErGeneratorMeasure p).real C = p ^ 2 * (1 - p) ^ m := by
    rw [unconstrainedErGeneratorMeasure_real_cylinder
      (fun i hi ↦ by simp [I] at hi; omega)
      (fun j hj ↦ (Finset.mem_Icc.mp hj).1) hdisj ⟨hp.1.le, hp.2.le⟩,
      hI_card, hJ_card]
  have hpos : 0 < p ^ 2 * (1 - p) ^ m := by
    have hp0 : 0 < p := hp.1
    have hp1 : 0 < 1 - p := sub_pos.mpr hp.2
    positivity
  exact lt_of_lt_of_le (hC_prob ▸ hpos) (measureReal_mono hsub)

/-- For every `p ∈ Set.Ioo 0 1` and `u : ℝ`, conditioning `unconstrainedErSemigroupMeasure p` on
`{S : AddSubmonoid ℕ | u ≤ (frobeniusNat S : ℝ)}` yields a genuine probability measure. -/
theorem isProbabilityMeasure_cond_frobeniusNat_ge {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (u : ℝ) :
    IsProbabilityMeasure
      (ProbabilityTheory.cond (unconstrainedErSemigroupMeasure p)
        {S : AddSubmonoid ℕ | u ≤ (frobeniusNat S : ℝ)}) := by
  refine ProbabilityTheory.cond_isProbabilityMeasure fun h0 ↦ ?_
  have hpos := measureReal_frobeniusNat_ge_pos hp u
  simp [measureReal_def, h0] at hpos

/-! ### 4. Arithmetic-Progression Hitting Times and Apéry-Set Prefix Bound -/

private def apSeq (m r j : ℕ) : ℕ := m * (2 + j) + r

private def goodApEvent (m r : ℕ) : Set (Set ℕ) := {A : Set ℕ | ∃ j : ℕ, apSeq m r j ∈ A}

private noncomputable def firstAp (m r : ℕ) (A : Set ℕ) : ℕ := sInf {j : ℕ | apSeq m r j ∈ A}

private lemma two_mul_add_le_apSeq (m r j : ℕ) : 2 * m + r ≤ apSeq m r j := by
  dsimp [apSeq]
  have hmul : m * 2 ≤ m * (2 + j) := Nat.mul_le_mul_left m (Nat.le_add_right 2 j)
  omega

private lemma apSeq_injective {m : ℕ} (hm : 1 ≤ m) (r : ℕ) : Function.Injective (apSeq m r) := by
  intro i j hij
  dsimp only [apSeq] at hij
  have hmul : m * (2 + i) = m * (2 + j) := by omega
  have hadd := Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) hmul
  omega

private lemma measurableSet_goodApEvent (m r : ℕ) : MeasurableSet (goodApEvent m r) :=
  measurableSet_setOfPred.mpr <| Measurable.exists fun j ↦ measurable_set_mem (apSeq m r j)

private lemma firstAp_preimage_zero (m r : ℕ) :
    firstAp m r ⁻¹' {0} = {A : Set ℕ | apSeq m r 0 ∈ A} ∪ (goodApEvent m r)ᶜ := by
  ext A
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq,
    Set.mem_compl_iff, firstAp, goodApEvent]
  constructor
  · intro h0
    by_cases hex : ∃ j : ℕ, apSeq m r j ∈ A
    · exact Or.inl (h0 ▸ Nat.sInf_mem (s := {j : ℕ | apSeq m r j ∈ A}) hex)
    · exact Or.inr hex
  · rintro (h0 | hnot)
    · exact Nat.le_zero.mp (Nat.sInf_le (s := {j : ℕ | apSeq m r j ∈ A}) h0)
    · have hemp : {j : ℕ | apSeq m r j ∈ A} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun j hj ↦ hnot ⟨j, hj⟩
      rw [hemp, Nat.sInf_empty]

private lemma firstAp_preimage_succ (m r k : ℕ) :
    firstAp m r ⁻¹' {k + 1} =
      {A : Set ℕ | apSeq m r (k + 1) ∈ A ∧ ∀ j < k + 1, apSeq m r j ∉ A} := by
  ext A
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, firstAp]
  let S : Set ℕ := {j : ℕ | apSeq m r j ∈ A}
  change sInf S = k + 1 ↔ k + 1 ∈ S ∧ ∀ j < k + 1, j ∉ S
  constructor
  · intro hs
    have hne : S.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty.mp hemp, Nat.sInf_empty] at hs
      omega
    refine ⟨hs ▸ Nat.sInf_mem hne, fun j hj hjS ↦ ?_⟩
    have hle := Nat.sInf_le hjS
    omega
  · rintro ⟨hkS, hmin⟩
    refine le_antisymm (Nat.sInf_le hkS) (le_csInf ⟨k + 1, hkS⟩ fun j hjS ↦ ?_)
    by_contra hlt
    exact hmin j (not_le.mp hlt) hjS

private lemma measurable_firstAp (m r : ℕ) : Measurable (firstAp m r) := by
  refine measurable_to_countable' fun n ↦ ?_
  rcases n with _ | k
  · rw [firstAp_preimage_zero]
    exact (measurable_set_mem _).setOf.union (measurableSet_goodApEvent m r).compl
  · rw [firstAp_preimage_succ]
    exact measurableSet_setOfPred.mpr <| (measurable_set_mem _).and
      (Measurable.forall fun j ↦ measurable_const.imp (measurable_set_notMem _))

private lemma firstAp_inter_Ioi {m r : ℕ} (_hm : 1 ≤ m) (hr : 1 ≤ r) (A : Set ℕ) :
    firstAp m r (A ∩ Set.Ioi (2 * m - 1)) = firstAp m r A := by
  change sInf {j : ℕ | apSeq m r j ∈ A ∩ Set.Ioi (2 * m - 1)} = sInf {j : ℕ | apSeq m r j ∈ A}
  congr 1
  ext j
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ioi]
  have hge := two_mul_add_le_apSeq m r j
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by omega⟩⟩

private lemma ae_goodApEvent {m : ℕ} (hm : 1 ≤ m) (r : ℕ) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∀ᵐ A ∂unconstrainedErGeneratorMeasure p, A ∈ goodApEvent m r := by
  let P := unconstrainedErGeneratorMeasure p
  have hp_Icc : p ∈ Set.Icc 0 1 := ⟨hp.1.le, hp.2.le⟩
  have hinj := apSeq_injective hm r
  have hle_pow (N : ℕ) : P.real (goodApEvent m r)ᶜ ≤ (1 - p) ^ N := by
    let J : Finset ℕ := (Finset.range N).image (apSeq m r)
    have hcard : J.card = N := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hcyl : P.real {A : Set ℕ | (∀ i ∈ (∅ : Finset ℕ), i ∈ A) ∧ (∀ x ∈ J, x ∉ A)} =
        (1 - p) ^ N := by
      rw [unconstrainedErGeneratorMeasure_real_cylinder (by simp)
        (fun x hx ↦ by
          rcases Finset.mem_image.mp hx with ⟨j, -, rfl⟩
          have := two_mul_add_le_apSeq m r j; omega) (by simp) hp_Icc, hcard]
      simp
    rw [← hcyl]
    refine measureReal_mono fun A hA ↦ ⟨by simp, fun x hx hxA ↦ ?_⟩
    rcases Finset.mem_image.mp hx with ⟨j, -, rfl⟩
    exact hA ⟨j, hxA⟩
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hp.2.le) (by linarith [hp.1])
  have hEq0 : P.real (goodApEvent m r)ᶜ = 0 :=
    le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle_pow)) measureReal_nonneg
  exact (mem_ae_iff (s := goodApEvent m r)).mpr ((measureReal_eq_zero_iff (μ := P)).mp hEq0)

private lemma measureReal_firstAp_eq {m : ℕ} (hm : 1 ≤ m) (r k : ℕ) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) :
    (unconstrainedErGeneratorMeasure p).real (firstAp m r ⁻¹' {k}) = p * (1 - p) ^ k := by
  let P := unconstrainedErGeneratorMeasure p
  have hp_Icc : p ∈ Set.Icc 0 1 := ⟨hp.1.le, hp.2.le⟩
  have hinj := apSeq_injective hm r
  rcases k with _ | k
  · have h0 : firstAp m r ⁻¹' {0} =ᵐ[P] {A : Set ℕ | apSeq m r 0 ∈ A} := by
      filter_upwards [ae_goodApEvent hm r hp] with A hA
      change A ∈ firstAp m r ⁻¹' {0} ↔ A ∈ {A : Set ℕ | apSeq m r 0 ∈ A}
      rw [firstAp_preimage_zero]
      simp [hA]
    have hge1 : 1 ≤ apSeq m r 0 := by have := two_mul_add_le_apSeq m r 0; omega
    rw [measureReal_congr h0, unconstrainedErGeneratorMeasure_real_mem hge1 hp_Icc, pow_zero,
      mul_one]
  · let I : Finset ℕ := {apSeq m r (k + 1)}
    let J : Finset ℕ := (Finset.range (k + 1)).image (apSeq m r)
    have hJ_card : J.card = k + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hdisj : Disjoint I J := by
      refine Finset.disjoint_singleton_left.mpr fun hmem ↦ ?_
      rcases Finset.mem_image.mp hmem with ⟨j, hj, heq⟩
      have hjk := hinj heq.symm
      rw [Finset.mem_range] at hj
      omega
    have hEq : firstAp m r ⁻¹' {k + 1} =
        {A : Set ℕ | (∀ i ∈ I, i ∈ A) ∧ (∀ x ∈ J, x ∉ A)} := by
      ext A
      rw [firstAp_preimage_succ]
      simp only [Set.mem_ofPred_eq, I, J, Finset.mem_singleton, forall_eq, Finset.mem_image,
        Finset.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    rw [hEq, unconstrainedErGeneratorMeasure_real_cylinder
      (fun i hi ↦ by
        rw [Finset.mem_singleton.mp hi]
        have := two_mul_add_le_apSeq m r (k + 1); omega)
      (fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨j, -, rfl⟩
        have := two_mul_add_le_apSeq m r j; omega)
      hdisj hp_Icc, Finset.card_singleton, pow_one, hJ_card]

private lemma integrable_and_integral_firstAp_sq {m : ℕ} (hm : 1 ≤ m) (r : ℕ) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) :
    Integrable (fun A : Set ℕ ↦ ((firstAp m r A : ℕ) : ℝ) ^ 2)
        (unconstrainedErGeneratorMeasure p) ∧
      ∫ A, ((firstAp m r A : ℕ) : ℝ) ^ 2 ∂unconstrainedErGeneratorMeasure p =
        (1 - p) * (2 - p) / p ^ 2 := by
  have hr_norm : ‖1 - p‖ < 1 := by
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hp.2.le)]
    linarith [hp.1]
  have hsum : Summable (fun k : ℕ ↦
      (unconstrainedErGeneratorMeasure p).real (firstAp m r ⁻¹' {k}) * ‖(k : ℝ) ^ 2‖) := by
    have hs := (summable_pow_mul_geometric_of_norm_lt_one 2 hr_norm).mul_left p
    refine hs.congr fun k ↦ ?_
    rw [measureReal_firstAp_eq hm r k hp, Real.norm_of_nonneg (sq_nonneg _)]
    ring
  obtain ⟨hint, heq⟩ := integrable_and_integral_comp_nat (measurable_firstAp m r) hsum
  refine ⟨hint, ?_⟩
  rw [heq]
  simpa [measureReal_firstAp_eq hm r _ hp] using tsum_geom_sq hp

private lemma frobeniusNat_le_of_mem_and_goodAp {m : ℕ} (hm : 2 ≤ m) {A : Set ℕ}
    (hnsg : (AddSubmonoid.closure A).IsNumericalSemigroup)
    (hm_mem : m ∈ AddSubmonoid.closure A)
    (hgood : ∀ r ∈ Finset.Icc 1 (m - 1), A ∈ goodApEvent m r) :
    frobeniusNat (AddSubmonoid.closure A) ≤
      2 * m - 1 + m * (Finset.Icc 1 (m - 1)).sup (fun r ↦ firstAp m r A) := by
  let Jmax : ℕ := (Finset.Icc 1 (m - 1)).sup (fun r ↦ firstAp m r A)
  have hm_pos : 0 < m := by omega
  have hsup_le : sSup ((AddSubmonoid.closure A).aperySet m) ≤ 2 * m + m * Jmax + (m - 1) := by
    refine csSup_le ⟨0, AddSubmonoid.zero_mem_aperySet (AddSubmonoid.closure A) hm_pos⟩
      fun w hw ↦ ?_
    by_cases hmod0 : w % m = 0
    · have hw0 : w ≤ 0 :=
        ((AddSubmonoid.mem_aperySet_iff_isLeast hm_mem hm_pos).mp hw).2
          ⟨(AddSubmonoid.closure A).zero_mem, by change 0 % m = w % m; rw [Nat.zero_mod, hmod0]⟩
      omega
    · let r := w % m
      have hr_lt : r < m := Nat.mod_lt w hm_pos
      have hr_Icc : r ∈ Finset.Icc 1 (m - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      let j := firstAp m r A
      have hj_mem : apSeq m r j ∈ A :=
        Nat.sInf_mem (s := {t : ℕ | apSeq m r t ∈ A}) (hgood r hr_Icc)
      have hx_mem : apSeq m r j ∈ AddSubmonoid.closure A := AddSubmonoid.subset_closure hj_mem
      have hx_mod : apSeq m r j ≡ w [MOD m] := by
        change (m * (2 + j) + r) % m = w % m
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
      have hw_le : w ≤ m * (2 + j) + r :=
        ((AddSubmonoid.mem_aperySet_iff_isLeast hm_mem hm_pos).mp hw).2 ⟨hx_mem, hx_mod⟩
      have hj_le : j ≤ Jmax := Finset.le_sup (f := fun t ↦ firstAp m t A) hr_Icc
      have hmul_le : m * (2 + j) ≤ 2 * m + m * Jmax := by
        calc
          m * (2 + j) ≤ m * (2 + Jmax) := Nat.mul_le_mul_left m (by omega)
          _ = 2 * m + m * Jmax := by ring
      omega
  rw [frobeniusNat_eq_sSup_aperySet_sub hnsg hm_mem hm_pos]
  change sSup ((AddSubmonoid.closure A).aperySet m) - m ≤ 2 * m - 1 + m * Jmax
  omega

private lemma mem_closure_of_ge_of_Icc_subset {S : AddSubmonoid ℕ} {m : ℕ} (hm : 1 ≤ m)
    (hmS : m ∈ S) (hIcc : ∀ x ∈ Finset.Icc m (2 * m - 1), x ∈ S) {n : ℕ} (hn : m ≤ n) :
    n ∈ S := by
  have hm_pos : 0 < m := by omega
  have hr_lt : n % m < m := Nat.mod_lt n hm_pos
  have hq_ge1 : 1 ≤ n / m := (Nat.le_div_iff_mul_le hm_pos).mpr (by omega)
  have hbase : m + n % m ∈ S := hIcc (m + n % m) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hmult : (n / m - 1) * m ∈ S := by simpa using S.nsmul_mem hmS (n / m - 1)
  have hsum : (m + n % m) + (n / m - 1) * m = n := by
    have hdiv := Nat.div_add_mod n m
    have hmul : (n / m - 1) * m + m = m * (n / m) := by
      calc
        (n / m - 1) * m + m = (n / m - 1 + 1) * m := by ring
        _ = (n / m) * m := by rw [Nat.sub_add_cancel hq_ge1]
        _ = m * (n / m) := Nat.mul_comm _ _
    omega
  exact hsum ▸ S.add_mem hbase hmult

private lemma mem_closure_inter_Iic_of_le {A : Set ℕ} {x N : ℕ} (hx : x ≤ N) :
    x ∈ AddSubmonoid.closure A ↔ x ∈ AddSubmonoid.closure (A ∩ Set.Iic N) := by
  have hinter : (A ∩ Set.Iic N) ∩ Set.Iic x = A ∩ Set.Iic x := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Iic]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hx⟩, h.2⟩⟩
  rw [mem_closure_iff_mem_closure_inter_Iic A x,
    mem_closure_iff_mem_closure_inter_Iic (A ∩ Set.Iic N) x, hinter]

/-! ### 5. Conditional Frobenius Tail Bound and Counterexamples to Literal Equality -/

private lemma setIntegral_E1_bound {p u : ℝ} (hp : p ∈ Set.Ioo 0 1) (hu_pos : 0 < u) :
    let P := unconstrainedErGeneratorMeasure p
    let m := ⌈u⌉₊
    let E₁ := {A : Set ℕ | u ≤ (frobeniusNat (AddSubmonoid.closure A) : ℝ) ∧
      m ∉ AddSubmonoid.closure A}
    ∃ c₁ < 8 / p ^ 4 + 4 * u / p ^ 2 + u ^ 2,
      ∫ A in E₁, (frobeniusNat (AddSubmonoid.closure A) : ℝ) ∂P ≤ P.real E₁ * c₁ := by
  intro P m E₁
  have hp0 : 0 < p := hp.1
  have hm1 : 1 ≤ m := Nat.ceil_pos.mpr hu_pos
  have hu_le_m : u ≤ (m : ℝ) := Nat.le_ceil u
  have hm1_lt_u : ((m - 1 : ℕ) : ℝ) < u :=
    not_le.mp fun hle ↦ by have := Nat.ceil_le.mpr hle; omega
  let B₁ : Set (Set ℕ) := {C : Set ℕ | m ∉ AddSubmonoid.closure C}
  have hB₁_meas : MeasurableSet B₁ :=
    ((measurable_mem_addSubmonoid m).comp measurable_addSubmonoid_closure).not.setOf
  let E₁' : Set (Set ℕ) := (fun A : Set ℕ ↦ A ∩ Set.Iic m) ⁻¹' B₁
  have hE₁_ae : (E₁ : Set (Set ℕ)) =ᵐ[P] E₁' := by
    have hnsg_ae : ∀ᵐ A ∂P, (AddSubmonoid.closure A).IsNumericalSemigroup := by
      filter_upwards [ae_goodPairEvent 1 hp] with A hA
      exact (frobeniusNat_closure_lt_sq_firstConsecutivePair le_rfl hA).1
    filter_upwards [hnsg_ae] with A hnsg
    simp only [E₁, E₁', B₁, Set.mem_preimage, Set.mem_ofPred_eq,
      ← mem_closure_iff_mem_closure_inter_Iic]
    refine ⟨fun h ↦ h.2, fun hm_not ↦ ⟨?_, hm_not⟩⟩
    have hm_le : m ≤ frobeniusNat (AddSubmonoid.closure A) := by
      by_contra hlt
      exact hm_not (mem_of_frobeniusNat_lt hnsg (not_le.mp hlt))
    exact hu_le_m.trans (Nat.cast_le.mpr hm_le)
  let g : Set ℕ → ℝ := fun C ↦ (u + 2 * ((firstConsecutivePair m C + 1 : ℕ) : ℝ)) ^ 2
  have hg_meas : Measurable g :=
    (Measurable.of_discrete (f := fun k : ℕ ↦ (u + 2 * ((k + 1 : ℕ) : ℝ)) ^ 2)).comp
      (measurable_firstConsecutivePair m)
  obtain ⟨hK1_int, hK1_eq⟩ := integrable_and_integral_firstConsecutivePair_succ m hp
  obtain ⟨hK2_int, hK2_eq⟩ := integrable_and_integral_firstConsecutivePair_succ_sq m hp
  have hg_eq : (fun A : Set ℕ ↦ g (A ∩ Set.Ioi m)) =
      fun A : Set ℕ ↦ u ^ 2 + 4 * u * ((firstConsecutivePair m A + 1 : ℕ) : ℝ) +
        4 * ((firstConsecutivePair m A + 1 : ℕ) : ℝ) ^ 2 := by
    ext A
    dsimp only [g]
    rw [firstConsecutivePair_inter_Ioi m A]
    ring
  have hu2_4u_int : Integrable
      (fun A : Set ℕ ↦ u ^ 2 + 4 * u * ((firstConsecutivePair m A + 1 : ℕ) : ℝ)) P :=
    (integrable_const (u ^ 2)).add (hK1_int.const_mul (4 * u))
  have hg_int : Integrable (fun A : Set ℕ ↦ g (A ∩ Set.Ioi m)) P := by
    rw [hg_eq]
    exact hu2_4u_int.add (hK2_int.const_mul 4)
  have hF_meas : Measurable (fun S : AddSubmonoid ℕ ↦ (frobeniusNat S : ℝ)) :=
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp measurable_frobeniusNat
  have hF_int : Integrable (fun A : Set ℕ ↦ (frobeniusNat (AddSubmonoid.closure A) : ℝ)) P :=
    (integrable_map_measure hF_meas.aestronglyMeasurable
      measurable_addSubmonoid_closure.aemeasurable).mp
      (unconstrainedErSemigroupMeasure_def p ▸ integrable_frobeniusNat_unconstrainedEr hp)
  let c₁ : ℝ := u ^ 2 + 4 * u * (1 / p ^ 2) + 4 * ((2 - p ^ 2) / p ^ 4)
  have hc₁_lt : c₁ < 8 / p ^ 4 + 4 * u / p ^ 2 + u ^ 2 := by
    have hdiff : (8 / p ^ 4 + 4 * u / p ^ 2 + u ^ 2) - c₁ = 4 * p ^ 2 / p ^ 4 := by
      dsimp [c₁]
      field_simp [hp0.ne']
      ring
    have hpos : 0 < 4 * p ^ 2 / p ^ 4 := by positivity
    linarith
  refine ⟨c₁, hc₁_lt, ?_⟩
  rw [setIntegral_congr_set hE₁_ae, ← measureReal_congr hE₁_ae.symm]
  have hae_le : ∀ᵐ A ∂P.restrict E₁',
      (frobeniusNat (AddSubmonoid.closure A) : ℝ) ≤ g (A ∩ Set.Ioi m) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [ae_goodPairEvent m hp] with A hA
    have hlt := (frobeniusNat_closure_lt_sq_firstConsecutivePair hm1 hA).2
    have hcast : (frobeniusNat (AddSubmonoid.closure A) : ℝ) ≤
        (((m - 1) + 2 * (firstConsecutivePair m A + 1) : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast hlt.le
    refine hcast.trans ?_
    dsimp only [g]
    rw [firstConsecutivePair_inter_Ioi m A]
    have hnn1 : 0 ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hnn2 : 0 ≤ ((firstConsecutivePair m A + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hbase : (((m - 1) + 2 * (firstConsecutivePair m A + 1) : ℕ) : ℝ) ≤
        u + 2 * ((firstConsecutivePair m A + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      linarith
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hbase 2
  have hmono := setIntegral_mono_ae_restrict hF_int.integrableOn hg_int.integrableOn hae_le
  refine hmono.trans ?_
  rw [setIntegral_eq_measureReal_mul_integral_of_split m p hB₁_meas hg_meas,
    measureReal_congr hE₁_ae.symm]
  have hint_eq : ∫ A, g (A ∩ Set.Ioi m) ∂P = c₁ := by
    rw [hg_eq, integral_add hu2_4u_int (hK2_int.const_mul 4),
      integral_add (integrable_const (u ^ 2)) (hK1_int.const_mul (4 * u)),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
    change u ^ 2 + 4 * u * (∫ A, ((firstConsecutivePair m A + 1 : ℕ) : ℝ) ∂P) +
      4 * (∫ A, ((firstConsecutivePair m A + 1 : ℕ) : ℝ) ^ 2 ∂P) = c₁
    rw [hK1_eq, hK2_eq]
  rw [hint_eq]

private lemma setIntegral_E2_bound {p u : ℝ} (hp : p ∈ Set.Ioo 0 1) (hu_pos : 0 < u) :
    let P := unconstrainedErGeneratorMeasure p
    let m := ⌈u⌉₊
    let E₂ := {A : Set ℕ | u ≤ (frobeniusNat (AddSubmonoid.closure A) : ℝ) ∧
      m ∈ AddSubmonoid.closure A}
    ∃ c₂ < 8 / p ^ 4 + 4 * u / p ^ 2 + u ^ 2,
      ∫ A in E₂, (frobeniusNat (AddSubmonoid.closure A) : ℝ) ∂P ≤ P.real E₂ * c₂ := by
  intro P m E₂
  have hp0 : 0 < p := hp.1
  have hm1 : 1 ≤ m := Nat.ceil_pos.mpr hu_pos
  have hu_le_m : u ≤ (m : ℝ) := Nat.le_ceil u
  have hm1_lt_u : ((m - 1 : ℕ) : ℝ) < u :=
    not_le.mp fun hle ↦ by have := Nat.ceil_le.mpr hle; omega
  rcases eq_or_lt_of_le hm1 with hm_eq1 | hm_gt1
  · have hemp : E₂ = ∅ := by
      ext A
      simp only [E₂, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro huF hmA
      rw [← hm_eq1] at hmA
      have htop : AddSubmonoid.closure A = ⊤ := top_unique fun n _ ↦ by
        simpa using (AddSubmonoid.closure A).nsmul_mem hmA n
      rw [htop, frobeniusNat_top, Nat.cast_zero] at huF
      linarith
    refine ⟨0, by positivity, ?_⟩
    simp [hemp]
  · have hm2 : 2 ≤ m := hm_gt1
    let N := 2 * m - 1
    let B₂ : Set (Set ℕ) :=
      {C : Set ℕ | m ∈ AddSubmonoid.closure C ∧
        ¬ ∀ x ∈ Finset.Icc m N, x ∈ AddSubmonoid.closure C}
    have hB₂_meas : MeasurableSet B₂ := by
      refine (((measurable_mem_addSubmonoid m).comp measurable_addSubmonoid_closure).and ?_).setOf
      exact (Measurable.forall fun x ↦ measurable_const.imp
        ((measurable_mem_addSubmonoid x).comp measurable_addSubmonoid_closure)).not
    let E₂' : Set (Set ℕ) := (fun A : Set ℕ ↦ A ∩ Set.Iic N) ⁻¹' B₂
    have hE₂_ae : (E₂ : Set (Set ℕ)) =ᵐ[P] E₂' := by
      have hnsg_ae : ∀ᵐ A ∂P, (AddSubmonoid.closure A).IsNumericalSemigroup := by
        filter_upwards [ae_goodPairEvent 1 hp] with A hA
        exact (frobeniusNat_closure_lt_sq_firstConsecutivePair le_rfl hA).1
      filter_upwards [hnsg_ae] with A hnsg
      simp only [E₂, E₂', B₂, Set.mem_preimage, Set.mem_ofPred_eq]
      have hm_iff : m ∈ AddSubmonoid.closure A ↔
          m ∈ AddSubmonoid.closure (A ∩ Set.Iic N) := mem_closure_inter_Iic_of_le (by omega)
      have hIcc_iff : (∀ x ∈ Finset.Icc m N, x ∈ AddSubmonoid.closure A) ↔
          (∀ x ∈ Finset.Icc m N, x ∈ AddSubmonoid.closure (A ∩ Set.Iic N)) :=
        forall₂_congr fun x hx ↦ mem_closure_inter_Iic_of_le (Finset.mem_Icc.mp hx).2
      rw [← hm_iff, ← hIcc_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨huF, hmA⟩
        refine ⟨hmA, fun hIcc ↦ ?_⟩
        have hF_le : frobeniusNat (AddSubmonoid.closure A) ≤ m - 1 := by
          rw [frobeniusNat_def]
          rcases (AddSubmonoid.closure A).numericalGaps.eq_empty_or_nonempty with hemp | hne
          · rw [hemp, csSup_empty]; exact Nat.zero_le _
          · refine csSup_le hne fun g hg ↦ ?_
            by_contra hgt
            exact ((AddSubmonoid.mem_numericalGaps _).mp hg)
              (mem_closure_of_ge_of_Icc_subset hm1 hmA hIcc (by omega))
        have hcast : (frobeniusNat (AddSubmonoid.closure A) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
          exact_mod_cast hF_le
        linarith
      · rintro ⟨hmA, hnot⟩
        push Not at hnot
        rcases hnot with ⟨x, hxIcc, hx_not⟩
        have hx_le_F : x ≤ frobeniusNat (AddSubmonoid.closure A) := by
          by_contra hlt
          exact hx_not (mem_of_frobeniusNat_lt hnsg (not_le.mp hlt))
        have hm_le_x : m ≤ x := (Finset.mem_Icc.mp hxIcc).1
        exact ⟨hu_le_m.trans (Nat.cast_le.mpr (hm_le_x.trans hx_le_F)), hmA⟩
    let a : ℝ := ((m - 1 : ℕ) : ℝ)
    have ha_pos : 0 < a := by
      dsimp [a]
      exact_mod_cast (by omega : 0 < m - 1)
    let R : Finset ℕ := Finset.Icc 1 (m - 1)
    have hR_nonempty : R.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    have hR_card : (R.card : ℝ) = a := by
      have hcard_nat : R.card = m - 1 := by dsimp [R]; rw [Nat.card_Icc]; omega
      exact congrArg Nat.cast hcard_nat
    let g : Set ℕ → ℝ := fun C ↦
      ((2 * m - 1 : ℕ) : ℝ) +
        (m : ℝ) * (a / 2 + (∑ r ∈ R, ((firstAp m r C : ℕ) : ℝ) ^ 2) / (2 * a))
    have hsum_meas : Measurable (fun C : Set ℕ ↦ ∑ r ∈ R, ((firstAp m r C : ℕ) : ℝ) ^ 2) := by
      classical
      refine R.measurable_sum fun r _ ↦ ?_
      exact (Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ) ^ 2)).comp (measurable_firstAp m r)
    have hg_meas : Measurable g := by
      dsimp only [g]
      fun_prop
    have hg_inter : (fun A : Set ℕ ↦ g (A ∩ Set.Ioi N)) = g := by
      ext A
      dsimp only [g, N]
      congr 4
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [firstAp_inter_Ioi hm1 (Finset.mem_Icc.mp hr).1 A]
    have hsum_int : Integrable (fun A : Set ℕ ↦ ∑ r ∈ R, ((firstAp m r A : ℕ) : ℝ) ^ 2) P :=
      integrable_finsetSum R fun r _ ↦ (integrable_and_integral_firstAp_sq hm1 r hp).1
    have hinner_int : Integrable
        (fun A : Set ℕ ↦ a / 2 + (∑ r ∈ R, ((firstAp m r A : ℕ) : ℝ) ^ 2) / (2 * a)) P :=
      (integrable_const (a / 2)).add (hsum_int.div_const (2 * a))
    have hg_int : Integrable g P :=
      (integrable_const ((2 * m - 1 : ℕ) : ℝ)).add (hinner_int.const_mul (m : ℝ))
    have hF_meas : Measurable (fun S : AddSubmonoid ℕ ↦ (frobeniusNat S : ℝ)) :=
      (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp measurable_frobeniusNat
    have hF_int : Integrable (fun A : Set ℕ ↦ (frobeniusNat (AddSubmonoid.closure A) : ℝ)) P :=
      (integrable_map_measure hF_meas.aestronglyMeasurable
        measurable_addSubmonoid_closure.aemeasurable).mp
        (unconstrainedErSemigroupMeasure_def p ▸ integrable_frobeniusNat_unconstrainedEr hp)
    let c₂ : ℝ := ∫ A, g A ∂P
    have hc₂_le : c₂ ≤ ((2 * m - 1 : ℕ) : ℝ) + (m : ℝ) * (a / 2) + (m : ℝ) / p ^ 2 := by
      have hsum_eq : ∫ A, (∑ r ∈ R, ((firstAp m r A : ℕ) : ℝ) ^ 2) ∂P =
          a * ((1 - p) * (2 - p) / p ^ 2) := by
        rw [integral_finsetSum R fun r _ ↦ (integrable_and_integral_firstAp_sq hm1 r hp).1]
        have hconst : ∀ r ∈ R, ∫ A, ((firstAp m r A : ℕ) : ℝ) ^ 2 ∂P =
            (1 - p) * (2 - p) / p ^ 2 :=
          fun r _ ↦ (integrable_and_integral_firstAp_sq hm1 r hp).2
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hR_card]
      have hc₂_eval : c₂ = ((2 * m - 1 : ℕ) : ℝ) +
          (m : ℝ) * (a / 2 + (a * ((1 - p) * (2 - p) / p ^ 2)) / (2 * a)) := by
        change ∫ A, ((2 * m - 1 : ℕ) : ℝ) +
            (m : ℝ) * (a / 2 + (∑ r ∈ R, ((firstAp m r A : ℕ) : ℝ) ^ 2) / (2 * a)) ∂P = _
        rw [integral_add (integrable_const _) (hinner_int.const_mul (m : ℝ)),
          integral_const, probReal_univ, one_smul, integral_const_mul,
          integral_add (integrable_const (a / 2)) (hsum_int.div_const (2 * a)),
          integral_const, probReal_univ, one_smul, integral_div, hsum_eq]
      rw [hc₂_eval]
      have hfrac : (a * ((1 - p) * (2 - p) / p ^ 2)) / (2 * a) ≤ 1 / p ^ 2 := by
        have hnum : (1 - p) * (2 - p) ≤ 2 := by nlinarith [hp.1, hp.2]
        have h1 : (a * ((1 - p) * (2 - p) / p ^ 2)) / (2 * a) =
            ((1 - p) * (2 - p)) / (2 * p ^ 2) := by
          field_simp [ha_pos.ne', hp0.ne']
        have h2 : (1 : ℝ) / p ^ 2 = 2 / (2 * p ^ 2) := by field_simp [hp0.ne']
        rw [h1, h2]
        exact div_le_div_of_nonneg_right hnum (by positivity)
      have hm_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
      have hmul_le := mul_le_mul_of_nonneg_left hfrac hm_nn
      have hdist : (m : ℝ) * (a / 2 + (a * ((1 - p) * (2 - p) / p ^ 2)) / (2 * a)) =
          (m : ℝ) * (a / 2) + (m : ℝ) * ((a * ((1 - p) * (2 - p) / p ^ 2)) / (2 * a)) :=
        mul_add _ _ _
      have hm_div : (m : ℝ) * (1 / p ^ 2) = (m : ℝ) / p ^ 2 := mul_one_div (m : ℝ) (p ^ 2)
      linarith
    have hc₂_lt : c₂ < 8 / p ^ 4 + 4 * u / p ^ 2 + u ^ 2 := by
      have ha_ge1 : 1 ≤ a := by
        dsimp [a]
        exact_mod_cast (by omega : 1 ≤ m - 1)
      have hm_eq_a : (m : ℝ) = a + 1 := by
        dsimp [a]
        rw [Nat.cast_sub hm1]
        ring
      have h2m_eq : ((2 * m - 1 : ℕ) : ℝ) = 2 * a + 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * m), Nat.cast_mul, hm_eq_a]
        push_cast
        ring
      have hma_lt : (m : ℝ) * (a / 2) < u ^ 2 := by
        have hle_a2 : (m : ℝ) * (a / 2) ≤ a ^ 2 := by rw [hm_eq_a]; nlinarith
        have ha2_lt : a ^ 2 < u ^ 2 := by nlinarith
        linarith
      have hm_lt_2u : (m : ℝ) < 2 * u := by rw [hm_eq_a]; linarith
      have hmp2_lt : (m : ℝ) / p ^ 2 < 2 * u / p ^ 2 :=
        (div_lt_div_iff_of_pos_right (by positivity : 0 < p ^ 2)).mpr hm_lt_2u
      have hp2_lt1 : p ^ 2 < 1 := by nlinarith [hp.1, hp.2]
      have h2u_lt : 2 * u < 2 * u / p ^ 2 := by
        rw [lt_div_iff₀ (by positivity : 0 < p ^ 2)]
        nlinarith
      have hp4_lt1 : p ^ 4 < 1 := by
        have : p ^ 4 = (p ^ 2) ^ 2 := by ring
        rw [this]
        nlinarith [sq_nonneg (p ^ 2)]
      have h1_lt_8p4 : 1 < 8 / p ^ 4 := by
        rw [lt_div_iff₀ (by positivity : 0 < p ^ 4)]
        linarith
      have h4u_eq : 2 * u / p ^ 2 + 2 * u / p ^ 2 = 4 * u / p ^ 2 := by ring
      linarith [hc₂_le, h2m_eq]
    refine ⟨c₂, hc₂_lt, ?_⟩
    rw [setIntegral_congr_set hE₂_ae, ← measureReal_congr hE₂_ae.symm]
    have hgood_all : ∀ᵐ A ∂P, ∀ r ∈ R, A ∈ goodApEvent m r :=
      (ae_ball_iff R.countable_toSet).mpr fun r _ ↦ ae_goodApEvent hm1 r hp
    have hnsg_ae : ∀ᵐ A ∂P, (AddSubmonoid.closure A).IsNumericalSemigroup := by
      filter_upwards [ae_goodPairEvent 1 hp] with A hA
      exact (frobeniusNat_closure_lt_sq_firstConsecutivePair le_rfl hA).1
    have hae_le : ∀ᵐ A ∂P.restrict E₂',
        (frobeniusNat (AddSubmonoid.closure A) : ℝ) ≤ g (A ∩ Set.Ioi N) := by
      rw [ae_restrict_iff' (hB₂_meas.preimage (by fun_prop))]
      filter_upwards [hnsg_ae, hgood_all] with A hnsg hgood hAE₂'
      have hmA : m ∈ AddSubmonoid.closure A :=
        (mem_closure_inter_Iic_of_le (N := N) (by omega)).mpr hAE₂'.1
      have hF_nat := frobeniusNat_le_of_mem_and_goodAp hm2 hnsg hmA hgood
      have hF_real : (frobeniusNat (AddSubmonoid.closure A) : ℝ) ≤
          ((2 * m - 1 : ℕ) : ℝ) + (m : ℝ) * ((R.sup fun r ↦ firstAp m r A : ℕ) : ℝ) := by
        exact_mod_cast hF_nat
      obtain ⟨r₀, hr₀R, hsup_eq⟩ := Finset.exists_mem_eq_sup R hR_nonempty (fun r ↦ firstAp m r A)
      let x : ℝ := ((R.sup fun r ↦ firstAp m r A : ℕ) : ℝ)
      have hx_le_am : x ≤ a / 2 + x ^ 2 / (2 * a) := by
        have hident : (2 * a) * (a / 2 + x ^ 2 / (2 * a)) - (2 * a) * x = (x - a) ^ 2 := by
          field_simp [ha_pos.ne']
          ring
        have hmul_le : (2 * a) * x ≤ (2 * a) * (a / 2 + x ^ 2 / (2 * a)) := by
          linarith [sq_nonneg (x - a)]
        exact le_of_mul_le_mul_left hmul_le (by positivity : 0 < 2 * a)
      have hx2_le_sum : x ^ 2 ≤ ∑ r ∈ R, ((firstAp m r A : ℕ) : ℝ) ^ 2 := by
        have hx_eq : x ^ 2 = ((firstAp m r₀ A : ℕ) : ℝ) ^ 2 := by dsimp [x]; rw [hsup_eq]
        rw [hx_eq]
        exact Finset.single_le_sum (f := fun r ↦ ((firstAp m r A : ℕ) : ℝ) ^ 2)
          (fun r _ ↦ sq_nonneg _) hr₀R
      have hstep : x ≤ a / 2 + (∑ r ∈ R, ((firstAp m r A : ℕ) : ℝ) ^ 2) / (2 * a) := by
        have hdiv : x ^ 2 / (2 * a) ≤ (∑ r ∈ R, ((firstAp m r A : ℕ) : ℝ) ^ 2) / (2 * a) :=
          div_le_div_of_nonneg_right hx2_le_sum (c := 2 * a) (by positivity)
        linarith
      rw [congrFun hg_inter A]
      have hm_mul : (m : ℝ) * x ≤
          (m : ℝ) * (a / 2 + (∑ r ∈ R, ((firstAp m r A : ℕ) : ℝ) ^ 2) / (2 * a)) :=
        mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg m)
      dsimp only [g]
      linarith
    have hg_int' : Integrable (fun A : Set ℕ ↦ g (A ∩ Set.Ioi N)) P := hg_inter.symm ▸ hg_int
    have hmono := setIntegral_mono_ae_restrict hF_int.integrableOn hg_int'.integrableOn hae_le
    refine hmono.trans_eq ?_
    rw [setIntegral_eq_measureReal_mul_integral_of_split N p hB₂_meas hg_meas, hg_inter]

/-- Strict set-integral upper bound on `{S | u ≤ (frobeniusNat S : ℝ)}` for all `p ∈ Set.Ioo 0 1`
and `0 ≤ u`. -/
theorem setIntegral_frobeniusNat_ge_lt {p u : ℝ} (hp : p ∈ Set.Ioo 0 1) (hu : 0 ≤ u) :
    ∫ S in {S : AddSubmonoid ℕ | u ≤ (frobeniusNat S : ℝ)}, (frobeniusNat S : ℝ)
        ∂unconstrainedErSemigroupMeasure p <
      (unconstrainedErSemigroupMeasure p).real {S : AddSubmonoid ℕ | u ≤ (frobeniusNat S : ℝ)} *
        (8 / p ^ 4 + 4 * u / p ^ 2 + u ^ 2) := by
  have hp0 : 0 < p := hp.1
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have hT_univ : {S : AddSubmonoid ℕ | (0 : ℝ) ≤ (frobeniusNat S : ℝ)} = Set.univ := by
      ext S
      simp [Nat.cast_nonneg]
    rw [hT_univ, Measure.restrict_univ, probReal_univ, one_mul]
    have hle := integral_frobeniusNat_unconstrainedEr_le hp
    have hlt : 4 * (2 - p ^ 2) / p ^ 4 < 8 / p ^ 4 + 4 * 0 / p ^ 2 + 0 ^ 2 := by
      have hdiff : (8 / p ^ 4 + 4 * 0 / p ^ 2 + 0 ^ 2) - 4 * (2 - p ^ 2) / p ^ 4 =
          4 * p ^ 2 / p ^ 4 := by
        field_simp [hp0.ne']
        ring
      have hpos : 0 < 4 * p ^ 2 / p ^ 4 := by positivity
      linarith
    exact lt_of_le_of_lt hle hlt
  · let T : Set (AddSubmonoid ℕ) := {S : AddSubmonoid ℕ | u ≤ (frobeniusNat S : ℝ)}
    have hT_meas : MeasurableSet T := measurableSet_frobeniusNat_ge u
    have hF_meas : Measurable (fun S : AddSubmonoid ℕ ↦ (frobeniusNat S : ℝ)) :=
      (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp measurable_frobeniusNat
    let P := unconstrainedErGeneratorMeasure p
    let m := ⌈u⌉₊
    let E : Set (Set ℕ) := AddSubmonoid.closure ⁻¹' T
    let E₁ : Set (Set ℕ) := {A : Set ℕ | u ≤ (frobeniusNat (AddSubmonoid.closure A) : ℝ) ∧
      m ∉ AddSubmonoid.closure A}
    let E₂ : Set (Set ℕ) := {A : Set ℕ | u ≤ (frobeniusNat (AddSubmonoid.closure A) : ℝ) ∧
      m ∈ AddSubmonoid.closure A}
    have hE_meas : MeasurableSet E := hT_meas.preimage measurable_addSubmonoid_closure
    have hm_meas : MeasurableSet {A : Set ℕ | m ∈ AddSubmonoid.closure A} :=
      ((measurable_mem_addSubmonoid m).comp measurable_addSubmonoid_closure).setOf
    have hE₂_meas : MeasurableSet E₂ := hE_meas.inter hm_meas
    have hdisj : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
    have hunion : AddSubmonoid.closure ⁻¹' T = E₁ ∪ E₂ := by
      ext A
      simp only [T, E₁, E₂, Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ (em (m ∈ AddSubmonoid.closure A)).elim (fun hmA ↦ Or.inr ⟨h, hmA⟩)
        (fun hmA ↦ Or.inl ⟨h, hmA⟩), fun h ↦ h.elim And.left And.left⟩
    have hF_int : Integrable (fun A : Set ℕ ↦ (frobeniusNat (AddSubmonoid.closure A) : ℝ)) P :=
      (integrable_map_measure hF_meas.aestronglyMeasurable
        measurable_addSubmonoid_closure.aemeasurable).mp
        (unconstrainedErSemigroupMeasure_def p ▸ integrable_frobeniusNat_unconstrainedEr hp)
    obtain ⟨c₁, hc₁_lt, hI₁⟩ := setIntegral_E1_bound hp hu_pos
    obtain ⟨c₂, hc₂_lt, hI₂⟩ := setIntegral_E2_bound hp hu_pos
    have hprob_pos : 0 < (unconstrainedErSemigroupMeasure p).real T :=
      measureReal_frobeniusNat_ge_pos hp u
    have hprob_eq : (unconstrainedErSemigroupMeasure p).real T = P.real E₁ + P.real E₂ := by
      rw [unconstrainedErSemigroupMeasure_def, measureReal_def,
        Measure.map_apply measurable_addSubmonoid_closure hT_meas, ← measureReal_def,
        hunion, measureReal_union hdisj hE₂_meas]
    have hw_pos : 0 < P.real E₁ + P.real E₂ := hprob_eq ▸ hprob_pos
    have hw₁_nn : 0 ≤ P.real E₁ := measureReal_nonneg
    have hw₂_nn : 0 ≤ P.real E₂ := measureReal_nonneg
    let B : ℝ := 8 / p ^ 4 + 4 * u / p ^ 2 + u ^ 2
    have hlin_lt : P.real E₁ * c₁ + P.real E₂ * c₂ < (P.real E₁ + P.real E₂) * B := by
      rcases eq_or_lt_of_le hw₁_nn with hw₁0 | hw₁_pos
      · have hw₂_pos : 0 < P.real E₂ := by linarith
        rw [← hw₁0, zero_mul, zero_add, zero_add]
        exact mul_lt_mul_of_pos_left hc₂_lt hw₂_pos
      · have h1 : P.real E₁ * c₁ < P.real E₁ * B := mul_lt_mul_of_pos_left hc₁_lt hw₁_pos
        have h2 : P.real E₂ * c₂ ≤ P.real E₂ * B := mul_le_mul_of_nonneg_left hc₂_lt.le hw₂_nn
        linarith
    have hmap_int : ∫ S in T, (frobeniusNat S : ℝ) ∂unconstrainedErSemigroupMeasure p =
        (∫ A in E₁, (frobeniusNat (AddSubmonoid.closure A) : ℝ) ∂P) +
          (∫ A in E₂, (frobeniusNat (AddSubmonoid.closure A) : ℝ) ∂P) := by
      rw [unconstrainedErSemigroupMeasure_def,
        setIntegral_map hT_meas
          (unconstrainedErSemigroupMeasure_def p ▸
            (integrable_frobeniusNat_unconstrainedEr hp).aestronglyMeasurable)
          measurable_addSubmonoid_closure.aemeasurable,
        hunion, setIntegral_union hdisj hE₂_meas hF_int.integrableOn hF_int.integrableOn]
    change ∫ S in T, (frobeniusNat S : ℝ) ∂unconstrainedErSemigroupMeasure p <
      (unconstrainedErSemigroupMeasure p).real T * B
    rw [hmap_int, hprob_eq]
    exact lt_of_le_of_lt (add_le_add hI₁ hI₂) hlin_lt

/-- Set-integral upper bound on `{S | u ≤ (frobeniusNat S : ℝ)}` for all `p ∈ Set.Ioo 0 1` and
`0 ≤ u`. -/
theorem setIntegral_frobeniusNat_ge_le {p u : ℝ} (hp : p ∈ Set.Ioo 0 1) (hu : 0 ≤ u) :
    ∫ S in {S : AddSubmonoid ℕ | u ≤ (frobeniusNat S : ℝ)}, (frobeniusNat S : ℝ)
        ∂unconstrainedErSemigroupMeasure p ≤
      (unconstrainedErSemigroupMeasure p).real {S : AddSubmonoid ℕ | u ≤ (frobeniusNat S : ℝ)} *
        (8 / p ^ 4 + 4 * u / p ^ 2 + u ^ 2) :=
  (setIntegral_frobeniusNat_ge_lt hp hu).le

/-- Strict conditional tail expectation inequality
`E[F(S) | F(S) ≥ u] < 8 / p ^ 4 + 4 * u / p ^ 2 + u ^ 2` for all `p ∈ Set.Ioo 0 1` and `0 ≤ u`. -/
theorem integral_cond_frobeniusNat_ge_lt {p u : ℝ} (hp : p ∈ Set.Ioo 0 1) (hu : 0 ≤ u) :
    ∫ S, (frobeniusNat S : ℝ) ∂(ProbabilityTheory.cond (unconstrainedErSemigroupMeasure p)
        {S : AddSubmonoid ℕ | u ≤ (frobeniusNat S : ℝ)}) <
      8 / p ^ 4 + 4 * u / p ^ 2 + u ^ 2 := by
  let μ := unconstrainedErSemigroupMeasure p
  let T : Set (AddSubmonoid ℕ) := {S : AddSubmonoid ℕ | u ≤ (frobeniusNat S : ℝ)}
  have hpos : 0 < μ.real T := measureReal_frobeniusNat_ge_pos hp u
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
    smul_eq_mul, inv_mul_eq_div, div_lt_iff₀ hpos, mul_comm]
  exact setIntegral_frobeniusNat_ge_lt hp hu

/-- Upper bound on the conditional Frobenius expectation
`E[F(S) | F(S) ≥ u] ≤ 8 / p ^ 4 + 4 * u / p ^ 2 + u ^ 2` for all `p ∈ Set.Ioo 0 1` and `0 ≤ u`. -/
theorem integral_cond_frobeniusNat_ge_le {p u : ℝ} (hp : p ∈ Set.Ioo 0 1) (hu : 0 ≤ u) :
    ∫ S, (frobeniusNat S : ℝ) ∂(ProbabilityTheory.cond (unconstrainedErSemigroupMeasure p)
        {S : AddSubmonoid ℕ | u ≤ (frobeniusNat S : ℝ)}) ≤
      8 / p ^ 4 + 4 * u / p ^ 2 + u ^ 2 :=
  (integral_cond_frobeniusNat_ge_lt hp hu).le

/-- Concrete refutation of literal equality `=` in the conditional Frobenius tail formula on
`unconstrainedErSemigroupMeasure (1 / 2)` at `u = 0`. -/
theorem counterexample_lem_unlikelycase_eq :
    ∫ S, (frobeniusNat S : ℝ) ∂(ProbabilityTheory.cond
        (unconstrainedErSemigroupMeasure (1 / 2))
        {S : AddSubmonoid ℕ | (0 : ℝ) ≤ (frobeniusNat S : ℝ)}) <
      8 / (1 / 2 : ℝ) ^ 4 + 4 * 0 / (1 / 2 : ℝ) ^ 2 + 0 ^ 2 :=
  integral_cond_frobeniusNat_ge_lt (by norm_num) (le_refl 0)

/-- Concrete positive-threshold refutation of literal equality `=` in the conditional Frobenius
tail formula on `unconstrainedErSemigroupMeasure (1 / 2)` at `u = 1`. -/
theorem counterexample_lem_unlikelycase_pos_u :
    ∫ S, (frobeniusNat S : ℝ) ∂(ProbabilityTheory.cond
        (unconstrainedErSemigroupMeasure (1 / 2))
        {S : AddSubmonoid ℕ | (1 : ℝ) ≤ (frobeniusNat S : ℝ)}) <
      8 / (1 / 2 : ℝ) ^ 4 + 4 * 1 / (1 / 2 : ℝ) ^ 2 + 1 ^ 2 :=
  integral_cond_frobeniusNat_ge_lt (by norm_num) zero_le_one

end Papers.arxiv_2411_13767
