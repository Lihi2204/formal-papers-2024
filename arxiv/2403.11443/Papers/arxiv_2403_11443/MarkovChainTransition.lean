module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipayan Banerjee, Alan Erera, Alejandro
   Toriello, "On Linear Threshold Policies for Continuous-Time Dynamic Yield Management",
   arXiv:2403.11443, https://arxiv.org/abs/2403.11443. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11443.MarkovChain
public import TauCeti.Probability.Distributions.Gamma.PDF
public import TauCeti.Probability.MarkovChain.Period

import Mathlib.Data.List.Sort
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Poisson.SmallRate
import TauCeti.Probability.MarkovChain.Reachability
import TauCeti.Probability.PointProcess.Poisson.OccurrenceTime

/-!
# Exact Transition Probabilities, Irreducibility, and Aperiodicity of the Inventory Chain

This module establishes the exact one-step transition probabilities `q_{i, j}` (including Equation
`\eqref{qij_above_to_below}` and Appendix A.1), irreducibility, and aperiodicity for the
discrete-time Markov chain `relChainKernel lam₁ lam₂` on `ℤ` in Banerjee, Erera, and Toriello
(`arXiv:2403.11443`, Section 2.2.1 and Appendix A.1):

- **Exact one-step transition probabilities**:
  - `relChainKernel_apply_singleton_nonneg_pos` (`i ≥ 0`, `j ≥ 1`: Poisson(`λ₁ + λ₂`) for
    `j ≤ i + 1` and `0` otherwise, repairing the `i = 0, j = 1` case in `_main.tex` line 272).
  - `relChainKernel_apply_singleton_of_neg` (`i ≤ -1`: Poisson(`λ₁`) for `j ≤ i + 1` and `0`
    otherwise).
  - `relChainKernel_apply_singleton_nonneg_nonpos` (`i ≥ 0`, `j ≤ 0`: Equation
    `\eqref{qij_above_to_below}` via dyadic Riemann-sum approximation of the Erlang-Poisson
    integral).
  - `relChainKernel_apply_singleton_eq_zero_of_lt` (`i + 1 < j`: all transitions upward by more
    than `1` vanish).
- **Irreducibility and aperiodicity**: `isIrreducible_relChainKernel` and
  `isAperiodic_relChainKernel` for all `0 < lam₁` and `0 < lam₂`.

## Main declarations

- `Papers.«arxiv-2403.11443».relChainKernel_apply_singleton_nonneg_pos`,
  `Papers.«arxiv-2403.11443».relChainKernel_apply_singleton_of_neg`,
  `Papers.«arxiv-2403.11443».relChainKernel_apply_singleton_nonneg_nonpos`,
  `Papers.«arxiv-2403.11443».relChainKernel_apply_singleton_eq_zero_of_lt`.
- `Papers.«arxiv-2403.11443».isIrreducible_relChainKernel`,
  `Papers.«arxiv-2403.11443».isAperiodic_relChainKernel`.

## Source correspondence

- `_main.tex`:
  - Section 2.2.1 (`\label{sec:MC_model}`): `relChainKernel_apply_singleton_nonneg_pos`,
    `relChainKernel_apply_singleton_of_neg`, `relChainKernel_apply_singleton_eq_zero_of_lt`,
    `isIrreducible_relChainKernel`, `isAperiodic_relChainKernel`.
  - Equation `\eqref{qij_above_to_below}` & Appendix A.1 (`\label{proof:qij}`):
    `relChainKernel_apply_singleton_nonneg_nonpos`.

## Formalization notes

See `Papers/arxiv-2403.11443/Errata.lean` for the formal counterexample and repair of the omitted
`(0, 1)` case in `_main.tex` line 272.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2403_11443

/-! ### 1. Exact One-Step Transition Probabilities -/

private theorem isLocallyFiniteMeasure_add (μ₁ μ₂ : Measure ℝ≥0)
    [IsLocallyFiniteMeasure μ₁] [IsLocallyFiniteMeasure μ₂] :
    IsLocallyFiniteMeasure (μ₁ + μ₂) := by
  refine ⟨fun x ↦ ⟨Set.Iic (x + 1), Iic_mem_nhds (lt_add_one x), ?_⟩⟩
  simp only [FunLike.coe_add, Pi.add_apply]
  exact ENNReal.add_lt_top.mpr ⟨measure_Iic_lt_top, measure_Iic_lt_top⟩

private theorem isIntegerValued_add {μ₁ μ₂ : Measure ℝ≥0}
    (hint₁ : μ₁.IsIntegerValued) (hint₂ : μ₂.IsIntegerValued) :
    (μ₁ + μ₂).IsIntegerValued := by
  rw [Measure.isIntegerValued_def]; intro A hA hfin
  simp only [FunLike.coe_add, Pi.add_apply] at hfin ⊢
  obtain ⟨n₁, hn₁⟩ := hint₁.exists_eq_natCast hA (lt_of_le_of_lt le_self_add hfin)
  obtain ⟨n₂, hn₂⟩ := hint₂.exists_eq_natCast hA (lt_of_le_of_lt le_add_self hfin)
  exact ⟨n₁ + n₂, by rw [hn₁, hn₂, Nat.cast_add]⟩

private theorem add_singleton_le_one {μ₁ μ₂ : Measure ℝ≥0}
    (hs₁ : ∀ x, μ₁ {x} ≤ 1) (hs₂ : ∀ x, μ₂ {x} ≤ 1)
    (hdisj : ∀ x, μ₁ {x} = 0 ∨ μ₂ {x} = 0) (x : ℝ≥0) :
    (μ₁ + μ₂) {x} ≤ 1 := by
  simp only [FunLike.coe_add, Pi.add_apply]
  rcases hdisj x with h | h
  · rw [h, zero_add]; exact hs₂ x
  · rw [h, add_zero]; exact hs₁ x

private theorem length_arrivalEvents' (μ₁ μ₂ : Measure ℝ≥0) (T : ℝ≥0) :
    (arrivalEvents μ₁ μ₂ T).length = arrivalCount μ₁ T + arrivalCount μ₂ T := by
  rw [arrivalEvents_def, (List.mergeSort_perm _ _).length_eq, List.length_append,
    offlineEvents_def, onlineEvents_def, List.length_map, List.length_map,
    List.length_range, List.length_range]

private theorem length_filter_offline_arrivalEvents (μ₁ μ₂ : Measure ℝ≥0) (T : ℝ≥0) :
    ((arrivalEvents μ₁ μ₂ T).filter (fun ev ↦ ev.2)).length = arrivalCount μ₁ T := by
  have hperm := (List.mergeSort_perm (offlineEvents μ₁ T ++ onlineEvents μ₂ T)
    (fun a b ↦ decide (a.1 ≤ b.1))).filter (fun ev ↦ ev.2)
  rw [arrivalEvents_def, hperm.length_eq, List.filter_append]
  have hf1 : (offlineEvents μ₁ T).filter (fun ev ↦ ev.2) = offlineEvents μ₁ T := by
    rw [List.filter_eq_self]; rintro ev hev
    rw [offlineEvents_def, List.mem_map] at hev; rcases hev with ⟨_, _, rfl⟩; rfl
  have hf2 : (onlineEvents μ₂ T).filter (fun ev ↦ ev.2) = [] := by
    rw [List.filter_eq_nil_iff]; rintro ev hev
    rw [onlineEvents_def, List.mem_map] at hev; rcases hev with ⟨_, _, rfl⟩; simp
  rw [hf1, hf2, List.append_nil, offlineEvents_def, List.length_map, List.length_range]

private theorem measure_Iio_occurrenceTime_le {μ : Measure ℝ≥0}
    [IsLocallyFiniteMeasure μ] (hint : μ.IsIntegerValued)
    (k : ℕ) {t : ℝ≥0} (ht : (t : ℝ≥0∞) = μ.occurrenceTime k) :
    μ (Set.Iio t) ≤ k := by
  by_cases ht0 : t = 0
  · subst ht0; simp
  · have htpos : 0 < t := pos_iff_ne_zero.mpr ht0
    let seq : ℕ → ℝ≥0 := fun n ↦ t * (1 - 1 / ((n : ℝ≥0) + 2))
    have hsub (n : ℕ) : (1 : ℝ≥0) / ((n : ℝ≥0) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ n + 2)
    have hseq_lt (n : ℕ) : seq n < t := by
      have hlt1 : (1 - 1 / ((n : ℝ≥0) + 2) : ℝ≥0) < 1 := by
        rw [← NNReal.coe_lt_coe, NNReal.coe_sub (hsub n)]; push_cast
        linarith [div_pos zero_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      simpa [seq] using mul_lt_of_lt_one_right htpos hlt1
    have hseq_mono : Monotone seq := by
      intro m n hmn; refine mul_le_mul_of_nonneg_left ?_ t.coe_nonneg
      rw [← NNReal.coe_le_coe, NNReal.coe_sub (hsub m), NNReal.coe_sub (hsub n)]; push_cast
      linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 2)
        (by gcongr : (m : ℝ) + 2 ≤ (n : ℝ) + 2)]
    have hunion : Set.Iio t = ⋃ n : ℕ, Set.Iic (seq n) := by
      ext x; simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
      refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ lt_of_le_of_lt hn (hseq_lt n)⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt
        (div_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hx)) (NNReal.coe_pos.mpr htpos))
      refine ⟨n + 1, ?_⟩
      change (x : ℝ) ≤ (t : ℝ) * ((1 - 1 / (((n + 1 : ℕ) : ℝ≥0) + 2) : ℝ≥0) : ℝ)
      rw [NNReal.coe_sub (hsub (n + 1))]; push_cast
      have hn' : (1 : ℝ) / (((n : ℝ) + 1) + 2) < ((t : ℝ) - x) / t :=
        lt_trans (one_div_lt_one_div_of_lt (by positivity) (by linarith)) hn
      rw [lt_div_iff₀ (NNReal.coe_pos.mpr htpos)] at hn'; linarith
    have hmono : Monotone (fun n : ℕ ↦ Set.Iic (seq n)) :=
      fun _ _ hmn ↦ Set.Iic_subset_Iic.mpr (hseq_mono hmn)
    rw [hunion, hmono.measure_iUnion]; refine iSup_le fun n ↦ ?_
    have hlt_occ : (seq n : ℝ≥0∞) < μ.occurrenceTime k := ht ▸ (by exact_mod_cast hseq_lt n)
    have hlt_meas : μ (Set.Iic (seq n)) < k + 1 := by
      by_contra! hge; exact hlt_occ.not_ge (μ.occurrenceTime_le_of_le hge)
    obtain ⟨m, hm⟩ := hint.exists_eq_natCast measurableSet_Iic measure_Iic_lt_top
    rw [hm] at hlt_meas ⊢; have hm_lt : m < k + 1 := by exact_mod_cast hlt_meas
    exact_mod_cast (by omega : m ≤ k)

private theorem measure_Iic_occurrenceTime_eq {μ : Measure ℝ≥0}
    [IsLocallyFiniteMeasure μ] (hint : μ.IsIntegerValued)
    (hsimple : ∀ x, μ {x} ≤ 1) {k : ℕ} {t : ℝ≥0} (ht : (t : ℝ≥0∞) = μ.occurrenceTime k) :
    μ (Set.Iic t) = k + 1 ∧ μ {t} = 1 := by
  have hIic_ge : (k + 1 : ℝ≥0∞) ≤ μ (Set.Iic t) := by rw [← μ.occurrenceTime_le_iff k t, ht]
  have hIio : μ (Set.Iio t) ≤ k := measure_Iio_occurrenceTime_le hint k ht
  have hsplit : μ (Set.Iic t) = μ (Set.Iio t) + μ {t} := by
    rw [← Set.Iio_union_right, measure_union (by simp) (measurableSet_singleton t)]
  refine ⟨le_antisymm (hsplit ▸ add_le_add hIio (hsimple t)) hIic_ge, le_antisymm (hsimple t) ?_⟩
  by_contra! hlt
  obtain ⟨m, hm⟩ := hint.exists_eq_natCast (measurableSet_singleton t)
    (lt_of_le_of_lt (hsimple t) (by simp))
  rw [hm] at hlt hsplit; have hm_lt : m < 1 := by exact_mod_cast hlt
  have hm0 : m = 0 := by omega
  subst hm0; rw [Nat.cast_zero, add_zero] at hsplit
  have hcontr : (k + 1 : ℝ≥0∞) ≤ k := hIic_ge.trans (hsplit ▸ hIio)
  have : k + 1 ≤ k := by exact_mod_cast hcontr
  omega

private theorem foldl_relStep_of_nonneg {i : ℤ} (hi : 0 ≤ i) (events : List (ℝ≥0 × Bool)) :
    (events.length ≤ i.toNat + 1 →
      events.foldl (fun d ev ↦ relStep d ev.2) i = i - (events.length : ℤ)) ∧
    (i.toNat + 1 ≤ events.length →
      events.foldl (fun d ev ↦ relStep d ev.2) i ≤ -1) := by
  induction events using List.reverseRecOn with
  | nil =>
    simp only [List.length_nil, zero_le, Nat.cast_zero, sub_zero, forall_const]
    exact ⟨rfl, fun h ↦ by omega⟩
  | append_singleton xs ev ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton]
    rcases ih with ⟨ih1, ih2⟩
    refine ⟨fun hlen ↦ ?_, fun hlen ↦ ?_⟩
    · have ihxs := ih1 (by omega)
      have hd0 : 0 ≤ xs.foldl (fun d x ↦ relStep d x.2) i := by omega
      rw [ihxs] at hd0 ⊢; rw [relStep_def, ite_eq_left (Or.inr hd0)]; omega
    · rcases lt_or_ge xs.length (i.toNat + 1) with hlt | hge
      · have ihxs := ih1 (by omega)
        have hd0 : 0 ≤ xs.foldl (fun d x ↦ relStep d x.2) i := by omega
        rw [ihxs] at hd0 ⊢; rw [relStep_def, ite_eq_left (Or.inr hd0)]; omega
      · have ihxs := ih2 hge; rcases ev with ⟨_, b⟩
        cases b
        · rw [relStep_false_of_neg (by omega)]; exact ihxs
        · rw [relStep_true]; omega

private theorem foldl_relStep_of_neg {i : ℤ} (hi : i ≤ -1) (events : List (ℝ≥0 × Bool)) :
    events.foldl (fun d ev ↦ relStep d ev.2) i =
      i - ((events.filter (fun ev ↦ ev.2)).length : ℤ) := by
  induction events using List.reverseRecOn with
  | nil => simp
  | append_singleton xs ev ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.filter_append,
      List.length_append, ih]
    set cur := i - ((xs.filter (fun x ↦ x.2)).length : ℤ)
    have hcur : cur ≤ -1 := by omega
    rcases ev with ⟨u, b⟩
    cases b
    · simp [relStep_false_of_neg (by omega : cur < 0)]; rfl
    · simp; omega

private theorem measureReal_map_singleton_of_ae_eq {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω}
    {f g : Ω → α} (hg : Measurable g) (hfg : f =ᵐ[P] g) (y : α) :
    (P.map f).real {y} = P.real {ω | f ω = y} := by
  rw [Measure.map_congr hfg, measureReal_def, Measure.map_apply hg (measurableSet_singleton y),
    ← measureReal_def]
  exact measureReal_congr (hfg.mono fun ω hω ↦ by simp [hω])

private theorem measureReal_and_eq_ite {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℕ} {r : ℝ≥0} (hf : HasLaw f (poissonMeasure r) P) (p : Prop) [Decidable p]
    (k : ℕ) :
    P.real {ω | p ∧ f ω = k} = if p then (poissonMeasure r).real {k} else 0 := by
  split_ifs with hp
  · simp only [hp, true_and]
    exact hf.measureReal_eq (p := fun x : ℕ ↦ x = k) (measurableSet_singleton k)
  · simp [hp]

private theorem measurable_add_measure :
    Measurable (fun p : Measure ℝ≥0 × Measure ℝ≥0 ↦ p.1 + p.2) :=
  Measure.measurable_measure.mpr fun _ hA ↦
    ((Measure.measurable_coe hA).comp measurable_fst).add
      ((Measure.measurable_coe hA).comp measurable_snd)

private theorem isPoissonRandomMeasure_add_canonicalTwoClass (lam₁ lam₂ : ℝ≥0) :
    IsPoissonRandomMeasure (canonicalTwoClassMeasure lam₁ lam₂)
      (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ ω.1 + ω.2)
      (((lam₁ + lam₂ : ℝ≥0) : ℝ≥0∞) • nnvolume) := by
  let P := canonicalTwoClassMeasure lam₁ lam₂
  have hM₁ := isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂
  have hM₂ := isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂
  have hind := indepFun_canonicalTwoClass lam₁ lam₂
  have hindFin : iIndepFun (fun b : Fin 2 ↦ ![Prod.fst, Prod.snd] b) P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S s hs
    have h12 := indepFun_iff_measure_inter_preimage_eq_mul.mp hind
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · have hS : S = Finset.univ := by ext i; fin_cases i <;> simp [h0, h1]
      subst hS; simp only [Finset.mem_univ, iInter_true, Fin.prod_univ_two]
      have hinter : (⋂ i : Fin 2, ![Prod.fst, Prod.snd] i ⁻¹' s i) =
          Prod.fst ⁻¹' s 0 ∩ Prod.snd ⁻¹' s 1 := by ext ⟨x, y⟩; simp [Fin.forall_fin_two]
      rw [hinter]; exact h12 (s 0) (s 1) (hs 0 (Finset.mem_univ 0)) (hs 1 (Finset.mem_univ 1))
    · have hS : S = {0} := by ext i; fin_cases i <;> simp [h0, h1]
      subst hS; simp
    · have hS : S = {1} := by ext i; fin_cases i <;> simp [h0, h1]
      subst hS; simp
    · have hS : S = ∅ := by ext i; fin_cases i <;> simp [h0, h1]
      subst hS; simp
  have hs := isPoissonRandomMeasure_finsetSum (s := Finset.univ)
    (N := fun b : Fin 2 ↦ ![Prod.fst, Prod.snd] b)
    (Λ := fun b : Fin 2 ↦ ((![lam₁, lam₂] b : ℝ≥0) : ℝ≥0∞) • nnvolume)
    (fun b _ ↦ by fin_cases b <;> simpa using ‹_›) (hindFin.precomp Subtype.val_injective)
  have hsumN : (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
      ∑ b ∈ (Finset.univ : Finset (Fin 2)), ![Prod.fst, Prod.snd] b ω) =
      fun ω ↦ ω.1 + ω.2 := by ext ω; simp [Fin.sum_univ_two]
  have hsumL : (∑ b ∈ (Finset.univ : Finset (Fin 2)),
      ((![lam₁, lam₂] b : ℝ≥0) : ℝ≥0∞) • nnvolume) =
      (((lam₁ + lam₂ : ℝ≥0) : ℝ≥0∞) • nnvolume) := by
    simp [Fin.sum_univ_two, add_smul, ENNReal.coe_add]
  rwa [hsumN, hsumL] at hs

/-- Exact one-step transition probability from `i ≥ 0` to `j ≥ 1`:
`(relChainKernel lam₁ lam₂ i).real {j}` equals
`(poissonMeasure (lam₁ + lam₂)).real {(i - j + 1).toNat}` when `j ≤ i + 1` and `0` otherwise. -/
theorem relChainKernel_apply_singleton_nonneg_pos (lam₁ lam₂ : ℝ≥0) {i j : ℤ}
    (hi : 0 ≤ i) (hj : 1 ≤ j) :
    (relChainKernel lam₁ lam₂ i).real {j} =
      if j ≤ i + 1 then (poissonMeasure (lam₁ + lam₂)).real {(i - j + 1).toNat} else 0 := by
  let P := canonicalTwoClassMeasure lam₁ lam₂
  have hM₁ := isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂
  have hM₂ := isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂
  have hind := indepFun_canonicalTwoClass lam₁ lam₂
  have hae_cfg := ae_isSimpleDisjointConfig hM₁ hM₂ hind
  rw [relChainKernel_apply,
    measureReal_map_singleton_of_ae_eq (measurable_unitRelApprox i)
      (hae_cfg.mono fun ω hcfg ↦ (unitRelApprox_eq_of_isSimpleDisjointConfig i hcfg).symm) j]
  have hsum_law : HasLaw (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ arrivalCount (ω.1 + ω.2) 1)
      (poissonMeasure (lam₁ + lam₂)) P := by
    simpa using hasLaw_arrivalCount (isPoissonRandomMeasure_add_canonicalTwoClass lam₁ lam₂) 1
  have hcnt_ae : (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
      arrivalCount (ω.1 + ω.2) 1) =ᵐ[P]
      fun ω ↦ arrivalCount ω.1 1 + arrivalCount ω.2 1 := by
    filter_upwards [hae_cfg] with ω hcfg
    rcases hcfg with ⟨hlf₁, hlf₂, hint₁, hint₂, _, _, _, _, _⟩
    have hlf_sum := isLocallyFiniteMeasure_add ω.1 ω.2
    have hcast : (arrivalCount (ω.1 + ω.2) 1 : ℝ≥0∞) =
        ((arrivalCount ω.1 1 + arrivalCount ω.2 1 : ℕ) : ℝ≥0∞) := by
      rw [Nat.cast_add, natCast_arrivalCount_eq hint₁ 1, natCast_arrivalCount_eq hint₂ 1,
        natCast_arrivalCount_eq (isIntegerValued_add hint₁ hint₂) 1]; rfl
    exact_mod_cast hcast
  have hN_law : HasLaw (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
      arrivalCount ω.1 1 + arrivalCount ω.2 1) (poissonMeasure (lam₁ + lam₂)) P :=
    hsum_law.congr hcnt_ae.symm
  have hevent_ae : {ω : Measure ℝ≥0 × Measure ℝ≥0 |
      unitRelStep i (arrivalEvents ω.1 ω.2 1) = j} =ᵐ[P]
      {ω : Measure ℝ≥0 × Measure ℝ≥0 |
        j ≤ i + 1 ∧ arrivalCount ω.1 1 + arrivalCount ω.2 1 = (i - j + 1).toNat} := by
    filter_upwards with ω; rw [unitRelStep_def]
    set N := (arrivalEvents ω.1 ω.2 1).length
    have hN_eq : N = arrivalCount ω.1 1 + arrivalCount ω.2 1 := length_arrivalEvents' ω.1 ω.2 1
    rw [← hN_eq]; rcases foldl_relStep_of_nonneg hi (arrivalEvents ω.1 ω.2 1) with ⟨h1, h2⟩
    rcases le_or_gt N (i.toNat + 1) with hle | hgt
    · rw [h1 hle]; omega
    · have hfold_neg := h2 (by omega : i.toNat + 1 ≤ N)
      exact iff_of_false (by omega) (by omega)
  rw [measureReal_congr hevent_ae]
  exact measureReal_and_eq_ite hN_law (j ≤ i + 1) (i - j + 1).toNat

/-- Exact one-step transition probability from `i ≤ -1` to any `j : ℤ`:
`(relChainKernel lam₁ lam₂ i).real {j}` equals `(poissonMeasure lam₁).real {(i - j + 1).toNat}` when
`j ≤ i + 1` and `0` otherwise. -/
theorem relChainKernel_apply_singleton_of_neg (lam₁ lam₂ : ℝ≥0) {i : ℤ}
    (hi : i ≤ -1) (j : ℤ) :
    (relChainKernel lam₁ lam₂ i).real {j} =
      if j ≤ i + 1 then (poissonMeasure lam₁).real {(i - j + 1).toNat} else 0 := by
  let P := canonicalTwoClassMeasure lam₁ lam₂
  have hM₁ := isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂
  have hM₂ := isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂
  have hind := indepFun_canonicalTwoClass lam₁ lam₂
  have hae_cfg := ae_isSimpleDisjointConfig hM₁ hM₂ hind
  rw [relChainKernel_apply,
    measureReal_map_singleton_of_ae_eq (measurable_unitRelApprox i)
      (hae_cfg.mono fun ω hcfg ↦ (unitRelApprox_eq_of_isSimpleDisjointConfig i hcfg).symm) j]
  have hN₁_law : HasLaw (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ arrivalCount ω.1 1)
      (poissonMeasure lam₁) P := by simpa using hasLaw_arrivalCount hM₁ 1
  have hevent : {ω : Measure ℝ≥0 × Measure ℝ≥0 |
      unitRelStep i (arrivalEvents ω.1 ω.2 1) = j} =
      {ω : Measure ℝ≥0 × Measure ℝ≥0 |
        j ≤ i + 1 ∧ arrivalCount ω.1 1 = (i - j + 1).toNat} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    rw [unitRelStep_def, foldl_relStep_of_neg hi, length_filter_offline_arrivalEvents]; omega
  rw [hevent]; exact measureReal_and_eq_ite hN₁_law (j ≤ i + 1) (i - j + 1).toNat

/-- All one-step transitions upward by more than `1` (`i + 1 < j`) have zero probability. -/
theorem relChainKernel_apply_singleton_eq_zero_of_lt (lam₁ lam₂ : ℝ≥0) {i j : ℤ}
    (hij : i + 1 < j) :
    (relChainKernel lam₁ lam₂ i).real {j} = 0 := by
  rcases le_or_gt 0 i with hi | hi
  · rw [relChainKernel_apply_singleton_nonneg_pos lam₁ lam₂ hi (by omega),
      ite_eq_right (not_le.mpr hij)]
  · rw [relChainKernel_apply_singleton_of_neg lam₁ lam₂ (by omega) j,
      ite_eq_right (not_le.mpr hij)]

/-! #### Dyadic Riemann-Sum Derivation of `\eqref{qij_above_to_below}` -/

private theorem unitRelStep_nonneg_eq_nonpos_iff {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) (m k : ℕ)
    (hlt : (μ₁ + μ₂).occurrenceTime m < ∞) :
    unitRelStep (m : ℤ) (arrivalEvents μ₁ μ₂ 1) = -(k : ℤ) ↔
      ((μ₁ + μ₂).occurrenceTime m).toNNReal ≤ 1 ∧
        ⌊(μ₁ (Set.Ioc ((μ₁ + μ₂).occurrenceTime m).toNNReal 1)).toNNReal⌋₊ = k := by
  rcases hcfg with ⟨hlf₁, hlf₂, hint₁, hint₂, h0₁, h0₂, hs₁, hs₂, hdisj⟩
  have hcfg' : IsSimpleDisjointConfig μ₁ μ₂ :=
    ⟨hlf₁, hlf₂, hint₁, hint₂, h0₁, h0₂, hs₁, hs₂, hdisj⟩
  let M := μ₁ + μ₂; have hlfM := isLocallyFiniteMeasure_add μ₁ μ₂
  have hintM := isIntegerValued_add hint₁ hint₂
  have h0M : M {0} = 0 := by simp [M, h0₁, h0₂]
  have hsM := add_singleton_le_one hs₁ hs₂ hdisj
  have hcnt_sum (t : ℝ≥0) : arrivalCount μ₁ t + arrivalCount μ₂ t = arrivalCount M t := by
    have hcast : ((arrivalCount μ₁ t + arrivalCount μ₂ t : ℕ) : ℝ≥0∞) =
        (arrivalCount M t : ℝ≥0∞) := by
      rw [Nat.cast_add, natCast_arrivalCount_eq hint₁ t, natCast_arrivalCount_eq hint₂ t,
        natCast_arrivalCount_eq hintM t]; rfl
    exact_mod_cast hcast
  set t₀ : ℝ≥0 := (M.occurrenceTime m).toNNReal
  have ht₀ : (t₀ : ℝ≥0∞) = M.occurrenceTime m := ENNReal.coe_toNNReal hlt.ne
  rw [unitRelStep_def]
  rcases le_or_gt t₀ 1 with ht₀1 | ht₀1
  · have hsplit := arrivalEvents_split hcfg' ht₀1
    have hlen_pref : (arrivalEvents μ₁ μ₂ t₀).length = m + 1 := by
      rw [length_arrivalEvents', hcnt_sum t₀]
      have hnat := natCast_arrivalCount_eq_Iic hintM h0M t₀
      rw [(measure_Iic_occurrenceTime_eq hintM hsM ht₀).1] at hnat; exact_mod_cast hnat
    have hfold_pref : (arrivalEvents μ₁ μ₂ t₀).foldl (fun d ev ↦ relStep d ev.2) (m : ℤ) = -1 := by
      have h1 := (foldl_relStep_of_nonneg (Nat.cast_nonneg m) (arrivalEvents μ₁ μ₂ t₀)).1
        (by simp [hlen_pref])
      rw [hlen_pref] at h1; omega
    rw [hsplit, List.foldl_append, hfold_pref, List.foldl_map]
    have hfold_suf :
        (arrivalEvents (shiftMeasure μ₁ t₀) (shiftMeasure μ₂ t₀) (1 - t₀)).foldl
          (fun d ev ↦ relStep d (ev.1 + t₀, ev.2).2) (-1) =
        -1 - (arrivalCount (shiftMeasure μ₁ t₀) (1 - t₀) : ℤ) := by
      have heq_fn : (fun (d : ℤ) (ev : ℝ≥0 × Bool) ↦ relStep d (ev.1 + t₀, ev.2).2) =
          fun d ev ↦ relStep d ev.2 := rfl
      rw [heq_fn, foldl_relStep_of_neg (le_refl (-1)), length_filter_offline_arrivalEvents]
    have hcnt_shift : arrivalCount (shiftMeasure μ₁ t₀) (1 - t₀) =
        ⌊(μ₁ (Set.Ioc t₀ 1)).toNNReal⌋₊ := by
      rw [arrivalCount_def, shiftMeasure_Ioc, zero_add, tsub_add_cancel_of_le ht₀1]
    rw [hfold_suf, hcnt_shift]; simp only [ht₀1, true_and]; omega
  · have hnot_le : ¬(M.occurrenceTime m ≤ ((1 : ℝ≥0) : ℝ≥0∞)) := by
      rw [← ht₀]; exact not_le.mpr (by exact_mod_cast ht₀1)
    rw [M.occurrenceTime_le_iff m 1] at hnot_le
    have hcnt_lt : arrivalCount M 1 < m + 1 := by
      rw [← natCast_arrivalCount_eq_Iic hintM h0M 1] at hnot_le
      have hlt' : (arrivalCount M 1 : ℝ≥0∞) < ((m + 1 : ℕ) : ℝ≥0∞) := by
        simpa [Nat.cast_add, Nat.cast_one] using lt_of_not_ge hnot_le
      exact_mod_cast hlt'
    have hlen_le_m : (arrivalEvents μ₁ μ₂ 1).length ≤ m := by
      rw [length_arrivalEvents', hcnt_sum 1]; omega
    have hfold := (foldl_relStep_of_nonneg (Nat.cast_nonneg m) (arrivalEvents μ₁ μ₂ 1)).1 (by omega)
    exact iff_of_false (by omega) (fun h ↦ ht₀1.not_ge h.1)

private noncomputable def dyadicLeft (N : ℕ) (r : Fin (2 ^ N)) : ℝ≥0 :=
  (r : ℝ≥0) / (2 ^ N : ℝ≥0)

private noncomputable def dyadicRight (N : ℕ) (r : Fin (2 ^ N)) : ℝ≥0 :=
  ((r + 1 : ℕ) : ℝ≥0) / (2 ^ N : ℝ≥0)

private theorem dyadic_bounds (N : ℕ) (r : Fin (2 ^ N)) :
    dyadicLeft N r < dyadicRight N r ∧ dyadicRight N r ≤ 1 := by
  have h2pos : (0 : ℝ) < (2 ^ N : ℝ) := by positivity
  refine ⟨NNReal.coe_lt_coe.mp ?_, NNReal.coe_le_coe.mp ?_⟩
  · dsimp [dyadicLeft, dyadicRight]; push_cast
    exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self r) h2pos
  · dsimp [dyadicRight]; push_cast
    exact (div_le_one h2pos).mpr (by exact_mod_cast r.isLt)

private theorem dyadic_pairwise_disjoint (N : ℕ) :
    Pairwise fun r₁ r₂ : Fin (2 ^ N) ↦
      Disjoint
        (Set.Ioc ((dyadicLeft N r₁ : ℝ≥0) : ℝ) ((dyadicRight N r₁ : ℝ≥0) : ℝ))
        (Set.Ioc ((dyadicLeft N r₂ : ℝ≥0) : ℝ) ((dyadicRight N r₂ : ℝ≥0) : ℝ)) := by
  intro r₁ r₂ hne; have h2pos : (0 : ℝ) < (2 ^ N : ℝ) := by positivity
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact Set.Ioc_disjoint_Ioc_of_le (by
      dsimp [dyadicRight, dyadicLeft]; push_cast
      exact div_le_div_of_nonneg_right (by exact_mod_cast (hlt : r₁.1 + 1 ≤ r₂.1)) h2pos.le)
  · exact (Set.Ioc_disjoint_Ioc_of_le (by
      dsimp [dyadicRight, dyadicLeft]; push_cast
      exact div_le_div_of_nonneg_right (by exact_mod_cast (hlt : r₂.1 + 1 ≤ r₁.1)) h2pos.le)).symm

private noncomputable def dyadicIdx (N : ℕ) {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    Fin (2 ^ N) :=
  ⟨⌈u * (2 ^ N : ℝ)⌉₊ - 1, by
    have h2pos : (0 : ℝ) < (2 ^ N : ℝ) := by positivity
    have hle : ⌈u * (2 ^ N : ℝ)⌉₊ ≤ 2 ^ N :=
      Nat.ceil_le.mpr (by simpa using mul_le_mul_of_nonneg_right hu.2 h2pos.le)
    have hpos : 1 ≤ ⌈u * (2 ^ N : ℝ)⌉₊ := Nat.one_le_ceil_iff.mpr (mul_pos hu.1 h2pos)
    omega⟩

private theorem mem_Ioc_dyadicIdx (N : ℕ) {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    u ∈ Set.Ioc ((dyadicLeft N (dyadicIdx N hu) : ℝ≥0) : ℝ)
      ((dyadicRight N (dyadicIdx N hu) : ℝ≥0) : ℝ) := by
  have h2pos : (0 : ℝ) < (2 ^ N : ℝ) := by positivity
  have hpos : 1 ≤ ⌈u * (2 ^ N : ℝ)⌉₊ := Nat.one_le_ceil_iff.mpr (mul_pos hu.1 h2pos)
  have hsucc : (dyadicIdx N hu).1 + 1 = ⌈u * (2 ^ N : ℝ)⌉₊ := Nat.sub_add_cancel hpos
  refine ⟨?_, ?_⟩
  · dsimp [dyadicLeft, dyadicIdx]; push_cast
    exact (div_lt_iff₀ h2pos).mpr
      (by exact_mod_cast Nat.lt_ceil.mp (by omega : ⌈u * (2 ^ N : ℝ)⌉₊ - 1 < ⌈u * (2 ^ N : ℝ)⌉₊))
  · dsimp [dyadicRight]; push_cast; refine (le_div_iff₀ h2pos).mpr ?_
    have hle := Nat.le_ceil (u * (2 ^ N : ℝ))
    have hcast : ((dyadicIdx N hu).1 : ℝ) + 1 = (⌈u * (2 ^ N : ℝ)⌉₊ : ℝ) := by exact_mod_cast hsucc
    linarith

private theorem dyadic_iUnion_eq_Ioc (N : ℕ) :
    (⋃ r : Fin (2 ^ N),
      Set.Ioc ((dyadicLeft N r : ℝ≥0) : ℝ) ((dyadicRight N r : ℝ≥0) : ℝ)) =
    Set.Ioc (0 : ℝ) 1 := by
  ext u; simp only [Set.mem_iUnion]
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun hu ↦ ⟨dyadicIdx N hu, mem_Ioc_dyadicIdx N hu⟩⟩
  exact ⟨(NNReal.coe_nonneg _).trans_lt hr.1,
    hr.2.trans (NNReal.coe_le_coe.mpr (dyadic_bounds N r).2)⟩

private theorem two_le_count_Ioc_of_ne {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {t₀ a b : ℝ≥0} (ha : a < t₀) (hb : t₀ ≤ b)
    (hsing : (μ₁ + μ₂) {t₀} = 1) {k : ℕ}
    (hne : ⌊(μ₁ (Set.Ioc t₀ 1)).toNNReal⌋₊ ≠ k ∨ ⌊(μ₁ (Set.Ioc b 1)).toNNReal⌋₊ ≠ k)
    (heq_one : ⌊(μ₁ (Set.Ioc t₀ 1)).toNNReal⌋₊ = k ∨
      ⌊(μ₁ (Set.Ioc b 1)).toNNReal⌋₊ = k) :
    2 ≤ ⌊((μ₁ + μ₂) (Set.Ioc a b)).toNNReal⌋₊ := by
  rcases hcfg with ⟨hlf₁, hlf₂, hint₁, hint₂, _, _, _, _, _⟩
  have hne_cnt : ⌊(μ₁ (Set.Ioc t₀ 1)).toNNReal⌋₊ ≠ ⌊(μ₁ (Set.Ioc b 1)).toNNReal⌋₊ := by omega
  obtain ⟨c, hc⟩ := hint₁.exists_eq_natCast measurableSet_Ioc
    (lt_of_le_of_lt (measure_mono Set.Ioc_subset_Iic_self) measure_Iic_lt_top)
  have hc_pos : 1 ≤ c := by
    by_contra! hc0; have hc0' : c = 0 := by omega
    have htb0 : μ₁ (Set.Ioc t₀ b) = 0 := by rw [hc, hc0', Nat.cast_zero]
    rcases le_or_gt b 1 with hb1 | h1b
    · have hadd : μ₁ (Set.Ioc t₀ 1) = μ₁ (Set.Ioc t₀ b) + μ₁ (Set.Ioc b 1) := by
        rw [← Set.Ioc_union_Ioc_eq_Ioc hb hb1,
          measure_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
      rw [htb0, zero_add] at hadd; exact hne_cnt (by rw [hadd])
    · have hb_emp : Set.Ioc b 1 = ∅ := Set.Ioc_eq_empty (not_lt.mpr h1b.le)
      have ht0 : μ₁ (Set.Ioc t₀ 1) = 0 :=
        le_antisymm ((measure_mono (Set.Ioc_subset_Ioc_right h1b.le)).trans htb0.le) bot_le
      exact hne_cnt (by rw [ht0, hb_emp]; simp)
  have h1_tb : (1 : ℝ≥0∞) ≤ (μ₁ + μ₂) (Set.Ioc t₀ b) := by
    have hle1 : (1 : ℝ≥0∞) ≤ μ₁ (Set.Ioc t₀ b) := by rw [hc]; exact_mod_cast hc_pos
    exact hle1.trans (by simp)
  have hsub_ab : {t₀} ∪ Set.Ioc t₀ b ⊆ Set.Ioc a b := by
    rintro x (rfl | ⟨hx1, hx2⟩) <;> [exact ⟨ha, hb⟩; exact ⟨ha.trans hx1, hx2⟩]
  have h2_ab : (2 : ℝ≥0∞) ≤ (μ₁ + μ₂) (Set.Ioc a b) := by
    calc (2 : ℝ≥0∞) = 1 + 1 := (one_add_one_eq_two).symm
      _ ≤ (μ₁ + μ₂) {t₀} + (μ₁ + μ₂) (Set.Ioc t₀ b) := add_le_add hsing.symm.le h1_tb
      _ = (μ₁ + μ₂) ({t₀} ∪ Set.Ioc t₀ b) :=
            (measure_union (Set.disjoint_singleton_left.mpr (by simp)) measurableSet_Ioc).symm
      _ ≤ (μ₁ + μ₂) (Set.Ioc a b) := measure_mono hsub_ab
  have hlfM := isLocallyFiniteMeasure_add μ₁ μ₂
  obtain ⟨d, hd⟩ := (isIntegerValued_add hint₁ hint₂).exists_eq_natCast measurableSet_Ioc
    (lt_of_le_of_lt (measure_mono Set.Ioc_subset_Iic_self) measure_Iic_lt_top)
  rw [hd] at h2_ab ⊢; have hd2 : 2 ≤ d := by exact_mod_cast h2_ab
  simpa using hd2

private noncomputable def dyadicEventA (m N : ℕ) (r : Fin (2 ^ N)) :
    Set (Measure ℝ≥0 × Measure ℝ≥0) :=
  {ω | ((ω.1 + ω.2).occurrenceTime m).toReal ∈
    Set.Ioc ((dyadicLeft N r : ℝ≥0) : ℝ) ((dyadicRight N r : ℝ≥0) : ℝ)}

private noncomputable def dyadicEventB (k N : ℕ) (r : Fin (2 ^ N)) :
    Set (Measure ℝ≥0 × Measure ℝ≥0) :=
  {ω | ⌊(ω.1 (Set.Ioc (dyadicRight N r) 1)).toNNReal⌋₊ = k}

private theorem measurableSet_dyadicEventA (m N : ℕ) (r : Fin (2 ^ N)) :
    MeasurableSet (dyadicEventA m N r) :=
  measurableSet_Ioc.preimage (ENNReal.measurable_toReal.comp
    ((Measure.measurable_occurrenceTime m).comp measurable_add_measure))

private theorem measurableSet_dyadicEventB (k N : ℕ) (r : Fin (2 ^ N)) :
    MeasurableSet (dyadicEventB k N r) :=
  (measurableSet_singleton k).preimage
    (((Measure.measurable_coe measurableSet_Ioc).comp measurable_fst).ennreal_toNNReal.nat_floor)

private theorem measureReal_dyadicEventA_inter_B (lam₁ lam₂ : ℝ≥0) (m k N : ℕ)
    (r : Fin (2 ^ N)) :
    (canonicalTwoClassMeasure lam₁ lam₂).real (dyadicEventA m N r ∩ dyadicEventB k N r) =
      (canonicalTwoClassMeasure lam₁ lam₂).real (dyadicEventA m N r) *
        (poissonMeasure ((1 - dyadicRight N r) * lam₁)).real {k} := by
  let P := canonicalTwoClassMeasure lam₁ lam₂
  have hM₁ := isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂
  have hM₂ := isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂
  have hind := indepFun_canonicalTwoClass lam₁ lam₂
  let b := dyadicRight N r; let a := dyadicLeft N r; have hab := dyadic_bounds N r
  let R : Measure ℝ≥0 × Measure ℝ≥0 → Measure ℝ≥0 × Measure ℝ≥0 :=
    fun ω ↦ (ω.1.restrict (Set.Ioc 0 b), ω.2.restrict (Set.Ioc 0 b))
  let S : Measure ℝ≥0 × Measure ℝ≥0 → Measure ℝ≥0 × Measure ℝ≥0 :=
    fun ω ↦ (shiftMeasure ω.1 b, shiftMeasure ω.2 b)
  let cntSum : ℝ≥0 → Measure ℝ≥0 × Measure ℝ≥0 → ℝ≥0∞ :=
    fun x p ↦ p.1 (Set.Ioc 0 x) + p.2 (Set.Ioc 0 x)
  have hcntSum (x : ℝ≥0) : Measurable (cntSum x) :=
    ((Measure.measurable_coe measurableSet_Ioc).comp measurable_fst).add
      ((Measure.measurable_coe measurableSet_Ioc).comp measurable_snd)
  let U : Set (Measure ℝ≥0 × Measure ℝ≥0) :=
    {p | ¬((m + 1 : ℝ≥0∞) ≤ cntSum a p) ∧ ((m + 1 : ℝ≥0∞) ≤ cntSum b p)}
  have hU_meas : MeasurableSet U :=
    (measurableSet_le measurable_const (hcntSum a)).compl.inter
      (measurableSet_le measurable_const (hcntSum b))
  let V : Set (Measure ℝ≥0 × Measure ℝ≥0) := {p | ⌊(p.1 (Set.Ioc 0 (1 - b))).toNNReal⌋₊ = k}
  have hV_meas : MeasurableSet V := (measurableSet_singleton k).preimage
    (((Measure.measurable_coe measurableSet_Ioc).comp measurable_fst).ennreal_toNNReal.nat_floor)
  have hB_eq : dyadicEventB k N r = S ⁻¹' V := by
    ext ω; dsimp [dyadicEventB, S, V]
    rw [shiftMeasure_Ioc, zero_add, tsub_add_cancel_of_le (hab.2 : b ≤ 1)]
  have hA_ae : dyadicEventA m N r =ᵐ[P] R ⁻¹' U := by
    filter_upwards [ae_isSimpleDisjointConfig hM₁ hM₂ hind] with ω hcfg
    rcases hcfg with ⟨hlf₁, hlf₂, _, _, h0₁, h0₂, _, _, _⟩
    have hlfM := isLocallyFiniteMeasure_add ω.1 ω.2
    have hIic_eq (x : ℝ≥0) (hxb : x ≤ b) :
        cntSum x (R ω) = (ω.1 + ω.2) (Set.Iic x) := by
      have hinter : Set.Ioc 0 x ∩ Set.Ioc 0 b = Set.Ioc 0 x :=
        Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right hxb)
      have hsplit : Set.Iic x = {0} ∪ Set.Ioc 0 x := by
        ext y; simp only [Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
        refine ⟨fun hy ↦ ?_, fun hy ↦ hy.elim (fun h ↦ h ▸ bot_le) (fun h ↦ h.2)⟩
        rcases eq_or_ne y 0 with rfl | hy0
        · exact Or.inl rfl
        · exact Or.inr ⟨pos_iff_ne_zero.mpr hy0, hy⟩
      simp only [cntSum, R, Measure.restrict_apply measurableSet_Ioc, hinter,
        FunLike.coe_add, Pi.add_apply]
      rw [hsplit, measure_union (by simp) measurableSet_Ioc,
        measure_union (by simp) measurableSet_Ioc, h0₁, h0₂, zero_add, zero_add]
    simp only [dyadicEventA, U, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioc,
      hIic_eq a hab.1.le, hIic_eq b le_rfl, ← (ω.1 + ω.2).occurrenceTime_le_iff m a,
      ← (ω.1 + ω.2).occurrenceTime_le_iff m b]
    by_cases hlt_m : (ω.1 + ω.2).occurrenceTime m < ∞
    · set t₀ := ((ω.1 + ω.2).occurrenceTime m).toNNReal
      have ht₀ : (t₀ : ℝ≥0∞) = (ω.1 + ω.2).occurrenceTime m := ENNReal.coe_toNNReal hlt_m.ne
      have hτ : ((ω.1 + ω.2).occurrenceTime m).toReal = (t₀ : ℝ) := rfl
      rw [hτ, ← ht₀, ENNReal.coe_le_coe, ENNReal.coe_le_coe,
        ← NNReal.coe_le_coe, ← NNReal.coe_le_coe]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨not_le.mpr h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨lt_of_not_ge h1, h2⟩⟩
    · rw [not_lt_top_iff] at hlt_m; simp [hlt_m]
  have hindep_meas : P (R ⁻¹' U ∩ S ⁻¹' V) = P (R ⁻¹' U) * P (S ⁻¹' V) :=
    indepFun_iff_measure_inter_preimage_eq_mul.mp
      (indepFun_restrict_Ioc_shiftMeasure hM₁ hM₂ hind b) U V hU_meas hV_meas
  have hAB_ae : dyadicEventA m N r ∩ dyadicEventB k N r =ᵐ[P] R ⁻¹' U ∩ S ⁻¹' V := by
    filter_upwards [hA_ae] with ω hω
    change (ω ∈ dyadicEventA m N r ∧ ω ∈ dyadicEventB k N r) ↔ (ω ∈ R ⁻¹' U ∧ ω ∈ S ⁻¹' V)
    rw [hω, hB_eq]
  have hAB_eq : P.real (dyadicEventA m N r ∩ dyadicEventB k N r) =
      P.real (dyadicEventA m N r) * P.real (dyadicEventB k N r) := by
    rw [measureReal_congr hAB_ae, measureReal_def, hindep_meas, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def, ← measureReal_congr hA_ae, ← hB_eq]
  have hB_law : P.real (dyadicEventB k N r) =
      (poissonMeasure ((1 - dyadicRight N r) * lam₁)).real {k} := by
    have hcnt1 := hasLaw_arrivalCount (isPoissonRandomMeasure_shiftMeasure hM₁ b) (1 - b)
    have hrate : lam₁ * (1 - b) = (1 - dyadicRight N r) * lam₁ := mul_comm _ _
    rw [hrate] at hcnt1
    have hset : dyadicEventB k N r =
        {ω : Measure ℝ≥0 × Measure ℝ≥0 | arrivalCount (shiftMeasure ω.1 b) (1 - b) = k} := by
      ext ω; dsimp [dyadicEventB]; rw [arrivalCount_def, shiftMeasure_Ioc, zero_add,
        tsub_add_cancel_of_le (hab.2 : b ≤ 1)]
    rw [hset]; exact hcnt1.measureReal_eq (p := fun x : ℕ ↦ x = k) (measurableSet_singleton k)
  rw [hAB_eq, hB_law]

private theorem tendsto_dyadicApprox_eq_kernel {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) {i j : ℤ} (hi : 0 ≤ i) (hj : j ≤ 0) :
    Tendsto (fun N ↦ (canonicalTwoClassMeasure lam₁ lam₂).real
        (⋃ r : Fin (2 ^ N), dyadicEventA i.toNat N r ∩ dyadicEventB (-j).toNat N r))
      atTop (𝓝 ((relChainKernel lam₁ lam₂ i).real {j})) := by
  let P := canonicalTwoClassMeasure lam₁ lam₂; let m : ℕ := i.toNat; let k : ℕ := (-j).toNat
  have hi_eq : (m : ℤ) = i := Int.toNat_of_nonneg hi
  have hj_eq : -(k : ℤ) = j := by omega
  have hM₁ := isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂
  have hM₂ := isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂
  have hind := indepFun_canonicalTwoClass lam₁ lam₂
  have hMsum := isPoissonRandomMeasure_add_canonicalTwoClass lam₁ lam₂
  have hae_cfg := ae_isSimpleDisjointConfig hM₁ hM₂ hind
  have hae_occ := hMsum.ae_forall_occurrenceTime_pos_lt_top (add_pos hlam₁ hlam₂)
  let E_approx : Set (Measure ℝ≥0 × Measure ℝ≥0) := {ω | unitRelApprox i ω = j}
  have hE_eq : (relChainKernel lam₁ lam₂ i).real {j} = P.real E_approx := by
    rw [relChainKernel_apply, measureReal_map_singleton_of_ae_eq (measurable_unitRelApprox i)
      (hae_cfg.mono fun ω hcfg ↦ (unitRelApprox_eq_of_isSimpleDisjointConfig i hcfg).symm) j]
    exact measureReal_congr (hae_cfg.mono fun ω hcfg ↦ by
      simp [E_approx, unitRelApprox_eq_of_isSimpleDisjointConfig i hcfg])
  let Good : Set (Measure ℝ≥0 × Measure ℝ≥0) :=
    {ω | IsSimpleDisjointConfig ω.1 ω.2 ∧
      0 < (ω.1 + ω.2).occurrenceTime m ∧ (ω.1 + ω.2).occurrenceTime m < ∞}
  have hGood_compl : P.real Goodᶜ = 0 :=
    (measureReal_eq_zero_iff).mpr (ae_iff.mp (by
      filter_upwards [hae_cfg, hae_occ] with ω hcfg hocc; exact ⟨hcfg, (hocc m).1, (hocc m).2⟩))
  let X_cell : (n : ℕ) → Fin n → (Measure ℝ≥0 × Measure ℝ≥0) → ℕ :=
    fun n r ω ↦ ⌊((ω.1 + ω.2) (Set.Ioc ((r : ℝ≥0) / (n : ℝ≥0))
      (((r + 1 : ℕ) : ℝ≥0) / (n : ℝ≥0)))).toNNReal⌋₊
  have hX_cell (n : ℕ) (r : Fin n) :
      HasLaw (X_cell n r) (poissonMeasure ((lam₁ + lam₂) / n)) P := by
    have hlaw := hMsum.hasLaw_nat_count_Ioc_smul_nnvolume
      ((r : ℝ≥0) / (n : ℝ≥0)) (((r + 1 : ℕ) : ℝ≥0) / (n : ℝ≥0))
    have hsub : (((r + 1 : ℕ) : ℝ≥0) / (n : ℝ≥0)) - ((r : ℝ≥0) / (n : ℝ≥0)) = 1 / (n : ℝ≥0) := by
      by_cases hn : n = 0
      · subst hn; simp
      · apply NNReal.coe_injective
        rw [NNReal.coe_sub (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ r)
          (by positivity))]; push_cast; ring
    rwa [hsub, mul_one_div] at hlaw
  have hX_eq (N : ℕ) (r : Fin (2 ^ N)) (ω : Measure ℝ≥0 × Measure ℝ≥0) :
      X_cell (2 ^ N) r ω =
        ⌊((ω.1 + ω.2) (Set.Ioc (dyadicLeft N r) (dyadicRight N r))).toNNReal⌋₊ := by
    simp [X_cell, dyadicLeft, dyadicRight]
  have htend_bad := (tendsto_measureReal_exists_two_le_of_hasLaw_poissonMeasure
    (lam₁ + lam₂) hX_cell).comp (tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htend_bad) ε hε
  refine ⟨N₀, fun N hN ↦ ?_⟩
  let E_N := ⋃ r : Fin (2 ^ N), dyadicEventA m N r ∩ dyadicEventB k N r
  let Bad_N : Set (Measure ℝ≥0 × Measure ℝ≥0) := {ω | ∃ r : Fin (2 ^ N), 2 ≤ X_cell (2 ^ N) r ω}
  have hGood_step (ω : Measure ℝ≥0 × Measure ℝ≥0) (hω : ω ∈ Good) :
      let t₀ := ((ω.1 + ω.2).occurrenceTime m).toNNReal
      (ω ∈ E_approx ↔ t₀ ≤ 1 ∧ ⌊(ω.1 (Set.Ioc t₀ 1)).toNNReal⌋₊ = k) ∧
      (t₀ ≤ 1 → ∃ r : Fin (2 ^ N), ω ∈ dyadicEventA m N r ∧ dyadicLeft N r < t₀ ∧
        t₀ ≤ dyadicRight N r) ∧
      ((ω.1 + ω.2) {t₀} = 1) := by
    rcases hω with ⟨hcfg, hpos_m, hlt_m⟩
    set t₀ := ((ω.1 + ω.2).occurrenceTime m).toNNReal
    have ht₀ : (t₀ : ℝ≥0∞) = (ω.1 + ω.2).occurrenceTime m := ENNReal.coe_toNNReal hlt_m.ne
    have hiff : ω ∈ E_approx ↔ t₀ ≤ 1 ∧ ⌊(ω.1 (Set.Ioc t₀ 1)).toNNReal⌋₊ = k := by
      simp only [E_approx, Set.mem_ofPred_eq]
      rw [unitRelApprox_eq_of_isSimpleDisjointConfig i hcfg, ← hi_eq, ← hj_eq]
      exact unitRelStep_nonneg_eq_nonpos_iff hcfg m k hlt_m
    have hex_r : t₀ ≤ 1 → ∃ r : Fin (2 ^ N), ω ∈ dyadicEventA m N r ∧ dyadicLeft N r < t₀ ∧
        t₀ ≤ dyadicRight N r := by
      intro ht₀1
      have hmem : ((ω.1 + ω.2).occurrenceTime m).toReal ∈ Set.Ioc (0 : ℝ) 1 :=
        ⟨ENNReal.toReal_pos hpos_m.ne' hlt_m.ne,
          by change (t₀ : ℝ) ≤ (1 : ℝ≥0); exact NNReal.coe_le_coe.mpr ht₀1⟩
      rw [← dyadic_iUnion_eq_Ioc N, Set.mem_iUnion] at hmem; obtain ⟨r, hr⟩ := hmem
      exact ⟨r, hr, NNReal.coe_lt_coe.mp hr.1, NNReal.coe_le_coe.mp hr.2⟩
    have hsing : (ω.1 + ω.2) {t₀} = 1 := by
      rcases hcfg with ⟨hlf₁, hlf₂, hint₁, hint₂, _, _, hs₁, hs₂, hdisj⟩
      have hlfM := isLocallyFiniteMeasure_add ω.1 ω.2
      exact (measure_Iic_occurrenceTime_eq (isIntegerValued_add hint₁ hint₂)
        (add_singleton_le_one hs₁ hs₂ hdisj) ht₀).2
    exact ⟨hiff, hex_r, hsing⟩
  have hsub1 : E_approx ⊆ E_N ∪ Bad_N ∪ Goodᶜ := by
    intro ω hωE; by_cases hωG : ω ∈ Good
    · obtain ⟨hiff, hex_r, hsing⟩ := hGood_step ω hωG
      obtain ⟨ht₀1, hcnt_k⟩ := hiff.mp hωE; obtain ⟨r, hrA, hlt_a, hle_b⟩ := hex_r ht₀1
      by_cases hrB : ω ∈ dyadicEventB k N r
      · exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨r, hrA, hrB⟩))
      · exact Or.inl (Or.inr ⟨r, (hX_eq N r ω).symm ▸
          two_le_count_Ioc_of_ne hωG.1 hlt_a hle_b hsing (Or.inr hrB) (Or.inl hcnt_k)⟩)
    · exact Or.inr hωG
  have hsub2 : E_N ⊆ E_approx ∪ Bad_N ∪ Goodᶜ := by
    intro ω hωEN; by_cases hωG : ω ∈ Good
    · obtain ⟨r, hrA, hrB⟩ := Set.mem_iUnion.mp hωEN; obtain ⟨hiff, _, hsing⟩ := hGood_step ω hωG
      have hlt_a : dyadicLeft N r < ((ω.1 + ω.2).occurrenceTime m).toNNReal :=
        NNReal.coe_lt_coe.mp hrA.1
      have hle_b : ((ω.1 + ω.2).occurrenceTime m).toNNReal ≤ dyadicRight N r :=
        NNReal.coe_le_coe.mp hrA.2
      by_cases hωE : ω ∈ E_approx
      · exact Or.inl (Or.inl hωE)
      · have hne_k :
            ⌊(ω.1 (Set.Ioc ((ω.1 + ω.2).occurrenceTime m).toNNReal 1)).toNNReal⌋₊ ≠ k :=
          fun h ↦ hωE (hiff.mpr ⟨hle_b.trans (dyadic_bounds N r).2, h⟩)
        exact Or.inl (Or.inr ⟨r, (hX_eq N r ω).symm ▸
          two_le_count_Ioc_of_ne hωG.1 hlt_a hle_b hsing (Or.inl hne_k) (Or.inr hrB)⟩)
    · exact Or.inr hωG
  have hbound_union (X Y : Set (Measure ℝ≥0 × Measure ℝ≥0))
      (hsub : X ⊆ Y ∪ Bad_N ∪ Goodᶜ) : P.real X ≤ P.real Y + P.real Bad_N :=
    calc P.real X ≤ P.real (Y ∪ Bad_N ∪ Goodᶜ) := measureReal_mono hsub
      _ ≤ P.real (Y ∪ Bad_N) + P.real Goodᶜ := measureReal_union_le _ _
      _ ≤ (P.real Y + P.real Bad_N) + 0 := add_le_add (measureReal_union_le _ _) hGood_compl.le
      _ = P.real Y + P.real Bad_N := add_zero _
  have hle1 := hbound_union E_approx E_N hsub1; have hle2 := hbound_union E_N E_approx hsub2
  have hdist : dist (P.real E_N) ((relChainKernel lam₁ lam₂ i).real {j}) ≤ P.real Bad_N := by
    rw [hE_eq, Real.dist_eq, abs_sub_le_iff]; exact ⟨by linarith, by linarith⟩
  have hbad_lt := hN₀ N hN
  simp only [Function.comp_apply, Real.dist_eq, sub_zero,
    abs_of_nonneg measureReal_nonneg] at hbad_lt
  exact hdist.trans_lt hbad_lt

private theorem integral_finset_sum_indicator {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (s : Finset ι) (A : ι → Set Ω)
    (hA : ∀ r ∈ s, MeasurableSet (A r)) (c : ι → ℝ) :
    ∫ ω, (∑ r ∈ s, (A r).indicator (fun _ ↦ c r) ω) ∂P =
      ∑ r ∈ s, P.real (A r) * c r := by
  classical
  have hboth : Integrable (fun ω ↦ ∑ r ∈ s, (A r).indicator (fun _ ↦ c r) ω) P ∧
      ∫ ω, (∑ r ∈ s, (A r).indicator (fun _ ↦ c r) ω) ∂P =
        ∑ r ∈ s, P.real (A r) * c r := by
    induction s using Finset.induction_on with
    | empty => exact ⟨integrable_zero _ _ P, by simp⟩
    | insert a s ha ih =>
      obtain ⟨hs_int, hs_eq⟩ := ih fun r hr ↦ hA r (Finset.mem_insert_of_mem hr)
      have ha_int : Integrable ((A a).indicator (fun _ ↦ c a)) P :=
        (integrable_const (c a)).indicator (hA a (Finset.mem_insert_self a s))
      have heq : (fun ω ↦ ∑ r ∈ insert a s, (A r).indicator (fun _ ↦ c r) ω) =
          fun ω ↦ (A a).indicator (fun _ ↦ c a) ω +
            ∑ r ∈ s, (A r).indicator (fun _ ↦ c r) ω := by ext ω; exact Finset.sum_insert ha
      refine ⟨heq ▸ ha_int.add hs_int, ?_⟩
      rw [heq, integral_add ha_int hs_int, hs_eq, Finset.sum_insert ha,
        integral_indicator (hA a (Finset.mem_insert_self a s)), setIntegral_const, smul_eq_mul,
        mul_comm]
  exact hboth.2

private theorem tendsto_dyadicApprox_eq_integral {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (m k : ℕ) :
    Tendsto (fun N ↦ (canonicalTwoClassMeasure lam₁ lam₂).real
        (⋃ r : Fin (2 ^ N), dyadicEventA m N r ∩ dyadicEventB k N r))
      atTop (𝓝 (∫ u in (0 : ℝ)..1,
        gammaPDFReal ((m : ℝ) + 1) ((lam₁ + lam₂ : ℝ≥0) : ℝ) u *
          (poissonMeasure ((1 - u).toNNReal * lam₁)).real {k})) := by
  let P := canonicalTwoClassMeasure lam₁ lam₂
  have hMsum := isPoissonRandomMeasure_add_canonicalTwoClass lam₁ lam₂
  have hlam_pos : 0 < lam₁ + lam₂ := add_pos hlam₁ hlam₂
  have hτ_law := hMsum.hasLaw_toReal_occurrenceTime hlam_pos m
  let τ : Measure ℝ≥0 × Measure ℝ≥0 → ℝ := fun ω ↦ ((ω.1 + ω.2).occurrenceTime m).toReal
  have hτ_meas : Measurable τ :=
    ENNReal.measurable_toReal.comp
      ((Measure.measurable_occurrenceTime m).comp measurable_add_measure)
  let c : (N : ℕ) → Fin (2 ^ N) → ℝ :=
    fun N r ↦ (poissonMeasure ((1 - dyadicRight N r) * lam₁)).real {k}
  let g : ℕ → ℝ → ℝ := fun N u ↦ ∑ r : Fin (2 ^ N),
    (Set.Ioc ((dyadicLeft N r : ℝ≥0) : ℝ) ((dyadicRight N r : ℝ≥0) : ℝ)).indicator
      (fun _ ↦ c N r) u
  have hg_meas (N : ℕ) : Measurable (g N) :=
    Finset.measurable_sum Finset.univ fun r _ ↦ measurable_const.indicator measurableSet_Ioc
  have hEN_eq (N : ℕ) :
      P.real (⋃ r : Fin (2 ^ N), dyadicEventA m N r ∩ dyadicEventB k N r) =
      ∫ ω, g N (τ ω) ∂P := by
    have hdisj_AB : Pairwise fun r₁ r₂ : Fin (2 ^ N) ↦
        Disjoint (dyadicEventA m N r₁ ∩ dyadicEventB k N r₁)
          (dyadicEventA m N r₂ ∩ dyadicEventB k N r₂) := fun r₁ r₂ hne ↦
      Disjoint.mono Set.inter_subset_left Set.inter_subset_left
        ((dyadic_pairwise_disjoint N hne).preimage τ)
    rw [measureReal_iUnion_fintype hdisj_AB
      (fun r ↦ (measurableSet_dyadicEventA m N r).inter (measurableSet_dyadicEventB k N r))]
    have hsum_eq : (∑ r : Fin (2 ^ N), P.real (dyadicEventA m N r ∩ dyadicEventB k N r)) =
        ∑ r : Fin (2 ^ N), P.real (dyadicEventA m N r) * c N r :=
      Finset.sum_congr rfl fun r _ ↦ measureReal_dyadicEventA_inter_B lam₁ lam₂ m k N r
    have hfun : (fun ω ↦ g N (τ ω)) =
        fun ω ↦ ∑ r : Fin (2 ^ N), (dyadicEventA m N r).indicator (fun _ ↦ c N r) ω := rfl
    rw [hsum_eq, hfun, integral_finset_sum_indicator Finset.univ (dyadicEventA m N)
      (fun r _ ↦ measurableSet_dyadicEventA m N r) (c N)]
  let g_lim : ℝ → ℝ := (Set.Ioc (0 : ℝ) 1).indicator
    (fun u ↦ (poissonMeasure ((1 - u).toNNReal * lam₁)).real {k})
  have hpoiss_cont : Continuous (fun u : ℝ ↦
      (poissonMeasure ((1 - u).toNNReal * lam₁)).real {k}) := by
    have hfun : (fun u : ℝ ↦ (poissonMeasure ((1 - u).toNNReal * lam₁)).real {k}) =
        fun u : ℝ ↦ Real.exp (-(((1 - u).toNNReal * lam₁ : ℝ≥0) : ℝ)) *
          (((1 - u).toNNReal * lam₁ : ℝ≥0) : ℝ) ^ k / (k ! : ℝ) := by
      ext u; exact poissonMeasure_real_singleton _ k
    rw [hfun]; fun_prop
  have hg_bound : ∀ N : ℕ, ∀ u : ℝ, ‖g N u‖ ≤ (1 : ℝ) := by
    intro N u; rw [Real.norm_eq_abs]
    by_cases hu : ∃ r : Fin (2 ^ N),
        u ∈ Set.Ioc ((dyadicLeft N r : ℝ≥0) : ℝ) ((dyadicRight N r : ℝ≥0) : ℝ)
    · obtain ⟨r, hr⟩ := hu
      have hsum : g N u = c N r := by
        dsimp [g]; rw [Finset.sum_eq_single r]
        · exact Set.indicator_of_mem hr _
        · intro r' _ hr'; exact Set.indicator_of_notMem
            (Set.disjoint_left.mp (dyadic_pairwise_disjoint N hr'.symm) hr) _
        · intro hr_mem; exact absurd (Finset.mem_univ r) hr_mem
      rw [hsum, abs_of_nonneg measureReal_nonneg, measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    · push Not at hu
      have hsum : g N u = 0 := Finset.sum_eq_zero fun r _ ↦ Set.indicator_of_notMem (hu r) _
      rw [hsum, abs_zero]; exact zero_le_one
  have hg_tendsto : ∀ u : ℝ, Tendsto (fun N ↦ g N u) atTop (𝓝 (g_lim u)) := by
    intro u; by_cases hu : u ∈ Set.Ioc (0 : ℝ) 1
    · dsimp [g_lim]; rw [Set.indicator_of_mem hu]
      let r_seq : (N : ℕ) → Fin (2 ^ N) := fun N ↦ dyadicIdx N hu
      have hg_val (N : ℕ) : g N u = c N (r_seq N) := by
        dsimp [g]; rw [Finset.sum_eq_single (r_seq N)]
        · exact Set.indicator_of_mem (mem_Ioc_dyadicIdx N hu) _
        · intro r' _ hr'; exact Set.indicator_of_notMem
            (Set.disjoint_left.mp (dyadic_pairwise_disjoint N hr'.symm) (mem_Ioc_dyadicIdx N hu)) _
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      simp_rw [hg_val]
      have hb_tendsto : Tendsto (fun N ↦ (dyadicRight N (r_seq N) : ℝ)) atTop (𝓝 u) := by
        refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
        have hpow_lim : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (2 ^ N : ℝ)) atTop (𝓝 0) := by
          simpa only [one_div, inv_pow] using
            tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hpow_lim
        have hmem := mem_Ioc_dyadicIdx N hu
        have hdiff : (dyadicRight N (r_seq N) : ℝ) - (dyadicLeft N (r_seq N) : ℝ) =
            1 / (2 ^ N : ℝ) := by dsimp [dyadicRight, dyadicLeft]; push_cast; ring
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hmem.2)]; linarith [hmem.1]
      have hc_eq : (fun N ↦ c N (r_seq N)) =
          fun N ↦ (poissonMeasure ((1 - (dyadicRight N (r_seq N) : ℝ)).toNNReal * lam₁)).real
            {k} := by
        ext N; dsimp [c]; congr 2
      rw [hc_eq]
      exact (hpoiss_cont.tendsto u).comp hb_tendsto
    · dsimp [g_lim]; rw [Set.indicator_of_notMem hu]
      have hg0 (N : ℕ) : g N u = 0 := by
        dsimp [g]; refine Finset.sum_eq_zero fun r _ ↦ Set.indicator_of_notMem (fun hr ↦ hu ?_) _
        exact ⟨(NNReal.coe_nonneg _).trans_lt hr.1,
          hr.2.trans (NNReal.coe_le_coe.mpr (dyadic_bounds N r).2)⟩
      simp [hg0]
  let μ_γ := gammaMeasure ((m : ℝ) + 1) ((lam₁ + lam₂ : ℝ≥0) : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hlam_posR : (0 : ℝ) < ((lam₁ + lam₂ : ℝ≥0) : ℝ) := hlam_pos
  have hprob_γ : IsProbabilityMeasure μ_γ := isProbabilityMeasure_gammaMeasure hm_pos hlam_posR
  have htend_γ : Tendsto (fun N ↦ ∫ u, g N u ∂μ_γ) atTop (𝓝 (∫ u, g_lim u ∂μ_γ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ (hg_meas N).aestronglyMeasurable) (integrable_const 1)
      (fun N ↦ ae_of_all μ_γ (hg_bound N)) (ae_of_all μ_γ hg_tendsto)
  have hlaw_γ : HasLaw τ μ_γ P := by simpa [τ, μ_γ] using hτ_law
  have hγ_eq (N : ℕ) :
      ∫ u, g N u ∂μ_γ = P.real (⋃ r : Fin (2 ^ N), dyadicEventA m N r ∩ dyadicEventB k N r) := by
    rw [← hlaw_γ.map_eq,
      integral_map hτ_meas.aemeasurable (hg_meas N).aestronglyMeasurable, hEN_eq N]
  simp_rw [hγ_eq] at htend_γ
  have hind_eq : (fun u ↦ gammaPDFReal ((m : ℝ) + 1) ((lam₁ + lam₂ : ℝ≥0) : ℝ) u • g_lim u) =
      (Set.Ioc (0 : ℝ) 1).indicator (fun u ↦
        gammaPDFReal ((m : ℝ) + 1) ((lam₁ + lam₂ : ℝ≥0) : ℝ) u *
          (poissonMeasure ((1 - u).toNNReal * lam₁)).real {k}) := by
    ext u; by_cases hu : u ∈ Set.Ioc (0 : ℝ) 1 <;> simp [g_lim, hu, smul_eq_mul]
  have hint_lim : ∫ u, g_lim u ∂μ_γ = ∫ u in (0 : ℝ)..1,
      gammaPDFReal ((m : ℝ) + 1) ((lam₁ + lam₂ : ℝ≥0) : ℝ) u *
        (poissonMeasure ((1 - u).toNNReal * lam₁)).real {k} := by
    rw [integral_gammaMeasure_eq hm_pos hlam_posR g_lim, hind_eq,
      integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact hint_lim ▸ htend_γ

/-- Equation `\eqref{qij_above_to_below}`: exact one-step transition probability from `i ≥ 0` to
`j ≤ 0` under positive arrival rates `0 < lam₁`, `0 < lam₂`. -/
theorem relChainKernel_apply_singleton_nonneg_nonpos {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) {i j : ℤ} (hi : 0 ≤ i) (hj : j ≤ 0) :
    (relChainKernel lam₁ lam₂ i).real {j} =
      ∫ u in (0 : ℝ)..1,
        gammaPDFReal ((i.toNat : ℝ) + 1) ((lam₁ + lam₂ : ℝ≥0) : ℝ) u *
          (poissonMeasure ((1 - u).toNNReal * lam₁)).real {(-j).toNat} :=
  tendsto_nhds_unique (tendsto_dyadicApprox_eq_kernel hlam₁ hlam₂ hi hj)
    (tendsto_dyadicApprox_eq_integral hlam₁ hlam₂ i.toNat (-j).toNat)

/-! ### 2. Irreducibility and Aperiodicity -/

private theorem pos_relChainKernel_iff_pos_real (lam₁ lam₂ : ℝ≥0) (i j : ℤ) :
    0 < relChainKernel lam₁ lam₂ i {j} ↔ 0 < (relChainKernel lam₁ lam₂ i).real {j} := by
  rw [measureReal_def, ENNReal.toReal_pos_iff]
  exact ⟨fun h ↦ ⟨h, measure_lt_top _ _⟩, fun h ↦ h.1⟩

private theorem pos_poissonMeasure_real_singleton {r : ℝ≥0} (hr : 0 < r) (k : ℕ) :
    0 < (poissonMeasure r).real {k} := by
  rw [poissonMeasure_real_singleton]; have hrR : (0 : ℝ) < r := hr; positivity

private theorem pos_relChainKernel_succ {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (i : ℤ) :
    0 < relChainKernel lam₁ lam₂ i {i + 1} := by
  rw [pos_relChainKernel_iff_pos_real]
  have h0 : (i - (i + 1) + 1).toNat = 0 := by omega
  rcases le_or_gt 0 i with hi | hi
  · rw [relChainKernel_apply_singleton_nonneg_pos lam₁ lam₂ hi (by omega),
      ite_eq_left le_rfl, h0]
    exact pos_poissonMeasure_real_singleton (add_pos hlam₁ hlam₂) 0
  · rw [relChainKernel_apply_singleton_of_neg lam₁ lam₂ (by omega) (i + 1),
      ite_eq_left le_rfl, h0]
    exact pos_poissonMeasure_real_singleton hlam₁ 0

private theorem reaches_add_nat_relChainKernel {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (i : ℤ) (d : ℕ) :
    (relChainKernel lam₁ lam₂).Reaches i (i + d) := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
    exact ih.trans (Kernel.reaches_of_pos (pos_relChainKernel_succ hlam₁ hlam₂ (i + k)))

private theorem pos_relChainKernel_of_nonneg_of_nonpos {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) {i j : ℤ} (hi : 0 ≤ i) (hj : j ≤ 0) :
    0 < relChainKernel lam₁ lam₂ i {j} := by
  rw [pos_relChainKernel_iff_pos_real,
    relChainKernel_apply_singleton_nonneg_nonpos hlam₁ hlam₂ hi hj]
  set m := i.toNat; set k := (-j).toNat
  let g : ℝ → ℝ := fun u ↦
    (((lam₁ + lam₂ : ℝ≥0) : ℝ) ^ (m + 1) / (m ! : ℝ) * u ^ m *
      Real.exp (-(((lam₁ + lam₂ : ℝ≥0) : ℝ) * u))) *
    (Real.exp (-((1 - u) * (lam₁ : ℝ))) * ((1 - u) * (lam₁ : ℝ)) ^ k / (k ! : ℝ))
  have hcongr : EqOn (fun u ↦ gammaPDFReal ((m : ℝ) + 1) ((lam₁ + lam₂ : ℝ≥0) : ℝ) u *
      (poissonMeasure ((1 - u).toNNReal * lam₁)).real {k}) g (Set.uIcc 0 1) := by
    intro u hu; dsimp only; rw [Set.uIcc_of_le zero_le_one] at hu
    have hgam : gammaPDFReal ((m : ℝ) + 1) ((lam₁ + lam₂ : ℝ≥0) : ℝ) u =
        ((lam₁ + lam₂ : ℝ≥0) : ℝ) ^ (m + 1) / (m ! : ℝ) * u ^ m *
          Real.exp (-(((lam₁ + lam₂ : ℝ≥0) : ℝ) * u)) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        gammaPDFReal_nat_eq (k := m + 1) (by omega) (r := ((lam₁ + lam₂ : ℝ≥0) : ℝ)) hu.1
    have hpoiss : (poissonMeasure ((1 - u).toNNReal * lam₁)).real {k} =
        Real.exp (-((1 - u) * (lam₁ : ℝ))) * ((1 - u) * (lam₁ : ℝ)) ^ k / (k ! : ℝ) := by
      rw [poissonMeasure_real_singleton]; simp [Real.coe_toNNReal _ (sub_nonneg.mpr hu.2)]
    rw [hgam, hpoiss]
  rw [intervalIntegral.integral_congr hcongr]
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hlamR : (0 : ℝ) < ((lam₁ + lam₂ : ℝ≥0) : ℝ) := add_pos hlam₁ hlam₂
  have hlam1R : (0 : ℝ) < (lam₁ : ℝ) := hlam₁
  refine intervalIntegral.integral_pos zero_lt_one hg_cont.continuousOn (fun u hu ↦ ?_)
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by dsimp [g]; norm_num; positivity⟩
  have hu0 : 0 ≤ u := hu.1.le; have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  dsimp [g]; positivity

/-- Irreducibility of `relChainKernel lam₁ lam₂` with respect to counting measure whenever
`0 < lam₁` and `0 < lam₂`. -/
theorem isIrreducible_relChainKernel {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    Kernel.IsIrreducible Measure.count (relChainKernel lam₁ lam₂) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]; intro x y
  have hx0 : (relChainKernel lam₁ lam₂).Reaches x 0 := by
    rcases le_or_gt 0 x with hx | hx
    · exact Kernel.reaches_of_pos (pos_relChainKernel_of_nonneg_of_nonpos hlam₁ hlam₂ hx le_rfl)
    · have h := reaches_add_nat_relChainKernel hlam₁ hlam₂ x (-x).toNat
      have heq : x + ((-x).toNat : ℤ) = 0 := by omega
      rwa [heq] at h
  have h0y : (relChainKernel lam₁ lam₂).Reaches 0 y := by
    rcases le_or_gt y 0 with hy | hy
    · exact Kernel.reaches_of_pos (pos_relChainKernel_of_nonneg_of_nonpos hlam₁ hlam₂ le_rfl hy)
    · have h := reaches_add_nat_relChainKernel hlam₁ hlam₂ 0 y.toNat
      have heq : (0 : ℤ) + (y.toNat : ℤ) = y := by omega
      rwa [heq] at h
  exact hx0.trans h0y

/-- Aperiodicity of `relChainKernel lam₁ lam₂` whenever `0 < lam₁` and `0 < lam₂`. -/
theorem isAperiodic_relChainKernel {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    Kernel.IsAperiodic (relChainKernel lam₁ lam₂) := by
  have hirr := isIrreducible_relChainKernel hlam₁ hlam₂
  rw [Kernel.isAperiodic_iff_period_eq_one 0]
  exact Kernel.period_eq_one_of_pos_apply
    (pos_relChainKernel_of_nonneg_of_nonpos hlam₁ hlam₂ le_rfl le_rfl)

end Papers.arxiv_2403_11443
