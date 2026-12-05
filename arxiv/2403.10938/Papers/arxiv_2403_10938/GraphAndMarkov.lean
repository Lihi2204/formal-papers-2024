module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghdad Saeedian, Chengyi Tu, Fabio
   Menegazzo, Paolo D'Odorico, Sandro Azaele, Samir Suweis, "Modelling co-evolution of resource
   feedback and social network dynamics in human-environmental systems", arXiv:2403.10938 (v1),
   https://arxiv.org/abs/2403.10938v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_10938.Defs
public import PaperLib.Combinatorics.SimpleGraph.RandomGraph
public import TauCeti.Probability.Kernel.Matrix.Basic
public import TauCeti.Probability.MarkovChain.FiniteEntrance
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Probability.MarkovChain.Reachability
import TauCeti.Probability.MarkovChain.Recurrence

/-!
# Signed Social Graphs, Erdős–Rényi Pair Densities, and Microscopic Markov Chains

Formalizes Sections 2.2, 2.4--2.5, Figures 1--2, Sections 3.2--3.3, and Appendix B of
`Draft.tex` (`arXiv:2403.10938v1`) under standard Lean axioms.
-/

section AbsorbingMarkovCompat

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix Topology

/-- A real square matrix on a finite state space is row-stochastic if its entries are
nonnegative and every row sums to `1`. -/
structure IsStochasticMatrix {S : Type*} [Fintype S] (P : Matrix S S ℝ) : Prop where
  /-- Every matrix entry is nonnegative. -/
  nonneg : ∀ i j, 0 ≤ P i j
  /-- Every row sums to `1`. -/
  row_sum : ∀ i, ∑ j, P i j = 1

/-- Converts a real row-stochastic matrix into a `Matrix.rowStochastic ℝ≥0 S` element. -/
def IsStochasticMatrix.toRowStochastic {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) : Matrix.rowStochastic ℝ≥0 S :=
  ⟨Matrix.of fun i j ↦ ⟨P i j, hP.nonneg i j⟩, by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun _ _ ↦ zero_le, fun i ↦ ?_⟩
    apply NNReal.coe_injective
    rw [NNReal.coe_sum, NNReal.coe_one]
    exact hP.row_sum i⟩

/-- Any power of a real row-stochastic matrix is row-stochastic. -/
theorem Matrix.isStochasticMatrix_pow {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (n : ℕ) :
    IsStochasticMatrix (P ^ n) := by
  induction n with
  | zero =>
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · by_cases h : i = j <;> simp [h]
    · simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (ih.nonneg i k) (hP.nonneg k j)
    · simp_rw [Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hP.row_sum, mul_one, ih.row_sum]

/-- A state `s` is absorbing for a transition matrix `P` if `P s s = 1`. -/
def Matrix.IsAbsorbingState {S : Type*} (P : Matrix S S ℝ) (s : S) : Prop :=
  P s s = 1

/-- Characterization of absorbing states of a transition matrix. -/
theorem Matrix.isAbsorbingState_iff {S : Type*} (P : Matrix S S ℝ) (s : S) :
    P.IsAbsorbingState s ↔ P s s = 1 :=
  Iff.rfl

/-- A finite transition matrix `P` is an absorbing Markov chain if it is row-stochastic and
every state can reach some absorbing state in finitely many steps with positive probability. -/
structure Matrix.IsAbsorbingChain {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) : Prop where
  /-- The transition matrix is row-stochastic. -/
  isStochastic : IsStochasticMatrix P
  /-- Every state can reach an absorbing state in finitely many steps. -/
  reaches_absorbing : ∀ s : S, ∃ y : S, P.IsAbsorbingState y ∧ ∃ n : ℕ, 0 < (P ^ n) s y

/-- A state `s` is absorbing for a Markov kernel `κ` if `κ s {s} = 1`. -/
def ProbabilityTheory.Kernel.IsAbsorbingState {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) (s : S) : Prop :=
  κ s {s} = 1

/-- A Markov kernel `κ` is an absorbing Markov chain if every state can reach some absorbing
state in finitely many steps with positive probability. -/
structure ProbabilityTheory.Kernel.IsAbsorbingChain {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) : Prop where
  /-- The kernel is a Markov kernel. -/
  isMarkov : IsMarkovKernel κ
  /-- Every state can reach an absorbing state in finitely many steps. -/
  reaches_absorbing : ∀ s : S, ∃ y : S, κ.IsAbsorbingState y ∧ ∃ n : ℕ, 0 < (κ ^ n) s {y}

/-- Expected first hitting time of a set `A` starting from `s₀` under Markov kernel `κ`. -/
def ProbabilityTheory.Kernel.meanSetHittingTime {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (A : Set S) (s₀ : S) : ℝ≥0∞ :=
  ∫⁻ ω, ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) A 0 ω)
    ∂TauCeti.Probability.markovChainLaw (Measure.dirac s₀) κ

/-- Absorbing states of a stochastic matrix coincide with absorbing states of its kernel. -/
theorem Matrix.isAbsorbingState_iff_toKernel {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (s : S) :
    P.IsAbsorbingState s ↔
      (Matrix.rowStochastic.toKernel hP.toRowStochastic).IsAbsorbingState s := by
  rw [Matrix.isAbsorbingState_iff, ProbabilityTheory.Kernel.IsAbsorbingState,
    Matrix.rowStochastic.toKernel_apply_singleton]
  have hval : (hP.toRowStochastic.val s s : ℝ) = P s s := rfl
  rw [← ENNReal.coe_one, ENNReal.coe_inj, ← NNReal.coe_inj, NNReal.coe_one, hval]

private lemma pow_toRowStochastic_val {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (n : ℕ) (i j : S) :
    ((hP.toRowStochastic ^ n).val i j : ℝ) = (P ^ n) i j := by
  induction n generalizing i j with
  | zero =>
    by_cases h : i = j <;> simp [h]
  | succ n ih =>
    rw [pow_succ, pow_succ, Submonoid.coe_mul, Matrix.mul_apply, Matrix.mul_apply, NNReal.coe_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [NNReal.coe_mul, ih i k]; rfl

/-- The Markov kernel associated to an absorbing transition matrix is an absorbing chain. -/
theorem Matrix.IsAbsorbingChain.isAbsorbingChain_toKernel {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Matrix S S ℝ} (hP : P.IsAbsorbingChain) :
    (Matrix.rowStochastic.toKernel hP.isStochastic.toRowStochastic).IsAbsorbingChain := by
  refine ⟨inferInstance, fun s ↦ ?_⟩
  obtain ⟨y, hy, n, hn⟩ := hP.reaches_absorbing s
  refine ⟨y, (Matrix.isAbsorbingState_iff_toKernel hP.isStochastic y).mp hy, n, ?_⟩
  rw [← Matrix.rowStochastic.toKernel_pow, Matrix.rowStochastic.toKernel_apply_singleton]
  have hpos : (0 : ℝ≥0) < (hP.isStochastic.toRowStochastic ^ n).val s y := by
    exact_mod_cast (pow_toRowStochastic_val hP.isStochastic n s y).symm ▸ hn
  exact_mod_cast hpos

private lemma isAbsorbingState_eq_dirac {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ] {y : S}
    (hy : κ.IsAbsorbingState y) : κ y = Measure.dirac y := by
  apply Measure.ext fun B hB ↦ ?_
  by_cases h : y ∈ B
  · rw [Measure.dirac_apply' _ hB, Set.indicator_of_mem h]
    exact le_antisymm prob_le_one (hy.symm.le.trans (measure_mono (Set.singleton_subset_iff.mpr h)))
  · rw [Measure.dirac_apply' _ hB, Set.indicator_of_notMem h]
    have hsub : B ⊆ ({y} : Set S)ᶜ := Set.subset_compl_singleton_iff.mpr h
    have hcompl : κ y ({y} : Set S)ᶜ = 0 := by
      rw [prob_compl_eq_one_sub (measurableSet_singleton y), hy, tsub_self]
    exact le_antisymm ((measure_mono hsub).trans_eq hcompl) zero_le

private lemma isAbsorbingState_pow_eq_dirac {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ] {y : S}
    (hy : κ.IsAbsorbingState y) (n : ℕ) : (κ ^ n) y = Measure.dirac y := by
  induction n with
  | zero => rw [pow_zero, Kernel.one_def, Kernel.id_apply]
  | succ n ih =>
    rw [Nat.add_comm n 1, Kernel.pow_add _ 1 n, pow_one, Kernel.comp_apply, ih,
      Measure.dirac_bind κ.measurable, isAbsorbingState_eq_dirac hy]

private lemma eq_of_isAbsorbingState_of_reaches {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ] {y z : S}
    (hy : κ.IsAbsorbingState y) (hreach : κ.Reaches y z) : z = y := by
  obtain ⟨n, hn⟩ := (Kernel.reaches_def y z).mp hreach
  rw [isAbsorbingState_pow_eq_dirac hy n, Measure.dirac_apply' _ (measurableSet_singleton z)] at hn
  by_contra hne
  simp [Set.mem_singleton_iff, Ne.symm hne] at hn

/-- Almost every trajectory of a finite absorbing Markov kernel enters an absorbing state in
finite time and remains there permanently. -/
theorem ProbabilityTheory.Kernel.ae_eventually_isAbsorbingState_of_isAbsorbingChain
    {S : Type*} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] (hchain : κ.IsAbsorbingChain) (ν : Measure S) :
    ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw ν κ,
      ∃ N : ℕ, κ.IsAbsorbingState (ω N) ∧ ∀ n : ℕ, N ≤ n → ω n = ω N := by
  let A : Set S := {y | κ.IsAbsorbingState y}
  have hA : MeasurableSet A := A.to_countable.measurableSet
  have hreach : ∀ x : S, ∃ n : ℕ, 0 < (κ ^ n) x A := fun x ↦ by
    obtain ⟨y, hy, n, hn⟩ := hchain.reaches_absorbing x
    exact ⟨n, lt_of_lt_of_le hn (measure_mono (Set.singleton_subset_iff.mpr hy))⟩
  filter_upwards [κ.ae_hittingAfter_ne_top_of_finite hA hreach ν, κ.ae_forall_reaches ν]
    with ω hhit hre
  have hex : ∃ N : ℕ, ω N ∈ A := by
    by_contra hall
    push Not at hall
    exact hhit (hittingAfter_eq_top_iff.mpr fun n _ ↦ hall n)
  obtain ⟨N, hN⟩ := hex
  exact ⟨N, hN, fun n hn ↦ eq_of_isAbsorbingState_of_reaches hN (hre N n hn)⟩

private lemma hittingAfter_gt_iff_forall_notMem {S : Type*} {A : Set S} {n : ℕ} {ω : ℕ → S} :
    (n : WithTop ℕ) < hittingAfter (fun k ω ↦ ω k) A 0 ω ↔ ∀ j ≤ n, ω j ∉ A := by
  constructor
  · intro hlt j hj hmem
    have hle : hittingAfter (fun k ω ↦ ω k) A 0 ω ≤ (j : WithTop ℕ) :=
      hittingAfter_le_of_mem (Nat.zero_le j) hmem
    exact not_lt_of_ge (hle.trans (WithTop.coe_le_coe.mpr hj)) hlt
  · intro hall
    by_contra hle
    rw [not_lt] at hle
    have hne : hittingAfter (fun k ω ↦ ω k) A 0 ω ≠ ⊤ :=
      ne_top_of_le_ne_top (WithTop.coe_ne_top) hle
    obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp hne
    have hmem : ω j ∈ A := by
      have hm := hittingAfter_mem_set (u := fun k (ω : ℕ → S) ↦ ω k) (s := A) (n := 0) (ω := ω)
        (by
          by_contra hne'
          exact hne (hittingAfter_eq_top_iff.mpr fun k _ ↦ by
            intro hk; exact hne' ⟨k, Nat.zero_le k, hk⟩))
      rw [← hj] at hm
      exact hm
    exact hall j (WithTop.coe_le_coe.mp (hj.symm ▸ hle)) hmem

/-- Every state of a finite absorbing Markov kernel has finite expected absorption time. -/
theorem ProbabilityTheory.Kernel.meanSetHittingTime_ne_top_of_isAbsorbingChain
    {S : Type*} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] (hchain : κ.IsAbsorbingChain) (s₀ : S) :
    κ.meanSetHittingTime {y | κ.IsAbsorbingState y} s₀ ≠ ⊤ := by
  have : Fintype S := Fintype.ofFinite S
  let A : Set S := {y | κ.IsAbsorbingState y}
  have hA : MeasurableSet A := A.to_countable.measurableSet
  have hmono_step : ∀ x k, (κ ^ k) x A ≤ (κ ^ (k + 1)) x A := fun x k ↦ by
    rw [Nat.add_comm k 1, Kernel.pow_add, pow_one, Kernel.comp_apply' _ _ _ hA]
    calc (κ ^ k) x A = ∫⁻ y, A.indicator 1 y ∂(κ ^ k) x := by
          rw [lintegral_indicator_one hA]
      _ ≤ ∫⁻ y, κ y A ∂(κ ^ k) x := lintegral_mono fun y ↦ by
          by_cases hy : y ∈ A
          · simp [hy, isAbsorbingState_eq_dirac hy, Measure.dirac_apply' _ hA]
          · rw [Set.indicator_of_notMem hy]; exact zero_le
  have hmono : ∀ x {k m}, k ≤ m → (κ ^ k) x A ≤ (κ ^ m) x A := fun x k m hkm ↦ by
    induction hkm with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (hmono_step x _)
  have hreach : ∀ x : S, ∃ n : ℕ, 0 < (κ ^ n) x A := fun x ↦ by
    obtain ⟨y, hy, n, hn⟩ := hchain.reaches_absorbing x
    exact ⟨n, lt_of_lt_of_le hn (measure_mono (Set.singleton_subset_iff.mpr hy))⟩
  let nx : S → ℕ := fun x ↦ (hreach x).choose
  let M : ℕ := max (Finset.univ.sup nx) 1
  have hMpos : 0 < M := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
  have hMpos_reach : ∀ x : S, 0 < (κ ^ M) x A := fun x ↦
    lt_of_lt_of_le (hreach x).choose_spec
      (hmono x ((Finset.le_sup (f := nx) (Finset.mem_univ x)).trans (le_max_left _ _)))
  have hne : (Finset.univ : Finset S).Nonempty := ⟨s₀, Finset.mem_univ s₀⟩
  let q : ℝ≥0∞ := Finset.univ.sup' hne fun x ↦ (κ ^ M) x Aᶜ
  have hq_le : ∀ x : S, (κ ^ M) x Aᶜ ≤ q := fun x ↦
    Finset.le_sup' (fun x ↦ (κ ^ M) x Aᶜ) (Finset.mem_univ x)
  have hq_lt : q < 1 := by
    refine (Finset.sup'_lt_iff hne).mpr fun x _ ↦ ?_
    rw [prob_compl_eq_one_sub hA]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (hMpos_reach x).ne'
  let τ : (ℕ → S) → WithTop ℕ := hittingAfter (fun k ω ↦ ω k) A 0
  have hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) τ :=
    Filtration.adapted_piLE.isStoppingTime_hittingAfter hA
  have hmeas : ∀ n : ℕ, MeasurableSet {ω : ℕ → S | (n : WithTop ℕ) < τ ω} := fun n ↦
    Filtration.le _ n _ (hτ.measurableSet_gt n)
  have hzero_of_mem : ∀ n : ℕ, ∀ y ∈ A,
      TauCeti.Probability.markovChainLaw (Measure.dirac y) κ
        {ω | (n : WithTop ℕ) < τ ω} = 0 := fun n y hy ↦ by
    have hsub : {ω : ℕ → S | (n : WithTop ℕ) < τ ω} ⊆ (fun ω : ℕ → S ↦ ω 0) ⁻¹' Aᶜ := by
      intro ω hω
      exact hittingAfter_gt_iff_forall_notMem.mp hω 0 (Nat.zero_le n)
    refine le_antisymm ((measure_mono hsub).trans_eq ?_) zero_le
    rw [← Measure.map_apply (measurable_pi_apply 0) hA.compl,
      ← Kernel.markovChainKernel_apply, ← Kernel.map_apply _ (measurable_pi_apply 0),
      Kernel.markovChainKernel_map_eval]
    simp [Kernel.one_def, Kernel.id_apply, hA, hy]
  have htail : ∀ k : ℕ, ∀ x : S,
      TauCeti.Probability.markovChainLaw (Measure.dirac x) κ
        {ω | ((k * M : ℕ) : WithTop ℕ) < τ ω} ≤ q ^ k := by
    intro k
    induction k with
    | zero => intro x; simpa using (prob_le_one (μ := TauCeti.Probability.markovChainLaw
        (Measure.dirac x) κ))
    | succ k ih =>
      intro x
      let Bk : Set (ℕ → S) := {ω | ((k * M : ℕ) : WithTop ℕ) < τ ω}
      have hsub : {ω : ℕ → S | (((k + 1) * M : ℕ) : WithTop ℕ) < τ ω} ⊆
          (TauCeti.Probability.shift S)^[M] ⁻¹' Bk := by
        intro ω hω
        rw [Set.mem_preimage]
        refine hittingAfter_gt_iff_forall_notMem.mpr fun j hj ↦ ?_
        have hstep := hittingAfter_gt_iff_forall_notMem.mp hω (j + M) (by
          rw [Nat.add_mul, one_mul]; exact Nat.add_le_add_right hj M)
        simpa [TauCeti.Probability.shift_iterate_apply] using hstep
      calc TauCeti.Probability.markovChainLaw (Measure.dirac x) κ
            {ω | (((k + 1) * M : ℕ) : WithTop ℕ) < τ ω}
          ≤ TauCeti.Probability.markovChainLaw (Measure.dirac x) κ
              ((TauCeti.Probability.shift S)^[M] ⁻¹' Bk) := measure_mono hsub
        _ = ∫⁻ y, TauCeti.Probability.markovChainLaw (Measure.dirac y) κ Bk ∂(κ ^ M) x := by
            rw [← Measure.map_apply (TauCeti.Probability.measurable_shift_iterate M)
                (hmeas (k * M)),
              Measure.markovChainLaw_map_shift_iterate, Measure.dirac_bind (Kernel.measurable _),
              Measure.markovChainLaw_eq_comp,
              Measure.bind_apply (hmeas (k * M)) (Kernel.aemeasurable _)]
            simp only [Kernel.markovChainKernel_apply]
            rfl
        _ ≤ ∫⁻ y, Aᶜ.indicator (fun _ ↦ q ^ k) y ∂(κ ^ M) x := lintegral_mono fun y ↦ by
            by_cases hy : y ∈ A
            · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy),
                hzero_of_mem (k * M) y hy]
            · rw [Set.indicator_of_mem hy]; exact ih y
        _ = q ^ k * (κ ^ M) x Aᶜ := by rw [lintegral_indicator_const hA.compl]
        _ ≤ q ^ k * q := mul_le_mul' le_rfl (hq_le x)
        _ = q ^ (k + 1) := by rw [pow_succ]
  have htsum : κ.meanSetHittingTime A s₀ =
      ∑' n : ℕ, TauCeti.Probability.markovChainLaw (Measure.dirac s₀) κ
        {ω | (n : WithTop ℕ) < τ ω} :=
    lintegral_enat_eq_tsum _ hmeas
  rw [htsum]
  let e : ℕ × Fin M ≃ ℕ :=
    { toFun := fun p ↦ p.1 * M + p.2.val
      invFun := fun n ↦ (n / M, ⟨n % M, Nat.mod_lt n hMpos⟩)
      left_inv := fun ⟨k, ⟨r, hr⟩⟩ ↦ by
        ext
        · dsimp only
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hMpos, Nat.div_eq_of_lt hr, zero_add]
        · dsimp only
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
      right_inv := fun n ↦ by dsimp only; rw [mul_comm, Nat.div_add_mod] }
  have hle : ∑' n : ℕ, TauCeti.Probability.markovChainLaw (Measure.dirac s₀) κ
        {ω | (n : WithTop ℕ) < τ ω} ≤ (M : ℝ≥0∞) * (1 - q)⁻¹ := by
    calc ∑' n : ℕ, TauCeti.Probability.markovChainLaw (Measure.dirac s₀) κ
          {ω | (n : WithTop ℕ) < τ ω}
        ≤ ∑' n : ℕ, q ^ (n / M) := tsum_le_tsum fun n ↦ by
          refine (measure_mono fun ω hω ↦ ?_).trans (htail (n / M) s₀)
          exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr (Nat.div_mul_le_self n M)) hω
      _ = ∑' p : ℕ × Fin M, q ^ (e p / M) := (Equiv.tsum_eq e fun n ↦ q ^ (n / M)).symm
      _ = ∑' p : ℕ × Fin M, q ^ p.1 := by
          refine tsum_congr fun ⟨k, ⟨r, hr⟩⟩ ↦ ?_
          congr 1
          change (k * M + r) / M = k
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hMpos, Nat.div_eq_of_lt hr, zero_add]
      _ = ∑' k : ℕ, ∑' _ : Fin M, q ^ k := tsum_prod (f := fun (k : ℕ) (_ : Fin M) ↦ q ^ k)
      _ = ∑' k : ℕ, (M : ℝ≥0∞) * q ^ k := by
          refine tsum_congr fun k ↦ ?_
          rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (M : ℝ≥0∞) * ∑' k : ℕ, q ^ k := ENNReal.tsum_mul_left
      _ = (M : ℝ≥0∞) * (1 - q)⁻¹ := by rw [ENNReal.tsum_geometric]
  have hfin : (M : ℝ≥0∞) * (1 - q)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top M)
      (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hq_lt).ne')
  exact ne_top_of_le_ne_top hfin hle

end

end

end AbsorbingMarkovCompat

namespace Papers.arxiv_2403_10938

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix Topology

/-! ### 1. Signed Social Graph, Pair-Connection Counts, and Regular Graph Identities -/

section SocialGraph
variable {V : Type*}

/-- Number of cooperators under strategy assignment `σ : V → Strategy`. -/
def cooperatorCount [Fintype V] (σ : V → Strategy) : ℕ :=
  (Finset.univ.filter fun v ↦ σ v = .cooperator).card
theorem cooperatorCount_def [Fintype V] (σ : V → Strategy) :
    cooperatorCount σ = (Finset.univ.filter fun v ↦ σ v = .cooperator).card := by rfl

/-- Number of defectors under strategy assignment `σ : V → Strategy`. -/
def defectorCount [Fintype V] (σ : V → Strategy) : ℕ :=
  (Finset.univ.filter fun v ↦ σ v = .defector).card
theorem defectorCount_def [Fintype V] (σ : V → Strategy) :
    defectorCount σ = (Finset.univ.filter fun v ↦ σ v = .defector).card := by rfl

/-- The counts of cooperators and defectors partition the vertex set. -/
theorem cooperatorCount_add_defectorCount [Fintype V] (σ : V → Strategy) :
    cooperatorCount σ + defectorCount σ = Fintype.card V := by
  rw [cooperatorCount_def, defectorCount_def,
    show Finset.univ.filter (fun v ↦ σ v = .defector) =
      Finset.univ.filter (fun v ↦ ¬ σ v = .cooperator) by ext v; cases h : σ v <;> simp [h],
    Finset.card_filter_add_card_filter_not, Finset.card_univ]

/-- Fraction of cooperators `x = n / N` under strategy assignment `σ`. -/
def cooperatorFrac [Fintype V] (σ : V → Strategy) : ℝ :=
  (cooperatorCount σ : ℝ) / Fintype.card V
theorem cooperatorFrac_def [Fintype V] (σ : V → Strategy) :
    cooperatorFrac σ = (cooperatorCount σ : ℝ) / Fintype.card V := by rfl

/-- The cooperator fraction lies in `[0, 1]`. -/
theorem cooperatorFrac_mem_Icc [Fintype V] (σ : V → Strategy) :
    0 ≤ cooperatorFrac σ ∧ cooperatorFrac σ ≤ 1 := by
  rw [cooperatorFrac_def]; refine ⟨by positivity, ?_⟩
  rcases isEmpty_or_nonempty V with _ | _
  · simp [Fintype.card_eq_zero]
  · rw [div_le_one (Nat.cast_pos.mpr Fintype.card_pos)]
    exact_mod_cast (Nat.le_add_right _ (defectorCount σ)).trans_eq
      (cooperatorCount_add_defectorCount σ)

/-- Pair-connection type of an undirected vertex pair `e : Sym2 V`. -/
def edgePairType (σ : V → Strategy) (sgn : Sym2 V → Graph.Sign) (e : Sym2 V) : PairType :=
  Sym2.lift ⟨fun u v ↦ PairType.classify (σ u) (sgn s(u, v)) (σ v),
    fun _ _ ↦ by dsimp only; rw [Sym2.eq_swap, PairType.classify_comm]⟩ e
theorem edgePairType_def (σ : V → Strategy) (sgn : Sym2 V → Graph.Sign) (e : Sym2 V) :
    edgePairType σ sgn e = Sym2.lift ⟨fun u v ↦ PairType.classify (σ u) (sgn s(u, v)) (σ v),
      fun _ _ ↦ by dsimp only; rw [Sym2.eq_swap, PairType.classify_comm]⟩ e := by rfl
@[simp] theorem edgePairType_mk (σ : V → Strategy) (sgn : Sym2 V → Graph.Sign) (u v : V) :
    edgePairType σ sgn s(u, v) = PairType.classify (σ u) (sgn s(u, v)) (σ v) := by rfl

/-- Number of edges in `G` having pair-connection type `p`. -/
def pairCount [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : V → Strategy) (sgn : Sym2 V → Graph.Sign) (p : PairType) : ℕ :=
  (G.edgeFinset.filter fun e ↦ edgePairType σ sgn e = p).card
theorem pairCount_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : V → Strategy) (sgn : Sym2 V → Graph.Sign) (p : PairType) :
    pairCount G σ sgn p = (G.edgeFinset.filter fun e ↦ edgePairType σ sgn e = p).card := by rfl

/-- Sum of `pairCount` across all six pair-connection types equals `G.edgeFinset.card`. -/
theorem sum_pairCount [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : V → Strategy) (sgn : Sym2 V → Graph.Sign) :
    ∑ p : PairType, pairCount G σ sgn p = G.edgeFinset.card := by
  simp only [pairCount_def]
  exact (Finset.card_eq_sum_card_fiberwise (f := edgePairType σ sgn)
    (s := G.edgeFinset) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm

/-- Empirical pair-connection density `ρ_p = L_p / L` on `G`. -/
def pairDensity [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : V → Strategy) (sgn : Sym2 V → Graph.Sign) (p : PairType) : ℝ :=
  (pairCount G σ sgn p : ℝ) / G.edgeFinset.card
theorem pairDensity_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : V → Strategy) (sgn : Sym2 V → Graph.Sign) (p : PairType) :
    pairDensity G σ sgn p = (pairCount G σ sgn p : ℝ) / G.edgeFinset.card := by rfl

/-- Whenever `G` has at least one edge, `pairDensity G σ sgn` lies in the 5-simplex. -/
theorem pairDensity_mem_densitySimplex [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : V → Strategy) (sgn : Sym2 V → Graph.Sign)
    (hE : G.edgeFinset.Nonempty) : pairDensity G σ sgn ∈ densitySimplex := by
  rw [mem_densitySimplex_iff]; refine ⟨fun p ↦ by rw [pairDensity_def]; positivity, ?_⟩
  simp only [pairDensity_def, ← Finset.sum_div]
  rw [(by exact_mod_cast sum_pairCount G σ sgn :
    (∑ p : PairType, (pairCount G σ sgn p : ℝ)) = G.edgeFinset.card),
    div_self (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hE).ne')]

/-- View a simple graph `G` with edge signs `sgn` as a `SignedGraph V (Sym2 V)`. -/
def toSignedGraph (G : SimpleGraph V) (sgn : Sym2 V → Graph.Sign) : SignedGraph V (Sym2 V) :=
  ⟨Graph.ofSimpleGraph G, sgn⟩
theorem toSignedGraph_def (G : SimpleGraph V) (sgn : Sym2 V → Graph.Sign) :
    toSignedGraph G sgn = ⟨Graph.ofSimpleGraph G, sgn⟩ := by rfl
@[simp] theorem toSignedGraph_graph (G : SimpleGraph V) (sgn : Sym2 V → Graph.Sign) :
    (toSignedGraph G sgn).graph = Graph.ofSimpleGraph G := by rfl
@[simp] theorem toSignedGraph_sign (G : SimpleGraph V) (sgn : Sym2 V → Graph.Sign) :
    (toSignedGraph G sgn).sign = sgn := by rfl
theorem toSignedGraph_vertexSet (G : SimpleGraph V) (sgn : Sym2 V → Graph.Sign) :
    (toSignedGraph G sgn).graph.vertexSet = Set.univ := by rw [toSignedGraph_graph]; rfl

/-- Every edge has a positive pair-connection iff strategies match precisely on `.pos` links. -/
theorem isSociallySatisfied_iff_noNegPairs [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : V → Strategy) (sgn : Sym2 V → Graph.Sign) :
    (∀ e ∈ G.edgeFinset, (edgePairType σ sgn e).IsPositive) ↔
      (∀ e ∈ G.edgeFinset, ∀ u v : V, s(u, v) = e → (σ u = σ v ↔ sgn e = .pos)) := by
  refine ⟨fun h e he u v huv ↦ ?_, fun h e he ↦ ?_⟩
  · have hp := h e he; rw [← huv, edgePairType_mk] at hp; rw [← huv]
    cases hu : σ u <;> cases hv : σ v <;> cases hs : sgn s(u, v) <;> simp [hu, hv, hs] at hp ⊢
  · induction e using Sym2.ind with | _ u v =>
    have hiff := h s(u, v) he u v rfl; rw [edgePairType_mk]
    cases hu : σ u <;> cases hv : σ v <;> cases hs : sgn s(u, v) <;> simp [hu, hv, hs] at hiff ⊢

/-- Two-cluster vertex partition induced by `σ` when both cooperators and defectors appear. -/
def strategyPartition [Fintype V] (σ : V → Strategy) (hC : 0 < cooperatorCount σ)
    (hD : 0 < defectorCount σ) : Partition (Set.univ : Set V) where
  parts := {{v : V | σ v = .cooperator}, {v : V | σ v = .defector}}
  sSupIndep' := Set.PairwiseDisjoint.sSupIndep fun A hA B hB hAB ↦ by
    have hd : ∀ {a b : Strategy}, a ≠ b → Disjoint {v | σ v = a} {v | σ v = b} :=
      fun h ↦ Set.disjoint_left.mpr fun v (h1 : σ v = _) (h2 : σ v = _) ↦ h (h1.symm.trans h2)
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;>
      first | exact absurd rfl hAB | exact hd (by decide)
  bot_notMem' := by
    rw [cooperatorCount_def, Finset.card_pos] at hC
    rw [defectorCount_def, Finset.card_pos] at hD
    rintro (h | h) <;> [obtain ⟨v, hv⟩ := hC; obtain ⟨v, hv⟩ := hD] <;>
      exact absurd (Finset.mem_filter.mp hv).2 fun (hσ : v ∈ {w | σ w = _}) ↦ by
        rw [← h] at hσ; exact hσ
  sSup_eq' := by
    rw [Set.sSup_eq_sUnion, Set.sUnion_pair]; ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; cases σ v <;> simp
theorem strategyPartition_mem_iff [Fintype V] (σ : V → Strategy) (hC : 0 < cooperatorCount σ)
    (hD : 0 < defectorCount σ) (t : Set V) :
    t ∈ strategyPartition σ hC hD ↔
      t = {v : V | σ v = .cooperator} ∨ t = {v : V | σ v = .defector} := by rfl

/-- Two vertices lie in the same part of `strategyPartition σ hC hD` iff they share a strategy. -/
theorem strategyPartition_rel_iff [Fintype V] (σ : V → Strategy) (hC : 0 < cooperatorCount σ)
    (hD : 0 < defectorCount σ) (u v : V) :
    (strategyPartition σ hC hD).Rel u v ↔ σ u = σ v := by
  refine ⟨fun ⟨t, ht, hu, hv⟩ ↦ ?_, fun huv ↦ ?_⟩
  · rcases (strategyPartition_mem_iff σ hC hD t).mp ht with rfl | rfl <;> exact hu.trans hv.symm
  · cases hsu : σ u <;>
      exact ⟨{w | σ w = _}, (strategyPartition_mem_iff _ _ _ _).mpr (by simp),
        hsu, huv.symm.trans hsu⟩

/-- `strategyPartition` is a clustering of `toSignedGraph G sgn` iff every edge is positive. -/
theorem isClustering_strategyPartition_iff [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : V → Strategy) (sgn : Sym2 V → Graph.Sign)
    (hC : 0 < cooperatorCount σ) (hD : 0 < defectorCount σ) :
    (toSignedGraph G sgn).IsClustering
        ((strategyPartition σ hC hD).copy (toSignedGraph_vertexSet G sgn).symm) ↔
      ∀ e ∈ G.edgeFinset, (edgePairType σ sgn e).IsPositive := by
  rw [SignedGraph.isClustering_iff_forall_isLink, isSociallySatisfied_iff_noNegPairs]
  have hrel : ∀ u v : V, ((strategyPartition σ hC hD).copy
      (toSignedGraph_vertexSet G sgn).symm).Rel u v ↔ σ u = σ v := fun u v ↦ by
    rw [← strategyPartition_rel_iff σ hC hD u v]
    exact exists_congr fun _ ↦ and_congr_left fun _ ↦
      Partition.mem_copy_iff (toSignedGraph_vertexSet G sgn).symm
  simp only [toSignedGraph_graph, toSignedGraph_sign, Graph.ofSimpleGraph_isLink,
    SimpleGraph.mem_edgeFinset, hrel]
  exact ⟨fun h e he u v huv ↦ (h ⟨huv.symm, he⟩).symm,
    fun h e u v ⟨h1, he⟩ ↦ (h e he u v h1.symm).symm⟩

private lemma twice_edges_of_isRegular [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    2 * G.edgeFinset.card = k * Fintype.card V := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp_rw [hreg.degree_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm _ k]
    at hsum; exact hsum.symm

private def coopWeight : PairType → ℕ | .a | .b => 2 | .e | .f => 1 | .c | .d => 0

private lemma coopWeight_edgePairType_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : V → Strategy) (sgn : Sym2 V → Graph.Sign) {e : Sym2 V}
    (he : e ∈ G.edgeFinset) :
    ∑ v ∈ Finset.univ.filter (fun v ↦ σ v = .cooperator), (if v ∈ e then 1 else 0) =
      coopWeight (edgePairType σ sgn e) := by
  classical induction e using Sym2.ind with | _ u v =>
  have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp (G.not_isDiag_of_mem_edgeFinset he)
  simp_rw [show ∀ x : V, (if x ∈ s(u, v) then 1 else 0) =
      (if x = u then 1 else 0) + (if x = v then 1 else 0) from fun x ↦ by
      by_cases hxu : x = u <;> by_cases hxv : x = v <;>
        simp [Sym2.mem_iff, hxu, hxv, huv, huv.symm],
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and,
    edgePairType_mk]
  cases σ u <;> cases σ v <;> cases sgn s(u, v) <;> simp [coopWeight]

private lemma sum_edgePairType {M : Type*} [Fintype V] [Semiring M]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → Strategy) (sgn : Sym2 V → Graph.Sign)
    (w : PairType → M) :
    ∑ ed ∈ G.edgeFinset, w (edgePairType σ sgn ed) =
      ∑ p : PairType, (pairCount G σ sgn p : M) * w p := by
  classical
  have h1 : ∀ ed ∈ G.edgeFinset, w (edgePairType σ sgn ed) =
      ∑ p : PairType, if edgePairType σ sgn ed = p then w p else 0 := fun ed _ ↦ by simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, pairCount_def]

/-- Exact finite regular-graph density identity: on any nonempty finite `k`-regular graph with
`k > 0`, `pairDensity G σ sgn` lies on the simplex and recovers vertex fractions. -/
theorem cooperatorDensity_pairDensity_of_isRegular [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (hk : 0 < k) (σ : V → Strategy) (sgn : Sym2 V → Graph.Sign) :
    0 < G.edgeFinset.card ∧ pairDensity G σ sgn ∈ densitySimplex ∧
      cooperatorDensity (pairDensity G σ sgn) = cooperatorFrac σ ∧
      defectorDensity (pairDensity G σ sgn) = 1 - cooperatorFrac σ := by
  have h2E := twice_edges_of_isRegular hreg
  have hEpos : 0 < G.edgeFinset.card :=
    by have : 0 < k * Fintype.card V := Nat.mul_pos hk Fintype.card_pos; omega
  have hsimp := pairDensity_mem_densitySimplex G σ sgn (Finset.card_pos.mp hEpos)
  have hdegC : k * cooperatorCount σ = 2 * (pairCount G σ sgn .a + pairCount G σ sgn .b) +
      (pairCount G σ sgn .e + pairCount G σ sgn .f) := by
    let _ : DecidableEq V := Classical.decEq V
    have h1 : k * cooperatorCount σ = ∑ v ∈ Finset.univ.filter (fun v ↦ σ v = .cooperator),
        ∑ ed ∈ G.edgeFinset, (if v ∈ ed then 1 else 0) := by
      rw [cooperatorCount_def, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun v _ ↦ by
        rw [← hreg.degree_eq v, ← G.card_incidenceFinset_eq_degree,
          SimpleGraph.incidenceFinset_eq_filter, Finset.card_filter]
    rw [h1, Finset.sum_comm, Finset.sum_congr rfl fun _ h ↦ coopWeight_edgePairType_eq G σ sgn h,
      sum_edgePairType, show (Finset.univ : Finset PairType) = {.a, .b, .c, .d, .e, .f} from rfl]
    simp [Finset.sum_insert, coopWeight]; ring
  have hcoop : cooperatorDensity (pairDensity G σ sgn) = cooperatorFrac σ := by
    simp only [cooperatorDensity_def, cooperatorFrac_def, pairDensity_def]
    field_simp [Nat.cast_ne_zero.mpr Fintype.card_pos.ne', Nat.cast_ne_zero.mpr hEpos.ne']
    have h2ER : (2 : ℝ) * G.edgeFinset.card = k * Fintype.card V := by exact_mod_cast h2E
    have hdegCR : (k : ℝ) * cooperatorCount σ =
        2 * (pairCount G σ sgn .a + pairCount G σ sgn .b) +
          (pairCount G σ sgn .e + pairCount G σ sgn .f) := by exact_mod_cast hdegC
    linear_combination -(Fintype.card V : ℝ) * hdegCR - (cooperatorCount σ : ℝ) * h2ER
  exact ⟨hEpos, hsimp, hcoop, by linarith [cooperatorDensity_add_defectorDensity_eq_one hsimp]⟩

end SocialGraph

/-! ### 2. Erdős–Rényi Expected Pair-Connection Laws -/

section ErdosRenyiPairs
variable {V : Type*}

/-- Under `erdosRenyiMeasure V p`, distinct `{u, v}` is adjacent with probability `(p : ℝ)`. -/
theorem erdosRenyi_adj_prob [Fintype V] (p : unitInterval) {u v : V} (huv : u ≠ v) :
    (erdosRenyiMeasure V p).real {G : SimpleGraph V | G.Adj u v} = (p : ℝ) := by
  classical
  have hset : {G : SimpleGraph V | G.Adj u v} =
      {G : SimpleGraph V | G.IsClique ({u, v} : Finset V)} := by
    ext G; simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton,
      SimpleGraph.isClique_iff, Set.Pairwise]
    refine ⟨fun hadj x hx y hy hxy ↦ ?_, fun hcl ↦ hcl (by simp) (by simp) huv⟩
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact absurd rfl hxy | exact hadj | exact hadj.symm
  rw [hset, erdosRenyiMeasure_real_isClique, Finset.card_pair huv]; norm_num

/-- Under `erdosRenyiMeasure V p`, any non-diagonal pair `e` is an edge with probability `p`. -/
theorem erdosRenyi_mem_edgeSet_prob [Fintype V] (p : unitInterval) {e : Sym2 V} (he : ¬ e.IsDiag) :
    (erdosRenyiMeasure V p).real {G : SimpleGraph V | e ∈ G.edgeSet} = (p : ℝ) := by
  induction e using Sym2.ind with | _ u v =>
    simpa [SimpleGraph.mem_edgeSet] using erdosRenyi_adj_prob p (Sym2.mk_isDiag_iff.not.mp he)

/-- Expected number of intra-group edges `n * (n - 1) / 2 * p` in `G(V, p)`. -/
def expIntraEdges (n : ℕ) (p : unitInterval) : ℝ := (n : ℝ) * ((n : ℝ) - 1) / 2 * (p : ℝ)
theorem expIntraEdges_def (n : ℕ) (p : unitInterval) :
    expIntraEdges n p = (n : ℝ) * ((n : ℝ) - 1) / 2 * (p : ℝ) := by rfl

/-- Expected number of inter-group edges `n * (N - n) * p` in `G(V, p)`. -/
def expInterEdges (n N : ℕ) (p : unitInterval) : ℝ := (n : ℝ) * ((N : ℝ) - (n : ℝ)) * (p : ℝ)
theorem expInterEdges_def (n N : ℕ) (p : unitInterval) :
    expInterEdges n N p = (n : ℝ) * ((N : ℝ) - (n : ℝ)) * (p : ℝ) := by rfl

/-- All non-diagonal unordered pairs with both endpoints in `S`. -/
def intraPairs [Fintype V] [DecidableEq V] (S : Finset V) : Finset (Sym2 V) :=
  Finset.univ.filter fun e ↦ ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ S
theorem intraPairs_def [Fintype V] [DecidableEq V] (S : Finset V) :
    intraPairs S = Finset.univ.filter fun e ↦ ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ S := by rfl

/-- All non-diagonal unordered pairs with one endpoint in `S` and one outside `S`. -/
def interPairs [Fintype V] [DecidableEq V] (S : Finset V) : Finset (Sym2 V) :=
  Finset.univ.filter fun e ↦ ¬ e.IsDiag ∧ (∃ u ∈ e, u ∈ S) ∧ (∃ v ∈ e, v ∉ S)
theorem interPairs_def [Fintype V] [DecidableEq V] (S : Finset V) :
    interPairs S =
      Finset.univ.filter fun e ↦ ¬ e.IsDiag ∧ (∃ u ∈ e, u ∈ S) ∧ (∃ v ∈ e, v ∉ S) := by rfl

/-- Cardinality of `intraPairs S` is `S.card.choose 2`. -/
theorem card_intraPairs [Fintype V] [DecidableEq V] (S : Finset V) :
    (intraPairs S).card = S.card.choose 2 := by
  rw [← Fintype.card_coe S, ← Sym2.card_subtype_not_diag (α := S)]
  refine (Finset.card_bij (fun e _ ↦ e.1.map Subtype.val) ?_ ?_ ?_).symm
  · rintro ⟨e, he⟩ -; induction e using Sym2.ind with | _ u v =>
    simp only [intraPairs_def, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ Sym2.mk_isDiag_iff.not.mp he (Subtype.ext h), fun w hw ↦ ?_⟩
    rcases Sym2.mem_map.mp hw with ⟨x, _, rfl⟩; exact x.2
  · intro _ _ _ _ h; exact Subtype.ext (Sym2.map.injective Subtype.val_injective h)
  · intro e he; rw [intraPairs_def, Finset.mem_filter] at he
    induction e using Sym2.ind with | _ u v =>
    exact ⟨⟨s(⟨u, he.2.2 u (Sym2.mem_mk_left u v)⟩, ⟨v, he.2.2 v (Sym2.mem_mk_right u v)⟩),
      Sym2.mk_isDiag_iff.not.mpr fun h ↦ Sym2.mk_isDiag_iff.not.mp he.2.1 (congrArg Subtype.val h)⟩,
      Finset.mem_univ _, rfl⟩

/-- Cardinality of `interPairs S` is `S.card * (Fintype.card V - S.card)`. -/
theorem card_interPairs [Fintype V] [DecidableEq V] (S : Finset V) :
    (interPairs S).card = S.card * (Fintype.card V - S.card) := by
  rw [← Finset.card_univ (α := V), ← Finset.card_sdiff_of_subset (Finset.subset_univ S),
    ← Finset.card_product]
  refine (Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_).symm
  · rintro ⟨u, v⟩ hp; rcases Finset.mem_product.mp hp with ⟨hu, hv⟩
    have hv' : v ∉ S := (Finset.mem_sdiff.mp hv).2
    simp only [interPairs_def, Finset.mem_filter, Finset.mem_univ, Sym2.mk_isDiag_iff, true_and]
    exact ⟨fun h ↦ hv' (h ▸ hu), ⟨u, Sym2.mem_mk_left u v, hu⟩, ⟨v, Sym2.mem_mk_right u v, hv'⟩⟩
  · rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨h1, _⟩
    · rfl
    · subst h1; exact absurd (Finset.mem_product.mp hp₁).1
        (Finset.mem_sdiff.mp (Finset.mem_product.mp hp₂).2).2
  · intro e he; rw [interPairs_def, Finset.mem_filter] at he
    rcases he.2.2 with ⟨⟨u, hu, huS⟩, ⟨v, hv, hvS⟩⟩
    exact ⟨(u, v), Finset.mem_product.mpr ⟨huS, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩⟩,
      ((Sym2.mem_and_mem_iff (ne_of_mem_of_not_mem huS hvS)).mp ⟨hu, hv⟩).symm⟩

private lemma choose_two_real (k : ℕ) : ((k.choose 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  cases k with | zero => norm_num | succ m =>
    have h2 : (2 : ℝ) * ((m + 1).choose 2 : ℝ) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) := by
      exact_mod_cast (show 2 * (m + 1).choose 2 = (m + 1) * m by
        rw [Nat.choose_two_right, mul_comm]
        exact Nat.div_mul_cancel (Nat.even_mul_pred_self (m + 1)).two_dvd)
    push_cast at h2 ⊢; linarith

/-- Expected number of intra-group edges in `erdosRenyiMeasure V p` equals `expIntraEdges`. -/
theorem sum_erdosRenyi_intraPairs [Fintype V] [DecidableEq V] (S : Finset V) (p : unitInterval) :
    ∑ e ∈ intraPairs S, (erdosRenyiMeasure V p).real {G : SimpleGraph V | e ∈ G.edgeSet} =
      expIntraEdges S.card p := by
  rw [Finset.sum_congr rfl fun e he ↦ erdosRenyi_mem_edgeSet_prob p (Finset.mem_filter.mp he).2.1,
    Finset.sum_const, nsmul_eq_mul, card_intraPairs, choose_two_real, expIntraEdges_def]

/-- Expected number of inter-group edges in `erdosRenyiMeasure V p` equals `expInterEdges`. -/
theorem sum_erdosRenyi_interPairs [Fintype V] [DecidableEq V] (S : Finset V) (p : unitInterval) :
    ∑ e ∈ interPairs S, (erdosRenyiMeasure V p).real {G : SimpleGraph V | e ∈ G.edgeSet} =
      expInterEdges S.card (Fintype.card V) p := by
  rw [Finset.sum_congr rfl fun e he ↦ erdosRenyi_mem_edgeSet_prob p (Finset.mem_filter.mp he).2.1,
    Finset.sum_const, nsmul_eq_mul, card_interPairs, Nat.cast_mul,
    Nat.cast_sub (Finset.card_le_univ S), expInterEdges_def]

/-- Exact finite-`N` Erdős–Rényi pair-connection ratios and sum/marginal identities. -/
theorem expPairRatios_exact {n N : ℕ} (hn : n ≤ N) (hN : 2 ≤ N) {p : unitInterval}
    (hp : 0 < (p : ℝ)) :
    expIntraEdges n p / expIntraEdges N p =
        ((n : ℝ) * ((n : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) ∧
      expIntraEdges (N - n) p / expIntraEdges N p =
        (((N : ℝ) - (n : ℝ)) * ((N : ℝ) - (n : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) ∧
      expInterEdges n N p / expIntraEdges N p =
        (2 * (n : ℝ) * ((N : ℝ) - (n : ℝ))) / ((N : ℝ) * ((N : ℝ) - 1)) ∧
      expIntraEdges n p / expIntraEdges N p + expIntraEdges (N - n) p / expIntraEdges N p +
          expInterEdges n N p / expIntraEdges N p = 1 ∧
      expIntraEdges n p / expIntraEdges N p +
          expInterEdges n N p / expIntraEdges N p / 2 = (n : ℝ) / (N : ℝ) := by
  have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  simp only [expIntraEdges_def, expInterEdges_def, Nat.cast_sub hn]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    field_simp [(by linarith : (N : ℝ) ≠ 0), (by linarith : (N : ℝ) - 1 ≠ 0), hp.ne'] <;> ring

/-- Thermodynamic limit (`N → ∞`) of Erdős–Rényi pair-connection ratios when `n N / N → x`. -/
theorem tendsto_expPairRatios {n : ℕ → ℕ} {p : ℕ → unitInterval} {x : ℝ}
    (hx : Tendsto (fun N ↦ (n N : ℝ) / (N : ℝ)) atTop (nhds x))
    (hn : ∀ᶠ N in atTop, n N ≤ N) (hp : ∀ᶠ N in atTop, 0 < (p N : ℝ)) :
    Tendsto (fun N ↦ expIntraEdges (n N) (p N) / expIntraEdges N (p N)) atTop (nhds (x ^ 2)) ∧
      Tendsto (fun N ↦ expIntraEdges (N - n N) (p N) / expIntraEdges N (p N))
        atTop (nhds ((1 - x) ^ 2)) ∧
      Tendsto (fun N ↦ expInterEdges (n N) N (p N) / expIntraEdges N (p N))
        atTop (nhds (2 * x * (1 - x))) := by
  have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / N) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hden : Tendsto (fun N : ℕ ↦ (1 : ℝ) - 1 / N) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hinv
  have h1x : Tendsto (fun N : ℕ ↦ (1 : ℝ) - (n N : ℝ) / N) atTop (nhds (1 - x)) :=
    tendsto_const_nhds.sub hx
  have mkLim : ∀ {f : ℕ → ℝ} {l : ℝ}, Tendsto f atTop (nhds l) →
      Tendsto (fun N ↦ f N / (1 - 1 / (N : ℝ))) atTop (nhds l) := fun {f l} hf ↦ by
    have hd : Tendsto (fun N ↦ f N / (1 - 1 / (N : ℝ))) atTop (nhds (l / 1)) :=
      hf.div hden one_ne_zero
    rwa [div_one] at hd
  have hcongr := (eventually_ge_atTop 2).and (hn.and hp)
  refine ⟨(mkLim (by simpa [← sq] using (hx.mul (by simpa using hx.sub hinv) :
      Tendsto _ atTop (nhds (x * x))))).congr' (hcongr.mono fun N ⟨hN, hnN, hpN⟩ ↦ ?_),
    (mkLim (by simpa [← sq] using (h1x.mul (by simpa using h1x.sub hinv) :
      Tendsto _ atTop (nhds ((1 - x) * (1 - x)))))).congr'
        (hcongr.mono fun N ⟨hN, hnN, hpN⟩ ↦ ?_),
    (mkLim (((tendsto_const_nhds (x := (2 : ℝ))).mul hx).mul h1x)).congr'
      (hcongr.mono fun N ⟨hN, hnN, hpN⟩ ↦ ?_)⟩ <;>
  · have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    dsimp only
    first | rw [(expPairRatios_exact hnN hN hpN).1]
          | rw [(expPairRatios_exact hnN hN hpN).2.1]
          | rw [(expPairRatios_exact hnN hN hpN).2.2.1]
    field_simp [(by linarith : (N : ℝ) ≠ 0), (by linarith : (N : ℝ) - 1 ≠ 0)]

end ErdosRenyiPairs

/-! ### 3. Microscopic NS, QBS, and EBS Markov Chains -/

section MicroscopicChains

/-- Kronecker indicator `1` if `x = y` and `0` otherwise. -/
def diracInd {α : Type*} (x y : α) : ℝ := by classical exact if x = y then 1 else 0
theorem diracInd_def {α : Type*} (x y : α) :
    diracInd x y = by classical exact if x = y then 1 else 0 := by rfl
@[simp] theorem diracInd_self {α : Type*} (x : α) : diracInd x x = 1 := by
  classical simp [diracInd_def]
theorem diracInd_of_ne {α : Type*} {x y : α} (h : x ≠ y) : diracInd x y = 0 := by
  classical simp [diracInd_def, h]
theorem diracInd_nonneg {α : Type*} (x y : α) : 0 ≤ diracInd x y := by
  classical rw [diracInd_def]; split_ifs <;> norm_num
theorem sum_diracInd {α : Type*} [Fintype α] (y : α) : ∑ x : α, diracInd x y = 1 := by
  classical simp_rw [diracInd_def, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
theorem sum_diracInd_mul {α : Type*} [Fintype α] (y : α) (f : α → ℝ) :
    ∑ x : α, diracInd x y * f x = f y := by
  classical simp_rw [diracInd_def, show ∀ x : α, (if x = y then (1 : ℝ) else 0) * f x =
    if x = y then f x else 0 from fun x ↦ by split_ifs <;> ring, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

private lemma update_ne_self {α β : Type*} [DecidableEq α] {f : α → β} {x : α} {b : β}
    (h : f x ≠ b) : f ≠ Function.update f x b := fun eq ↦ h (by simpa using congrFun eq x)

private lemma cooperatorCount_update {V : Type*} [Fintype V] [DecidableEq V]
    (σ : V → Strategy) (v : V) (s : Strategy) :
    (cooperatorCount (Function.update σ v s) : ℝ) - (cooperatorCount σ : ℝ) =
      (if s = .cooperator then 1 else 0) - (if σ v = .cooperator then 1 else 0) := by
  have hsplit : ∀ τ : V → Strategy, (cooperatorCount τ : ℝ) = (if τ v = .cooperator then 1 else 0) +
      ∑ w ∈ Finset.univ.erase v, if τ w = .cooperator then (1 : ℝ) else 0 := fun τ ↦ by
    rw [cooperatorCount_def, Finset.card_filter,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]; push_cast; rfl
  rw [hsplit (Function.update σ v s), hsplit σ, Function.update_self,
    Finset.sum_congr rfl fun w hw ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]]
  ring

private lemma cooperatorCount_update_lt {V : Type*} [Fintype V] [DecidableEq V]
    {σ : V → Strategy} {v : V} (hv : σ v = .cooperator) :
    cooperatorCount (Function.update σ v .defector) < cooperatorCount σ := by
  have h := cooperatorCount_update σ v .defector; simp [hv] at h
  exact Nat.cast_lt.mp (by linarith :
    (cooperatorCount (Function.update σ v .defector) : ℝ) < cooperatorCount σ)

private lemma defectorCount_update_lt {V : Type*} [Fintype V] [DecidableEq V]
    {σ : V → Strategy} {v : V} (hv : σ v = .defector) :
    defectorCount (Function.update σ v .cooperator) < defectorCount σ := by
  have h := cooperatorCount_update σ v .cooperator; simp [hv] at h
  have hlt := Nat.cast_lt.mp (by linarith :
    (cooperatorCount σ : ℝ) < cooperatorCount (Function.update σ v .cooperator))
  have := cooperatorCount_add_defectorCount σ
  have := cooperatorCount_add_defectorCount (Function.update σ v .cooperator); omega

private lemma edgeAvg_eq_one_iff {ι S : Type*} [Fintype S] (t : Finset ι) (ht : t.Nonempty)
    (K : ι → S → ℝ) (hnn : ∀ i ∈ t, ∀ s, 0 ≤ K i s) (hsum : ∀ i ∈ t, ∑ s : S, K i s = 1)
    (s : S) : (1 / (t.card : ℝ)) * ∑ i ∈ t, K i s = 1 ↔ ∀ i ∈ t, K i s = 1 := by
  have hpos : (0 : ℝ) < t.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ht)
  have hle : ∀ i ∈ t, K i s ≤ 1 := fun i hi ↦
    (Finset.single_le_sum (fun u _ ↦ hnn i hi u) (Finset.mem_univ s)).trans_eq (hsum i hi)
  refine ⟨fun h i hi ↦ ?_, fun h ↦ ?_⟩
  · rw [one_div, inv_mul_eq_iff_eq_mul₀ hpos.ne', mul_one] at h; by_contra hne
    have hlt := Finset.sum_lt_sum hle ⟨i, hi, lt_of_le_of_ne (hle i hi) hne⟩
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hlt; linarith
  · rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, mul_one]; field_simp [hpos.ne']

private lemma regular_edgeKernel_drift {V S : Type*} [Fintype V] [Nonempty V]
    [Fintype S] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hk : 0 < k) (proj : S → V → Strategy)
    (sgn : Sym2 V → Graph.Sign) (K : G.edgeFinset → S → ℝ) (g : PairType → ℝ) (s : S)
    (hK : ∀ e₀ : G.edgeFinset, ∑ s' : S, K e₀ s' *
        ((cooperatorCount (proj s') : ℝ) - (cooperatorCount (proj s) : ℝ)) =
      g (edgePairType (proj s) sgn e₀.1)) :
    (G.edgeFinset.card : ℝ) * ∑ s' : S,
        ((1 / (G.edgeFinset.card : ℝ)) * ∑ e₀ : G.edgeFinset, K e₀ s') *
          (cooperatorFrac (proj s') - cooperatorFrac (proj s)) =
      (k : ℝ) / 2 * ∑ p : PairType, pairDensity G (proj s) sgn p * g p := by
  have h2E := twice_edges_of_isRegular hreg
  have hEpos : 0 < G.edgeFinset.card :=
    by have : 0 < k * Fintype.card V := Nat.mul_pos hk Fintype.card_pos; omega
  have hER : (G.edgeFinset.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hEpos.ne'
  have hVR : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp_rw [cooperatorFrac_def, ← sub_div, mul_assoc, ← Finset.mul_sum, ← mul_assoc]
  rw [mul_one_div_cancel hER, one_mul,
    show (∑ s' : S, (∑ e₀ : G.edgeFinset, K e₀ s') *
        (((cooperatorCount (proj s') : ℝ) - (cooperatorCount (proj s) : ℝ)) / Fintype.card V)) =
      (∑ e₀ : G.edgeFinset, ∑ s' : S, K e₀ s' *
        ((cooperatorCount (proj s') : ℝ) - (cooperatorCount (proj s) : ℝ))) / Fintype.card V
      from by
        simp_rw [Finset.sum_mul, Finset.sum_div]; rw [Finset.sum_comm]; simp_rw [mul_div_assoc]]
  simp_rw [hK, Finset.sum_coe_sort G.edgeFinset (fun ed ↦ g (edgePairType (proj s) sgn ed))]
  rw [sum_edgePairType G (proj s) sgn g, Finset.mul_sum, Finset.sum_div]
  simp_rw [pairDensity_def]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  field_simp [hVR, hER]; linear_combination ((pairCount G (proj s) sgn p : ℝ) * g p) *
    (by exact_mod_cast h2E : (2 : ℝ) * G.edgeFinset.card = k * Fintype.card V)

private lemma exists_absorbing_of_potential {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (Φ : S → ℕ)
    (hstep : ∀ s : S, ¬ P.IsAbsorbingState s → ∃ s' : S, 0 < P s s' ∧ Φ s' < Φ s) :
    P.IsAbsorbingChain := ⟨hP, fun s ↦ by
  have hind : ∀ k : ℕ, ∀ x : S, Φ x = k →
      ∃ y : S, P.IsAbsorbingState y ∧ ∃ n : ℕ, 0 < (P ^ n) x y := fun k ↦ by
    induction k using Nat.strong_induction_on with | ind k ih =>
    intro x rfl; by_cases h : P.IsAbsorbingState x
    · exact ⟨x, h, 0, by simp⟩
    · obtain ⟨x', hpos, hlt⟩ := hstep x h; obtain ⟨y, hy, n, hn⟩ := ih (Φ x') hlt x' rfl
      refine ⟨y, hy, n + 1, ?_⟩; rw [pow_succ', Matrix.mul_apply]
      exact lt_of_lt_of_le (mul_pos hpos hn) (Finset.single_le_sum (fun t _ ↦
        mul_nonneg (hP.nonneg x t) ((Matrix.isStochasticMatrix_pow hP n).nonneg t y))
        (Finset.mem_univ x'))
  exact hind (Φ s) s rfl⟩

private lemma add3_pos_left {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 < a + b + c := by linarith
private lemma add3_pos_mid {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c) :
    0 < a + b + c := by linarith

/-! #### 3A. No-Social (`NS`) Markov Chain (Figure 2A) -/

/-- Transition matrix of the microscopic No-Social (`NS`) Markov chain on `V → Strategy`. -/
def nsTransitionMatrix (V : Type*) [Fintype V] [DecidableEq V] (R' : ℝ) :
    Matrix (V → Strategy) (V → Strategy) ℝ :=
  Matrix.of fun σ σ' ↦ (1 / (Fintype.card V : ℝ)) * ∑ v : V, ∑ s : Strategy,
    (if s = .cooperator then 1 - R' else R') * diracInd σ' (Function.update σ v s)
theorem nsTransitionMatrix_def (V : Type*) [Fintype V] [DecidableEq V] (R' : ℝ) :
    nsTransitionMatrix V R' = Matrix.of (fun σ σ' ↦ (1 / (Fintype.card V : ℝ)) *
      ∑ v : V, ∑ s : Strategy,
        (if s = .cooperator then 1 - R' else R') * diracInd σ' (Function.update σ v s)) := by rfl
theorem nsTransitionMatrix_apply {V : Type*} [Fintype V] [DecidableEq V] (R' : ℝ)
    (σ σ' : V → Strategy) :
    nsTransitionMatrix V R' σ σ' = (1 / (Fintype.card V : ℝ)) * ∑ v : V, ∑ s : Strategy,
      (if s = .cooperator then 1 - R' else R') * diracInd σ' (Function.update σ v s) := by rfl

/-- For `R' ∈ [0, 1]` and nonempty `V`, `nsTransitionMatrix V R'` is row-stochastic. -/
theorem isStochasticMatrix_nsTransitionMatrix {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {R' : ℝ} (h0 : 0 ≤ R') (h1 : R' ≤ 1) :
    IsStochasticMatrix (nsTransitionMatrix V R') := by
  refine ⟨fun σ σ' ↦ ?_, fun σ ↦ ?_⟩
  · rw [nsTransitionMatrix_apply]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun s _ ↦
      mul_nonneg (by cases s <;> simp <;> linarith) (diracInd_nonneg _ _))
  · simp_rw [nsTransitionMatrix_apply, ← Finset.mul_sum]; rw [Finset.sum_comm]
    have hv : ∀ v : V, (∑ σ' : V → Strategy, ∑ s : Strategy,
        (if s = .cooperator then 1 - R' else R') * diracInd σ' (Function.update σ v s)) = 1 :=
      fun v ↦ by
        rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, sum_diracInd, mul_one]
        rw [show (Finset.univ : Finset Strategy) = {.cooperator, .defector} from rfl,
          Finset.sum_pair (by decide)]; norm_num
    simp_rw [hv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    field_simp [Nat.cast_ne_zero.mpr Fintype.card_pos.ne']

/-- Exact one-step expected drift of the `NS` chain matches `nsCoopRHS`. -/
theorem ns_expected_drift {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (R' : ℝ) (σ : V → Strategy) :
    (Fintype.card V : ℝ) * ∑ σ' : V → Strategy,
        nsTransitionMatrix V R' σ σ' * (cooperatorFrac σ' - cooperatorFrac σ) =
      nsCoopRHS R' (cooperatorFrac σ) := by
  have hV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp_rw [nsTransitionMatrix_apply, mul_assoc, ← Finset.mul_sum, ← mul_assoc]
  rw [mul_one_div_cancel hV, one_mul]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  have hv : ∀ v : V, (∑ σ' : V → Strategy, ∑ s : Strategy,
      (if s = .cooperator then 1 - R' else R') * diracInd σ' (Function.update σ v s) *
        (cooperatorFrac σ' - cooperatorFrac σ)) =
      (if σ v = .cooperator then -R' else 1 - R') / Fintype.card V := fun v ↦ by
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum, sum_diracInd_mul]
    rw [show (Finset.univ : Finset Strategy) = {.cooperator, .defector} from rfl,
      Finset.sum_pair (by decide)]
    simp_rw [cooperatorFrac_def, ← sub_div, cooperatorCount_update]
    cases σ v <;> simp <;> ring
  simp_rw [hv, ← Finset.sum_div]
  have hsum : (∑ v : V, if σ v = .cooperator then -R' else 1 - R') =
      -R' * cooperatorCount σ + (1 - R') * defectorCount σ := by
    simp_rw [show ∀ v : V, (if σ v = .cooperator then -R' else 1 - R') =
        (if σ v = .cooperator then -R' else 0) + (if σ v = .defector then 1 - R' else 0) from
        fun v ↦ by cases σ v <;> simp,
      Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      ← cooperatorCount_def, ← defectorCount_def]; ring
  have htot : (defectorCount σ : ℝ) = Fintype.card V - cooperatorCount σ := by
    linarith [(by exact_mod_cast cooperatorCount_add_defectorCount σ :
      (cooperatorCount σ : ℝ) + defectorCount σ = Fintype.card V)]
  rw [hsum, htot, nsCoopRHS_def, cooperatorFrac_def]; field_simp [hV]

/-! #### 3B. Quenched Binary State (`QBS`) Markov Chain (Figure 2B) -/

section QBS
variable {V : Type*}

/-- Ordered endpoint transition probability for the `QBS` rule. -/
def qbsPairProb [DecidableEq V] (sgn : Sym2 V → Graph.Sign) (R' : ℝ)
    (σ σ' : V → Strategy) (u v : V) : ℝ :=
  match PairType.classify (σ u) (sgn s(u, v)) (σ v) with
  | .a => (1 - R') * diracInd σ' σ + (R' / 2) * diracInd σ' (Function.update σ u .defector) +
      (R' / 2) * diracInd σ' (Function.update σ v .defector)
  | .c => R' * diracInd σ' σ + ((1 - R') / 2) * diracInd σ' (Function.update σ u .cooperator) +
      ((1 - R') / 2) * diracInd σ' (Function.update σ v .cooperator)
  | .e => (1 - R') * diracInd σ'
        (Function.update σ (if σ u = .defector then u else v) .cooperator) +
      R' * diracInd σ' (Function.update σ (if σ u = .cooperator then u else v) .defector)
  | .b | .d | .f => diracInd σ' σ
theorem qbsPairProb_def [DecidableEq V] (sgn : Sym2 V → Graph.Sign) (R' : ℝ)
    (σ σ' : V → Strategy) (u v : V) :
    qbsPairProb sgn R' σ σ' u v =
      match PairType.classify (σ u) (sgn s(u, v)) (σ v) with
      | .a => (1 - R') * diracInd σ' σ + (R' / 2) * diracInd σ' (Function.update σ u .defector) +
          (R' / 2) * diracInd σ' (Function.update σ v .defector)
      | .c => R' * diracInd σ' σ + ((1 - R') / 2) * diracInd σ' (Function.update σ u .cooperator) +
          ((1 - R') / 2) * diracInd σ' (Function.update σ v .cooperator)
      | .e => (1 - R') * diracInd σ'
            (Function.update σ (if σ u = .defector then u else v) .cooperator) +
          R' * diracInd σ' (Function.update σ (if σ u = .cooperator then u else v) .defector)
      | .b | .d | .f => diracInd σ' σ := by rfl
theorem qbsPairProb_symm [DecidableEq V] (sgn : Sym2 V → Graph.Sign) (R' : ℝ)
    (σ σ' : V → Strategy) (u v : V) :
    qbsPairProb sgn R' σ σ' u v = qbsPairProb sgn R' σ σ' v u := by
  rw [qbsPairProb_def, qbsPairProb_def, Sym2.eq_swap]
  cases σ u <;> cases σ v <;> cases sgn s(v, u) <;> simp <;> ring

/-- One-edge update probability kernel for the `QBS` rule. -/
def qbsEdgeProb [DecidableEq V] (sgn : Sym2 V → Graph.Sign) (R' : ℝ)
    (σ σ' : V → Strategy) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨qbsPairProb sgn R' σ σ', qbsPairProb_symm sgn R' σ σ'⟩ e
theorem qbsEdgeProb_def [DecidableEq V] (sgn : Sym2 V → Graph.Sign) (R' : ℝ)
    (σ σ' : V → Strategy) (e : Sym2 V) :
    qbsEdgeProb sgn R' σ σ' e =
      Sym2.lift ⟨qbsPairProb sgn R' σ σ', qbsPairProb_symm sgn R' σ σ'⟩ e := by rfl
@[simp] theorem qbsEdgeProb_mk [DecidableEq V] (sgn : Sym2 V → Graph.Sign) (R' : ℝ)
    (σ σ' : V → Strategy) (u v : V) :
    qbsEdgeProb sgn R' σ σ' s(u, v) = qbsPairProb sgn R' σ σ' u v := by rfl

private lemma qbsEdgeProb_nonneg [DecidableEq V] (sgn : Sym2 V → Graph.Sign) {R' : ℝ}
    (h0 : 0 ≤ R') (h1 : R' ≤ 1) (σ σ' : V → Strategy) (e : Sym2 V) :
    0 ≤ qbsEdgeProb sgn R' σ σ' e := by
  induction e using Sym2.ind with | _ u v =>
  rw [qbsEdgeProb_mk, qbsPairProb_def]
  cases PairType.classify (σ u) (sgn s(u, v)) (σ v) <;> dsimp only <;>
    repeat (first | exact diracInd_nonneg _ _ | linarith | apply add_nonneg | apply mul_nonneg)

private lemma qbsEdgeProb_sum_eq_one [Fintype V] [DecidableEq V] (sgn : Sym2 V → Graph.Sign)
    (R' : ℝ) (σ : V → Strategy) (e : Sym2 V) :
    ∑ σ' : V → Strategy, qbsEdgeProb sgn R' σ σ' e = 1 := by
  induction e using Sym2.ind with | _ u v =>
  simp_rw [qbsEdgeProb_mk, qbsPairProb_def]
  cases σ u <;> cases σ v <;> cases sgn s(u, v) <;>
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, sum_diracInd] <;> ring

private lemma qbsEdgeProb_self_eq_one_iff [DecidableEq V] (sgn : Sym2 V → Graph.Sign) {R' : ℝ}
    (h0 : 0 < R') (h1 : R' < 1) (σ : V → Strategy) (e : Sym2 V) :
    qbsEdgeProb sgn R' σ σ e = 1 ↔ (edgePairType σ sgn e).IsPositive := by
  induction e using Sym2.ind with | _ u v =>
  rw [qbsEdgeProb_mk, qbsPairProb_def, edgePairType_mk]
  have h0u : ∀ (x : V) (b : Strategy), σ x ≠ b → diracInd σ (Function.update σ x b) = 0 :=
    fun _ _ h ↦ diracInd_of_ne (update_ne_self h)
  cases hu : σ u <;> cases hv : σ v <;> cases sgn s(u, v) <;> simp
  all_goals simp [h0u, hu, hv, sub_eq_self, h0.ne', h1.ne]

/-- Transition matrix of the Quenched Binary State (`QBS`) Markov chain on `V → Strategy`. -/
def qbsTransitionMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (sgn : Sym2 V → Graph.Sign) (R' : ℝ) :
    Matrix (V → Strategy) (V → Strategy) ℝ :=
  Matrix.of fun σ σ' ↦ (1 / (G.edgeFinset.card : ℝ)) * ∑ e ∈ G.edgeFinset, qbsEdgeProb sgn R' σ σ' e
theorem qbsTransitionMatrix_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (sgn : Sym2 V → Graph.Sign) (R' : ℝ) :
    qbsTransitionMatrix G sgn R' = Matrix.of (fun σ σ' ↦
      (1 / (G.edgeFinset.card : ℝ)) * ∑ e ∈ G.edgeFinset, qbsEdgeProb sgn R' σ σ' e) := by rfl
theorem qbsTransitionMatrix_apply [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (sgn : Sym2 V → Graph.Sign) (R' : ℝ) (σ σ' : V → Strategy) :
    qbsTransitionMatrix G sgn R' σ σ' =
      (1 / (G.edgeFinset.card : ℝ)) * ∑ e ∈ G.edgeFinset, qbsEdgeProb sgn R' σ σ' e := by rfl

/-- For `G.edgeFinset.Nonempty` and `R' ∈ [0, 1]`, `qbsTransitionMatrix` is row-stochastic. -/
theorem isStochasticMatrix_qbsTransitionMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (sgn : Sym2 V → Graph.Sign) {R' : ℝ} (hE : G.edgeFinset.Nonempty)
    (h0 : 0 ≤ R') (h1 : R' ≤ 1) : IsStochasticMatrix (qbsTransitionMatrix G sgn R') := by
  refine ⟨fun σ σ' ↦ ?_, fun σ ↦ ?_⟩
  · rw [qbsTransitionMatrix_apply]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun e _ ↦ qbsEdgeProb_nonneg sgn h0 h1 σ σ' e)
  · simp_rw [qbsTransitionMatrix_apply, ← Finset.mul_sum]; rw [Finset.sum_comm]
    simp_rw [qbsEdgeProb_sum_eq_one, Finset.sum_const, nsmul_eq_mul, mul_one]
    field_simp [Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hE).ne']

/-- Characterization of absorbing states of `qbsTransitionMatrix` for `0 < R' < 1`. -/
theorem qbs_isAbsorbingState_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (sgn : Sym2 V → Graph.Sign) {R' : ℝ} (hE : G.edgeFinset.Nonempty)
    (h0 : 0 < R') (h1 : R' < 1) (σ : V → Strategy) :
    (qbsTransitionMatrix G sgn R').IsAbsorbingState σ ↔
      ∀ e ∈ G.edgeFinset, (edgePairType σ sgn e).IsPositive := by
  rw [Matrix.isAbsorbingState_iff, qbsTransitionMatrix_apply,
    edgeAvg_eq_one_iff G.edgeFinset hE (fun e σ' ↦ qbsEdgeProb sgn R' σ σ' e)
      (fun e _ σ' ↦ qbsEdgeProb_nonneg sgn h0.le h1.le σ σ' e)
      (fun e _ ↦ qbsEdgeProb_sum_eq_one sgn R' σ e) σ]
  simp_rw [qbsEdgeProb_self_eq_one_iff sgn h0 h1 σ]

/-- Exact expected drift of the `QBS` chain on a `k`-regular graph. -/
theorem qbs_expected_drift [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 0 < k)
    (sgn : Sym2 V → Graph.Sign) (R' : ℝ) (σ : V → Strategy) :
    (G.edgeFinset.card : ℝ) * ∑ σ' : V → Strategy,
        qbsTransitionMatrix G sgn R' σ σ' * (cooperatorFrac σ' - cooperatorFrac σ) =
      (k : ℝ) * (-(R' / 2) * (pairDensity G σ sgn .a + pairDensity G σ sgn .e) +
        ((1 - R') / 2) * (pairDensity G σ sgn .c + pairDensity G σ sgn .e)) := by
  let g : PairType → ℝ | .a => -R' | .c => 1 - R' | .e => (1 - R') - R' | .b | .d | .f => 0
  have hK : ∀ e₀ : G.edgeFinset, ∑ σ' : V → Strategy, qbsEdgeProb sgn R' σ σ' e₀.1 *
      ((cooperatorCount σ' : ℝ) - (cooperatorCount σ : ℝ)) = g (edgePairType σ sgn e₀.1) :=
    fun ⟨e, _⟩ ↦ by induction e using Sym2.ind with | _ u v =>
      simp_rw [qbsEdgeProb_mk, qbsPairProb_def, edgePairType_mk]
      cases hu : σ u <;> cases hv : σ v <;> cases sgn s(u, v) <;>
        simp [g, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
          sum_diracInd_mul, cooperatorCount_update] <;> simp [hu, hv] <;> ring
  have hbase := regular_edgeKernel_drift hreg hk id sgn
    (fun e₀ σ' ↦ qbsEdgeProb sgn R' σ σ' e₀.1) g σ hK
  simp only [id_eq, Finset.sum_coe_sort] at hbase
  simp_rw [qbsTransitionMatrix_apply]; rw [hbase, sum_pairType]; simp only [g]; ring

/-- On `K₃` with all negative links (`0 < R' < 1`), no state is `QBS`-absorbing. -/
theorem qbs_k3_neg_no_absorbingState {R' : ℝ} (h0 : 0 < R') (h1 : R' < 1) (σ : Fin 3 → Strategy) :
    ¬ (qbsTransitionMatrix (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ .neg) R').IsAbsorbingState σ := by
  rw [qbs_isAbsorbingState_iff _ _ ⟨s(0, 1), by simp⟩ h0 h1]; intro hall
  have h01 := hall s(0, 1) (by simp); have h12 := hall s(1, 2) (by simp)
  have h02 := hall s(0, 2) (by simp)
  cases h0s : σ 0 <;> cases h1s : σ 1 <;> cases h2s : σ 2 <;> simp [h0s, h1s, h2s] at h01 h12 h02

/-- On `K₃` with all negative links, the `QBS` chain is NOT absorbing for `0 < R' < 1`. -/
theorem qbs_k3_neg_not_isAbsorbingChain {R' : ℝ} (h0 : 0 < R') (h1 : R' < 1) :
    ¬ (qbsTransitionMatrix (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ .neg) R').IsAbsorbingChain := by
  rintro ⟨_, hreach⟩; obtain ⟨y, hy_abs, _⟩ := hreach (fun _ ↦ .cooperator)
  exact qbs_k3_neg_no_absorbingState h0 h1 y hy_abs

/-- Frustrated jammed-state coexistence on `K₃` with all negative links: the configuration with
two cooperators and one defector exhibits both negative (`.a`) and positive (`.f`)
pair-connections, is not `QBS`-absorbing, and the chain is not absorbing for `0 < R' < 1`. -/
theorem qbs_k3_neg_jammed_coexistence {R' : ℝ} (h0 : 0 < R') (h1 : R' < 1) :
    let G : SimpleGraph (Fin 3) := ⊤
    let sgn : Sym2 (Fin 3) → Graph.Sign := fun _ ↦ .neg
    let σ : Fin 3 → Strategy := fun i ↦ if i.val < 2 then .cooperator else .defector
    (pairCount G σ sgn .a = 1 ∧ pairCount G σ sgn .f = 2) ∧
      ¬ (qbsTransitionMatrix G sgn R').IsAbsorbingState σ ∧
      ¬ (qbsTransitionMatrix G sgn R').IsAbsorbingChain := by
  intro G sgn σ
  have hE : G.edgeFinset = {s((0 : Fin 3), 1), s(0, 2), s(1, 2)} := by
    ext e; induction e using Sym2.ind with | _ u v =>
      fin_cases u <;> fin_cases v <;> decide
  have h01 : edgePairType σ sgn s((0 : Fin 3), 1) = .a := by simp [edgePairType_mk, σ, sgn]
  have h02 : edgePairType σ sgn s((0 : Fin 3), 2) = .f := by simp [edgePairType_mk, σ, sgn]
  have h12 : edgePairType σ sgn s((1 : Fin 3), 2) = .f := by simp [edgePairType_mk, σ, sgn]
  have ha : pairCount G σ sgn .a = 1 := by
    rw [pairCount_def, hE, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
    simp [h01, h02, h12]
  have hf : pairCount G σ sgn .f = 2 := by
    rw [pairCount_def, hE, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
    have hne : s((0 : Fin 3), 2) ≠ s(1, 2) := by decide
    simp [h01, h02, h12, hne]
  exact ⟨⟨ha, hf⟩, qbs_k3_neg_no_absorbingState h0 h1 σ, qbs_k3_neg_not_isAbsorbingChain h0 h1⟩

end QBS

/-! #### 3C. Evolving Binary State (`EBS`) Markov Chain (Figure 2C, Section 3.3) -/

section EBS
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- State space `(V → Strategy) × (G.edgeFinset → Graph.Sign)` of the `EBS` Markov chain. -/
abbrev EbsState (G : SimpleGraph V) [DecidableRel G.Adj] : Type _ :=
  (V → Strategy) × (G.edgeFinset → Graph.Sign)

/-- Edge-sign extension of an `EBS` state to all `Sym2 V` (defaulting to `.pos` off `G`). -/
def ebsSign (G : SimpleGraph V) [DecidableRel G.Adj] (s : EbsState G) (e : Sym2 V) : Graph.Sign :=
  if he : e ∈ G.edgeFinset then s.2 ⟨e, he⟩ else .pos
theorem ebsSign_def (G : SimpleGraph V) [DecidableRel G.Adj] (s : EbsState G) (e : Sym2 V) :
    ebsSign G s e = if he : e ∈ G.edgeFinset then s.2 ⟨e, he⟩ else .pos := by rfl
@[simp] theorem ebsSign_mem (G : SimpleGraph V) [DecidableRel G.Adj] (s : EbsState G) {e : Sym2 V}
    (he : e ∈ G.edgeFinset) : ebsSign G s e = s.2 ⟨e, he⟩ := by simp [ebsSign_def, he]

/-- Ordered endpoint transition probability for the `EBS` rule. -/
def ebsPairProb {G : SimpleGraph V} [DecidableRel G.Adj] (R' : ℝ)
    (s s' : EbsState G) (e₀ : G.edgeFinset) (u v : V) : ℝ :=
  match PairType.classify (s.1 u) (s.2 e₀) (s.1 v) with
  | .a => (1 - R') * diracInd s' (s.1, Function.update s.2 e₀ .pos) +
      (R' / 2) * diracInd s' (Function.update s.1 u .defector, s.2) +
      (R' / 2) * diracInd s' (Function.update s.1 v .defector, s.2)
  | .c => R' * diracInd s' (s.1, Function.update s.2 e₀ .pos) +
      ((1 - R') / 2) * diracInd s' (Function.update s.1 u .cooperator, s.2) +
      ((1 - R') / 2) * diracInd s' (Function.update s.1 v .cooperator, s.2)
  | .e => ((1 - R') / 2) * diracInd s' (s.1, Function.update s.2 e₀ .neg) +
      ((1 - R') / 2) * diracInd s'
        (Function.update s.1 (if s.1 u = .defector then u else v) .cooperator, s.2) +
      R' * diracInd s'
        (Function.update s.1 (if s.1 u = .cooperator then u else v) .defector, s.2)
  | .b | .d | .f => diracInd s' s
theorem ebsPairProb_def {G : SimpleGraph V} [DecidableRel G.Adj] (R' : ℝ) (s s' : EbsState G)
    (e₀ : G.edgeFinset) (u v : V) :
    ebsPairProb R' s s' e₀ u v =
      match PairType.classify (s.1 u) (s.2 e₀) (s.1 v) with
      | .a => (1 - R') * diracInd s' (s.1, Function.update s.2 e₀ .pos) +
          (R' / 2) * diracInd s' (Function.update s.1 u .defector, s.2) +
          (R' / 2) * diracInd s' (Function.update s.1 v .defector, s.2)
      | .c => R' * diracInd s' (s.1, Function.update s.2 e₀ .pos) +
          ((1 - R') / 2) * diracInd s' (Function.update s.1 u .cooperator, s.2) +
          ((1 - R') / 2) * diracInd s' (Function.update s.1 v .cooperator, s.2)
      | .e => ((1 - R') / 2) * diracInd s' (s.1, Function.update s.2 e₀ .neg) +
          ((1 - R') / 2) * diracInd s'
            (Function.update s.1 (if s.1 u = .defector then u else v) .cooperator, s.2) +
          R' * diracInd s'
            (Function.update s.1 (if s.1 u = .cooperator then u else v) .defector, s.2)
      | .b | .d | .f => diracInd s' s := by rfl
theorem ebsPairProb_symm {G : SimpleGraph V} [DecidableRel G.Adj] (R' : ℝ) (s s' : EbsState G)
    (e₀ : G.edgeFinset) (u v : V) :
    ebsPairProb R' s s' e₀ u v = ebsPairProb R' s s' e₀ v u := by
  rw [ebsPairProb_def, ebsPairProb_def]
  cases s.1 u <;> cases s.1 v <;> cases s.2 e₀ <;> simp <;> ring

/-- One-edge update probability kernel for the `EBS` rule. -/
def ebsEdgeProb (G : SimpleGraph V) [DecidableRel G.Adj] (R' : ℝ)
    (s s' : EbsState G) (e₀ : G.edgeFinset) : ℝ :=
  Sym2.lift ⟨ebsPairProb R' s s' e₀, ebsPairProb_symm R' s s' e₀⟩ e₀.1
theorem ebsEdgeProb_def (G : SimpleGraph V) [DecidableRel G.Adj] (R' : ℝ) (s s' : EbsState G)
    (e₀ : G.edgeFinset) :
    ebsEdgeProb G R' s s' e₀ =
      Sym2.lift ⟨ebsPairProb R' s s' e₀, ebsPairProb_symm R' s s' e₀⟩ e₀.1 := by rfl
@[simp] theorem ebsEdgeProb_mk (G : SimpleGraph V) [DecidableRel G.Adj] (R' : ℝ)
    (s s' : EbsState G) {u v : V} (hmem : s(u, v) ∈ G.edgeFinset) :
    ebsEdgeProb G R' s s' ⟨s(u, v), hmem⟩ = ebsPairProb R' s s' ⟨s(u, v), hmem⟩ u v := by rfl

private lemma ebsEdgeProb_nonneg {G : SimpleGraph V} [DecidableRel G.Adj] {R' : ℝ}
    (h0 : 0 ≤ R') (h1 : R' ≤ 1) (s s' : EbsState G) (e₀ : G.edgeFinset) :
    0 ≤ ebsEdgeProb G R' s s' e₀ := by
  rcases e₀ with ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
  rw [ebsEdgeProb_mk, ebsPairProb_def]
  cases PairType.classify (s.1 u) (s.2 ⟨s(u, v), he⟩) (s.1 v) <;> dsimp only <;>
    repeat (first | exact diracInd_nonneg _ _ | linarith | apply add_nonneg | apply mul_nonneg)

private lemma ebsEdgeProb_sum_eq_one {G : SimpleGraph V} [DecidableRel G.Adj] (R' : ℝ)
    (s : EbsState G) (e₀ : G.edgeFinset) :
    ∑ s' : EbsState G, ebsEdgeProb G R' s s' e₀ = 1 := by
  rcases e₀ with ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
  simp_rw [ebsEdgeProb_mk, ebsPairProb_def]
  cases s.1 u <;> cases s.1 v <;> cases s.2 ⟨s(u, v), he⟩ <;>
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, sum_diracInd] <;> ring

private lemma ebsEdgeProb_self_eq_iff {G : SimpleGraph V} [DecidableRel G.Adj] (R' : ℝ)
    (s : EbsState G) (e₀ : G.edgeFinset) :
    ebsEdgeProb G R' s s e₀ = 1 ↔ (edgePairType s.1 (ebsSign G s) e₀.1).IsPositive := by
  rcases e₀ with ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
  rw [ebsEdgeProb_mk, ebsPairProb_def, edgePairType_mk, ebsSign_mem G s he]
  have h0f : ∀ (x : V) (b : Strategy), s.1 x ≠ b →
      diracInd s (Function.update s.1 x b, s.2) = 0 := fun x _ hx ↦
    diracInd_of_ne fun eq ↦ hx (by simpa using congrFun (congrArg Prod.fst eq) x)
  have h0s : ∀ (e₁ : G.edgeFinset) (c : Graph.Sign), s.2 e₁ ≠ c →
      diracInd s (s.1, Function.update s.2 e₁ c) = 0 := fun e₁ _ hx ↦
    diracInd_of_ne fun eq ↦ hx (by simpa using congrFun (congrArg Prod.snd eq) e₁)
  cases hu : s.1 u <;> cases hv : s.1 v <;> cases hl : s.2 ⟨s(u, v), he⟩ <;> simp
  all_goals simp [h0f, h0s, hu, hv, hl]

/-- Transition matrix of the Evolving Binary State (`EBS`) Markov chain on `EbsState G`. -/
def ebsTransitionMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (R' : ℝ) :
    Matrix (EbsState G) (EbsState G) ℝ :=
  Matrix.of fun s s' ↦ (1 / (G.edgeFinset.card : ℝ)) * ∑ e₀ : G.edgeFinset, ebsEdgeProb G R' s s' e₀
theorem ebsTransitionMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] (R' : ℝ) :
    ebsTransitionMatrix G R' = Matrix.of (fun s s' ↦
      (1 / (G.edgeFinset.card : ℝ)) * ∑ e₀ : G.edgeFinset, ebsEdgeProb G R' s s' e₀) := by rfl
theorem ebsTransitionMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj] (R' : ℝ)
    (s s' : EbsState G) :
    ebsTransitionMatrix G R' s s' =
      (1 / (G.edgeFinset.card : ℝ)) * ∑ e₀ : G.edgeFinset, ebsEdgeProb G R' s s' e₀ := by rfl

/-- For `G.edgeFinset.Nonempty` and `R' ∈ [0, 1]`, `ebsTransitionMatrix G R'` is row-stochastic. -/
theorem isStochasticMatrix_ebsTransitionMatrix (G : SimpleGraph V) [DecidableRel G.Adj] {R' : ℝ}
    (hE : G.edgeFinset.Nonempty) (h0 : 0 ≤ R') (h1 : R' ≤ 1) :
    IsStochasticMatrix (ebsTransitionMatrix G R') := by
  refine ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
  · rw [ebsTransitionMatrix_apply]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun e₀ _ ↦ ebsEdgeProb_nonneg h0 h1 s s' e₀)
  · simp_rw [ebsTransitionMatrix_apply, ← Finset.mul_sum]; rw [Finset.sum_comm]
    simp_rw [ebsEdgeProb_sum_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      nsmul_eq_mul, mul_one]
    field_simp [Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hE).ne']

/-- Characterization of absorbing states of `ebsTransitionMatrix G R'` for all `R' ∈ [0, 1]`. -/
theorem ebs_isAbsorbingState_iff (G : SimpleGraph V) [DecidableRel G.Adj] {R' : ℝ}
    (hE : G.edgeFinset.Nonempty) (h0 : 0 ≤ R') (h1 : R' ≤ 1) (s : EbsState G) :
    (ebsTransitionMatrix G R').IsAbsorbingState s ↔
      ∀ e ∈ G.edgeFinset, (edgePairType s.1 (ebsSign G s) e).IsPositive := by
  have : Nonempty G.edgeFinset := ⟨⟨hE.choose, hE.choose_spec⟩⟩
  rw [Matrix.isAbsorbingState_iff, ebsTransitionMatrix_apply, ← Fintype.card_coe G.edgeFinset,
    ← (Finset.card_univ : (Finset.univ : Finset G.edgeFinset).card = Fintype.card G.edgeFinset),
    edgeAvg_eq_one_iff Finset.univ Finset.univ_nonempty (fun e₀ s' ↦ ebsEdgeProb G R' s s' e₀)
      (fun e₀ _ s' ↦ ebsEdgeProb_nonneg h0 h1 s s' e₀)
      (fun e₀ _ ↦ ebsEdgeProb_sum_eq_one R' s e₀) s]
  simp_rw [Finset.mem_univ, forall_const, ebsEdgeProb_self_eq_iff, Subtype.forall]

/-- Exact expected drift of the `EBS` chain on a `k`-regular graph. -/
theorem ebs_expected_drift [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hk : 0 < k) (R' : ℝ) (s : EbsState G) :
    (G.edgeFinset.card : ℝ) * ∑ s' : EbsState G,
        ebsTransitionMatrix G R' s s' * (cooperatorFrac s'.1 - cooperatorFrac s.1) =
      (k : ℝ) * (-(R' / 2) * (pairDensity G s.1 (ebsSign G s) .a +
          pairDensity G s.1 (ebsSign G s) .e) +
        ((1 - R') / 2) * (pairDensity G s.1 (ebsSign G s) .c +
          pairDensity G s.1 (ebsSign G s) .e / 2)) := by
  let g : PairType → ℝ | .a => -R' | .c => 1 - R' | .e => (1 - R') / 2 - R' | .b | .d | .f => 0
  have hK : ∀ e₀ : G.edgeFinset, ∑ s' : EbsState G, ebsEdgeProb G R' s s' e₀ *
      ((cooperatorCount s'.1 : ℝ) - (cooperatorCount s.1 : ℝ)) =
      g (edgePairType s.1 (ebsSign G s) e₀.1) := fun ⟨e, he⟩ ↦ by
    induction e using Sym2.ind with | _ u v =>
      simp_rw [ebsEdgeProb_mk, ebsPairProb_def, edgePairType_mk, ebsSign_mem G s he]
      cases hu : s.1 u <;> cases hv : s.1 v <;> cases s.2 ⟨s(u, v), he⟩ <;>
        simp [g, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
          sum_diracInd_mul, cooperatorCount_update] <;> simp [hu, hv] <;> ring
  have hbase := regular_edgeKernel_drift hreg hk Prod.fst (ebsSign G s)
    (fun e₀ s' ↦ ebsEdgeProb G R' s s' e₀) g s hK
  simp_rw [ebsTransitionMatrix_apply]; rw [hbase, sum_pairType]; simp only [g]; ring

private def negSignCount {G : SimpleGraph V} [DecidableRel G.Adj]
    (sgn : G.edgeFinset → Graph.Sign) : ℕ :=
  (Finset.univ.filter fun e₀ : G.edgeFinset ↦ sgn e₀ = .neg).card

private lemma negSignCount_update_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    {sgn : G.edgeFinset → Graph.Sign} {e₀ : G.edgeFinset} (he : sgn e₀ = .neg) :
    negSignCount (Function.update sgn e₀ .pos) < negSignCount sgn := by
  have hsub : Finset.univ.filter (fun x : G.edgeFinset ↦ Function.update sgn e₀ .pos x = .neg) =
      (Finset.univ.filter fun x : G.edgeFinset ↦ sgn x = .neg).erase e₀ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hx : x = e₀ <;> [subst hx; skip] <;> simp [*]
  have hm : e₀ ∈ Finset.univ.filter fun x : G.edgeFinset ↦ sgn x = .neg := by simp [he]
  change (Finset.univ.filter _).card < (Finset.univ.filter _).card
  rw [hsub, Finset.card_erase_of_mem hm]; exact Nat.sub_lt (Finset.card_pos.mpr ⟨e₀, hm⟩) one_pos

private lemma ebs_exists_neg_edge {G : SimpleGraph V} [DecidableRel G.Adj] {R' : ℝ}
    (hE : G.edgeFinset.Nonempty) (h0 : 0 ≤ R') (h1 : R' ≤ 1) {s : EbsState G}
    (hnot : ¬ (ebsTransitionMatrix G R').IsAbsorbingState s) :
    ∃ u v : V, ∃ he : s(u, v) ∈ G.edgeFinset,
      (PairType.classify (s.1 u) (s.2 ⟨s(u, v), he⟩) (s.1 v)).IsNegative := by
  rw [ebs_isAbsorbingState_iff G hE h0 h1] at hnot; push Not at hnot
  obtain ⟨e, he, hneg⟩ := hnot; induction e using Sym2.ind with | _ u v =>
  exact ⟨u, v, he, by simpa [edgePairType_mk, ebsSign_mem G s he] using
    (PairType.isNegative_iff_not_isPositive _).mpr hneg⟩

/-- Global finite-graph absorption of the `EBS` Markov chain for all `R' ∈ [0, 1]`. -/
theorem ebsTransitionMatrix_isAbsorbingChain (G : SimpleGraph V) [DecidableRel G.Adj] (R' : ℝ)
    (hE : G.edgeFinset.Nonempty) (h0 : 0 ≤ R') (h1 : R' ≤ 1) :
    (ebsTransitionMatrix G R').IsAbsorbingChain := by
  have hStoch := isStochasticMatrix_ebsTransitionMatrix G hE h0 h1
  have hEpos : (0 : ℝ) < G.edgeFinset.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hE)
  have hpos : ∀ (s s' : EbsState G) (e₀ : G.edgeFinset),
      0 < ebsEdgeProb G R' s s' e₀ → 0 < ebsTransitionMatrix G R' s s' := fun s s' e₀ hp ↦ by
    rw [ebsTransitionMatrix_apply]
    exact mul_pos (by positivity) (lt_of_lt_of_le hp
      (Finset.single_le_sum (fun f _ ↦ ebsEdgeProb_nonneg h0 h1 s s' f) (Finset.mem_univ e₀)))
  have hnegle : ∀ f : G.edgeFinset → Graph.Sign, negSignCount f ≤ G.edgeFinset.card := fun f ↦ by
    rw [← Fintype.card_coe G.edgeFinset]; exact Finset.card_filter_le Finset.univ _
  have hdecD : ∀ (s : EbsState G) (w : V), s.1 w = .defector →
      defectorCount (Function.update s.1 w .cooperator) * (G.edgeFinset.card + 1) +
        negSignCount s.2 < defectorCount s.1 * (G.edgeFinset.card + 1) + negSignCount s.2 :=
    fun s w hw ↦ by have := defectorCount_update_lt hw; have := hnegle s.2; nlinarith
  have hdecC : ∀ (s : EbsState G) (w : V), s.1 w = .cooperator →
      cooperatorCount (Function.update s.1 w .defector) * (G.edgeFinset.card + 1) +
        negSignCount s.2 < cooperatorCount s.1 * (G.edgeFinset.card + 1) + negSignCount s.2 :=
    fun s w hw ↦ by have := cooperatorCount_update_lt hw; have := hnegle s.2; nlinarith
  have hdn := diracInd_nonneg (α := EbsState G)
  by_cases hlt1 : R' < 1
  · refine exists_absorbing_of_potential hStoch
        (fun s ↦ defectorCount s.1 * (G.edgeFinset.card + 1) + negSignCount s.2) fun s hnot ↦ ?_
    obtain ⟨u, v, he, hn⟩ := ebs_exists_neg_edge hE h0 h1 hnot
    have hR2 : 0 ≤ R' / 2 := by linarith
    have h1R2 : 0 ≤ (1 - R') / 2 := by linarith
    cases hu : s.1 u <;> cases hv : s.1 v <;>
      cases hl : s.2 ⟨s(u, v), he⟩ <;> simp only [hu, hv, hl,
        PairType.classify_coop_neg_coop, PairType.classify_coop_pos_coop,
        PairType.classify_def_neg_def, PairType.classify_def_pos_def,
        PairType.classify_coop_pos_def, PairType.classify_def_pos_coop,
        PairType.classify_coop_neg_def, PairType.classify_def_neg_coop,
        PairType.isNegative_b, PairType.isNegative_d, PairType.isNegative_f] at hn
    · let s' : EbsState G := (s.1, Function.update s.2 ⟨s(u, v), he⟩ .pos)
      refine ⟨s', hpos s s' ⟨s(u, v), he⟩ ?_, Nat.add_lt_add_left (negSignCount_update_pos hl) _⟩
      rw [ebsEdgeProb_mk, ebsPairProb_def]
      simp only [s', hu, hv, hl, PairType.classify_coop_neg_coop, diracInd_self, mul_one]
      exact add3_pos_left (by linarith) (mul_nonneg hR2 (hdn _ _)) (mul_nonneg hR2 (hdn _ _))
    · let s' : EbsState G := (Function.update s.1 v .cooperator, s.2)
      refine ⟨s', hpos s s' ⟨s(u, v), he⟩ ?_, hdecD s v hv⟩
      rw [ebsEdgeProb_mk, ebsPairProb_def, hu, hv, hl, PairType.classify_coop_pos_def,
        show (if Strategy.cooperator = Strategy.defector then u else v) = v from rfl]
      dsimp only [s']; rw [diracInd_self, mul_one]
      exact add3_pos_mid (mul_nonneg h1R2 (hdn _ _)) (by linarith) (mul_nonneg h0 (hdn _ _))
    · let s' : EbsState G := (Function.update s.1 u .cooperator, s.2)
      refine ⟨s', hpos s s' ⟨s(u, v), he⟩ ?_, hdecD s u hu⟩
      rw [ebsEdgeProb_mk, ebsPairProb_def, hu, hv, hl, PairType.classify_def_pos_coop,
        show (if Strategy.defector = Strategy.defector then u else v) = u from rfl]
      dsimp only [s']; rw [diracInd_self, mul_one]
      exact add3_pos_mid (mul_nonneg h1R2 (hdn _ _)) (by linarith) (mul_nonneg h0 (hdn _ _))
    · let s' : EbsState G := (Function.update s.1 u .cooperator, s.2)
      refine ⟨s', hpos s s' ⟨s(u, v), he⟩ ?_, hdecD s u hu⟩
      rw [ebsEdgeProb_mk, ebsPairProb_def]
      simp only [s', hu, hv, hl, PairType.classify_def_neg_def, diracInd_self, mul_one]
      exact add3_pos_mid (mul_nonneg h0 (hdn _ _)) (by linarith) (mul_nonneg h1R2 (hdn _ _))
  · have hReq1 : R' = 1 := le_antisymm h1 (not_lt.mp hlt1); subst hReq1
    refine exists_absorbing_of_potential hStoch
        (fun s ↦ cooperatorCount s.1 * (G.edgeFinset.card + 1) + negSignCount s.2) fun s hnot ↦ ?_
    obtain ⟨u, v, he, hn⟩ := ebs_exists_neg_edge hE h0 h1 hnot
    cases hu : s.1 u <;> cases hv : s.1 v <;>
      cases hl : s.2 ⟨s(u, v), he⟩ <;> simp only [hu, hv, hl,
        PairType.classify_coop_neg_coop, PairType.classify_coop_pos_coop,
        PairType.classify_def_neg_def, PairType.classify_def_pos_def,
        PairType.classify_coop_pos_def, PairType.classify_def_pos_coop,
        PairType.classify_coop_neg_def, PairType.classify_def_neg_coop,
        PairType.isNegative_b, PairType.isNegative_d, PairType.isNegative_f] at hn
    · let s' : EbsState G := (Function.update s.1 u .defector, s.2)
      refine ⟨s', hpos s s' ⟨s(u, v), he⟩ ?_, hdecC s u hu⟩
      rw [ebsEdgeProb_mk, ebsPairProb_def]
      simp only [s', hu, hv, hl, PairType.classify_coop_neg_coop, diracInd_self, mul_one]
      exact add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg (by norm_num) (hdn _ _))
    · let s' : EbsState G := (Function.update s.1 u .defector, s.2)
      refine ⟨s', hpos s s' ⟨s(u, v), he⟩ ?_, hdecC s u hu⟩
      rw [ebsEdgeProb_mk, ebsPairProb_def]
      simp [s', hu, hv, hl]
    · let s' : EbsState G := (Function.update s.1 v .defector, s.2)
      refine ⟨s', hpos s s' ⟨s(u, v), he⟩ ?_, hdecC s v hv⟩
      rw [ebsEdgeProb_mk, ebsPairProb_def]
      simp [s', hu, hv, hl]
    · let s' : EbsState G := (s.1, Function.update s.2 ⟨s(u, v), he⟩ .pos)
      refine ⟨s', hpos s s' ⟨s(u, v), he⟩ ?_, Nat.add_lt_add_left (negSignCount_update_pos hl) _⟩
      rw [ebsEdgeProb_mk, ebsPairProb_def]
      simp [s', hu, hv, hl]

/-- The Markov kernel induced by `ebsTransitionMatrix G R'` is an absorbing Markov kernel. -/
theorem ebsKernel_isAbsorbingChain (G : SimpleGraph V) [DecidableRel G.Adj] (R' : ℝ)
    [MeasurableSpace (EbsState G)] [MeasurableSingletonClass (EbsState G)]
    (hE : G.edgeFinset.Nonempty) (h0 : 0 ≤ R') (h1 : R' ≤ 1) :
    (Matrix.rowStochastic.toKernel
      ((isStochasticMatrix_ebsTransitionMatrix G hE h0 h1).toRowStochastic)).IsAbsorbingChain :=
  (ebsTransitionMatrix_isAbsorbingChain G R' hE h0 h1).isAbsorbingChain_toKernel

/-- Almost every `EBS` trajectory reaches an all-positive absorbing configuration in finite time
and remains there permanently, with finite expected absorption time. -/
theorem ebsKernel_ae_eventually_absorbing_and_finite_hitting_time
    (G : SimpleGraph V) [DecidableRel G.Adj] (R' : ℝ)
    [MeasurableSpace (EbsState G)] [MeasurableSingletonClass (EbsState G)]
    (hE : G.edgeFinset.Nonempty) (h0 : 0 ≤ R') (h1 : R' ≤ 1)
    (ν : Measure (EbsState G)) (s₀ : EbsState G) :
    let κ := Matrix.rowStochastic.toKernel
      ((isStochasticMatrix_ebsTransitionMatrix G hE h0 h1).toRowStochastic)
    (∀ᵐ ω ∂TauCeti.Probability.markovChainLaw ν κ,
      ∃ N : ℕ, (∀ e ∈ G.edgeFinset, (edgePairType (ω N).1 (ebsSign G (ω N)) e).IsPositive) ∧
        ∀ n : ℕ, N ≤ n → ω n = ω N) ∧
    κ.meanSetHittingTime {y | κ.IsAbsorbingState y} s₀ ≠ ⊤ := by
  dsimp only
  let hStoch := isStochasticMatrix_ebsTransitionMatrix G hE h0 h1
  let κ := Matrix.rowStochastic.toKernel hStoch.toRowStochastic
  have hchain : κ.IsAbsorbingChain :=
    (ebsTransitionMatrix_isAbsorbingChain G R' hE h0 h1).isAbsorbingChain_toKernel
  refine ⟨?_, κ.meanSetHittingTime_ne_top_of_isAbsorbingChain hchain s₀⟩
  filter_upwards [κ.ae_eventually_isAbsorbingState_of_isAbsorbingChain hchain ν] with ω ⟨N, hN⟩
  exact ⟨N, (ebs_isAbsorbingState_iff G hE h0 h1 (ω N)).mp
    ((Matrix.isAbsorbingState_iff_toKernel hStoch (ω N)).mpr hN.1), hN.2⟩

end EBS

end MicroscopicChains

end

end

end Papers.arxiv_2403_10938
