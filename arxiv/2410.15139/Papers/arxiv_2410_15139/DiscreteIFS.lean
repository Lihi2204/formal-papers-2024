module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Martyn, "The discrete charm of
   iterated function systems. A computer scientist's perspective on approximation of IFS
   invariant sets and measures", arXiv:2410.15139, https://arxiv.org/abs/2410.15139v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15139.GridAndAbsorbing
public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import PaperLib.Dynamics.Ergodic.OccupationWeakConvergence
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Kernel.CountableSampler
public import TauCeti.Probability.Kernel.Reachability
public import TauCeti.Probability.Kernel.ClosedClass.Basic
public import TauCeti.Probability.MarkovChain.Recurrence
public import TauCeti.Probability.MarkovChain.Simulation
public import TauCeti.Probability.Process.Occupation
public import Mathlib.Data.Set.Card
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Analysis.Real.Cardinality
import TauCeti.Probability.Kernel.ClosedClass.Invariance
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.MarkovChain.ClosedClass
import TauCeti.Probability.MarkovChain.Occupation
import TauCeti.Probability.MarkovChain.Reachability

/-!
# Discrete Iterated Function Systems, Markov Classes, and Invariant Measures

Formalization of Sections 6.1–6.3 (`\label{Sec_DIFS}`, lines 662–896) of Tomasz Martyn, *"The
discrete charm of iterated function systems. A computer scientist's perspective on approximation of
IFS invariant sets and measures"*, `arXiv:2410.15139v1`.

* Def. 6.1, Eq. (6.1): `DIFS`, `DIFS.ofLatticeSubset`, `DIFS.ofLattice`, `DIFS.kernel`.
* Def. 6.2, Thm. 6.1: `ReachesPos`, `CommunicatesPos`, `IsPosIrreducible`,
  `IsPosCommunicatingClass`, `transientStates`, `recurrentClasses`, `posRecurrentClasses`.
* Thm. 6.2, Lem. 6.3, Thm. 6.4: Hutchinson characterization, minimal component inclusion, and
  attractor count bounds.
* Cor. 6.5, Cor. 6.6 & RIA: stationary measure existence/uniqueness/uncountability, orbit coverage,
  empirical frequency/weak occupation convergence, and explicit RIA realizations.
* Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2410_15139

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BoundedContinuousFunction ENNReal NNReal ProbabilityTheory Topology

/-! ### Section 6.1: Discrete Iterated Function Systems and Transition Kernels -/

section DIFSDefinition

/-- A discrete iterated function system with place-dependent positive probabilities on `S` and
finite index type `ι`. -/
@[ext]
structure DIFS (S ι : Type*) [Fintype ι] where
  /-- Indexed family of self-maps on `S`. -/
  maps : ι → S → S
  /-- Place-dependent probability weight functions. -/
  weights : ι → S → ℝ
  /-- Strict positivity of every weight at every state. -/
  weights_pos : ∀ i x, 0 < weights i x
  /-- Weights at each state sum to `1`. -/
  weights_sum_one : ∀ x, ∑ i : ι, weights i x = 1

namespace DIFS

/-- Construct a `DIFS` on `S₀` from ambient maps preserving `S₀` and positive weights. -/
def ofLatticeSubset {E : Type*} (S₀ : Set E) {ι : Type*} [Fintype ι] (w : ι → E → E)
    (hw : ∀ i, MapsTo (w i) S₀ S₀) (p : ι → E → ℝ)
    (hp_pos : ∀ i, ∀ x ∈ S₀, 0 < p i x) (hp_sum : ∀ x ∈ S₀, ∑ i : ι, p i x = 1) : DIFS S₀ ι where
  maps i x := ⟨w i x.1, hw i x.2⟩
  weights i x := p i x.1
  weights_pos i x := hp_pos i x.1 x.2
  weights_sum_one x := hp_sum x.1 x.2

/-- Construct a `DIFS` on the full $\delta$-lattice `discretizationLattice b δ`. -/
noncomputable def ofLattice {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) {ι : Type*} [Fintype ι] (w : ι → E → E)
    (hw : ∀ i, MapsTo (w i) (discretizationLattice b δ) (discretizationLattice b δ))
    (p : ι → E → ℝ) (hp_pos : ∀ i, ∀ x ∈ discretizationLattice b δ, 0 < p i x)
    (hp_sum : ∀ x ∈ discretizationLattice b δ, ∑ i : ι, p i x = 1) :
    DIFS (discretizationLattice b δ) ι :=
  ofLatticeSubset (discretizationLattice b δ) w hw p hp_pos hp_sum

lemma countable_of_subset_lattice {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Module.Basis (Fin n) ℝ E} {δ : ℝ} {S₀ : Set E}
    (hS₀ : S₀ ⊆ discretizationLattice b δ) : Countable S₀ :=
  ((countable_discretizationLattice b δ).mono hS₀).to_subtype

section Basic

variable {S ι : Type*} [Fintype ι]

lemma weights_nonneg (d : DIFS S ι) (i : ι) (x : S) : 0 ≤ d.weights i x := (d.weights_pos i x).le

lemma weights_le_one (d : DIFS S ι) (i : ι) (x : S) : d.weights i x ≤ 1 :=
  d.weights_sum_one x ▸
    Finset.single_le_sum (fun j _ ↦ d.weights_nonneg j x) (Finset.mem_univ i)

lemma nonempty_index (d : DIFS S ι) (x : S) : Nonempty ι := by
  by_contra h; rw [not_nonempty_iff] at h; simpa using d.weights_sum_one x

/-- The place-dependent index probability mass function at state `x : S`. -/
noncomputable def weightPMF (d : DIFS S ι) (x : S) : PMF ι :=
  PMF.ofFintype (fun i : ι ↦ ENNReal.ofReal (d.weights i x)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ d.weights_nonneg i x),
      d.weights_sum_one x, ENNReal.ofReal_one]

@[simp, grind =]
lemma weightPMF_apply (d : DIFS S ι) (x : S) (i : ι) :
    d.weightPMF x i = ENNReal.ofReal (d.weights i x) := rfl

/-- The one-step transition probability mass function at state `x : S`. -/
noncomputable def rowPMF (d : DIFS S ι) (x : S) : PMF S := (d.weightPMF x).map (fun i ↦ d.maps i x)

@[simp, grind =]
lemma rowPMF_apply (d : DIFS S ι) (x y : S) :
    d.rowPMF x y =
      ENNReal.ofReal (∑ i : ι, ({y} : Set S).indicator (fun _ ↦ d.weights i x) (d.maps i x)) := by
  classical
  rw [rowPMF, PMF.map_apply, tsum_fintype, ENNReal.ofReal_sum_of_nonneg
    (fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ d.weights_nonneg i x) _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : d.maps i x = y <;> [simp [hi]; simp [hi, Ne.symm hi]]

/-- The homogeneous Markov transition kernel on `S` associated with a `DIFS` (Eq. (6.1)). -/
noncomputable def kernel (d : DIFS S ι) [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] : Kernel S S := Kernel.ofPMF d.rowPMF

instance instIsMarkovKernelKernel (d : DIFS S ι) [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] : IsMarkovKernel d.kernel :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF d.rowPMF))

/-- Eq. (6.1): one-step transition entry from `x` to `y`. -/
@[simp]
theorem kernel_apply_singleton (d : DIFS S ι) [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (x y : S) :
    d.kernel x {y} =
      ENNReal.ofReal (∑ i : ι, ({y} : Set S).indicator (fun _ ↦ d.weights i x) (d.maps i x)) := by
  rw [kernel, Kernel.ofPMF_apply_singleton, rowPMF_apply]

/-- General measurable-set evaluation for the DIFS Markov kernel `d.kernel`. -/
lemma kernel_apply (d : DIFS S ι) [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (x : S) {t : Set S} (ht : MeasurableSet t) :
    d.kernel x t = ∑ i : ι, ENNReal.ofReal (d.weights i x) * t.indicator 1 (d.maps i x) := by
  classical
  let _ : MeasurableSpace ι := ⊤
  let _ : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  rw [kernel, Kernel.ofPMF_apply, rowPMF,
    PMF.toMeasure_map_apply (f := fun i ↦ d.maps i x) (p := d.weightPMF x)
      (s := t) (measurable_of_countable _) ht,
    PMF.toMeasure_apply_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Set.indicator_apply, weightPMF_apply]
  by_cases hi : d.maps i x ∈ t <;> simp [hi]

/-- `if`-expression form of Eq. (6.1) when `S` has decidable equality. -/
theorem kernel_apply_singleton_ite (d : DIFS S ι) [DecidableEq S] [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (x y : S) :
    d.kernel x {y} = ENNReal.ofReal (∑ i : ι, if d.maps i x = y then d.weights i x else 0) := by
  rw [kernel_apply_singleton]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : d.maps i x = y <;> simp [hi]

/-- A transition from `x` to `y` has positive probability iff some DIFS map sends `x` to `y`. -/
theorem kernel_apply_singleton_pos_iff (d : DIFS S ι) [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (x y : S) : 0 < d.kernel x {y} ↔ ∃ i : ι, d.maps i x = y := by
  rw [kernel_apply_singleton, ENNReal.ofReal_pos]
  refine ⟨fun hpos ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · by_contra hno; push Not at hno
    have hzero : (∑ i : ι, ({y} : Set S).indicator (fun _ ↦ d.weights i x) (d.maps i x)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hno i) _
    linarith
  · have hind : ({y} : Set S).indicator (fun _ ↦ d.weights i x) (d.maps i x) = d.weights i x :=
      Set.indicator_of_mem (Set.mem_singleton_iff.mpr hi) _
    exact (d.weights_pos i x).trans_le <| hind.symm.trans_le <| Finset.single_le_sum
      (f := fun j ↦ ({y} : Set S).indicator (fun _ ↦ d.weights j x) (d.maps j x))
      (fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ d.weights_nonneg j x) _) (Finset.mem_univ i)

end Basic

end DIFS

/-- Concrete non-trivial two-state DIFS on `Bool` with place-dependent probabilities. -/
noncomputable def twoStateDIFS : DIFS Bool (Fin 2) where
  maps i b := if i = 0 then !b else b
  weights i b :=
    if i = 0 then (if b then 1 / 3 else 2 / 3) else (if b then 2 / 3 else 1 / 3)
  weights_pos i b := by fin_cases i <;> cases b <;> norm_num
  weights_sum_one b := by cases b <;> norm_num [Fin.sum_univ_two]

end DIFSDefinition

/-! ### Section 6.1–6.2: Positive-Step Accessibility, Communication Classes, and Decomposition -/

section MarkovClasses

variable {S : Type*} [MeasurableSpace S]

private lemma eq_of_pow_zero_apply_pos [MeasurableSingletonClass S] {κ : Kernel S S} {x y : S}
    (h : 0 < (κ ^ 0) x {y}) : y = x := by
  by_contra hne
  rw [show (κ ^ 0 : Kernel S S) = Kernel.id from rfl, Kernel.id_apply,
    Measure.dirac_apply' _ (measurableSet_singleton y),
    Set.indicator_of_notMem (by simpa only [Set.mem_singleton_iff, eq_comm] using hne)] at h
  exact lt_irrefl 0 h

/-- Positive-step accessibility (`\label{Markov_def}`(a), $\mathbb{N} = \{1, 2, \dots\}$). -/
def ReachesPos (κ : Kernel S S) (x y : S) : Prop := ∃ k : ℕ, 1 ≤ k ∧ 0 < (κ ^ k) x {y}

lemma ReachesPos.reaches {κ : Kernel S S} {x y : S} (h : ReachesPos κ x y) : κ.Reaches x y :=
  let ⟨k, _, hk⟩ := h; (Kernel.reaches_def x y).mpr ⟨k, hk⟩

lemma reachesPos_of_pos {κ : Kernel S S} {x y : S} (h : 0 < κ x {y}) : ReachesPos κ x y :=
  ⟨1, le_rfl, by simpa only [pow_one] using h⟩

lemma ReachesPos.of_reaches_of_ne [MeasurableSingletonClass S] {κ : Kernel S S} {x y : S}
    (h : κ.Reaches x y) (hne : x ≠ y) : ReachesPos κ x y := by
  rcases (Kernel.reaches_def x y).mp h with ⟨_ | k, hk⟩
  · exact (hne (eq_of_pow_zero_apply_pos hk).symm).elim
  · exact ⟨k + 1, Nat.succ_pos k, hk⟩

lemma reaches_iff_eq_or_reachesPos [MeasurableSingletonClass S] {κ : Kernel S S} {x y : S} :
    κ.Reaches x y ↔ x = y ∨ ReachesPos κ x y :=
  ⟨fun h ↦ by by_cases hxy : x = y <;>
    [exact Or.inl hxy; exact Or.inr (ReachesPos.of_reaches_of_ne h hxy)],
    fun h ↦ h.elim (fun heq ↦ heq ▸ Kernel.Reaches.refl x) ReachesPos.reaches⟩

lemma ReachesPos.trans {κ : Kernel S S} {x y z : S} (hxy : ReachesPos κ x y)
    (hyz : ReachesPos κ y z) : ReachesPos κ x z :=
  let ⟨m, hm, hmx⟩ := hxy; let ⟨n, _, hny⟩ := hyz
  ⟨m + n, le_add_of_le_left hm, Kernel.pow_add_apply_pos hmx hny⟩

/-- Positive-step mutual communication (`\label{Markov_def}`(a)). -/
def CommunicatesPos (κ : Kernel S S) (x y : S) : Prop := ReachesPos κ x y ∧ ReachesPos κ y x

lemma CommunicatesPos.communicates {κ : Kernel S S} {x y : S} (h : CommunicatesPos κ x y) :
    κ.Communicates x y := (Kernel.communicates_def x y).mpr ⟨h.1.reaches, h.2.reaches⟩

lemma CommunicatesPos.symm {κ : Kernel S S} {x y : S} (h : CommunicatesPos κ x y) :
    CommunicatesPos κ y x := ⟨h.2, h.1⟩

lemma CommunicatesPos.trans {κ : Kernel S S} {x y z : S} (hxy : CommunicatesPos κ x y)
    (hyz : CommunicatesPos κ y z) : CommunicatesPos κ x z := ⟨hxy.1.trans hyz.1, hyz.2.trans hxy.2⟩

/-- Positive-step irreducibility (`\label{Markov_def}`(b)). -/
def IsPosIrreducible (κ : Kernel S S) : Prop := ∀ x y : S, ReachesPos κ x y

lemma IsPosIrreducible.isIrreducible {κ : Kernel S S} (h : IsPosIrreducible κ) :
    Kernel.IsIrreducible Measure.count κ :=
  Kernel.isIrreducible_count_iff_forall_reaches.mpr fun x y ↦ (h x y).reaches

lemma isPosIrreducible_iff_isIrreducible_of_nontrivial [MeasurableSingletonClass S] [Nontrivial S]
    {κ : Kernel S S} : IsPosIrreducible κ ↔ Kernel.IsIrreducible Measure.count κ := by
  refine ⟨IsPosIrreducible.isIrreducible, fun hirr x y ↦ ?_⟩
  have : Kernel.IsIrreducible Measure.count κ := hirr
  by_cases hxy : x = y
  · subst hxy; obtain ⟨z, hzx⟩ := exists_ne x
    exact (ReachesPos.of_reaches_of_ne ((Kernel.reaches_def x z).mpr
      (Kernel.exists_pos_pow_apply_singleton x z)) hzx.symm).trans
      (ReachesPos.of_reaches_of_ne ((Kernel.reaches_def z x).mpr
        (Kernel.exists_pos_pow_apply_singleton z x)) hzx)
  · exact ReachesPos.of_reaches_of_ne
      ((Kernel.reaches_def x y).mpr (Kernel.exists_pos_pow_apply_singleton (κ := κ) x y)) hxy

/-- Positive-step communication class (`\label{Markov_def}`(c)). -/
def IsPosCommunicatingClass (κ : Kernel S S) (C : Set S) : Prop :=
  C.Nonempty ∧ (∀ x ∈ C, ∀ y ∈ C, ReachesPos κ x y) ∧
    ∀ x ∈ C, ∀ y : S, ReachesPos κ x y → ReachesPos κ y x → y ∈ C

lemma IsPosCommunicatingClass.reachesPos_self {κ : Kernel S S} {C : Set S}
    (hC : IsPosCommunicatingClass κ C) {x : S} (hx : x ∈ C) : ReachesPos κ x x := hC.2.1 x hx x hx

lemma IsPosCommunicatingClass.eq_communicatingClass [MeasurableSingletonClass S]
    {κ : Kernel S S} {C : Set S} (hC : IsPosCommunicatingClass κ C) {x : S} (hx : x ∈ C) :
    C = κ.communicatingClass x := by
  ext y; rw [Kernel.mem_communicatingClass_iff, Kernel.communicates_def]
  refine ⟨fun hy ↦ ⟨(hC.2.1 x hx y hy).reaches, (hC.2.1 y hy x hx).reaches⟩, fun ⟨hxy, hyx⟩ ↦ ?_⟩
  by_cases heq : x = y
  · exact heq ▸ hx
  · exact hC.2.2 x hx y (ReachesPos.of_reaches_of_ne hxy heq)
      (ReachesPos.of_reaches_of_ne hyx (Ne.symm heq))

lemma isPosCommunicatingClass_communicatingClass_of_reachesPos [MeasurableSingletonClass S]
    {κ : Kernel S S} {x : S} (hxx : ReachesPos κ x x) :
    IsPosCommunicatingClass κ (κ.communicatingClass x) := by
  refine ⟨⟨x, by simp⟩, fun y hy z hz ↦ ?_, fun y hy z hyz hzy ↦ ?_⟩
  · rw [Kernel.mem_communicatingClass_iff, Kernel.communicates_def] at hy hz
    rcases reaches_iff_eq_or_reachesPos.mp hy.2 with rfl | hyx
    · rcases reaches_iff_eq_or_reachesPos.mp hz.1 with rfl | hxz <;> assumption
    · rcases reaches_iff_eq_or_reachesPos.mp hz.1 with rfl | hxz
      · exact hyx
      · exact hyx.trans hxz
  · rw [Kernel.mem_communicatingClass_iff] at hy ⊢
    exact hy.trans ((Kernel.communicates_def y z).mpr ⟨hyz.reaches, hzy.reaches⟩)

lemma isClosedSet_iff_forall_reachesPos_mem [Countable S] [MeasurableSingletonClass S]
    {κ : Kernel S S} {C : Set S} :
    κ.IsClosedSet C ↔ ∀ x ∈ C, ∀ y, ReachesPos κ x y → y ∈ C := by
  rw [Kernel.isClosedSet_iff_forall_reaches_mem]
  refine ⟨fun h x hx y hy ↦ h x hx y hy.reaches, fun h x hx y hy ↦ ?_⟩
  rcases reaches_iff_eq_or_reachesPos.mp hy with rfl | hy' <;> [exact hx; exact h x hx y hy']

/-- The set $\mathcal{T}$ of all transient states of `κ`. -/
def transientStates (κ : Kernel S S) [IsMarkovKernel κ] : Set S := {x : S | κ.IsTransient x}

/-- The family $\mathcal{A}_{\mathcal{F}}$ of recurrent classes. -/
def recurrentClasses (κ : Kernel S S) [IsMarkovKernel κ] : Set (Set S) :=
  {A : Set S | ∃ x : S, κ.IsRecurrent x ∧ A = κ.communicatingClass x}

/-- The positive recurrent subfamily $\mathcal{A}^+_{\mathcal{F}}$. -/
def posRecurrentClasses (κ : Kernel S S) [IsMarkovKernel κ] : Set (Set S) :=
  {A ∈ recurrentClasses κ | ∀ x ∈ A, κ.IsPositiveRecurrent x}

section Decomposition

variable {κ : Kernel S S} [IsMarkovKernel κ]

@[simp, grind =]
lemma mem_transientStates_iff {x : S} : x ∈ transientStates κ ↔ κ.IsTransient x := Iff.rfl

lemma posRecurrentClasses_subset_recurrentClasses :
    posRecurrentClasses κ ⊆ recurrentClasses κ := fun _ hA ↦ hA.1

lemma isRecurrent_reachesPos_self [MeasurableSingletonClass S] {x : S} (hx : κ.IsRecurrent x) :
    ReachesPos κ x x := by
  have htop := Kernel.isRecurrent_iff_tsum_eq_top.mp hx
  by_contra hno; simp only [ReachesPos, not_exists, not_and, not_lt, nonpos_iff_eq_zero] at hno
  rw [tsum_eq_single 0 fun k hk ↦ hno k (Nat.one_le_iff_ne_zero.mpr hk),
    show (κ ^ 0 : Kernel S S) = Kernel.id from rfl, Kernel.id_apply,
    Measure.dirac_apply_of_mem (Set.mem_singleton x)] at htop
  exact ENNReal.one_ne_top htop

lemma nonempty_of_mem_recurrentClasses {A : Set S} (hA : A ∈ recurrentClasses κ) : A.Nonempty :=
  let ⟨x, _, h⟩ := hA; ⟨x, h ▸ by simp⟩

lemma isRecurrent_of_mem_recurrentClasses [MeasurableSingletonClass S] {A : Set S}
    (hA : A ∈ recurrentClasses κ) {y : S} (hy : y ∈ A) : κ.IsRecurrent y :=
  let ⟨x, hx, h⟩ := hA
  ((Kernel.mem_communicatingClass_iff x y).mp (h ▸ hy)).isRecurrent_iff.mp hx

lemma eq_communicatingClass_of_mem_recurrentClasses {A : Set S} (hA : A ∈ recurrentClasses κ)
    {y : S} (hy : y ∈ A) : A = κ.communicatingClass y := by
  obtain ⟨x, _, rfl⟩ := hA; ext z
  have hxy := (Kernel.mem_communicatingClass_iff x y).mp hy
  simp only [Kernel.mem_communicatingClass_iff]
  exact ⟨fun hxz ↦ hxy.symm.trans hxz, fun hyz ↦ hxy.trans hyz⟩

lemma isClosedSet_of_mem_recurrentClasses [Countable S] [MeasurableSingletonClass S] {A : Set S}
    (hA : A ∈ recurrentClasses κ) : κ.IsClosedSet A :=
  let ⟨_, hx, h⟩ := hA; h ▸ hx.isClosedSet_communicatingClass

lemma isPosCommunicatingClass_of_mem_recurrentClasses [MeasurableSingletonClass S] {A : Set S}
    (hA : A ∈ recurrentClasses κ) : IsPosCommunicatingClass κ A :=
  let ⟨_, hx, h⟩ := hA
  h ▸ isPosCommunicatingClass_communicatingClass_of_reachesPos (isRecurrent_reachesPos_self hx)

lemma isMarkovKernel_subtype_of_mem_recurrentClasses [Countable S] [MeasurableSingletonClass S]
    {A : Set S} (hA : A ∈ recurrentClasses κ) :
    IsMarkovKernel (κ.subtype (Set.to_countable A).measurableSet) :=
  (Kernel.isMarkovKernel_subtype_iff_isClosedSet _).mpr (isClosedSet_of_mem_recurrentClasses hA)

lemma isIrreducible_subtype_of_mem_recurrentClasses [Countable S] [MeasurableSingletonClass S]
    {A : Set S} (hA : A ∈ recurrentClasses κ) :
    Kernel.IsIrreducible Measure.count (κ.subtype (Set.to_countable A).measurableSet) := by
  rw [Kernel.isIrreducible_subtype_iff _ (isClosedSet_of_mem_recurrentClasses hA)]
  intro x hx y hy; obtain ⟨z, _, rfl⟩ := hA
  exact ((Kernel.mem_communicatingClass_iff z x).mp hx).symm.trans
    ((Kernel.mem_communicatingClass_iff z y).mp hy)

/-- Uniqueness characterization of `recurrentClasses`. -/
theorem mem_recurrentClasses_iff_closed_communicating [Countable S] [MeasurableSingletonClass S]
    {A : Set S} :
    A ∈ recurrentClasses κ ↔
      A.Nonempty ∧ κ.IsClosedSet A ∧ (∀ x ∈ A, ∀ y ∈ A, κ.Communicates x y) ∧
        ∀ x ∈ A, κ.IsRecurrent x := by
  refine ⟨fun hA ↦ ⟨nonempty_of_mem_recurrentClasses hA, isClosedSet_of_mem_recurrentClasses hA,
    fun x hx y hy ↦ ?_, fun x hx ↦ isRecurrent_of_mem_recurrentClasses hA hx⟩, ?_⟩
  · obtain ⟨z, _, rfl⟩ := hA
    exact ((Kernel.mem_communicatingClass_iff z x).mp hx).symm.trans
      ((Kernel.mem_communicatingClass_iff z y).mp hy)
  · rintro ⟨⟨x, hx⟩, hclosed, hcomm, hrec⟩; refine ⟨x, hrec x hx, ?_⟩; ext y
    refine ⟨fun hy ↦ (Kernel.mem_communicatingClass_iff x y).mpr (hcomm x hx y hy), fun hy ↦ ?_⟩
    exact hclosed.mem_of_reaches (Set.to_countable A).measurableSet hx
      ((Kernel.communicates_def x y).mp ((Kernel.mem_communicatingClass_iff x y).mp hy)).1

lemma eq_of_mem_recurrentClasses_of_inter_nonempty {A₁ A₂ : Set S}
    (h₁ : A₁ ∈ recurrentClasses κ) (h₂ : A₂ ∈ recurrentClasses κ) (hne : (A₁ ∩ A₂).Nonempty) :
    A₁ = A₂ :=
  let ⟨_, hz₁, hz₂⟩ := hne
  (eq_communicatingClass_of_mem_recurrentClasses h₁ hz₁).trans
    (eq_communicatingClass_of_mem_recurrentClasses h₂ hz₂).symm

theorem pairwiseDisjoint_recurrentClasses : (recurrentClasses κ).PairwiseDisjoint id := by
  intro A₁ h₁ A₂ h₂ hne; rw [Function.onFun_apply, id_eq, Set.disjoint_left]
  exact fun z hz₁ hz₂ ↦ hne (eq_of_mem_recurrentClasses_of_inter_nonempty h₁ h₂ ⟨z, hz₁, hz₂⟩)

theorem countable_recurrentClasses [Countable S] : (recurrentClasses κ).Countable :=
  (Set.countable_range fun x : S ↦ κ.communicatingClass x).mono <| by
    rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩

theorem sUnion_recurrentClasses_eq_compl_transientStates [MeasurableSingletonClass S] :
    ⋃₀ recurrentClasses κ = (transientStates κ)ᶜ := by
  ext x; simp only [Set.mem_sUnion, Set.mem_compl_iff, mem_transientStates_iff,
    Kernel.isTransient_iff, not_not]
  exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hxy⟩ ↦
      ((Kernel.mem_communicatingClass_iff y x).mp hxy).isRecurrent_iff.mp hy,
    fun hx ↦ ⟨κ.communicatingClass x, ⟨x, hx, rfl⟩, by simp⟩⟩

theorem disjoint_transientStates_sUnion_recurrentClasses [MeasurableSingletonClass S] :
    Disjoint (transientStates κ) (⋃₀ recurrentClasses κ) :=
  sUnion_recurrentClasses_eq_compl_transientStates (κ := κ) ▸ disjoint_compl_right

theorem transientStates_union_sUnion_recurrentClasses [MeasurableSingletonClass S] :
    transientStates κ ∪ ⋃₀ recurrentClasses κ = Set.univ :=
  sUnion_recurrentClasses_eq_compl_transientStates (κ := κ) ▸ Set.union_compl_self _

lemma mem_posRecurrentClasses_iff_exists [MeasurableSingletonClass S] {A : Set S} :
    A ∈ posRecurrentClasses κ ↔ A ∈ recurrentClasses κ ∧ ∃ x ∈ A, κ.IsPositiveRecurrent x := by
  refine ⟨fun ⟨hA, hall⟩ ↦ ?_, fun ⟨hA, x, hxA, hx⟩ ↦ ⟨hA, fun y hyA ↦ ?_⟩⟩
  · obtain ⟨x, hxA⟩ := nonempty_of_mem_recurrentClasses hA; exact ⟨hA, x, hxA, hall x hxA⟩
  · obtain ⟨z, _, rfl⟩ := hA
    exact (((Kernel.mem_communicatingClass_iff z x).mp hxA).symm.trans
      ((Kernel.mem_communicatingClass_iff z y).mp hyA)).isPositiveRecurrent_iff.mp hx

lemma mem_posRecurrentClasses_iff [MeasurableSingletonClass S] {A : Set S} :
    A ∈ posRecurrentClasses κ ↔ ∃ x : S, κ.IsPositiveRecurrent x ∧ A = κ.communicatingClass x := by
  rw [mem_posRecurrentClasses_iff_exists]
  exact ⟨fun ⟨hA, x, hxA, hx⟩ ↦ ⟨x, hx, eq_communicatingClass_of_mem_recurrentClasses hA hxA⟩,
    fun ⟨x, hx, h⟩ ↦ h ▸ ⟨⟨x, hx.isRecurrent, rfl⟩, x, by simp, hx⟩⟩

section FiniteStateSpace

variable [Finite S]

lemma mem_recurrentClasses_iff_isClosed_communicatingClass_of_finite [MeasurableSingletonClass S]
    (x : S) :
    κ.communicatingClass x ∈ recurrentClasses κ ↔ κ.IsClosedSet (κ.communicatingClass x) := by
  refine ⟨fun h ↦ isClosedSet_of_mem_recurrentClasses h, fun hclosed ↦ ⟨x, ?_, rfl⟩⟩
  have hmeas := κ.measurableSet_communicatingClass x
  have : IsMarkovKernel (κ.subtype hmeas) :=
    (Kernel.isMarkovKernel_subtype_iff_isClosedSet hmeas).mpr hclosed
  have : Kernel.IsIrreducible Measure.count (κ.subtype hmeas) :=
    Kernel.isIrreducible_subtype_communicatingClass x
  exact (Kernel.isRecurrent_subtype_iff κ hmeas ⟨x, by simp⟩).mp
    (Kernel.isRecurrent_of_finite (κ := κ.subtype hmeas) ⟨x, by simp⟩)

theorem posRecurrentClasses_eq_recurrentClasses_of_finite [MeasurableSingletonClass S] :
    posRecurrentClasses κ = recurrentClasses κ := by
  ext A; exact ⟨fun hA ↦ hA.1, fun hA ↦ ⟨hA, fun x hxA ↦
    (isRecurrent_of_mem_recurrentClasses hA hxA).isPositiveRecurrent_of_finite⟩⟩

theorem nonempty_recurrentClasses_of_finite [MeasurableSingletonClass S] [Nonempty S] :
    (recurrentClasses κ).Nonempty :=
  let ⟨y, hy⟩ := Kernel.exists_isRecurrent (κ := κ); ⟨κ.communicatingClass y, y, hy, rfl⟩

theorem nonempty_sUnion_recurrentClasses_of_finite [MeasurableSingletonClass S] [Nonempty S] :
    (⋃₀ recurrentClasses κ).Nonempty :=
  let ⟨y, hy⟩ := Kernel.exists_isRecurrent (κ := κ)
  ⟨y, κ.communicatingClass y, ⟨y, hy, rfl⟩, by simp⟩

theorem finite_recurrentClasses_of_finite : (recurrentClasses κ).Finite :=
  (Set.finite_range fun x : S ↦ κ.communicatingClass x).subset <| by
    rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩

theorem ncard_recurrentClasses_le_natCard_of_finite : (recurrentClasses κ).ncard ≤ Nat.card S := by
  let rep : recurrentClasses κ → S := fun A ↦ (nonempty_of_mem_recurrentClasses A.2).some
  have hinj : Function.Injective rep := fun A₁ A₂ h ↦ Subtype.ext <|
    eq_of_mem_recurrentClasses_of_inter_nonempty A₁.2 A₂.2
      ⟨rep A₁, (nonempty_of_mem_recurrentClasses A₁.2).some_mem,
        h ▸ (nonempty_of_mem_recurrentClasses A₂.2).some_mem⟩
  rw [Set.ncard_def]; exact Nat.card_le_card_of_injective rep hinj

private lemma sUnion_recurrentClasses_eq_setOf_isClosedSet [MeasurableSingletonClass S] :
    ⋃₀ recurrentClasses κ = {x : S | κ.IsClosedSet (κ.communicatingClass x)} := by
  ext x; simp only [Set.mem_sUnion, Set.mem_ofPred_eq]
  refine ⟨fun ⟨A, hA, hxA⟩ ↦ ?_, fun hclosed ↦ ⟨κ.communicatingClass x,
    (mem_recurrentClasses_iff_isClosed_communicatingClass_of_finite x).mpr hclosed, by simp⟩⟩
  rw [eq_communicatingClass_of_mem_recurrentClasses hA hxA] at hA
  exact isClosedSet_of_mem_recurrentClasses hA

/-- Theorem 6.1 (finite-space hitting): a.s. finite-time entry into `⋃₀ recurrentClasses κ`. -/
theorem ae_hittingAfter_sUnion_recurrentClasses_ne_top_of_finite [MeasurableSingletonClass S]
    (ν : Measure S) :
    ∀ᵐ ω ∂markovChainLaw ν κ, hittingAfter (fun n ω ↦ ω n) (⋃₀ recurrentClasses κ) 0 ω ≠ ⊤ := by
  rw [sUnion_recurrentClasses_eq_setOf_isClosedSet]
  exact κ.ae_hittingAfter_isClosedSet_communicatingClass_ne_top ν

/-- Positive-time hitting version of Theorem 6.1 ($\mathbb{N} = \{1, 2, \dots\}$). -/
theorem ae_hittingAfter_one_sUnion_recurrentClasses_ne_top_of_finite [MeasurableSingletonClass S]
    (ν : Measure S) :
    ∀ᵐ ω ∂markovChainLaw ν κ, hittingAfter (fun n ω ↦ ω n) (⋃₀ recurrentClasses κ) 1 ω ≠ ⊤ := by
  filter_upwards [ae_hittingAfter_sUnion_recurrentClasses_ne_top_of_finite (κ := κ) ν,
    κ.ae_forall_reaches ν] with ω h0 hreach
  rcases (by simpa only [ne_eq, hittingAfter_eq_top_iff, zero_le, forall_const, not_forall,
    not_not] using h0 : ∃ n, ω n ∈ ⋃₀ recurrentClasses κ) with ⟨_ | n, hn⟩
  · obtain ⟨A, hA, hω0A⟩ := hn
    have hω1A := (isClosedSet_of_mem_recurrentClasses hA).mem_of_reaches
      (Set.to_countable A).measurableSet hω0A (hreach 0 1 (Nat.zero_le 1))
    exact ne_top_of_le_ne_top WithTop.coe_ne_top (hittingAfter_le_of_mem le_rfl ⟨A, hA, hω1A⟩)
  · exact ne_top_of_le_ne_top WithTop.coe_ne_top (hittingAfter_le_of_mem (Nat.succ_pos n) hn)

theorem markovChainLaw_hittingAfter_sUnion_recurrentClasses_eq_one_of_finite
    [MeasurableSingletonClass S] (ν : Measure S) [IsProbabilityMeasure ν] :
    markovChainLaw ν κ
      {ω | hittingAfter (fun n ω ↦ ω n) (⋃₀ recurrentClasses κ) 1 ω ≠ ⊤} = 1 := by
  rw [← prob_compl_eq_zero_iff
    (measurableSet_hittingAfter_coord_ne_top (Set.to_countable _).measurableSet 1)]
  exact ae_iff.mp (ae_hittingAfter_one_sUnion_recurrentClasses_ne_top_of_finite (κ := κ) ν)

end FiniteStateSpace

theorem ncard_recurrentClasses_le_card_of_finite [Fintype S] :
    (recurrentClasses κ).ncard ≤ Fintype.card S := by
  simpa only [Nat.card_eq_fintype_card] using ncard_recurrentClasses_le_natCard_of_finite (κ := κ)

end Decomposition

end MarkovClasses

/-! ### Section 6.1–6.2: Hutchinson Operator Characterization and Attractor Bounds -/

section HutchinsonAndAttractors

variable {S ι : Type*} [Fintype ι] [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]

namespace DIFS

/-- Theorem 6.2(a): `C` is closed under the Markov chain iff it is
forward-invariant under `Dynamics.setHutchinsonOp d.maps`. -/
theorem isClosedSet_iff_setHutchinsonOp_subset (d : DIFS S ι) (C : Set S) :
    d.kernel.IsClosedSet C ↔ Dynamics.setHutchinsonOp d.maps C ⊆ C := by
  rw [Kernel.isClosedSet_def]; refine ⟨fun hclosed z hz ↦ ?_, fun hsub x hxC ↦ ?_⟩
  · obtain ⟨i, x, hxC, rfl⟩ := Dynamics.mem_setHutchinsonOp_iff.mp hz; by_contra hnot
    have hpos := (d.kernel_apply_singleton_pos_iff x (d.maps i x)).mpr ⟨i, rfl⟩
    have hle := measure_mono (μ := d.kernel x)
      (Set.singleton_subset_iff.mpr hnot : {d.maps i x} ⊆ Cᶜ)
    rw [hclosed x hxC] at hle; exact (lt_of_lt_of_le hpos hle).false
  · refine (measure_null_iff_singleton (Set.to_countable Cᶜ)).mpr fun y hy ↦ ?_; by_contra hne
    obtain ⟨i, hi⟩ := (d.kernel_apply_singleton_pos_iff x y).mp (pos_iff_ne_zero.mpr hne)
    exact hy (hsub (Dynamics.mem_setHutchinsonOp_iff.mpr ⟨i, x, hxC, hi⟩))

/-- Theorem 6.2(b), positive-step version. -/
theorem subset_setHutchinsonOp_of_isPosCommunicatingClass (d : DIFS S ι) {C : Set S}
    (hC : IsPosCommunicatingClass d.kernel C) : C ⊆ Dynamics.setHutchinsonOp d.maps C := by
  intro x hxC; obtain ⟨k, hk1, hkpos⟩ := hC.reachesPos_self hxC
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk1)
  rw [Kernel.pow_add_apply_singleton d.kernel m 1 x x, pos_iff_ne_zero, Ne,
    tsum_eq_zero_iff] at hkpos
  push Not at hkpos; obtain ⟨y, hy⟩ := hkpos
  have hm_pos : 0 < (d.kernel ^ m) x {y} := pos_iff_ne_zero.mpr (left_ne_zero_of_mul hy)
  have h1_pos : 0 < d.kernel y {x} := by
    simpa only [pow_one, pos_iff_ne_zero] using right_ne_zero_of_mul hy
  have hyC : y ∈ C := by
    rcases m with _ | m
    · exact (eq_of_pow_zero_apply_pos hm_pos) ▸ hxC
    · exact hC.2.2 x hxC y ⟨m + 1, Nat.succ_pos m, hm_pos⟩ (reachesPos_of_pos h1_pos)
  obtain ⟨i, hi⟩ := (d.kernel_apply_singleton_pos_iff y x).mp h1_pos
  exact Dynamics.mem_setHutchinsonOp_iff.mpr ⟨i, y, hyC, hi⟩

/-- Theorem 6.2(b) for closed communicating classes. -/
theorem subset_setHutchinsonOp_of_isClosedSet_communicatingClass (d : DIFS S ι) (x : S)
    (hclosed : d.kernel.IsClosedSet (d.kernel.communicatingClass x)) :
    d.kernel.communicatingClass x ⊆
      Dynamics.setHutchinsonOp d.maps (d.kernel.communicatingClass x) := by
  obtain ⟨i⟩ := d.nonempty_index x
  have h1 := (d.kernel_apply_singleton_pos_iff x (d.maps i x)).mpr ⟨i, rfl⟩
  have hmem := hclosed.mem_of_reaches (d.kernel.measurableSet_communicatingClass x) (by simp)
    (Kernel.reaches_of_pos h1)
  have hback := ((Kernel.communicates_def x (d.maps i x)).mp
    ((Kernel.mem_communicatingClass_iff x (d.maps i x)).mp hmem)).2
  obtain ⟨m, hm⟩ := (Kernel.reaches_def (d.maps i x) x).mp hback
  have hxx : ReachesPos d.kernel x x := by
    rcases m with _ | m
    · exact reachesPos_of_pos
        ((congrArg (fun z ↦ d.kernel x {z}) (eq_of_pow_zero_apply_pos hm)).symm ▸ h1)
    · exact (reachesPos_of_pos h1).trans ⟨m + 1, Nat.succ_pos m, hm⟩
  exact d.subset_setHutchinsonOp_of_isPosCommunicatingClass
    (isPosCommunicatingClass_communicatingClass_of_reachesPos hxx)

/-- Theorem 6.2(b) for recurrent communicating classes. -/
theorem subset_setHutchinsonOp_of_isRecurrent (d : DIFS S ι) {x : S} (hx : d.kernel.IsRecurrent x) :
    d.kernel.communicatingClass x ⊆
      Dynamics.setHutchinsonOp d.maps (d.kernel.communicatingClass x) :=
  d.subset_setHutchinsonOp_of_isPosCommunicatingClass
    (isPosCommunicatingClass_communicatingClass_of_reachesPos (isRecurrent_reachesPos_self hx))

/-- Theorem 6.2(b) for nontrivial communicating classes. -/
theorem subset_setHutchinsonOp_of_nontrivial_communicatingClass (d : DIFS S ι) (x : S)
    (hne : (d.kernel.communicatingClass x).Nontrivial) :
    d.kernel.communicatingClass x ⊆
      Dynamics.setHutchinsonOp d.maps (d.kernel.communicatingClass x) := by
  obtain ⟨y, hy, z, hz, hyz⟩ := hne
  have hxx : ReachesPos d.kernel x x := by
    by_cases hyx : y = x
    · have hzx : z ≠ x := fun h ↦ hyz (hyx.trans h.symm)
      have hc := (Kernel.communicates_def x z).mp ((Kernel.mem_communicatingClass_iff x z).mp hz)
      exact (ReachesPos.of_reaches_of_ne hc.1 hzx.symm).trans (ReachesPos.of_reaches_of_ne hc.2 hzx)
    · have hc := (Kernel.communicates_def x y).mp ((Kernel.mem_communicatingClass_iff x y).mp hy)
      exact (ReachesPos.of_reaches_of_ne hc.1 (Ne.symm hyx)).trans
        (ReachesPos.of_reaches_of_ne hc.2 hyx)
  exact d.subset_setHutchinsonOp_of_isPosCommunicatingClass
    (isPosCommunicatingClass_communicatingClass_of_reachesPos hxx)

/-- Fixed-point corollary of Theorem 6.2 for recurrent classes `A`. -/
theorem setHutchinsonOp_eq_of_mem_recurrentClasses (d : DIFS S ι) {A : Set S}
    (hA : A ∈ recurrentClasses d.kernel) : Dynamics.setHutchinsonOp d.maps A = A :=
  Subset.antisymm
    ((d.isClosedSet_iff_setHutchinsonOp_subset A).mp (isClosedSet_of_mem_recurrentClasses hA))
    (d.subset_setHutchinsonOp_of_isPosCommunicatingClass
      (isPosCommunicatingClass_of_mem_recurrentClasses hA))

theorem setHutchinsonOp_sUnion_recurrentClasses (d : DIFS S ι) :
    Dynamics.setHutchinsonOp d.maps (⋃₀ recurrentClasses d.kernel) =
      ⋃₀ recurrentClasses d.kernel := by
  ext z; simp only [Dynamics.mem_setHutchinsonOp_iff, Set.mem_sUnion]; constructor
  · rintro ⟨i, x, ⟨A, hA, hxA⟩, rfl⟩
    exact ⟨A, hA, ((d.isClosedSet_iff_setHutchinsonOp_subset A).mp
      (isClosedSet_of_mem_recurrentClasses hA))
        (Dynamics.mem_setHutchinsonOp_iff.mpr ⟨i, x, hxA, rfl⟩)⟩
  · rintro ⟨A, hA, hzA⟩
    obtain ⟨i, x, hxA, rfl⟩ := Dynamics.mem_setHutchinsonOp_iff.mp
      ((d.setHutchinsonOp_eq_of_mem_recurrentClasses hA).symm ▸ hzA)
    exact ⟨i, x, ⟨A, hA, hxA⟩, rfl⟩

lemma reaches_iterate_map (d : DIFS S ι) (i : ι) (x : S) (m : ℕ) :
    d.kernel.Reaches x ((d.maps i)^[m] x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply']
    exact ih.trans (Kernel.reaches_of_pos ((d.kernel_apply_singleton_pos_iff _ _).mpr ⟨i, rfl⟩))

/-- Lemma 6.3: if a recurrent communication class `A` meets the basin of a
minimal absorbing component `K` of `d.maps i`, then `K ⊆ A`. -/
theorem mem_minimalAbsorbingComponents_subset_of_inter_basin_nonempty (d : DIFS S ι) (i : ι)
    {A K : Set S} (hA : A ∈ recurrentClasses d.kernel)
    (hK : K ∈ minimalAbsorbingComponents (d.maps i) Set.univ)
    (hne : (A ∩ componentBasin (d.maps i) Set.univ K).Nonempty) : K ⊆ A := by
  obtain ⟨x, hxA, _, m, hmK⟩ := hne
  have hclosed := isClosedSet_of_mem_recurrentClasses hA
  have hmeas : MeasurableSet A := (Set.to_countable A).measurableSet
  have hzA := hclosed.mem_of_reaches hmeas hxA (d.reaches_iterate_map i x m)
  obtain ⟨u₀, hu₀, hK_eq⟩ := eq_orbit_of_mem_minimalAbsorbingComponents (mapsTo_univ _ _) hK
  rw [hK_eq] at hmK ⊢; obtain ⟨p, hp0, hpu₀⟩ := hu₀.2; obtain ⟨a, ha⟩ := hmK
  rintro y ⟨b, rfl⟩
  have hzy : (d.maps i)^[(a * p - a) + b] ((d.maps i)^[m] x) = (d.maps i)^[b] u₀ := by
    have ha_le : a ≤ a * p := Nat.le_mul_of_pos_right a hp0
    rw [← ha, ← iterate_add_apply, show (a * p - a) + b + a = b + a * p by omega,
      iterate_add_apply, (hpu₀.const_mul a).eq]
  rw [← hzy]
  exact hclosed.mem_of_reaches hmeas hzA
    (d.reaches_iterate_map i ((d.maps i)^[m] x) ((a * p - a) + b))

private lemma exists_component_subset_of_mem_recurrentClasses (d : DIFS S ι) (i : ι)
    (hmin : HasMinimalAbsorbingSet (d.maps i) Set.univ) {A : Set S}
    (hA : A ∈ recurrentClasses d.kernel) :
    ∃ K ∈ minimalAbsorbingComponents (d.maps i) Set.univ, K ⊆ A := by
  obtain ⟨x, hxA⟩ := nonempty_of_mem_recurrentClasses hA
  have hxU : x ∈ ⋃ K ∈ minimalAbsorbingComponents (d.maps i) Set.univ,
      componentBasin (d.maps i) Set.univ K := by rw [iUnion_componentBasin_eq hmin]; trivial
  obtain ⟨K, hK, hxB⟩ := Set.mem_iUnion₂.mp hxU
  exact ⟨K, hK,
    d.mem_minimalAbsorbingComponents_subset_of_inter_basin_nonempty i hA hK ⟨x, hxA, hxB⟩⟩

/-- Theorem 6.4(a), extended-cardinal form. -/
theorem enatCard_recurrentClasses_le (d : DIFS S ι) (i : ι)
    (hmin : HasMinimalAbsorbingSet (d.maps i) Set.univ) :
    ENat.card (recurrentClasses d.kernel) ≤
      ENat.card (minimalAbsorbingComponents (d.maps i) Set.univ) := by
  have hall : ∀ A ∈ recurrentClasses d.kernel,
      ∃ K ∈ minimalAbsorbingComponents (d.maps i) Set.univ, K ⊆ A :=
    fun _ hA ↦ d.exists_component_subset_of_mem_recurrentClasses i hmin hA
  choose comp hcomp_mem hcomp_sub using hall
  refine ENat.card_le_card_of_injective (f := fun A : recurrentClasses d.kernel ↦
    (⟨comp A.1 A.2, hcomp_mem A.1 A.2⟩ : minimalAbsorbingComponents (d.maps i) Set.univ))
    fun A₁ A₂ h ↦ Subtype.ext ?_
  obtain ⟨_, z, hz⟩ :=
    finite_of_mem_minimalAbsorbingComponents (mapsTo_univ _ _) (hcomp_mem A₁.1 A₁.2)
  have heq : comp A₁.1 A₁.2 = comp A₂.1 A₂.2 := congrArg Subtype.val h
  exact eq_of_mem_recurrentClasses_of_inter_nonempty A₁.2 A₂.2
    ⟨z, hcomp_sub A₁.1 A₁.2 hz, hcomp_sub A₂.1 A₂.2 (heq ▸ hz)⟩

/-- Theorem 6.4(a), finite cardinality form. -/
theorem ncard_recurrentClasses_le (d : DIFS S ι) (i : ι)
    (hmin : HasMinimalAbsorbingSet (d.maps i) Set.univ)
    (hfin : (minimalAbsorbingComponents (d.maps i) Set.univ).Finite) :
    (recurrentClasses d.kernel).Finite ∧
      (recurrentClasses d.kernel).ncard ≤
        (minimalAbsorbingComponents (d.maps i) Set.univ).ncard := by
  have hle := d.enatCard_recurrentClasses_le i hmin
  rw [ENat.card_coe_set_eq, ENat.card_coe_set_eq] at hle
  refine ⟨Set.finite_of_encard_le_coe (hle.trans_eq hfin.encard_eq_coe), ?_⟩
  rw [Set.ncard_def]; exact ENat.toNat_le_of_le_natCast (hle.trans_eq hfin.encard_eq_coe)

/-- Theorem 6.4(b): periodic core inside one component basin gives at
most one recurrent class. -/
theorem subsingleton_recurrentClasses_of_periodicCore_subset_basin (d : DIFS S ι) (i j : ι)
    (hmin : HasMinimalAbsorbingSet (d.maps i) Set.univ)
    {K : Set S} (hK : K ∈ minimalAbsorbingComponents (d.maps j) Set.univ)
    (hsub : periodicCore (d.maps i) Set.univ ⊆ componentBasin (d.maps j) Set.univ K) :
    (recurrentClasses d.kernel).Subsingleton := by
  have hK_sub : ∀ A ∈ recurrentClasses d.kernel, K ⊆ A := fun A hA ↦ by
    obtain ⟨Kᵢ, hKᵢ, hKᵢA⟩ := d.exists_component_subset_of_mem_recurrentClasses i hmin hA
    obtain ⟨_, z, hzKᵢ⟩ := finite_of_mem_minimalAbsorbingComponents (mapsTo_univ _ _) hKᵢ
    exact d.mem_minimalAbsorbingComponents_subset_of_inter_basin_nonempty j hA hK
      ⟨z, hKᵢA hzKᵢ, hsub (subset_periodicCore_of_mem_minimalAbsorbingComponents hKᵢ hzKᵢ)⟩
  intro A₁ h₁ A₂ h₂
  obtain ⟨_, z, hzK⟩ := finite_of_mem_minimalAbsorbingComponents (mapsTo_univ _ _) hK
  exact eq_of_mem_recurrentClasses_of_inter_nonempty h₁ h₂ ⟨z, hK_sub A₁ h₁ hzK, hK_sub A₂ h₂ hzK⟩

theorem encard_recurrentClasses_le_one_of_periodicCore_subset_basin (d : DIFS S ι) (i j : ι)
    (hmin : HasMinimalAbsorbingSet (d.maps i) Set.univ)
    {K : Set S} (hK : K ∈ minimalAbsorbingComponents (d.maps j) Set.univ)
    (hsub : periodicCore (d.maps i) Set.univ ⊆ componentBasin (d.maps j) Set.univ K) :
    (recurrentClasses d.kernel).encard ≤ 1 :=
  Set.encard_le_one_iff_subsingleton.mpr
    (d.subsingleton_recurrentClasses_of_periodicCore_subset_basin i j hmin hK hsub)

theorem ncard_recurrentClasses_le_one_of_periodicCore_subset_basin (d : DIFS S ι) (i j : ι)
    (hmin : HasMinimalAbsorbingSet (d.maps i) Set.univ)
    {K : Set S} (hK : K ∈ minimalAbsorbingComponents (d.maps j) Set.univ)
    (hsub : periodicCore (d.maps i) Set.univ ⊆ componentBasin (d.maps j) Set.univ K) :
    (recurrentClasses d.kernel).ncard ≤ 1 :=
  Set.ncard_def (recurrentClasses d.kernel) ▸ ENat.toNat_le_of_le_natCast
    (d.encard_recurrentClasses_le_one_of_periodicCore_subset_basin i j hmin hK hsub)

end DIFS

end HutchinsonAndAttractors

/-! ### Section 6.3: Invariant Measures and Stationary Distributions (Cor. 6.5) -/

section StationaryMeasures

variable {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]

private lemma excursionProbMeasure_compl_eq_zero {κ : Kernel S S} [IsMarkovKernel κ]
    {A : Set S} (hclosed : κ.IsClosedSet A) {x : S} (hx : x ∈ A) :
    (κ.excursionProbMeasure x) Aᶜ = 0 := by
  refine (measure_null_iff_singleton (Set.to_countable Aᶜ)).mpr fun y hy ↦ ?_
  have hnr : ¬ κ.Reaches x y := fun hre ↦
    hy (hclosed.mem_of_reaches (Set.to_countable A).measurableSet hx hre)
  simp [nonpos_iff_eq_zero.mp (not_lt.mp fun hp ↦
    hnr ((Kernel.excursionMeasure_singleton_pos_iff_reaches x y).mp hp))]

private lemma invariant_add_smul {κ : Kernel S S} {π₁ π₂ : Measure S}
    (h₁ : κ.Invariant π₁) (h₂ : κ.Invariant π₂) (c₁ c₂ : ℝ≥0∞) :
    κ.Invariant (c₁ • π₁ + c₂ • π₂) := by
  rw [Kernel.invariant_iff_singleton] at h₁ h₂ ⊢
  intro y; simp only [add_apply, smul_apply, smul_eq_mul, add_mul, tsum_add,
    ENNReal.tsum_mul_left, mul_assoc, h₁ y, h₂ y]

/-- Every `κ`-invariant probability measure is supported on `⋃₀ posRecurrentClasses κ`. -/
theorem invariant_probability_support_subset {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) :
    π (⋃₀ posRecurrentClasses κ)ᶜ = 0 := by
  refine (measure_null_iff_singleton (Set.to_countable _)).mpr fun x hx ↦ ?_
  by_contra hx0; have hpos : 0 < π {x} := pos_iff_ne_zero.mpr hx0
  have hdom : π {x} * κ.meanReturnTime x ≤ 1 := by
    simpa only [smul_apply, smul_eq_mul, Kernel.excursionMeasure_univ, measure_univ] using
      Kernel.smul_excursionMeasure_le_of_invariant hπ x Set.univ
  have hfin : κ.IsPositiveRecurrent x := by
    rw [Kernel.isPositiveRecurrent_iff, lt_top_iff_ne_top]
    intro htop; rw [htop, ENNReal.mul_top hpos.ne'] at hdom
    exact ENNReal.top_ne_one (top_unique hdom).symm
  exact hx ⟨κ.communicatingClass x, mem_posRecurrentClasses_iff.mpr ⟨x, hfin, rfl⟩, by simp⟩

/-- Each positive recurrent class `A` supports a unique `κ`-invariant probability measure. -/
theorem existsUnique_invariant_probability_on_posRecurrentClass {κ : Kernel S S} [IsMarkovKernel κ]
    {A : Set S} (hA : A ∈ posRecurrentClasses κ) :
    ∃! π : Measure S, IsProbabilityMeasure π ∧ κ.Invariant π ∧ π Aᶜ = 0 := by
  obtain ⟨x₀, hx₀, hA_eq⟩ := mem_posRecurrentClasses_iff.mp hA
  have hA_rec := posRecurrentClasses_subset_recurrentClasses hA
  have hclosed := isClosedSet_of_mem_recurrentClasses hA_rec
  have hmeas : MeasurableSet A := (Set.to_countable A).measurableSet
  have : IsMarkovKernel (κ.subtype hmeas) := isMarkovKernel_subtype_of_mem_recurrentClasses hA_rec
  have : Kernel.IsIrreducible Measure.count (κ.subtype hmeas) :=
    isIrreducible_subtype_of_mem_recurrentClasses hA_rec
  have hx₀A : x₀ ∈ A := hA_eq ▸ (by simp : x₀ ∈ κ.communicatingClass x₀)
  have hsupp₀ := excursionProbMeasure_compl_eq_zero hclosed hx₀A
  refine ⟨κ.excursionProbMeasure x₀,
    ⟨hx₀.isProbabilityMeasure_excursionProbMeasure, hx₀.invariant_excursionProbMeasure, hsupp₀⟩,
    fun π ⟨hprob, hinv, hsupp⟩ ↦ ?_⟩
  have hmk : ∀ μ : Measure S, IsProbabilityMeasure μ → μ Aᶜ = 0 →
      IsProbabilityMeasure (μ.comap (Subtype.val : A → S)) := fun μ _ hs ↦
    (MeasurableEmbedding.subtype_coe hmeas).isProbabilityMeasure_comap
      (by simpa only [Subtype.range_coe] using (ae_iff.mpr hs : ∀ᵐ x ∂μ, x ∈ A))
  have : IsProbabilityMeasure (π.comap (Subtype.val : A → S)) := hmk π hprob hsupp
  have : IsProbabilityMeasure ((κ.excursionProbMeasure x₀).comap (Subtype.val : A → S)) :=
    hmk _ hx₀.isProbabilityMeasure_excursionProbMeasure hsupp₀
  have hmap := congrArg (Measure.map Subtype.val) (Kernel.Invariant.eq_of_isProbabilityMeasure
    ((Kernel.invariant_comap_subtype_iff κ hmeas hclosed π hsupp).mpr hinv)
    ((Kernel.invariant_comap_subtype_iff κ hmeas hclosed _ hsupp₀).mpr
      hx₀.invariant_excursionProbMeasure))
  rwa [map_comap_subtype_coe hmeas, map_comap_subtype_coe hmeas,
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp),
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp₀)] at hmap

/-- Kac's formula on a positive recurrent class `A`:
`π {y} = (κ.meanReturnTime y)⁻¹` (`y ∈ A`). -/
theorem invariant_probability_apply_singleton_of_support {κ : Kernel S S} [IsMarkovKernel κ]
    {A : Set S} (hA : A ∈ posRecurrentClasses κ) {π : Measure S} [IsProbabilityMeasure π]
    (hinv : κ.Invariant π) (hsupp : π Aᶜ = 0) {y : S} (hy : y ∈ A) :
    π {y} = (κ.meanReturnTime y)⁻¹ := by
  have hy_pos := hA.2 y hy
  have hclosed :=
    isClosedSet_of_mem_recurrentClasses (posRecurrentClasses_subset_recurrentClasses hA)
  obtain ⟨π₀, _, huniq⟩ := existsUnique_invariant_probability_on_posRecurrentClass hA
  rw [huniq π ⟨inferInstance, hinv, hsupp⟩, ← huniq _
    ⟨hy_pos.isProbabilityMeasure_excursionProbMeasure, hy_pos.invariant_excursionProbMeasure,
      excursionProbMeasure_compl_eq_zero hclosed hy⟩, Kernel.excursionProbMeasure_singleton_self]

namespace DIFS

variable {ι : Type*} [Fintype ι]

/-- Corollary 6.5(a): stationary probability measure existence. -/
theorem exists_invariant_probability_iff_nonempty_posRecurrentClasses (d : DIFS S ι) :
    (∃ π : Measure S, IsProbabilityMeasure π ∧ d.kernel.Invariant π) ↔
      (posRecurrentClasses d.kernel).Nonempty := by
  refine ⟨fun ⟨π, hprob, hinv⟩ ↦ ?_, fun ⟨A, hA⟩ ↦ ?_⟩
  · have : IsProbabilityMeasure π := hprob
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsupp := invariant_probability_support_subset hinv
    rw [hemp, Set.sUnion_empty, Set.compl_empty, measure_univ] at hsupp; exact one_ne_zero hsupp
  · obtain ⟨π, ⟨hprob, hinv, _⟩, _⟩ := existsUnique_invariant_probability_on_posRecurrentClass hA
    exact ⟨π, hprob, hinv⟩

/-- Corollary 6.5(b): uniqueness on a single class. -/
theorem existsUnique_invariant_probability_of_unique_posRecurrentClass (d : DIFS S ι)
    {A : Set S} (huniq : posRecurrentClasses d.kernel = {A}) :
    (∃! π : Measure S, IsProbabilityMeasure π ∧ d.kernel.Invariant π) ∧
      ∀ π : Measure S, IsProbabilityMeasure π → d.kernel.Invariant π → π Aᶜ = 0 := by
  obtain ⟨π₀, ⟨hprob₀, hinv₀, _⟩, huniq₀⟩ :=
    existsUnique_invariant_probability_on_posRecurrentClass (huniq ▸ Set.mem_singleton A)
  have hsupp_all : ∀ π : Measure S, IsProbabilityMeasure π → d.kernel.Invariant π → π Aᶜ = 0 :=
    fun π hprob hinv ↦ by
      have : IsProbabilityMeasure π := hprob
      simpa only [huniq, Set.sUnion_singleton] using invariant_probability_support_subset hinv
  exact ⟨⟨π₀, ⟨hprob₀, hinv₀⟩, fun π ⟨hp, hi⟩ ↦ huniq₀ π ⟨hp, hi, hsupp_all π hp hi⟩⟩, hsupp_all⟩

theorem existsUnique_invariant_probability_of_ncard_posRecurrentClasses_eq_one (d : DIFS S ι)
    (hcard : (posRecurrentClasses d.kernel).ncard = 1) :
    ∃! π : Measure S, IsProbabilityMeasure π ∧ d.kernel.Invariant π :=
  let ⟨_, huniq⟩ := Set.ncard_eq_one.mp hcard
  (d.existsUnique_invariant_probability_of_unique_posRecurrentClass huniq).1

/-- Convex combination of invariant probability measures on `A₁, A₂` (Eq. (6.5)). -/
lemma convex_combo_invariant_probability (d : DIFS S ι) {A₁ A₂ : Set S}
    {π₁ π₂ : Measure S} [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (hinv₁ : d.kernel.Invariant π₁) (hinv₂ : d.kernel.Invariant π₂)
    (hsupp₁ : π₁ A₁ᶜ = 0) (hsupp₂ : π₂ A₂ᶜ = 0) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (ENNReal.ofReal t • π₁ + ENNReal.ofReal (1 - t) • π₂) ∧
      d.kernel.Invariant (ENNReal.ofReal t • π₁ + ENNReal.ofReal (1 - t) • π₂) ∧
      (ENNReal.ofReal t • π₁ + ENNReal.ofReal (1 - t) • π₂) (A₁ ∪ A₂)ᶜ = 0 := by
  refine ⟨⟨?_⟩, invariant_add_smul hinv₁ hinv₂ _ _, ?_⟩
  · simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add ht.1 (sub_nonneg.mpr ht.2), add_sub_cancel, ENNReal.ofReal_one]
  · simp only [add_apply, smul_apply, smul_eq_mul,
      measure_mono_null (Set.compl_subset_compl.mpr Set.subset_union_left) hsupp₁,
      measure_mono_null (Set.compl_subset_compl.mpr Set.subset_union_right) hsupp₂,
      mul_zero, add_zero]

/-- Corollary 6.5(c): uncountably many stationary measures when
two distinct positive recurrent classes exist. -/
theorem not_countable_invariant_probability_of_two_posRecurrentClasses (d : DIFS S ι)
    (h₂ : ∃ A₁ ∈ posRecurrentClasses d.kernel, ∃ A₂ ∈ posRecurrentClasses d.kernel, A₁ ≠ A₂) :
    ¬ ({π : Measure S | IsProbabilityMeasure π ∧ d.kernel.Invariant π}).Countable := by
  obtain ⟨A₁, hA₁, A₂, hA₂, hne⟩ := h₂
  obtain ⟨π₁, ⟨hprob₁, hinv₁, hsupp₁⟩, _⟩ :=
    existsUnique_invariant_probability_on_posRecurrentClass hA₁
  obtain ⟨π₂, ⟨hprob₂, hinv₂, hsupp₂⟩, _⟩ :=
    existsUnique_invariant_probability_on_posRecurrentClass hA₂
  have : IsProbabilityMeasure π₁ := hprob₁; have : IsProbabilityMeasure π₂ := hprob₂
  have hdisj := pairwiseDisjoint_recurrentClasses (posRecurrentClasses_subset_recurrentClasses hA₁)
    (posRecurrentClasses_subset_recurrentClasses hA₂) hne
  have hπ₁_A₁ : π₁ A₁ = 1 := by rwa [← prob_compl_eq_zero_iff (Set.to_countable A₁).measurableSet]
  have hπ₂_A₁ : π₂ A₁ = 0 := measure_mono_null hdisj.subset_compl_right hsupp₂
  let f : Set.Icc (0 : ℝ) 1 → Measure S :=
    fun t ↦ ENNReal.ofReal t.1 • π₁ + ENNReal.ofReal (1 - t.1) • π₂
  have hinj : Function.Injective f := fun t₁ t₂ ht ↦ Subtype.ext <| by
    have heval := congrArg (fun μ : Measure S ↦ μ A₁) ht
    simp only [f, add_apply, smul_apply, smul_eq_mul, hπ₁_A₁, hπ₂_A₁, mul_one, mul_zero,
      add_zero] at heval
    exact (ENNReal.ofReal_eq_ofReal_iff t₁.2.1 t₂.2.1).mp heval
  intro hcnt
  have : Countable {π : Measure S | IsProbabilityMeasure π ∧ d.kernel.Invariant π} :=
    countable_coe_iff.mpr hcnt
  have hIcc_cnt : (Set.Icc (0 : ℝ) 1).Countable := countable_coe_iff.mp <|
    Function.Injective.countable (f := fun t : Set.Icc (0 : ℝ) 1 ↦
      (⟨f t, (d.convex_combo_invariant_probability hinv₁ hinv₂ hsupp₁ hsupp₂ t.2).1,
        (d.convex_combo_invariant_probability hinv₁ hinv₂ hsupp₁ hsupp₂ t.2).2.1⟩ :
        {π : Measure S | IsProbabilityMeasure π ∧ d.kernel.Invariant π}))
      fun _ _ h ↦ hinj (congrArg Subtype.val h)
  rw [Cardinal.Real.Icc_countable_iff] at hIcc_cnt; norm_num at hIcc_cnt

end DIFS

end StationaryMeasures

/-! ### Section 6.3: Orbit Coverage, Occupation Convergence, and RIA Realizations (Cor. 6.6) -/

section RenderAndRIA

variable {S ι : Type*} [Fintype ι] [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]

namespace DIFS

private lemma ae_forall_shift_mem_communicatingClass_dirac (κ : Kernel S S) [IsMarkovKernel κ]
    (x : S) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, ∀ m : ℕ, κ.IsRecurrent (ω m) →
      ∀ z ∈ κ.communicatingClass (ω m), ∃ i : ℕ, ω (m + i) = z := by
  rw [ae_all_iff]; intro m
  have hstep : ∀ u (hu : κ.IsRecurrent u) (z : S) (hz : z ∈ κ.communicatingClass u),
      ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, ω m = u → ∃ i : ℕ, ω (m + i) = z := by
    intro u hu z hz
    have hm_u : MeasurableSet {ω : ℕ → S | ω m = u} :=
      (measurableSet_singleton u).preimage (measurable_pi_apply m)
    have hm_shift := Measure.markovChainLaw_restrict_map_shift_iterate (Measure.dirac x) κ m
      ((measurableSet_singleton u).preimage (measurable_pi_apply (Fin.last m)))
    rw [show (fun (ω : ℕ → S) (i : Fin (m + 1)) ↦ ω i.1) ⁻¹'
        ((fun w : Fin (m + 1) → S ↦ w (Fin.last m)) ⁻¹' {u}) = {ω : ℕ → S | ω m = u} by
      ext ω; simp] at hm_shift
    set P := markovChainLaw (Measure.dirac x) κ
    have hμu : (P.restrict {ω | ω m = u}).map (fun ω ↦ ω m) =
        P {ω | ω m = u} • Measure.dirac u := by
      ext E hE; rw [Measure.map_apply (measurable_pi_apply m) hE, Measure.restrict_apply' hm_u,
        smul_apply, smul_eq_mul, Measure.dirac_apply' _ hE]
      by_cases huE : u ∈ E
      · rw [show (fun ω : ℕ → S ↦ ω m) ⁻¹' E ∩ {ω | ω m = u} = {ω | ω m = u} from
          Set.inter_eq_right.mpr fun ω h ↦ by simpa [show ω m = u from h] using huE,
          Set.indicator_of_mem huE, Pi.one_apply, mul_one]
      · rw [show (fun ω : ℕ → S ↦ ω m) ⁻¹' E ∩ {ω | ω m = u} = ∅ from
          Set.eq_empty_of_forall_notMem fun ω ⟨h1, h2⟩ ↦ huE ((show ω m = u from h2) ▸ h1),
          measure_empty, Set.indicator_of_notMem huE, mul_zero]
    have hlaw_u : markovChainLaw ((P.restrict {ω | ω m = u}).map fun ω ↦ ω m) κ =
        P {ω | ω m = u} • markovChainLaw (Measure.dirac u) κ := by
      rw [hμu, Measure.markovChainLaw_eq_comp, Measure.comp_smul, ← Measure.markovChainLaw_eq_comp]
    have hhit : ∀ᵐ η ∂markovChainLaw (Measure.dirac u) κ, ∃ i : ℕ, η i = z := by
      have huz :=
        ((Kernel.communicates_def u z).mp ((Kernel.mem_communicatingClass_iff u z).mp hz)).1
      filter_upwards [hu.ae_hittingAfter_ne_top huz] with η hη
      simpa only [ne_eq, hittingAfter_eq_top_iff, zero_le, forall_const, Set.mem_singleton_iff,
        not_forall, not_not] using hη
    have hfut : ∀ᵐ η ∂(P {ω | ω m = u} • markovChainLaw (Measure.dirac u) κ), ∃ i : ℕ, η i = z :=
      ae_iff.mpr (by rw [smul_apply, smul_eq_mul, ae_iff.mp hhit, mul_zero])
    have hB : MeasurableSet {η : ℕ → S | ∃ i : ℕ, η i = z} := by
      rw [show {η : ℕ → S | ∃ i : ℕ, η i = z} =
        ⋃ i : ℕ, (fun η : ℕ → S ↦ η i) ⁻¹' {z} by ext η; simp]
      exact MeasurableSet.iUnion fun i ↦
        (measurableSet_singleton z).preimage (measurable_pi_apply i)
    have hres := (ae_map_iff (measurable_shift_iterate m).aemeasurable hB).mp
      (by rwa [hm_shift, hlaw_u])
    exact (ae_restrict_iff' hm_u).mp <| hres.mono fun ω ⟨i, hi⟩ ↦
      ⟨i, by simpa only [shift_iterate_apply, Nat.add_comm] using hi⟩
  have h1 : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, ∀ (u : S) (hu : κ.IsRecurrent u) (z : S)
      (hz : z ∈ κ.communicatingClass u), ω m = u → ∃ i : ℕ, ω (m + i) = z := by
    simp only [ae_all_iff]; exact hstep
  filter_upwards [h1] with ω hω hm z hz using hω (ω m) hm z hz rfl

private lemma ae_forall_shift_mem_communicatingClass (κ : Kernel S S) [IsMarkovKernel κ]
    (ν : Measure S) :
    ∀ᵐ ω ∂markovChainLaw ν κ, ∀ m : ℕ, κ.IsRecurrent (ω m) →
      ∀ z ∈ κ.communicatingClass (ω m), ∃ i : ℕ, ω (m + i) = z := by
  let E : Set (ℕ → S) := {ω : ℕ → S | ∀ m : ℕ, κ.IsRecurrent (ω m) →
    ∀ z ∈ κ.communicatingClass (ω m), ∃ i : ℕ, ω (m + i) = z}
  have hmeas : MeasurableSet E := by
    have heq : E = ⋂ m : ℕ, ⋂ u : S, ⋂ (_ : κ.IsRecurrent u), ⋂ z : S,
        ⋂ (_ : z ∈ κ.communicatingClass u), ((fun ω : ℕ → S ↦ ω m) ⁻¹' {u})ᶜ ∪
          ⋃ i : ℕ, (fun ω : ℕ → S ↦ ω (m + i)) ⁻¹' {z} := by
      ext ω; simp only [E, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff,
        Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion]
      refine ⟨fun h m u hu z hz ↦ ?_, fun h m hm z hz ↦ ?_⟩
      · by_cases hmu : ω m = u <;> [exact Or.inr (h m (hmu ▸ hu) z (hmu ▸ hz)); exact Or.inl hmu]
      · rcases h m (ω m) hm z hz with hne | hex <;> [exact (hne rfl).elim; exact hex]
    rw [heq]; exact MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun u ↦
      MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun z ↦ MeasurableSet.iInter fun _ ↦
        ((measurableSet_singleton u).preimage (measurable_pi_apply m)).compl.union
          (MeasurableSet.iUnion fun i ↦
            (measurableSet_singleton z).preimage (measurable_pi_apply (m + i)))
  rw [Measure.markovChainLaw_eq_comp]
  exact Measure.ae_comp_of_ae_ae hmeas (Eventually.of_forall fun x ↦ by
    simpa only [Kernel.markovChainKernel_apply] using
      ae_forall_shift_mem_communicatingClass_dirac κ x)

private lemma ae_escape_transient_of_measure (d : DIFS S ι) (ν : Measure S)
    (hesc : ∀ x : S, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) d.kernel,
      ∃ i : ℕ, ω i ∉ transientStates d.kernel) :
    ∀ᵐ ω ∂markovChainLaw ν d.kernel, ∃ i : ℕ, ω i ∉ transientStates d.kernel := by
  have hmeas : MeasurableSet {ω : ℕ → S | ∃ i : ℕ, ω i ∉ transientStates d.kernel} := by
    rw [show {ω : ℕ → S | ∃ i : ℕ, ω i ∉ transientStates d.kernel} =
      ⋃ i : ℕ, (fun ω : ℕ → S ↦ ω i) ⁻¹' (transientStates d.kernel)ᶜ by ext ω; simp]
    exact MeasurableSet.iUnion fun i ↦
      (Set.to_countable _).measurableSet.preimage (measurable_pi_apply i)
  rw [Measure.markovChainLaw_eq_comp]
  exact Measure.ae_comp_of_ae_ae hmeas (Eventually.of_forall fun x ↦ by
    simpa only [Kernel.markovChainKernel_apply] using hesc x)

/-- Under a.s. escape from transient states, if `S` is nonempty then `recurrentClasses`
is nonempty. -/
theorem nonempty_recurrentClasses_of_escape (d : DIFS S ι) [Nonempty S]
    (hesc : ∀ x : S, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) d.kernel,
      ∃ i : ℕ, ω i ∉ transientStates d.kernel) : (recurrentClasses d.kernel).Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty S›; obtain ⟨ω, i, hi⟩ := (hesc x).exists
  rw [mem_transientStates_iff, Kernel.isTransient_iff, not_not] at hi
  exact ⟨d.kernel.communicatingClass (ω i), ω i, hi, rfl⟩

/-- Corollary 6.6 (orbit coverage from arbitrary initial law). -/
theorem ae_tail_orbit_eq_recurrentClass_of_measure (d : DIFS S ι) (ν : Measure S)
    (hesc : ∀ x : S, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) d.kernel,
      ∃ i : ℕ, ω i ∉ transientStates d.kernel) :
    ∀ᵐ ω ∂markovChainLaw ν d.kernel,
      ∃ m : ℕ, 1 ≤ m ∧ ∃ A ∈ recurrentClasses d.kernel, Set.range (fun i ↦ ω (m + i)) = A := by
  filter_upwards [ae_escape_transient_of_measure d ν hesc, d.kernel.ae_forall_reaches ν,
    ae_forall_shift_mem_communicatingClass d.kernel ν] with ω ⟨j, hj⟩ hreach hshift
  rw [mem_transientStates_iff, Kernel.isTransient_iff, not_not] at hj
  have hrec := hj.of_reaches (hreach j (j + 1) (Nat.le_succ j))
  have hA_rec : d.kernel.communicatingClass (ω (j + 1)) ∈ recurrentClasses d.kernel :=
    ⟨ω (j + 1), hrec, rfl⟩
  refine ⟨j + 1, Nat.succ_pos j, d.kernel.communicatingClass (ω (j + 1)), hA_rec, ?_⟩
  have hclosed := isClosedSet_of_mem_recurrentClasses hA_rec
  have hmeas : MeasurableSet (d.kernel.communicatingClass (ω (j + 1))) :=
    (Set.to_countable _).measurableSet
  ext z; simp only [Set.mem_range]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ hclosed.mem_of_reaches hmeas (by simp)
    (hreach (j + 1) (j + 1 + i) (Nat.le_add_right _ _)), hshift (j + 1) hrec z⟩

/-- Corollary 6.6 (orbit coverage from each starting state). -/
theorem ae_tail_orbit_eq_recurrentClass (d : DIFS S ι)
    (hesc : ∀ x : S, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) d.kernel,
      ∃ i : ℕ, ω i ∉ transientStates d.kernel) (x : S) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) d.kernel,
      ∃ m : ℕ, 1 ≤ m ∧ ∃ A ∈ recurrentClasses d.kernel, Set.range (fun i ↦ ω (m + i)) = A :=
  d.ae_tail_orbit_eq_recurrentClass_of_measure (Measure.dirac x) hesc

private lemma cond_eq_one_of_ae_imp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {F E : Set Ω} (hF : MeasurableSet F) (hF0 : 0 < μ F)
    (h : ∀ᵐ ω ∂μ, ω ∈ F → ω ∈ E) : μ[E | F] = 1 := by
  classical
  have hnull : μ (F ∩ Eᶜ) = 0 := measure_mono_null
    (fun ω ⟨h1, h2⟩ ↦ show ¬ (ω ∈ F → ω ∈ E) from fun hf ↦ h2 (hf h1)) (ae_iff.mp h)
  have hinter : μ (F ∩ E) = μ F := le_antisymm (measure_mono Set.inter_subset_left) <|
    (measure_mono fun ω hω ↦ by
      by_cases hE : ω ∈ E <;> [exact Or.inl ⟨hω, hE⟩; exact Or.inr ⟨hω, hE⟩]).trans
      ((measure_union_le (F ∩ E) (F ∩ Eᶜ)).trans_eq (by rw [hnull, add_zero]))
  rw [cond_apply hF, hinter]; exact ENNReal.inv_mul_cancel hF0.ne' (measure_ne_top μ F)

private lemma ae_of_prob_mem_eq_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Set Ω} (hF : MeasurableSet F) (hprob : μ F = 1) :
    ∀ᵐ ω ∂μ, ω ∈ F := ae_iff.mpr ((prob_compl_eq_zero_iff hF).mpr hprob)

/-- Empirical visit frequency converges a.s. to `0` outside `⋃₀ posRecurrentClasses d.kernel`. -/
theorem ae_tendsto_visitCount_div_zero_of_notMem_posRecurrent (d : DIFS S ι) (ν : Measure S)
    {y : S} (hy : y ∉ ⋃₀ posRecurrentClasses d.kernel) :
    ∀ᵐ ω ∂markovChainLaw ν d.kernel,
      Tendsto (fun M : ℕ ↦ (visitCount ω y M : ℝ) / M) atTop (𝓝 0) := by
  have hnot_pos : ¬ d.kernel.IsPositiveRecurrent y := fun hpos ↦
    hy ⟨d.kernel.communicatingClass y, mem_posRecurrentClasses_iff.mpr ⟨y, hpos, rfl⟩, by simp⟩
  have htop : d.kernel.meanReturnTime y = ∞ :=
    eq_top_iff.mpr (le_of_not_gt (by simpa only [Kernel.isPositiveRecurrent_iff] using hnot_pos))
  filter_upwards [Measure.ae_tendsto_visitCount_div_markovChainLaw ν d.kernel y] with ω hω
  rw [show (fun k ↦ ω (k + 1)) = (shift S)^[1] ω from funext fun _ ↦ rfl] at hω
  exact (tendsto_visitCount_shift_iterate_div_iff ω y 1 0).mp
    (by simpa only [htop, ENNReal.inv_top, ENNReal.toReal_zero, ite_self] using hω)

/-- Corollary 6.6 (visit-frequency convergence). -/
theorem ae_tendsto_visitCount_div_of_posRecurrentClass (d : DIFS S ι) {A : Set S}
    (hA : A ∈ posRecurrentClasses d.kernel) {π : Measure S} [IsProbabilityMeasure π]
    (hπ_inv : d.kernel.Invariant π) (hπ_supp : π Aᶜ = 0) (ν : Measure S) (j : ℕ) :
    ∀ᵐ ω ∂markovChainLaw ν d.kernel, ω j ∈ A → ∀ y : S,
      Tendsto (fun M : ℕ ↦ (visitCount ω y M : ℝ) / M) atTop (𝓝 (π.real {y})) := by
  filter_upwards [ae_all_iff.mpr fun y ↦ Measure.ae_tendsto_visitCount_div_markovChainLaw ν
      d.kernel y, d.kernel.ae_forall_reaches ν,
      ae_forall_shift_mem_communicatingClass d.kernel ν] with ω hω_occ hreach hshift hωj y
  have hA_rec := posRecurrentClasses_subset_recurrentClasses hA
  have hclosedA := isClosedSet_of_mem_recurrentClasses hA_rec
  have hlim : Tendsto (fun M : ℕ ↦ (visitCount ((shift S)^[1] ω) y M : ℝ) / M) atTop
      (𝓝 (if hittingAfter (fun n ω ↦ ω n) {y} 0 ω ≠ ⊤ then
        (d.kernel.meanReturnTime y)⁻¹.toReal else 0)) := by
    simpa only [← show (fun k ↦ ω (k + 1)) = (shift S)^[1] ω from funext fun _ ↦ rfl]
      using hω_occ y
  rw [tendsto_visitCount_shift_iterate_div_iff ω y 1] at hlim
  by_cases hyA : y ∈ A
  · obtain ⟨i, hi⟩ := hshift j (isRecurrent_of_mem_recurrentClasses hA_rec hωj) y
      (by rwa [← eq_communicatingClass_of_mem_recurrentClasses hA_rec hωj])
    have hhit : hittingAfter (fun n ω ↦ ω n) {y} 0 ω ≠ ⊤ := ne_top_of_le_ne_top
      WithTop.coe_ne_top (hittingAfter_le_of_mem (Nat.zero_le (j + i)) (by simpa))
    have heq_mass : π.real {y} = (d.kernel.meanReturnTime y)⁻¹.toReal := by
      rw [measureReal_def, invariant_probability_apply_singleton_of_support hA hπ_inv hπ_supp hyA]
    rwa [ite_eq_left hhit, ← heq_mass] at hlim
  · have hπy : π.real {y} = 0 := by
      rw [measureReal_def, measure_mono_null (Set.singleton_subset_iff.mpr hyA) hπ_supp,
        ENNReal.toReal_zero]
    by_cases hy_pos : d.kernel.IsPositiveRecurrent y
    · have hB : d.kernel.communicatingClass y ∈ posRecurrentClasses d.kernel :=
        mem_posRecurrentClasses_iff.mpr ⟨y, hy_pos, rfl⟩
      have hdisj := pairwiseDisjoint_recurrentClasses
        (posRecurrentClasses_subset_recurrentClasses hB) hA_rec (fun h ↦ hyA (h ▸ by simp))
      have hclosedB := isClosedSet_of_mem_recurrentClasses
        (posRecurrentClasses_subset_recurrentClasses hB)
      have hno : hittingAfter (fun n ω ↦ ω n) {y} 0 ω = ⊤ := by
        rw [hittingAfter_eq_top_iff]; intro n _ hn; rw [Set.mem_singleton_iff] at hn
        rcases le_or_gt n j with hnj | hjn
        · exact Set.disjoint_left.mp hdisj (hclosedB.mem_of_reaches
            (d.kernel.measurableSet_communicatingClass y) (hn ▸ by simp) (hreach n j hnj)) hωj
        · exact hyA (hn ▸ hclosedA.mem_of_reaches (Set.to_countable A).measurableSet hωj
            (hreach j n hjn.le))
      simpa only [hno, ne_eq, not_true_eq_false, ↓reduceIte, hπy] using hlim
    · have htop : d.kernel.meanReturnTime y = ∞ :=
        eq_top_iff.mpr (le_of_not_gt (by simpa only [Kernel.isPositiveRecurrent_iff] using hy_pos))
      simpa only [htop, ENNReal.inv_top, ENNReal.toReal_zero, ite_self, hπy] using hlim

/-- Conditional probability `= 1` form of empirical visit-frequency convergence (Cor. 6.6). -/
theorem cond_tendsto_visitCount_div_eq_one_of_posRecurrentClass (d : DIFS S ι) {A : Set S}
    (hA : A ∈ posRecurrentClasses d.kernel) {π : Measure S} [IsProbabilityMeasure π]
    (hπ_inv : d.kernel.Invariant π) (hπ_supp : π Aᶜ = 0) (ν : Measure S) [IsFiniteMeasure ν]
    {j : ℕ} (hpos : 0 < markovChainLaw ν d.kernel {ω | ω j ∈ A}) (y : S) :
    (markovChainLaw ν d.kernel)[{ω |
        Tendsto (fun M : ℕ ↦ (visitCount ω y M : ℝ) / M) atTop (𝓝 (π.real {y}))} |
        {ω | ω j ∈ A}] = 1 :=
  cond_eq_one_of_ae_imp ((Set.to_countable A).measurableSet.preimage (measurable_pi_apply j)) hpos
    ((d.ae_tendsto_visitCount_div_of_posRecurrentClass hA hπ_inv hπ_supp ν j).mono
      fun _ h hmem ↦ h hmem y)

theorem ae_tendsto_visitCount_div_of_prob_mem_eq_one (d : DIFS S ι) {A : Set S}
    (hA : A ∈ posRecurrentClasses d.kernel) {π : Measure S} [IsProbabilityMeasure π]
    (hπ_inv : d.kernel.Invariant π) (hπ_supp : π Aᶜ = 0) (ν : Measure S) [IsProbabilityMeasure ν]
    {j : ℕ} (hprob : markovChainLaw ν d.kernel {ω | ω j ∈ A} = 1) :
    ∀ᵐ ω ∂markovChainLaw ν d.kernel, ∀ y : S,
      Tendsto (fun M : ℕ ↦ (visitCount ω y M : ℝ) / M) atTop (𝓝 (π.real {y})) := by
  filter_upwards [d.ae_tendsto_visitCount_div_of_posRecurrentClass hA hπ_inv hπ_supp ν j,
    ae_of_prob_mem_eq_one ((Set.to_countable A).measurableSet.preimage (measurable_pi_apply j))
      hprob] with ω hω hmem using hω hmem

private lemma hasSum_measureReal_singleton (μ : Measure S) [IsProbabilityMeasure μ] :
    HasSum (fun y : S ↦ μ.real {y}) 1 := by
  have hsum := hasSum_integral_measure (f := fun _ : S ↦ (1 : ℝ))
    (μ := fun y : S ↦ μ {y} • Measure.dirac y)
    (by rw [Measure.sum_smul_dirac μ]; exact integrable_const (1 : ℝ))
  rw [Measure.sum_smul_dirac μ] at hsum
  simpa only [integral_const, smul_eq_mul, mul_one, probReal_univ, measureReal_def,
    smul_apply, measure_univ, ENNReal.toReal_one] using hsum

omit [Countable S] in
private lemma occupationMeasure_real_singleton (ω : ℕ → S) (M : ℕ) (y : S) :
    (occupationMeasure ω (M + 1)).real {y} = (visitCount ω y (M + 1) : ℝ) / (M + 1) := by
  classical
  rw [measureReal_def, occupationMeasure_apply ω (M + 1) (measurableSet_singleton y),
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one,
    div_eq_inv_mul, ENNReal.toReal_sum fun t _ ↦ by by_cases ht : ω t = y <;> simp [ht]]
  congr 1; rw [visitCount_eq_count, Nat.count_eq_card_filter_range, Finset.card_filter,
    Nat.cast_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by by_cases ht : ω t = y <;> simp [ht]

private lemma abs_integral_sub_finset_sum_le [TopologicalSpace S] [OpensMeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ] (F : Finset S) (f : S →ᵇ ℝ) :
    |∫ y, f y ∂μ - ∑ y ∈ F, μ.real {y} * f y| ≤ (1 - ∑ y ∈ F, μ.real {y}) * (‖f‖ + 1) := by
  have hsum_μ : HasSum (fun y : S ↦ μ.real {y}) 1 := hasSum_measureReal_singleton μ
  have hsumm_μ : Summable (fun y : S ↦ μ.real {y}) := hsum_μ.summable
  have hpt : ∀ y : S, ‖μ.real {y} * f y‖ ≤ μ.real {y} * (‖f‖ + 1) := fun y ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
    exact mul_le_mul_of_nonneg_left ((f.norm_coe_le_norm y).trans (lt_add_one ‖f‖).le)
      measureReal_nonneg
  have hsumm_norm : Summable (fun y : S ↦ ‖μ.real {y} * f y‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt (hsumm_μ.mul_right (‖f‖ + 1))
  have hsumm : Summable (fun y : S ↦ μ.real {y} * f y) := hsumm_norm.of_norm
  have hint_eq : ∫ y, f y ∂μ = ∑' y : S, μ.real {y} * f y := by
    simpa only [smul_eq_mul] using integral_countable (BoundedContinuousFunction.integrable μ f)
  let Fc : Set S := (F : Set S)ᶜ
  have hsplit_μ := hsumm_μ.sum_add_tsum_compl (s := F)
  rw [hsum_μ.tsum_eq] at hsplit_μ
  have hsplit_f := hsumm.sum_add_tsum_compl (s := F)
  have hdiff : ∫ y, f y ∂μ - ∑ y ∈ F, μ.real {y} * f y =
      ∑' y : Fc, μ.real {y.1} * f y.1 := by
    rw [hint_eq, ← hsplit_f, add_sub_cancel_left]
  rw [hdiff, ← Real.norm_eq_abs]
  have hcompl_le :
      ∑' y : Fc, ‖μ.real {y.1} * f y.1‖ ≤
        ∑' y : Fc, μ.real {y.1} * (‖f‖ + 1) :=
    (hsumm_norm.subtype _).tsum_le_tsum (fun y ↦ hpt y.1)
      ((hsumm_μ.subtype _).mul_right (‖f‖ + 1))
  have hrhs : ∑' y : Fc, μ.real {y.1} * (‖f‖ + 1) =
      (1 - ∑ y ∈ F, μ.real {y}) * (‖f‖ + 1) := by
    rw [tsum_mul_right]; congr 1
    exact eq_sub_of_add_eq' hsplit_μ
  exact (norm_tsum_le_tsum_norm (hsumm_norm.subtype _)).trans (hcompl_le.trans_eq hrhs)

private lemma tendsto_occupationProbMeasure_of_forall_tendsto_visitCount
    [TopologicalSpace S] [OpensMeasurableSpace S] (ω : ℕ → S) {π : Measure S}
    [IsProbabilityMeasure π]
    (hfreq : ∀ y : S, Tendsto (fun M : ℕ ↦ (visitCount ω y M : ℝ) / M) atTop (𝓝 (π.real {y}))) :
    Tendsto (fun M : ℕ ↦ occupationProbMeasure ω M) atTop (𝓝 ⟨π, ‹_›⟩) := by
  let πP : ProbabilityMeasure S := ⟨π, ‹_›⟩
  change Tendsto (fun M ↦ occupationProbMeasure ω M) atTop (𝓝 πP)
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f; rw [Metric.tendsto_atTop]; intro ε hε
  let C : ℝ := ‖f‖ + 1; have hC : 0 < C := add_pos_of_nonneg_of_pos (norm_nonneg f) zero_lt_one
  let δ : ℝ := ε / (4 * C); have hδ : 0 < δ := by positivity
  obtain ⟨F, hF⟩ := ((hasSum_measureReal_singleton π).eventually
    (Ioi_mem_nhds (sub_lt_self 1 hδ))).exists
  have hμ_coord : ∀ y : S,
      Tendsto (fun M : ℕ ↦ (occupationMeasure ω (M + 1)).real {y}) atTop (𝓝 (π.real {y})) :=
    fun y ↦ ((hfreq y).comp (tendsto_add_atTop_nat 1)).congr fun M ↦ by
      simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one] using
        (occupationMeasure_real_singleton ω M y).symm
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((tendsto_finsetSum F fun y _ ↦ hμ_coord y).eventually (Ioi_mem_nhds hF))
  have hzero : Tendsto
      (fun M : ℕ ↦ ∑ y ∈ F, ((occupationMeasure ω (M + 1)).real {y} - π.real {y}) * f y)
      atTop (𝓝 0) := by
    simpa only [sub_self, zero_mul, Finset.sum_const_zero] using
      tendsto_finsetSum F fun y _ ↦
        ((hμ_coord y).sub (tendsto_const_nhds (x := π.real {y}))).mul_const (f y)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hzero (ε / 4) (by positivity)
  refine ⟨max N₁ N₂, fun M hM ↦ ?_⟩
  have hδC : δ * C = ε / 4 := by
    change (ε / (4 * C)) * C = ε / 4
    field_simp
  have h1 : (1 - ∑ y ∈ F, (occupationMeasure ω (M + 1)).real {y}) * C < ε / 4 :=
    (mul_lt_mul_of_pos_right (sub_lt_iff_lt_add'.mpr
      (by linarith [hN₁ M ((le_max_left N₁ N₂).trans hM)])) hC).trans_eq hδC
  have h2 : (1 - ∑ y ∈ F, π.real {y}) * C < ε / 4 :=
    (mul_lt_mul_of_pos_right (sub_lt_iff_lt_add'.mpr (by linarith [hF])) hC).trans_eq hδC
  have h_mid : |∑ y ∈ F, (occupationMeasure ω (M + 1)).real {y} * f y -
      ∑ y ∈ F, π.real {y} * f y| < ε / 4 := by
    simpa only [← Finset.sum_sub_distrib, sub_mul, Real.dist_eq, sub_zero] using
      hN₂ M ((le_max_right N₁ N₂).trans hM)
  have hbM := abs_integral_sub_finset_sum_le (occupationMeasure ω (M + 1)) F f
  have hbπ := abs_integral_sub_finset_sum_le π F f
  have htri1 := abs_sub_le (∫ y, f y ∂occupationMeasure ω (M + 1))
    (∑ y ∈ F, (occupationMeasure ω (M + 1)).real {y} * f y) (∫ y, f y ∂π)
  have htri2 := abs_sub_le (∑ y ∈ F, (occupationMeasure ω (M + 1)).real {y} * f y)
    (∑ y ∈ F, π.real {y} * f y) (∫ y, f y ∂π)
  rw [abs_sub_comm (∑ y ∈ F, π.real {y} * f y)] at htri2
  have hπP : (πP : Measure S) = π := rfl
  rw [Real.dist_eq, coe_occupationProbMeasure, hπP]; linarith

/-- Corollary 6.6 (weak convergence of occupation measures). -/
theorem ae_tendsto_occupationProbMeasure_of_posRecurrentClass [TopologicalSpace S]
    [OpensMeasurableSpace S] (d : DIFS S ι) {A : Set S} (hA : A ∈ posRecurrentClasses d.kernel)
    {π : Measure S} (hπ_prob : IsProbabilityMeasure π) (hπ_inv : d.kernel.Invariant π)
    (hπ_supp : π Aᶜ = 0) (ν : Measure S) (j : ℕ) :
    ∀ᵐ ω ∂markovChainLaw ν d.kernel, ω j ∈ A →
      Tendsto (fun M : ℕ ↦ occupationProbMeasure ω M) atTop (𝓝 ⟨π, hπ_prob⟩) := by
  have : IsProbabilityMeasure π := hπ_prob
  exact (d.ae_tendsto_visitCount_div_of_posRecurrentClass hA hπ_inv hπ_supp ν j).mono
    fun ω hω hωj ↦ tendsto_occupationProbMeasure_of_forall_tendsto_visitCount ω (hω hωj)

/-- Conditional probability `= 1` form of weak convergence of empirical occupation measures. -/
theorem cond_tendsto_occupationProbMeasure_eq_one_of_posRecurrentClass [TopologicalSpace S]
    [OpensMeasurableSpace S] (d : DIFS S ι) {A : Set S} (hA : A ∈ posRecurrentClasses d.kernel)
    {π : Measure S} (hπ_prob : IsProbabilityMeasure π) (hπ_inv : d.kernel.Invariant π)
    (hπ_supp : π Aᶜ = 0) (ν : Measure S) [IsFiniteMeasure ν] {j : ℕ}
    (hpos : 0 < markovChainLaw ν d.kernel {ω | ω j ∈ A}) :
    (markovChainLaw ν d.kernel)[{ω |
        Tendsto (fun M : ℕ ↦ occupationProbMeasure ω M) atTop (𝓝 ⟨π, hπ_prob⟩)} |
        {ω | ω j ∈ A}] = 1 :=
  cond_eq_one_of_ae_imp ((Set.to_countable A).measurableSet.preimage (measurable_pi_apply j)) hpos
    (d.ae_tendsto_occupationProbMeasure_of_posRecurrentClass hA hπ_prob hπ_inv hπ_supp ν j)

theorem ae_tendsto_occupationProbMeasure_of_prob_mem_eq_one [TopologicalSpace S]
    [OpensMeasurableSpace S] (d : DIFS S ι) {A : Set S} (hA : A ∈ posRecurrentClasses d.kernel)
    {π : Measure S} (hπ_prob : IsProbabilityMeasure π) (hπ_inv : d.kernel.Invariant π)
    (hπ_supp : π Aᶜ = 0) (ν : Measure S) [IsProbabilityMeasure ν] {j : ℕ}
    (hprob : markovChainLaw ν d.kernel {ω | ω j ∈ A} = 1) :
    ∀ᵐ ω ∂markovChainLaw ν d.kernel,
      Tendsto (fun M : ℕ ↦ occupationProbMeasure ω M) atTop (𝓝 ⟨π, hπ_prob⟩) := by
  filter_upwards [d.ae_tendsto_occupationProbMeasure_of_posRecurrentClass hA hπ_prob hπ_inv
      hπ_supp ν j, ae_of_prob_mem_eq_one
      ((Set.to_countable A).measurableSet.preimage (measurable_pi_apply j)) hprob]
    with ω hω hmem using hω hmem

/-- Corollary 6.6 (finite state-space specialization). -/
theorem cor_DIFS_render_of_finite [Finite S] [TopologicalSpace S]
    [OpensMeasurableSpace S] (d : DIFS S ι) (ν : Measure S) :
    (∀ᵐ ω ∂markovChainLaw ν d.kernel,
      ∃ m : ℕ, 1 ≤ m ∧ ∃ A ∈ posRecurrentClasses d.kernel,
        Set.range (fun i ↦ ω (m + i)) = A) ∧
      ∀ {A : Set S} (_ : A ∈ recurrentClasses d.kernel) {π : Measure S}
        (hπ_prob : IsProbabilityMeasure π) (_ : d.kernel.Invariant π) (_ : π Aᶜ = 0) (j : ℕ),
        ∀ᵐ ω ∂markovChainLaw ν d.kernel, ω j ∈ A →
          Tendsto (fun M : ℕ ↦ occupationProbMeasure ω M) atTop (𝓝 ⟨π, hπ_prob⟩) ∧
            ∀ y : S, Tendsto (fun M : ℕ ↦ (visitCount ω y M : ℝ) / M) atTop (𝓝 (π.real {y})) := by
  have hesc : ∀ x : S, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) d.kernel,
      ∃ i : ℕ, ω i ∉ transientStates d.kernel := fun x ↦
    (ae_hittingAfter_sUnion_recurrentClasses_ne_top_of_finite (κ := d.kernel)
      (Measure.dirac x)).mono fun ω hω ↦ by
      simpa only [ne_eq, hittingAfter_eq_top_iff, zero_le, forall_const, not_forall, not_not,
        sUnion_recurrentClasses_eq_compl_transientStates, Set.mem_compl_iff] using hω
  refine ⟨(d.ae_tail_orbit_eq_recurrentClass_of_measure ν hesc).mono fun ω ⟨m, hm, A, hA, h⟩ ↦
      ⟨m, hm, A, posRecurrentClasses_eq_recurrentClasses_of_finite (κ := d.kernel) ▸ hA, h⟩, ?_⟩
  intro A hA π hπ_prob hπ_inv hπ_supp j
  have hA_pos : A ∈ posRecurrentClasses d.kernel := by
    rwa [posRecurrentClasses_eq_recurrentClasses_of_finite]
  have : IsProbabilityMeasure π := hπ_prob
  filter_upwards [d.ae_tendsto_occupationProbMeasure_of_posRecurrentClass hA_pos hπ_prob hπ_inv
      hπ_supp ν j, d.ae_tendsto_visitCount_div_of_posRecurrentClass hA_pos hπ_inv hπ_supp ν j]
    with ω hocc hfreq hmem using ⟨hocc hmem, hfreq hmem⟩

/-- Explicit Random Iteration Algorithm (RIA) realization via `TauCeti`'s state sampler. -/
theorem hasLaw_countableSampler_ria [Nonempty S] (d : DIFS S ι) (e : S ↪ ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {U : ℕ → Ω → Set.Ico (0 : ℝ) 1} {P : Measure Ω}
    (hU : ∀ i, Measurable (U i)) (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i)
      ((volume : Measure ℝ).comap (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ)) P)
    (ν : Measure S) [IsProbabilityMeasure ν] :
    HasLaw (fun ω ↦ randomizedChain (ν.countableSampler e)
      (fun x ↦ (d.kernel x).countableSampler e) (fun i ↦ U i ω)) (markovChainLaw ν d.kernel) P :=
  hasLaw_countableSampler_randomizedChain e hU hindep hlaw ν d.kernel

/-- Place-dependent index sampler for the Random Iteration Algorithm (RIA). -/
noncomputable def indexSampler (d : DIFS S ι) (eι : ι ↪ ℕ) (x : S)
    (u : Set.Ico (0 : ℝ) 1) : ι :=
  let : MeasurableSpace ι := ⊤; let : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  let : Nonempty ι := d.nonempty_index x; ((d.weightPMF x).toMeasure).countableSampler eι u

private lemma measurable_riaStep (d : DIFS S ι) (eι : ι ↪ ℕ) :
    Measurable (uncurry fun x (u : Set.Ico (0 : ℝ) 1) ↦ d.maps (d.indexSampler eι x u) x) := by
  let : MeasurableSpace ι := ⊤; let : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  by_cases hne : Nonempty ι
  · have hsamp : Measurable (fun p : S × Set.Ico (0 : ℝ) 1 ↦ d.indexSampler eι p.1 p.2) := by
      simpa only [indexSampler] using Measure.measurable_countableSampler_family eι
        (fun x ↦ (d.weightPMF x).toMeasure) (measurable_of_countable _)
    exact (measurable_of_countable (fun q : ι × S ↦ d.maps q.1 q.2)).comp
      (hsamp.prodMk measurable_fst)
  · have hemp : IsEmpty S := ⟨fun x ↦ hne (d.nonempty_index x)⟩
    exact fun s _ ↦ by
      convert MeasurableSet.empty
      exact Set.eq_empty_of_forall_notMem fun (p : S × Set.Ico (0 : ℝ) 1) _ ↦ hemp.false p.1

private lemma map_riaStep (d : DIFS S ι) (eι : ι ↪ ℕ) (x : S) :
    ((volume : Measure ℝ).comap (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ)).map
        (fun u ↦ d.maps (d.indexSampler eι x u) x) = d.kernel x := by
  let : MeasurableSpace ι := ⊤; let : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  let : Nonempty ι := d.nonempty_index x
  let f : Set.Ico (0 : ℝ) 1 → ι := ((d.weightPMF x).toMeasure).countableSampler eι
  have hmeas_map : Measurable (fun i : ι ↦ d.maps i x) := measurable_of_countable _
  have hcomp : (fun u ↦ d.maps (d.indexSampler eι x u) x) = (fun i ↦ d.maps i x) ∘ f := rfl
  rw [hcomp, ← Measure.map_map hmeas_map ((d.weightPMF x).toMeasure.measurable_countableSampler eι),
    (d.weightPMF x).toMeasure.map_countableSampler eι, PMF.toMeasure_map _ _ hmeas_map,
    ← rowPMF, kernel, Kernel.ofPMF_apply]

/-- Literal index-driven Random Iteration Algorithm (RIA) realization from `x₀ : S`. -/
theorem hasLaw_indexSampler_ria_dirac (d : DIFS S ι) (eι : ι ↪ ℕ) (x₀ : S)
    {Ω : Type*} [MeasurableSpace Ω] {U : ℕ → Ω → Set.Ico (0 : ℝ) 1} {P : Measure Ω}
    (hU : ∀ i, Measurable (U i)) (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i)
      ((volume : Measure ℝ).comap (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ)) P) :
    HasLaw (fun ω ↦ randomizedChain (fun _ ↦ x₀)
        (fun x u ↦ d.maps (d.indexSampler eι x u) x) (fun i ↦ U i ω))
      (markovChainLaw (Measure.dirac x₀) d.kernel) P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure
      ((volume : Measure ℝ).comap (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ)) :=
    (hlaw 0).isProbabilityMeasure_iff.mp inferInstance
  exact hasLaw_randomizedChain measurable_const (d.measurable_riaStep eι) hU hindep hlaw
    (Measure.dirac x₀) d.kernel (by rw [Measure.map_const, measure_univ, one_smul])
    (d.map_riaStep eι)

/-- Index-driven Random Iteration Algorithm (RIA) realization from an initial law `ν`. -/
theorem hasLaw_indexSampler_ria [Nonempty S] (d : DIFS S ι) (eS : S ↪ ℕ) (eι : ι ↪ ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {U : ℕ → Ω → Set.Ico (0 : ℝ) 1} {P : Measure Ω}
    (hU : ∀ i, Measurable (U i)) (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i)
      ((volume : Measure ℝ).comap (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ)) P)
    (ν : Measure S) [IsProbabilityMeasure ν] :
    HasLaw (fun ω ↦ randomizedChain (ν.countableSampler eS)
        (fun x u ↦ d.maps (d.indexSampler eι x u) x) (fun i ↦ U i ω))
      (markovChainLaw ν d.kernel) P :=
  hasLaw_randomizedChain (ν.measurable_countableSampler eS) (d.measurable_riaStep eι) hU hindep
    hlaw ν d.kernel (ν.map_countableSampler eS) (d.map_riaStep eι)

/-- Transfer of Corollary 6.6 occupation convergence to any RIA realization `X`. -/
theorem hasLaw_tendsto_occupationProbMeasure_of_posRecurrentClass [TopologicalSpace S]
    [OpensMeasurableSpace S] (d : DIFS S ι) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ → S} {ν : Measure S} (hX : HasLaw X (markovChainLaw ν d.kernel) P)
    {A : Set S} (hA : A ∈ posRecurrentClasses d.kernel) {π : Measure S}
    (hπ_prob : IsProbabilityMeasure π) (hπ_inv : d.kernel.Invariant π) (hπ_supp : π Aᶜ = 0)
    (j : ℕ) :
    ∀ᵐ ω ∂P, X ω j ∈ A →
      Tendsto (fun M : ℕ ↦ occupationProbMeasure (X ω) M) atTop (𝓝 ⟨π, hπ_prob⟩) := by
  have hlaw := d.ae_tendsto_occupationProbMeasure_of_posRecurrentClass hA hπ_prob hπ_inv hπ_supp ν j
  rw [← hX.map_eq] at hlaw; exact ae_of_ae_map hX.aemeasurable hlaw

end DIFS

end RenderAndRIA

/-! ### Section 6.4: Concrete Non-Vacuity Witnesses -/

section NonVacuity

lemma twoStateDIFS_isPosIrreducible : IsPosIrreducible twoStateDIFS.kernel := fun x y ↦
  reachesPos_of_pos <| (twoStateDIFS.kernel_apply_singleton_pos_iff x y).mpr <| by
    by_cases hxy : x = y <;> [exact ⟨1, by simp [twoStateDIFS, hxy]⟩;
      exact ⟨0, by cases x <;> cases y <;> simp_all [twoStateDIFS]⟩]

lemma twoStateDIFS_posRecurrentClasses : posRecurrentClasses twoStateDIFS.kernel = {Set.univ} := by
  have hcomm : ∀ x : Bool, twoStateDIFS.kernel.communicatingClass x = Set.univ := fun x ↦ by
    ext y; simpa only [Kernel.mem_communicatingClass_iff, Set.mem_univ, iff_true] using
      Kernel.isIrreducible_count_iff_forall_communicates.mp
        twoStateDIFS_isPosIrreducible.isIrreducible x y
  ext A; rw [posRecurrentClasses_eq_recurrentClasses_of_finite, Set.mem_singleton_iff]
  exact ⟨fun ⟨x, _, h⟩ ↦ h ▸ hcomm x, fun h ↦
    let ⟨y, hy⟩ := Kernel.exists_isRecurrent (κ := twoStateDIFS.kernel)
    ⟨y, hy, h.trans (hcomm y).symm⟩⟩

theorem twoStateDIFS_existsUnique_invariant_probability :
    ∃! π : Measure Bool, IsProbabilityMeasure π ∧ twoStateDIFS.kernel.Invariant π :=
  (twoStateDIFS.existsUnique_invariant_probability_of_unique_posRecurrentClass
    twoStateDIFS_posRecurrentClasses).1

/-- Concrete four-state DIFS on `Bool × Bool` with two disjoint positive recurrent classes. -/
noncomputable def twoClassDIFS : DIFS (Bool × Bool) (Fin 2) where
  maps i p := if i = 0 then (p.1, !p.2) else p
  weights i p :=
    if i = 0 then (if p.2 then 1 / 3 else 2 / 3) else (if p.2 then 2 / 3 else 1 / 3)
  weights_pos i p := by fin_cases i <;> cases p.2 <;> norm_num
  weights_sum_one p := by cases p.2 <;> norm_num [Fin.sum_univ_two]

private lemma twoClassDIFS_closed (c : Bool) :
    twoClassDIFS.kernel.IsClosedSet {p : Bool × Bool | p.1 = c} := by
  rw [twoClassDIFS.isClosedSet_iff_setHutchinsonOp_subset]; rintro q hq
  obtain ⟨i, p, hp, rfl⟩ := Dynamics.mem_setHutchinsonOp_iff.mp hq
  fin_cases i <;> simpa [twoClassDIFS] using hp

private lemma twoClassDIFS_communicatingClass (c : Bool) :
    twoClassDIFS.kernel.communicatingClass (c, false) = {p : Bool × Bool | p.1 = c} := by
  ext ⟨c', b'⟩
  rw [Kernel.mem_communicatingClass_iff, Kernel.communicates_def, Set.mem_ofPred_eq]; constructor
  · rintro ⟨hreach, _⟩; obtain ⟨n, hn⟩ := (Kernel.reaches_def (c, false) (c', b')).mp hreach
    by_contra hne
    have hpow := Kernel.pow_apply_compl_eq_zero twoClassDIFS.kernel
      (Set.to_countable _).measurableSet (twoClassDIFS_closed c) n (x := (c, false)) rfl
    have hle := measure_mono (μ := (twoClassDIFS.kernel ^ n) (c, false))
      (Set.singleton_subset_iff.mpr hne : {(c', b')} ⊆ {p : Bool × Bool | p.1 = c}ᶜ)
    rw [hpow] at hle; exact (lt_of_lt_of_le hn hle).false
  · intro hc; dsimp only at hc; rw [hc]; cases b' with
    | false => exact ⟨Kernel.Reaches.refl _, Kernel.Reaches.refl _⟩
    | true =>
      exact ⟨Kernel.reaches_of_pos ((twoClassDIFS.kernel_apply_singleton_pos_iff _ _).mpr
          ⟨0, by simp [twoClassDIFS]⟩), Kernel.reaches_of_pos
          ((twoClassDIFS.kernel_apply_singleton_pos_iff _ _).mpr ⟨0, by simp [twoClassDIFS]⟩)⟩

theorem twoClassDIFS_not_countable_invariant_probability :
    ¬ ({π : Measure (Bool × Bool) |
      IsProbabilityMeasure π ∧ twoClassDIFS.kernel.Invariant π}).Countable := by
  have hmem : ∀ c : Bool,
      {p : Bool × Bool | p.1 = c} ∈ posRecurrentClasses twoClassDIFS.kernel := fun c ↦ by
    rw [posRecurrentClasses_eq_recurrentClasses_of_finite, ← twoClassDIFS_communicatingClass c,
      mem_recurrentClasses_iff_isClosed_communicatingClass_of_finite,
      twoClassDIFS_communicatingClass c]
    exact twoClassDIFS_closed c
  exact twoClassDIFS.not_countable_invariant_probability_of_two_posRecurrentClasses
    ⟨_, hmem false, _, hmem true, fun heq ↦ Bool.false_ne_true
      (heq ▸ (rfl : (false : Bool) = false) :
        ((false, false) : Bool × Bool) ∈ {p : Bool × Bool | p.1 = true})⟩

/-- Concrete lattice-subset `DIFS` witness built via `DIFS.ofLatticeSubset`. -/
noncomputable def latticeExampleDIFS :
    DIFS ({gridPoint (Pi.basisFun ℝ (Fin 1)) 1 0,
      gridPoint (Pi.basisFun ℝ (Fin 1)) 1 (fun _ ↦ 1)} : Set (Fin 1 → ℝ)) (Fin 2) :=
  DIFS.ofLatticeSubset _ (fun i x ↦ if i = 0 then x else (fun _ ↦ 1 - x 0))
    (fun i x hx ↦ by
      fin_cases i
      · exact hx
      · have h0 : gridPoint (Pi.basisFun ℝ (Fin 1)) 1 0 0 = 0 := by rw [gridPoint_zero]; rfl
        have h1 : gridPoint (Pi.basisFun ℝ (Fin 1)) 1 (fun _ ↦ 1) 0 = 1 := by
          rw [← Pi.basisFun_repr ℝ (Fin 1)
            (gridPoint (Pi.basisFun ℝ (Fin 1)) 1 (fun _ ↦ 1)) 0, repr_gridPoint]; norm_num
        rcases hx with rfl | rfl <;> [right; left] <;> ext j <;> fin_cases j <;> simp [h0, h1])
    (fun i _ ↦ if i = 0 then 1 / 3 else 2 / 3)
    (fun i _ _ ↦ by fin_cases i <;> norm_num) (fun _ _ ↦ by norm_num [Fin.sum_univ_two])

end NonVacuity

end Papers.arxiv_2410_15139
