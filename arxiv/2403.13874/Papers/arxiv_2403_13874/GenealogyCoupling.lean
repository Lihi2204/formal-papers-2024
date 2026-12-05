module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rinaldo B. Schinazi, "Can a rudderless
   species survive?", arXiv:2403.13874, https://arxiv.org/abs/2403.13874. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.TreeMeasure
public import Papers.arxiv_2403_13874.BranchingMarkovChain

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.Encard

/-!
# Genealogical Bienaymé–Galton–Watson Coupling for Branching Markov Chains

This module formalizes the genealogical Bienaymé–Galton–Watson (BGW) process $\mathbf{Z}$
associated with the branching Markov chain $\mathbf{Y}$ in Section 2 of Rinaldo B. Schinazi,
*Can a rudderless species survive?* (`arXiv:2403.13874v1`).

Defining $Z_0 = 1$ and $Z_n$ as the number of individuals in generation $n$ (children born
upon returns of generation-$(n-1)$ individuals to $O$ before dying), the independence of
particles pushes `bmcLaw κ O α` onto `ProbabilityTheory.gwTreeMeasure (offspringMeasure κ O α)`.
For $\alpha \in (0, 1)$, every particle dies in finite time almost surely, yielding the exact
almost-sure equivalence between survival of $\mathbf{Y}$ and survival of $\mathbf{Z}$, and
hence `bmcSurvivalProb κ O α = gwSurvivalProb (offspringMeasure κ O α)`. At $\alpha = 1$,
particles never die and `bmcSurvivalProb κ O 1 = 1`.

## Main declarations

- `Papers.«arxiv-2403.13874».pathReturnCount`, `Papers.«arxiv-2403.13874».bmcOffspringConfig`,
  `Papers.«arxiv-2403.13874».offspringMeasure`: individual return counts, Ulam–Harris offspring
  configuration, and single-particle offspring distribution $\nu_\alpha$.
- `Papers.«arxiv-2403.13874».bmcLaw_map_bmcOffspringConfig`: pushforward of `bmcLaw` onto
  `ProbabilityTheory.gwTreeMeasure`.
- `Papers.«arxiv-2403.13874».bmcSurvives_iff_hasInfiniteUlamHarrisRay`: deterministic survival
  equivalence for regular finite-lifetime realizations.
- `Papers.«arxiv-2403.13874».bmcSurvivalProb_eq_gwSurvivalProb`,
  `Papers.«arxiv-2403.13874».bmcExtinctionProb_eq_gwExtinctionProb`,
  `Papers.«arxiv-2403.13874».bmcSurvivalProb_one`: identity of survival and extinction
  probabilities for $\alpha \in (0, 1)$ and sure survival at $\alpha = 1$.

## Source correspondence

- `main.tex` (`arXiv:2403.13874v1`), Section 2
  (`Proof of Theorem 1`, first paragraph): definition of the genealogical BGW process
  $\mathbf{Z}$ and equivalence of survival of $\mathbf{Z}$ and $\mathbf{Y}$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2403_13874

section OffspringDefinitions

variable {S : Type*}

/-- Number of positive-time returns of a killed path `path : ℕ → Option S` to `some O`. -/
def pathReturnCount (O : S) (path : ℕ → Option S) : ℕ :=
  {n : ℕ | path (n + 1) = some O}.ncard

/-- Definitional unfolding of `pathReturnCount`. -/
theorem pathReturnCount_def (O : S) (path : ℕ → Option S) :
    pathReturnCount O path = {n : ℕ | path (n + 1) = some O}.ncard :=
  rfl

/-- Ulam–Harris offspring configuration `List ℕ → ℕ` induced by a branching Markov chain
realization `ω : List ℕ → (ℕ → Option S)`, assigning to each individual `u` its number of
positive-time returns to `some O`. -/
def bmcOffspringConfig (O : S) (ω : List ℕ → (ℕ → Option S)) : List ℕ → ℕ :=
  fun u => pathReturnCount O (ω u)

/-- Definitional unfolding of `bmcOffspringConfig`. -/
theorem bmcOffspringConfig_def (O : S) (ω : List ℕ → (ℕ → Option S)) :
    bmcOffspringConfig O ω = fun u => pathReturnCount O (ω u) :=
  rfl

/-- Pointwise evaluation of `bmcOffspringConfig`. -/
@[simp]
theorem bmcOffspringConfig_apply (O : S) (ω : List ℕ → (ℕ → Option S)) (u : List ℕ) :
    bmcOffspringConfig O ω u = pathReturnCount O (ω u) :=
  rfl

/-- Offspring distribution $\nu_\alpha$ of a single individual in the genealogical BGW process
$\mathbf{Z}$: the pushforward of the killed Markov chain law from `some O` under
`pathReturnCount O`. -/
def offspringMeasure [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]
    (O : S) (α : ℝ) : Measure ℕ :=
  (markovChainLaw (Measure.dirac (some O)) (killedKernel κ O α)).map (pathReturnCount O)

/-- Definitional unfolding of `offspringMeasure`. -/
theorem offspringMeasure_def [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]
    (O : S) (α : ℝ) :
    offspringMeasure κ O α =
      (markovChainLaw (Measure.dirac (some O)) (killedKernel κ O α)).map (pathReturnCount O) :=
  rfl

end OffspringDefinitions

section MeasurabilityAndPushforward

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]

private lemma measurableSet_singleton_some (x : S) :
    MeasurableSet ({some x} : Set (Option S)) := by
  have h := Option.measurableEmbedding_some.measurableSet_image.mpr (measurableSet_singleton x)
  simpa using h

local instance instMeasurableSingletonClassOptionGC :
    MeasurableSingletonClass (Option S) where
  measurableSet_singleton
    | none => Option.measurableSet_none
    | some x => measurableSet_singleton_some x

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma encard_eq_tsum_indicator (O : S) (path : ℕ → Option S) :
    ({n : ℕ | path (n + 1) = some O}.encard : ℝ≥0∞) =
      ∑' n : ℕ, ({some O} : Set (Option S)).indicator (fun _ => (1 : ℝ≥0∞)) (path (n + 1)) := by
  have hmeas : MeasurableSet {n : ℕ | path (n + 1) = some O} :=
    (Set.to_countable _).measurableSet
  have hcount : ({n : ℕ | path (n + 1) = some O}.encard : ℝ≥0∞) =
      Measure.count {n : ℕ | path (n + 1) = some O} := by
    rw [Measure.count_apply hmeas]
  rw [hcount, ← lintegral_indicator_one hmeas, lintegral_count]
  refine tsum_congr fun n => ?_
  rfl

/-- `pathReturnCount O` is measurable on path space `ℕ → Option S`. -/
@[fun_prop]
theorem measurable_pathReturnCount (O : S) : Measurable (pathReturnCount O) := by
  have henc : Measurable fun path : ℕ → Option S =>
      ({n : ℕ | path (n + 1) = some O}.encard : ℝ≥0∞) := by
    simp_rw [encard_eq_tsum_indicator]
    refine Measurable.tsum fun n => ?_
    exact (measurable_const.indicator (measurableSet_singleton_some O)).comp (measurable_pi_apply _)
  have hfloor : Measurable ((Nat.floor : ℝ → ℕ) ∘ ENNReal.toReal) :=
    Measurable.comp (g := (Nat.floor : ℝ → ℕ)) (f := ENNReal.toReal)
      (Monotone.measurable fun _ _ h => Nat.floor_mono h) ENNReal.measurable_toReal
  convert hfloor.comp henc using 1
  ext path
  simp only [pathReturnCount_def, Set.ncard_def, Function.comp_apply]
  cases ({n : ℕ | path (n + 1) = some O}.encard) with
  | top => simp
  | coe n => simp

/-- `bmcOffspringConfig O` is measurable from `List ℕ → (ℕ → Option S)` to `List ℕ → ℕ`. -/
@[fun_prop]
theorem measurable_bmcOffspringConfig (O : S) : Measurable (bmcOffspringConfig O) :=
  measurable_pi_iff.mpr fun u => (measurable_pathReturnCount O).comp (measurable_pi_apply u)

/-- `offspringMeasure` is a probability measure for every `α : ℝ`. -/
instance instIsProbabilityMeasureOffspringMeasure (κ : Kernel S S) [IsMarkovKernel κ]
    (O : S) (α : ℝ) : IsProbabilityMeasure (offspringMeasure κ O α) :=
  ⟨by
    rw [offspringMeasure_def, Measure.map_apply (measurable_pathReturnCount O) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- Pushforward of `bmcLaw` under `bmcOffspringConfig` is the homogeneous Galton–Watson
product tree measure `ProbabilityTheory.gwTreeMeasure (offspringMeasure κ O α)`. -/
theorem bmcLaw_map_bmcOffspringConfig (κ : Kernel S S) [IsMarkovKernel κ] (O : S) (α : ℝ) :
    (bmcLaw κ O α).map (bmcOffspringConfig O) =
      ProbabilityTheory.gwTreeMeasure (offspringMeasure κ O α) := by
  rw [bmcLaw_def, ProbabilityTheory.gwTreeMeasure_def, offspringMeasure_def]
  exact Measure.infinitePi_map_pi
    (fun _ : List ℕ => markovChainLaw (Measure.dirac (some O)) (killedKernel κ O α))
    (fun _ => measurable_pathReturnCount O)

/-- Mean extended-real return count of a killed path started at `some O`. -/
theorem lintegral_encard_return_eq_tsum (κ : Kernel S S) [IsMarkovKernel κ] (O : S)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∫⁻ path, ({n : ℕ | path (n + 1) = some O}.encard : ℝ≥0∞)
        ∂markovChainLaw (Measure.dirac (some O)) (killedKernel κ O α) =
      ∑' n : ℕ, ENNReal.ofReal (α ^ (n + 1)) * (κ ^ (n + 1)) O {O} := by
  refine (lintegral_encard_setOf_eq_tsum _
    (P := fun (n : ℕ) (path : ℕ → Option S) => path (n + 1) = some O) fun n =>
      (measurableSet_singleton_some O).preimage (measurable_pi_apply (n + 1))).trans ?_
  refine tsum_congr fun n => ?_
  rw [Measure.markovChainLaw_setOf_apply_eq_comp,
    Measure.dirac_bind ((killedKernel κ O α ^ (n + 1)).measurable),
    killedKernel_pow_some_some κ O hα0 hα1 (n + 1) O O]

end MeasurabilityAndPushforward

section DeterministicSurvivalEquivalence

variable {S : Type*}

/-- Path-regularity conditions on a killed path `path : ℕ → Option S` started at `some O`:
it starts at `some O`, once in the cemetery `none` it remains `none` forever, and it returns to
`some O` only finitely many times. -/
def IsRegularKilledPath (O : S) (path : ℕ → Option S) : Prop :=
  path 0 = some O ∧
    (∀ m n : ℕ, m ≤ n → (path n).isSome → (path m).isSome) ∧
    {n : ℕ | path (n + 1) = some O}.Finite

private lemma alive_iff_bmcBirthTime_ne_top {O : S} {ω : List ℕ → (ℕ → Option S)}
    (hreg : ∀ u : List ℕ, IsRegularKilledPath O (ω u)) (u : List ℕ) :
    ulamHarrisAlive (bmcOffspringConfig O ω) u = true ↔ bmcBirthTime O ω u ≠ ⊤ := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u k ih =>
    rw [ulamHarrisAlive_snoc, Bool.and_eq_true, decide_eq_true_eq, ih,
      bmcBirthTime_append_singleton]
    simp only [ne_eq, WithTop.add_eq_top, not_or]
    rw [← ne_eq (a := positiveReturnTime O (ω u) k), positiveReturnTime_ne_top_iff,
      bmcOffspringConfig_apply, pathReturnCount_def,
      successiveVisit_ne_top_iff_lt_ncard (hreg u).2.2]

private lemma positiveReturnTime_eq_coe_spec {O : S} {path : ℕ → Option S} {k r : ℕ}
    (hr : positiveReturnTime O path k = r) :
    1 ≤ r ∧ path r = some O := by
  rw [positiveReturnTime_def] at hr
  cases hr0 : successiveVisit (fun n (_ : Unit) => path (n + 1)) (some O) k () with
  | top => simp [hr0] at hr
  | coe m =>
    rw [hr0] at hr
    have hmr_wt : ((m + 1 : ℕ) : WithTop ℕ) = (r : WithTop ℕ) := by
      simpa [Nat.cast_add] using hr
    have hmr : m + 1 = r := WithTop.coe_inj.mp hmr_wt
    obtain ⟨hm_eq, _⟩ := successiveVisit_eq_coe_iff.mp hr0
    subst hmr
    exact ⟨by omega, hm_eq⟩

private lemma bmcSurvives_of_hasInfiniteUlamHarrisRay {O : S} {ω : List ℕ → (ℕ → Option S)}
    (hreg : ∀ u : List ℕ, IsRegularKilledPath O (ω u))
    (hray : HasInfiniteUlamHarrisRay (bmcOffspringConfig O ω)) :
    bmcSurvives O ω := by
  intro t
  have hpos : 0 < ulamHarrisGenSize (bmcOffspringConfig O ω) t :=
    (hasInfiniteUlamHarrisRay_iff_forall_ulamHarrisGenSize_pos _).mp hray t
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  rw [mem_ulamHarrisGenFinset] at hu
  rcases hu with ⟨hlen, halive⟩
  have hfin : ∀ j : ℕ, ∃ b : ℕ, bmcBirthTime O ω (u.take j) = b := fun j => by
    have hp : ulamHarrisAlive (bmcOffspringConfig O ω) (u.take j) = true :=
      ulamHarrisAlive_of_prefix (List.take_prefix j u) halive
    obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp
      ((alive_iff_bmcBirthTime_ne_top hreg (u.take j)).mp hp)
    exact ⟨b, hb.symm⟩
  let P : ℕ → Prop := fun j => j ≤ t ∧ bmcBirthTime O ω (u.take j) ≤ (t : WithTop ℕ)
  have hmax_ex : ∃ j ≤ t, P j ∧ ∀ m ≤ t, P m → m ≤ j := by
    classical
    let S_idx := (Finset.range (t + 1)).filter (fun j => bmcBirthTime O ω (u.take j) ≤ t)
    have h0mem : 0 ∈ S_idx := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos t), by simp⟩
    have hne : S_idx.Nonempty := ⟨0, h0mem⟩
    refine ⟨S_idx.max' hne, ?_, ?_, ?_⟩
    · exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1)
    · have hm := Finset.mem_filter.mp (Finset.max'_mem _ hne)
      exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hm.1), hm.2⟩
    · intro m hmt hPm
      exact Finset.le_max' S_idx m
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hmt), hPm.2⟩)
  obtain ⟨j, hjt, ⟨_, hbj_le⟩, hmax⟩ := hmax_ex
  obtain ⟨bj, hbj_eq⟩ := hfin j
  rw [hbj_eq] at hbj_le
  have hbj_le_nat : bj ≤ t := WithTop.coe_le_coe.mp hbj_le
  refine ⟨u.take j, bj, hbj_eq, hbj_le_nat, ?_⟩
  by_cases hjt_eq : j = t
  · subst hjt_eq
    have hut : u.take j = u := List.take_of_length_le (Nat.le_of_eq hlen)
    rw [hut] at hbj_eq ⊢
    have hlen_le : (j : WithTop ℕ) ≤ (bj : WithTop ℕ) := by
      rw [← hlen, ← hbj_eq]
      exact length_le_bmcBirthTime O ω u
    have hjeq : j = bj := Nat.le_antisymm (WithTop.coe_le_coe.mp hlen_le) hbj_le_nat
    simp [hjeq, (hreg u).1]
  · have hjlt : j < t := Nat.lt_of_le_of_ne hjt hjt_eq
    have hj1_le : j + 1 ≤ t := hjlt
    have hj_len : j < u.length := hlen ▸ hjlt
    have hnot : ¬ (bmcBirthTime O ω (u.take (j + 1)) ≤ (t : WithTop ℕ)) := by
      intro hle
      have := hmax (j + 1) hj1_le ⟨hj1_le, hle⟩
      omega
    rw [List.take_succ_eq_append_getElem hj_len, bmcBirthTime_append_singleton, hbj_eq] at hnot
    obtain ⟨r, hr_eq⟩ := WithTop.ne_top_iff_exists.mp
      ((positiveReturnTime_ne_top_iff O (ω (u.take j)) u[j]).mpr fun htop => by
        have h1 : ulamHarrisAlive (bmcOffspringConfig O ω) (u.take (j + 1)) = true :=
          ulamHarrisAlive_of_prefix (List.take_prefix (j + 1) u) halive
        rw [List.take_succ_eq_append_getElem hj_len, ulamHarrisAlive_snoc, Bool.and_eq_true,
          decide_eq_true_eq, bmcOffspringConfig_apply, pathReturnCount_def] at h1
        exact (successiveVisit_ne_top_iff_lt_ncard (hreg (u.take j)).2.2).mpr h1.2 htop)
    rw [← hr_eq] at hnot
    have htr : t - bj ≤ r := by
      have hnot' : ¬ (((bj + r : ℕ) : WithTop ℕ) ≤ (t : WithTop ℕ)) := by
        simpa [Nat.cast_add] using hnot
      have hnot_nat : ¬ (bj + r ≤ t) := mt WithTop.coe_le_coe.mpr hnot'
      omega
    obtain ⟨_, hr_visit⟩ := positiveReturnTime_eq_coe_spec hr_eq.symm
    have hr_some : (ω (u.take j) r).isSome := by simp [hr_visit]
    exact (hreg (u.take j)).2.1 (t - bj) r htr hr_some

private lemma hasInfiniteUlamHarrisRay_of_bmcSurvives {O : S} {ω : List ℕ → (ℕ → Option S)}
    (hreg : ∀ u : List ℕ, IsRegularKilledPath O (ω u))
    (hkill : ∀ u : List ℕ, ∃ L : ℕ, ω u L = none)
    (hsurv : bmcSurvives O ω) :
    HasInfiniteUlamHarrisRay (bmcOffspringConfig O ω) := by
  by_contra hnot
  have hfin : (ulamHarrisAliveSet (bmcOffspringConfig O ω)).Finite :=
    Set.not_infinite.mp
      (mt (hasInfiniteUlamHarrisRay_iff_infinite_ulamHarrisAliveSet _).mpr hnot)
  choose b_fn hb_eq using fun u : hfin.toFinset =>
    WithTop.ne_top_iff_exists.mp
      ((alive_iff_bmcBirthTime_ne_top hreg u.1).mp
        (mem_ulamHarrisAliveSet_iff.mp ((Set.Finite.mem_toFinset hfin).mp u.2)))
  choose L_fn hL_eq using hkill
  let T : ℕ := 1 + ∑ u ∈ hfin.toFinset.attach, (b_fn u + L_fn u.1)
  obtain ⟨u₀, b₀, hb₀_eq, _, halive⟩ := hsurv T
  have hu₀_alive : u₀ ∈ ulamHarrisAliveSet (bmcOffspringConfig O ω) :=
    mem_ulamHarrisAliveSet_iff.mpr
      ((alive_iff_bmcBirthTime_ne_top hreg u₀).mpr (by simp [hb₀_eq]))
  have hu₀_mem : u₀ ∈ hfin.toFinset := (Set.Finite.mem_toFinset hfin).mpr hu₀_alive
  let u₀' : hfin.toFinset := ⟨u₀, hu₀_mem⟩
  have hb₀_val : b_fn u₀' = b₀ :=
    WithTop.coe_inj.mp ((hb_eq u₀').trans hb₀_eq)
  have hsum_le : b_fn u₀' + L_fn u₀ ≤ ∑ u ∈ hfin.toFinset.attach, (b_fn u + L_fn u.1) :=
    Finset.single_le_sum (f := fun u : hfin.toFinset => b_fn u + L_fn u.1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_attach _ u₀')
  have hLT : L_fn u₀ ≤ T - b₀ := by
    dsimp [T]
    omega
  have hsome_L : (ω u₀ (L_fn u₀)).isSome := (hreg u₀).2.1 (L_fn u₀) (T - b₀) hLT halive
  rw [hL_eq u₀] at hsome_L
  simp at hsome_L

/-- Deterministic survival equivalence between the branching Markov chain $\mathbf{Y}$ and its
genealogical BGW process $\mathbf{Z}$ on regular finite-lifetime realizations. -/
theorem bmcSurvives_iff_hasInfiniteUlamHarrisRay {O : S} {ω : List ℕ → (ℕ → Option S)}
    (hreg : ∀ u : List ℕ, IsRegularKilledPath O (ω u))
    (hkill : ∀ u : List ℕ, ∃ L : ℕ, ω u L = none) :
    bmcSurvives O ω ↔ HasInfiniteUlamHarrisRay (bmcOffspringConfig O ω) :=
  ⟨hasInfiniteUlamHarrisRay_of_bmcSurvives hreg hkill,
    bmcSurvives_of_hasInfiniteUlamHarrisRay hreg⟩

end DeterministicSurvivalEquivalence

section AlmostSureCoupling

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]

local instance instMeasurableSingletonClassOptionGC2 :
    MeasurableSingletonClass (Option S) where
  measurableSet_singleton
    | none => Option.measurableSet_none
    | some x => measurableSet_singleton_some x

omit [MeasurableSingletonClass S] in
private lemma ae_cemetery_absorbing (κ : Kernel S S) [IsMarkovKernel κ] (O : S) (α : ℝ) :
    ∀ᵐ path ∂markovChainLaw (Measure.dirac (some O)) (killedKernel κ O α),
      ∀ m n : ℕ, m ≤ n → (path n).isSome → (path m).isSome := by
  have hstep : ∀ k : ℕ,
      ∀ᵐ path ∂markovChainLaw (Measure.dirac (some O)) (killedKernel κ O α),
        path k = none → path (k + 1) = none := fun k => by
    have hpair := markovChainLaw_map_pair_succ
      (Measure.dirac (some O)) (killedKernel κ O α) k
    have hmeas_pair : Measurable fun path : ℕ → Option S => (path k, path (k + 1)) :=
      (measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1))
    let bad : Set (Option S × Option S) := {p | p.1 = none ∧ p.2 ≠ none}
    have hbad_meas : MeasurableSet bad :=
      (Option.measurableSet_none.preimage measurable_fst).inter
        (Option.measurableSet_none.compl.preimage measurable_snd)
    have hzero : markovChainLaw (Measure.dirac (some O)) (killedKernel κ O α)
        {path | path k = none ∧ path (k + 1) ≠ none} = 0 := by
      have hpre : {path : ℕ → Option S | path k = none ∧ path (k + 1) ≠ none} =
          (fun path : ℕ → Option S => (path k, path (k + 1))) ⁻¹' bad := rfl
      rw [hpre, ← Measure.map_apply hmeas_pair hbad_meas, hpair,
        Measure.compProd_apply hbad_meas]
      have hker_zero : ∀ x : Option S, killedKernel κ O α x (Prod.mk x ⁻¹' bad) = 0 := fun x => by
        by_cases hx : x = none
        · subst hx
          have hsub : Prod.mk none ⁻¹' bad ⊆ ({none} : Set (Option S))ᶜ := by
            intro y hy
            simpa [bad] using hy.2
          refine measure_mono_null hsub ?_
          rw [killedKernel_none, Measure.dirac_apply' _ Option.measurableSet_none.compl]
          simp
        · have hsub : Prod.mk x ⁻¹' bad = ∅ := by
            ext y
            simp [bad, hx]
          simp [hsub]
      simp [hker_zero]
    rw [ae_iff]
    convert hzero using 2
    ext path
    simp [not_imp]
  filter_upwards [ae_all_iff.mpr hstep] with path hpath m n hmn
  have h_imp : path m = none → path n = none := by
    induction hmn with
    | refl => exact id
    | @step k hk ih => exact fun hm => hpath k (ih hm)
  intro hsome
  by_contra hnot
  have hnone_n : path n = none := h_imp (Option.not_isSome_iff_eq_none.mp hnot)
  simp [hnone_n] at hsome

private lemma ae_finite_return_of_lt_one (κ : Kernel S S) [IsMarkovKernel κ] (O : S)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∀ᵐ path ∂markovChainLaw (Measure.dirac (some O)) (killedKernel κ O α),
      {n : ℕ | path (n + 1) = some O}.Finite := by
  have hlt : ∫⁻ path, ({n : ℕ | path (n + 1) = some O}.encard : ℝ≥0∞)
      ∂markovChainLaw (Measure.dirac (some O)) (killedKernel κ O α) < ⊤ := by
    rw [lintegral_encard_return_eq_tsum κ O hα0 hα1.le]
    have hle : (fun n : ℕ => ENNReal.ofReal (α ^ (n + 1)) * (κ ^ (n + 1)) O {O}) ≤
        fun n : ℕ => (ENNReal.ofReal α) ^ (n + 1) := by
      intro n
      dsimp only
      rw [ENNReal.ofReal_pow hα0]
      exact mul_le_of_le_one_right (by positivity) (by simpa using prob_le_one)
    refine lt_of_le_of_lt (tsum_le_tsum hle) ?_
    simp_rw [pow_succ']
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr hα1)))
  have hm_enc : Measurable fun path : ℕ → Option S =>
      ({n : ℕ | path (n + 1) = some O}.encard : ℝ≥0∞) := by
    simp_rw [encard_eq_tsum_indicator]
    exact Measurable.tsum fun n =>
      (measurable_const.indicator (measurableSet_singleton_some O)).comp (measurable_pi_apply _)
  filter_upwards [ae_lt_top hm_enc hlt.ne] with path hfin
  exact Set.encard_lt_top_iff.mp (by exact_mod_cast hfin)

private lemma killedKernel_pow_some_compl_none (κ : Kernel S S) [IsMarkovKernel κ] (O : S)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (n : ℕ) (x : S) :
    ((killedKernel κ O α) ^ n) (some x) ({none} : Set (Option S))ᶜ = ENNReal.ofReal (α ^ n) := by
  induction n generalizing x with
  | zero =>
    simp [pow_zero, Kernel.one_def, Kernel.id_apply]
  | succ n ih =>
    have hs : MeasurableSet ({none} : Set (Option S))ᶜ := Option.measurableSet_none.compl
    have hnone : ((killedKernel κ O α) ^ n) none ({none} : Set (Option S))ᶜ = 0 := by
      rw [killedKernel_pow_none κ O α n, Measure.dirac_apply' _ hs]
      simp
    rw [pow_succ]
    change ((killedKernel κ O α ^ n) ∘ₖ killedKernel κ O α) (some x) ({none} : Set (Option S))ᶜ = _
    rw [Kernel.comp_apply' _ _ _ hs, killedKernel_some κ O hα0 hα1]
    simp only [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul,
      lintegral_dirac' _ ((killedKernel κ O α ^ n).measurable_coe hs), hnone, mul_zero, add_zero]
    rw [lintegral_map ((killedKernel κ O α ^ n).measurable_coe hs) Option.measurable_some]
    simp_rw [ih]
    rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_mul hα0, ← pow_succ']

private lemma ae_exists_killed_of_lt_one (κ : Kernel S S) [IsMarkovKernel κ] (O : S)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∀ᵐ path ∂markovChainLaw (Measure.dirac (some O)) (killedKernel κ O α),
      ∃ L : ℕ, path L = none := by
  have hprob : ∀ n : ℕ,
      markovChainLaw (Measure.dirac (some O)) (killedKernel κ O α) {path | path n ≠ none} =
        ENNReal.ofReal (α ^ n) := fun n => by
    have hpre : {path : ℕ → Option S | path n ≠ none} =
        (fun path : ℕ → Option S => path n) ⁻¹' ({none} : Set (Option S))ᶜ := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply n) Option.measurableSet_none.compl,
      Measure.markovChainLaw_map_eval (Measure.dirac (some O)) (killedKernel κ O α) n,
      Measure.dirac_bind ((killedKernel κ O α ^ n).measurable),
      killedKernel_pow_some_compl_none κ O hα0 hα1.le n O]
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (α ^ n)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1)
  have hzero : markovChainLaw (Measure.dirac (some O)) (killedKernel κ O α)
      {path | ∀ L : ℕ, path L ≠ none} = 0 := by
    refine nonpos_iff_eq_zero.mp (ge_of_tendsto' ht fun n => ?_)
    rw [← hprob n]
    exact measure_mono fun path hpath => hpath n
  rw [ae_iff]
  convert hzero using 2
  ext path
  simp

private lemma ae_isRegularKilledPath_of_lt_one (κ : Kernel S S) [IsMarkovKernel κ] (O : S)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∀ᵐ path ∂markovChainLaw (Measure.dirac (some O)) (killedKernel κ O α),
      IsRegularKilledPath O path := by
  filter_upwards [markovChainLaw_dirac_ae_apply_zero (killedKernel κ O α) (some O),
    ae_cemetery_absorbing κ O α, ae_finite_return_of_lt_one κ O hα0 hα1] with path h0 habs hfin
  exact ⟨h0, habs, hfin⟩

/-- For `α ∈ [0, 1)`, `bmcLaw κ O α`-almost every realization satisfies the exact equivalence
between survival of $\mathbf{Y}$ and survival of its genealogical BGW process $\mathbf{Z}$. -/
theorem ae_bmcSurvives_iff_hasInfiniteUlamHarrisRay (κ : Kernel S S) [IsMarkovKernel κ] (O : S)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∀ᵐ ω ∂bmcLaw κ O α,
      bmcSurvives O ω ↔ HasInfiniteUlamHarrisRay (bmcOffspringConfig O ω) := by
  have hcoord : ∀ u : List ℕ, ∀ᵐ ω ∂bmcLaw κ O α,
      IsRegularKilledPath O (ω u) ∧ ∃ L : ℕ, ω u L = none := fun u => by
    have hmp : MeasurePreserving (fun ω : List ℕ → (ℕ → Option S) => ω u)
        (bmcLaw κ O α) (markovChainLaw (Measure.dirac (some O)) (killedKernel κ O α)) := by
      rw [bmcLaw_def]
      exact measurePreserving_eval_infinitePi _ u
    exact hmp.quasiMeasurePreserving.ae
      ((ae_isRegularKilledPath_of_lt_one κ O hα0 hα1).and
        (ae_exists_killed_of_lt_one κ O hα0 hα1))
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω
  exact bmcSurvives_iff_hasInfiniteUlamHarrisRay (fun u => (hω u).1) (fun u => (hω u).2)

/-- For `α ∈ [0, 1)`, the survival probability of the branching Markov chain $\mathbf{Y}$ equals
the Galton–Watson survival probability of its genealogical BGW process $\mathbf{Z}$. -/
theorem bmcSurvivalProb_eq_gwSurvivalProb (κ : Kernel S S) [IsMarkovKernel κ] (O : S)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    bmcSurvivalProb κ O α = ProbabilityTheory.gwSurvivalProb (offspringMeasure κ O α) := by
  rw [bmcSurvivalProb_def, ← ProbabilityTheory.gwTreeMeasure_real_hasInfiniteUlamHarrisRay,
    ← bmcLaw_map_bmcOffspringConfig κ O α]
  simp only [Measure.real, Measure.map_apply (measurable_bmcOffspringConfig O)
    measurableSet_hasInfiniteUlamHarrisRay]
  refine congrArg ENNReal.toReal (measure_congr ?_)
  filter_upwards [ae_bmcSurvives_iff_hasInfiniteUlamHarrisRay κ O hα0 hα1] with ω hω
  exact hω

/-- For `α ∈ [0, 1)`, the extinction probability of the branching Markov chain $\mathbf{Y}$ equals
the Galton–Watson extinction probability of its genealogical BGW process $\mathbf{Z}$. -/
theorem bmcExtinctionProb_eq_gwExtinctionProb (κ : Kernel S S) [IsMarkovKernel κ] (O : S)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    bmcExtinctionProb κ O α = ProbabilityTheory.gwExtinctionProb (offspringMeasure κ O α) := by
  have hae := ae_bmcSurvives_iff_hasInfiniteUlamHarrisRay κ O hα0 hα1
  rw [bmcExtinctionProb_def]
  have heq : (bmcLaw κ O α).real {ω | bmcDiesOut O ω} =
      (bmcLaw κ O α).real {ω | ¬ HasInfiniteUlamHarrisRay (bmcOffspringConfig O ω)} := by
    refine measureReal_congr ?_
    filter_upwards [hae] with ω hω
    exact not_congr hω
  rw [heq]
  have hpre : {ω : List ℕ → (ℕ → Option S) |
      ¬ HasInfiniteUlamHarrisRay (bmcOffspringConfig O ω)} =
      ((bmcOffspringConfig O) ⁻¹' {cfg : List ℕ → ℕ | HasInfiniteUlamHarrisRay cfg})ᶜ := rfl
  rw [hpre, probReal_compl_eq_one_sub
      ((measurable_bmcOffspringConfig O) measurableSet_hasInfiniteUlamHarrisRay)]
  have hmap : (bmcLaw κ O α).real
      ((bmcOffspringConfig O) ⁻¹' {cfg : List ℕ → ℕ | HasInfiniteUlamHarrisRay cfg}) =
      (ProbabilityTheory.gwTreeMeasure (offspringMeasure κ O α)).real
        {cfg : List ℕ → ℕ | HasInfiniteUlamHarrisRay cfg} := by
    rw [← bmcLaw_map_bmcOffspringConfig κ O α]
    simp only [Measure.real, Measure.map_apply (measurable_bmcOffspringConfig O)
      measurableSet_hasInfiniteUlamHarrisRay]
  rw [hmap, ProbabilityTheory.gwTreeMeasure_real_hasInfiniteUlamHarrisRay,
    ProbabilityTheory.gwSurvivalProb_def, sub_sub_cancel]

/-- At `α = 1` (zero killing), individuals never die and the branching Markov chain $\mathbf{Y}$
survives with probability `1`. -/
theorem bmcSurvivalProb_one (κ : Kernel S S) [IsMarkovKernel κ] (O : S) :
    bmcSurvivalProb κ O 1 = 1 := by
  have hroot_alive : ∀ n : ℕ, ∀ᵐ ω ∂bmcLaw κ O 1, (ω [] n).isSome := fun n => by
    have hmp : MeasurePreserving (fun ω : List ℕ → (ℕ → Option S) => ω [])
        (bmcLaw κ O 1) (markovChainLaw (Measure.dirac (some O)) (killedKernel κ O 1)) := by
      rw [bmcLaw_def]
      exact measurePreserving_eval_infinitePi _ []
    have hset : {path : ℕ → Option S | (path n).isSome} =
        (fun path : ℕ → Option S => path n) ⁻¹' ({none} : Set (Option S))ᶜ := by
      ext path
      simp [Option.isSome_iff_ne_none]
    have hprob : markovChainLaw (Measure.dirac (some O)) (killedKernel κ O 1)
        {path | (path n).isSome} = 1 := by
      rw [hset, ← Measure.map_apply (measurable_pi_apply n) Option.measurableSet_none.compl,
        Measure.markovChainLaw_map_eval (Measure.dirac (some O)) (killedKernel κ O 1) n,
        Measure.dirac_bind ((killedKernel κ O 1 ^ n).measurable),
        killedKernel_pow_some_compl_none κ O zero_le_one le_rfl n O]
      simp
    have hae_path : ∀ᵐ path ∂markovChainLaw (Measure.dirac (some O)) (killedKernel κ O 1),
        (path n).isSome := by
      rw [ae_iff]
      have hcompl : {path : ℕ → Option S | ¬ (path n).isSome} =
          {path : ℕ → Option S | (path n).isSome}ᶜ := rfl
      have hmeas : MeasurableSet {path : ℕ → Option S | (path n).isSome} := by
        rw [hset]
        exact Option.measurableSet_none.compl.preimage (measurable_pi_apply n)
      rw [hcompl, prob_compl_eq_one_sub hmeas, hprob, tsub_self]
    exact hmp.quasiMeasurePreserving.ae hae_path
  have hae_surv : ∀ᵐ ω ∂bmcLaw κ O 1, bmcSurvives O ω := by
    filter_upwards [ae_all_iff.mpr hroot_alive] with ω hω t
    exact ⟨[], 0, bmcBirthTime_nil O ω, Nat.zero_le t, by simpa using hω t⟩
  rw [bmcSurvivalProb_def, measureReal_congr (ae_eq_univ.mpr (mem_ae_iff.mp hae_surv)),
    probReal_univ]

end AlmostSureCoupling

end Papers.arxiv_2403_13874
