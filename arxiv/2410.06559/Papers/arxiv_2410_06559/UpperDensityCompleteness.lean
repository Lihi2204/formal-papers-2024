module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan M. Keith, "The pseudometric
   topology induced by upper asymptotic density", arXiv:2410.06559 (v1),
   https://arxiv.org/abs/2410.06559v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ProgressionDensity
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Upper Asymptotic Density Pseudometric Space and Completeness

This module formalizes the collection $\mathcal{D} \subseteq \mathcal{P}(\mathbb{N})$ of subsets of
$\mathbb{N}$ admitting an asymptotic natural density, its extension and additivity properties with
respect to lower and upper asymptotic density, non-closure of $\mathcal{D}$ under symmetric
difference, the upper asymptotic density pseudometric space `ProbabilityTheory.UpperDensitySpace`
($(\mathcal{P}(\mathbb{N}), d)$ with $d(A, B) = \nu^+(A \triangle B)$), and the completeness of
$(\mathcal{P}(\mathbb{N}), d)$ together with the closedness and completeness of $\mathcal{D}$.

## Main declarations

* `ProbabilityTheory.asymptoticDensitySet`,
  `ProbabilityTheory.mem_asymptoticDensitySet_iff_lower_eq_upper`,
  `ProbabilityTheory.hasAsymptoticDensity_setAsymptoticDensity_of_mem`,
  `ProbabilityTheory.lowerAsymptoticDensity_eq_setAsymptoticDensity_of_mem`,
  `ProbabilityTheory.upperNaturalDensity_eq_setAsymptoticDensity_of_mem`: the collection
  $\mathcal{D}$ and the extension identities $\nu^-|_{\mathcal{D}} = \nu^+|_{\mathcal{D}} = \nu$.
* `ProbabilityTheory.union_mem_asymptoticDensitySet_of_disjoint`,
  `ProbabilityTheory.setAsymptoticDensity_union_of_disjoint`,
  `ProbabilityTheory.lowerAsymptoticDensity_union_ge_of_disjoint`,
  `ProbabilityTheory.upperNaturalDensity_union_le`,
  `ProbabilityTheory.exists_mem_asymptoticDensitySet_symmDiff_notMem`: disjoint additivity of
  asymptotic density, disjoint superadditivity of lower asymptotic density, subadditivity of upper
  asymptotic density, and failure of symmetric-difference closure on $\mathcal{D}$.
* `ProbabilityTheory.UpperDensitySpace`, `ProbabilityTheory.UpperDensitySpace.orderIsoSet`,
  `ProbabilityTheory.UpperDensitySpace.instBooleanAlgebra`,
  `ProbabilityTheory.UpperDensitySpace.instPseudoMetricSpace`,
  `ProbabilityTheory.UpperDensitySpace.asymptoticDensitySet`: the Boolean algebra and pseudometric
  structure on $\mathcal{P}(\mathbb{N})$ induced by $d(A, B) = \nu^+(A \triangle B)$.
* `ProbabilityTheory.abs_upperNaturalDensity_sub_le`,
  `ProbabilityTheory.abs_lowerAsymptoticDensity_sub_le`,
  `ProbabilityTheory.UpperDensitySpace.lipschitzWith_upperNaturalDensity`,
  `ProbabilityTheory.UpperDensitySpace.lipschitzWith_lowerAsymptoticDensity`,
  `ProbabilityTheory.UpperDensitySpace.isClosed_asymptoticDensitySet`: $1$-Lipschitz, uniform, and
  ordinary continuity of $\nu^+$ and $\nu^-$, and closedness of $\mathcal{D}$.
* `ProbabilityTheory.UpperDensitySpace.instCompleteSpace`,
  `ProbabilityTheory.UpperDensitySpace.completeSpace_and_isClosed_asymptoticDensitySet`,
  `ProbabilityTheory.UpperDensitySpace.instCompleteSpaceAsymptoticDensitySet`: completeness of
  $(\mathcal{P}(\mathbb{N}), d)$, closedness of $\mathcal{D}$, and completeness of
  $(\mathcal{D}, d)$.

## Source correspondence

Corresponds to `Keith_2024.tex`:
* Section 1 (lines 109–121): `ProbabilityTheory.asymptoticDensitySet`,
  `ProbabilityTheory.hasAsymptoticDensity_setAsymptoticDensity_of_mem`,
  `ProbabilityTheory.lowerAsymptoticDensity_eq_setAsymptoticDensity_of_mem`,
  `ProbabilityTheory.upperNaturalDensity_eq_setAsymptoticDensity_of_mem`,
  `ProbabilityTheory.union_mem_asymptoticDensitySet_of_disjoint`,
  `ProbabilityTheory.setAsymptoticDensity_union_of_disjoint`,
  `ProbabilityTheory.lowerAsymptoticDensity_union_ge_of_disjoint`,
  `ProbabilityTheory.upperNaturalDensity_union_le`,
  `ProbabilityTheory.exists_mem_asymptoticDensitySet_symmDiff_notMem`,
  `ProbabilityTheory.UpperDensitySpace`.
* `\label{calF_complete}` and `\label{complete_section}` (lines 125–127 and 163–224):
  `ProbabilityTheory.UpperDensitySpace.instCompleteSpace`,
  `ProbabilityTheory.UpperDensitySpace.isClosed_asymptoticDensitySet`,
  `ProbabilityTheory.UpperDensitySpace.completeSpace_and_isClosed_asymptoticDensitySet`,
  `ProbabilityTheory.UpperDensitySpace.instCompleteSpaceAsymptoticDensitySet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace ProbabilityTheory

open Filter Set
open scoped Topology symmDiff ENNReal NNReal

/-! ### Part 1: Asymptotic density collection $\mathcal{D}$ and density inequalities -/

section AsymptoticDensitySet

/-- The collection $\mathcal{D} \subseteq \mathcal{P}(\mathbb{N})$ of subsets of $\mathbb{N}$ that
admit an asymptotic natural density. -/
def asymptoticDensitySet : Set (Set ℕ) :=
  {A : Set ℕ | ∃ d : ℝ, HasAsymptoticDensity A d}

/-- Unfolding formula for `ProbabilityTheory.asymptoticDensitySet`. -/
lemma asymptoticDensitySet_def :
    asymptoticDensitySet = {A : Set ℕ | ∃ d : ℝ, HasAsymptoticDensity A d} := rfl

@[simp, grind =]
lemma mem_asymptoticDensitySet_iff {A : Set ℕ} :
    A ∈ asymptoticDensitySet ↔ ∃ d : ℝ, HasAsymptoticDensity A d := Iff.rfl

/-- A subset $A \subseteq \mathbb{N}$ belongs to $\mathcal{D}$ if and only if its lower and upper
asymptotic densities coincide. -/
theorem mem_asymptoticDensitySet_iff_lower_eq_upper {A : Set ℕ} :
    A ∈ asymptoticDensitySet ↔ lowerAsymptoticDensity A = Dynamics.upperNaturalDensity A :=
  exists_hasAsymptoticDensity_iff_lower_eq_upper A

/-- Any subset $A \subseteq \mathbb{N}$ with asymptotic density $d$ belongs to $\mathcal{D}$. -/
theorem HasAsymptoticDensity.mem_asymptoticDensitySet {A : Set ℕ} {d : ℝ}
    (h : HasAsymptoticDensity A d) : A ∈ asymptoticDensitySet :=
  ⟨d, h⟩

/-- The empty set belongs to $\mathcal{D}$. -/
theorem empty_mem_asymptoticDensitySet : ∅ ∈ asymptoticDensitySet :=
  ⟨0, hasAsymptoticDensity_empty⟩

/-- The full set $\mathbb{N}$ belongs to $\mathcal{D}$. -/
theorem univ_mem_asymptoticDensitySet : Set.univ ∈ asymptoticDensitySet :=
  ⟨1, hasAsymptoticDensity_univ⟩

/-- Every finite subset of $\mathbb{N}$ belongs to $\mathcal{D}$. -/
theorem _root_.Set.Finite.mem_asymptoticDensitySet {A : Set ℕ} (hA : A.Finite) :
    A ∈ asymptoticDensitySet :=
  ⟨0, hA.hasAsymptoticDensity_zero⟩

/-- A subset $A \subseteq \mathbb{N}$ belongs to $\mathcal{D}$ if and only if
$A^c \in \mathcal{D}$. -/
theorem compl_mem_asymptoticDensitySet_iff {A : Set ℕ} :
    Aᶜ ∈ asymptoticDensitySet ↔ A ∈ asymptoticDensitySet :=
  ⟨fun ⟨d, hd⟩ ↦ compl_compl A ▸ ⟨1 - d, hd.compl⟩, fun ⟨d, hd⟩ ↦ ⟨1 - d, hd.compl⟩⟩

/-- Every $A \in \mathcal{D}$ has asymptotic natural density equal to `setAsymptoticDensity A`. -/
theorem hasAsymptoticDensity_setAsymptoticDensity_of_mem {A : Set ℕ}
    (hA : A ∈ asymptoticDensitySet) :
    HasAsymptoticDensity A (setAsymptoticDensity A) := by
  obtain ⟨d, hd⟩ := hA
  rwa [hd.setAsymptoticDensity_eq]

/-- Lower asymptotic density extends asymptotic density on $\mathcal{D}$: for $A \in \mathcal{D}$,
$\nu^-(A) = \nu(A)$. -/
theorem lowerAsymptoticDensity_eq_setAsymptoticDensity_of_mem {A : Set ℕ}
    (hA : A ∈ asymptoticDensitySet) :
    lowerAsymptoticDensity A = setAsymptoticDensity A :=
  (hasAsymptoticDensity_setAsymptoticDensity_of_mem hA).lowerAsymptoticDensity_eq

/-- Upper asymptotic density extends asymptotic density on $\mathcal{D}$: for $A \in \mathcal{D}$,
$\nu^+(A) = \nu(A)$. -/
theorem upperNaturalDensity_eq_setAsymptoticDensity_of_mem {A : Set ℕ}
    (hA : A ∈ asymptoticDensitySet) :
    Dynamics.upperNaturalDensity A = setAsymptoticDensity A :=
  (hasAsymptoticDensity_setAsymptoticDensity_of_mem hA).upperNaturalDensity_eq

/-- Disjoint subsets $A, B \in \mathcal{D}$ have union $A \cup B \in \mathcal{D}$. -/
theorem union_mem_asymptoticDensitySet_of_disjoint {A B : Set ℕ}
    (hA : A ∈ asymptoticDensitySet) (hB : B ∈ asymptoticDensitySet) (hdisj : Disjoint A B) :
    A ∪ B ∈ asymptoticDensitySet :=
  ⟨setAsymptoticDensity A + setAsymptoticDensity B,
    (hasAsymptoticDensity_setAsymptoticDensity_of_mem hA).union_disjoint hdisj
      (hasAsymptoticDensity_setAsymptoticDensity_of_mem hB)⟩

/-- Finite additivity of asymptotic density on disjoint sets $A, B \in \mathcal{D}$:
$\nu(A \cup B) = \nu(A) + \nu(B)$. -/
theorem setAsymptoticDensity_union_of_disjoint {A B : Set ℕ}
    (hA : A ∈ asymptoticDensitySet) (hB : B ∈ asymptoticDensitySet) (hdisj : Disjoint A B) :
    setAsymptoticDensity (A ∪ B) = setAsymptoticDensity A + setAsymptoticDensity B :=
  ((hasAsymptoticDensity_setAsymptoticDensity_of_mem hA).union_disjoint hdisj
    (hasAsymptoticDensity_setAsymptoticDensity_of_mem hB)).setAsymptoticDensity_eq

/-- Superadditivity of lower asymptotic density on disjoint subsets $A, B \subseteq \mathbb{N}$:
$\nu^-(A) + \nu^-(B) \le \nu^-(A \cup B)$. -/
theorem lowerAsymptoticDensity_union_ge_of_disjoint {A B : Set ℕ} (h : Disjoint A B) :
    lowerAsymptoticDensity A + lowerAsymptoticDensity B ≤ lowerAsymptoticDensity (A ∪ B) := by
  rw [lowerAsymptoticDensity_def, lowerAsymptoticDensity_def, lowerAsymptoticDensity_def,
    funext (natInitialDensity_union_disjoint h)]
  exact le_liminf_add (isBoundedUnder_ge_natInitialDensity A)
    (isBoundedUnder_le_natInitialDensity A) (isBoundedUnder_ge_natInitialDensity B)
    (isCoboundedUnder_ge_natInitialDensity B)

private lemma natInitialCount_union_le (A B : Set ℕ) (n : ℕ) :
    natInitialCount (A ∪ B) n ≤ natInitialCount A n + natInitialCount B n := by
  rw [natInitialCount_def, natInitialCount_def, natInitialCount_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hkA : k ∈ A <;> by_cases hkB : k ∈ B <;> simp [hkA, hkB]

private lemma natInitialDensity_union_le (A B : Set ℕ) (n : ℕ) :
    natInitialDensity (A ∪ B) n ≤ natInitialDensity A n + natInitialDensity B n := by
  rw [natInitialDensity_def, natInitialDensity_def, natInitialDensity_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  exact_mod_cast natInitialCount_union_le A B n

/-- Subadditivity of upper asymptotic density: for all $A, B \subseteq \mathbb{N}$,
$\nu^+(A \cup B) \le \nu^+(A) + \nu^+(B)$. -/
theorem upperNaturalDensity_union_le (A B : Set ℕ) :
    Dynamics.upperNaturalDensity (A ∪ B) ≤
      Dynamics.upperNaturalDensity A + Dynamics.upperNaturalDensity B := by
  rw [upperNaturalDensity_eq_limsup_natInitialDensity,
    upperNaturalDensity_eq_limsup_natInitialDensity,
    upperNaturalDensity_eq_limsup_natInitialDensity]
  calc Filter.limsup (natInitialDensity (A ∪ B)) Filter.atTop
      ≤ Filter.limsup (natInitialDensity A + natInitialDensity B) Filter.atTop :=
        Filter.limsup_le_limsup (Eventually.of_forall (natInitialDensity_union_le A B))
          (isCoboundedUnder_le_natInitialDensity (A ∪ B))
          (Filter.isBoundedUnder_le_add (isBoundedUnder_le_natInitialDensity A)
            (isBoundedUnder_le_natInitialDensity B))
    _ ≤ Filter.limsup (natInitialDensity A) Filter.atTop +
          Filter.limsup (natInitialDensity B) Filter.atTop :=
        limsup_add_le (isBoundedUnder_ge_natInitialDensity A)
          (isBoundedUnder_le_natInitialDensity A) (isCoboundedUnder_le_natInitialDensity B)
          (isBoundedUnder_le_natInitialDensity B)

private def pairedParitySet (L : Set ℕ) : Set ℕ :=
  {n : ℕ | (Even n ∧ n / 2 ∈ L) ∨ (Odd n ∧ n / 2 ∉ L)}

private lemma natInitialCount_pairedParitySet_two_mul (L : Set ℕ) (q : ℕ) :
    natInitialCount (pairedParitySet L) (2 * q) = q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hstep : 2 * (q + 1) = (2 * q + 1) + 1 := by omega
    rw [hstep, natInitialCount_def, Finset.sum_range_succ, Finset.sum_range_succ,
      ← natInitialCount_def, ih]
    have heven : Even (2 * q) := even_two_mul q
    have hnot_odd : ¬ Odd (2 * q) := Nat.not_odd_iff_even.mpr heven
    have hodd : Odd (2 * q + 1) := ⟨q, rfl⟩
    have hnot_even : ¬ Even (2 * q + 1) := Nat.not_even_iff_odd.mpr hodd
    have hdiv0 : (2 * q) / 2 = q := by omega
    have hdiv1 : (2 * q + 1) / 2 = q := by omega
    by_cases hq : q ∈ L
    · have hm0 : 2 * q ∈ pairedParitySet L := Or.inl ⟨heven, by rwa [hdiv0]⟩
      have hm1 : 2 * q + 1 ∉ pairedParitySet L := by
        simp [pairedParitySet, hnot_even, hodd, hdiv1, hq]
      simp [hm0, hm1]
    · have hm0 : 2 * q ∉ pairedParitySet L := by
        simp [pairedParitySet, heven, hnot_odd, hdiv0, hq]
      have hm1 : 2 * q + 1 ∈ pairedParitySet L := Or.inr ⟨hodd, by rwa [hdiv1]⟩
      simp [hm0, hm1]

private lemma hasAsymptoticDensity_pairedParitySet (L : Set ℕ) :
    HasAsymptoticDensity (pairedParitySet L) (1 / 2) := by
  rw [hasAsymptoticDensity_iff]
  have habs : Tendsto (fun n : ℕ ↦ |natInitialDensity (pairedParitySet L) n - 1 / 2|)
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
      tendsto_one_div_atTop_nhds_zero_nat
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlo : n / 2 ≤ natInitialCount (pairedParitySet L) n := by
      calc n / 2 = natInitialCount (pairedParitySet L) (2 * (n / 2)) :=
            (natInitialCount_pairedParitySet_two_mul L (n / 2)).symm
        _ ≤ natInitialCount (pairedParitySet L) n := by
            rw [natInitialCount_def, natInitialCount_def]
            exact Finset.sum_le_sum_of_subset
              (Finset.range_mono (by omega : 2 * (n / 2) ≤ n))
    have hhi : natInitialCount (pairedParitySet L) n ≤ n / 2 + 1 := by
      calc natInitialCount (pairedParitySet L) n
          ≤ natInitialCount (pairedParitySet L) (2 * (n / 2 + 1)) := by
            rw [natInitialCount_def, natInitialCount_def]
            exact Finset.sum_le_sum_of_subset
              (Finset.range_mono (by omega : n ≤ 2 * (n / 2 + 1)))
        _ = n / 2 + 1 := natInitialCount_pairedParitySet_two_mul L (n / 2 + 1)
    have h1 : (n : ℝ) - 1 ≤ 2 * (natInitialCount (pairedParitySet L) n : ℝ) := by
      have hnat : n ≤ 2 * natInitialCount (pairedParitySet L) n + 1 := by omega
      have hreal : (n : ℝ) ≤ 2 * (natInitialCount (pairedParitySet L) n : ℝ) + 1 := by
        exact_mod_cast hnat
      linarith
    have h2 : 2 * (natInitialCount (pairedParitySet L) n : ℝ) ≤ (n : ℝ) + 2 := by
      have hnat : 2 * natInitialCount (pairedParitySet L) n ≤ n + 2 := by omega
      exact_mod_cast hnat
    rw [natInitialDensity_def]
    have hrew : (natInitialCount (pairedParitySet L) n : ℝ) / (n : ℝ) - 1 / 2 =
        (2 * (natInitialCount (pairedParitySet L) n : ℝ) - (n : ℝ)) / (2 * (n : ℝ)) := by
      field_simp [hn_pos.ne']
    rw [hrew, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ)),
      div_le_div_iff₀ (by positivity) hn_pos]
    have habs_num : |2 * (natInitialCount (pairedParitySet L) n : ℝ) - (n : ℝ)| ≤ 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith
  rw [Metric.tendsto_nhds] at habs ⊢
  intro ε hε
  filter_upwards [habs ε hε] with n hn
  simpa [Real.dist_eq] using hn

private lemma pairedParitySet_symmDiff_odd (L : Set ℕ) :
    pairedParitySet L ∆ {n : ℕ | Odd n} = {n : ℕ | n / 2 ∈ L} := by
  ext n
  simp only [Set.mem_symmDiff, pairedParitySet, Set.mem_ofPred_eq]
  rcases Nat.even_or_odd n with hev | hodd
  · have hno : ¬ Odd n := Nat.not_odd_iff_even.mpr hev
    simp [hev, hno]
  · have hne : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
    simp [hodd, hne]

private lemma natInitialCount_div_two_mem_two_mul (L : Set ℕ) (m : ℕ) :
    natInitialCount {n : ℕ | n / 2 ∈ L} (2 * m) = 2 * natInitialCount L m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hstep, natInitialCount_def, Finset.sum_range_succ, Finset.sum_range_succ,
      ← natInitialCount_def, ih, natInitialCount_def L (m + 1), Finset.sum_range_succ,
      ← natInitialCount_def]
    have hdiv0 : (2 * m) / 2 = m := by omega
    have hdiv1 : (2 * m + 1) / 2 = m := by omega
    by_cases hm : m ∈ L
    · simp only [Set.indicator_of_mem, Pi.one_apply, Set.mem_ofPred_eq, hdiv0, hdiv1, hm]
      omega
    · simp only [Set.indicator_of_notMem, Set.mem_ofPred_eq, hdiv0, hdiv1, hm, not_false_eq_true]
      omega

/-- The collection $\mathcal{D}$ of subsets of $\mathbb{N}$ with asymptotic density is not closed
under symmetric difference: there exist $A, B \in \mathcal{D}$ (both of asymptotic density $1 / 2$)
such that $A \triangle B \notin \mathcal{D}$. -/
theorem exists_mem_asymptoticDensitySet_symmDiff_notMem :
    ∃ A ∈ asymptoticDensitySet, ∃ B ∈ asymptoticDensitySet, A ∆ B ∉ asymptoticDensitySet := by
  obtain ⟨L, hL, _⟩ := exists_not_exists_hasAsymptoticDensity
  refine ⟨pairedParitySet L, (hasAsymptoticDensity_pairedParitySet L).mem_asymptoticDensitySet,
    {n : ℕ | Odd n}, ?_, ?_⟩
  · have hodd_eq : {n : ℕ | Odd n} = {n : ℕ | Even n}ᶜ := by
      ext n
      simp [Nat.not_even_iff_odd]
    rw [hodd_eq]
    exact hasAsymptoticDensity_even.compl.mem_asymptoticDensitySet
  · rintro ⟨d, hd⟩
    rw [pairedParitySet_symmDiff_odd] at hd
    apply hL
    refine ⟨d, ?_⟩
    rw [hasAsymptoticDensity_iff] at hd ⊢
    have hmono : StrictMono (fun m : ℕ ↦ 2 * m) := fun a b (hab : a < b) ↦ by dsimp; omega
    have hsub := hd.comp hmono.tendsto_atTop
    refine hsub.congr fun m ↦ ?_
    dsimp only [Function.comp_apply]
    rw [natInitialDensity_def, natInitialDensity_def, natInitialCount_div_two_mem_two_mul,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, mul_div_mul_left _ _ two_ne_zero]

end AsymptoticDensitySet

/-! ### Part 2: The upper asymptotic density pseudometric space $(\mathcal{P}(\mathbb{N}), d)$ -/

/-- The power set $\mathcal{P}(\mathbb{N})$ equipped with the Boolean algebra of subsets of
$\mathbb{N}$ and the pseudometric $d(A, B) = \nu^+(A \triangle B)$ induced by upper asymptotic
natural density. -/
@[ext]
structure UpperDensitySpace : Type where
  /-- Construct an element of `UpperDensitySpace` from a subset of `ℕ`. -/
  ofSet ::
  /-- Underlying subset of `ℕ`. -/
  toSet : Set ℕ

namespace UpperDensitySpace

/-- `UpperDensitySpace.toSet` is injective. -/
lemma toSet_injective : Function.Injective toSet := fun _ _ ↦ UpperDensitySpace.ext

/-- `UpperDensitySpace.ofSet` is injective. -/
lemma ofSet_injective : Function.Injective ofSet := fun _ _ h ↦ congrArg toSet h

@[simp, grind =]
lemma toSet_inj {A B : UpperDensitySpace} : A.toSet = B.toSet ↔ A = B :=
  toSet_injective.eq_iff

/-- Equality criterion for `UpperDensitySpace.ofSet`. -/
@[grind =]
lemma ofSet_inj {s t : Set ℕ} : ofSet s = ofSet t ↔ s = t :=
  ofSet_injective.eq_iff

@[simp, grind =]
lemma ofSet_toSet (A : UpperDensitySpace) : ofSet A.toSet = A := rfl

/-- Boolean algebra structure on `UpperDensitySpace` inherited from `Set ℕ`. -/
instance instBooleanAlgebra : BooleanAlgebra UpperDensitySpace where
  le A B := A.toSet ⊆ B.toSet
  lt A B := A.toSet ⊂ B.toSet
  sup A B := ofSet (A.toSet ∪ B.toSet)
  inf A B := ofSet (A.toSet ∩ B.toSet)
  top := ofSet Set.univ
  bot := ofSet ∅
  compl A := ofSet A.toSetᶜ
  sdiff A B := ofSet (A.toSet \ B.toSet)
  himp A B := ofSet (A.toSet ⇨ B.toSet)
  le_refl _ := Subset.rfl
  le_trans _ _ _ := Subset.trans
  le_antisymm _ _ h₁ h₂ := UpperDensitySpace.ext (Subset.antisymm h₁ h₂)
  lt_iff_le_not_ge _ _ := ssubset_iff_subset_not_subset
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  le_sup_inf _ _ _ := (Set.union_inter_distrib_left _ _ _).ge
  le_top _ := Set.subset_univ _
  bot_le _ := Set.empty_subset _
  inf_compl_le_bot A := (Set.inter_compl_self A.toSet).le
  top_le_sup_compl A := (Set.union_compl_self A.toSet).ge
  sdiff_eq _ _ := rfl
  himp_eq A B := UpperDensitySpace.ext (himp_eq (x := A.toSet) (y := B.toSet))

/-- `UpperDensitySpace` has distinct bottom and top elements. -/
instance instNontrivial : Nontrivial UpperDensitySpace :=
  ⟨⟨⊥, ⊤, fun h ↦ Set.empty_ne_univ (congrArg toSet h)⟩⟩

/-- Canonical order isomorphism between `Set ℕ` and `UpperDensitySpace`. -/
def orderIsoSet : Set ℕ ≃o UpperDensitySpace where
  toFun := ofSet
  invFun := toSet
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =]
lemma orderIsoSet_apply (s : Set ℕ) : orderIsoSet s = ofSet s := rfl

@[simp, grind =]
lemma orderIsoSet_symm_apply (A : UpperDensitySpace) : orderIsoSet.symm A = A.toSet := rfl

@[simp, grind =]
lemma toSet_bot : (⊥ : UpperDensitySpace).toSet = ∅ := rfl

@[simp, grind =]
lemma ofSet_empty : ofSet ∅ = ⊥ := rfl

@[simp, grind =]
lemma toSet_top : (⊤ : UpperDensitySpace).toSet = Set.univ := rfl

@[simp, grind =]
lemma ofSet_univ : ofSet Set.univ = ⊤ := rfl

@[simp, grind =]
lemma toSet_sup (A B : UpperDensitySpace) : (A ⊔ B).toSet = A.toSet ∪ B.toSet := rfl

@[simp, grind =]
lemma ofSet_union (s t : Set ℕ) : ofSet (s ∪ t) = ofSet s ⊔ ofSet t := rfl

@[simp, grind =]
lemma toSet_inf (A B : UpperDensitySpace) : (A ⊓ B).toSet = A.toSet ∩ B.toSet := rfl

@[simp, grind =]
lemma ofSet_inter (s t : Set ℕ) : ofSet (s ∩ t) = ofSet s ⊓ ofSet t := rfl

@[simp, grind =]
lemma toSet_compl (A : UpperDensitySpace) : Aᶜ.toSet = A.toSetᶜ := rfl

@[simp, grind =]
lemma ofSet_compl (s : Set ℕ) : ofSet sᶜ = (ofSet s)ᶜ := rfl

@[simp, grind =]
lemma toSet_sdiff (A B : UpperDensitySpace) : (A \ B).toSet = A.toSet \ B.toSet := rfl

@[simp, grind =]
lemma ofSet_diff (s t : Set ℕ) : ofSet (s \ t) = ofSet s \ ofSet t := rfl

@[simp, grind =]
lemma toSet_symmDiff (A B : UpperDensitySpace) : (A ∆ B).toSet = A.toSet ∆ B.toSet := rfl

@[simp, grind =]
lemma ofSet_symmDiff (s t : Set ℕ) : ofSet (s ∆ t) = ofSet s ∆ ofSet t := rfl

/-- Order relation on `UpperDensitySpace` as set inclusion. -/
lemma le_def {A B : UpperDensitySpace} : A ≤ B ↔ A.toSet ⊆ B.toSet := Iff.rfl

/-- Strict order relation on `UpperDensitySpace` as strict set inclusion. -/
lemma lt_def {A B : UpperDensitySpace} : A < B ↔ A.toSet ⊂ B.toSet := Iff.rfl

@[simp, grind =]
lemma ofSet_le_ofSet {s t : Set ℕ} : ofSet s ≤ ofSet t ↔ s ⊆ t := Iff.rfl

@[simp, grind =]
lemma ofSet_lt_ofSet {s t : Set ℕ} : ofSet s < ofSet t ↔ s ⊂ t := Iff.rfl

@[simp, grind =]
lemma toSet_subset_toSet {A B : UpperDensitySpace} : A.toSet ⊆ B.toSet ↔ A ≤ B := Iff.rfl

@[simp, grind =]
lemma toSet_ssubset_toSet {A B : UpperDensitySpace} : A.toSet ⊂ B.toSet ↔ A < B := Iff.rfl

@[simp, grind =]
lemma disjoint_toSet {A B : UpperDensitySpace} : Disjoint A.toSet B.toSet ↔ Disjoint A B := by
  rw [disjoint_iff, disjoint_iff, ← toSet_inj, toSet_inf, toSet_bot]
  rfl

@[simp, grind =]
lemma disjoint_ofSet {s t : Set ℕ} : Disjoint (ofSet s) (ofSet t) ↔ Disjoint s t := by
  rw [disjoint_iff, disjoint_iff, ← toSet_inj, toSet_inf, toSet_bot]
  rfl

@[simp, grind =]
lemma toSet_finsetSup {ι : Type*} (s : Finset ι) (f : ι → UpperDensitySpace) :
    (s.sup f).toSet = ⋃ i ∈ s, (f i).toSet := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sup_insert, ih]

@[simp, grind =]
lemma toSet_finsetInf {ι : Type*} (s : Finset ι) (f : ι → UpperDensitySpace) :
    (s.inf f).toSet = ⋂ i ∈ s, (f i).toSet := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.inf_insert, ih]

/-- Triangle inequality for upper natural density of symmetric differences:
$\nu^+(A \triangle C) \le \nu^+(A \triangle B) + \nu^+(B \triangle C)$. -/
theorem _root_.ProbabilityTheory.upperNaturalDensity_symmDiff_triangle (A B C : Set ℕ) :
    Dynamics.upperNaturalDensity (A ∆ C) ≤
      Dynamics.upperNaturalDensity (A ∆ B) + Dynamics.upperNaturalDensity (B ∆ C) := by
  have hsub : A ∆ C ⊆ (A ∆ B) ∪ (B ∆ C) := by
    intro x hx
    simp only [Set.mem_symmDiff, Set.mem_union] at hx ⊢
    tauto
  exact (Dynamics.upperNaturalDensity_mono hsub).trans (upperNaturalDensity_union_le _ _)

/-- Pseudometric space structure on `UpperDensitySpace` given by
$d(A, B) = \nu^+(A \triangle B)$. -/
noncomputable instance instPseudoMetricSpace : PseudoMetricSpace UpperDensitySpace where
  dist A B := Dynamics.upperNaturalDensity (A.toSet ∆ B.toSet)
  dist_self A := by simp
  dist_comm A B := by rw [symmDiff_comm]
  dist_triangle A B C := upperNaturalDensity_symmDiff_triangle A.toSet B.toSet C.toSet
  edist A B := ENNReal.ofReal (Dynamics.upperNaturalDensity (A.toSet ∆ B.toSet))
  edist_dist _ _ := rfl

/-- Unfolding formula for the pseudometric distance on `UpperDensitySpace`. -/
lemma dist_def (A B : UpperDensitySpace) :
    dist A B = Dynamics.upperNaturalDensity (A.toSet ∆ B.toSet) := rfl

@[simp, grind =]
lemma dist_ofSet (s t : Set ℕ) :
    dist (ofSet s) (ofSet t) = Dynamics.upperNaturalDensity (s ∆ t) := rfl

/-- Distance on `UpperDensitySpace` equals the upper natural density of the symmetric difference of
underlying sets. -/
lemma dist_eq_upperNaturalDensity_symmDiff (A B : UpperDensitySpace) :
    dist A B = Dynamics.upperNaturalDensity (A.toSet ∆ B.toSet) := rfl

/-- Every distance in `UpperDensitySpace` is at most $1$. -/
theorem dist_le_one (A B : UpperDensitySpace) : dist A B ≤ 1 :=
  Dynamics.upperNaturalDensity_le_one (A.toSet ∆ B.toSet)

/-- Subsets with finite symmetric difference lie at pseudometric distance $0$. -/
theorem dist_eq_zero_of_symmDiff_finite {A B : UpperDensitySpace}
    (h : (A.toSet ∆ B.toSet).Finite) : dist A B = 0 :=
  Dynamics.upperNaturalDensity_eq_zero_of_finite h

/-- The subset $\mathcal{D} \subseteq \mathcal{P}(\mathbb{N})$ inside `UpperDensitySpace`
consisting of elements whose underlying subset of $\mathbb{N}$ admits an asymptotic density. -/
def asymptoticDensitySet : Set UpperDensitySpace :=
  {A : UpperDensitySpace | A.toSet ∈ ProbabilityTheory.asymptoticDensitySet}

/-- Unfolding formula for `UpperDensitySpace.asymptoticDensitySet`. -/
lemma asymptoticDensitySet_def :
    UpperDensitySpace.asymptoticDensitySet =
      {A : UpperDensitySpace | A.toSet ∈ ProbabilityTheory.asymptoticDensitySet} := rfl

@[simp, grind =]
lemma mem_asymptoticDensitySet_iff {A : UpperDensitySpace} :
    A ∈ UpperDensitySpace.asymptoticDensitySet ↔
      A.toSet ∈ ProbabilityTheory.asymptoticDensitySet := Iff.rfl

/-- Membership of `ofSet s` in `UpperDensitySpace.asymptoticDensitySet`. -/
@[grind =]
lemma ofSet_mem_asymptoticDensitySet_iff {s : Set ℕ} :
    ofSet s ∈ UpperDensitySpace.asymptoticDensitySet ↔
      s ∈ ProbabilityTheory.asymptoticDensitySet := Iff.rfl

/-- An element $A$ of `UpperDensitySpace` belongs to $\mathcal{D}$ if and only if
$\nu^-(A) = \nu^+(A)$. -/
theorem mem_asymptoticDensitySet_iff_lower_eq_upper {A : UpperDensitySpace} :
    A ∈ UpperDensitySpace.asymptoticDensitySet ↔
      lowerAsymptoticDensity A.toSet = Dynamics.upperNaturalDensity A.toSet :=
  ProbabilityTheory.mem_asymptoticDensitySet_iff_lower_eq_upper

/-- The bottom element $\emptyset$ belongs to `UpperDensitySpace.asymptoticDensitySet`. -/
theorem bot_mem_asymptoticDensitySet : (⊥ : UpperDensitySpace) ∈ asymptoticDensitySet :=
  ProbabilityTheory.empty_mem_asymptoticDensitySet

/-- The top element $\mathbb{N}$ belongs to `UpperDensitySpace.asymptoticDensitySet`. -/
theorem top_mem_asymptoticDensitySet : (⊤ : UpperDensitySpace) ∈ asymptoticDensitySet :=
  ProbabilityTheory.univ_mem_asymptoticDensitySet

/-- An element $A$ of `UpperDensitySpace` belongs to $\mathcal{D}$ if and only if $A^c \in
\mathcal{D}$. -/
theorem compl_mem_asymptoticDensitySet_iff {A : UpperDensitySpace} :
    Aᶜ ∈ asymptoticDensitySet ↔ A ∈ asymptoticDensitySet :=
  ProbabilityTheory.compl_mem_asymptoticDensitySet_iff

end UpperDensitySpace

/-! ### Part 3: Lipschitz continuity, closedness of $\mathcal{D}$, and completeness -/

section ContinuityAndCompleteness

/-- Upper asymptotic density satisfies $|\nu^+(A) - \nu^+(B)| \le \nu^+(A \triangle B)$ for all
$A, B \subseteq \mathbb{N}$. -/
theorem abs_upperNaturalDensity_sub_le (A B : Set ℕ) :
    |Dynamics.upperNaturalDensity A - Dynamics.upperNaturalDensity B| ≤
      Dynamics.upperNaturalDensity (A ∆ B) := by
  have hsub_le : ∀ X Y : Set ℕ,
      Dynamics.upperNaturalDensity X - Dynamics.upperNaturalDensity Y ≤
        Dynamics.upperNaturalDensity (X ∆ Y) := fun X Y ↦ by
    have hinc : X ⊆ Y ∪ (X ∆ Y) := fun n hn ↦ by
      by_cases hnY : n ∈ Y
      · exact Or.inl hnY
      · exact Or.inr (Or.inl ⟨hn, hnY⟩)
    linarith [Dynamics.upperNaturalDensity_mono hinc, upperNaturalDensity_union_le Y (X ∆ Y)]
  exact abs_sub_le_iff.mpr ⟨hsub_le A B, symmDiff_comm B A ▸ hsub_le B A⟩

/-- Lower asymptotic density satisfies $|\nu^-(A) - \nu^-(B)| \le \nu^+(A \triangle B)$ for all
$A, B \subseteq \mathbb{N}$. -/
theorem abs_lowerAsymptoticDensity_sub_le (A B : Set ℕ) :
    |lowerAsymptoticDensity A - lowerAsymptoticDensity B| ≤
      Dynamics.upperNaturalDensity (A ∆ B) := by
  have hA : lowerAsymptoticDensity A = 1 - Dynamics.upperNaturalDensity Aᶜ := by
    simpa only [compl_compl] using lowerAsymptoticDensity_compl_eq_one_sub_upperNaturalDensity Aᶜ
  have hB : lowerAsymptoticDensity B = 1 - Dynamics.upperNaturalDensity Bᶜ := by
    simpa only [compl_compl] using lowerAsymptoticDensity_compl_eq_one_sub_upperNaturalDensity Bᶜ
  have hsymm : Bᶜ ∆ Aᶜ = A ∆ B := by
    ext x
    simp only [Set.mem_symmDiff, Set.mem_compl_iff]
    tauto
  calc |lowerAsymptoticDensity A - lowerAsymptoticDensity B|
      = |Dynamics.upperNaturalDensity Bᶜ - Dynamics.upperNaturalDensity Aᶜ| := by
        rw [hA, hB]
        ring_nf
    _ ≤ Dynamics.upperNaturalDensity (Bᶜ ∆ Aᶜ) := abs_upperNaturalDensity_sub_le Bᶜ Aᶜ
    _ = Dynamics.upperNaturalDensity (A ∆ B) := by rw [hsymm]

namespace UpperDensitySpace

/-- Upper asymptotic density $A \mapsto \nu^+(A)$ is $1$-Lipschitz on `UpperDensitySpace`. -/
theorem lipschitzWith_upperNaturalDensity :
    LipschitzWith 1 (fun A : UpperDensitySpace ↦ Dynamics.upperNaturalDensity A.toSet) := by
  refine LipschitzWith.of_dist_le_mul fun A B ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_def]
  exact abs_upperNaturalDensity_sub_le A.toSet B.toSet

/-- Upper asymptotic density $A \mapsto \nu^+(A)$ is uniformly continuous on
`UpperDensitySpace`. -/
theorem uniformContinuous_upperNaturalDensity :
    UniformContinuous (fun A : UpperDensitySpace ↦ Dynamics.upperNaturalDensity A.toSet) :=
  lipschitzWith_upperNaturalDensity.uniformContinuous

/-- Upper asymptotic density $A \mapsto \nu^+(A)$ is continuous on `UpperDensitySpace`. -/
theorem continuous_upperNaturalDensity :
    Continuous (fun A : UpperDensitySpace ↦ Dynamics.upperNaturalDensity A.toSet) :=
  lipschitzWith_upperNaturalDensity.continuous

/-- Lower asymptotic density $A \mapsto \nu^-(A)$ is $1$-Lipschitz on `UpperDensitySpace`. -/
theorem lipschitzWith_lowerAsymptoticDensity :
    LipschitzWith 1 (fun A : UpperDensitySpace ↦ lowerAsymptoticDensity A.toSet) := by
  refine LipschitzWith.of_dist_le_mul fun A B ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_def]
  exact abs_lowerAsymptoticDensity_sub_le A.toSet B.toSet

/-- Lower asymptotic density $A \mapsto \nu^-(A)$ is uniformly continuous on
`UpperDensitySpace`. -/
theorem uniformContinuous_lowerAsymptoticDensity :
    UniformContinuous (fun A : UpperDensitySpace ↦ lowerAsymptoticDensity A.toSet) :=
  lipschitzWith_lowerAsymptoticDensity.uniformContinuous

/-- Lower asymptotic density $A \mapsto \nu^-(A)$ is continuous on `UpperDensitySpace`. -/
theorem continuous_lowerAsymptoticDensity :
    Continuous (fun A : UpperDensitySpace ↦ lowerAsymptoticDensity A.toSet) :=
  lipschitzWith_lowerAsymptoticDensity.continuous

/-- The subset $\mathcal{D}$ of subsets admitting an asymptotic density is closed in
`UpperDensitySpace`. -/
theorem isClosed_asymptoticDensitySet : IsClosed UpperDensitySpace.asymptoticDensitySet := by
  have heq : UpperDensitySpace.asymptoticDensitySet =
      {A : UpperDensitySpace |
        lowerAsymptoticDensity A.toSet = Dynamics.upperNaturalDensity A.toSet} := by
    ext A
    exact mem_asymptoticDensitySet_iff_lower_eq_upper
  rw [heq]
  exact isClosed_eq continuous_lowerAsymptoticDensity continuous_upperNaturalDensity

private lemma eventually_natInitialDensity_lt_upper_add (X : Set ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, natInitialDensity X m < Dynamics.upperNaturalDensity X + ε := by
  have hlt : Filter.limsup (natInitialDensity X) atTop < Dynamics.upperNaturalDensity X + ε := by
    rw [← upperNaturalDensity_eq_limsup_natInitialDensity]
    linarith
  exact Filter.eventually_lt_of_limsup_lt hlt (isBoundedUnder_le_natInitialDensity X)

private lemma exists_diagonal_cutoffs (B : ℕ → UpperDensitySpace) {b : ℕ → ℝ}
    (hb_pos : ∀ k : ℕ, 0 < b k) :
    ∃ n : ℕ → ℕ, 0 < n 0 ∧ StrictMono n ∧
      (∀ k : ℕ, ∀ j ≤ k, ∀ m ≥ n k,
        natInitialDensity ((B j).toSet ∆ (B (k + 1)).toSet) m <
          dist (B j) (B (k + 1)) + b k) ∧
      (∀ k : ℕ, (n k : ℝ) / (n (k + 1) : ℝ) < b (k + 1)) := by
  classical
  have hbase : ∃ M : ℕ, 0 < M ∧ ∀ m ≥ M,
      natInitialDensity ((B 0).toSet ∆ (B 1).toSet) m < dist (B 0) (B 1) + b 0 := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (eventually_natInitialDensity_lt_upper_add ((B 0).toSet ∆ (B 1).toSet) (hb_pos 0))
    exact ⟨max N 1, by omega, fun m hm ↦ hN m (le_trans (le_max_left N 1) hm)⟩
  have hstep : ∀ (k prev : ℕ), ∃ M : ℕ, prev < M ∧
      (∀ j ≤ k + 1, ∀ m ≥ M,
        natInitialDensity ((B j).toSet ∆ (B (k + 2)).toSet) m <
          dist (B j) (B (k + 2)) + b (k + 1)) ∧
      ((prev : ℝ) / (M : ℝ) < b (k + 1)) := fun k prev ↦ by
    have hev_dens : ∀ j ∈ Finset.range (k + 2), ∀ᶠ m : ℕ in atTop,
        natInitialDensity ((B j).toSet ∆ (B (k + 2)).toSet) m <
          dist (B j) (B (k + 2)) + b (k + 1) := fun j _ ↦
      eventually_natInitialDensity_lt_upper_add
        ((B j).toSet ∆ (B (k + 2)).toSet) (hb_pos (k + 1))
    have hev_all : ∀ᶠ M : ℕ in atTop, ∀ j ≤ k + 1, ∀ m ≥ M,
        natInitialDensity ((B j).toSet ∆ (B (k + 2)).toSet) m <
          dist (B j) (B (k + 2)) + b (k + 1) := by
      have hfin : ∀ j ∈ Finset.range (k + 2), ∃ N : ℕ, ∀ m ≥ N,
          natInitialDensity ((B j).toSet ∆ (B (k + 2)).toSet) m <
            dist (B j) (B (k + 2)) + b (k + 1) :=
        fun j hj ↦ eventually_atTop.mp (hev_dens j hj)
      choose N hN using hfin
      refine eventually_atTop.mpr ⟨(Finset.range (k + 2)).sup' ⟨0, by simp⟩ fun j ↦
        if hj : j ∈ Finset.range (k + 2) then N j hj else 0, fun M hM j hj m hm ↦ ?_⟩
      have hj_mem : j ∈ Finset.range (k + 2) := Finset.mem_range.mpr (by omega)
      have hle_sup : N j hj_mem ≤ M := by
        have h1 := Finset.le_sup' (f := fun j ↦
          if hj : j ∈ Finset.range (k + 2) then N j hj else 0) hj_mem
        simpa [hj_mem] using h1.trans hM
      exact hN j hj_mem m (hle_sup.trans hm)
    have hev_ratio : ∀ᶠ M : ℕ in atTop, (prev : ℝ) / (M : ℝ) < b (k + 1) :=
      (tendsto_const_div_atTop_nhds_zero_nat (prev : ℝ)).eventually (gt_mem_nhds (hb_pos (k + 1)))
    exact ((eventually_gt_atTop prev).and (hev_all.and hev_ratio)).exists
  let n : ℕ → ℕ := Nat.rec hbase.choose fun k prev ↦ (hstep k prev).choose
  have hn_zero : n 0 = hbase.choose := rfl
  have hn_succ : ∀ k : ℕ, n (k + 1) = (hstep k (n k)).choose := fun _ ↦ rfl
  have hlt : ∀ k : ℕ, n k < n (k + 1) := fun k ↦ by
    rw [hn_succ]
    exact (hstep k (n k)).choose_spec.1
  refine ⟨n, hn_zero ▸ hbase.choose_spec.1, strictMono_nat_of_lt_succ hlt, ?_, fun k ↦ ?_⟩
  · intro k
    cases k with
    | zero =>
      intro j hj m hm
      obtain rfl : j = 0 := Nat.le_zero.mp hj
      exact hbase.choose_spec.2 m (hn_zero ▸ hm)
    | succ k =>
      intro j hj m hm
      rw [hn_succ] at hm
      exact (hstep k (n k)).choose_spec.2.1 j hj m hm
  · rw [hn_succ]
    exact (hstep k (n k)).choose_spec.2.2

private def diagonalLimitSet (B : ℕ → UpperDensitySpace) (n : ℕ → ℕ) : Set ℕ :=
  ((B 0).toSet ∩ Set.Iio (n 0)) ∪ ⋃ k : ℕ, ((B (k + 1)).toSet ∩ Set.Ico (n k) (n (k + 1)))

private lemma mem_diagonalLimitSet_iff_of_lt_zero (B : ℕ → UpperDensitySpace) {n : ℕ → ℕ}
    (hn_mono : StrictMono n) {x : ℕ} (hx : x < n 0) :
    x ∈ diagonalLimitSet B n ↔ x ∈ (B 0).toSet := by
  simp only [diagonalLimitSet, Set.mem_union, Set.mem_inter_iff, Set.mem_Iio, Set.mem_iUnion,
    Set.mem_Ico]
  refine ⟨fun h ↦ h.elim And.left fun ⟨k, _, hnk, _⟩ ↦
    absurd (lt_of_lt_of_le hx (hn_mono.monotone (Nat.zero_le k))) (not_lt_of_ge hnk),
    fun hxB ↦ Or.inl ⟨hxB, hx⟩⟩

private lemma mem_diagonalLimitSet_iff_of_mem_Ico (B : ℕ → UpperDensitySpace) {n : ℕ → ℕ}
    (hn_mono : StrictMono n) {k x : ℕ} (hx : x ∈ Set.Ico (n k) (n (k + 1))) :
    x ∈ diagonalLimitSet B n ↔ x ∈ (B (k + 1)).toSet := by
  obtain ⟨hx1, hx2⟩ := hx
  simp only [diagonalLimitSet, Set.mem_union, Set.mem_inter_iff, Set.mem_Iio, Set.mem_iUnion,
    Set.mem_Ico]
  refine ⟨fun h ↦ ?_, fun hxB ↦ Or.inr ⟨k, hxB, hx1, hx2⟩⟩
  rcases h with ⟨_, hx0⟩ | ⟨l, hxl, hnl1, hnl2⟩
  · exact absurd (lt_of_lt_of_le hx0 (hn_mono.monotone (Nat.zero_le k))) (not_lt_of_ge hx1)
  · rcases lt_trichotomy l k with hlt | rfl | hgt
    · have hle : n (l + 1) ≤ n k := hn_mono.monotone (Nat.succ_le_of_lt hlt)
      omega
    · exact hxl
    · have hle : n (k + 1) ≤ n l := hn_mono.monotone (Nat.succ_le_of_lt hgt)
      omega

private lemma natInitialCount_symmDiff_diagonalLimitSet_zero (B : ℕ → UpperDensitySpace)
    {n : ℕ → ℕ} (hn_mono : StrictMono n) :
    natInitialCount ((B 0).toSet ∆ diagonalLimitSet B n) (n 0) = 0 := by
  rw [natInitialCount_def]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hlt : x < n 0 := Finset.mem_range.mp hx
  have hnot : x ∉ (B 0).toSet ∆ diagonalLimitSet B n := by
    simp [Set.mem_symmDiff, mem_diagonalLimitSet_iff_of_lt_zero B hn_mono hlt]
  simp [hnot]

private lemma natInitialCount_add_sum_Ico (Z : Set ℕ) {a m : ℕ} (ham : a ≤ m) :
    natInitialCount Z m = natInitialCount Z a + ∑ x ∈ Finset.Ico a m, Z.indicator 1 x := by
  have hunion : Finset.range m = Finset.range a ∪ Finset.Ico a m := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range a) (Finset.Ico a m) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
    omega
  rw [natInitialCount_def, hunion, Finset.sum_union hdisj, ← natInitialCount_def]

private lemma natInitialDensity_symmDiff_diagonalLimitSet_eq (B : ℕ → UpperDensitySpace)
    {n : ℕ → ℕ} (hn0_pos : 0 < n 0) (hn_mono : StrictMono n) (Y : Set ℕ) {k m : ℕ}
    (hkm : n k ≤ m) (hmk : m ≤ n (k + 1)) :
    natInitialDensity (Y ∆ diagonalLimitSet B n) m =
      ((n k : ℝ) / (m : ℝ)) *
        (natInitialDensity (Y ∆ diagonalLimitSet B n) (n k) -
          natInitialDensity (Y ∆ (B (k + 1)).toSet) (n k)) +
        natInitialDensity (Y ∆ (B (k + 1)).toSet) m := by
  have hnk_pos : 0 < n k := lt_of_lt_of_le hn0_pos (hn_mono.monotone (Nat.zero_le k))
  have hm_pos : 0 < m := lt_of_lt_of_le hnk_pos hkm
  have hnk_ne : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnk_pos.ne'
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hIco : ∑ x ∈ Finset.Ico (n k) m, (Y ∆ diagonalLimitSet B n).indicator (1 : ℕ → ℕ) x =
      ∑ x ∈ Finset.Ico (n k) m, (Y ∆ (B (k + 1)).toSet).indicator 1 x := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mem_Ico] at hx
    have hx_mem : x ∈ Set.Ico (n k) (n (k + 1)) := ⟨hx.1, lt_of_lt_of_le hx.2 hmk⟩
    have heqv : (x ∈ Y ∆ diagonalLimitSet B n) ↔ (x ∈ Y ∆ (B (k + 1)).toSet) := by
      simp [Set.mem_symmDiff, mem_diagonalLimitSet_iff_of_mem_Ico B hn_mono hx_mem]
    by_cases h1 : x ∈ Y ∆ diagonalLimitSet B n
    · simp [h1, heqv.mp h1]
    · simp [h1, mt heqv.mpr h1]
  have hc_nat :
      natInitialCount (Y ∆ diagonalLimitSet B n) m +
        natInitialCount (Y ∆ (B (k + 1)).toSet) (n k) =
      natInitialCount (Y ∆ diagonalLimitSet B n) (n k) +
        natInitialCount (Y ∆ (B (k + 1)).toSet) m := by
    have h1 := natInitialCount_add_sum_Ico (Y ∆ diagonalLimitSet B n) hkm
    have h2 := natInitialCount_add_sum_Ico (Y ∆ (B (k + 1)).toSet) hkm
    omega
  have hc_real :
      (natInitialCount (Y ∆ diagonalLimitSet B n) m : ℝ) +
        (natInitialCount (Y ∆ (B (k + 1)).toSet) (n k) : ℝ) =
      (natInitialCount (Y ∆ diagonalLimitSet B n) (n k) : ℝ) +
        (natInitialCount (Y ∆ (B (k + 1)).toSet) m : ℝ) := by
    exact_mod_cast hc_nat
  rw [natInitialDensity_def, natInitialDensity_def, natInitialDensity_def, natInitialDensity_def]
  field_simp [hnk_ne, hm_ne]
  linarith

private lemma abs_natInitialDensity_diagonalLimitSet_sub_lt (B : ℕ → UpperDensitySpace)
    {b : ℕ → ℝ} (hb_pos : ∀ k : ℕ, 0 < b k) {n : ℕ → ℕ} (hn0_pos : 0 < n 0)
    (hn_mono : StrictMono n) (hn_ratio : ∀ k : ℕ, (n k : ℝ) / (n (k + 1) : ℝ) < b (k + 1))
    {k j : ℕ} (hjk : j ≤ k) :
    |natInitialDensity ((B j).toSet ∆ diagonalLimitSet B n) (n k) -
      natInitialDensity ((B j).toSet ∆ (B k).toSet) (n k)| < b k := by
  cases k with
  | zero =>
    obtain rfl : j = 0 := Nat.le_zero.mp hjk
    rw [natInitialDensity_def, natInitialCount_symmDiff_diagonalLimitSet_zero B hn_mono,
      symmDiff_self, Set.bot_eq_empty, natInitialDensity_empty]
    simp [hb_pos 0]
  | succ k =>
    have heq := natInitialDensity_symmDiff_diagonalLimitSet_eq B hn0_pos hn_mono (B j).toSet
      (hn_mono (Nat.lt_succ_self k)).le le_rfl
    have hsub :
        natInitialDensity ((B j).toSet ∆ diagonalLimitSet B n) (n (k + 1)) -
          natInitialDensity ((B j).toSet ∆ (B (k + 1)).toSet) (n (k + 1)) =
        ((n k : ℝ) / (n (k + 1) : ℝ)) *
          (natInitialDensity ((B j).toSet ∆ diagonalLimitSet B n) (n k) -
            natInitialDensity ((B j).toSet ∆ (B (k + 1)).toSet) (n k)) := by
      linarith
    have hnk_pos : 0 < n k := lt_of_lt_of_le hn0_pos (hn_mono.monotone (Nat.zero_le k))
    have hnk1_pos : 0 < n (k + 1) := lt_trans hnk_pos (hn_mono (Nat.lt_succ_self k))
    have hratio_pos : 0 < (n k : ℝ) / (n (k + 1) : ℝ) :=
      div_pos (Nat.cast_pos.mpr hnk_pos) (Nat.cast_pos.mpr hnk1_pos)
    have hdiff_le_one :
        |natInitialDensity ((B j).toSet ∆ diagonalLimitSet B n) (n k) -
          natInitialDensity ((B j).toSet ∆ (B (k + 1)).toSet) (n k)| ≤ 1 := by
      have h1 := natInitialDensity_nonneg ((B j).toSet ∆ diagonalLimitSet B n) (n k)
      have h2 := natInitialDensity_le_one ((B j).toSet ∆ diagonalLimitSet B n) (n k)
      have h3 := natInitialDensity_nonneg ((B j).toSet ∆ (B (k + 1)).toSet) (n k)
      have h4 := natInitialDensity_le_one ((B j).toSet ∆ (B (k + 1)).toSet) (n k)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [hsub, abs_mul, abs_of_pos hratio_pos]
    calc ((n k : ℝ) / (n (k + 1) : ℝ)) *
          |natInitialDensity ((B j).toSet ∆ diagonalLimitSet B n) (n k) -
            natInitialDensity ((B j).toSet ∆ (B (k + 1)).toSet) (n k)|
        ≤ ((n k : ℝ) / (n (k + 1) : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hdiff_le_one hratio_pos.le
      _ = (n k : ℝ) / (n (k + 1) : ℝ) := mul_one _
      _ < b (k + 1) := hn_ratio k

private lemma natInitialDensity_symmDiff_triangle (U V W : Set ℕ) (r : ℕ) :
    natInitialDensity (U ∆ W) r ≤ natInitialDensity (U ∆ V) r + natInitialDensity (V ∆ W) r := by
  have hsub : U ∆ W ⊆ (U ∆ V) ∪ (V ∆ W) := by
    intro x hx
    simp only [Set.mem_symmDiff, Set.mem_union] at hx ⊢
    tauto
  exact (natInitialDensity_mono_set hsub r).trans (natInitialDensity_union_le _ _ r)

private lemma natInitialDensity_diagonalLimitSet_le (B : ℕ → UpperDensitySpace) {b : ℕ → ℝ}
    (hb_pos : ∀ k : ℕ, 0 < b k)
    (hB : ∀ N i j : ℕ, N ≤ i → N ≤ j → dist (B i) (B j) < b N)
    {n : ℕ → ℕ} (hn0_pos : 0 < n 0) (hn_mono : StrictMono n)
    (hn_dens : ∀ k : ℕ, ∀ j ≤ k, ∀ m ≥ n k,
      natInitialDensity ((B j).toSet ∆ (B (k + 1)).toSet) m <
        dist (B j) (B (k + 1)) + b k)
    (hn_ratio : ∀ k : ℕ, (n k : ℝ) / (n (k + 1) : ℝ) < b (k + 1))
    {k j m : ℕ} (hjk : j ≤ k) (hkm : n k ≤ m) (hmk : m ≤ n (k + 1)) :
    natInitialDensity ((B j).toSet ∆ diagonalLimitSet B n) m ≤ b j + 4 * b k := by
  have heq := natInitialDensity_symmDiff_diagonalLimitSet_eq B hn0_pos hn_mono (B j).toSet hkm hmk
  have hnk_pos : 0 < n k := lt_of_lt_of_le hn0_pos (hn_mono.monotone (Nat.zero_le k))
  have hm_pos : 0 < m := lt_of_lt_of_le hnk_pos hkm
  have hratio_nonneg : 0 ≤ (n k : ℝ) / (m : ℝ) := by positivity
  have hratio_le_one : (n k : ℝ) / (m : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr hm_pos)).mpr (Nat.cast_le.mpr hkm)
  have h21 :
      natInitialDensity ((B j).toSet ∆ diagonalLimitSet B n) (n k) -
        natInitialDensity ((B j).toSet ∆ (B k).toSet) (n k) < b k :=
    (abs_lt.mp (abs_natInitialDensity_diagonalLimitSet_sub_lt B hb_pos hn0_pos hn_mono
      hn_ratio hjk)).2
  have htri := natInitialDensity_symmDiff_triangle
    (B j).toSet ((B (k + 1)).toSet) (B k).toSet (n k)
  rw [symmDiff_comm ((B (k + 1)).toSet) (B k).toSet] at htri
  have hstep_dens : natInitialDensity ((B k).toSet ∆ (B (k + 1)).toSet) (n k) <
      dist (B k) (B (k + 1)) + b k :=
    hn_dens k k le_rfl (n k) le_rfl
  have hstep_dist : dist (B k) (B (k + 1)) < b k := hB k k (k + 1) le_rfl (Nat.le_succ k)
  let delta : ℝ := natInitialDensity ((B j).toSet ∆ diagonalLimitSet B n) (n k) -
    natInitialDensity ((B j).toSet ∆ (B (k + 1)).toSet) (n k)
  have hdelta : delta < 3 * b k := by
    dsimp only [delta]
    linarith
  have hmul_le : ((n k : ℝ) / (m : ℝ)) * delta ≤ 3 * b k := by
    rcases le_total delta 0 with hnonpos | hnonneg
    · have h1 : ((n k : ℝ) / (m : ℝ)) * delta ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hratio_nonneg hnonpos
      linarith [hb_pos k]
    · calc ((n k : ℝ) / (m : ℝ)) * delta
          ≤ 1 * delta := mul_le_mul_of_nonneg_right hratio_le_one hnonneg
        _ ≤ 3 * b k := by linarith
  have hm_dens : natInitialDensity ((B j).toSet ∆ (B (k + 1)).toSet) m <
      dist (B j) (B (k + 1)) + b k :=
    hn_dens k j hjk m hkm
  have hj_dist : dist (B j) (B (k + 1)) < b j := hB j j (k + 1) le_rfl (by omega)
  change natInitialDensity ((B j).toSet ∆ diagonalLimitSet B n) m ≤ b j + 4 * b k
  linarith

/-- Completeness of the upper asymptotic density pseudometric space $(\mathcal{P}(\mathbb{N}), d)$
via diagonalisation across block intervals $[n_k, n_{k+1})$. -/
instance instCompleteSpace : CompleteSpace UpperDensitySpace := by
  let b : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
  have hb_pos : ∀ k : ℕ, 0 < b k := fun k ↦ by dsimp [b]; positivity
  have hb_tendsto : Tendsto b atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  refine Metric.complete_of_convergent_controlled_sequences b hb_pos fun B hB ↦ ?_
  classical
  obtain ⟨n, hn0_pos, hn_mono, hn_dens, hn_ratio⟩ := exists_diagonal_cutoffs B hb_pos
  let S : Set ℕ := diagonalLimitSet B n
  have hdist_le : ∀ j : ℕ, dist (B j) (ofSet S) ≤ b j := fun j ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hb_tendsto.eventually (gt_mem_nhds (by linarith :
      (0 : ℝ) < ε / 4)))
    let K : ℕ := max j K₀
    rw [dist_def]
    change Dynamics.upperNaturalDensity ((B j).toSet ∆ S) ≤ b j + ε
    rw [upperNaturalDensity_eq_limsup_natInitialDensity]
    refine Filter.limsup_le_of_le (isCoboundedUnder_le_natInitialDensity ((B j).toSet ∆ S))
      (eventually_atTop.mpr ⟨n K, fun m hm ↦ ?_⟩)
    have hex_gt : ∃ i : ℕ, m < n i := ⟨m + 1, lt_of_lt_of_le (Nat.lt_succ_self m) (hn_mono.id_le _)⟩
    let i : ℕ := Nat.find hex_gt
    have hi_spec : m < n i := Nat.find_spec hex_gt
    have hi_ne_zero : i ≠ 0 := by
      intro hi0
      have hm0 : n 0 ≤ m := le_trans (hn_mono.monotone (Nat.zero_le K)) hm
      have hi0' : m < n 0 := hi0 ▸ hi_spec
      omega
    let k : ℕ := i - 1
    have hik : k + 1 = i := Nat.sub_add_cancel (Nat.pos_of_ne_zero hi_ne_zero)
    have hmk : m < n (k + 1) := hik.symm ▸ hi_spec
    have hkm : n k ≤ m := by
      by_contra! hlt
      have hki : k < i := by omega
      exact Nat.find_min hex_gt hki hlt
    have hKk : K ≤ k := by
      have hlt_n : n K < n (k + 1) := lt_of_le_of_lt hm hmk
      exact Nat.lt_succ_iff.mp (hn_mono.lt_iff_lt.mp hlt_n)
    have hjk : j ≤ k := le_trans (le_max_left j K₀) hKk
    have hK₀k : K₀ ≤ k := le_trans (le_max_right j K₀) hKk
    have hbk : b k < ε / 4 := hK₀ k hK₀k
    have hbound := natInitialDensity_diagonalLimitSet_le B hb_pos hB hn0_pos hn_mono hn_dens
      hn_ratio hjk hkm hmk.le
    linarith
  refine ⟨ofSet S, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  exact squeeze_zero (fun _ ↦ dist_nonneg) hdist_le hb_tendsto

/-- The pseudometric space $(\mathcal{P}(\mathbb{N}), d)$ is complete and the subset $\mathcal{D}$
of subsets admitting an asymptotic density is closed. -/
theorem completeSpace_and_isClosed_asymptoticDensitySet :
    CompleteSpace UpperDensitySpace ∧ IsClosed UpperDensitySpace.asymptoticDensitySet :=
  ⟨inferInstance, isClosed_asymptoticDensitySet⟩

/-- The subspace $(\mathcal{D}, d)$ of subsets of $\mathbb{N}$ admitting an asymptotic density is a
complete pseudometric space. -/
instance instCompleteSpaceAsymptoticDensitySet :
    CompleteSpace UpperDensitySpace.asymptoticDensitySet :=
  isClosed_asymptoticDensitySet.isComplete.completeSpace_coe

end UpperDensitySpace

end ContinuityAndCompleteness

end ProbabilityTheory
