module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Meyerovitch, Benjamin Weiss, "Kac's
   Lemma and countable generators for actions of countable groups", arXiv:2410.18488v2,
   https://arxiv.org/abs/2410.18488. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Basic
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.UniformOn

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Classical Kac's Lemma and the Induced First Return Transformation

This module formalizes classical Kac's lemma, Poincaré recurrence finiteness of the first return
time, conditional probability expectation identities, and Kac–Kakutani invariance of the induced
first return transformation under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_18488.firstReturnTime`, `Papers.arxiv_2410_18488.firstReturnTimeNat`:
  $\mathbb{N}_\infty$- and $\mathbb{N}$-valued first return times to $A$ under positive iterates.
* `Papers.arxiv_2410_18488.ae_firstReturnTime_lt_top`,
  `Papers.arxiv_2410_18488.ae_exists_pos_iterate_mem`: Poincaré a.e. finiteness on $A$.
* `Papers.arxiv_2410_18488.setLIntegral_firstReturnTime_eq_measure_iUnion`,
  `Papers.arxiv_2410_18488.setLIntegral_firstReturnTimeNat_eq_measure_iUnion`: general Kac
  identity $\int_A r_A \, d\mu = \mu(\bigcup_{n \in \mathbb{N}} T^{-n}(A))$.
* `Papers.arxiv_2410_18488.measure_iUnion_preimage_iterate_eq_one`,
  `Papers.arxiv_2410_18488.measure_biUnion_pos_preimage_iterate_eq_one`: full measure of
  $\bigcup_{n \ge 0} T^{-n}(A)$ and $\bigcup_{n \ge 1} T^{-n}(A)$ under ergodicity.
* `Papers.arxiv_2410_18488.setLIntegral_firstReturnTime_eq_one`,
  `Papers.arxiv_2410_18488.integrableOn_firstReturnTimeNat`,
  `Papers.arxiv_2410_18488.setIntegral_firstReturnTimeNat_eq_one`: classical Kac's lemma.
* `Papers.arxiv_2410_18488.inv_measureReal_mul_setIntegral_firstReturnTimeNat`,
  `Papers.arxiv_2410_18488.integral_cond_firstReturnTimeNat`: conditional expectation forms.
* `Papers.arxiv_2410_18488.firstReturnMap`,
  `Papers.arxiv_2410_18488.measurePreserving_firstReturnMap_restrict`,
  `Papers.arxiv_2410_18488.measurePreserving_firstReturnMap_cond`: Kakutani's induced first
  return map and its invariance on $\mu\rvert_A$ and $\mu[\cdot \mid A]$.
* `Papers.arxiv_2410_18488.ergodic_fin3Cycle`,
  `Papers.arxiv_2410_18488.setIntegral_fin3Cycle_singleton_zero`,
  `Papers.arxiv_2410_18488.setIntegral_fin3Cycle_pair`: concrete benchmarks on `Fin 3`.

## Source correspondence

* `\label{eq:r_A_def}` (lines 101–103): `firstReturnTime`, `firstReturnTimeNat`.
* Poincaré recurrence remark (line 114): `ae_firstReturnTime_lt_top`, `ae_exists_pos_iterate_mem`.
* `\label{thm:Kac_lemma}` and `\label{eq:Kac_1}` (lines 92–105):
  `setLIntegral_firstReturnTime_eq_one`, `integrableOn_firstReturnTimeNat`,
  `setIntegral_firstReturnTimeNat_eq_one`.
* Conditional probability expectation forms (lines 107–122):
  `inv_measureReal_mul_setIntegral_firstReturnTimeNat`, `integral_cond_firstReturnTimeNat`,
  `lintegral_cond_firstReturnTime`.
* Full-measure sweep-out and induced first return transformation $T_A$ (lines 170–181):
  `measure_biUnion_pos_preimage_iterate_eq_one`, `firstReturnMap`,
  `measurePreserving_firstReturnMap_restrict`, `measurePreserving_firstReturnMap_cond`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Function
open scoped ENNReal ProbabilityTheory

namespace Papers.arxiv_2410_18488

/-! ### First return time and measurability -/

section FirstReturnDefs

variable {X : Type*}

/-- The $\mathbb{N}_\infty$-valued first return time of $x \in X$ to $A \subseteq X$ under positive
iterates of $T : X \to X$, equal to $\top$ when no positive iterate of $x$ enters $A$. -/
def firstReturnTime (T : X → X) (A : Set X) (x : X) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : 1 ≤ n) (_ : T^[n] x ∈ A), (n : ℕ∞)

/-- Unfolding equation for `firstReturnTime`. -/
theorem firstReturnTime_def (T : X → X) (A : Set X) (x : X) :
    firstReturnTime T A x = ⨅ (n : ℕ) (_ : 1 ≤ n) (_ : T^[n] x ∈ A), (n : ℕ∞) := by rfl

/-- The $\mathbb{N}$-valued first return time of $x \in X$ to $A \subseteq X$ under positive
iterates of $T : X \to X$, taking the value $0$ when no positive iterate enters $A$. -/
def firstReturnTimeNat (T : X → X) (A : Set X) (x : X) : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧ T^[n] x ∈ A}

/-- Unfolding equation for `firstReturnTimeNat`. -/
theorem firstReturnTimeNat_def (T : X → X) (A : Set X) (x : X) :
    firstReturnTimeNat T A x = sInf {n : ℕ | 1 ≤ n ∧ T^[n] x ∈ A} := by rfl

/-- The induced first return transformation $T_A(x) = T^{r_A(x)}(x)$ associated to $T : X \to X$
and $A \subseteq X$. When no positive iterate of $x$ visits $A$, $r_A(x) = 0$ and $T_A(x) = x$. -/
def firstReturnMap (T : X → X) (A : Set X) (x : X) : X :=
  T^[firstReturnTimeNat T A x] x

/-- Unfolding equation for `firstReturnMap`. -/
theorem firstReturnMap_def (T : X → X) (A : Set X) (x : X) :
    firstReturnMap T A x = T^[firstReturnTimeNat T A x] x := by rfl

@[simp, grind =]
theorem firstReturnTime_eq_top_iff {T : X → X} {A : Set X} {x : X} :
    firstReturnTime T A x = ⊤ ↔ ∀ n ≥ 1, T^[n] x ∉ A := by
  simp [firstReturnTime]

theorem firstReturnTime_lt_top_iff {T : X → X} {A : Set X} {x : X} :
    firstReturnTime T A x < ⊤ ↔ ∃ n ≥ 1, T^[n] x ∈ A := by
  rw [lt_top_iff_ne_top, Ne, firstReturnTime_eq_top_iff]; push Not; rfl

/-- The $\mathbb{N}_\infty$-valued first return time is always at least $1$. -/
theorem one_le_firstReturnTime (T : X → X) (A : Set X) (x : X) :
    (1 : ℕ∞) ≤ firstReturnTime T A x :=
  le_iInf fun _ ↦ le_iInf fun hn ↦ le_iInf fun _ ↦ by exact_mod_cast hn

/-- Whenever some positive iterate of $x$ visits $A$, `firstReturnTimeNat T A x` is at least $1$
and `T^[firstReturnTimeNat T A x] x ∈ A`. -/
theorem firstReturnTimeNat_mem {T : X → X} {A : Set X} {x : X} (h : ∃ n ≥ 1, T^[n] x ∈ A) :
    1 ≤ firstReturnTimeNat T A x ∧ T^[firstReturnTimeNat T A x] x ∈ A := by
  rcases h with ⟨n, hn1, hnA⟩
  exact Nat.sInf_mem (s := {m : ℕ | 1 ≤ m ∧ T^[m] x ∈ A}) ⟨n, hn1, hnA⟩

/-- Minimality of `firstReturnTimeNat`: if $n \ge 1$ and $T^n(x) \in A$, then
`firstReturnTimeNat T A x ≤ n`. -/
theorem firstReturnTimeNat_min {T : X → X} {A : Set X} {x : X} {n : ℕ}
    (hn1 : 1 ≤ n) (hnA : T^[n] x ∈ A) : firstReturnTimeNat T A x ≤ n :=
  Nat.sInf_le (s := {m : ℕ | 1 ≤ m ∧ T^[m] x ∈ A}) ⟨hn1, hnA⟩

/-- When some positive iterate of $x$ visits $A$, casting `firstReturnTimeNat T A x` to
$\mathbb{N}_\infty$ recovers `firstReturnTime T A x`. -/
theorem coe_firstReturnTimeNat_of_exists {T : X → X} {A : Set X} {x : X}
    (h : ∃ n ≥ 1, T^[n] x ∈ A) :
    (firstReturnTimeNat T A x : ℕ∞) = firstReturnTime T A x := by
  obtain ⟨hr1, hrA⟩ := firstReturnTimeNat_mem h
  refine le_antisymm (le_iInf fun n ↦ le_iInf fun hn1 ↦ le_iInf fun hnA ↦ ?_)
    (iInf₂_le_of_le (firstReturnTimeNat T A x) hr1 (iInf_le _ hrA))
  exact_mod_cast firstReturnTimeNat_min hn1 hnA

@[simp, grind =]
theorem firstReturnTimeNat_eq_zero_iff {T : X → X} {A : Set X} {x : X} :
    firstReturnTimeNat T A x = 0 ↔ ∀ n ≥ 1, T^[n] x ∉ A := by
  refine ⟨fun h0 n hn1 hnA ↦ ?_, fun hall ↦ ?_⟩
  · have hmem := firstReturnTimeNat_mem ⟨n, hn1, hnA⟩; omega
  · have hempty : {n : ℕ | 1 ≤ n ∧ T^[n] x ∈ A} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun n ⟨hn1, hnA⟩ ↦ hall n hn1 hnA
    simp [firstReturnTimeNat, hempty]

/-- Every point satisfies `firstReturnTimeNat T A x = (firstReturnTime T A x).toNat`. -/
theorem firstReturnTimeNat_eq_toNat (T : X → X) (A : Set X) (x : X) :
    firstReturnTimeNat T A x = (firstReturnTime T A x).toNat := by
  by_cases h : ∃ n ≥ 1, T^[n] x ∈ A
  · rw [← coe_firstReturnTimeNat_of_exists h, ENat.toNat_natCast]
  · have hall : ∀ n ≥ 1, T^[n] x ∉ A := fun n hn1 hnA ↦ h ⟨n, hn1, hnA⟩
    rw [firstReturnTimeNat_eq_zero_iff.mpr hall, firstReturnTime_eq_top_iff.mpr hall,
      ENat.toNat_top]

/-- Upper-bound characterization of `firstReturnTime` against a finite threshold $m \in \mathbb{N}$.
-/
theorem firstReturnTime_le_iff {T : X → X} {A : Set X} {x : X} {m : ℕ} :
    firstReturnTime T A x ≤ (m : ℕ∞) ↔ ∃ n, 1 ≤ n ∧ n ≤ m ∧ T^[n] x ∈ A := by
  refine ⟨fun hle ↦ ?_, fun ⟨n, hn1, hnm, hnA⟩ ↦ ?_⟩
  · have hlt := lt_of_le_of_lt hle (ENat.natCast_lt_top m)
    obtain ⟨k, hk1, hkA⟩ := firstReturnTime_lt_top_iff.mp hlt
    obtain ⟨hr1, hrA⟩ := firstReturnTimeNat_mem ⟨k, hk1, hkA⟩
    rw [← coe_firstReturnTimeNat_of_exists ⟨k, hk1, hkA⟩] at hle
    exact ⟨firstReturnTimeNat T A x, hr1, by exact_mod_cast hle, hrA⟩
  · exact (iInf₂_le_of_le n hn1 (iInf_le _ hnA)).trans (by exact_mod_cast hnm)

/-- Pointwise characterization of `firstReturnTimeNat T A x = n` for a positive integer $n \ge 1$.
-/
theorem firstReturnTimeNat_eq_iff {T : X → X} {A : Set X} {x : X} {n : ℕ} (hn : 1 ≤ n) :
    firstReturnTimeNat T A x = n ↔ T^[n] x ∈ A ∧ ∀ m, 1 ≤ m → m < n → T^[m] x ∉ A := by
  refine ⟨fun heq ↦ ?_, fun ⟨hnA, hmin⟩ ↦ ?_⟩
  · have hex : ∃ k ≥ 1, T^[k] x ∈ A := by
      by_contra hno; push Not at hno
      have h0 := firstReturnTimeNat_eq_zero_iff.mpr hno; omega
    obtain ⟨_, hrA⟩ := firstReturnTimeNat_mem hex
    refine ⟨heq ▸ hrA, fun m hm1 hmn hmA ↦ ?_⟩
    have hle := firstReturnTimeNat_min hm1 hmA; omega
  · obtain ⟨hr1, hrA⟩ := firstReturnTimeNat_mem ⟨n, hn, hnA⟩
    have hle := firstReturnTimeNat_min hn hnA
    by_contra hne
    exact hmin (firstReturnTimeNat T A x) hr1 (lt_of_le_of_ne hle hne) hrA

/-- Pointwise characterization of `firstReturnTime T A x = (n : ℕ∞)` for any $n \in \mathbb{N}$. -/
theorem firstReturnTime_eq_coe_iff {T : X → X} {A : Set X} {x : X} {n : ℕ} :
    firstReturnTime T A x = (n : ℕ∞) ↔
      1 ≤ n ∧ T^[n] x ∈ A ∧ ∀ m, 1 ≤ m → m < n → T^[m] x ∉ A := by
  refine ⟨fun heq ↦ ?_, fun ⟨hn1, hnA, hmin⟩ ↦ ?_⟩
  · have hn1 : 1 ≤ n := by
      have h1 := heq ▸ one_le_firstReturnTime T A x; exact_mod_cast h1
    have hex := firstReturnTime_lt_top_iff.mp (heq ▸ ENat.natCast_lt_top n)
    have hnat : firstReturnTimeNat T A x = n := by
      have hcoe := (coe_firstReturnTimeNat_of_exists hex).trans heq; exact_mod_cast hcoe
    exact ⟨hn1, (firstReturnTimeNat_eq_iff hn1).mp hnat⟩
  · rw [← coe_firstReturnTimeNat_of_exists ⟨n, hn1, hnA⟩,
      (firstReturnTimeNat_eq_iff hn1).mpr ⟨hnA, hmin⟩]

end FirstReturnDefs

section Measurability

variable {X : Type*} [MeasurableSpace X]

/-- Measurability of `firstReturnTime T A` when $T$ is measurable and $A$ is measurable. -/
theorem measurable_firstReturnTime {T : X → X} {A : Set X}
    (hT : Measurable T) (hA : MeasurableSet A) : Measurable (firstReturnTime T A) := by
  refine ENat.measurable_iff.mpr fun n ↦ ?_
  have hpre : firstReturnTime T A ⁻¹' {(n : ℕ∞)} =
      if 1 ≤ n then (T^[n] ⁻¹' A) ∩ ⋂ m ∈ Finset.Ico 1 n, (T^[m] ⁻¹' A)ᶜ else ∅ := by
    ext x; simp only [mem_preimage, mem_singleton_iff, firstReturnTime_eq_coe_iff]
    split_ifs with hn1
    · simp only [hn1, true_and, mem_inter_iff, mem_preimage, mem_iInter, Finset.mem_Ico,
        mem_compl_iff, and_imp]
    · simp [hn1]
  rw [hpre]; split_ifs with hn1
  · exact (hT.iterate n hA).inter <| MeasurableSet.biInter (Finset.Ico 1 n).countable_toSet
      fun m _ ↦ (hT.iterate m hA).compl
  · exact MeasurableSet.empty

/-- Measurability of `firstReturnTimeNat T A` when $T$ is measurable and $A$ is measurable. -/
theorem measurable_firstReturnTimeNat {T : X → X} {A : Set X}
    (hT : Measurable T) (hA : MeasurableSet A) : Measurable (firstReturnTimeNat T A) := by
  have heq : firstReturnTimeNat T A = ENat.toNat ∘ firstReturnTime T A :=
    funext (firstReturnTimeNat_eq_toNat T A)
  rw [heq]
  exact measurable_from_top.comp (measurable_firstReturnTime hT hA)

/-- Measurability of the induced first return transformation `firstReturnMap T A` when $T$ is
measurable and $A$ is measurable. -/
theorem measurable_firstReturnMap {T : X → X} {A : Set X}
    (hT : Measurable T) (hA : MeasurableSet A) : Measurable (firstReturnMap T A) := by
  intro B hB
  have hpre : firstReturnMap T A ⁻¹' B =
      ⋃ n : ℕ, (firstReturnTimeNat T A ⁻¹' {n}) ∩ (T^[n] ⁻¹' B) := by
    ext x
    simp only [mem_preimage, firstReturnMap_def, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun hx ↦ ⟨firstReturnTimeNat T A x, rfl, hx⟩, fun ⟨n, hn, hx⟩ ↦ hn ▸ hx⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun n ↦
    (measurable_firstReturnTimeNat hT hA (measurableSet_singleton n)).inter (hT.iterate n hB)

end Measurability

/-! ### Disjoint entry-time tower, Poincaré finiteness, and general Kac identity -/

section EntryTowerSets

variable {X : Type*}

/-- Auxiliary entry-time tower seeded by $C \subseteq X$: `entryTower T A C 0 = C` and
`entryTower T A C (k + 1) = T ⁻¹' (entryTower T A C k) \ A`. -/
private def entryTower (T : X → X) (A C : Set X) : ℕ → Set X
  | 0 => C
  | k + 1 => T ⁻¹' entryTower T A C k \ A

private theorem mem_entryTower_iff {T : X → X} {A C : Set X} {k : ℕ} {x : X} :
    x ∈ entryTower T A C k ↔ T^[k] x ∈ C ∧ ∀ j < k, T^[j] x ∉ A := by
  induction k generalizing x with
  | zero => simp [entryTower]
  | succ k ih =>
    simp only [entryTower, Set.mem_sdiff, mem_preimage, ih, Function.iterate_succ_apply]
    refine ⟨fun ⟨⟨hkC, hall⟩, hxA⟩ ↦ ⟨hkC, fun j hj ↦ ?_⟩,
      fun ⟨hkC, hall⟩ ↦ ⟨⟨hkC, fun j hj ↦ ?_⟩, ?_⟩⟩
    · rcases j with _ | j
      · simpa using hxA
      · simpa [Function.iterate_succ_apply] using hall j (by omega)
    · simpa [Function.iterate_succ_apply] using hall (j + 1) (by omega)
    · simpa using hall 0 (by omega)

private theorem entryTower_mono {T : X → X} {A C₁ C₂ : Set X} (hC : C₁ ⊆ C₂) (k : ℕ) :
    entryTower T A C₁ k ⊆ entryTower T A C₂ k :=
  fun _ hx ↦ mem_entryTower_iff.mpr ⟨hC (mem_entryTower_iff.mp hx).1, (mem_entryTower_iff.mp hx).2⟩

private theorem pairwiseDisjoint_entryTower_self (T : X → X) (A : Set X) :
    Pairwise (Disjoint on entryTower T A A) := by
  have hlt : ∀ i j : ℕ, i < j → Disjoint (entryTower T A A i) (entryTower T A A j) :=
    fun i j hij ↦ disjoint_left.mpr fun _ hxi hxj ↦
      (mem_entryTower_iff.mp hxj).2 i hij (mem_entryTower_iff.mp hxi).1
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt i j h
  · exact (hlt j i h).symm

private theorem iUnion_entryTower_self (T : X → X) (A : Set X) :
    (⋃ k : ℕ, entryTower T A A k) = ⋃ n : ℕ, T^[n] ⁻¹' A := by
  ext x; simp only [mem_iUnion, mem_preimage]
  refine ⟨fun ⟨k, hx⟩ ↦ ⟨k, (mem_entryTower_iff.mp hx).1⟩, fun ⟨n, hn⟩ ↦ ?_⟩
  let k := sInf {m : ℕ | T^[m] x ∈ A}
  refine ⟨k, mem_entryTower_iff.mpr ⟨Nat.sInf_mem (s := {m : ℕ | T^[m] x ∈ A}) ⟨n, hn⟩,
    fun j hj hjA ↦ ?_⟩⟩
  have hle : k ≤ j := Nat.sInf_le (s := {m : ℕ | T^[m] x ∈ A}) hjA; omega

private theorem preimage_entryTower_inter_eq {T : X → X} {A C : Set X} (hCA : C ⊆ A) (k : ℕ) :
    T ⁻¹' entryTower T A C k ∩ A =
      {x ∈ A | firstReturnTimeNat T A x = k + 1 ∧ firstReturnMap T A x ∈ C} := by
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_entryTower_iff, Function.iterate_succ_apply,
    Set.mem_ofPred_eq, firstReturnTimeNat_eq_iff (by omega : 1 ≤ k + 1), firstReturnMap_def]
  refine ⟨fun ⟨⟨hkC, hall⟩, hxA⟩ ↦ ?_, fun ⟨hxA, ⟨hkA, hmin⟩, hmapC⟩ ↦ ?_⟩
  · have hmin : ∀ m, 1 ≤ m → m < k + 1 → T^[m] x ∉ A := by
      rintro (_ | j) hm1 hmk
      · omega
      · simpa [Function.iterate_succ_apply] using hall j (by omega)
    have hr : firstReturnTimeNat T A x = k + 1 :=
      (firstReturnTimeNat_eq_iff (by omega)).mpr ⟨hCA hkC, hmin⟩
    refine ⟨hxA, ⟨hCA hkC, hmin⟩, ?_⟩
    rwa [hr]
  · have hr : firstReturnTimeNat T A x = k + 1 :=
      (firstReturnTimeNat_eq_iff (by omega)).mpr ⟨hkA, hmin⟩
    rw [hr] at hmapC
    refine ⟨⟨hmapC, fun j hj ↦ ?_⟩, hxA⟩
    simpa [Function.iterate_succ_apply] using hmin (j + 1) (by omega) (by omega)

end EntryTowerSets

section EntryTowerAndGeneralKac

variable {X : Type*} [MeasurableSpace X]

private theorem measurableSet_entryTower {T : X → X} {A C : Set X}
    (hT : Measurable T) (hA : MeasurableSet A) (hC : MeasurableSet C) :
    ∀ k : ℕ, MeasurableSet (entryTower T A C k)
  | 0 => hC
  | k + 1 => (hT (measurableSet_entryTower hT hA hC k)).diff hA

private theorem measure_entryTower_step {μ : Measure X} {T : X → X} {A C : Set X}
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) (hC : MeasurableSet C)
    (hCA : C ⊆ A) (k : ℕ) :
    μ (entryTower T A C k) =
      μ {x ∈ A | firstReturnTimeNat T A x = k + 1 ∧ firstReturnMap T A x ∈ C} +
        μ (entryTower T A C (k + 1)) := by
  rw [← hT.measure_preimage (measurableSet_entryTower hT.measurable hA hC k).nullMeasurableSet,
    ← preimage_entryTower_inter_eq hCA k]
  exact (measure_inter_add_sdiff (T ⁻¹' entryTower T A C k) hA).symm

private theorem measure_entryTower_telescope {μ : Measure X} {T : X → X} {A C : Set X}
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) (hC : MeasurableSet C)
    (hCA : C ⊆ A) (m : ℕ) : ∀ N : ℕ,
    μ (entryTower T A C m) =
      (∑ j ∈ Finset.range N,
        μ {x ∈ A | firstReturnTimeNat T A x = m + j + 1 ∧ firstReturnMap T A x ∈ C}) +
        μ (entryTower T A C (m + N))
  | 0 => by simp
  | N + 1 => by
    rw [measure_entryTower_telescope hT hA hC hCA m N, Finset.sum_range_succ,
      measure_entryTower_step hT hA hC hCA (m + N), ← add_assoc, Nat.add_assoc]

private theorem tendsto_measure_entryTower_zero {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → X} {A C : Set X} (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A)
    (hCA : C ⊆ A) : Tendsto (fun N ↦ μ (entryTower T A C N)) atTop (nhds 0) := by
  have htsum : (∑' k : ℕ, μ (entryTower T A A k)) ≠ ⊤ := by
    rw [← measure_iUnion (pairwiseDisjoint_entryTower_self T A)
      (measurableSet_entryTower hT.measurable hA hA)]
    exact measure_ne_top μ _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top htsum) (fun _ ↦ zero_le)
    (fun N ↦ measure_mono (entryTower_mono hCA N))

private theorem measure_entryTower_eq_tsum {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → X} {A C : Set X} (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A)
    (hC : MeasurableSet C) (hCA : C ⊆ A) (m : ℕ) :
    μ (entryTower T A C m) =
      ∑' j : ℕ, μ {x ∈ A | firstReturnTimeNat T A x = m + j + 1 ∧ firstReturnMap T A x ∈ C} := by
  let f : ℕ → ℝ≥0∞ := fun j ↦
    μ {x ∈ A | firstReturnTimeNat T A x = m + j + 1 ∧ firstReturnMap T A x ∈ C}
  have hconst : ∀ N : ℕ, (∑ j ∈ Finset.range N, f j) + μ (entryTower T A C (m + N)) =
      μ (entryTower T A C m) := fun N ↦ (measure_entryTower_telescope hT hA hC hCA m N).symm
  have ht2 : Tendsto (fun N ↦ μ (entryTower T A C (m + N))) atTop (nhds 0) := by
    simpa [Function.comp_def, add_comm m] using
      (tendsto_measure_entryTower_zero hT hA hCA).comp (tendsto_add_atTop_nat m)
  have ht_sum := (ENNReal.tendsto_nat_tsum f).add ht2
  rw [add_zero] at ht_sum
  have ht_const : Tendsto (fun N ↦ (∑ j ∈ Finset.range N, f j) + μ (entryTower T A C (m + N)))
      atTop (nhds (μ (entryTower T A C m))) := by simp_rw [hconst]; exact tendsto_const_nhds
  exact tendsto_nhds_unique ht_const ht_sum

private theorem measure_entryTower_eq_measure_tail {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → X} {A C : Set X} (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A)
    (hC : MeasurableSet C) (hCA : C ⊆ A) (m : ℕ) :
    μ (entryTower T A C m) =
      μ {x ∈ A | m + 1 ≤ firstReturnTimeNat T A x ∧ firstReturnMap T A x ∈ C} := by
  let S : ℕ → Set X := fun j ↦
    {x ∈ A | firstReturnTimeNat T A x = m + j + 1 ∧ firstReturnMap T A x ∈ C}
  have hdisj : Pairwise (Disjoint on S) := fun i j hij ↦ by
    change Disjoint (S i) (S j); rw [disjoint_left]; intro x hxi hxj
    have hi := hxi.2.1; have hj := hxj.2.1; omega
  have hmeas : ∀ j : ℕ, MeasurableSet (S j) := fun j ↦ by
    change MeasurableSet (A ∩ (firstReturnTimeNat T A ⁻¹' {m + j + 1} ∩ firstReturnMap T A ⁻¹' C))
    exact hA.inter ((measurable_firstReturnTimeNat hT.measurable hA
      (measurableSet_singleton _)).inter (measurable_firstReturnMap hT.measurable hA hC))
  have hunion : (⋃ j : ℕ, S j) =
      {x ∈ A | m + 1 ≤ firstReturnTimeNat T A x ∧ firstReturnMap T A x ∈ C} := by
    ext x; simp only [S, mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨j, hxA, hr, hmap⟩ ↦ ⟨hxA, by omega, hmap⟩,
      fun ⟨hxA, hle, hmap⟩ ↦ ⟨firstReturnTimeNat T A x - (m + 1), hxA, by omega, hmap⟩⟩
  rw [measure_entryTower_eq_tsum hT hA hC hCA m, ← measure_iUnion hdisj hmeas, hunion]

private theorem measure_firstReturnTime_eq_top_zero {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → X} {A : Set X} (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) :
    μ {x ∈ A | firstReturnTime T A x = ⊤} = 0 := by
  have h0 := measure_entryTower_eq_measure_tail hT hA hA Subset.rfl 0
  simp only [entryTower, zero_add] at h0
  have htail_eq : {x ∈ A | 1 ≤ firstReturnTimeNat T A x ∧ firstReturnMap T A x ∈ A} =
      A ∩ {x | firstReturnTime T A x < ⊤} := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_inter_iff, firstReturnTime_lt_top_iff, firstReturnMap_def]
    exact ⟨fun ⟨hxA, hr1, hrA⟩ ↦ ⟨hxA, firstReturnTimeNat T A x, hr1, hrA⟩,
      fun ⟨hxA, hex⟩ ↦ ⟨hxA, (firstReturnTimeNat_mem hex).1, (firstReturnTimeNat_mem hex).2⟩⟩
  rw [htail_eq] at h0
  have hm_lt : MeasurableSet {x : X | firstReturnTime T A x < ⊤} := by
    have heq : {x : X | firstReturnTime T A x < ⊤} = (firstReturnTime T A ⁻¹' {⊤})ᶜ := by
      ext x; simp [lt_top_iff_ne_top]
    exact heq ▸ (measurable_firstReturnTime hT.measurable hA (measurableSet_singleton ⊤)).compl
  have hsplit := measure_inter_add_sdiff A hm_lt (μ := μ)
  have hsdiff : A \ {x : X | firstReturnTime T A x < ⊤} =
      {x ∈ A | firstReturnTime T A x = ⊤} := by ext x; simp [lt_top_iff_ne_top]
  rw [hsdiff, ← h0] at hsplit
  exact (ENNReal.add_right_inj (measure_ne_top μ A)).mp (hsplit.trans (add_zero _).symm)

private theorem ae_not_mem_and_firstReturnTime_eq_top {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → X} {A : Set X} (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) :
    ∀ᵐ x ∂μ, ¬(x ∈ A ∧ firstReturnTime T A x = ⊤) := by
  rw [ae_iff]; simpa using measure_firstReturnTime_eq_top_zero hT hA

/-- **Poincaré return-time finiteness**: for any finite-measure-preserving transformation $T$ and
measurable set $A$, `firstReturnTime T A x < ⊤` for $\mu$-almost every $x \in A$. -/
theorem ae_firstReturnTime_lt_top {μ : Measure X} [IsFiniteMeasure μ] {T : X → X} {A : Set X}
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) :
    ∀ᵐ x ∂μ.restrict A, firstReturnTime T A x < ⊤ := by
  rw [ae_restrict_iff' hA]
  filter_upwards [ae_not_mem_and_firstReturnTime_eq_top hT hA] with x hx hxA
  exact lt_top_iff_ne_top.mpr fun htop ↦ hx ⟨hxA, htop⟩

/-- **Poincaré recurrence on $A$**: for any finite-measure-preserving transformation $T$ and
measurable set $A$, $\mu$-almost every $x \in A$ returns to $A$ at some positive iterate $n \ge 1$.
-/
theorem ae_exists_pos_iterate_mem {μ : Measure X} [IsFiniteMeasure μ] {T : X → X} {A : Set X}
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) :
    ∀ᵐ x ∂μ.restrict A, ∃ n ≥ 1, T^[n] x ∈ A := by
  filter_upwards [ae_firstReturnTime_lt_top hT hA] with x hx
  exact firstReturnTime_lt_top_iff.mp hx

private theorem tsum_indicator_le_eq_natCast (r : ℕ) :
    (∑' k : ℕ, if k + 1 ≤ r then (1 : ℝ≥0∞) else 0) = (r : ℝ≥0∞) := by
  rw [tsum_eq_sum (s := Finset.range r)]
  · have hcongr : ∀ k ∈ Finset.range r, (if k + 1 ≤ r then (1 : ℝ≥0∞) else 0) = 1 := fun k hk ↦ by
      rw [Finset.mem_range] at hk
      exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega : k + 1 ≤ r) h
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · intro k hk; rw [Finset.mem_range] at hk
    exact ite_eq_right_iff.mpr fun h ↦ absurd (by omega : k < r) hk

/-- **General Kac identity (`ℕ`-valued return time)**: for any finite-measure-preserving
transformation $T$ (not necessarily invertible) and measurable set $A$, the Lebesgue integral of
`firstReturnTimeNat T A` over $A$ equals $\mu(\bigcup_{n \in \mathbb{N}} T^{-n}(A))$. -/
theorem setLIntegral_firstReturnTimeNat_eq_measure_iUnion {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → X} {A : Set X} (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) :
    ∫⁻ x in A, (firstReturnTimeNat T A x : ℝ≥0∞) ∂μ = μ (⋃ n : ℕ, T^[n] ⁻¹' A) := by
  let g : ℕ → X → ℝ≥0∞ := fun k ↦ {y : X | k + 1 ≤ firstReturnTimeNat T A y}.indicator 1
  have hmeas_level : ∀ k : ℕ, MeasurableSet {y : X | k + 1 ≤ firstReturnTimeNat T A y} :=
    fun k ↦ measurable_firstReturnTimeNat hT.measurable hA (t := Ici (k + 1)) trivial
  have hg_meas : ∀ k : ℕ, Measurable (g k) :=
    fun k ↦ measurable_const.indicator (hmeas_level k)
  have hpt : ∀ x : X, (firstReturnTimeNat T A x : ℝ≥0∞) = ∑' k : ℕ, g k x := fun x ↦ by
    rw [← tsum_indicator_le_eq_natCast (firstReturnTimeNat T A x)]
    congr 1; ext k; simp [g, Set.indicator_apply]
  simp_rw [hpt]
  rw [lintegral_tsum fun k ↦ (hg_meas k).aemeasurable]
  have hterm : ∀ k : ℕ, ∫⁻ x in A, g k x ∂μ = μ (entryTower T A A k) := fun k ↦ by
    rw [lintegral_indicator_one (hmeas_level k), Measure.restrict_apply (hmeas_level k),
      measure_entryTower_eq_measure_tail hT hA hA Subset.rfl k]
    congr 1; ext x; simp only [mem_inter_iff, Set.mem_ofPred_eq, firstReturnMap_def]
    refine ⟨fun ⟨hk, hxA⟩ ↦ ?_, fun ⟨hxA, hk, _⟩ ↦ ⟨hk, hxA⟩⟩
    have hex : ∃ n ≥ 1, T^[n] x ∈ A := by
      by_contra hno; push Not at hno
      have h0 := firstReturnTimeNat_eq_zero_iff.mpr hno; omega
    exact ⟨hxA, hk, (firstReturnTimeNat_mem hex).2⟩
  simp_rw [hterm]
  rw [← measure_iUnion (pairwiseDisjoint_entryTower_self T A)
    (measurableSet_entryTower hT.measurable hA hA), iUnion_entryTower_self]

/-- **General Kac identity (`ℕ∞`-valued return time)**: for any finite-measure-preserving
transformation $T$ (not necessarily invertible) and measurable set $A$, the Lebesgue integral of
`firstReturnTime T A` over $A$ equals $\mu(\bigcup_{n \in \mathbb{N}} T^{-n}(A))$. -/
theorem setLIntegral_firstReturnTime_eq_measure_iUnion {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → X} {A : Set X} (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) :
    ∫⁻ x in A, (firstReturnTime T A x : ℝ≥0∞) ∂μ = μ (⋃ n : ℕ, T^[n] ⁻¹' A) := by
  have hae : (fun x ↦ (firstReturnTime T A x : ℝ≥0∞)) =ᵐ[μ.restrict A]
      (fun x ↦ (firstReturnTimeNat T A x : ℝ≥0∞)) := by
    filter_upwards [ae_exists_pos_iterate_mem hT hA] with x hx
    rw [← coe_firstReturnTimeNat_of_exists hx, ENat.toENNReal_coe]
  rw [lintegral_congr_ae hae, setLIntegral_firstReturnTimeNat_eq_measure_iUnion hT hA]

/-- For any finite-measure-preserving transformation $T$ and measurable set $A$, the real-valued
return time `fun x ↦ (firstReturnTimeNat T A x : ℝ)` is Bochner integrable on $A$. -/
theorem integrableOn_firstReturnTimeNat {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → X} {A : Set X} (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) :
    IntegrableOn (fun x ↦ (firstReturnTimeNat T A x : ℝ)) A μ := by
  refine ⟨(measurable_from_top.comp
    (measurable_firstReturnTimeNat hT.measurable hA)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]; simp only [Real.eNorm_natCast]
  rw [setLIntegral_firstReturnTimeNat_eq_measure_iUnion hT hA]
  exact measure_lt_top μ _

/-- General real-valued Kac identity: for any finite-measure-preserving transformation $T$ and
measurable set $A$, $\int_A r_A(x) \, d\mu(x) = \mu_{\mathbb{R}}(\bigcup_{n \in \mathbb{N}}
T^{-n}(A))$. -/
theorem setIntegral_firstReturnTimeNat_eq_measureReal_iUnion {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → X} {A : Set X} (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) :
    ∫ x in A, (firstReturnTimeNat T A x : ℝ) ∂μ = μ.real (⋃ n : ℕ, T^[n] ⁻¹' A) := by
  have hint := integrableOn_firstReturnTimeNat hT hA
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x ↦ Nat.cast_nonneg (firstReturnTimeNat T A x))
    hint.aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast]
  rw [setLIntegral_firstReturnTimeNat_eq_measure_iUnion hT hA, measureReal_def]

end EntryTowerAndGeneralKac

/-! ### Classical Kac's lemma and conditional expectation forms -/

section ClassicalKac

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Under an ergodic probability-preserving transformation $T$, if $A$ is measurable with
$\mu(A) > 0$, then the backward orbit $\bigcup_{n \in \mathbb{N}} T^{-n}(A)$ has measure $1$. -/
theorem measure_iUnion_preimage_iterate_eq_one {T : X → X} {A : Set X}
    (hT : Ergodic T μ) (hA : MeasurableSet A) (hA_pos : 0 < μ A) :
    μ (⋃ n : ℕ, T^[n] ⁻¹' A) = 1 := by
  let U : Set X := ⋃ n : ℕ, T^[n] ⁻¹' A
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion fun n ↦ hT.measurable.iterate n hA
  have hsub : T ⁻¹' U ⊆ U := fun x hx ↦ by
    simp only [U, mem_preimage, mem_iUnion] at hx ⊢
    rcases hx with ⟨n, hn⟩
    exact ⟨n + 1, by simpa [Function.iterate_succ_apply] using hn⟩
  have hae_eq : T ⁻¹' U =ᵐ[μ] U :=
    ae_eq_of_ae_subset_of_measure_ge hsub.eventuallySubset
      (hT.measure_preimage hU_meas.nullMeasurableSet).ge
      (hU_meas.preimage hT.measurable).nullMeasurableSet (measure_ne_top μ U)
  rcases hT.prob_eq_zero_or_one hU_meas.nullMeasurableSet hae_eq with h0 | h1
  · exact absurd (h0 ▸ measure_mono (subset_iUnion (fun n : ℕ ↦ T^[n] ⁻¹' A) 0))
      (not_le_of_gt hA_pos)
  · exact h1

/-- Under an ergodic probability-preserving transformation $T$, if $A$ is measurable with
$\mu(A) > 0$, then the strictly positive preimage union $\bigcup_{n \ge 1} T^{-n}(A)$ also has
measure $1$. -/
theorem measure_biUnion_pos_preimage_iterate_eq_one {T : X → X} {A : Set X}
    (hT : Ergodic T μ) (hA : MeasurableSet A) (hA_pos : 0 < μ A) :
    μ (⋃ (n : ℕ) (_ : 1 ≤ n), T^[n] ⁻¹' A) = 1 := by
  let U : Set X := ⋃ k : ℕ, T^[k] ⁻¹' A
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion fun k ↦ hT.measurable.iterate k hA
  have heq : (⋃ (n : ℕ) (_ : 1 ≤ n), T^[n] ⁻¹' A) = T ⁻¹' U := by
    ext x; simp only [U, mem_iUnion, mem_preimage]
    refine ⟨?_, fun ⟨k, hxk⟩ ↦ ⟨k + 1, by omega, by simpa [Function.iterate_succ_apply] using hxk⟩⟩
    rintro ⟨_ | k, hn1, hxn⟩
    · omega
    · exact ⟨k, by simpa [Function.iterate_succ_apply] using hxn⟩
  rw [heq, hT.measure_preimage hU_meas.nullMeasurableSet]
  exact measure_iUnion_preimage_iterate_eq_one hT hA hA_pos

/-- **Kac's lemma (`ℝ≥0∞` Lebesgue integral form)**: for an ergodic probability-preserving
transformation $T$ and measurable set $A$ with $\mu(A) > 0$, $\int_A^- r_A(x) \, d\mu(x) = 1$. -/
theorem setLIntegral_firstReturnTime_eq_one {T : X → X} {A : Set X}
    (hT : Ergodic T μ) (hA : MeasurableSet A) (hA_pos : 0 < μ A) :
    ∫⁻ x in A, (firstReturnTime T A x : ℝ≥0∞) ∂μ = 1 := by
  rw [setLIntegral_firstReturnTime_eq_measure_iUnion hT.toMeasurePreserving hA,
    measure_iUnion_preimage_iterate_eq_one hT hA hA_pos]

/-- **Kac's lemma (`ℕ`-valued `ℝ≥0∞` Lebesgue integral form)**: for an ergodic
probability-preserving transformation $T$ and measurable set $A$ with $\mu(A) > 0$,
$\int_A^- (r_A(x) : \mathbb{R}_{\ge 0}^\infty) \, d\mu(x) = 1$. -/
theorem setLIntegral_firstReturnTimeNat_eq_one {T : X → X} {A : Set X}
    (hT : Ergodic T μ) (hA : MeasurableSet A) (hA_pos : 0 < μ A) :
    ∫⁻ x in A, (firstReturnTimeNat T A x : ℝ≥0∞) ∂μ = 1 := by
  rw [setLIntegral_firstReturnTimeNat_eq_measure_iUnion hT.toMeasurePreserving hA,
    measure_iUnion_preimage_iterate_eq_one hT hA hA_pos]

/-- **Classical Kac's lemma**: for an ergodic probability-preserving transformation $T$ of a
probability space $(X, \mu)$ and any measurable set $A$ with $\mu(A) > 0$,
$\int_A r_A(x) \, d\mu(x) = 1$. -/
theorem setIntegral_firstReturnTimeNat_eq_one {T : X → X} {A : Set X}
    (hT : Ergodic T μ) (hA : MeasurableSet A) (hA_pos : 0 < μ A) :
    ∫ x in A, (firstReturnTimeNat T A x : ℝ) ∂μ = 1 := by
  rw [setIntegral_firstReturnTimeNat_eq_measureReal_iUnion hT.toMeasurePreserving hA,
    measureReal_def, measure_iUnion_preimage_iterate_eq_one hT hA hA_pos, ENNReal.toReal_one]

/-- Normalized set-integral expectation form of Kac's lemma:
$\mu_{\mathbb{R}}(A)^{-1} \int_A r_A(x) \, d\mu(x) = \mu_{\mathbb{R}}(A)^{-1}$. -/
theorem inv_measureReal_mul_setIntegral_firstReturnTimeNat {T : X → X} {A : Set X}
    (hT : Ergodic T μ) (hA : MeasurableSet A) (hA_pos : 0 < μ A) :
    (μ.real A)⁻¹ * ∫ x in A, (firstReturnTimeNat T A x : ℝ) ∂μ = (μ.real A)⁻¹ := by
  rw [setIntegral_firstReturnTimeNat_eq_one hT hA hA_pos, mul_one]

/-- **Conditional expectation form of Kac's lemma**: with respect to the conditional probability
measure $\mu[\cdot \mid A]$, the expected return time to $A$ equals $\mu_{\mathbb{R}}(A)^{-1}$. -/
theorem integral_cond_firstReturnTimeNat {T : X → X} {A : Set X}
    (hT : Ergodic T μ) (hA : MeasurableSet A) (hA_pos : 0 < μ A) :
    ∫ x, (firstReturnTimeNat T A x : ℝ) ∂(μ[|A]) = (μ.real A)⁻¹ := by
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    ← measureReal_def, setIntegral_firstReturnTimeNat_eq_one hT hA hA_pos, mul_one]

/-- Lebesgue conditional expectation form of Kac's lemma:
$\int^- r_A(x) \, d\mu[\cdot \mid A](x) = \mu(A)^{-1}$. -/
theorem lintegral_cond_firstReturnTime {T : X → X} {A : Set X}
    (hT : Ergodic T μ) (hA : MeasurableSet A) (hA_pos : 0 < μ A) :
    ∫⁻ x, (firstReturnTime T A x : ℝ≥0∞) ∂(μ[|A]) = (μ A)⁻¹ := by
  rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul,
    setLIntegral_firstReturnTime_eq_one hT hA hA_pos, mul_one]

end ClassicalKac

/-! ### Kac–Kakutani invariance of the induced first return map -/

section FirstReturnMapInvariance

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- For any finite-measure-preserving transformation $T$ and measurable set $A$, the induced first
return map `firstReturnMap T A` maps $\mu\rvert_A$-almost every point into $A$. -/
theorem ae_firstReturnMap_mem {T : X → X} {A : Set X}
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) :
    ∀ᵐ x ∂μ.restrict A, firstReturnMap T A x ∈ A := by
  filter_upwards [ae_exists_pos_iterate_mem hT hA] with x hx
  exact (firstReturnTimeNat_mem hx).2

private theorem measure_inter_preimage_firstReturnMap_eq {T : X → X} {A C : Set X}
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) (hC : MeasurableSet C)
    (hCA : C ⊆ A) : μ (A ∩ firstReturnMap T A ⁻¹' C) = μ C := by
  have h0 := measure_entryTower_eq_measure_tail hT hA hC hCA 0
  simp only [entryTower, zero_add] at h0
  rw [h0]
  refine measure_congr ?_
  filter_upwards [ae_not_mem_and_firstReturnTime_eq_top hT hA] with x hx
  simp only [mem_inter_iff, mem_preimage]
  refine ⟨fun ⟨hxA, hmap⟩ ↦ ?_, fun ⟨hxA, _, hmap⟩ ↦ ⟨hxA, hmap⟩⟩
  have hex := firstReturnTime_lt_top_iff.mp (lt_top_iff_ne_top.mpr fun htop ↦ hx ⟨hxA, htop⟩)
  exact ⟨hxA, (firstReturnTimeNat_mem hex).1, hmap⟩

/-- **Kac–Kakutani invariance of the induced first return map**: for any finite-measure-preserving
transformation $T$ (not necessarily invertible) and measurable set $A$, `firstReturnMap T A`
preserves the restricted measure $\mu\rvert_A$. -/
theorem measurePreserving_firstReturnMap_restrict {T : X → X} {A : Set X}
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) :
    MeasurePreserving (firstReturnMap T A) (μ.restrict A) (μ.restrict A) := by
  refine ⟨measurable_firstReturnMap hT.measurable hA, Measure.ext fun B hB ↦ ?_⟩
  rw [Measure.map_apply (measurable_firstReturnMap hT.measurable hA) hB]
  let C : Set X := B ∩ A
  have hC : MeasurableSet C := hB.inter hA
  have hae : firstReturnMap T A ⁻¹' B =ᵐ[μ.restrict A] firstReturnMap T A ⁻¹' C := by
    filter_upwards [ae_firstReturnMap_mem hT hA] with x hx; simp [C, hx]
  rw [measure_congr hae, Measure.restrict_apply (measurable_firstReturnMap hT.measurable hA hC),
    inter_comm, measure_inter_preimage_firstReturnMap_eq hT hA hC inter_subset_right,
    Measure.restrict_apply hB]

/-- Consequently, `firstReturnMap T A` also preserves the conditional probability measure
$\mu[\cdot \mid A]$. -/
theorem measurePreserving_firstReturnMap_cond {T : X → X} {A : Set X}
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) :
    MeasurePreserving (firstReturnMap T A) (μ[|A]) (μ[|A]) :=
  (measurePreserving_firstReturnMap_restrict hT hA).smul_measure (μ A)⁻¹

end FirstReturnMapInvariance

/-! ### Concrete benchmark on `Fin 3` -/

section Fin3Benchmark

/-- The cyclic rotation $x \mapsto x + 1$ on `Fin 3`. -/
def fin3Cycle (x : Fin 3) : Fin 3 := x + 1

private theorem uniformOn_univ_fin3_singleton (a : Fin 3) :
    ProbabilityTheory.uniformOn (univ : Set (Fin 3)) {a} = (3 : ℝ≥0∞)⁻¹ := by
  have hset : ({a} : Set (Fin 3)) = (({a} : Finset (Fin 3)) : Set (Fin 3)) := by simp
  have huniv : (univ : Set (Fin 3)) = ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) := by simp
  rw [hset, huniv, ProbabilityTheory.uniformOn_apply_finset]; simp

/-- The cyclic rotation on `Fin 3` preserves the uniform probability measure. -/
theorem measurePreserving_fin3Cycle :
    MeasurePreserving fin3Cycle
      (ProbabilityTheory.uniformOn (univ : Set (Fin 3)))
      (ProbabilityTheory.uniformOn (univ : Set (Fin 3))) := by
  refine ⟨measurable_from_top, Measure.ext_of_singleton fun a ↦ ?_⟩
  rw [Measure.map_apply measurable_from_top (measurableSet_singleton a)]
  have hpre : fin3Cycle ⁻¹' {a} = {a - 1} := by
    ext x; simp only [mem_preimage, mem_singleton_iff, fin3Cycle]
    constructor <;> (fin_cases x <;> fin_cases a <;> decide)
  rw [hpre, uniformOn_univ_fin3_singleton, uniformOn_univ_fin3_singleton]

/-- The cyclic rotation on `Fin 3` is ergodic with respect to the uniform probability measure. -/
theorem ergodic_fin3Cycle :
    Ergodic fin3Cycle (ProbabilityTheory.uniformOn (univ : Set (Fin 3))) := by
  refine Ergodic.of_preimage_eq measurePreserving_fin3Cycle fun s _ hs ↦ ?_
  rw [eventuallyEmptyOrUniv_iff']
  by_cases hemp : s = ∅
  · exact Or.inl (by simp [hemp])
  · refine Or.inr ?_
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hemp
    have hstep : ∀ y : Fin 3, y + 1 ∈ s → y ∈ s := fun y hy ↦ hs ▸ hy
    have huniv : s = univ := by
      ext y; simp only [mem_univ, iff_true]; fin_cases x <;> fin_cases y
      exacts [hx, hstep 1 (hstep 2 hx), hstep 2 hx, hstep 0 hx, hx, hstep 2 (hstep 0 hx),
        hstep 0 (hstep 1 hx), hstep 1 hx, hx]
    simp [huniv]

private theorem fin3_uniformOn_singleton_zero_pos :
    0 < ProbabilityTheory.uniformOn (univ : Set (Fin 3)) {(0 : Fin 3)} := by
  rw [uniformOn_univ_fin3_singleton]; simp

private theorem fin3_uniformOn_pair_pos :
    0 < ProbabilityTheory.uniformOn (univ : Set (Fin 3)) {(0 : Fin 3), (1 : Fin 3)} :=
  lt_of_lt_of_le fin3_uniformOn_singleton_zero_pos
    (measure_mono fun _ hx ↦ by simp at hx; simp [hx])

/-- Explicit return times on `Fin 3`: $r_{\{0\}}(0) = 3$, $r_{\{0,1\}}(0) = 1$, and
$r_{\{0,1\}}(1) = 2$. -/
theorem firstReturnTimeNat_fin3Cycle_singleton_zero :
    firstReturnTimeNat fin3Cycle {(0 : Fin 3)} 0 = 3 := by
  rw [firstReturnTimeNat_eq_iff (by omega)]
  refine ⟨by decide, fun m hm1 hm3 ↦ ?_⟩; interval_cases m <;> decide

/-- Under `fin3Cycle`, the return time of $0$ to `{0, 1}` equals $1$. -/
theorem firstReturnTimeNat_fin3Cycle_pair_zero :
    firstReturnTimeNat fin3Cycle {(0 : Fin 3), (1 : Fin 3)} 0 = 1 :=
  (firstReturnTimeNat_eq_iff (by omega)).mpr ⟨by decide, fun _ hm1 hm1' ↦ by omega⟩

/-- Under `fin3Cycle`, the return time of $1$ to `{0, 1}` equals $2$. -/
theorem firstReturnTimeNat_fin3Cycle_pair_one :
    firstReturnTimeNat fin3Cycle {(0 : Fin 3), (1 : Fin 3)} 1 = 2 := by
  rw [firstReturnTimeNat_eq_iff (by omega)]
  refine ⟨by decide, fun m hm1 hm2 ↦ ?_⟩
  obtain rfl : m = 1 := by omega
  decide

/-- On `{0, 1}`, the induced first return map swaps $0$ and $1$. -/
theorem firstReturnMap_fin3Cycle_pair :
    firstReturnMap fin3Cycle {(0 : Fin 3), (1 : Fin 3)} 0 = 1 ∧
      firstReturnMap fin3Cycle {(0 : Fin 3), (1 : Fin 3)} 1 = 0 := by
  rw [firstReturnMap_def, firstReturnMap_def, firstReturnTimeNat_fin3Cycle_pair_zero,
    firstReturnTimeNat_fin3Cycle_pair_one]; decide

/-- Instantiation of classical Kac's lemma on `Fin 3` with $A = \{0\}$ ($r_A(0) = 3$). -/
theorem setIntegral_fin3Cycle_singleton_zero :
    ∫ x in {(0 : Fin 3)}, (firstReturnTimeNat fin3Cycle {(0 : Fin 3)} x : ℝ)
      ∂(ProbabilityTheory.uniformOn (univ : Set (Fin 3))) = 1 :=
  setIntegral_firstReturnTimeNat_eq_one ergodic_fin3Cycle
    (measurableSet_singleton 0) fin3_uniformOn_singleton_zero_pos

/-- Instantiation of classical Kac's lemma on `Fin 3` with $A = \{0, 1\}$ ($r_A(0) = 1$,
$r_A(1) = 2$). -/
theorem setIntegral_fin3Cycle_pair :
    ∫ x in {(0 : Fin 3), (1 : Fin 3)},
      (firstReturnTimeNat fin3Cycle {(0 : Fin 3), (1 : Fin 3)} x : ℝ)
      ∂(ProbabilityTheory.uniformOn (univ : Set (Fin 3))) = 1 :=
  setIntegral_firstReturnTimeNat_eq_one ergodic_fin3Cycle trivial fin3_uniformOn_pair_pos

/-- Conditional expectation benchmark on `Fin 3` with $A = \{0, 1\}$:
$\mathbb{E}_{\mu[\cdot \mid A]}[r_A] = 3/2$. -/
theorem integral_cond_fin3Cycle_pair :
    ∫ x, (firstReturnTimeNat fin3Cycle {(0 : Fin 3), (1 : Fin 3)} x : ℝ)
      ∂((ProbabilityTheory.uniformOn (univ : Set (Fin 3)))[|{(0 : Fin 3), (1 : Fin 3)}]) =
      3 / 2 := by
  rw [integral_cond_firstReturnTimeNat ergodic_fin3Cycle trivial fin3_uniformOn_pair_pos]
  have hpair : ({(0 : Fin 3), (1 : Fin 3)} : Set (Fin 3)) =
      (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by simp
  have huniv : (univ : Set (Fin 3)) = ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) := by simp
  rw [measureReal_def, hpair, huniv, ProbabilityTheory.uniformOn_apply_finset]
  have hcard1 : (Finset.univ ∩ {0, 1} : Finset (Fin 3)).card = 2 := by decide
  have hcard2 : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
  rw [hcard1, hcard2]; simp only [Nat.cast_ofNat, ENNReal.toReal_div]; norm_num

end Fin3Benchmark

end Papers.arxiv_2410_18488
