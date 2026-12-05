module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sun-Kai Leung, Christian Táfula,
   "Multiplicative recurrence of Möbius transformations", arXiv:2409.12936,
   https://arxiv.org/abs/2409.12936. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.UnitaryCayley
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.PNat.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Multiplicity

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.Metrizable.Basic

/-!
# Basic Definitions and Furstenberg Correspondence for Multiplicative Recurrence

This module establishes the foundational definitions, graph-theoretic reformulations, Möbius ratio
sets, Diophantine approximation sets, extended `p`-adic valuations, and Furstenberg's
correspondence principle for multiplicative recurrence of Möbius transformations, formalized in
Lean under standard Lean axioms (`arXiv:2409.12936`).

## Main declarations

* `IsMultRecurrent`: measurable multiplicative recurrence (in universe `u`) for subsets of
  `ℚ_{>0} \ {1}`.
* `IsTopMultRecurrent`: topological multiplicative recurrence via finite partitions of `ℕ+`.
* `ratioGraph`: the rational-ratio graph on `ℕ+`, with
  `isTopMultRecurrent_iff_chromaticNumber_eq_top` and `isTopMultRecurrent_of_ecliqueNum_eq_top`.
* `mobiusSet`, `mobiusGraph`, and `diophApproxSet`: Möbius transformation ratio sets, their
  associated ratio graphs, and simultaneous Diophantine approximation sets on the unit circle.
* `enatPadicValRat`: extended `p`-adic valuation on `ℚ` taking `0` to `⊤`, together with
  `not_dvd_int_lcm_iff_exists_prime_lt` in terms of `emultiplicity`.
* `IsMultRecurrent.isTopMultRecurrent`: Furstenberg correspondence principle showing that
  measurable multiplicative recurrence implies topological multiplicative recurrence.

## Source correspondence

* Section 1 (`ultimate.tex`, Introduction): definitions of measurable and topological
  multiplicative recurrence, the Möbius ratio set `R_{a,b,c,d}`, the ratio graph `G(R)`, the Möbius
  graph `G_{a,b,c,d}`, the Diophantine approximation set `A_{a,b,c,d}`, and the implication
  `(i) => (ii)` of `\label{thm:main}` (Furstenberg correspondence principle).
* Section 2 (`ultimate.tex`): extended `p`-adic valuation characterization of `a ∤ lcm(b, d)`.
-/

public section

namespace Papers.arxiv_2409_12936

open Filter Function MeasureTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology Uniformity

/-! ### Multiplicative recurrence and topological multiplicative recurrence -/

/-- A subset `R ⊆ ℚ` is a set of (measurable) multiplicative recurrence (in universe `u`) if
`R ⊆ {r > 0 | r ≠ 1}` and for every measure-preserving action of `(ℕ+, ×)` on a probability space
`(X, μ)` in `Type u` and every measurable set `B` with `μ B > 0`, there exist `m, n : ℕ+` with
`m / n ∈ R` and `μ (T m ⁻¹' B ∩ T n ⁻¹' B) > 0`. -/
def IsMultRecurrent.{u} (R : Set ℚ) : Prop :=
  R ⊆ {r : ℚ | 0 < r ∧ r ≠ 1} ∧
    ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (T : ℕ+ → X → X),
      (∀ m n : ℕ+, T (m * n) = T m ∘ T n) →
      (∀ n : ℕ+, MeasurePreserving (T n) μ μ) →
      ∀ B : Set X, MeasurableSet B → 0 < μ B →
        ∃ m n : ℕ+, (m : ℚ) / n ∈ R ∧ 0 < μ (T m ⁻¹' B ∩ T n ⁻¹' B)

lemma isMultRecurrent_def.{u} (R : Set ℚ) :
    IsMultRecurrent.{u} R ↔
      R ⊆ {r : ℚ | 0 < r ∧ r ≠ 1} ∧
        ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
          (T : ℕ+ → X → X),
          (∀ m n : ℕ+, T (m * n) = T m ∘ T n) →
          (∀ n : ℕ+, MeasurePreserving (T n) μ μ) →
          ∀ B : Set X, MeasurableSet B → 0 < μ B →
            ∃ m n : ℕ+, (m : ℚ) / n ∈ R ∧ 0 < μ (T m ⁻¹' B ∩ T n ⁻¹' B) := by
  rfl

lemma isMultRecurrent_iff.{u} (R : Set ℚ) :
    IsMultRecurrent.{u} R ↔
      R ⊆ {r : ℚ | 0 < r ∧ r ≠ 1} ∧
        ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
          (T : ℕ+ → X → X),
          (∀ m n : ℕ+, T (m * n) = T m ∘ T n) →
          (∀ n : ℕ+, MeasurePreserving (T n) μ μ) →
          ∀ B : Set X, MeasurableSet B → 0 < μ B →
            ∃ m n : ℕ+, (m : ℚ) / n ∈ R ∧ 0 < μ (T m ⁻¹' B ∩ T n ⁻¹' B) := by
  rfl

lemma isMultRecurrent_mono.{u} {R₁ R₂ : Set ℚ} (hsub : R₁ ⊆ R₂)
    (hR₂ : R₂ ⊆ {r : ℚ | 0 < r ∧ r ≠ 1}) (hrec : IsMultRecurrent.{u} R₁) :
    IsMultRecurrent.{u} R₂ := by
  refine ⟨hR₂, fun {X} [MeasurableSpace X] μ [IsProbabilityMeasure μ]
      T hTmul hTmp B hB hBpos ↦ ?_⟩
  obtain ⟨m, n, hm, hμ⟩ := hrec.2 μ T hTmul hTmp B hB hBpos
  exact ⟨m, n, hsub hm, hμ⟩

/-- The empty set is not a set of measurable multiplicative recurrence. -/
theorem not_isMultRecurrent_empty.{u} : ¬IsMultRecurrent.{u} (∅ : Set ℚ) := by
  intro h
  obtain ⟨m, n, hm, -⟩ := h.2 (Measure.dirac (PUnit.unit : PUnit.{u + 1})) (fun _ x ↦ x)
    (fun _ _ ↦ rfl) (fun _ ↦ MeasurePreserving.id _) Set.univ MeasurableSet.univ (by simp)
  exact hm

/-- A subset `R ⊆ ℚ` is a set of topological multiplicative recurrence if `R ⊆ {r > 0 | r ≠ 1}`
and for every finite partition of `ℕ+` into `s` pairwise disjoint sets `C i`, some part `C i`
contains `m, n` with `(m : ℚ) / n ∈ R`. -/
def IsTopMultRecurrent (R : Set ℚ) : Prop :=
  R ⊆ {r : ℚ | 0 < r ∧ r ≠ 1} ∧
    ∀ (s : ℕ) (C : Fin s → Set ℕ+),
      Pairwise (Disjoint on C) → (⋃ i, C i) = Set.univ →
      ∃ i : Fin s, ∃ m n : ℕ+, m ∈ C i ∧ n ∈ C i ∧ (m : ℚ) / n ∈ R

lemma isTopMultRecurrent_def (R : Set ℚ) :
    IsTopMultRecurrent R ↔
      R ⊆ {r : ℚ | 0 < r ∧ r ≠ 1} ∧
        ∀ (s : ℕ) (C : Fin s → Set ℕ+),
          Pairwise (Disjoint on C) → (⋃ i, C i) = Set.univ →
          ∃ i : Fin s, ∃ m n : ℕ+, m ∈ C i ∧ n ∈ C i ∧ (m : ℚ) / n ∈ R := by
  rfl

lemma isTopMultRecurrent_iff (R : Set ℚ) :
    IsTopMultRecurrent R ↔
      R ⊆ {r : ℚ | 0 < r ∧ r ≠ 1} ∧
        ∀ (s : ℕ) (C : Fin s → Set ℕ+),
          Pairwise (Disjoint on C) → (⋃ i, C i) = Set.univ →
          ∃ i : Fin s, ∃ m n : ℕ+, m ∈ C i ∧ n ∈ C i ∧ (m : ℚ) / n ∈ R := by
  rfl

/-- Topological multiplicative recurrence is equivalent to the non-existence of a
monochromatic-ratio-free finite coloring of `ℕ+`. -/
theorem isTopMultRecurrent_iff_coloring (R : Set ℚ) :
    IsTopMultRecurrent R ↔
      R ⊆ {r : ℚ | 0 < r ∧ r ≠ 1} ∧
        ∀ (s : ℕ) (c : ℕ+ → Fin s), ∃ m n : ℕ+, c m = c n ∧ (m : ℚ) / n ∈ R := by
  constructor
  · rintro ⟨hR, hpart⟩
    refine ⟨hR, fun s c ↦ ?_⟩
    have hdisj : Pairwise (Disjoint on fun i : Fin s ↦ {n : ℕ+ | c n = i}) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro n hni hnj
      exact hij (hni.symm.trans hnj)
    have huniv : (⋃ i : Fin s, {n : ℕ+ | c n = i}) = Set.univ := by
      ext n
      simp
    obtain ⟨i, m, n, hm, hn, hmn⟩ := hpart s (fun i ↦ {n : ℕ+ | c n = i}) hdisj huniv
    exact ⟨m, n, hm.trans hn.symm, hmn⟩
  · rintro ⟨hR, hcol⟩
    refine ⟨hR, fun s C hdisj huniv ↦ ?_⟩
    classical
    have hmem : ∀ n : ℕ+, ∃ i : Fin s, n ∈ C i := fun n ↦ by
      have hn : n ∈ ⋃ i : Fin s, C i := huniv ▸ Set.mem_univ n
      exact Set.mem_iUnion.mp hn
    let c : ℕ+ → Fin s := fun n ↦ (hmem n).choose
    obtain ⟨m, n, hcmn, hmn⟩ := hcol s c
    refine ⟨c m, m, n, (hmem m).choose_spec, hcmn ▸ (hmem n).choose_spec, hmn⟩

lemma isTopMultRecurrent_mono {R₁ R₂ : Set ℚ} (hsub : R₁ ⊆ R₂)
    (hR₂ : R₂ ⊆ {r : ℚ | 0 < r ∧ r ≠ 1}) (hrec : IsTopMultRecurrent R₁) :
    IsTopMultRecurrent R₂ := by
  refine ⟨hR₂, fun s C hdisj huniv ↦ ?_⟩
  obtain ⟨i, m, n, hm, hn, hmn⟩ := hrec.2 s C hdisj huniv
  exact ⟨i, m, n, hm, hn, hsub hmn⟩

/-- The empty set is not a set of topological multiplicative recurrence. -/
theorem not_isTopMultRecurrent_empty : ¬IsTopMultRecurrent (∅ : Set ℚ) := by
  intro h
  have hpart := (isTopMultRecurrent_iff_coloring ∅).mp h
  obtain ⟨m, n, -, hm⟩ := hpart.2 1 (fun _ ↦ 0)
  exact hm

/-! ### Ratio graph, chromatic number, and infinite clique number -/

/-- The ratio graph `G(R)` on `ℕ+`, where distinct vertices `m ≠ n` are adjacent iff
`m / n ∈ R` or `n / m ∈ R`. -/
def ratioGraph (R : Set ℚ) : SimpleGraph ℕ+ where
  Adj m n := m ≠ n ∧ ((m : ℚ) / n ∈ R ∨ (n : ℚ) / m ∈ R)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
lemma ratioGraph_adj (R : Set ℚ) (m n : ℕ+) :
    (ratioGraph R).Adj m n ↔ m ≠ n ∧ ((m : ℚ) / n ∈ R ∨ (n : ℚ) / m ∈ R) := by
  rfl

lemma ratioGraph_adj_of_mem {R : Set ℚ} (hR : (1 : ℚ) ∉ R) {m n : ℕ+}
    (h : (m : ℚ) / n ∈ R) : (ratioGraph R).Adj m n := by
  refine ⟨fun hmn ↦ hR ?_, Or.inl h⟩
  subst hmn
  simpa using h

@[gcongr]
lemma ratioGraph_mono {R₁ R₂ : Set ℚ} (h : R₁ ⊆ R₂) : ratioGraph R₁ ≤ ratioGraph R₂ :=
  fun _ _ hmn ↦ ⟨hmn.1, hmn.2.elim (fun h1 ↦ Or.inl (h h1)) (fun h2 ↦ Or.inr (h h2))⟩

/-- A subset `R ⊆ ℚ_{>0} \ {1}` is a set of topological multiplicative recurrence if and only if
its ratio graph `ratioGraph R` has infinite chromatic number. -/
theorem isTopMultRecurrent_iff_chromaticNumber_eq_top {R : Set ℚ}
    (hR : R ⊆ {r : ℚ | 0 < r ∧ r ≠ 1}) :
    IsTopMultRecurrent R ↔ (ratioGraph R).chromaticNumber = ⊤ := by
  have h1 : (1 : ℚ) ∉ R := fun h1R ↦ (hR h1R).2 rfl
  rw [isTopMultRecurrent_iff_coloring]
  constructor
  · rintro ⟨-, hcol⟩
    by_contra hne
    obtain ⟨s, ⟨C⟩⟩ := SimpleGraph.chromaticNumber_ne_top_iff_exists.mp hne
    obtain ⟨m, n, hcmn, hmn⟩ := hcol s C
    exact C.valid (ratioGraph_adj_of_mem h1 hmn) hcmn
  · intro htop
    refine ⟨hR, fun s c ↦ ?_⟩
    by_contra! hno
    have hcol : (ratioGraph R).Colorable s := by
      refine ⟨SimpleGraph.Coloring.mk c ?_⟩
      intro m n hadj hc
      rcases hadj.2 with hmn | hnm
      · exact hno m n hc hmn
      · exact hno n m hc.symm hnm
    have hle := hcol.chromaticNumber_le
    rw [htop] at hle
    exact (ENat.natCast_lt_top s).not_ge hle

/-- An extended clique number `G.ecliqueNum = ⊤` is equivalent to the existence of an `n`-clique
for every `n : ℕ`. -/
theorem ecliqueNum_eq_top_iff_forall_exists_isNClique {V : Type*} (G : SimpleGraph V) :
    G.ecliqueNum = ⊤ ↔ ∀ k : ℕ, ∃ s : Finset V, G.IsNClique k s := by
  constructor
  · intro htop k
    rw [← SimpleGraph.natCast_le_ecliqueNum_iff, htop]
    exact le_top
  · intro hall
    rw [eq_top_iff, ← ENat.forall_natCast_le_iff_le]
    intro k _
    exact SimpleGraph.natCast_le_ecliqueNum_iff.mpr (hall k)

/-- If `G.ecliqueNum = ⊤`, then `G.chromaticNumber = ⊤`. -/
theorem chromaticNumber_eq_top_of_ecliqueNum_eq_top {V : Type*} {G : SimpleGraph V}
    (hG : G.ecliqueNum = ⊤) : G.chromaticNumber = ⊤ := by
  by_contra hne
  obtain ⟨n, hn⟩ := SimpleGraph.chromaticNumber_ne_top_iff_exists.mp hne
  obtain ⟨s, hs⟩ := (ecliqueNum_eq_top_iff_forall_exists_isNClique G).mp hG (n + 1)
  exact hs.not_cliqueFree (hn.cliqueFree (Nat.lt_succ_self n))

/-- If `R ⊆ ℚ_{>0} \ {1}` and `(ratioGraph R).ecliqueNum = ⊤`, then `R` is a set of topological
multiplicative recurrence. -/
theorem isTopMultRecurrent_of_ecliqueNum_eq_top {R : Set ℚ}
    (hR : R ⊆ {r : ℚ | 0 < r ∧ r ≠ 1}) (hω : (ratioGraph R).ecliqueNum = ⊤) :
    IsTopMultRecurrent R :=
  (isTopMultRecurrent_iff_chromaticNumber_eq_top hR).mpr
    (chromaticNumber_eq_top_of_ecliqueNum_eq_top hω)

/-! ### Möbius ratio sets, Möbius graphs, and Diophantine approximation sets -/

/-- The Möbius ratio set `R_{a,b,c,d}` of positive non-unit rational values
`(a * n + b) / (c * n + d)` as `n` ranges over `ℕ+`. -/
def mobiusSet (a : ℕ+) (b : ℤ) (c : ℕ+) (d : ℤ) : Set ℚ :=
  {r : ℚ | 0 < r ∧ r ≠ 1 ∧ ∃ n : ℕ+, r = ((a : ℚ) * n + b) / ((c : ℚ) * n + d)}

lemma mobiusSet_def (a : ℕ+) (b : ℤ) (c : ℕ+) (d : ℤ) :
    mobiusSet a b c d =
      {r : ℚ | 0 < r ∧ r ≠ 1 ∧ ∃ n : ℕ+, r = ((a : ℚ) * n + b) / ((c : ℚ) * n + d)} := by
  rfl

@[simp]
lemma mem_mobiusSet_iff_exists (a : ℕ+) (b : ℤ) (c : ℕ+) (d : ℤ) (r : ℚ) :
    r ∈ mobiusSet a b c d ↔
      0 < r ∧ r ≠ 1 ∧ ∃ n : ℕ+, r = ((a : ℚ) * n + b) / ((c : ℚ) * n + d) := by
  rfl

lemma mem_mobiusSet_iff (a : ℕ+) (b : ℤ) (c : ℕ+) (d : ℤ) (r : ℚ) :
    r ∈ mobiusSet a b c d ↔
      0 < r ∧ r ≠ 1 ∧
        ∃ n : ℕ+, (c : ℤ) * n + d ≠ 0 ∧ r = ((a : ℚ) * n + b) / ((c : ℚ) * n + d) := by
  constructor
  · rintro ⟨hr0, hr1, n, rfl⟩
    refine ⟨hr0, hr1, n, ?_, rfl⟩
    intro hden
    have hdenQ : (c : ℚ) * n + d = 0 := by exact_mod_cast hden
    rw [hdenQ, div_zero] at hr0
    exact lt_irrefl 0 hr0
  · rintro ⟨hr0, hr1, n, -, hr⟩
    exact ⟨hr0, hr1, n, hr⟩

lemma mobiusSet_subset (a : ℕ+) (b : ℤ) (c : ℕ+) (d : ℤ) :
    mobiusSet a b c d ⊆ {r : ℚ | 0 < r ∧ r ≠ 1} := by
  intro _ hr
  exact ⟨hr.1, hr.2.1⟩

/-- The Möbius ratio set `mobiusSet a b c d` is non-empty if and only if `a ≠ c` or `b ≠ d`. -/
theorem mobiusSet_nonempty_iff (a c : ℕ+) (b d : ℤ) :
    (mobiusSet a b c d).Nonempty ↔ a ≠ c ∨ b ≠ d := by
  constructor
  · rintro ⟨r, hr0, hr1, n, hr⟩
    by_contra! h
    rcases h with ⟨rfl, rfl⟩
    by_cases hden : (a : ℚ) * n + b = 0
    · rw [hr, hden, zero_div] at hr0
      exact lt_irrefl 0 hr0
    · rw [hr, div_self hden] at hr1
      exact hr1 rfl
  · intro hne
    let K : ℕ := b.natAbs + d.natAbs + 1
    have hKpos : 0 < K := Nat.succ_pos _
    have hnum_pos : (0 : ℤ) < (a : ℤ) * K + b := by
      have ha : (1 : ℤ) ≤ a := by exact_mod_cast a.pos
      have hb : -(b.natAbs : ℤ) ≤ b := by omega
      have hKa : (K : ℤ) ≤ (a : ℤ) * K := le_mul_of_one_le_left (by positivity) ha
      linarith [show (b.natAbs : ℤ) < K by omega]
    have hden_pos : (0 : ℤ) < (c : ℤ) * K + d := by
      have hc : (1 : ℤ) ≤ c := by exact_mod_cast c.pos
      have hd : -(d.natAbs : ℤ) ≤ d := by omega
      have hKc : (K : ℤ) ≤ (c : ℤ) * K := le_mul_of_one_le_left (by positivity) hc
      linarith [show (d.natAbs : ℤ) < K by omega]
    have hdistinct : ∃ n : ℕ+, n ≥ ⟨K, hKpos⟩ ∧ (a : ℤ) * n + b ≠ (c : ℤ) * n + d := by
      by_cases hac : (a : ℤ) = c
      · have hbd : b ≠ d := by
          rcases hne with h | h
          · exact False.elim (h (PNat.coe_injective (by exact_mod_cast hac)))
          · exact h
        refine ⟨⟨K, hKpos⟩, le_rfl, fun heq ↦ hbd ?_⟩
        rw [hac] at heq
        omega
      · let nval : ℕ := K + (b - d).natAbs + 1
        refine ⟨⟨nval, by omega⟩, by change K ≤ nval; omega, fun heq ↦ ?_⟩
        have heq' : ((a : ℤ) - c) * (nval : ℤ) = d - b := by
          have : (a : ℤ) * nval + b = c * nval + d := by simpa using heq
          linarith
        have h1 : (nval : ℤ) ≤ |((a : ℤ) - c) * (nval : ℤ)| := by
          rw [abs_mul]
          have hne_ac : (1 : ℤ) ≤ |(a : ℤ) - c| := abs_pos.mpr (sub_ne_zero.mpr hac)
          have hn_nonneg : (0 : ℤ) ≤ |(nval : ℤ)| := abs_nonneg _
          calc (nval : ℤ) = 1 * |(nval : ℤ)| := by rw [one_mul, abs_of_nonneg (by positivity)]
            _ ≤ |(a : ℤ) - c| * |(nval : ℤ)| := mul_le_mul_of_nonneg_right hne_ac hn_nonneg
        rw [heq'] at h1
        have h2 : |d - b| = ((b - d).natAbs : ℤ) := by
          rw [abs_sub_comm]
          exact Int.abs_eq_natAbs _
        omega
    obtain ⟨n, hnK, hne_val⟩ := hdistinct
    have hnum_n : (0 : ℤ) < (a : ℤ) * n + b := by
      have ha : (0 : ℤ) < a := by exact_mod_cast a.pos
      have hnK' : (K : ℤ) ≤ (n : ℤ) := by exact_mod_cast hnK
      nlinarith
    have hden_n : (0 : ℤ) < (c : ℤ) * n + d := by
      have hc : (0 : ℤ) < c := by exact_mod_cast c.pos
      have hnK' : (K : ℤ) ≤ (n : ℤ) := by exact_mod_cast hnK
      nlinarith
    have hnumQ : (0 : ℚ) < (a : ℚ) * n + b := by exact_mod_cast hnum_n
    have hdenQ : (0 : ℚ) < (c : ℚ) * n + d := by exact_mod_cast hden_n
    refine ⟨((a : ℚ) * n + b) / ((c : ℚ) * n + d), div_pos hnumQ hdenQ, fun heq ↦ hne_val ?_,
      n, rfl⟩
    rw [div_eq_one_iff_eq hdenQ.ne'] at heq
    exact_mod_cast heq

/-- The Möbius graph `G_{a,b,c,d} := G(R_{a,b,c,d})` on `ℕ+`. -/
def mobiusGraph (a : ℕ+) (b : ℤ) (c : ℕ+) (d : ℤ) : SimpleGraph ℕ+ :=
  ratioGraph (mobiusSet a b c d)

lemma mobiusGraph_def (a : ℕ+) (b : ℤ) (c : ℕ+) (d : ℤ) :
    mobiusGraph a b c d = ratioGraph (mobiusSet a b c d) := by
  rfl

@[simp, grind =]
lemma mobiusGraph_adj (a : ℕ+) (b : ℤ) (c : ℕ+) (d : ℤ) (m n : ℕ+) :
    (mobiusGraph a b c d).Adj m n ↔
      m ≠ n ∧ ((m : ℚ) / n ∈ mobiusSet a b c d ∨ (n : ℚ) / m ∈ mobiusSet a b c d) := by
  rfl

private lemma inv_mem_mobiusSet_swap (a : ℕ+) (b d : ℤ) {r : ℚ}
    (hr : r ∈ mobiusSet a b a d) : r⁻¹ ∈ mobiusSet a d a b := by
  rcases hr with ⟨hr0, hr1, n, rfl⟩
  refine ⟨inv_pos.mpr hr0, fun hinv ↦ hr1 (inv_eq_one.mp hinv), n, ?_⟩
  rw [inv_div]

/-- Swapping `b` and `d` leaves `mobiusGraph a b a d` invariant. -/
theorem mobiusGraph_swap_bd (a : ℕ+) (b d : ℤ) :
    mobiusGraph a b a d = mobiusGraph a d a b := by
  ext m n
  simp only [mobiusGraph_adj, and_congr_right_iff]
  intro _
  constructor
  · rintro (h | h)
    · exact Or.inr (by simpa [inv_div] using inv_mem_mobiusSet_swap a b d h)
    · exact Or.inl (by simpa [inv_div] using inv_mem_mobiusSet_swap a b d h)
  · rintro (h | h)
    · exact Or.inr (by simpa [inv_div] using inv_mem_mobiusSet_swap a d b h)
    · exact Or.inl (by simpa [inv_div] using inv_mem_mobiusSet_swap a d b h)

private lemma mobiusSet_mul_left (g a : ℕ+) (b : ℤ) (c : ℕ+) (d : ℤ) :
    mobiusSet (g * a) ((g : ℤ) * b) (g * c) ((g : ℤ) * d) = mobiusSet a b c d := by
  ext r
  simp only [mobiusSet, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun n ↦ ?_
  have hg : (g : ℚ) ≠ 0 := by exact_mod_cast g.ne_zero
  have heq :
      ((↑(g * a) : ℚ) * n + ↑((g : ℤ) * b)) / ((↑(g * c) : ℚ) * n + ↑((g : ℤ) * d)) =
        ((a : ℚ) * n + b) / ((c : ℚ) * n + d) := by
    push_cast
    calc ((g : ℚ) * a * n + (g : ℚ) * b) / ((g : ℚ) * c * n + (g : ℚ) * d)
        = ((g : ℚ) * ((a : ℚ) * n + b)) / ((g : ℚ) * ((c : ℚ) * n + d)) := by ring
      _ = ((a : ℚ) * n + b) / ((c : ℚ) * n + d) := mul_div_mul_left _ _ hg
  rw [heq]

/-- Scaling all four Möbius parameters by a positive integer `g` leaves `mobiusGraph` invariant. -/
theorem mobiusGraph_mul_left (g a : ℕ+) (b : ℤ) (c : ℕ+) (d : ℤ) :
    mobiusGraph (g * a) ((g : ℤ) * b) (g * c) ((g : ℤ) * d) = mobiusGraph a b c d := by
  simp only [mobiusGraph, mobiusSet_mul_left]

/-- Scaling `(a, b, a, d)` by a positive integer `g` leaves `mobiusGraph` invariant. -/
theorem mobiusGraph_div_gcd (a g : ℕ+) (b d : ℤ) :
    mobiusGraph (g * a) ((g : ℤ) * b) (g * a) ((g : ℤ) * d) = mobiusGraph a b a d :=
  mobiusGraph_mul_left g a b a d

/-- The simultaneous Diophantine approximation set `A_{a,b,c,d}(f₁, …, fᵣ; ε)` consisting of
positive integers `n` for which `a * n + b > 0`, `c * n + d > 0`, and
`‖f j (a * n + b) - f j (c * n + d)‖ < ε` for all `j : Fin r`. -/
def diophApproxSet (a : ℕ+) (b : ℤ) (c : ℕ+) (d : ℤ) {r : ℕ+}
    (f : Fin r → (ℕ+ →* Circle)) (ε : ℝ) : Set ℕ :=
  {n : ℕ | 0 < n ∧
    ∃ (h1 : 0 < (a : ℤ) * n + b) (h2 : 0 < (c : ℤ) * n + d),
      ∀ j : Fin r,
        ‖((f j ⟨((a : ℤ) * n + b).toNat, by omega⟩ : Circle) : ℂ) -
          ((f j ⟨((c : ℤ) * n + d).toNat, by omega⟩ : Circle) : ℂ)‖ < ε}

lemma diophApproxSet_def (a : ℕ+) (b : ℤ) (c : ℕ+) (d : ℤ) {r : ℕ+}
    (f : Fin r → (ℕ+ →* Circle)) (ε : ℝ) :
    diophApproxSet a b c d f ε =
      {n : ℕ | 0 < n ∧
        ∃ (h1 : 0 < (a : ℤ) * n + b) (h2 : 0 < (c : ℤ) * n + d),
          ∀ j : Fin r,
            ‖((f j ⟨((a : ℤ) * n + b).toNat, by omega⟩ : Circle) : ℂ) -
              ((f j ⟨((c : ℤ) * n + d).toNat, by omega⟩ : Circle) : ℂ)‖ < ε} := by
  rfl

@[simp]
lemma mem_diophApproxSet_iff (a : ℕ+) (b : ℤ) (c : ℕ+) (d : ℤ) {r : ℕ+}
    (f : Fin r → (ℕ+ →* Circle)) (ε : ℝ) (n : ℕ) :
    n ∈ diophApproxSet a b c d f ε ↔
      0 < n ∧
        ∃ (h1 : 0 < (a : ℤ) * n + b) (h2 : 0 < (c : ℤ) * n + d),
          ∀ j : Fin r,
            ‖((f j ⟨((a : ℤ) * n + b).toNat, by omega⟩ : Circle) : ℂ) -
              ((f j ⟨((c : ℤ) * n + d).toNat, by omega⟩ : Circle) : ℂ)‖ < ε := by
  rfl

lemma diophApproxSet_mono_eps (a : ℕ+) (b : ℤ) (c : ℕ+) (d : ℤ) {r : ℕ+}
    (f : Fin r → (ℕ+ →* Circle)) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    diophApproxSet a b c d f ε₁ ⊆ diophApproxSet a b c d f ε₂ := by
  intro n hn
  rcases hn with ⟨hn0, h1, h2, hlt⟩
  exact ⟨hn0, h1, h2, fun j ↦ (hlt j).trans_le hε⟩

lemma diophApproxSet_pos_subset (a : ℕ+) (b : ℤ) (c : ℕ+) (d : ℤ) {r : ℕ+}
    (f : Fin r → (ℕ+ →* Circle)) (ε : ℝ) {n : ℕ} (hn : n ∈ diophApproxSet a b c d f ε) :
    0 < n := by
  exact hn.1

/-! ### Extended `p`-adic valuations on `ℤ` and `ℚ` -/

/-- For a prime `p` and nonzero `z : ℤ`, `emultiplicity (p : ℤ) z` agrees with
`(padicValInt p z : ℕ∞)`. -/
theorem emultiplicity_int_of_ne_zero {p : ℕ} (hp : p.Prime) {z : ℤ} (hz : z ≠ 0) :
    emultiplicity (p : ℤ) z = (padicValInt p z : ℕ∞) := by
  have : Fact p.Prime := ⟨hp⟩
  have hfin : FiniteMultiplicity p z.natAbs :=
    Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, Int.natAbs_pos.mpr hz⟩
  rw [← Int.emultiplicity_natAbs, hfin.emultiplicity_eq_multiplicity, padicValInt,
    ← Nat.padicValNat_def]

/-- The extended `p`-adic valuation on `ℚ`, taking `0` to `⊤` and `q ≠ 0` to
`(padicValRat p q : WithTop ℤ)`. -/
noncomputable def enatPadicValRat (p : ℕ) (q : ℚ) : WithTop ℤ :=
  if q = 0 then ⊤ else (padicValRat p q : WithTop ℤ)

@[simp]
lemma enatPadicValRat_zero (p : ℕ) : enatPadicValRat p 0 = ⊤ := by
  simp [enatPadicValRat]

lemma enatPadicValRat_of_ne_zero (p : ℕ) {q : ℚ} (hq : q ≠ 0) :
    enatPadicValRat p q = (padicValRat p q : WithTop ℤ) := by
  simp [enatPadicValRat, hq]

lemma enatPadicValRat_intCast (p : ℕ) (z : ℤ) :
    enatPadicValRat p (z : ℚ) = if z = 0 then ⊤ else (padicValInt p z : WithTop ℤ) := by
  simp [enatPadicValRat]

/-- Extended `p`-adic valuation of a product in `ℚ`. -/
theorem enatPadicValRat_mul (p : ℕ) [Fact p.Prime] (q r : ℚ) :
    enatPadicValRat p (q * r) = enatPadicValRat p q + enatPadicValRat p r := by
  by_cases hq : q = 0
  · subst hq
    simp
  by_cases hr : r = 0
  · subst hr
    simp
  rw [enatPadicValRat_of_ne_zero p (mul_ne_zero hq hr),
    enatPadicValRat_of_ne_zero p hq, enatPadicValRat_of_ne_zero p hr,
    ← WithTop.coe_add, padicValRat.mul hq hr]

/-- Extended `p`-adic valuation of an inverse in `ℚ`. -/
theorem enatPadicValRat_inv (p : ℕ) [Fact p.Prime] (q : ℚ) :
    enatPadicValRat p q⁻¹ = WithTop.map Neg.neg (enatPadicValRat p q) := by
  by_cases hq : q = 0
  · subst hq
    simp
  rw [enatPadicValRat_of_ne_zero p (inv_ne_zero hq), enatPadicValRat_of_ne_zero p hq,
    WithTop.map_coe, padicValRat.inv]

/-- Extended `p`-adic valuation of a quotient of nonzero rationals. -/
theorem enatPadicValRat_div (p : ℕ) [Fact p.Prime] {q r : ℚ} (hq : q ≠ 0) (hr : r ≠ 0) :
    enatPadicValRat p (q / r) = ((padicValRat p q - padicValRat p r : ℤ) : WithTop ℤ) := by
  rw [enatPadicValRat_of_ne_zero p (div_ne_zero hq hr), padicValRat.div hq hr]

/-- For `a : ℕ+` and `b, d : ℤ`, `a ∤ lcm(b, d)` if and only if there exists a prime `p` such that
`max(v_p(b), v_p(d)) < v_p(a)` in `ℕ∞` (via `emultiplicity`). -/
theorem not_dvd_int_lcm_iff_exists_prime_lt (a : ℕ+) (b d : ℤ) :
    ¬((a : ℤ) ∣ (Int.lcm b d : ℤ)) ↔
      ∃ p : ℕ, p.Prime ∧
        max (emultiplicity (p : ℤ) b) (emultiplicity (p : ℤ) d) <
          emultiplicity (p : ℤ) (a : ℤ) := by
  by_cases hb : b = 0
  · subst hb
    simp
  by_cases hd : d = 0
  · subst hd
    simp
  have hb_nat : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb
  have hd_nat : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd
  have hlcm_nat : Nat.lcm b.natAbs d.natAbs ≠ 0 := Nat.lcm_ne_zero hb_nat hd_nat
  have ha_nat : (a : ℕ) ≠ 0 := a.ne_zero
  have ha_int : (a : ℤ) ≠ 0 := by exact_mod_cast a.ne_zero
  rw [Int.lcm_def, Int.natCast_dvd_natCast]
  rw [← Nat.factorization_prime_le_iff_dvd ha_nat hlcm_nat]
  push Not
  constructor
  · rintro ⟨p, hp, hlt⟩
    refine ⟨p, hp, ?_⟩
    rw [emultiplicity_int_of_ne_zero hp hb, emultiplicity_int_of_ne_zero hp hd,
      emultiplicity_int_of_ne_zero hp ha_int]
    rw [Nat.factorization_lcm hb_nat hd_nat, Finsupp.sup_apply] at hlt
    rw [max_lt_iff, Nat.cast_lt, Nat.cast_lt]
    rw [padicValInt, padicValInt, padicValInt, Int.natAbs_natCast,
      ← Nat.factorization_def _ hp, ← Nat.factorization_def _ hp,
      ← Nat.factorization_def _ hp]
    exact sup_lt_iff.mp hlt
  · rintro ⟨p, hp, hlt⟩
    refine ⟨p, hp, ?_⟩
    rw [emultiplicity_int_of_ne_zero hp hb, emultiplicity_int_of_ne_zero hp hd,
      emultiplicity_int_of_ne_zero hp ha_int] at hlt
    rw [Nat.factorization_lcm hb_nat hd_nat, Finsupp.sup_apply]
    rw [max_lt_iff, Nat.cast_lt, Nat.cast_lt] at hlt
    rw [padicValInt, padicValInt, padicValInt, Int.natAbs_natCast,
      ← Nat.factorization_def _ hp, ← Nat.factorization_def _ hp,
      ← Nat.factorization_def _ hp] at hlt
    exact sup_lt_iff.mpr hlt

/-! ### Furstenberg correspondence principle -/

section Furstenberg

private def multShift.{u} {s : ℕ} (k : ℕ+) (x : ℕ+ → ULift.{u} (Fin s)) :
    ℕ+ → ULift.{u} (Fin s) :=
  fun n ↦ x (k * n)

private lemma continuous_multShift.{u} {s : ℕ} (k : ℕ+) :
    Continuous (multShift.{u} (s := s) k) :=
  continuous_pi fun n ↦ continuous_apply (k * n)

private lemma multShift_mul.{u} {s : ℕ} (m n : ℕ+) :
    multShift.{u} (s := s) (m * n) = multShift.{u} m ∘ multShift.{u} n := by
  funext x r
  simp only [multShift, Function.comp_apply]
  congr 1
  rw [mul_comm m n, mul_assoc]

private lemma multShift_one.{u} {s : ℕ} :
    multShift.{u} (s := s) 1 = id := by
  funext x r
  simp [multShift]

private def primeFinset (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 2)).filter Nat.Prime

private abbrev ExpVec (N : ℕ) : Type :=
  ∀ _p : primeFinset N, Fin (N + 1)

private def expPowProd (N : ℕ) (e : ExpVec N) : ℕ+ :=
  ⟨∏ p : primeFinset N, (p.1 ^ (e p).1),
    Finset.prod_pos fun p _ ↦ pow_pos (Finset.mem_filter.mp p.2).2.pos _⟩

private lemma expPowProd_update_succ (N : ℕ) (q' : primeFinset N) (qPN : ℕ+)
    (hqPN : (qPN : ℕ) = q'.1) (e : ExpVec N) (he : (e q').1 < N) :
    expPowProd N (Function.update e q' ⟨(e q').1 + 1, Nat.succ_lt_succ he⟩) =
      qPN * expPowProd N e := by
  apply PNat.coe_injective
  change ∏ p : primeFinset N,
      p.1 ^ (Function.update e q' ⟨(e q').1 + 1, Nat.succ_lt_succ he⟩ p).1 =
    (qPN : ℕ) * ∏ p : primeFinset N, p.1 ^ (e p).1
  rw [hqPN, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q'),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q')]
  have hrest :
      ∏ p ∈ Finset.univ.erase q',
          p.1 ^ (Function.update e q' ⟨(e q').1 + 1, Nat.succ_lt_succ he⟩ p).1 =
        ∏ p ∈ Finset.univ.erase q', p.1 ^ (e p).1 := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hp)]
  rw [hrest, Function.update_self]
  change q'.1 ^ ((e q').1 + 1) * _ = q'.1 * (q'.1 ^ (e q').1 * _)
  rw [pow_succ', mul_assoc]

private lemma expVec_split_equiv (N : ℕ) (q' : primeFinset N) :
    Nonempty (ExpVec N ≃ Fin (N + 1) × {e : ExpVec N // e q' = 0}) := by
  refine ⟨⟨fun e ↦ (e q', ⟨Function.update e q' 0, Function.update_self _ _ _⟩),
    fun p ↦ Function.update p.2.1 q' p.1, fun e ↦ ?_, fun p ↦ ?_⟩⟩
  · ext r
    by_cases hr : r = q'
    · subst hr; simp
    · simp [hr]
  · ext1
    · simp
    · ext r
      by_cases hr : r = q'
      · subst hr; simp [p.2.2]
      · simp [hr]

private lemma card_expVec_eq_zero (N : ℕ) (q' : primeFinset N) :
    (N + 1) * Fintype.card {e : ExpVec N // e q' = 0} = Fintype.card (ExpVec N) := by
  obtain ⟨e⟩ := expVec_split_equiv N q'
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]

private lemma card_expVec_eq_N (N : ℕ) (q' : primeFinset N) :
    Fintype.card {e : ExpVec N // (e q').1 = N} = Fintype.card {e : ExpVec N // e q' = 0} := by
  refine Fintype.card_congr ⟨fun e ↦ ⟨Function.update e.1 q' 0, Function.update_self _ _ _⟩,
    fun e ↦ ⟨Function.update e.1 q' ⟨N, Nat.lt_succ_self N⟩, by simp⟩,
    fun e ↦ ?_, fun e ↦ ?_⟩
  · ext r
    dsimp only
    by_cases hr : r = q'
    · subst hr
      rw [Function.update_self]
      exact e.2.symm
    · simp [hr]
  · ext r
    dsimp only
    by_cases hr : r = q'
    · rw [hr, Function.update_self, e.2]
    · simp [hr]

private def stepUpEquiv (N : ℕ) (q' : primeFinset N) :
    {e : ExpVec N // (e q').1 < N} ≃ {e : ExpVec N // 0 < (e q').1} where
  toFun e := ⟨Function.update e.1 q' ⟨(e.1 q').1 + 1, by omega⟩, by simp⟩
  invFun e :=
    ⟨Function.update e.1 q' ⟨(e.1 q').1 - 1, by omega⟩, by simp; have := (e.1 q').2; omega⟩
  left_inv e := by
    ext r
    dsimp only
    by_cases hr : r = q'
    · rw [hr]; simp
    · simp [hr]
  right_inv e := by
    ext r
    dsimp only
    by_cases hr : r = q'
    · rw [hr]
      have hpos : 0 < (e.1 q').1 := e.2
      simp
      omega
    · simp [hr]

private noncomputable def avgShiftMeasure.{u} {s : ℕ} (c : ℕ+ → ULift.{u} (Fin s)) (N : ℕ) :
    ProbabilityMeasure (ℕ+ → ULift.{u} (Fin s)) :=
  let w : ℝ≥0∞ := (Fintype.card (ExpVec N) : ℝ≥0∞)⁻¹
  let μ : Measure (ℕ+ → ULift.{u} (Fin s)) :=
    w • ∑ e : ExpVec N, Measure.dirac (multShift.{u} (expPowProd N e) c)
  ⟨μ, ⟨by
    have hcard_pos : 0 < Fintype.card (ExpVec N) := Fintype.card_pos
    have hne0 : (Fintype.card (ExpVec N) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
    have hnetop : (Fintype.card (ExpVec N) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hsum_univ : ∀ t : Finset (ExpVec N),
        (∑ e ∈ t, Measure.dirac (multShift.{u} (expPowProd N e) c)) Set.univ = t.card := by
      intro t
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | @insert e t het ih =>
        rw [Finset.sum_insert het, add_apply,
          Measure.dirac_apply_of_mem (Set.mem_univ _), ih, Finset.card_insert_of_notMem het]
        simp [add_comm]
    change w * (∑ e : ExpVec N, Measure.dirac (multShift.{u} (expPowProd N e) c)) Set.univ = 1
    rw [hsum_univ Finset.univ, Finset.card_univ]
    exact ENNReal.inv_mul_cancel hne0 hnetop⟩⟩

private lemma integral_avgShiftMeasure.{u} {s : ℕ} (c : ℕ+ → ULift.{u} (Fin s)) (N : ℕ)
    (g : (ℕ+ → ULift.{u} (Fin s)) →ᵇ ℝ) :
    ∫ y, g y ∂(avgShiftMeasure.{u} c N : Measure (ℕ+ → ULift.{u} (Fin s))) =
      (Fintype.card (ExpVec N) : ℝ)⁻¹ *
        ∑ e : ExpVec N, g (multShift.{u} (expPowProd N e) c) := by
  change ∫ y, g y ∂((Fintype.card (ExpVec N) : ℝ≥0∞)⁻¹ •
    ∑ e : ExpVec N, Measure.dirac (multShift.{u} (expPowProd N e) c)) = _
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  congr 1
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    exact integral_dirac' (fun y ↦ g y) _ g.continuous.stronglyMeasurable
  · intro e _
    exact integrable_dirac' g.continuous.stronglyMeasurable (by simp)

private lemma tendsto_integral_avgShiftMeasure_sub.{u} {s : ℕ} (c : ℕ+ → ULift.{u} (Fin s))
    {q : ℕ} (hq : q.Prime) (g : (ℕ+ → ULift.{u} (Fin s)) →ᵇ ℝ) :
    let qPN : ℕ+ := ⟨q, hq.pos⟩
    Tendsto
      (fun N ↦
        (∫ y, (g ∘ multShift.{u} qPN) y
            ∂(avgShiftMeasure.{u} c N : Measure (ℕ+ → ULift.{u} (Fin s)))) -
          ∫ y, g y ∂(avgShiftMeasure.{u} c N : Measure (ℕ+ → ULift.{u} (Fin s))))
      atTop (𝓝 0) := by
  intro qPN
  have hbound : ∀ᶠ N in atTop,
      ‖(∫ y, (g ∘ multShift.{u} qPN) y
            ∂(avgShiftMeasure.{u} c N : Measure (ℕ+ → ULift.{u} (Fin s)))) -
          ∫ y, g y ∂(avgShiftMeasure.{u} c N : Measure (ℕ+ → ULift.{u} (Fin s)))‖ ≤
        2 * ‖g‖ / (N + 1 : ℝ) := by
    refine eventually_atTop.mpr ⟨q, fun N hqN ↦ ?_⟩
    let q' : primeFinset N := ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩⟩
    let g1 : (ℕ+ → ULift.{u} (Fin s)) →ᵇ ℝ :=
      g.compContinuous ⟨multShift.{u} qPN, continuous_multShift.{u} qPN⟩
    change ‖(∫ y, g1 y ∂(avgShiftMeasure.{u} c N : Measure (ℕ+ → ULift.{u} (Fin s)))) -
      ∫ y, g y ∂(avgShiftMeasure.{u} c N : Measure (ℕ+ → ULift.{u} (Fin s)))‖ ≤ _
    rw [integral_avgShiftMeasure.{u} c N g1, integral_avgShiftMeasure.{u} c N g, ← mul_sub]
    let A : Finset (ExpVec N) := Finset.univ.filter (fun e ↦ (e q').1 < N)
    let A' : Finset (ExpVec N) := Finset.univ.filter (fun e ↦ (e q').1 = N)
    let B : Finset (ExpVec N) := Finset.univ.filter (fun e ↦ 0 < (e q').1)
    let B' : Finset (ExpVec N) := Finset.univ.filter (fun e ↦ e q' = 0)
    have hsplit1 : (∑ e : ExpVec N, g1 (multShift.{u} (expPowProd N e) c)) =
        (∑ e ∈ A, g1 (multShift.{u} (expPowProd N e) c)) +
          (∑ e ∈ A', g1 (multShift.{u} (expPowProd N e) c)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : ExpVec N ↦ (e q').1 < N)]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext e
      simp only [A', Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      have hlt := (e q').2
      omega
    have hsplit2 : (∑ e : ExpVec N, g (multShift.{u} (expPowProd N e) c)) =
        (∑ e ∈ B, g (multShift.{u} (expPowProd N e) c)) +
          (∑ e ∈ B', g (multShift.{u} (expPowProd N e) c)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : ExpVec N ↦ 0 < (e q').1)]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext e
      simp only [B', Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero]
      exact ⟨fun h0 ↦ Fin.ext h0, fun h0 ↦ congrArg Fin.val h0⟩
    have hcancel : (∑ e ∈ A, g1 (multShift.{u} (expPowProd N e) c)) =
        ∑ e ∈ B, g (multShift.{u} (expPowProd N e) c) := by
      rw [← Finset.sum_coe_sort A, ← Finset.sum_coe_sort B]
      let eA : A ≃ {e : ExpVec N // (e q').1 < N} :=
        { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
          invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      let eB : B ≃ {e : ExpVec N // 0 < (e q').1} :=
        { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
          invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      refine Fintype.sum_equiv (eA.trans ((stepUpEquiv N q').trans eB.symm)) _ _ fun x ↦ ?_
      have hx : (x.1 q').1 < N := (Finset.mem_filter.mp x.2).2
      have hpow : expPowProd N (stepUpEquiv N q' (eA x)).1 = qPN * expPowProd N x.1 := by
        dsimp only [stepUpEquiv, eA]
        exact expPowProd_update_succ N q' qPN rfl x.1 hx
      simp only [Equiv.trans_apply, eB, Equiv.coe_fn_symm_mk]
      change g (multShift.{u} qPN (multShift.{u} (expPowProd N x.1) c)) = _
      rw [← Function.comp_apply (f := multShift.{u} qPN), ← multShift_mul.{u}, ← hpow]
    rw [hsplit1, hsplit2, hcancel, add_sub_add_left_eq_sub]
    have hnorm1 : ‖∑ e ∈ A', g1 (multShift.{u} (expPowProd N e) c)‖ ≤ (A'.card : ℝ) * ‖g‖ := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ e ∈ A', ‖g1 (multShift.{u} (expPowProd N e) c)‖
          ≤ ∑ _ ∈ A', ‖g‖ := Finset.sum_le_sum fun e _ ↦ g.norm_coe_le_norm _
        _ = (A'.card : ℝ) * ‖g‖ := by simp [nsmul_eq_mul]
    have hnorm2 : ‖∑ e ∈ B', g (multShift.{u} (expPowProd N e) c)‖ ≤ (B'.card : ℝ) * ‖g‖ := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ e ∈ B', ‖g (multShift.{u} (expPowProd N e) c)‖
          ≤ ∑ _ ∈ B', ‖g‖ := Finset.sum_le_sum fun e _ ↦ g.norm_coe_le_norm _
        _ = (B'.card : ℝ) * ‖g‖ := by simp [nsmul_eq_mul]
    let equivA' : A' ≃ {e : ExpVec N // (e q').1 = N} :=
      { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let equivB' : B' ≃ {e : ExpVec N // e q' = 0} :=
      { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hcardA' : A'.card = Fintype.card {e : ExpVec N // (e q').1 = N} := by
      rw [← Fintype.card_coe]; exact Fintype.card_congr equivA'
    have hcardB' : B'.card = Fintype.card {e : ExpVec N // e q' = 0} := by
      rw [← Fintype.card_coe]; exact Fintype.card_congr equivB'
    have hcard_eq : A'.card = B'.card := by
      rw [hcardA', hcardB', card_expVec_eq_N]
    have hcard_rel : (N + 1) * B'.card = Fintype.card (ExpVec N) := by
      rw [hcardB', card_expVec_eq_zero]
    rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    have hsub_le : ‖(∑ e ∈ A', g1 (multShift.{u} (expPowProd N e) c)) -
        ∑ e ∈ B', g (multShift.{u} (expPowProd N e) c)‖ ≤ 2 * (B'.card : ℝ) * ‖g‖ := by
      calc ‖(∑ e ∈ A', g1 (multShift.{u} (expPowProd N e) c)) -
            ∑ e ∈ B', g (multShift.{u} (expPowProd N e) c)‖
          ≤ ‖∑ e ∈ A', g1 (multShift.{u} (expPowProd N e) c)‖ +
            ‖∑ e ∈ B', g (multShift.{u} (expPowProd N e) c)‖ := norm_sub_le _ _
        _ ≤ (A'.card : ℝ) * ‖g‖ + (B'.card : ℝ) * ‖g‖ := add_le_add hnorm1 hnorm2
        _ = 2 * (B'.card : ℝ) * ‖g‖ := by rw [hcard_eq]; ring
    have hcard_pos : (0 : ℝ) < Fintype.card (ExpVec N) := by
      exact_mod_cast Fintype.card_pos (α := ExpVec N)
    calc (Fintype.card (ExpVec N) : ℝ)⁻¹ *
          ‖(∑ e ∈ A', g1 (multShift.{u} (expPowProd N e) c)) -
            ∑ e ∈ B', g (multShift.{u} (expPowProd N e) c)‖
        ≤ (Fintype.card (ExpVec N) : ℝ)⁻¹ * (2 * (B'.card : ℝ) * ‖g‖) := by
          gcongr
      _ = 2 * ‖g‖ / (N + 1 : ℝ) := by
          have hcard_cast : (Fintype.card (ExpVec N) : ℝ) = ((N + 1 : ℝ) * B'.card) := by
            exact_mod_cast hcard_rel.symm
          have hN1 : (N + 1 : ℝ) ≠ 0 := by positivity
          have hB'ne : (B'.card : ℝ) ≠ 0 := by
            intro hb0
            rw [hb0, mul_zero] at hcard_cast
            exact hcard_pos.ne' hcard_cast
          rw [hcard_cast]
          field_simp [hN1, hB'ne]
  have hlim : Tendsto (fun N : ℕ ↦ 2 * ‖g‖ / (N + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact squeeze_zero_norm' hbound hlim

end Furstenberg

/-- Furstenberg's correspondence principle for multiplicative recurrence: every set of measurable
multiplicative recurrence (in any universe `u`) is a set of topological multiplicative
recurrence. -/
theorem IsMultRecurrent.isTopMultRecurrent.{u} {R : Set ℚ} (hR : IsMultRecurrent.{u} R) :
    IsTopMultRecurrent R := by
  rw [isTopMultRecurrent_iff_coloring]
  refine ⟨hR.1, fun s c₀ ↦ ?_⟩
  by_contra! hno
  let c : ℕ+ → ULift.{u} (Fin s) := fun n ↦ ULift.up (c₀ n)
  let X : Type u := ℕ+ → ULift.{u} (Fin s)
  have hneX : Nonempty X := ⟨fun _ ↦ c 1⟩
  have hpseudo_fin : TopologicalSpace.PseudoMetrizableSpace (ULift.{u} (Fin s)) := by
    refine ⟨⊥, ?_, ?_⟩
    · rw [@UniformSpace.toTopologicalSpace_bot (ULift.{u} (Fin s)),
        DiscreteTopology.eq_bot (α := ULift.{u} (Fin s))]
    · rw [bot_uniformity]
      exact Filter.isCountablyGenerated_principal _
  have hpseudo : TopologicalSpace.PseudoMetrizableSpace X := inferInstance
  have houter : HasOuterApproxClosed X := inferInstance
  let μseq : ℕ → ProbabilityMeasure X := fun N ↦ avgShiftMeasure.{u} c N
  obtain ⟨ν, -, hν⟩ := isCompact_univ.exists_mapClusterPt (u := μseq) (f := atTop) (by simp)
  have hmp_prime : ∀ {q : ℕ} (hq : q.Prime),
      MeasurePreserving (multShift.{u} (s := s) (⟨q, hq.pos⟩ : ℕ+))
        (ν : Measure X) (ν : Measure X) := by
    intro q hq
    let qPN : ℕ+ := ⟨q, hq.pos⟩
    refine ⟨(continuous_multShift.{u} qPN).measurable, ?_⟩
    have hfm : ((ν : ProbabilityMeasure X).map (multShift.{u} qPN)).toFiniteMeasure =
        ν.toFiniteMeasure := by
      apply FiniteMeasure.ext_of_forall_integral_eq
      intro g
      simp only [ProbabilityMeasure.toFiniteMeasure, ProbabilityMeasure.toMeasure_map,
        FiniteMeasure.toMeasure_mk]
      rw [integral_map (continuous_multShift.{u} qPN).measurable.aemeasurable
        g.continuous.aestronglyMeasurable]
      exact ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt
        (continuous_multShift.{u} qPN) hν (tendsto_integral_avgShiftMeasure_sub.{u} c hq g)
    exact congrArg FiniteMeasure.toMeasure hfm
  have hmp_all : ∀ k : ℕ+,
      MeasurePreserving (multShift.{u} (s := s) k) (ν : Measure X) (ν : Measure X) := by
    intro k
    induction k using PNat.caseStrongInductionOn with
    | hz =>
      rw [multShift_one]
      exact MeasurePreserving.id _
    | hi n ih =>
      let m : ℕ := (n + 1 : ℕ+)
      have hm1 : 1 < m := by
        change 1 < (n : ℕ) + 1
        have := n.pos
        omega
      let p : ℕ := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1.ne'
      have hpdvd : p ∣ m := Nat.minFac_dvd m
      let q : ℕ := m / p
      have hqm : p * q = m := Nat.mul_div_cancel' hpdvd
      have hqpos : 0 < q := by
        by_contra hq0
        have hq0' : q = 0 := Nat.eq_zero_of_le_zero (not_lt.mp hq0)
        rw [hq0', mul_zero] at hqm
        exact (n + 1).pos.ne' hqm.symm
      have hqlt : q < m := Nat.div_lt_self (n + 1).pos hp.one_lt
      let qPN : ℕ+ := ⟨q, hqpos⟩
      have hqle : qPN ≤ n := by
        change q ≤ (n : ℕ)
        change q < (n : ℕ) + 1 at hqlt
        exact Nat.lt_succ_iff.mp hqlt
      let pPN : ℕ+ := ⟨p, hp.pos⟩
      have hk_eq : n + 1 = pPN * qPN :=
        PNat.coe_injective (by change (n : ℕ) + 1 = p * q; exact hqm.symm)
      rw [hk_eq, multShift_mul]
      exact (hmp_prime hp).comp (ih qPN hqle)
  let B : Fin s → Set X := fun i ↦ {x : X | x 1 = ULift.up i}
  have hBopen : ∀ i : Fin s, IsOpen (B i) := fun i ↦ by
    change IsOpen ((fun p : ℕ+ → ULift.{u} (Fin s) ↦ p 1) ⁻¹' {ULift.up i})
    exact (isOpen_discrete _).preimage (continuous_apply 1)
  have hBmeas : ∀ i : Fin s, MeasurableSet (B i) :=
    fun i ↦ (hBopen i).measurableSet
  have hBunion : (⋃ i : Fin s, B i) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, B, Set.mem_ofPred_eq]
    exact ⟨(x 1).down, rfl⟩
  have hBpos : ∃ i : Fin s, 0 < (ν : Measure X) (B i) := by
    by_contra! hzero
    have huniv0 : (ν : Measure X) Set.univ = 0 := by
      rw [← hBunion]
      exact measure_iUnion_null (fun i ↦ nonpos_iff_eq_zero.mp (hzero i))
    have h1 : (ν : Measure X) Set.univ = 1 := measure_univ
    rw [huniv0] at h1
    exact zero_ne_one h1
  obtain ⟨i, hi⟩ := hBpos
  obtain ⟨m, n, hmnR, hUpos⟩ := hR.2 (ν : Measure X) (multShift.{u} (s := s))
    (multShift_mul.{u} (s := s)) hmp_all (B i) (hBmeas i) hi
  let U : Set X := multShift.{u} m ⁻¹' B i ∩ multShift.{u} n ⁻¹' B i
  have hUclopen : IsClopen U := by
    refine IsClopen.inter ?_ ?_
    · exact (isClopen_discrete {ULift.up i}).preimage
        ((continuous_apply 1).comp (continuous_multShift.{u} m))
    · exact (isClopen_discrete {ULift.up i}).preimage
        ((continuous_apply 1).comp (continuous_multShift.{u} n))
  let g : X →ᵇ ℝ := BoundedContinuousFunction.indicator U hUclopen
  have hdisj : ∀ k : ℕ+, multShift.{u} k c ∉ U := by
    intro k hk
    have hkm1 : multShift.{u} m (multShift.{u} k c) 1 = ULift.up i := hk.1
    have hkn1 : multShift.{u} n (multShift.{u} k c) 1 = ULift.up i := hk.2
    have hkm : c₀ (k * m) = i := by simpa [multShift, c] using congrArg ULift.down hkm1
    have hkn : c₀ (k * n) = i := by simpa [multShift, c] using congrArg ULift.down hkn1
    have hrat : ((k * m : ℕ+) : ℚ) / (k * n : ℕ+) = (m : ℚ) / n := by
      have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast k.ne_zero
      push_cast
      exact mul_div_mul_left _ _ hk0
    exact hno (k * m) (k * n) (hkm.trans hkn.symm) (hrat ▸ hmnR)
  have hint_zero : ∀ N : ℕ, ∫ y, g y ∂(μseq N : Measure X) = 0 := by
    intro N
    change ∫ y, g y ∂(avgShiftMeasure.{u} c N : Measure X) = 0
    rw [integral_avgShiftMeasure.{u} c N g]
    have hsum0 : (∑ e : ExpVec N, g (multShift.{u} (expPowProd N e) c)) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ by
        simp [g, BoundedContinuousFunction.indicator_apply, Set.indicator_of_notMem (hdisj _)]
    rw [hsum0, mul_zero]
  obtain ⟨𝒰, h𝒰le, h𝒰lim⟩ := mapClusterPt_iff_ultrafilter.mp hν
  have hg_tendsto :
      Tendsto (fun N ↦ ∫ y, g y ∂(μseq N : Measure X)) 𝒰 (𝓝 (∫ y, g y ∂(ν : Measure X))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h𝒰lim) g
  have hg_zero_lim : Tendsto (fun N ↦ ∫ y, g y ∂(μseq N : Measure X)) 𝒰 (𝓝 0) :=
    tendsto_const_nhds.congr (fun N ↦ (hint_zero N).symm)
  have hνg0 : ∫ y, g y ∂(ν : Measure X) = 0 := tendsto_nhds_unique hg_tendsto hg_zero_lim
  have hνreal : ∫ y, g y ∂(ν : Measure X) = (ν : Measure X).real U := by
    change ∫ y, U.indicator (fun _ ↦ (1 : ℝ)) y ∂(ν : Measure X) = _
    rw [integral_indicator hUclopen.isOpen.measurableSet, integral_const, smul_eq_mul, mul_one]
    simp [Measure.real_def]
  rw [hνreal, Measure.real_def, ENNReal.toReal_eq_zero_iff] at hνg0
  rcases hνg0 with hU0 | hUtop
  · exact hUpos.ne' hU0
  · exact (measure_ne_top (ν : Measure X) U) hUtop

end Papers.arxiv_2409_12936
