module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov,
"Around Krygin-Atkinson, Shneiberg theorems, the recurrence with zero integrals",
arXiv:2411.13486 (v2), https://arxiv.org/abs/2411.13486.
Original paper copyright (c) 2024 Valery V. Ryzhikov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Dynamics.Ergodic.SkewShiftMixing

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Mixing of Multiplicity $k$ (Multiple Strong Mixing)

This module defines mixing of multiplicity $k$ (`IsMultipleMixing k S μ`) for Section 3,
Theorem (\cite{97},\cite{23}) of Valery V. Ryzhikov, *Around Krygin-Atkinson, Shneiberg theorems,
the recurrence with zero integrals* (`arXiv:2411.13486v2`), proves its basic API (order-0
characterization, equivalence with `IsStronglyMixing` at multiplicity `k = 1`, downward
monotonicity in `k`, and preservation under measure-preserving semiconjugacies), and verifies on
a concrete non-vacuity witness that the two-sided i.i.d. shift `coordShift (· + (1 : ℤ))` is
mixing of every multiplicity `k : ℕ`.

## Main declarations

- `IsMultipleMixing`, `isMultipleMixing_def`, `isMultipleMixing_iff`,
  `isMultipleMixing_prob_iff`: mixing of multiplicity `k` ($k$-fold strong mixing) on finite and
  probability spaces.
- `isMultipleMixing_zero_iff`, `isMultipleMixing_one_iff_isStronglyMixing`,
  `IsMultipleMixing.of_succ`, `IsMultipleMixing.isStronglyMixing`: order-0 characterization,
  exact equivalence with `IsStronglyMixing` at multiplicity `k = 1`, and downward monotonicity in
  the multiplicity `k`.
- `MeasurePreserving.isMultipleMixing_of_semiconj`: factor preservation of multiple mixing under
  measure-preserving semiconjugacies.
- `isMultipleMixing_coordShift_infinitePi`: concrete non-vacuity witness showing that the
  two-sided shift `coordShift (· + (1 : ℤ))` on any i.i.d. product space `ℤ → α` is mixing of
  every multiplicity `k : ℕ`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.13486v2`), Section 3:
- Mixing of multiplicity $k$ (`main.tex` line 179; Russian line 396):
  `IsMultipleMixing`, `isMultipleMixing_def`, `isMultipleMixing_iff`,
  `isMultipleMixing_prob_iff`, `isMultipleMixing_one_iff_isStronglyMixing`,
  `isMultipleMixing_coordShift_infinitePi`.

-/

public section

open Filter Function Set
open scoped ENNReal Topology

namespace Papers.arxiv_2411_13486

open MeasureTheory

/-! ### 1. Mixing of Multiplicity `k` -/

/-- A transformation `S : X → X` on a measurable space `(X, μ)` is **mixing of multiplicity `k`**
(`k`-fold strongly mixing) if `μ` is finite, `S` preserves `μ`, and for every `(k + 1)`-tuple of
measurable sets `A 0, ..., A k` and every sequence of `(k + 1)`-tuples of times `m n 0 = 0 ≤
m n 1 ≤ ... ≤ m n k` whose successive differences `m n (j + 1) - m n j` tend to `∞`, the joint
return measure `μ.real (⋂ j, S^[m n j] ⁻¹' A j) * μ.real univ ^ k` converges to
`∏ j, μ.real (A j)`. At `k = 1`, this coincides with `IsStronglyMixing S μ`. -/
def IsMultipleMixing {X : Type*} [MeasurableSpace X] (k : ℕ) (S : X → X)
    (μ : Measure X := by volume_tac) : Prop :=
  IsFiniteMeasure μ ∧ MeasurePreserving S μ μ ∧
    ∀ (A : Fin (k + 1) → Set X), (∀ j, MeasurableSet (A j)) →
      ∀ (m : ℕ → Fin (k + 1) → ℕ),
        (∀ n, m n 0 = 0) →
        (∀ j : Fin k, Tendsto (fun n ↦ m n j.succ - m n j.castSucc) atTop atTop) →
        Tendsto (fun n : ℕ ↦ μ.real (⋂ j : Fin (k + 1), S^[m n j] ⁻¹' A j) * μ.real univ ^ k)
          atTop (𝓝 (∏ j : Fin (k + 1), μ.real (A j)))

/-- Definitional unfolding of `IsMultipleMixing`. -/
lemma isMultipleMixing_def {X : Type*} [MeasurableSpace X] (k : ℕ) (S : X → X) (μ : Measure X) :
    IsMultipleMixing k S μ =
      (IsFiniteMeasure μ ∧ MeasurePreserving S μ μ ∧
        ∀ (A : Fin (k + 1) → Set X), (∀ j, MeasurableSet (A j)) →
          ∀ (m : ℕ → Fin (k + 1) → ℕ),
            (∀ n, m n 0 = 0) →
            (∀ j : Fin k, Tendsto (fun n ↦ m n j.succ - m n j.castSucc) atTop atTop) →
            Tendsto (fun n : ℕ ↦ μ.real (⋂ j : Fin (k + 1), S^[m n j] ⁻¹' A j) * μ.real univ ^ k)
              atTop (𝓝 (∏ j : Fin (k + 1), μ.real (A j)))) := by rfl

@[simp, grind =]
lemma isMultipleMixing_iff {X : Type*} [MeasurableSpace X] {k : ℕ} {S : X → X} {μ : Measure X} :
    IsMultipleMixing k S μ ↔
      IsFiniteMeasure μ ∧ MeasurePreserving S μ μ ∧
        ∀ (A : Fin (k + 1) → Set X), (∀ j, MeasurableSet (A j)) →
          ∀ (m : ℕ → Fin (k + 1) → ℕ),
            (∀ n, m n 0 = 0) →
            (∀ j : Fin k, Tendsto (fun n ↦ m n j.succ - m n j.castSucc) atTop atTop) →
            Tendsto (fun n : ℕ ↦ μ.real (⋂ j : Fin (k + 1), S^[m n j] ⁻¹' A j) * μ.real univ ^ k)
              atTop (𝓝 (∏ j : Fin (k + 1), μ.real (A j))) := by rfl

/-- Extract finiteness of `μ` from `IsMultipleMixing k S μ`. -/
lemma IsMultipleMixing.isFiniteMeasure {X : Type*} [MeasurableSpace X] {k : ℕ} {S : X → X}
    {μ : Measure X} (h : IsMultipleMixing k S μ) : IsFiniteMeasure μ := h.1

/-- Extract measure preservation from `IsMultipleMixing k S μ`. -/
lemma IsMultipleMixing.measurePreserving {X : Type*} [MeasurableSpace X] {k : ℕ} {S : X → X}
    {μ : Measure X} (h : IsMultipleMixing k S μ) : MeasurePreserving S μ μ := h.2.1

/-- On a probability space, mixing of multiplicity `k` simplifies by omitting the `μ.real univ ^ k`
normalization factor. -/
lemma isMultipleMixing_prob_iff {X : Type*} [MeasurableSpace X] {k : ℕ} {S : X → X}
    {μ : Measure X} [IsProbabilityMeasure μ] :
    IsMultipleMixing k S μ ↔
      MeasurePreserving S μ μ ∧
        ∀ (A : Fin (k + 1) → Set X), (∀ j, MeasurableSet (A j)) →
          ∀ (m : ℕ → Fin (k + 1) → ℕ),
            (∀ n, m n 0 = 0) →
            (∀ j : Fin k, Tendsto (fun n ↦ m n j.succ - m n j.castSucc) atTop atTop) →
            Tendsto (fun n : ℕ ↦ μ.real (⋂ j : Fin (k + 1), S^[m n j] ⁻¹' A j))
              atTop (𝓝 (∏ j : Fin (k + 1), μ.real (A j))) := by
  simp only [isMultipleMixing_iff, probReal_univ, one_pow, mul_one]
  exact ⟨fun h ↦ ⟨h.2.1, h.2.2⟩, fun h ↦ ⟨inferInstance, h.1, h.2⟩⟩

/-- Mixing of multiplicity `0` is equivalent to being a finite-measure-preserving system. -/
theorem isMultipleMixing_zero_iff {X : Type*} [MeasurableSpace X] {S : X → X} {μ : Measure X} :
    IsMultipleMixing 0 S μ ↔ IsFiniteMeasure μ ∧ MeasurePreserving S μ μ := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨hfin, hmp⟩ ↦ ⟨hfin, hmp, fun A _ m hm0 _ ↦ ?_⟩⟩
  have hterm (n : ℕ) :
      μ.real (⋂ j : Fin 1, S^[m n j] ⁻¹' A j) * μ.real univ ^ 0 = ∏ j : Fin 1, μ.real (A j) := by
    have hinter : (⋂ j : Fin 1, S^[m n j] ⁻¹' A j) = A 0 := by
      ext x; simp [Fin.forall_fin_one, hm0 n]
    rw [hinter, pow_zero, mul_one, Fin.prod_univ_one]
  simp_rw [hterm]
  exact tendsto_const_nhds

/-- Mixing of multiplicity `1` coincides with ordinary strong mixing (`IsStronglyMixing`). -/
theorem isMultipleMixing_one_iff_isStronglyMixing {X : Type*} [MeasurableSpace X] {S : X → X}
    {μ : Measure X} :
    IsMultipleMixing 1 S μ ↔ IsStronglyMixing S μ := by
  rw [isMultipleMixing_iff, isStronglyMixing_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h A B hA hB ↦ ?_, fun h A hA m hm0 hm1 ↦ ?_⟩
  · let A' : Fin 2 → Set X := ![B, A]
    have hA' : ∀ j : Fin 2, MeasurableSet (A' j) := by intro j; fin_cases j <;> assumption
    let m : ℕ → Fin 2 → ℕ := fun n ↦ ![0, n]
    have hm_tend :
        Tendsto (fun n : ℕ ↦ m n (0 : Fin 1).succ - m n (0 : Fin 1).castSucc)
          atTop atTop := by
      have hid : (fun n : ℕ ↦ m n (0 : Fin 1).succ - m n (0 : Fin 1).castSucc) = id := by
        ext n; simp [m]
      rw [hid]; exact tendsto_id
    have hlim := h A' hA' m (fun _ ↦ rfl) (fun j ↦ by fin_cases j; exact hm_tend)
    have hrewrite :
        (fun n : ℕ ↦ μ.real (⋂ j : Fin 2, S^[m n j] ⁻¹' A' j) * μ.real univ ^ 1) =
          (fun n : ℕ ↦ μ.real (S^[n] ⁻¹' A ∩ B) * μ.real univ) := by
      ext n
      have hinter : (⋂ j : Fin 2, S^[m n j] ⁻¹' A' j) = S^[n] ⁻¹' A ∩ B := by
        ext x; simp [A', m, Fin.forall_fin_two, and_comm]
      rw [hinter, pow_one]
    have hprod : (∏ j : Fin 2, μ.real (A' j)) = μ.real A * μ.real B := by
      simp [A', Fin.prod_univ_two, mul_comm]
    rwa [hrewrite, hprod] at hlim
  · have hm_tend : Tendsto (fun n : ℕ ↦ m n 1) atTop atTop := by
      have h0 := hm1 0
      simpa [hm0] using h0
    have hlim := (h (hA 1) (hA 0)).comp hm_tend
    have hrewrite :
        (fun n : ℕ ↦ μ.real (⋂ j : Fin 2, S^[m n j] ⁻¹' A j) * μ.real univ ^ 1) =
          ((fun k : ℕ ↦ μ.real (S^[k] ⁻¹' A 1 ∩ A 0) * μ.real univ) ∘ fun n ↦ m n 1) := by
      ext n
      have hinter : (⋂ j : Fin 2, S^[m n j] ⁻¹' A j) = S^[m n 1] ⁻¹' A 1 ∩ A 0 := by
        ext x; simp [hm0 n, Fin.forall_fin_two, and_comm]
      rw [Function.comp_apply, hinter, pow_one]
    have hprod : (∏ j : Fin 2, μ.real (A j)) = μ.real (A 1) * μ.real (A 0) := by
      simp [Fin.prod_univ_two, mul_comm]
    rwa [hrewrite, hprod]

/-- Mixing of multiplicity `k + 1` implies mixing of multiplicity `k`. -/
theorem IsMultipleMixing.of_succ {X : Type*} [MeasurableSpace X] {k : ℕ} {S : X → X}
    {μ : Measure X} (h : IsMultipleMixing (k + 1) S μ) :
    IsMultipleMixing k S μ := by
  have hfin : IsFiniteMeasure μ := h.isFiniteMeasure
  refine ⟨hfin, h.2.1, fun A hA m hm0 hm_diff ↦ ?_⟩
  by_cases huniv : μ.real univ = 0
  · have hμ0 : μ = 0 := by
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at huniv
      rcases huniv with h0 | htop
      · exact Measure.measure_univ_eq_zero.mp h0
      · exact (measure_ne_top μ univ htop).elim
    simp [hμ0]
  · let A' : Fin (k + 2) → Set X := Fin.snoc (α := fun _ ↦ Set X) A univ
    have hA' : ∀ j : Fin (k + 2), MeasurableSet (A' j) :=
      Fin.lastCases (by simp [A']) fun j ↦ by simp [A', hA j]
    let m' : ℕ → Fin (k + 2) → ℕ :=
      fun n ↦ Fin.snoc (α := fun _ ↦ ℕ) (m n) (m n (Fin.last k) + n)
    have hm'0 : ∀ n, m' n 0 = 0 := fun n ↦ by
      change Fin.snoc (α := fun _ ↦ ℕ) (m n) (m n (Fin.last k) + n) (Fin.castSucc 0) = 0
      rw [Fin.snoc_castSucc]; exact hm0 n
    have hm'_diff :
        ∀ j : Fin (k + 1), Tendsto (fun n ↦ m' n j.succ - m' n j.castSucc) atTop atTop := by
      refine Fin.lastCases ?_ fun j ↦ ?_
      · have heq : (fun n ↦ m' n (Fin.last k).succ - m' n (Fin.last k).castSucc) = id := by
          ext n
          change m' n (Fin.last (k + 1)) - m' n (Fin.castSucc (Fin.last k)) = n
          simp only [m', Fin.snoc_last, Fin.snoc_castSucc, Nat.add_sub_cancel_left]
        rw [heq]; exact tendsto_id
      · have heq : (fun n ↦ m' n j.castSucc.succ - m' n j.castSucc.castSucc) =
            (fun n ↦ m n j.succ - m n j.castSucc) := by
          ext n
          have hsucc : j.castSucc.succ = j.succ.castSucc := rfl
          rw [hsucc]
          simp only [m', Fin.snoc_castSucc]
        rw [heq]; exact hm_diff j
    have hlim := h.2.2 A' hA' m' hm'0 hm'_diff
    have hrewrite :
        (fun n : ℕ ↦ μ.real (⋂ j : Fin (k + 2), S^[m' n j] ⁻¹' A' j) * μ.real univ ^ (k + 1)) =
          (fun n : ℕ ↦ (μ.real (⋂ j : Fin (k + 1), S^[m n j] ⁻¹' A j) * μ.real univ ^ k) *
            μ.real univ) := by
      ext n
      have hinter :
          (⋂ j : Fin (k + 2), S^[m' n j] ⁻¹' A' j) = ⋂ j : Fin (k + 1), S^[m n j] ⁻¹' A j := by
        ext x
        simp only [mem_iInter, mem_preimage, Fin.forall_fin_succ', A', m', Fin.snoc_last,
          Fin.snoc_castSucc, mem_univ, and_true]
      rw [hinter, pow_succ]; ring
    have hprod :
        (∏ j : Fin (k + 2), μ.real (A' j)) = (∏ j : Fin (k + 1), μ.real (A j)) * μ.real univ := by
      rw [Fin.prod_univ_castSucc]
      simp [A']
    rw [hrewrite, hprod] at hlim
    simpa only [mul_div_cancel_right₀ _ huniv] using hlim.div_const (μ.real univ)

/-- Any transformation mixing of multiplicity `k ≥ 1` is strongly mixing. -/
theorem IsMultipleMixing.isStronglyMixing {X : Type*} [MeasurableSpace X] {k : ℕ} {S : X → X}
    {μ : Measure X} (hk : 1 ≤ k) (h : IsMultipleMixing k S μ) :
    IsStronglyMixing S μ := by
  induction k, hk using Nat.le_induction with
  | base => exact isMultipleMixing_one_iff_isStronglyMixing.mp h
  | succ m _ ih => exact ih h.of_succ

/-- Factor preservation of mixing of multiplicity `k` under a measure-preserving semiconjugacy. -/
theorem MeasurePreserving.isMultipleMixing_of_semiconj {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} {g : X → Y} {S : X → X} {T : Y → Y}
    (hg : MeasurePreserving g μ ν) {k : ℕ} (hS : IsMultipleMixing k S μ) (hT : Measurable T)
    (h_comm : Semiconj g S T) :
    IsMultipleMixing k T ν := by
  have hfin_μ : IsFiniteMeasure μ := hS.isFiniteMeasure
  have hfin_ν : IsFiniteMeasure ν :=
    ⟨by
      rw [← hg.map_eq, Measure.map_apply hg.measurable MeasurableSet.univ]
      exact measure_lt_top _ _⟩
  have hT_mp : MeasurePreserving T ν ν :=
    ⟨hT, by
      rw [← hg.map_eq, Measure.map_map hT hg.measurable, ← h_comm.comp_eq,
        ← Measure.map_map hg.measurable hS.measurePreserving.measurable,
        hS.measurePreserving.map_eq]⟩
  refine ⟨hfin_ν, hT_mp, fun A hA m hm0 hm_diff ↦ ?_⟩
  have hpreA : ∀ j : Fin (k + 1), MeasurableSet (g ⁻¹' A j) := fun j ↦ hg.measurable (hA j)
  have hlim := hS.2.2 (fun j ↦ g ⁻¹' A j) hpreA m hm0 hm_diff
  have huniv : ν.real univ = μ.real univ := by
    rw [← preimage_univ (f := g), hg.measureReal_preimage MeasurableSet.univ.nullMeasurableSet]
  have hrewrite :
      (fun n : ℕ ↦ ν.real (⋂ j : Fin (k + 1), T^[m n j] ⁻¹' A j) * ν.real univ ^ k) =
        (fun n : ℕ ↦ μ.real (⋂ j : Fin (k + 1), S^[m n j] ⁻¹' (g ⁻¹' A j)) * μ.real univ ^ k) := by
    ext n
    have hinter_meas : MeasurableSet (⋂ j : Fin (k + 1), T^[m n j] ⁻¹' A j) :=
      MeasurableSet.iInter fun j ↦ (hT.iterate (m n j)) (hA j)
    have hpre_inter : g ⁻¹' (⋂ j : Fin (k + 1), T^[m n j] ⁻¹' A j) =
        ⋂ j : Fin (k + 1), S^[m n j] ⁻¹' (g ⁻¹' A j) := by
      ext x
      simp only [mem_preimage, mem_iInter]
      exact forall_congr' fun j ↦ by rw [(h_comm.iterate_right (m n j)) x]
    rw [← hg.measureReal_preimage hinter_meas.nullMeasurableSet, hpre_inter, huniv]
  have hprod : (∏ j : Fin (k + 1), ν.real (A j)) = ∏ j : Fin (k + 1), μ.real (g ⁻¹' A j) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← hg.measureReal_preimage (hA j).nullMeasurableSet]
  rwa [hrewrite, hprod]

/-! ### 2. Concrete Non-Vacuity Witness: Two-Sided i.i.d. Shift -/

/-- **Non-Vacuity Witness for Multiple Mixing.** On `ℤ → α` equipped with the i.i.d. product
measure `Measure.infinitePi fun _ : ℤ ↦ ρ`, the two-sided unit coordinate shift
`coordShift (· + (1 : ℤ))` is mixing of every multiplicity `k : ℕ`. -/
theorem isMultipleMixing_coordShift_infinitePi {α : Type*} [MeasurableSpace α]
    (ρ : Measure α) [IsProbabilityMeasure ρ] (k : ℕ) :
    IsMultipleMixing k (coordShift (· + (1 : ℤ)) : (ℤ → α) → (ℤ → α))
      (Measure.infinitePi fun _ : ℤ ↦ ρ) := by
  classical
  let β : Measure (ℤ → α) := Measure.infinitePi fun _ : ℤ ↦ ρ
  let S₀ : (ℤ → α) → (ℤ → α) := coordShift (· + (1 : ℤ))
  have hS₀_mp : MeasurePreserving S₀ β β :=
    measurePreserving_coordShift_infinitePi ρ (add_left_injective (1 : ℤ))
  rw [isMultipleMixing_prob_iff]
  refine ⟨hS₀_mp, fun A hA m hm0 hm_diff ↦ ?_⟩
  have hiter_apply (r : ℕ) (ω : ℤ → α) (z : ℤ) : (S₀^[r] ω) z = ω (z + (r : ℤ)) := by
    induction r generalizing ω z with
    | zero => simp [S₀]
    | succ r ih =>
      rw [iterate_succ_apply']
      dsimp only [S₀]
      rw [coordShift_apply, ih]
      congr 1; push_cast; ring
  have hcyl : ∀ (s : Fin (k + 1) → Finset ℤ) (E : Fin (k + 1) → ∀ z : ℤ, Set α),
      (∀ j z, MeasurableSet (E j z)) →
      Tendsto (fun N : ℕ ↦ β.real (⋂ j : Fin (k + 1),
        S₀^[m N j] ⁻¹' Set.pi (s j : Set ℤ) (E j)))
        atTop (𝓝 (∏ j : Fin (k + 1), β.real (Set.pi (s j : Set ℤ) (E j)))) := by
    intro s E hE
    have hgap : ∀ᶠ N in atTop, ∀ i j : Fin (k + 1), i < j →
        Disjoint ((s i).image (· + (m N i : ℤ))) ((s j).image (· + (m N j : ℤ))) := by
      have hdiff_tend : ∀ (i j : Fin (k + 1)), i < j →
          Tendsto (fun N : ℕ ↦ m N j - m N i) atTop atTop := by
        intro i j hij
        obtain ⟨δ, hδ⟩ : ∃ δ : ℕ, j.1 = i.1 + (δ + 1) := ⟨j.1 - i.1 - 1, by omega⟩
        induction δ generalizing j with
        | zero =>
          let r : Fin k := ⟨i.1, by omega⟩
          have hjeq : j = r.succ := Fin.ext (by simp [r, hδ])
          have hieq : i = r.castSucc := rfl
          rw [hjeq, hieq]; exact hm_diff r
        | succ δ ihδ =>
          let j_prev : Fin (k + 1) := ⟨i.1 + (δ + 1), by omega⟩
          let step : Fin k := ⟨i.1 + (δ + 1), by omega⟩
          have h1 := ihδ j_prev (by change i.1 < i.1 + (δ + 1); omega) rfl
          have h2 : Tendsto (fun N : ℕ ↦ m N j - m N j_prev) atTop atTop := by
            have hjeq : j = step.succ := Fin.ext (by change j.1 = i.1 + (δ + 1) + 1; omega)
            have hjpeq : j_prev = step.castSucc := Fin.ext (by simp [step, j_prev])
            rw [hjeq, hjpeq]; exact hm_diff step
          refine tendsto_atTop.mpr fun b ↦ ?_
          filter_upwards [tendsto_atTop.mp h1 b, tendsto_atTop.mp h2 1] with N hN1 hN2
          omega
      have hall : ∀ᶠ N in atTop, ∀ p ∈ (Finset.univ : Finset (Fin (k + 1) × Fin (k + 1))),
          p.1 < p.2 →
            Disjoint ((s p.1).image (· + (m N p.1 : ℤ))) ((s p.2).image (· + (m N p.2 : ℤ))) :=
        eventually_all_finset _ |>.mpr fun p _ ↦ by
          by_cases hlt : p.1 < p.2
          · let f_abs : ℤ × ℤ → ℕ := fun q ↦ (q.1 - q.2).natAbs
            let M_bound : ℕ := ((s p.1 ×ˢ s p.2).sup f_abs) + 1
            filter_upwards [(hdiff_tend p.1 p.2 hlt).eventually_ge_atTop M_bound] with N hN _
            rw [Finset.disjoint_left]
            intro z hzi hzj
            rcases Finset.mem_image.mp hzi with ⟨x, hxi, rfl⟩
            rcases Finset.mem_image.mp hzj with ⟨y, hyj, heq⟩
            have hle : f_abs (x, y) < M_bound :=
              Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_product.mpr ⟨hxi, hyj⟩))
            dsimp only [f_abs] at hle
            omega
          · exact Eventually.of_forall fun _ h ↦ (hlt h).elim
      filter_upwards [hall] with N hN i j hij
      exact hN (i, j) (Finset.mem_univ _) hij
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hgap] with N hN
    let T (j : Fin (k + 1)) : Finset ℤ := (s j).image (· + (m N j : ℤ))
    have hT_disj : Pairwise (Disjoint on T) := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hN i j hlt
      · exact (hN j i hgt).symm
    have hpre_j (j : Fin (k + 1)) :
        S₀^[m N j] ⁻¹' Set.pi (s j : Set ℤ) (E j) =
          Set.pi (T j : Set ℤ) fun z ↦ E j (z - (m N j : ℤ)) := by
      ext ω
      simp only [T, mem_preimage, Set.mem_pi, Finset.coe_image, mem_image, forall_exists_index,
        and_imp, forall_apply_eq_imp_iff₂, hiter_apply, add_sub_cancel_right]
    have hmeas_j (j : Fin (k + 1)) :
        β.real (Set.pi (T j : Set ℤ) fun z ↦ E j (z - (m N j : ℤ))) =
          β.real (Set.pi (s j : Set ℤ) (E j)) := by
      rw [← hpre_j j, measureReal_def,
        (hS₀_mp.iterate (m N j)).measure_preimage
          ((MeasurableSet.pi (s j).finite_toSet.countable fun z _ ↦ hE j z).nullMeasurableSet),
        measureReal_def]
    let U : Finset ℤ := Finset.univ.biUnion T
    let F : ℤ → Set α := fun z ↦
      if h : ∃ j : Fin (k + 1), z ∈ T j then
        E (Classical.choose h) (z - (m N (Classical.choose h) : ℤ))
      else univ
    have hF_meas : ∀ z ∈ U, MeasurableSet (F z) := by
      intro z _
      dsimp only [F]
      split_ifs with h
      · exact hE _ _
      · exact MeasurableSet.univ
    have hinter_eq :
        (⋂ j : Fin (k + 1), S₀^[m N j] ⁻¹' Set.pi (s j : Set ℤ) (E j)) =
          Set.pi (U : Set ℤ) F := by
      ext ω
      simp only [hpre_j, mem_iInter, Set.mem_pi, Finset.mem_coe, U, Finset.mem_biUnion,
        Finset.mem_univ, true_and, forall_exists_index, F]
      constructor
      · intro h z j hzj
        have hex : ∃ j' : Fin (k + 1), z ∈ T j' := ⟨j, hzj⟩
        simp only [hex, ↓reduceDIte]
        have hch_mem : z ∈ T (Classical.choose hex) := Classical.choose_spec hex
        have hch_eq : Classical.choose hex = j := by
          by_contra hne
          exact Finset.disjoint_left.mp (hT_disj hne) hch_mem hzj
        rw [hch_eq]
        exact h j z hzj
      · intro h j z hzj
        have hzjU := h z j hzj
        have hex : ∃ j' : Fin (k + 1), z ∈ T j' := ⟨j, hzj⟩
        simp only [hex, ↓reduceDIte] at hzjU
        have hch_mem : z ∈ T (Classical.choose hex) := Classical.choose_spec hex
        have hch_eq : Classical.choose hex = j := by
          by_contra hne
          exact Finset.disjoint_left.mp (hT_disj hne) hch_mem hzj
        rwa [hch_eq] at hzjU
    rw [hinter_eq]
    have hpi_U : β (Set.pi (U : Set ℤ) F) = ∏ z ∈ U, ρ (F z) :=
      Measure.infinitePi_pi (fun _ : ℤ ↦ ρ) hF_meas
    have hpi_Tj (j : Fin (k + 1)) :
        β (Set.pi (T j : Set ℤ) fun z ↦ E j (z - (m N j : ℤ))) =
          ∏ z ∈ T j, ρ (E j (z - (m N j : ℤ))) :=
      Measure.infinitePi_pi (fun _ : ℤ ↦ ρ) fun z _ ↦ hE j _
    have hprod_split : (∏ z ∈ U, ρ (F z)) =
        ∏ j : Fin (k + 1), ∏ z ∈ T j, ρ (E j (z - (m N j : ℤ))) := by
      dsimp only [U]
      rw [Finset.prod_biUnion (fun i _ j _ hij ↦ hT_disj hij)]
      refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun z hzj ↦ ?_
      dsimp only [F]
      have hex : ∃ j' : Fin (k + 1), z ∈ T j' := ⟨j, hzj⟩
      simp only [hex, ↓reduceDIte]
      have hch_mem : z ∈ T (Classical.choose hex) := Classical.choose_spec hex
      have hch_eq : Classical.choose hex = j := by
        by_contra hne
        exact Finset.disjoint_left.mp (hT_disj hne) hch_mem hzj
      rw [hch_eq]
    symm
    calc
      β.real (Set.pi (U : Set ℤ) F) = (∏ z ∈ U, ρ (F z)).toReal := by
            rw [measureReal_def, hpi_U]
      _ = (∏ j : Fin (k + 1), ∏ z ∈ T j, ρ (E j (z - (m N j : ℤ)))).toReal := by
            rw [hprod_split]
      _ = ∏ j : Fin (k + 1), (∏ z ∈ T j, ρ (E j (z - (m N j : ℤ)))).toReal := by
            rw [ENNReal.toReal_prod]
      _ = ∏ j : Fin (k + 1), β.real (Set.pi (T j : Set ℤ) fun z ↦ E j (z - (m N j : ℤ))) := by
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [measureReal_def, hpi_Tj]
      _ = ∏ j : Fin (k + 1), β.real (Set.pi (s j : Set ℤ) (E j)) :=
            Finset.prod_congr rfl fun j _ ↦ hmeas_j j
  let cylSet : Set (Set (ℤ → α)) :=
    {C | C = ∅ ∨ ∃ (s : Finset ℤ) (E : ℤ → Set α),
      (∀ z, MeasurableSet (E z)) ∧ C = Set.pi (s : Set ℤ) E}
  have hcyl_pi : IsPiSystem cylSet := by
    rintro C₁ hC₁ C₂ hC₂ hne
    rcases hC₁ with rfl | ⟨s₁, E₁, hE₁, rfl⟩
    · simp at hne
    rcases hC₂ with rfl | ⟨s₂, E₂, hE₂, rfl⟩
    · simp at hne
    refine Or.inr ⟨s₁ ∪ s₂,
      fun z ↦ (if z ∈ s₁ then E₁ z else univ) ∩ (if z ∈ s₂ then E₂ z else univ),
      fun z ↦ ?_, ?_⟩
    · by_cases hz1 : z ∈ s₁ <;> by_cases hz2 : z ∈ s₂ <;>
        simp [hz1, hz2, hE₁ z, hE₂ z, (hE₁ z).inter (hE₂ z)]
    · ext ω
      simp only [mem_inter_iff, Set.mem_pi, Finset.coe_union, mem_union]
      constructor
      · rintro ⟨h1, h2⟩ z _
        refine ⟨?_, ?_⟩
        · by_cases hz1 : z ∈ s₁
          · have h1' := h1 z hz1; simp [hz1, h1']
          · simp [hz1]
        · by_cases hz2 : z ∈ s₂
          · have h2' := h2 z hz2; simp [hz2, h2']
          · simp [hz2]
      · intro h
        refine ⟨fun z hz1 ↦ ?_, fun z hz2 ↦ ?_⟩
        · have hz1' : z ∈ s₁ := Finset.mem_coe.mp hz1
          have hz := (h z (Or.inl hz1)).1
          by_cases hcond : z ∈ s₁
          · simp only [hcond, ↓reduceIte] at hz; exact hz
          · exact (hcond hz1').elim
        · have hz2' : z ∈ s₂ := Finset.mem_coe.mp hz2
          have hz := (h z (Or.inr hz2)).2
          by_cases hcond : z ∈ s₂
          · simp only [hcond, ↓reduceIte] at hz; exact hz
          · exact (hcond hz2').elim
  have hcyl_gen :
      MeasurableSpace.generateFrom cylSet = (inferInstance : MeasurableSpace (ℤ → α)) := by
    refine le_antisymm ?_ ?_
    · refine MeasurableSpace.generateFrom_le fun C hC ↦ ?_
      rcases hC with rfl | ⟨s, E, hE, rfl⟩
      · exact MeasurableSet.empty
      · exact MeasurableSet.pi s.finite_toSet.countable fun z _ ↦ hE z
    · refine iSup_le fun z ↦ ?_
      rintro _ ⟨F, hF, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨{z}, fun _ ↦ F, fun _ ↦ hF, ?_⟩)
      ext ω; simp
  have hind : ∀ (r : ℕ), r ≤ k + 1 →
      ∀ (B : Fin (k + 1) → Set (ℤ → α)), (∀ j, MeasurableSet (B j)) →
        (∀ j : Fin (k + 1), r ≤ j.1 → B j ∈ cylSet) →
        Tendsto (fun N : ℕ ↦ β.real (⋂ j : Fin (k + 1), S₀^[m N j] ⁻¹' B j))
          atTop (𝓝 (∏ j : Fin (k + 1), β.real (B j))) := by
    intro r
    induction r with
    | zero =>
      intro _ B _ hB_cyl
      by_cases hemp : ∃ j : Fin (k + 1), B j = ∅
      · rcases hemp with ⟨j₀, hj₀⟩
        have hterm0 (N : ℕ) : β.real (⋂ j : Fin (k + 1), S₀^[m N j] ⁻¹' B j) = 0 := by
          have hempty : (⋂ j : Fin (k + 1), S₀^[m N j] ⁻¹' B j) = ∅ :=
            eq_empty_of_forall_notMem fun ω hω ↦ by
              have h0 := mem_iInter.mp hω j₀
              rw [mem_preimage, hj₀] at h0
              exact h0
          rw [hempty, measureReal_empty]
        have hprod0 : (∏ j : Fin (k + 1), β.real (B j)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hj₀, measureReal_empty])
        simp_rw [hterm0, hprod0]
        exact tendsto_const_nhds
      · push Not at hemp
        have hnonemp (j : Fin (k + 1)) :
            ∃ (s : Finset ℤ) (E : ℤ → Set α),
              (∀ z, MeasurableSet (E z)) ∧ B j = Set.pi (s : Set ℤ) E := by
          rcases hB_cyl j (Nat.zero_le j.1) with h0 | hex
          · rcases hemp j with ⟨ω₀, hω₀⟩
            rw [h0] at hω₀
            exact hω₀.elim
          · exact hex
        choose s E hE hB_eq using hnonemp
        have hB_fun : B = fun j ↦ Set.pi (s j : Set ℤ) (E j) := funext hB_eq
        rw [hB_fun]
        exact hcyl s E hE
    | succ r ih =>
      intro hr B hB hB_cyl
      let j₀ : Fin (k + 1) := ⟨r, hr⟩
      obtain ⟨S_set, hS_eq⟩ : ∃ S_set, B j₀ = S_set := ⟨B j₀, rfl⟩
      have hS_meas : MeasurableSet S_set := hS_eq ▸ hB j₀
      induction S_set, hS_meas using MeasurableSpace.induction_on_inter
          hcyl_gen.symm hcyl_pi generalizing B with
      | empty =>
        have hj₀ : B j₀ = ∅ := hS_eq
        have hterm0 (N : ℕ) : β.real (⋂ j : Fin (k + 1), S₀^[m N j] ⁻¹' B j) = 0 := by
          have hempty : (⋂ j : Fin (k + 1), S₀^[m N j] ⁻¹' B j) = ∅ :=
            eq_empty_of_forall_notMem fun ω hω ↦ by
              have h0 := mem_iInter.mp hω j₀
              rw [mem_preimage, hj₀] at h0
              exact h0
          rw [hempty, measureReal_empty]
        have hprod0 : (∏ j : Fin (k + 1), β.real (B j)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hj₀, measureReal_empty])
        simp_rw [hterm0, hprod0]
        exact tendsto_const_nhds
      | basic C hC =>
        refine ih (Nat.le_of_succ_le hr) B hB fun j hj ↦ ?_
        rcases Nat.eq_or_lt_of_le hj with hjeq | hjgt
        · have hj_eq : j = j₀ := Fin.ext hjeq.symm
          exact hj_eq ▸ hS_eq.symm ▸ hC
        · exact hB_cyl j hjgt
      | compl C hC ihC =>
        have hBj₀_compl : B j₀ = Cᶜ := hS_eq
        let B_univ : Fin (k + 1) → Set (ℤ → α) := Function.update B j₀ univ
        let B_C : Fin (k + 1) → Set (ℤ → α) := Function.update B j₀ C
        have hB_univ_meas : ∀ j, MeasurableSet (B_univ j) := fun j ↦ by
          by_cases hj : j = j₀ <;> simp [B_univ, hj, hB j]
        have hB_C_meas : ∀ j, MeasurableSet (B_C j) := fun j ↦ by
          by_cases hj : j = j₀ <;> simp [B_C, hj, hB j, hC]
        have hlim_univ :
            Tendsto (fun N : ℕ ↦ β.real (⋂ j : Fin (k + 1), S₀^[m N j] ⁻¹' B_univ j))
              atTop (𝓝 (∏ j : Fin (k + 1), β.real (B_univ j))) := by
          refine ih (Nat.le_of_succ_le hr) B_univ hB_univ_meas fun j hj ↦ ?_
          rcases Nat.eq_or_lt_of_le hj with hjeq | hjgt
          · have hj_eq : j = j₀ := Fin.ext hjeq.symm
            refine Or.inr ⟨∅, fun _ ↦ univ, fun _ ↦ MeasurableSet.univ, ?_⟩
            simp [B_univ, hj_eq]
          · have hjne : j ≠ j₀ := fun h ↦ Nat.ne_of_gt hjgt (congrArg Fin.val h)
            simpa [B_univ, hjne] using hB_cyl j hjgt
        have hlim_C :
            Tendsto (fun N : ℕ ↦ β.real (⋂ j : Fin (k + 1), S₀^[m N j] ⁻¹' B_C j))
              atTop (𝓝 (∏ j : Fin (k + 1), β.real (B_C j))) :=
          ihC B_C hB_C_meas (fun j hj ↦ by
            have hjne : j ≠ j₀ := fun h ↦ Nat.ne_of_gt hj (congrArg Fin.val h)
            simpa [B_C, hjne] using hB_cyl j hj) (by simp [B_C])
        have hterm_sub (N : ℕ) :
            β.real (⋂ j : Fin (k + 1), S₀^[m N j] ⁻¹' B j) =
              β.real (⋂ j : Fin (k + 1), S₀^[m N j] ⁻¹' B_univ j) -
                β.real (⋂ j : Fin (k + 1), S₀^[m N j] ⁻¹' B_C j) := by
          let S_u := ⋂ j : Fin (k + 1), S₀^[m N j] ⁻¹' B_univ j
          let S_c := ⋂ j : Fin (k + 1), S₀^[m N j] ⁻¹' B_C j
          have hsub : S_c ⊆ S_u := by
            intro ω hω
            refine mem_iInter.mpr fun j ↦ ?_
            have hωj := mem_iInter.mp hω j
            by_cases hj : j = j₀
            · simp [B_univ, hj]
            · simpa [B_univ, B_C, hj] using hωj
          have hsdiff : S_u \ S_c = ⋂ j : Fin (k + 1), S₀^[m N j] ⁻¹' B j := by
            ext ω
            simp only [S_u, S_c, Set.mem_sdiff, mem_iInter, mem_preimage, B_univ, B_C,
              Function.update_apply]
            constructor
            · rintro ⟨hu, hnc⟩ j
              by_cases hj : j = j₀
              · subst hj
                rw [hBj₀_compl, mem_compl_iff]
                intro hωC
                apply hnc
                intro i
                by_cases hi : i = j₀
                · subst hi; simpa using hωC
                · simpa [hi] using hu i
              · simpa [hj] using hu j
            · intro hω
              refine ⟨fun j ↦ ?_, fun hc ↦ ?_⟩
              · by_cases hj : j = j₀
                · simp [hj]
                · simpa [hj] using hω j
              · have hω0 := hω j₀
                rw [hBj₀_compl, mem_compl_iff] at hω0
                have hc0 := hc j₀
                simp only [↓reduceIte] at hc0
                exact hω0 hc0
          have hSc_meas : MeasurableSet S_c :=
            MeasurableSet.iInter fun j ↦ (hS₀_mp.measurable.iterate (m N j)) (hB_C_meas j)
          rw [← hsdiff]
          exact measureReal_sdiff hsub hSc_meas (measure_ne_top β S_u)
        have hprod_sub :
            (∏ j : Fin (k + 1), β.real (B j)) =
              (∏ j : Fin (k + 1), β.real (B_univ j)) -
                (∏ j : Fin (k + 1), β.real (B_C j)) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
          have herase_u :
              (∏ j ∈ Finset.univ.erase j₀, β.real (B_univ j)) =
                ∏ j ∈ Finset.univ.erase j₀, β.real (B j) :=
            Finset.prod_congr rfl fun j hj ↦ by
              simp [B_univ, Finset.ne_of_mem_erase hj]
          have herase_c :
              (∏ j ∈ Finset.univ.erase j₀, β.real (B_C j)) =
                ∏ j ∈ Finset.univ.erase j₀, β.real (B j) :=
            Finset.prod_congr rfl fun j hj ↦ by
              simp [B_C, Finset.ne_of_mem_erase hj]
          rw [herase_u, herase_c]
          have hu0 : β.real (B_univ j₀) = 1 := by simp [B_univ]
          have hc0 : β.real (B_C j₀) = β.real C := by simp [B_C]
          have he0 : β.real (B j₀) = 1 - β.real C := by
            have hcompl_eq : Cᶜ = univ \ C := by ext x; simp
            rw [hBj₀_compl, hcompl_eq,
              measureReal_sdiff (subset_univ C) hC (measure_ne_top β univ)]
            simp
          rw [hu0, hc0, he0]; ring
        simp_rw [hterm_sub, hprod_sub]
        exact hlim_univ.sub hlim_C
      | iUnion f hdisj hf ihf =>
        have hBj₀_union : B j₀ = ⋃ i : ℕ, f i := hS_eq
        let B_i (i : ℕ) : Fin (k + 1) → Set (ℤ → α) := Function.update B j₀ (f i)
        have hB_i_meas (i : ℕ) : ∀ j, MeasurableSet (B_i i j) := fun j ↦ by
          by_cases hj : j = j₀ <;> simp [B_i, hj, hB j, hf i]
        have hlim_i (i : ℕ) :
            Tendsto (fun N : ℕ ↦ β.real (⋂ j : Fin (k + 1), S₀^[m N j] ⁻¹' B_i i j))
              atTop (𝓝 (∏ j : Fin (k + 1), β.real (B_i i j))) :=
          ihf i (B_i i) (hB_i_meas i) (fun j hj ↦ by
            have hjne : j ≠ j₀ := fun h ↦ Nat.ne_of_gt hj (congrArg Fin.val h)
            simpa [B_i, hjne] using hB_cyl j hj) (by simp [B_i])
        have hhasSum_real :
            ∀ (g : ℕ → Set (ℤ → α)), (∀ i, MeasurableSet (g i)) → Pairwise (Disjoint on g) →
              HasSum (fun i : ℕ ↦ β.real (g i)) (β.real (⋃ i : ℕ, g i)) := by
          intro g hg hg_disj
          let G : ℕ → Set (ℤ → α) := fun M ↦ ⋃ i ∈ Finset.range M, g i
          have hG_mono : Monotone G := fun a b hab ↦
            biUnion_subset_biUnion_left (Finset.range_mono hab)
          have hG_union : (⋃ M : ℕ, G M) = ⋃ i : ℕ, g i := by
            ext x
            simp only [G, mem_iUnion, Finset.mem_range, exists_prop]
            exact ⟨fun ⟨_, i, _, hx⟩ ↦ ⟨i, hx⟩, fun ⟨i, hx⟩ ↦ ⟨i + 1, i, Nat.lt_succ_self i, hx⟩⟩
          have hG_tend : Tendsto (fun M : ℕ ↦ β.real (G M)) atTop (𝓝 (β.real (⋃ i : ℕ, g i))) := by
            rw [← hG_union]
            exact (ENNReal.tendsto_toReal (measure_ne_top β _)).comp
              (tendsto_measure_iUnion_atTop hG_mono)
          have hG_sum (M : ℕ) : β.real (G M) = ∑ i ∈ Finset.range M, β.real (g i) :=
            measureReal_biUnion_finset
              (fun i _ j _ hij ↦ hg_disj hij) (fun i _ ↦ hg i)
          simp_rw [hG_sum] at hG_tend
          exact (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ measureReal_nonneg) _).mpr hG_tend
        let restProd : ℝ := ∏ j ∈ Finset.univ.erase j₀, β.real (B j)
        have hsum_f : HasSum (fun i : ℕ ↦ β.real (f i)) (β.real (⋃ i : ℕ, f i)) :=
          hhasSum_real f hf hdisj
        have hsum_prod : HasSum (fun i : ℕ ↦ ∏ j : Fin (k + 1), β.real (B_i i j))
            (∏ j : Fin (k + 1), β.real (B j)) := by
          have hterm_i (i : ℕ) :
              (∏ j : Fin (k + 1), β.real (B_i i j)) = β.real (f i) * restProd := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
            have herase :
                (∏ j ∈ Finset.univ.erase j₀, β.real (B_i i j)) = restProd :=
              Finset.prod_congr rfl fun j hj ↦ by
                simp [B_i, Finset.ne_of_mem_erase hj]
            rw [herase]; simp [B_i]
          have htot :
              (∏ j : Fin (k + 1), β.real (B j)) = β.real (⋃ i : ℕ, f i) * restProd := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), hBj₀_union]
          simp_rw [hterm_i, htot]
          exact hsum_f.mul_right restProd
        have hterm_tsum (N : ℕ) :
            HasSum (fun i : ℕ ↦ β.real (⋂ j : Fin (k + 1), S₀^[m N j] ⁻¹' B_i i j))
              (β.real (⋂ j : Fin (k + 1), S₀^[m N j] ⁻¹' B j)) := by
          have hunion_eq :
              (⋃ i : ℕ, ⋂ j : Fin (k + 1), S₀^[m N j] ⁻¹' B_i i j) =
                ⋂ j : Fin (k + 1), S₀^[m N j] ⁻¹' B j := by
            ext ω
            simp only [mem_iUnion, mem_iInter, mem_preimage, B_i, Function.update_apply]
            constructor
            · rintro ⟨i, hi⟩ j
              by_cases hj : j = j₀
              · subst hj
                rw [hBj₀_union, mem_iUnion]
                exact ⟨i, by simpa using hi j₀⟩
              · simpa [hj] using hi j
            · intro hω
              have hω0 := hω j₀
              rw [hBj₀_union, mem_iUnion] at hω0
              rcases hω0 with ⟨i, hωi⟩
              refine ⟨i, fun j ↦ ?_⟩
              by_cases hj : j = j₀
              · subst hj; simpa using hωi
              · simpa [hj] using hω j
          rw [← hunion_eq]
          refine hhasSum_real
            (fun i ↦ ⋂ j : Fin (k + 1), S₀^[m N j] ⁻¹' B_i i j)
            (fun i ↦ MeasurableSet.iInter fun j ↦
              (hS₀_mp.measurable.iterate (m N j)) (hB_i_meas i j))
            fun a b hab ↦ disjoint_left.mpr fun ω hωa hωb ↦ ?_
          have ha0 := mem_iInter.mp hωa j₀
          have hb0 := mem_iInter.mp hωb j₀
          simp only [B_i, Function.update_self, mem_preimage] at ha0 hb0
          exact disjoint_left.mp (hdisj hab) ha0 hb0
        let a (N i : ℕ) : ℝ := β.real (⋂ j : Fin (k + 1), S₀^[m N j] ⁻¹' B_i i j)
        let L (i : ℕ) : ℝ := ∏ j : Fin (k + 1), β.real (B_i i j)
        let g (i : ℕ) : ℝ := β.real (f i)
        have ha_nonneg (N i : ℕ) : 0 ≤ a N i := measureReal_nonneg
        have ha_le (N i : ℕ) : a N i ≤ g i := by
          have hpre_eq : β.real (S₀^[m N j₀] ⁻¹' f i) = g i :=
            (hS₀_mp.iterate (m N j₀)).measureReal_preimage (hf i).nullMeasurableSet
          rw [← hpre_eq]
          refine measureReal_mono fun ω hω ↦ ?_
          have hω0 := mem_iInter.mp hω j₀
          simpa [B_i] using hω0
        have hL_nonneg (i : ℕ) : 0 ≤ L i :=
          ge_of_tendsto' (hlim_i i) fun N ↦ ha_nonneg N i
        have hL_le (i : ℕ) : L i ≤ g i :=
          le_of_tendsto' (hlim_i i) fun N ↦ ha_le N i
        have h_dom_conv :
            Tendsto (fun N : ℕ ↦ ∑' i : ℕ, a N i) atTop (𝓝 (∑' i : ℕ, L i)) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          have hg_summable : Summable g := hsum_f.summable
          have hg_tend := hg_summable.hasSum.tendsto_sum_nat
          rw [Metric.tendsto_atTop] at hg_tend
          obtain ⟨M, hM⟩ := hg_tend (ε / 3) (by linarith)
          have htail_g : (∑' i : ℕ, g i) - (∑ i ∈ Finset.range M, g i) < ε / 3 := by
            have hle : (∑ i ∈ Finset.range M, g i) ≤ ∑' i : ℕ, g i :=
              hg_summable.sum_le_tsum (Finset.range M) (fun _ _ ↦ measureReal_nonneg)
            have hd := hM M le_rfl
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hd
            exact hd
          have htail_g_shift : (∑' i : ℕ, g (i + M)) < ε / 3 := by
            have hsplit := hg_summable.sum_add_tsum_nat_add M
            linarith
          have hfin_tend :
              Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range M, a N i) atTop
                (𝓝 (∑ i ∈ Finset.range M, L i)) := by
            clear hM htail_g htail_g_shift
            induction M with
            | zero => simp
            | succ M ihM =>
              simp_rw [Finset.sum_range_succ]
              exact ihM.add (hlim_i M)
          rw [Metric.tendsto_atTop] at hfin_tend
          obtain ⟨N₀, hN₀⟩ := hfin_tend (ε / 3) (by linarith)
          refine ⟨N₀, fun N hN ↦ ?_⟩
          have ha_summable : Summable (a N) := (hterm_tsum N).summable
          have hL_summable : Summable L := hsum_prod.summable
          have htail_a : (∑' i : ℕ, a N i) - (∑ i ∈ Finset.range M, a N i) < ε / 3 := by
            rw [← ha_summable.sum_add_tsum_nat_add M, add_sub_cancel_left]
            exact lt_of_le_of_lt ((ha_summable.comp_injective (add_left_injective M)).tsum_le_tsum
              (fun i ↦ ha_le N (i + M)) (hg_summable.comp_injective (add_left_injective M)))
              htail_g_shift
          have htail_L : (∑' i : ℕ, L i) - (∑ i ∈ Finset.range M, L i) < ε / 3 := by
            rw [← hL_summable.sum_add_tsum_nat_add M, add_sub_cancel_left]
            exact lt_of_le_of_lt ((hL_summable.comp_injective (add_left_injective M)).tsum_le_tsum
              (fun i ↦ hL_le (i + M)) (hg_summable.comp_injective (add_left_injective M)))
              htail_g_shift
          have ha_ge : (∑ i ∈ Finset.range M, a N i) ≤ ∑' i : ℕ, a N i :=
            ha_summable.sum_le_tsum (Finset.range M) (fun i _ ↦ ha_nonneg N i)
          have hL_ge : (∑ i ∈ Finset.range M, L i) ≤ ∑' i : ℕ, L i :=
            hL_summable.sum_le_tsum (Finset.range M) (fun i _ ↦ hL_nonneg i)
          have hd_fin := hN₀ N hN
          rw [Real.dist_eq] at hd_fin ⊢
          have habs_a : |(∑' i : ℕ, a N i) - (∑ i ∈ Finset.range M, a N i)| < ε / 3 := by
            rwa [abs_of_nonneg (sub_nonneg.mpr ha_ge)]
          have habs_L : |(∑' i : ℕ, L i) - (∑ i ∈ Finset.range M, L i)| < ε / 3 := by
            rwa [abs_of_nonneg (sub_nonneg.mpr hL_ge)]
          calc
            |(∑' i : ℕ, a N i) - (∑' i : ℕ, L i)| =
                |((∑' i : ℕ, a N i) - (∑ i ∈ Finset.range M, a N i)) +
                  ((∑ i ∈ Finset.range M, a N i) - (∑ i ∈ Finset.range M, L i)) -
                  ((∑' i : ℕ, L i) - (∑ i ∈ Finset.range M, L i))| := by ring_nf
            _ ≤ |((∑' i : ℕ, a N i) - (∑ i ∈ Finset.range M, a N i)) +
                  ((∑ i ∈ Finset.range M, a N i) - (∑ i ∈ Finset.range M, L i))| +
                  |(∑' i : ℕ, L i) - (∑ i ∈ Finset.range M, L i)| := abs_sub _ _
            _ ≤ |(∑' i : ℕ, a N i) - (∑ i ∈ Finset.range M, a N i)| +
                  |(∑ i ∈ Finset.range M, a N i) - (∑ i ∈ Finset.range M, L i)| +
                  |(∑' i : ℕ, L i) - (∑ i ∈ Finset.range M, L i)| := by
                gcongr; exact abs_add_le _ _
            _ < ε / 3 + ε / 3 + ε / 3 := by linarith
            _ = ε := by ring
        have h_rw :
            (fun N : ℕ ↦ β.real (⋂ j : Fin (k + 1), S₀^[m N j] ⁻¹' B j)) =
              (fun N : ℕ ↦ ∑' i : ℕ, a N i) :=
          funext fun N ↦ (hterm_tsum N).tsum_eq.symm
        rw [h_rw, ← hsum_prod.tsum_eq]
        exact h_dom_conv
  exact hind (k + 1) le_rfl A hA fun j hj ↦ (Nat.not_lt.mpr hj j.2).elim

end Papers.arxiv_2411_13486
