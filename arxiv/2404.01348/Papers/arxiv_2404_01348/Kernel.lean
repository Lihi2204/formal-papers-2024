module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David J. Aldous and Shi Feng,
"Markov chains and mappings of distributions on compact spaces", arXiv:2404.01348 (v1),
https://arxiv.org/abs/2404.01348v1. Original paper copyright (c) 2024 David J. Aldous and Shi Feng,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Invariance

/-!
# Nearest-$j$-of-$k$ Transition Kernel and Omnipresent Invariant Distributions

This module formalizes the nearest-$j$-of-$k$ Markov transition kernel $K^{\theta, j, k}$ on a
compact metric space $S$ from Section 1 of David J. Aldous and Shi Feng, *Markov chains and mappings
of distributions on compact spaces* (`arXiv:2404.01348v1`).

## Main declarations

- `Papers.arxiv_2404_01348.nthNearestIdx`, `Papers.arxiv_2404_01348.nthNearest`: deterministic
  selection of the $j$-th nearest sample in a $k$-tuple `(y : Fin k → S)` from `s : S`, breaking
  ties by index order via `Tuple.sort`.
- `Papers.arxiv_2404_01348.nearestOrderKernel`: the Markov transition kernel $K^{\theta, j, k}$
  sending `s : S` to the pushforward of the product measure $\theta^{\otimes k}$ under
  `fun y ↦ nthNearest j s y`.
- `Papers.arxiv_2404_01348.map_nearestOrderKernel_isometryEquiv`,
  `Papers.arxiv_2404_01348.invariant_map_isometryEquiv_of_invariant`: isometry equivariance
  (Section 1 remark (e)).
- `Papers.arxiv_2404_01348.nearestOrderKernel_invariant_dirac`,
  `Papers.arxiv_2404_01348.nearestOrderKernel_invariant_twoPoint`: invariance of the omnipresent
  distributions $\delta_s$ and $\frac{1}{2}(\delta_{s_1} + \delta_{s_2})$ (Section 1 remark (c)).
- `Papers.arxiv_2404_01348.nearestOrderKernel_apply_perm`: permutation-invariance of i.i.d.
  sampling order, showing index-order tie-breaking equals uniform random tie-breaking.

## Source correspondence

`main.tex` (Section 1):
- Lines 86–92 and 260–269: definition of $K^{\theta,j,k}$ and tie-breaking by index order.
- Lines 131–138 (Remark (c)): omnipresent invariant measures $\delta_s$ and
  $\delta_{s_1, s_2} = \frac{1}{2}(\delta_{s_1} + \delta_{s_2})$.
- Lines 149–152 (Remark (e)): equivariance of $K^{\theta,j,k}$ and invariance under isometries.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2404_01348

section Selection

variable {S : Type*}

/-- The index in `Fin k` achieving the `j`-th smallest distance from `s : S` among `y : Fin k → S`,
breaking ties by increasing index via `Tuple.sort`. -/
noncomputable def nthNearestIdx [PseudoMetricSpace S] {k : ℕ} (j : Fin k) (s : S)
    (y : Fin k → S) : Fin k :=
  Tuple.sort (fun i ↦ dist s (y i)) j

/-- Definitional unfolding of `nthNearestIdx`. -/
theorem nthNearestIdx_def [PseudoMetricSpace S] {k : ℕ} (j : Fin k) (s : S) (y : Fin k → S) :
    nthNearestIdx j s y = Tuple.sort (fun i ↦ dist s (y i)) j := rfl

/-- The `j`-th nearest point to `s` among `y : Fin k → S`, breaking ties by index order. -/
noncomputable def nthNearest [PseudoMetricSpace S] {k : ℕ} (j : Fin k) (s : S)
    (y : Fin k → S) : S :=
  y (nthNearestIdx j s y)

/-- Definitional unfolding of `nthNearest`. -/
theorem nthNearest_def [PseudoMetricSpace S] {k : ℕ} (j : Fin k) (s : S) (y : Fin k → S) :
    nthNearest j s y = y (nthNearestIdx j s y) := rfl

/-- `nthNearestIdx` is injective in `j` (its values as `j` varies form a permutation of `Fin k`). -/
theorem injective_nthNearestIdx [PseudoMetricSpace S] {k : ℕ} (s : S) (y : Fin k → S) :
    Function.Injective (fun j : Fin k ↦ nthNearestIdx j s y) :=
  (Tuple.sort (fun i ↦ dist s (y i))).injective

/-- `nthNearestIdx` is monotone in distance: `j₁ ≤ j₂` implies
`dist s (nthNearest j₁ s y) ≤ dist s (nthNearest j₂ s y)`. -/
theorem dist_nthNearest_mono [PseudoMetricSpace S] {k : ℕ} (s : S) (y : Fin k → S)
    {j₁ j₂ : Fin k} (hj : j₁ ≤ j₂) :
    dist s (nthNearest j₁ s y) ≤ dist s (nthNearest j₂ s y) :=
  Tuple.monotone_sort (fun i ↦ dist s (y i)) hj

/-- Under a permutation `σ : Equiv.Perm (Fin k)` of the sample tuple, the sorted distances match. -/
theorem dist_nthNearest_comp_perm [PseudoMetricSpace S] {k : ℕ} (j : Fin k) (s : S) (y : Fin k → S)
    (σ : Equiv.Perm (Fin k)) :
    dist s (nthNearest j s (y ∘ σ)) = dist s (nthNearest j s y) := by
  have h := congrFun
    (Tuple.comp_perm_comp_sort_eq_comp_sort (f := fun i ↦ dist s (y i)) (σ := σ)) j
  exact h

private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma finTwo_sort_zero [PseudoMetricSpace S] (s : S) (y : Fin 2 → S) :
    Tuple.sort (fun i ↦ dist s (y i)) 0 = if dist s (y 0) ≤ dist s (y 1) then 0 else 1 := by
  let σ := Tuple.sort (fun i ↦ dist s (y i))
  have hm := Tuple.monotone_sort (fun i ↦ dist s (y i))
  have hs := Tuple.isStable_sort (fun i ↦ dist s (y i))
  have h01 : (0 : Fin 2) ≤ 1 := by decide
  by_cases hdist : dist s (y 0) ≤ dist s (y 1)
  · simp only [hdist, ↓reduceIte]
    rcases fin_two_cases (σ 0) with h0 | h0
    · exact h0
    · have h1 : σ 1 = 0 := by
        rcases fin_two_cases (σ 1) with h1 | h1
        · exact h1
        · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
      have hmono : dist s (y 1) ≤ dist s (y 0) := by
        have := hm h01
        change dist s (y (σ 0)) ≤ dist s (y (σ 1)) at this
        rwa [h0, h1] at this
      have heq : dist s (y (σ 0)) = dist s (y (σ 1)) := by
        rw [h0, h1]; exact le_antisymm hmono hdist
      have hst : σ 0 ≤ σ 1 := hs h01 heq
      rw [h0, h1] at hst
      exact absurd hst (by decide)
  · simp only [hdist, ↓reduceIte]
    rcases fin_two_cases (σ 0) with h0 | h0
    · have h1 : σ 1 = 1 := by
        rcases fin_two_cases (σ 1) with h1 | h1
        · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
        · exact h1
      have hmono : dist s (y 0) ≤ dist s (y 1) := by
        have := hm h01
        change dist s (y (σ 0)) ≤ dist s (y (σ 1)) at this
        rwa [h0, h1] at this
      exact absurd hmono hdist
    · exact h0

/-- On a 2-tuple `(y 0, y 1)`, `nthNearest 0 s y` chooses `y 0` unless
`dist s (y 1) < dist s (y 0)`. -/
@[simp]
theorem nthNearest_finTwo_zero [PseudoMetricSpace S] (s : S) (y : Fin 2 → S) :
    nthNearest 0 s y = if dist s (y 0) ≤ dist s (y 1) then y 0 else y 1 := by
  rw [nthNearest, nthNearestIdx, finTwo_sort_zero]
  split_ifs <;> rfl

/-- On a 2-tuple `(y 0, y 1)`, `nthNearest 1 s y` chooses `y 1` when `dist s (y 0) ≤ dist s (y 1)`
and `y 0` otherwise. -/
@[simp]
theorem nthNearest_finTwo_one [PseudoMetricSpace S] (s : S) (y : Fin 2 → S) :
    nthNearest 1 s y = if dist s (y 0) ≤ dist s (y 1) then y 1 else y 0 := by
  let σ := Tuple.sort (fun i ↦ dist s (y i))
  have h0 := finTwo_sort_zero s y
  change y (σ 1) = _
  by_cases hdist : dist s (y 0) ≤ dist s (y 1)
  · simp only [hdist, ↓reduceIte] at h0 ⊢
    have h1 : σ 1 = 1 := by
      rcases fin_two_cases (σ 1) with h1 | h1
      · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
      · exact h1
    rw [h1]
  · simp only [hdist, ↓reduceIte] at h0 ⊢
    have h1 : σ 1 = 0 := by
      rcases fin_two_cases (σ 1) with h1 | h1
      · exact h1
      · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
    rw [h1]

/-- For an isometric equivalence `ι : S ≃ᵢ T`, `nthNearestIdx` is unchanged by mapping `(s, y)`
through `ι`. -/
@[simp]
theorem nthNearestIdx_comp_isometryEquiv {T : Type*} [PseudoMetricSpace S] [PseudoMetricSpace T]
    (ι : S ≃ᵢ T) {k : ℕ} (j : Fin k) (s : S) (y : Fin k → S) :
    nthNearestIdx j (ι s) (fun i ↦ ι (y i)) = nthNearestIdx j s y := by
  simp [nthNearestIdx, ι.dist_eq]

/-- For an isometric equivalence `ι : S ≃ᵢ T`, `nthNearest` commutes with `ι`. -/
@[simp]
theorem nthNearest_comp_isometryEquiv {T : Type*} [PseudoMetricSpace S] [PseudoMetricSpace T]
    (ι : S ≃ᵢ T) {k : ℕ} (j : Fin k) (s : S) (y : Fin k → S) :
    nthNearest j (ι s) (fun i ↦ ι (y i)) = ι (nthNearest j s y) := by
  simp [nthNearest]

/-- Characterization of the fiber `{p : S × (Fin k → S) | nthNearestIdx j p.1 p.2 = i}` via
finite permutations `σ` sending `j` to `i`. -/
theorem preimage_nthNearestIdx_singleton [PseudoMetricSpace S] {k : ℕ} (j i : Fin k) :
    (fun p : S × (Fin k → S) ↦ nthNearestIdx j p.1 p.2) ⁻¹' {i} =
      ⋃ (σ : Equiv.Perm (Fin k)) (_ : σ j = i),
        {p : S × (Fin k → S) |
          (∀ a b : Fin k, a < b →
            dist p.1 (p.2 (σ a)) < dist p.1 (p.2 (σ b)) ∨
              (dist p.1 (p.2 (σ a)) = dist p.1 (p.2 (σ b)) ∧ σ a < σ b))} := by
  ext ⟨s, y⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · intro hi
    refine ⟨Tuple.sort (fun m ↦ dist s (y m)), hi, fun a b hab ↦ ?_⟩
    have hm := Tuple.monotone_sort (fun m ↦ dist s (y m)) hab.le
    rcases lt_or_eq_of_le hm with hlt | heq
    · exact Or.inl hlt
    · have hst := Tuple.isStable_sort (fun m ↦ dist s (y m)) hab.le heq
      exact Or.inr ⟨heq, lt_of_le_of_ne hst ((Tuple.sort _).injective.ne hab.ne)⟩
  · rintro ⟨σ, hσj, hcond⟩
    have hσ : σ = Tuple.sort (fun m ↦ dist s (y m)) := by
      rw [Tuple.eq_sort_iff]
      refine ⟨fun a b hab ↦ ?_, fun a b hab heq ↦ ?_⟩
      · rcases hab.eq_or_lt with rfl | hlt
        · exact le_rfl
        · rcases hcond a b hlt with h | ⟨h, _⟩
          · exact h.le
          · exact h.le
      · rcases hab.eq_or_lt with rfl | hlt
        · exact le_rfl
        · rcases hcond a b hlt with h | ⟨_, hst⟩
          · exact absurd (by simpa only [Function.comp_apply] using heq) h.ne
          · exact hst.le
    rw [nthNearestIdx, ← hσ, hσj]

/-- Joint measurability of `nthNearestIdx j` on `S × (Fin k → S)` whenever `S` has a
second-countable Borel metric structure. -/
theorem measurable_nthNearestIdx [PseudoMetricSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] [SecondCountableTopology S] {k : ℕ} (j : Fin k) :
    Measurable (fun p : S × (Fin k → S) ↦ nthNearestIdx j p.1 p.2) := by
  refine measurable_to_countable' fun i ↦ ?_
  rw [preimage_nthNearestIdx_singleton j i]
  refine MeasurableSet.iUnion fun σ ↦ MeasurableSet.iUnion fun _ ↦ ?_
  have hmeas_d : ∀ u : Fin k, Measurable (fun p : S × (Fin k → S) ↦ dist p.1 (p.2 u)) := fun u ↦ by
    change Measurable ((fun q : S × S ↦ dist q.1 q.2) ∘ fun p : S × (Fin k → S) ↦ (p.1, p.2 u))
    exact measurable_dist.comp (measurable_fst.prodMk ((measurable_pi_apply u).comp measurable_snd))
  have hset : {p : S × (Fin k → S) | ∀ a b : Fin k, a < b →
      dist p.1 (p.2 (σ a)) < dist p.1 (p.2 (σ b)) ∨
        (dist p.1 (p.2 (σ a)) = dist p.1 (p.2 (σ b)) ∧ σ a < σ b)} =
      ⋂ (a : Fin k) (b : Fin k) (_ : a < b),
        ({p : S × (Fin k → S) | dist p.1 (p.2 (σ a)) < dist p.1 (p.2 (σ b))} ∪
          ({p : S × (Fin k → S) | dist p.1 (p.2 (σ a)) = dist p.1 (p.2 (σ b))} ∩
            {p : S × (Fin k → S) | σ a < σ b})) := by
    ext p; simp
  rw [hset]
  refine MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ MeasurableSet.iInter fun _ ↦ ?_
  refine (measurableSet_lt (hmeas_d (σ a)) (hmeas_d (σ b))).union ?_
  refine MeasurableSet.inter ?_ (MeasurableSet.const (σ a < σ b))
  exact measurableSet_eq_fun (hmeas_d (σ a)) (hmeas_d (σ b))

/-- Joint measurability of `nthNearest j` on `S × (Fin k → S)`. -/
theorem measurable_nthNearest [PseudoMetricSpace S] [MeasurableSpace S]
    [BorelSpace S] [SecondCountableTopology S] {k : ℕ} (j : Fin k) :
    Measurable (fun p : S × (Fin k → S) ↦ nthNearest j p.1 p.2) := by
  have hpi : Measurable (fun q : (S × (Fin k → S)) × Fin k ↦ q.1.2 q.2) :=
    measurable_from_prod_countable_left fun i ↦ (measurable_pi_apply i).comp measurable_snd
  exact hpi.comp (measurable_id.prodMk (measurable_nthNearestIdx j))

/-- Measurability of `nthNearest j s` in the tuple `y : Fin k → S` for a fixed `s : S`. -/
theorem measurable_nthNearest_apply [PseudoMetricSpace S] [MeasurableSpace S]
    [BorelSpace S] [SecondCountableTopology S] {k : ℕ} (j : Fin k) (s : S) :
    Measurable (nthNearest j s) := by
  change Measurable ((fun p : S × (Fin k → S) ↦ nthNearest j p.1 p.2) ∘ fun y ↦ (s, y))
  exact (measurable_nthNearest j).comp (measurable_const.prodMk measurable_id)

end Selection

section KernelDef

variable {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S] [BorelSpace S]
  [SecondCountableTopology S]

/-- **The nearest-`j`-of-`k` Markov transition kernel** `K^{θ, j, k}` on `S`: from state `s : S`,
draw `k` i.i.d. samples from `θ` (`Measure.pi (fun _ : Fin k ↦ θ)`) and jump to the `j`-th
nearest sample `nthNearest j s y`, breaking ties by index order. -/
noncomputable def nearestOrderKernel (θ : Measure S) [IsProbabilityMeasure θ]
    {k : ℕ} (j : Fin k) : Kernel S S where
  toFun s := (Measure.pi fun _ : Fin k ↦ θ).map (nthNearest j s)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    let f : S × (Fin k → S) → S := fun p ↦ nthNearest j p.1 p.2
    have hf : Measurable f := measurable_nthNearest j
    have hfunc : (fun s : S ↦ (Measure.pi fun _ : Fin k ↦ θ).map (nthNearest j s) A) =
        fun s : S ↦ (Measure.pi fun _ : Fin k ↦ θ) (Prod.mk s ⁻¹' (f ⁻¹' A)) := by
      ext s
      rw [Measure.map_apply (measurable_nthNearest_apply j s) hA]
      rfl
    rw [hfunc]
    exact measurable_measure_prodMk_left (hf hA)

/-- Definitional unfolding of `nearestOrderKernel`. -/
theorem nearestOrderKernel_def (θ : Measure S) [IsProbabilityMeasure θ] {k : ℕ} (j : Fin k) :
    ⇑(nearestOrderKernel θ j) = fun s ↦ (Measure.pi fun _ : Fin k ↦ θ).map (nthNearest j s) :=
  rfl

/-- Row evaluation of `nearestOrderKernel`. -/
@[simp, grind =]
theorem nearestOrderKernel_apply (θ : Measure S) [IsProbabilityMeasure θ] {k : ℕ} (j : Fin k)
    (s : S) :
    nearestOrderKernel θ j s = (Measure.pi fun _ : Fin k ↦ θ).map (nthNearest j s) := rfl

/-- `nearestOrderKernel θ j` is always a Markov kernel. -/
instance instIsMarkovKernelNearestOrderKernel (θ : Measure S) [IsProbabilityMeasure θ]
    {k : ℕ} (j : Fin k) : IsMarkovKernel (nearestOrderKernel θ j) :=
  ⟨fun s ↦ by
    rw [nearestOrderKernel_apply]
    infer_instance⟩

/-- Setwise evaluation of `nearestOrderKernel θ j s A` for measurable `A`. -/
theorem nearestOrderKernel_apply_measurable (θ : Measure S) [IsProbabilityMeasure θ]
    {k : ℕ} (j : Fin k) (s : S) {A : Set S} (hA : MeasurableSet A) :
    nearestOrderKernel θ j s A = (Measure.pi fun _ : Fin k ↦ θ) (nthNearest j s ⁻¹' A) := by
  rw [nearestOrderKernel_apply, Measure.map_apply (measurable_nthNearest_apply j s) hA]

/-- For any permutation `σ : Equiv.Perm (Fin k)` of the `k` i.i.d. draws, the pushforward law
under `fun y ↦ nthNearest j s (y ∘ σ)` agrees with `nearestOrderKernel θ j s`. (This formalizes
that index-order tie-breaking has the same law as uniform random tie-breaking under i.i.d.
sampling.) -/
theorem nearestOrderKernel_apply_perm (θ : Measure S) [IsProbabilityMeasure θ]
    {k : ℕ} (j : Fin k) (s : S) (σ : Equiv.Perm (Fin k)) :
    (Measure.pi fun _ : Fin k ↦ θ).map (fun y ↦ nthNearest j s (y ∘ σ)) =
      nearestOrderKernel θ j s := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ S) σ.symm
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin k ↦ θ) (Measure.pi fun _ : Fin k ↦ θ) :=
    measurePreserving_piCongrLeft (fun _ : Fin k ↦ θ) σ.symm
  have hcomp : (nthNearest j s ∘ ⇑e) = fun y ↦ nthNearest j s (y ∘ σ) := by
    ext y
    change nthNearest j s (Equiv.piCongrLeft (fun _ : Fin k ↦ S) σ.symm y) =
      nthNearest j s (y ∘ σ)
    congr 1
    funext i
    rw [Equiv.piCongrLeft_apply_eq_cast]
    simp
  rw [← hcomp, ← Measure.map_map (measurable_nthNearest_apply j s) e.measurable,
    hmp.map_eq, nearestOrderKernel_apply]

/-- For any measure `μ`, the pushforward of `μ` under `nearestOrderKernel θ j` evaluates on
measurable `A` via the product measure `Measure.pi (fun _ : Fin k ↦ θ)`. -/
theorem comp_nearestOrderKernel_apply (θ μ : Measure S) [IsProbabilityMeasure θ]
    {k : ℕ} (j : Fin k) {A : Set S} (hA : MeasurableSet A) :
    (nearestOrderKernel θ j ∘ₘ μ) A =
      ∫⁻ s, (Measure.pi fun _ : Fin k ↦ θ) {y | nthNearest j s y ∈ A} ∂μ := by
  rw [Measure.bind_apply hA (nearestOrderKernel θ j).aemeasurable]
  refine lintegral_congr fun s ↦ ?_
  rw [nearestOrderKernel_apply_measurable θ j s hA]
  rfl

/-- **Isometry equivariance (Section 1 Remark (e))**: for any isometric equivalence `ι : S ≃ᵢ T`,
pushing forward `nearestOrderKernel θ j s` by `ι` gives `nearestOrderKernel (θ.map ι) j (ι s)`. -/
theorem map_nearestOrderKernel_isometryEquiv {T : Type*} [PseudoMetricSpace T]
    [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
    (θ : Measure S) [IsProbabilityMeasure θ] {k : ℕ} (j : Fin k) (ι : S ≃ᵢ T) (s : S) :
    (nearestOrderKernel θ j s).map ι = nearestOrderKernel (θ.map ι) j (ι s) := by
  have hι_meas : Measurable ι := ι.continuous.measurable
  have h_prod : Measure.pi (fun _ : Fin k ↦ θ.map ι) =
      (Measure.pi fun _ : Fin k ↦ θ).map (fun (y : Fin k → S) (i : Fin k) ↦ ι (y i)) := by
    refine (Measure.pi_map_pi (f := fun (_ : Fin k) (x : S) ↦ ι x)
      fun _ ↦ hι_meas.aemeasurable).symm
  have hmap1 : (nearestOrderKernel θ j s).map ι =
      (Measure.pi fun _ : Fin k ↦ θ).map (fun y ↦ ι (nthNearest j s y)) := by
    rw [nearestOrderKernel_apply, Measure.map_map hι_meas (measurable_nthNearest_apply j s)]
    rfl
  have hmap2 : nearestOrderKernel (θ.map ι) j (ι s) =
      (Measure.pi fun _ : Fin k ↦ θ).map (fun y ↦ nthNearest j (ι s) (fun i ↦ ι (y i))) := by
    rw [nearestOrderKernel_apply, h_prod]
    have hcomp_m : Measurable (fun (y : Fin k → S) (i : Fin k) ↦ ι (y i)) :=
      measurable_pi_iff.mpr fun i ↦ hι_meas.comp (measurable_pi_apply i)
    rw [Measure.map_map (measurable_nthNearest_apply j (ι s)) hcomp_m]
    rfl
  rw [hmap1, hmap2]
  congr 1
  ext y
  exact (nthNearest_comp_isometryEquiv ι j s y).symm

/-- **Symmetry preservation (Section 1 Remark (e))**: if `θ` is invariant under an isometry
`ι : S ≃ᵢ S`, then any measure `π` invariant under `nearestOrderKernel θ j` remains invariant after
pushing forward by `ι`. -/
theorem invariant_map_isometryEquiv_of_invariant (θ π : Measure S) [IsProbabilityMeasure θ]
    {k : ℕ} (j : Fin k) (ι : S ≃ᵢ S) (hθ : θ.map ι = θ)
    (hπ : (nearestOrderKernel θ j).Invariant π) :
    (nearestOrderKernel θ j).Invariant (π.map ι) := by
  have hι_meas : Measurable ι := ι.continuous.measurable
  rw [Kernel.Invariant]
  ext A hA
  calc
    (nearestOrderKernel θ j ∘ₘ π.map ι) A
      = ∫⁻ s, nearestOrderKernel θ j (ι s) A ∂π := by
          rw [Measure.bind_apply hA (nearestOrderKernel θ j).aemeasurable,
            lintegral_map ((nearestOrderKernel θ j).measurable_coe hA) hι_meas]
    _ = ∫⁻ s, nearestOrderKernel (θ.map ι) j (ι s) A ∂π := by simp only [hθ]
    _ = ∫⁻ s, (nearestOrderKernel θ j s).map ι A ∂π := by
          refine lintegral_congr fun s ↦ ?_
          rw [map_nearestOrderKernel_isometryEquiv θ j ι s]
    _ = ∫⁻ s, nearestOrderKernel θ j s (ι ⁻¹' A) ∂π := by
          refine lintegral_congr fun s ↦ ?_
          rw [Measure.map_apply hι_meas hA]
    _ = (nearestOrderKernel θ j ∘ₘ π) (ι ⁻¹' A) := by
          rw [Measure.bind_apply (hA.preimage hι_meas) (nearestOrderKernel θ j).aemeasurable]
    _ = π (ι ⁻¹' A) := by rw [hπ.def]
    _ = (π.map ι) A := (Measure.map_apply hι_meas hA).symm

end KernelDef

section Omnipresent

variable {S : Type*} [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]

omit [MetricSpace S] [CompactSpace S] [BorelSpace S] in
private lemma pi_dirac_const (s : S) (k : ℕ) :
    (Measure.pi fun _ : Fin k ↦ Measure.dirac s) = Measure.dirac (fun _ : Fin k ↦ s) := by
  refine Measure.pi_eq (μ := fun _ : Fin k ↦ Measure.dirac s)
    (μ' := Measure.dirac (fun _ : Fin k ↦ s)) fun A hA ↦ ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi fun i ↦ hA i)]
  by_cases h : (fun _ : Fin k ↦ s) ∈ Set.univ.pi A
  · simp only [Set.mem_pi, Set.mem_univ, forall_true_left] at h
    rw [Set.indicator_of_mem (by simpa only [Set.mem_pi, Set.mem_univ, forall_true_left])]
    simp only [Pi.one_apply]
    refine (Finset.prod_eq_one fun i _ ↦ ?_).symm
    rw [Measure.dirac_apply' _ (hA i), Set.indicator_of_mem (h i), Pi.one_apply]
  · simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at h
    obtain ⟨i₀, hi₀⟩ := h
    rw [Set.indicator_of_notMem (by simpa only [Set.mem_pi, Set.mem_univ, forall_true_left,
      not_forall] using ⟨i₀, hi₀⟩)]
    refine (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_).symm
    rw [Measure.dirac_apply' _ (hA i₀), Set.indicator_of_notMem hi₀]

/-- **Omnipresent single-point invariant measure (Section 1 Remark (c))**: every Dirac measure
`Measure.dirac s` is invariant under `nearestOrderKernel (Measure.dirac s) j`, for any `s : S`,
`k ≥ 1`, and `j : Fin k`. -/
theorem nearestOrderKernel_invariant_dirac (s : S) {k : ℕ} (j : Fin k) :
    (nearestOrderKernel (Measure.dirac s) j).Invariant (Measure.dirac s) := by
  rw [Kernel.Invariant]
  ext A hA
  rw [Measure.bind_apply hA (nearestOrderKernel (Measure.dirac s) j).aemeasurable,
    lintegral_dirac' _ ((nearestOrderKernel (Measure.dirac s) j).measurable_coe hA),
    nearestOrderKernel_apply_measurable (Measure.dirac s) j s hA,
    pi_dirac_const s k,
    Measure.dirac_apply' _ ((measurable_nthNearest_apply j s) hA)]
  change (nthNearest j s ⁻¹' A).indicator (1 : (Fin k → S) → ℝ≥0∞) (fun _ : Fin k ↦ s) =
    Measure.dirac s A
  rw [Measure.dirac_apply' _ hA]
  have hmem : (fun _ : Fin k ↦ s) ∈ nthNearest j s ⁻¹' A ↔ s ∈ A := by
    simp only [Set.mem_preimage, nthNearest_def]
  by_cases hs : s ∈ A
  · rw [Set.indicator_of_mem (hmem.mpr hs), Set.indicator_of_mem hs, Pi.one_apply, Pi.one_apply]
  · rw [Set.indicator_of_notMem (mt hmem.mp hs), Set.indicator_of_notMem hs]

/-- **Omnipresent two-point measure**: `1/2 • δ_{s₁} + 1/2 • δ_{s₂}` on `S`. -/
noncomputable def twoPointMeasure (s₁ s₂ : S) : Measure S :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac s₁ + (1 / 2 : ℝ≥0∞) • Measure.dirac s₂

omit [MetricSpace S] [CompactSpace S] [BorelSpace S] in
/-- Definitional unfolding of `twoPointMeasure`. -/
theorem twoPointMeasure_def (s₁ s₂ : S) :
    twoPointMeasure s₁ s₂ =
      (1 / 2 : ℝ≥0∞) • Measure.dirac s₁ + (1 / 2 : ℝ≥0∞) • Measure.dirac s₂ := rfl

omit [MetricSpace S] [CompactSpace S] [BorelSpace S] in
/-- `twoPointMeasure s₁ s₂` is a probability measure. -/
instance instIsProbabilityMeasureTwoPointMeasure (s₁ s₂ : S) :
    IsProbabilityMeasure (twoPointMeasure s₁ s₂) := by
  refine ⟨?_⟩
  simp only [twoPointMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  rw [← two_mul, ENNReal.mul_div_cancel (by simp) (by simp)]

private lemma ae_pi_mem_pair {s₁ s₂ : S} {k : ℕ} :
    ∀ᵐ y ∂(Measure.pi fun _ : Fin k ↦ twoPointMeasure s₁ s₂),
      ∀ i : Fin k, y i = s₁ ∨ y i = s₂ := by
  have hpair_meas : MeasurableSet ({s₁, s₂} : Set S) :=
    (measurableSet_singleton s₁).union (measurableSet_singleton s₂)
  have hμ_single : twoPointMeasure s₁ s₂ {s₁, s₂}ᶜ = 0 := by
    simp only [twoPointMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Measure.dirac_apply' _ hpair_meas.compl, Measure.dirac_apply' _ hpair_meas.compl]
    have h1 : ({s₁, s₂}ᶜ : Set S).indicator (1 : S → ℝ≥0∞) s₁ = 0 :=
      Set.indicator_of_notMem (by simp) _
    have h2 : ({s₁, s₂}ᶜ : Set S).indicator (1 : S → ℝ≥0∞) s₂ = 0 :=
      Set.indicator_of_notMem (by simp) _
    rw [h1, h2]
    simp
  rw [ae_iff]
  have hsub : {y : Fin k → S | ¬ ∀ i : Fin k, y i = s₁ ∨ y i = s₂} ⊆
      ⋃ i : Fin k, (fun y : Fin k → S ↦ y i) ⁻¹' ({s₁, s₂}ᶜ) := by
    intro y hy
    simp only [Set.mem_ofPred_eq, not_forall, Set.mem_iUnion, Set.mem_preimage,
      Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
    exact hy
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  have hmp : MeasurePreserving (fun y : Fin k → S ↦ y i)
      (Measure.pi fun _ : Fin k ↦ twoPointMeasure s₁ s₂) (twoPointMeasure s₁ s₂) :=
    measurePreserving_eval (fun _ : Fin k ↦ twoPointMeasure s₁ s₂) i
  rw [← hmp.measure_preimage hpair_meas.compl.nullMeasurableSet] at hμ_single
  exact hμ_single

omit [MetricSpace S] [CompactSpace S] [BorelSpace S] in
private lemma lintegral_twoPointMeasure {f : S → ℝ≥0∞} (hf : Measurable f) (s₁ s₂ : S) :
    ∫⁻ s, f s ∂twoPointMeasure s₁ s₂ = (1 / 2 : ℝ≥0∞) * (f s₁ + f s₂) := by
  rw [twoPointMeasure_def, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ hf, lintegral_dirac' _ hf, smul_eq_mul, smul_eq_mul, ← mul_add]

/-- **Omnipresent two-point invariant measure (Section 1 Remark (c))**: for any `s₁, s₂ : S`, the
uniform two-point distribution `twoPointMeasure s₁ s₂ = (1 / 2) • δ_{s₁} + (1 / 2) • δ_{s₂}` is
invariant under `nearestOrderKernel (twoPointMeasure s₁ s₂) j` for every `k ≥ 1` and `j : Fin k`. -/
theorem nearestOrderKernel_invariant_twoPoint (s₁ s₂ : S) {k : ℕ} (j : Fin k) :
    (nearestOrderKernel (twoPointMeasure s₁ s₂) j).Invariant (twoPointMeasure s₁ s₂) := by
  classical
  by_cases h12 : s₁ = s₂
  · subst h12
    have hθ_eq : twoPointMeasure s₁ s₁ = Measure.dirac s₁ := by
      ext A hA
      simp only [twoPointMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, ← add_mul]
      have hhalf : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := by
        rw [← two_mul, ENNReal.mul_div_cancel (by simp) (by simp)]
      rw [hhalf, one_mul]
    have hhalf2 : (1 / 2 : ℝ≥0∞) * 2 = 1 := by
      rw [mul_comm, ENNReal.mul_div_cancel (by simp) (by simp)]
    rw [Kernel.Invariant]
    ext A hA
    rw [Measure.bind_apply hA (nearestOrderKernel (twoPointMeasure s₁ s₁) j).aemeasurable,
      lintegral_twoPointMeasure
        ((nearestOrderKernel (twoPointMeasure s₁ s₁) j).measurable_coe hA) s₁ s₁,
      ← two_mul, ← mul_assoc, hhalf2, one_mul,
      nearestOrderKernel_apply_measurable (twoPointMeasure s₁ s₁) j s₁ hA,
      hθ_eq, pi_dirac_const s₁ k, Measure.dirac_apply' _ ((measurable_nthNearest_apply j s₁) hA),
      Measure.dirac_apply' _ hA]
    have hmem : (fun _ : Fin k ↦ s₁) ∈ nthNearest j s₁ ⁻¹' A ↔ s₁ ∈ A := by
      simp only [Set.mem_preimage, nthNearest_def]
    by_cases hs : s₁ ∈ A
    · rw [Set.indicator_of_mem (hmem.mpr hs), Set.indicator_of_mem hs, Pi.one_apply, Pi.one_apply]
    · rw [Set.indicator_of_notMem (mt hmem.mp hs), Set.indicator_of_notMem hs]
  · have hpair_meas : MeasurableSet ({s₁, s₂} : Set S) :=
      (measurableSet_singleton s₁).union (measurableSet_singleton s₂)
    let swap : S → S := fun x ↦ if x = s₁ then s₂ else if x = s₂ then s₁ else x
    have hswap_meas : Measurable swap :=
      Measurable.ite (measurableSet_singleton s₁) measurable_const
        (Measurable.ite (measurableSet_singleton s₂) measurable_const measurable_id)
    have hswap_s1 : swap s₁ = s₂ := by simp [swap]
    have hswap_s2 : swap s₂ = s₁ := by simp [swap, Ne.symm h12]
    have hθ_map_swap : (twoPointMeasure s₁ s₂).map swap = twoPointMeasure s₁ s₂ := by
      ext A hA
      rw [Measure.map_apply hswap_meas hA]
      simp only [twoPointMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Measure.dirac_apply' _ (hA.preimage hswap_meas), Measure.dirac_apply' _ hA]
      have h1 : (swap ⁻¹' A).indicator (1 : S → ℝ≥0∞) s₁ = A.indicator 1 s₂ := by
        by_cases h : s₂ ∈ A <;> simp [Set.mem_preimage, hswap_s1, h]
      have h2 : (swap ⁻¹' A).indicator (1 : S → ℝ≥0∞) s₂ = A.indicator 1 s₁ := by
        by_cases h : s₁ ∈ A <;> simp [Set.mem_preimage, hswap_s2, h]
      change 1 / 2 * (swap ⁻¹' A).indicator 1 s₁ + 1 / 2 * (swap ⁻¹' A).indicator 1 s₂ =
        1 / 2 * A.indicator 1 s₁ + 1 / 2 * A.indicator 1 s₂
      rw [h1, h2, add_comm]
    have hpi_swap :
        (Measure.pi fun _ : Fin k ↦ twoPointMeasure s₁ s₂).map
          (fun (y : Fin k → S) i ↦ swap (y i)) =
          Measure.pi fun _ : Fin k ↦ twoPointMeasure s₁ s₂ := by
      rw [Measure.pi_map_pi (f := fun _ ↦ swap) (fun _ ↦ hswap_meas.aemeasurable), hθ_map_swap]
    have hsym_s1_s2 :
        nearestOrderKernel (twoPointMeasure s₁ s₂) j s₂ {s₁} =
          nearestOrderKernel (twoPointMeasure s₁ s₂) j s₁ {s₂} := by
      rw [nearestOrderKernel_apply_measurable _ j s₂ (measurableSet_singleton s₁),
        nearestOrderKernel_apply_measurable _ j s₁ (measurableSet_singleton s₂)]
      have hsub1 : (nthNearest j s₂ ⁻¹' {s₁}) =ᵐ[Measure.pi fun _ : Fin k ↦ twoPointMeasure s₁ s₂]
          (fun y : Fin k → S ↦ fun i ↦ swap (y i)) ⁻¹' (nthNearest j s₁ ⁻¹' {s₂}) := by
        filter_upwards [ae_pi_mem_pair] with y hy
        have hdist_eq : (fun i : Fin k ↦ dist s₁ (swap (y i))) =
            fun i : Fin k ↦ dist s₂ (y i) := by
          funext i
          rcases hy i with h | h
          · rw [h, hswap_s1, dist_comm]
          · rw [h, hswap_s2, dist_comm, dist_self, dist_self]
        have hidx : nthNearestIdx j s₁ (fun i ↦ swap (y i)) = nthNearestIdx j s₂ y := by
          simp [nthNearestIdx, hdist_eq]
        have hpt : nthNearest j s₁ (fun i ↦ swap (y i)) = swap (nthNearest j s₂ y) := by
          simp [nthNearest, hidx]
        simp only [Set.mem_preimage, Set.mem_singleton_iff, hpt]
        rcases hy (nthNearestIdx j s₂ y) with hm | hm
        · change nthNearest j s₂ y = s₁ at hm
          rw [hm, hswap_s1]
          simp
        · change nthNearest j s₂ y = s₂ at hm
          rw [hm, hswap_s2]
          simp [h12, Ne.symm h12]
      have hmeas_swap_pi : Measurable (fun (y : Fin k → S) i ↦ swap (y i)) :=
        measurable_pi_iff.mpr fun i ↦ hswap_meas.comp (measurable_pi_apply i)
      rw [measure_congr hsub1, ← Measure.map_apply hmeas_swap_pi
        ((measurable_nthNearest_apply j s₁) (measurableSet_singleton s₂)),
        hpi_swap]
    have hpair_s1 : {s₁, s₂} ∈ ae (nearestOrderKernel (twoPointMeasure s₁ s₂) j s₁) := by
      rw [mem_ae_iff, nearestOrderKernel_apply_measurable _ j s₁ hpair_meas.compl]
      refine measure_mono_null ?_ (ae_iff.mp ae_pi_mem_pair)
      intro y hy
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff, nthNearest] at hy
      intro h
      exact hy (h _)
    have hpair_s2 : {s₁, s₂} ∈ ae (nearestOrderKernel (twoPointMeasure s₁ s₂) j s₂) := by
      rw [mem_ae_iff, nearestOrderKernel_apply_measurable _ j s₂ hpair_meas.compl]
      refine measure_mono_null ?_ (ae_iff.mp ae_pi_mem_pair)
      intro y hy
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff, nthNearest] at hy
      intro h
      exact hy (h _)
    have hcompl_s1 : nearestOrderKernel (twoPointMeasure s₁ s₂) j s₁ {s₁}ᶜ =
        nearestOrderKernel (twoPointMeasure s₁ s₂) j s₁ {s₂} := by
      refine measure_congr ?_
      rw [ae_eq_set]
      refine ⟨?_, ?_⟩
      · refine measure_mono_null (fun x hx ↦ ?_) hpair_s1
        simp only [Set.mem_sdiff, Set.mem_compl_iff, Set.mem_singleton_iff,
          Set.mem_insert_iff, not_or] at hx ⊢
        exact ⟨hx.1, hx.2⟩
      · refine measure_mono_null (fun x hx ↦ ?_) measure_empty
        simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_compl_iff] at hx
        exact absurd hx.1 (fun h ↦ hx.2 (h ▸ Ne.symm h12))
    have hcompl_s2 : nearestOrderKernel (twoPointMeasure s₁ s₂) j s₂ {s₂}ᶜ =
        nearestOrderKernel (twoPointMeasure s₁ s₂) j s₂ {s₁} := by
      refine measure_congr ?_
      rw [ae_eq_set]
      refine ⟨?_, ?_⟩
      · refine measure_mono_null (fun x hx ↦ ?_) hpair_s2
        simp only [Set.mem_sdiff, Set.mem_compl_iff, Set.mem_singleton_iff,
          Set.mem_insert_iff, not_or] at hx ⊢
        exact ⟨hx.2, hx.1⟩
      · refine measure_mono_null (fun x hx ↦ ?_) measure_empty
        simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_compl_iff] at hx
        exact absurd hx.1 (fun h ↦ hx.2 (h ▸ h12))
    have hsym_s1_s1 : nearestOrderKernel (twoPointMeasure s₁ s₂) j s₂ {s₂} =
        nearestOrderKernel (twoPointMeasure s₁ s₂) j s₁ {s₁} := by
      have h1 := measure_add_measure_compl
        (μ := nearestOrderKernel (twoPointMeasure s₁ s₂) j s₁) (measurableSet_singleton s₁)
      have h2 := measure_add_measure_compl
        (μ := nearestOrderKernel (twoPointMeasure s₁ s₂) j s₂) (measurableSet_singleton s₂)
      rw [hcompl_s1, measure_univ] at h1
      rw [hcompl_s2, measure_univ, add_comm, hsym_s1_s2] at h2
      have h1r := congrArg ENNReal.toReal h1
      have h2r := congrArg ENNReal.toReal h2
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at h1r
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at h2r
      have heq : (nearestOrderKernel (twoPointMeasure s₁ s₂) j s₂ {s₂}).toReal =
          (nearestOrderKernel (twoPointMeasure s₁ s₂) j s₁ {s₁}).toReal := by linarith
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp heq
    have hcomp_s1 :
        (nearestOrderKernel (twoPointMeasure s₁ s₂) j ∘ₘ twoPointMeasure s₁ s₂) {s₁} =
          twoPointMeasure s₁ s₂ {s₁} := by
      rw [Measure.bind_apply (measurableSet_singleton s₁)
        (nearestOrderKernel (twoPointMeasure s₁ s₂) j).aemeasurable,
        lintegral_twoPointMeasure
          ((nearestOrderKernel (twoPointMeasure s₁ s₂) j).measurable_coe
            (measurableSet_singleton s₁))
          s₁ s₂, ← hsym_s1_s1]
      have h2 := measure_add_measure_compl
        (μ := nearestOrderKernel (twoPointMeasure s₁ s₂) j s₂) (measurableSet_singleton s₂)
      rw [hcompl_s2, measure_univ] at h2
      rw [h2, mul_one]
      simp [twoPointMeasure, Measure.dirac_apply' _ (measurableSet_singleton s₁), h12]
    have hcomp_s2 :
        (nearestOrderKernel (twoPointMeasure s₁ s₂) j ∘ₘ twoPointMeasure s₁ s₂) {s₂} =
          twoPointMeasure s₁ s₂ {s₂} := by
      rw [Measure.bind_apply (measurableSet_singleton s₂)
        (nearestOrderKernel (twoPointMeasure s₁ s₂) j).aemeasurable,
        lintegral_twoPointMeasure
          ((nearestOrderKernel (twoPointMeasure s₁ s₂) j).measurable_coe
            (measurableSet_singleton s₂))
          s₁ s₂, hsym_s1_s1]
      have h1 := measure_add_measure_compl
        (μ := nearestOrderKernel (twoPointMeasure s₁ s₂) j s₁) (measurableSet_singleton s₁)
      rw [hcompl_s1, measure_univ] at h1
      rw [add_comm, h1, mul_one]
      simp [twoPointMeasure, Measure.dirac_apply' _ (measurableSet_singleton s₂), Ne.symm h12]
    have hcomp_pair :
        {s₁, s₂} ∈ ae (nearestOrderKernel (twoPointMeasure s₁ s₂) j ∘ₘ twoPointMeasure s₁ s₂) := by
      rw [mem_ae_iff, Measure.bind_apply hpair_meas.compl
        (nearestOrderKernel (twoPointMeasure s₁ s₂) j).aemeasurable,
        lintegral_twoPointMeasure
          ((nearestOrderKernel (twoPointMeasure s₁ s₂) j).measurable_coe hpair_meas.compl) s₁ s₂]
      have hs1_zero : nearestOrderKernel (twoPointMeasure s₁ s₂) j s₁ {s₁, s₂}ᶜ = 0 := by
        simpa [mem_ae_iff] using hpair_s1
      have hs2_zero : nearestOrderKernel (twoPointMeasure s₁ s₂) j s₂ {s₁, s₂}ᶜ = 0 := by
        simpa [mem_ae_iff] using hpair_s2
      rw [hs1_zero, hs2_zero]
      simp
    rw [Kernel.Invariant]
    ext A hA
    have hsplit : ∀ ν : Measure S, {s₁, s₂} ∈ ae ν →
        ν A = (if s₁ ∈ A then ν {s₁} else 0) + (if s₂ ∈ A then ν {s₂} else 0) := by
      intro ν hν
      have hA_ae : A =ᵐ[ν] (A ∩ {s₁, s₂}) := by
        rw [ae_eq_set]
        refine ⟨measure_mono_null (fun x ⟨hxA, hx⟩ ↦ fun hp ↦ hx ⟨hxA, hp⟩) hν,
          by simp [Set.sdiff_eq_empty.mpr Set.inter_subset_left]⟩
      rw [measure_congr hA_ae]
      have hdecomp : A ∩ {s₁, s₂} =
          (if s₁ ∈ A then {s₁} else ∅) ∪ (if s₂ ∈ A then {s₂} else ∅) := by
        ext x
        by_cases h1A : s₁ ∈ A <;> by_cases h2A : s₂ ∈ A
        · simp only [h1A, h2A, ↓reduceIte, Set.mem_inter_iff, Set.mem_insert_iff,
            Set.mem_singleton_iff, Set.mem_union]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
        · simp only [h1A, h2A, ↓reduceIte, Set.mem_inter_iff, Set.mem_insert_iff,
            Set.mem_singleton_iff, Set.mem_union, Set.mem_empty_iff_false, or_false]
          exact ⟨fun ⟨hxA, h⟩ ↦ by rcases h with rfl | rfl; exacts [rfl, absurd hxA h2A],
            fun h ↦ ⟨h ▸ h1A, Or.inl h⟩⟩
        · simp only [h1A, h2A, ↓reduceIte, Set.mem_inter_iff, Set.mem_insert_iff,
            Set.mem_singleton_iff, Set.mem_union, Set.mem_empty_iff_false, false_or]
          exact ⟨fun ⟨hxA, h⟩ ↦ by rcases h with rfl | rfl; exacts [absurd hxA h1A, rfl],
            fun h ↦ ⟨h ▸ h2A, Or.inr h⟩⟩
        · simp only [h1A, h2A, ↓reduceIte, Set.mem_inter_iff, Set.mem_insert_iff,
            Set.mem_singleton_iff, Set.mem_union, Set.mem_empty_iff_false, or_self]
          exact ⟨fun ⟨hxA, h⟩ ↦ by rcases h with rfl | rfl <;> contradiction, False.elim⟩
      rw [hdecomp, measure_union]
      · split_ifs <;> simp
      · split_ifs <;> simp [h12]
      · split_ifs <;> simp
    have hθ_ae : {s₁, s₂} ∈ ae (twoPointMeasure s₁ s₂) := by
      rw [mem_ae_iff]
      simp only [twoPointMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Measure.dirac_apply' _ hpair_meas.compl]
      have h1 : ({s₁, s₂}ᶜ : Set S).indicator (1 : S → ℝ≥0∞) s₁ = 0 :=
        Set.indicator_of_notMem (by simp) _
      have h2 : ({s₁, s₂}ᶜ : Set S).indicator (1 : S → ℝ≥0∞) s₂ = 0 :=
        Set.indicator_of_notMem (by simp) _
      rw [h1, h2]
      simp
    rw [hsplit _ hcomp_pair, hsplit _ hθ_ae, hcomp_s1, hcomp_s2]

end Omnipresent

end Papers.arxiv_2404_01348
