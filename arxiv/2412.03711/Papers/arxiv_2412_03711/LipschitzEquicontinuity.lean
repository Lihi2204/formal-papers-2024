module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Gołębiowski, "Remetrizing
   dynamical systems to control distances of points in time", arXiv:2412.03711,
   https://arxiv.org/abs/2412.03711. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Interval.UnimodalMap
public import Papers.arxiv_2412_03711.Equicontinuity

import Mathlib.Topology.Connected.Clopen

/-!
# 1-Lipschitz Remetrization of Equicontinuous Families, Submultiplicative Minorants, and Tent Map

Sharp characterizations of `1`-Lipschitz remetrizability for equicontinuous families of maps and
generated transformation semigroups, existence of submultiplicative minorants tending to `+∞`,
and non-`1`-Lipschitzness of positive iterates of the tent map under any compatible metric on
`[0, 1]` for Krzysztof Gołębiowski, *Remetrizing dynamical systems to control distances of points
in time* (`arXiv:2412.03711`, 2025-03-19), proved under standard Lean axioms.

## Main declarations

* `DisconnectedUnitIntervals`, `disconnectedShiftMap`, `disconnectedShiftFamily`,
  `equicontinuous_disconnectedShiftFamily`,
  `not_exists_lipschitzWith_one_disconnectedShiftFamily`:
  compact disconnected metrizable counterexample `[0, 1] ∪ [2, 3]` with an equicontinuous family
  admitting no compatible `1`-Lipschitz metric.
* `equicontinuous_and_iSup_edist_ne_top_iff_exists_compatible_lipschitzWith_one`,
  `equicontinuous_iff_exists_compatible_lipschitzWith_one_of_boundedSpace`,
  `equicontinuous_iff_exists_compatible_lipschitzWith_one_of_preconnectedSpace`:
  sharp necessary and sufficient characterization of compatible `1`-Lipschitz remetrizability for
  families `𝓕 ⊆ Y^X`, together with bounded-codomain and preconnected-domain specializations.
* `exists_compatible_equicontinuous_semigroupGenerated_iff`:
  equivalence between equicontinuity of the generated semigroup `⟨𝓕⟩` under some compatible metric
  and simultaneous `1`-Lipschitzness of `𝓕` under some compatible metric on `X`.
* `exists_submultiplicative_lt_le_tendsto_atTop`:
  construction of a submultiplicative minorant `b : ℕ → ℝ` with `b 0 = 1`, `1 < b n ≤ a n` for
  `n > 0`, and `b n → +∞`.
* `not_lipschitzWith_one_tentMapIcc_iterate`:
  for every `n > 0`, the `n`-th iterate `T^[n]` of the tent map on `[0, 1]` is not `1`-Lipschitz
  with respect to any compatible metric on `[0, 1]`.

## Source correspondence

* First proposition of Section 2 (`main.tex`, lines 115–121):
  `DisconnectedUnitIntervals`, `disconnectedShiftMap`, `disconnectedShiftFamily`,
  `equicontinuous_disconnectedShiftFamily`,
  `not_exists_lipschitzWith_one_disconnectedShiftFamily`,
  `equicontinuous_and_iSup_edist_ne_top_iff_exists_compatible_lipschitzWith_one`,
  `equicontinuous_iff_exists_compatible_lipschitzWith_one_of_boundedSpace`,
  `equicontinuous_iff_exists_compatible_lipschitzWith_one_of_preconnectedSpace`.
* Second proposition of Section 2 (`main.tex`, lines 125–131):
  `exists_compatible_equicontinuous_semigroupGenerated_iff`.
* `\label{ciag}` (`main.tex`, lines 137–152):
  `exists_submultiplicative_lt_le_tendsto_atTop`.
* `\label{trojkat}` (`main.tex`, lines 156–162):
  `not_lipschitzWith_one_tentMapIcc_iterate`.

## Formalization Notes

In the first introductory proposition of Section 2 (`main.tex`,
lines 115–121), in addition to a typographical `d` for `ρ` in item (i), the implication
`(i) ⇒ (ii)` fails when `X` is disconnected and `(Y, ρ)` is unbounded: on the compact metrizable
space `X = [0, 1] ∪ [2, 3]` (`DisconnectedUnitIntervals`) with `(Y, ρ) = (ℝ, |·|)`, the family
`disconnectedShiftFamily = {x ↦ x on [0, 1], x ↦ x + n on [2, 3] | n ∈ ℕ}` is equicontinuous
(`equicontinuous_disconnectedShiftFamily`) yet admits no compatible metric making every member
`1`-Lipschitz (`not_exists_lipschitzWith_one_disconnectedShiftFamily`). Adding pointwise bounded
displacement `∀ x y, (⨆ f ∈ 𝓕, edist (f x) (f y)) ≠ ⊤` gives the exact equivalence
`equicontinuous_and_iSup_edist_ne_top_iff_exists_compatible_lipschitzWith_one`, which holds
unconditionally whenever `(Y, ρ)` is bounded
(`equicontinuous_iff_exists_compatible_lipschitzWith_one_of_boundedSpace`) or `X` is preconnected
(`equicontinuous_iff_exists_compatible_lipschitzWith_one_of_preconnectedSpace`).
-/

public section

namespace Papers.arxiv_2412_03711

open Filter Set Topology
open scoped NNReal ENNReal

/-! ### Disconnected-domain counterexample to unconditional `1`-Lipschitz remetrization -/

/-- The compact disconnected metrizable subspace `[0, 1] ∪ [2, 3] ⊆ ℝ`. -/
abbrev DisconnectedUnitIntervals : Type :=
  ↑(Set.Icc (0 : ℝ) 1 ∪ Set.Icc 2 3)

/-- Piecewise-translated map on `[0, 1] ∪ [2, 3]` equal to the identity on `[0, 1]` and shifting
`[2, 3]` by `n`. -/
noncomputable def disconnectedShiftMap (n : ℕ) (x : DisconnectedUnitIntervals) : ℝ :=
  if (x : ℝ) ≤ 1 then (x : ℝ) else (x : ℝ) + n

/-- Unapplied definitional equation for `disconnectedShiftMap`. -/
theorem disconnectedShiftMap_def (n : ℕ) :
    disconnectedShiftMap n =
      fun x : DisconnectedUnitIntervals ↦ if (x : ℝ) ≤ 1 then (x : ℝ) else (x : ℝ) + n := by
  rfl

/-- Pointwise evaluation formula for `disconnectedShiftMap`. -/
@[simp, grind =]
theorem disconnectedShiftMap_apply (n : ℕ) (x : DisconnectedUnitIntervals) :
    disconnectedShiftMap n x = if (x : ℝ) ≤ 1 then (x : ℝ) else (x : ℝ) + n := by
  rfl

/-- Countable family `{disconnectedShiftMap n | n ∈ ℕ}` of functions `[0, 1] ∪ [2, 3] → ℝ`. -/
noncomputable def disconnectedShiftFamily : Set (DisconnectedUnitIntervals → ℝ) :=
  Set.range disconnectedShiftMap

/-- Definitional equation for `disconnectedShiftFamily`. -/
theorem disconnectedShiftFamily_def :
    disconnectedShiftFamily = Set.range disconnectedShiftMap := by
  rfl

/-- Membership characterization for `disconnectedShiftFamily`. -/
@[simp, grind =]
theorem mem_disconnectedShiftFamily_iff {f : DisconnectedUnitIntervals → ℝ} :
    f ∈ disconnectedShiftFamily ↔ ∃ n : ℕ, disconnectedShiftMap n = f := by
  rfl

/-- The shift family on `[0, 1] ∪ [2, 3]` is equicontinuous with respect to the Euclidean metric
on `ℝ`. -/
theorem equicontinuous_disconnectedShiftFamily :
    Set.Equicontinuous disconnectedShiftFamily := by
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  refine ⟨min ε 1, lt_min hε one_pos, fun y hy ⟨_, hf⟩ ↦ ?_⟩
  rcases mem_disconnectedShiftFamily_iff.mp hf with ⟨n, rfl⟩
  have hy_eps : dist (x : ℝ) (y : ℝ) < ε := by
    simpa [Subtype.dist_eq, dist_comm] using hy.trans_le (min_le_left ε 1)
  have hy_one : |(y : ℝ) - (x : ℝ)| < 1 := by
    simpa [Subtype.dist_eq, Real.dist_eq] using hy.trans_le (min_le_right ε 1)
  have hiff : ((x : ℝ) ≤ 1) ↔ ((y : ℝ) ≤ 1) := by
    constructor <;> intro hle
    · exact y.2.elim And.right fun hyI ↦ False.elim (by linarith [(abs_lt.mp hy_one).2, hyI.1])
    · exact x.2.elim And.right fun hxI ↦ False.elim (by linarith [(abs_lt.mp hy_one).1, hxI.1])
  by_cases hx1 : (x : ℝ) ≤ 1
  · simpa [disconnectedShiftMap_apply, hx1, hiff.mp hx1] using hy_eps
  · have hy1 : ¬ (y : ℝ) ≤ 1 := fun hy1 ↦ hx1 (hiff.mpr hy1)
    have hdiff : dist ((x : ℝ) + n) ((y : ℝ) + n) = dist (x : ℝ) (y : ℝ) := by
      simp [Real.dist_eq]
    simpa [disconnectedShiftMap_apply, hx1, hy1, hdiff] using hy_eps

/-- No compatible metric on `[0, 1] ∪ [2, 3]` makes every function in `disconnectedShiftFamily`
`1`-Lipschitz into `ℝ`. -/
theorem not_exists_lipschitzWith_one_disconnectedShiftFamily :
    ¬ ∃ d : MetricSpace DisconnectedUnitIntervals, IsCompatibleMetric d ∧
      ∀ f ∈ disconnectedShiftFamily,
        @LipschitzWith DisconnectedUnitIntervals ℝ
          d.toPseudoEMetricSpace PseudoMetricSpace.toPseudoEMetricSpace 1 f := by
  rintro ⟨d, _, hlip⟩
  let x₀ : DisconnectedUnitIntervals := ⟨0, Or.inl ⟨le_rfl, zero_le_one⟩⟩
  let x₂ : DisconnectedUnitIntervals := ⟨2, Or.inr ⟨le_rfl, by norm_num⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (d.dist x₂ x₀)
  have hle : dist (disconnectedShiftMap n x₂) (disconnectedShiftMap n x₀) ≤
      (1 : ℝ≥0) * d.dist x₂ x₀ :=
    (@lipschitzWith_iff_dist_le_mul DisconnectedUnitIntervals ℝ
      d.toPseudoMetricSpace inferInstance 1 (disconnectedShiftMap n)).mp
      (hlip (disconnectedShiftMap n) ⟨n, rfl⟩) x₂ x₀
  have hx₀ : disconnectedShiftMap n x₀ = 0 := by simp [x₀]
  have hx₂ : disconnectedShiftMap n x₂ = 2 + (n : ℝ) := by
    have h2 : ¬ ((2 : ℝ) ≤ 1) := by norm_num
    simp [x₂, h2]
  rw [hx₂, hx₀, Real.dist_eq, sub_zero, NNReal.coe_one, one_mul,
    abs_of_nonneg (by positivity)] at hle
  linarith

/-! ### Sharp `1`-Lipschitz remetrization of equicontinuous families -/

section SupPullbackMetric

private noncomputable def supPullbackEDist {X Y : Type*} (d₀ : MetricSpace X)
    (ρ : MetricSpace Y) (F : Set (X → Y)) (x y : X) : ℝ≥0∞ :=
  max (@edist X d₀.toEDist x y) (⨆ f ∈ F, @edist Y ρ.toEDist (f x) (f y))

private lemma supPullbackEDist_self {X Y : Type*} (d₀ : MetricSpace X)
    (ρ : MetricSpace Y) (F : Set (X → Y)) (x : X) :
    supPullbackEDist d₀ ρ F x x = 0 := by
  let _ := d₀; let _ := ρ; simp [supPullbackEDist]

private lemma supPullbackEDist_comm {X Y : Type*} (d₀ : MetricSpace X)
    (ρ : MetricSpace Y) (F : Set (X → Y)) (x y : X) :
    supPullbackEDist d₀ ρ F x y = supPullbackEDist d₀ ρ F y x := by
  let _ := d₀; let _ := ρ; simp only [supPullbackEDist, edist_comm]

private lemma supPullbackEDist_ne_top {X Y : Type*} (d₀ : MetricSpace X)
    (ρ : MetricSpace Y) {F : Set (X → Y)}
    (hFin : ∀ x y : X, (⨆ f ∈ F, @edist Y ρ.toEDist (f x) (f y)) ≠ ⊤) (x y : X) :
    supPullbackEDist d₀ ρ F x y ≠ ⊤ := by
  let _ := d₀; exact (max_lt (edist_lt_top x y) (hFin x y).lt_top).ne

private lemma supPullbackEDist_triangle {X Y : Type*} (d₀ : MetricSpace X)
    (ρ : MetricSpace Y) (F : Set (X → Y)) (x y z : X) :
    supPullbackEDist d₀ ρ F x z ≤
      supPullbackEDist d₀ ρ F x y + supPullbackEDist d₀ ρ F y z := by
  let _ := d₀; let _ := ρ
  refine max_le ((edist_triangle x y z).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    (iSup₂_le fun f hf ↦ ?_)
  calc
    edist (f x) (f z) ≤ edist (f x) (f y) + edist (f y) (f z) := edist_triangle _ _ _
    _ ≤ (⨆ g ∈ F, edist (g x) (g y)) + (⨆ g ∈ F, edist (g y) (g z)) :=
      add_le_add (le_iSup₂_of_le f hf le_rfl) (le_iSup₂_of_le f hf le_rfl)
    _ ≤ supPullbackEDist d₀ ρ F x y + supPullbackEDist d₀ ρ F y z :=
      add_le_add (le_max_right _ _) (le_max_right _ _)

private lemma eq_of_supPullbackEDist_toReal_eq_zero {X Y : Type*} (d₀ : MetricSpace X)
    (ρ : MetricSpace Y) {F : Set (X → Y)}
    (hFin : ∀ x y : X, (⨆ f ∈ F, @edist Y ρ.toEDist (f x) (f y)) ≠ ⊤) {x y : X}
    (hxy : (supPullbackEDist d₀ ρ F x y).toReal = 0) : x = y := by
  let _ := d₀
  have h0 := (ENNReal.toReal_eq_zero_iff _).mp hxy
    |>.resolve_right (supPullbackEDist_ne_top d₀ ρ hFin x y)
  exact edist_eq_zero.mp (le_antisymm ((le_max_left _ _).trans h0.le) bot_le)

private lemma dist_le_supPullbackEDist_toReal {X Y : Type*} (d₀ : MetricSpace X)
    (ρ : MetricSpace Y) {F : Set (X → Y)}
    (hFin : ∀ x y : X, (⨆ f ∈ F, @edist Y ρ.toEDist (f x) (f y)) ≠ ⊤) (x y : X) :
    d₀.dist y x ≤ (supPullbackEDist d₀ ρ F x y).toReal := by
  let _ := d₀; rw [dist_edist, supPullbackEDist_comm]
  exact ENNReal.toReal_mono (supPullbackEDist_ne_top d₀ ρ hFin y x) (le_max_left _ _)

private lemma edist_le_of_dist_lt {X : Type*} (d₀ : MetricSpace X) {x y : X} {r : ℝ}
    (h : d₀.dist y x < r) : @edist X d₀.toEDist x y ≤ ENNReal.ofReal r := by
  let _ := d₀; rw [edist_dist, dist_comm]; exact ENNReal.ofReal_le_ofReal h.le

@[instance_reducible]
private noncomputable def supPullbackMetric {X Y : Type*} [TopologicalSpace X]
    {d₀ : MetricSpace X} (hd₀ : IsCompatibleMetric d₀) (ρ : MetricSpace Y) {F : Set (X → Y)}
    (hEq : @Set.Equicontinuous X Y ‹TopologicalSpace X› ρ.toUniformSpace F)
    (hFin : ∀ x y : X, (⨆ f ∈ F, @edist Y ρ.toEDist (f x) (f y)) ≠ ⊤) : MetricSpace X :=
  MetricSpace.ofDistTopology
    (fun x y ↦ (supPullbackEDist d₀ ρ F x y).toReal)
    (fun x ↦ by simp [supPullbackEDist_self])
    (fun x y ↦ by rw [supPullbackEDist_comm])
    (fun x y z ↦ by
      have hxy := supPullbackEDist_ne_top d₀ ρ hFin x y
      have hyz := supPullbackEDist_ne_top d₀ ρ hFin y z
      rw [← ENNReal.toReal_add hxy hyz]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hxy, hyz⟩)
        (supPullbackEDist_triangle d₀ ρ F x y z))
    (fun s ↦ by
      rw [hd₀.isOpen_iff]
      refine ⟨fun hs x hx ↦ ?_, fun hs x hx ↦ ?_⟩
      · rcases hs x hx with ⟨ε, hε, hball⟩
        exact ⟨ε, hε, fun y hy ↦
          hball y ((dist_le_supPullbackEDist_toReal d₀ ρ hFin x y).trans_lt hy)⟩
      · rcases hs x hx with ⟨ε, hε, hball⟩
        rcases (equicontinuous_iff_ediam ρ F).mp hEq x (ε / 2) (half_pos hε) with
          ⟨U, hU, hdiam⟩
        rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVopen, hxV⟩
        rcases (hd₀.isOpen_iff V).mp hVopen x hxV with ⟨δ₁, hδ₁, hVball⟩
        refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (half_pos hε), fun y hy ↦ hball y ?_⟩
        have hyU : y ∈ U := hVU (hVball y (hy.trans_le (min_le_left _ _)))
        have hedF : (⨆ f ∈ F, @edist Y ρ.toEDist (f x) (f y)) ≤ ENNReal.ofReal (ε / 2) := by
          let _ := ρ
          exact iSup₂_le fun f hf ↦ (Metric.edist_le_ediam_of_mem (s := f '' U)
            ⟨x, hVU hxV, rfl⟩ ⟨y, hyU, rfl⟩).trans (hdiam f hf)
        have hsup : supPullbackEDist d₀ ρ F x y ≤ ENNReal.ofReal (ε / 2) :=
          max_le (edist_le_of_dist_lt d₀ (hy.trans_le (min_le_right _ _))) hedF
        linarith [ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hsup])
    (fun _ _ hxy ↦ eq_of_supPullbackEDist_toReal_eq_zero d₀ ρ hFin hxy)

private lemma isCompatibleMetric_supPullbackMetric {X Y : Type*} [TopologicalSpace X]
    {d₀ : MetricSpace X} (hd₀ : IsCompatibleMetric d₀) (ρ : MetricSpace Y) {F : Set (X → Y)}
    (hEq : @Set.Equicontinuous X Y ‹TopologicalSpace X› ρ.toUniformSpace F)
    (hFin : ∀ x y : X, (⨆ f ∈ F, @edist Y ρ.toEDist (f x) (f y)) ≠ ⊤) :
    IsCompatibleMetric (supPullbackMetric hd₀ ρ hEq hFin) := by
  rw [isCompatibleMetric_iff]; rfl

private lemma supPullbackMetric_dist {X Y : Type*} [TopologicalSpace X]
    {d₀ : MetricSpace X} (hd₀ : IsCompatibleMetric d₀) (ρ : MetricSpace Y) {F : Set (X → Y)}
    (hEq : @Set.Equicontinuous X Y ‹TopologicalSpace X› ρ.toUniformSpace F)
    (hFin : ∀ x y : X, (⨆ f ∈ F, @edist Y ρ.toEDist (f x) (f y)) ≠ ⊤) (x y : X) :
    (supPullbackMetric hd₀ ρ hEq hFin).dist x y = (supPullbackEDist d₀ ρ F x y).toReal := by
  rfl

end SupPullbackMetric

/-- For a metrizable space `X`, metric space `(Y, ρ)`, and family `𝓕 ⊆ Y^X`, `𝓕` is
equicontinuous with respect to `ρ` and has finite pointwise supremum displacement
`∀ x y, (⨆ f ∈ 𝓕, edist (f x) (f y)) ≠ ⊤` if and only if there exists a compatible metric `d`
on `X` making every `f ∈ 𝓕` `1`-Lipschitz. -/
theorem equicontinuous_and_iSup_edist_ne_top_iff_exists_compatible_lipschitzWith_one
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    (ρ : MetricSpace Y) (F : Set (X → Y)) :
    (@Set.Equicontinuous X Y ‹TopologicalSpace X› ρ.toUniformSpace F ∧
        ∀ x y : X, (⨆ f ∈ F, @edist Y ρ.toEDist (f x) (f y)) ≠ ⊤) ↔
      ∃ d : MetricSpace X, IsCompatibleMetric d ∧
        ∀ f ∈ F, @LipschitzWith X Y d.toPseudoEMetricSpace ρ.toPseudoEMetricSpace 1 f := by
  constructor
  · rintro ⟨hEq, hFin⟩
    have hd₀ := isCompatibleMetric_metrizableSpaceMetric X
    let d : MetricSpace X := supPullbackMetric hd₀ ρ hEq hFin
    refine ⟨d, isCompatibleMetric_supPullbackMetric hd₀ ρ hEq hFin, fun f hf ↦ ?_⟩
    rw [@lipschitzWith_iff_dist_le_mul X Y d.toPseudoMetricSpace ρ.toPseudoMetricSpace 1 f]
    intro x y
    let _ := ρ
    rw [NNReal.coe_one, one_mul, dist_edist, supPullbackMetric_dist]
    refine ENNReal.toReal_mono (supPullbackEDist_ne_top _ ρ hFin x y) ?_
    calc
      edist (f x) (f y) ≤ ⨆ g ∈ F, edist (g x) (g y) := le_iSup₂_of_le f hf le_rfl
      _ ≤ supPullbackEDist _ ρ F x y := le_max_right _ _
  · rintro ⟨d, hd, hlip⟩
    refine ⟨?_, fun x y ↦ ?_⟩
    · have hadm : FamilyAdmitsModulus d ρ F (ModulusOfContinuity.linearModulus 1) :=
        familyAdmitsModulus_iff.mpr fun f hf ↦
          (admitsModulus_linearModulus_iff_lipschitzWith d ρ f 1).mpr (hlip f hf)
      rw [isCompatibleMetric_iff] at hd; rw [← hd]
      exact @UniformEquicontinuous.equicontinuous _ Y X ρ.toUniformSpace d.toUniformSpace
        _ hadm.uniformEquicontinuous
    · have hed_ne : @edist X d.toEDist x y ≠ ⊤ := by let _ := d; exact edist_ne_top x y
      exact ne_top_of_le_ne_top hed_ne (iSup₂_le fun f hf ↦ by simpa using hlip f hf x y)

/-- When `(Y, ρ)` is a bounded metric space, a family `𝓕 ⊆ Y^X` on a metrizable space `X` is
equicontinuous with respect to `ρ` if and only if there exists a compatible metric `d` on `X`
making every `f ∈ 𝓕` `1`-Lipschitz. -/
theorem equicontinuous_iff_exists_compatible_lipschitzWith_one_of_boundedSpace
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    (ρ : MetricSpace Y) [hB : @BoundedSpace Y ρ.toBornology] (F : Set (X → Y)) :
    @Set.Equicontinuous X Y ‹TopologicalSpace X› ρ.toUniformSpace F ↔
      ∃ d : MetricSpace X, IsCompatibleMetric d ∧
        ∀ f ∈ F, @LipschitzWith X Y d.toPseudoEMetricSpace ρ.toPseudoEMetricSpace 1 f := by
  rw [← equicontinuous_and_iSup_edist_ne_top_iff_exists_compatible_lipschitzWith_one ρ F]
  refine ⟨fun hEq ↦ ⟨hEq, fun x y ↦ ?_⟩, And.left⟩
  let _ := ρ; have _ : BoundedSpace Y := hB
  refine ne_top_of_le_ne_top (BoundedSpace.bounded_univ (α := Y)).ediam_ne_top
    (iSup₂_le fun f _ ↦ Metric.edist_le_ediam_of_mem (Set.mem_univ (f x)) (Set.mem_univ (f y)))

/-- When `X` is a preconnected metrizable space, a family `𝓕 ⊆ Y^X` into any metric space `(Y, ρ)`
is equicontinuous with respect to `ρ` if and only if there exists a compatible metric `d` on `X`
making every `f ∈ 𝓕` `1`-Lipschitz. -/
theorem equicontinuous_iff_exists_compatible_lipschitzWith_one_of_preconnectedSpace
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    [PreconnectedSpace X] (ρ : MetricSpace Y) (F : Set (X → Y)) :
    @Set.Equicontinuous X Y ‹TopologicalSpace X› ρ.toUniformSpace F ↔
      ∃ d : MetricSpace X, IsCompatibleMetric d ∧
        ∀ f ∈ F, @LipschitzWith X Y d.toPseudoEMetricSpace ρ.toPseudoEMetricSpace 1 f := by
  rw [← equicontinuous_and_iSup_edist_ne_top_iff_exists_compatible_lipschitzWith_one ρ F]
  refine ⟨fun hEq ↦ ⟨hEq, fun x ↦ ?_⟩, And.left⟩
  let _ := ρ
  set S : Set X := {y : X | (⨆ f ∈ F, edist (f x) (f y)) ≠ ⊤}
  have hstep : ∀ a : X, ∃ U ∈ 𝓝 a, ∀ b ∈ U,
      (⨆ f ∈ F, edist (f x) (f b)) ≤ (⨆ f ∈ F, edist (f x) (f a)) + 1 ∧
      (⨆ f ∈ F, edist (f x) (f a)) ≤ (⨆ f ∈ F, edist (f x) (f b)) + 1 := fun a ↦ by
    rcases (equicontinuous_iff_ediam ρ F).mp hEq a 1 one_pos with ⟨U, hU, hdiam⟩
    have haU : a ∈ U := mem_of_mem_nhds hU
    refine ⟨U, hU, fun b hbU ↦ ⟨iSup₂_le fun f hf ↦ ?_, iSup₂_le fun f hf ↦ ?_⟩⟩
    · have hab : edist (f a) (f b) ≤ 1 := by
        simpa using (Metric.edist_le_ediam_of_mem (s := f '' U)
          ⟨a, haU, rfl⟩ ⟨b, hbU, rfl⟩).trans (hdiam f hf)
      exact (edist_triangle (f x) (f a) (f b)).trans (add_le_add (le_iSup₂_of_le f hf le_rfl) hab)
    · have hba : edist (f b) (f a) ≤ 1 := by
        simpa using (Metric.edist_le_ediam_of_mem (s := f '' U)
          ⟨b, hbU, rfl⟩ ⟨a, haU, rfl⟩).trans (hdiam f hf)
      exact (edist_triangle (f x) (f b) (f a)).trans (add_le_add (le_iSup₂_of_le f hf le_rfl) hba)
  have hOpen : IsOpen S := isOpen_iff_mem_nhds.mpr fun a ha ↦
    let ⟨U, hU, hUb⟩ := hstep a
    Filter.mem_of_superset hU fun b hb ↦
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ha, ENNReal.one_ne_top⟩) (hUb b hb).1
  have hOpenCompl : IsOpen Sᶜ := isOpen_iff_mem_nhds.mpr fun a ha ↦
    let ⟨U, hU, hUb⟩ := hstep a
    Filter.mem_of_superset hU fun b hb hbS ↦ ha
      (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hbS, ENNReal.one_ne_top⟩) (hUb b hb).2)
  have hClopen : IsClopen S := ⟨isOpen_compl_iff.mp hOpenCompl, hOpen⟩
  have hxS : x ∈ S := by change (⨆ f ∈ F, edist (f x) (f x)) ≠ ⊤; simp
  have hUniv : S = Set.univ :=
    (isClopen_iff.mp hClopen).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨x, hxS⟩)
  exact fun y ↦ show y ∈ S from hUniv ▸ Set.mem_univ y

/-! ### `1`-Lipschitz remetrization of generated transformation semigroups -/

private lemma lipschitzWith_one_of_mem_familyPow {X : Type*} (d : MetricSpace X)
    {F : Set (X → X)}
    (hlip : ∀ f ∈ F, @LipschitzWith X X d.toPseudoEMetricSpace d.toPseudoEMetricSpace 1 f) :
    ∀ {n : ℕ} {g : X → X}, g ∈ familyPow F n →
      @LipschitzWith X X d.toPseudoEMetricSpace d.toPseudoEMetricSpace 1 g
  | 0, _, hg => by
    rw [familyPow_zero, Set.mem_singleton_iff] at hg; subst hg; exact LipschitzWith.id
  | _ + 1, _, hg => by
    rcases (familyPow_succ F _ ▸ hg) with ⟨f₁, hf₁, f₂, hf₂, rfl⟩
    simpa using (hlip f₁ hf₁).comp (lipschitzWith_one_of_mem_familyPow d hlip hf₂)

private lemma edist_le_ediam_univ {X : Type*} (d₁ : MetricSpace X) (x y : X) :
    @edist X d₁.toEDist x y ≤ @Metric.ediam X d₁.toEDist Set.univ := by
  let _ := d₁; exact Metric.edist_le_ediam_of_mem (Set.mem_univ x) (Set.mem_univ y)

/-- For any topological space `X` (in particular any metrizable space `X`) and family `𝓕 ⊆ X^X`,
there exists a compatible metric on `X` making the generated semigroup `⟨𝓕⟩` equicontinuous if
and only if there exists a compatible metric on `X` making every function in `𝓕` `1`-Lipschitz. -/
theorem exists_compatible_equicontinuous_semigroupGenerated_iff
    {X : Type*} [TopologicalSpace X] (F : Set (X → X)) :
    (∃ d : MetricSpace X, IsCompatibleMetric d ∧
        @Set.Equicontinuous X X ‹TopologicalSpace X› d.toUniformSpace (semigroupGenerated F)) ↔
      (∃ d : MetricSpace X, IsCompatibleMetric d ∧
        ∀ f ∈ F, @LipschitzWith X X d.toPseudoEMetricSpace d.toPseudoEMetricSpace 1 f) := by
  constructor
  · rintro ⟨d₀, hd₀, hEq⟩
    let ω : ModulusOfContinuity := ModulusOfContinuity.simpleModulus 1 1
    have hω : ω ≠ 0 := fun h0 ↦ one_ne_zero <|
      (show ((ω 1 : ℝ≥0) : ℝ≥0∞) = 1 by simp [ω, ModulusOfContinuity.coe_simpleModulus_apply]).symm
        |>.trans (by simp [h0])
    let d₁ : MetricSpace X := ω.compMetricSpace hω d₀
    have hd₁ : IsCompatibleMetric d₁ := ω.isCompatibleMetric_compMetricSpace hω hd₀
    have hEq₁ := equicontinuous_compMetricSpace hω d₀ hEq
    have hed₁_le : ∀ x y : X, @edist X d₁.toEDist x y ≤ 1 := fun x y ↦
      (edist_le_ediam_univ d₁ x y).trans <|
        (ω.ediam_univ_compMetricSpace_le_supVal hω d₀).trans_eq
          (ModulusOfContinuity.supVal_simpleModulus_of_pos zero_lt_one 1)
    have hFin₁ : ∀ x y : X,
        (⨆ g ∈ semigroupGenerated F, @edist X d₁.toEDist (g x) (g y)) ≠ ⊤ := fun x y ↦
      ne_top_of_le_ne_top ENNReal.one_ne_top (iSup₂_le fun g _ ↦ hed₁_le (g x) (g y))
    let d : MetricSpace X := supPullbackMetric hd₁ d₁ hEq₁ hFin₁
    refine ⟨d, isCompatibleMetric_supPullbackMetric hd₁ d₁ hEq₁ hFin₁, fun f hf ↦ ?_⟩
    rw [@lipschitzWith_iff_dist_le_mul X X d.toPseudoMetricSpace d.toPseudoMetricSpace 1 f]
    intro x y
    rw [NNReal.coe_one, one_mul, supPullbackMetric_dist, supPullbackMetric_dist]
    have hf1 : f ∈ familyPow F 1 := by rwa [familyPow_one]
    refine ENNReal.toReal_mono (supPullbackEDist_ne_top d₁ d₁ hFin₁ x y) (max_le ?_ ?_)
    · have hfS : f ∈ semigroupGenerated F := mem_semigroupGenerated_iff.mpr ⟨1, one_pos, hf1⟩
      calc
        @edist X d₁.toEDist (f x) (f y) ≤
            ⨆ h ∈ semigroupGenerated F, @edist X d₁.toEDist (h x) (h y) :=
          le_iSup₂_of_le f hfS le_rfl
        _ ≤ supPullbackEDist d₁ d₁ (semigroupGenerated F) x y := le_max_right _ _
    · refine iSup₂_le fun g hg ↦ ?_
      rcases mem_semigroupGenerated_iff.mp hg with ⟨n, _, hgn⟩
      have hgf : g ∘ f ∈ semigroupGenerated F :=
        mem_semigroupGenerated_iff.mpr ⟨n + 1, Nat.succ_pos n, comp_mem_familyPow_add hgn hf1⟩
      calc
        @edist X d₁.toEDist ((g ∘ f) x) ((g ∘ f) y) ≤
            ⨆ h ∈ semigroupGenerated F, @edist X d₁.toEDist (h x) (h y) :=
          le_iSup₂_of_le (g ∘ f) hgf le_rfl
        _ ≤ supPullbackEDist d₁ d₁ (semigroupGenerated F) x y := le_max_right _ _
  · rintro ⟨d, hd, hlip⟩
    refine ⟨d, hd, ?_⟩
    have hadm : FamilyAdmitsModulus d d (semigroupGenerated F)
        (ModulusOfContinuity.linearModulus 1) :=
      familyAdmitsModulus_iff.mpr fun g hg ↦
        let ⟨_, _, hgn⟩ := mem_semigroupGenerated_iff.mp hg
        (admitsModulus_linearModulus_iff_lipschitzWith d d g 1).mpr
          (lipschitzWith_one_of_mem_familyPow d hlip hgn)
    rw [isCompatibleMetric_iff] at hd; rw [← hd]
    exact @UniformEquicontinuous.equicontinuous _ X X d.toUniformSpace d.toUniformSpace
      _ hadm.uniformEquicontinuous

/-! ### Submultiplicative minorants tending to `+∞` -/

/-- Every real sequence `(a_n)_{n ≥ 1}` satisfying `1 < a_n` for `n > 0` and `a_n → +∞` admits a
submultiplicative minorant `b : ℕ → ℝ` with `b 0 = 1`, `1 < b n ≤ a n` for `n > 0`, and
`b_n → +∞`. -/
theorem exists_submultiplicative_lt_le_tendsto_atTop {a : ℕ → ℝ}
    (ha_gt : ∀ n > 0, 1 < a n) (ha_top : Tendsto a atTop atTop) :
    ∃ b : ℕ → ℝ,
      b 0 = 1 ∧
      (∀ n > 0, 1 < b n ∧ b n ≤ a n) ∧
      Tendsto b atTop atTop ∧
      Submultiplicative b := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (tendsto_atTop.mp ha_top 2)
  let N : ℕ := max N₀ 1
  have h1S : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, le_max_right _ _⟩
  let c₀ : ℝ := min ((Finset.Icc 1 N).inf' ⟨1, h1S⟩ a) 2
  have hc₀_gt : 1 < c₀ := lt_min
    ((Finset.lt_inf'_iff ⟨1, h1S⟩).mpr fun k hk ↦
      ha_gt k (Nat.pos_of_ne_zero (by have := (Finset.mem_Icc.mp hk).1; omega)))
    one_lt_two
  have hc₀_le : ∀ n > 0, c₀ ≤ a n := fun n hn ↦
    (le_or_gt n N).elim
      (fun hnN ↦ (min_le_left _ _).trans (Finset.inf'_le a (Finset.mem_Icc.mpr ⟨hn, hnN⟩)))
      (fun hnN ↦ (min_le_right _ _).trans (hN₀ n ((le_max_left N₀ 1).trans hnN.le)))
  let r : ℝ := Real.sqrt c₀
  have hr_sq : r ^ 2 = c₀ := Real.sq_sqrt (by linarith)
  have hr_gt : 1 < r := by have := Real.sqrt_nonneg c₀; nlinarith
  have hex : ∀ ν : ℕ, ∃ k : ℕ, ∀ m ≥ k, r ^ (ν + 2) ≤ a m := fun ν ↦
    eventually_atTop.mp (tendsto_atTop.mp ha_top (r ^ (ν + 2)))
  let idx : ℕ → ℕ := Nat.rec 1 (fun ν prev ↦ max (2 * prev) (hex ν).choose)
  have hidx_succ : ∀ ν : ℕ, idx (ν + 1) = max (2 * idx ν) (hex ν).choose := fun _ ↦ rfl
  have hidx_pos : ∀ ν : ℕ, 0 < idx ν := fun ν ↦ by
    induction ν with
    | zero => exact one_pos
    | succ ν ih => rw [hidx_succ]; exact (Nat.mul_pos two_pos ih).trans_le (le_max_left _ _)
  have hidx_double : ∀ ν : ℕ, 2 * idx ν ≤ idx (ν + 1) := fun ν ↦ by
    rw [hidx_succ]; exact le_max_left _ _
  have hidx_strictMono : StrictMono idx :=
    strictMono_nat_of_lt_succ fun ν ↦ by have := hidx_pos ν; have := hidx_double ν; omega
  let s : ℕ → Finset ℕ := fun n ↦
    @Finset.filter ℕ (idx · ≤ n) (fun a ↦ (idx a).decLe n) (Finset.range (n + 1))
  let lvl : ℕ → ℕ := fun n ↦ (s n).sup id
  have hlvl_iff : ∀ {n : ℕ}, 0 < n → ∀ ν : ℕ, idx ν ≤ n ↔ ν ≤ lvl n := fun {n} hn ν ↦ by
    have h0s : 0 ∈ s n := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn⟩
    obtain ⟨μ₀, hμ₀s, hsup⟩ := Finset.exists_mem_eq_sup (s n) ⟨0, h0s⟩ id
    have hidx_lvl : idx (lvl n) ≤ n := by
      change idx ((s n).sup id) ≤ n; rw [hsup]; exact (Finset.mem_filter.mp hμ₀s).2
    exact ⟨fun hle ↦ Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((hidx_strictMono.id_le ν).trans hle)), hle⟩),
      fun hle ↦ (hidx_strictMono.monotone hle).trans hidx_lvl⟩
  let b : ℕ → ℝ := fun n ↦ if n = 0 then 1 else r ^ (lvl n + 1)
  refine ⟨b, by simp [b], ?_, ?_, ?_⟩
  · intro n hn
    rw [show b n = r ^ (lvl n + 1) by simp [b, hn.ne']]
    refine ⟨one_lt_pow₀ hr_gt (Nat.succ_ne_zero _), ?_⟩
    rcases eq_zero_or_pos (lvl n) with hl0 | hlpos
    · rw [hl0, zero_add, pow_one]
      exact (show r ≤ r ^ 2 by nlinarith).trans (hr_sq.le.trans (hc₀_le n hn))
    · obtain ⟨μ, hμ⟩ := Nat.exists_eq_succ_of_ne_zero hlpos.ne'
      rw [hμ]
      have hidx_le : idx (μ + 1) ≤ n := (hlvl_iff hn (μ + 1)).mpr hμ.ge
      exact (hex μ).choose_spec n
        ((le_max_right (2 * idx μ) (hex μ).choose).trans (hidx_succ μ ▸ hidx_le))
  · rw [tendsto_atTop]
    intro B
    have hpow_top : Tendsto (fun k : ℕ ↦ r ^ (k + 1)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hr_gt).comp (tendsto_add_atTop_nat 1)
    obtain ⟨ν, hν⟩ := eventually_atTop.mp (tendsto_atTop.mp hpow_top B)
    refine eventually_atTop.mpr ⟨idx ν, fun n hn ↦ ?_⟩
    have hn_pos : 0 < n := (hidx_pos ν).trans_le hn
    rw [show b n = r ^ (lvl n + 1) by simp [b, hn_pos.ne']]
    exact (hν ν le_rfl).trans
      (pow_le_pow_right₀ hr_gt.le (Nat.add_le_add_right ((hlvl_iff hn_pos ν).mp hn) 1))
  · have hsub_le : ∀ {m n : ℕ}, 0 < m → m ≤ n → b (m + n) ≤ b m * b n := fun {m n} hm hmn ↦ by
      have hn : 0 < n := hm.trans_le hmn
      have hn_lt : n < idx (lvl n + 1) := by
        by_contra hge; have := (hlvl_iff hn (lvl n + 1)).mp (not_lt.mp hge); omega
      have hsum_lt : m + n < idx (lvl n + 1 + 1) := by
        have := hidx_double (lvl n + 1); omega
      have hlvl_le : lvl (m + n) ≤ lvl n + 1 := by
        by_contra hgt
        have := (hlvl_iff (Nat.add_pos_left hm n) (lvl n + 1 + 1)).mpr (by omega); omega
      rw [show b (m + n) = r ^ (lvl (m + n) + 1) by simp [b, hm.ne'],
        show b m = r ^ (lvl m + 1) by simp [b, hm.ne'],
        show b n = r ^ (lvl n + 1) by simp [b, hn.ne']]
      have hr_le_bm : r ≤ r ^ (lvl m + 1) := by
        simpa using pow_le_pow_right₀ hr_gt.le (Nat.succ_le_succ (Nat.zero_le (lvl m)))
      calc
        r ^ (lvl (m + n) + 1) ≤ r ^ (lvl n + 2) :=
          pow_le_pow_right₀ hr_gt.le (Nat.add_le_add_right hlvl_le 1)
        _ = r ^ (lvl n + 1) * r := pow_succ r (lvl n + 1)
        _ ≤ r ^ (lvl n + 1) * r ^ (lvl m + 1) :=
          mul_le_mul_of_nonneg_left hr_le_bm (by positivity)
        _ = r ^ (lvl m + 1) * r ^ (lvl n + 1) := mul_comm _ _
    intro m n
    rcases eq_zero_or_pos m with rfl | hm
    · simp [b]
    rcases eq_zero_or_pos n with rfl | hn
    · simp [b]
    exact (le_total m n).elim (hsub_le hm) fun hnm ↦ by
      rw [add_comm, mul_comm]; exact hsub_le hn hnm

/-! ### Non-`1`-Lipschitzness of tent map iterates under any compatible metric -/

private lemma lipschitzWith_one_iterate {X : Type*} (d : MetricSpace X) {f : X → X}
    (hf : @LipschitzWith X X d.toPseudoEMetricSpace d.toPseudoEMetricSpace 1 f) :
    ∀ k : ℕ, @LipschitzWith X X d.toPseudoEMetricSpace d.toPseudoEMetricSpace 1 (f^[k])
  | 0 => LipschitzWith.id
  | k + 1 => by rw [Function.iterate_succ']; simpa using hf.comp (lipschitzWith_one_iterate d hf k)

/-- For every `n > 0`, the `n`-th iterate `T^[n]` of the tent map `T : [0, 1] → [0, 1]` is not
`1`-Lipschitz with respect to any compatible metric on `[0, 1]`. -/
theorem not_lipschitzWith_one_tentMapIcc_iterate {n : ℕ} (hn : 0 < n)
    (d : MetricSpace (Set.Icc (0 : ℝ) 1)) (hd : IsCompatibleMetric d) :
    ¬ @LipschitzWith (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)
        d.toPseudoEMetricSpace d.toPseudoEMetricSpace 1 (Dynamics.tentMapIcc^[n]) := by
  intro hlip
  let p₀ : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  let p₁ : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
  have hdyadic_mem : ∀ k : ℕ, (1 / (2 : ℝ) ^ k) ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
    ⟨by positivity, div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)⟩
  let N : ℕ → ℕ := fun m ↦ n * (m + 1)
  let x : ℕ → Set.Icc (0 : ℝ) 1 := fun m ↦ ⟨1 / (2 : ℝ) ^ N m, hdyadic_mem (N m)⟩
  let y : ℕ → Set.Icc (0 : ℝ) 1 := fun m ↦ ⟨1 / (2 : ℝ) ^ (N m - 1), hdyadic_mem (N m - 1)⟩
  have hdist_le : ∀ m : ℕ, d.dist p₁ p₀ ≤ d.dist (x m) p₀ + d.dist (y m) p₀ := fun m ↦ by
    have hNm_pos : 1 ≤ N m := Nat.mul_pos hn (Nat.succ_pos m)
    have hlip_m : @LipschitzWith (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)
        d.toPseudoEMetricSpace d.toPseudoEMetricSpace 1 (Dynamics.tentMapIcc^[N m]) := by
      dsimp [N]; rw [Function.iterate_mul]; exact lipschitzWith_one_iterate d hlip (m + 1)
    have hx_iter : Dynamics.tentMapIcc^[N m] (x m) = p₁ := Subtype.ext <| by
      rw [Dynamics.coe_tentMapIcc_iterate]
      change Dynamics.tentMap^[N m] (1 / (2 : ℝ) ^ N m) = 1
      rw [show (1 : ℝ) / (2 : ℝ) ^ N m = (((0 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ N m by ring,
        Dynamics.tentMap_iterate_dyadic hNm_pos (by positivity)
          (Set.right_mem_Icc.mpr zero_le_one)]
      simp
    have hy_iter : Dynamics.tentMapIcc^[N m] (y m) = p₀ := Subtype.ext <| by
      rw [Dynamics.coe_tentMapIcc_iterate]
      change Dynamics.tentMap^[N m] (1 / (2 : ℝ) ^ (N m - 1)) = 0
      have hpow_eq : (2 : ℝ) ^ N m = 2 * (2 : ℝ) ^ (N m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hNm_pos, pow_succ']
      have harg : (1 : ℝ) / (2 : ℝ) ^ (N m - 1) = (((1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ N m := by
        rw [hpow_eq, Nat.cast_one]; field_simp; ring
      have h1_lt : 1 < 2 ^ N m :=
        (by norm_num : 1 < 2 ^ 1).trans_le (Nat.pow_le_pow_right two_pos hNm_pos)
      rw [harg, Dynamics.tentMap_iterate_dyadic hNm_pos h1_lt (Set.right_mem_Icc.mpr zero_le_one)]
      simp
    have hle1 := (@lipschitzWith_iff_dist_le_mul _ _ d.toPseudoMetricSpace d.toPseudoMetricSpace 1
      (Dynamics.tentMapIcc^[N m])).mp hlip_m (x m) (y m)
    rw [hx_iter, hy_iter, NNReal.coe_one, one_mul] at hle1
    calc
      d.dist p₁ p₀ ≤ d.dist (x m) (y m) := hle1
      _ ≤ d.dist (x m) p₀ + d.dist p₀ (y m) :=
        @dist_triangle _ d.toPseudoMetricSpace (x m) p₀ (y m)
      _ = d.dist (x m) p₀ + d.dist (y m) p₀ := by
        rw [@dist_comm _ d.toPseudoMetricSpace p₀ (y m)]
  have hpow_zero : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa [one_div_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hN_top : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun m ↦ by dsimp [N]; nlinarith) (tendsto_add_atTop_nat 1)
  have hN1_top : Tendsto (fun m : ℕ ↦ N m - 1) atTop atTop :=
    tendsto_atTop_mono
      (fun m ↦ Nat.le_sub_one_of_lt
        ((Nat.lt_succ_self m).trans_le (Nat.le_mul_of_pos_left (m + 1) hn)))
      tendsto_id
  have hx_tendsto : Tendsto x atTop (𝓝 p₀) := tendsto_subtype_rng.mpr (hpow_zero.comp hN_top)
  have hy_tendsto : Tendsto y atTop (𝓝 p₀) := tendsto_subtype_rng.mpr (hpow_zero.comp hN1_top)
  have hsum_tendsto : Tendsto (fun m ↦ d.dist (x m) p₀ + d.dist (y m) p₀) atTop (𝓝 0) := by
    simpa using (hd.tendsto_nhds_iff.mp hx_tendsto).add (hd.tendsto_nhds_iff.mp hy_tendsto)
  have hd_le_zero : d.dist p₁ p₀ ≤ 0 :=
    ge_of_tendsto hsum_tendsto (Filter.Eventually.of_forall hdist_le)
  have hd_pos : 0 < d.dist p₁ p₀ :=
    (@dist_pos _ d p₁ p₀).mpr fun h ↦ one_ne_zero (congrArg Subtype.val h)
  linarith

end Papers.arxiv_2412_03711
