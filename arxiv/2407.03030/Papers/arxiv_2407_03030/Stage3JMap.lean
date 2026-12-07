module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshito Ishiki, "An isometric extensor of
   metrics", arXiv:2407.03030, https://arxiv.org/abs/2407.03030. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03030.WassersteinOsmotic
public import Papers.arxiv_2407_03030.WhitneyDugundji

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Stage Spaces, the Partition Map $\mathbf{H}$, and Boundedness of $\mathbf{J}$

This module develops the stage-2 $\ell^1$-product space $\$\mathrm{W}_1(A)$, the stage-3 dyadic
sequence space $\mathrm{L}\$\mathrm{W}_1(A)$, the Wasserstein partition map $\mathbf{H}(x, s)$, and
the boundedness and restriction properties of the embedding map
$\mathbf{J} \colon X \to \mathrm{L}\$\mathrm{W}_1(A)$ extending the canonical isometric embedding
$I \colon A \to \mathrm{L}\$\mathrm{W}_1(A)$ for a fixed finite-distance class
$\mathfrak{C} \in \mathrm{Met}(A) / {\sim}$.

## Main declarations

- `Papers.arxiv_2407_03030.convexCombRadonProb_eq_of_subset`,
  `Papers.arxiv_2407_03030.wasserstein1Dist_convexComb_weights_le`,
  `Papers.arxiv_2407_03030.wasserstein1Dist_convexCombFin_weights_le`,
  `Papers.arxiv_2407_03030.wasserstein1Dist_le_of_forall_le`.
- `Papers.arxiv_2407_03030.wdSupSpace`, `Papers.arxiv_2407_03030.dwCompatibleMetric`,
  `Papers.arxiv_2407_03030.dwFiniteDistClass`, `Papers.arxiv_2407_03030.lldwSpace`,
  `Papers.arxiv_2407_03030.lldwCompatibleMetric`, `Papers.arxiv_2407_03030.lldwEmb`.
- `Papers.arxiv_2407_03030.hlMap`, `Papers.arxiv_2407_03030.hlMap_of_mem`,
  `Papers.arxiv_2407_03030.hlMap_eq_convexComb_of_subset`,
  `Papers.arxiv_2407_03030.continuous_hlMap`.
- `Papers.arxiv_2407_03030.jMapTerm`, `Papers.arxiv_2407_03030.jMap`,
  `Papers.arxiv_2407_03030.lldwCompatibleMetric_jMap_emb_le`,
  `Papers.arxiv_2407_03030.isBounded_range_jMap_of_isBounded_w`,
  `Papers.arxiv_2407_03030.lldwCompatibleMetric_jMap_le_of_forall_le`,
  `Papers.arxiv_2407_03030.isBounded_range_jMap_of_isBounded_d`,
  `Papers.arxiv_2407_03030.not_isBounded_univ_lldwCompatibleMetric_unitInterval`,
  `Papers.arxiv_2407_03030.jMap_coe_eq_lldwEmb`,
  `Papers.arxiv_2407_03030.lldwCompatibleMetric_jMap_coe`.

## Source correspondence

- Source preprint: Yoshito Ishiki, *An isometric extensor of metrics*, `arXiv:2407.03030v4`.
- Subsection 2.4.2, Lemma 2.3:
  `wasserstein1Dist_convexComb_weights_le`, `wasserstein1Dist_convexCombFin_weights_le`
  (weight-perturbation bound at common support points).
- Section 4 (`extmet.tex` lines 4696–4945):
  - Stage-2 and stage-3 spaces $\$\mathrm{W}_1(A)$ and $\mathrm{L}\$\mathrm{W}_1(A)$:
    `wdSupSpace`, `dwCompatibleMetric`, `dwFiniteDistClass`, `lldwSpace`, `lldwCompatibleMetric`,
    `lldwEmb`.
  - Map $\mathbf{H}(x, s)$ and Lemma 4.3: `hlMap`, `continuous_hlMap`.
  - Map $\mathbf{J}$ and Lemma 4.4: `jMapTerm`, `jMap`,
    `lldwCompatibleMetric_jMap_emb_le`, `isBounded_range_jMap_of_isBounded_w`,
    `lldwCompatibleMetric_jMap_le_of_forall_le`, `isBounded_range_jMap_of_isBounded_d`.
  - Proposition 4.5: `jMap_coe_eq_lldwEmb`,
    `lldwCompatibleMetric_jMap_coe`.

## Formalization Notes

- In Lemma 4.4 of `arXiv:2407.03030v4`, the final sentence states that if
  $w$ is bounded, then $\mathrm{L}\$\mathrm{W}_1[m]$ is bounded. On the full ambient space
  $\mathrm{L}\$\mathrm{W}_1(A)$, $\mathrm{L}\$\mathrm{W}_1[m]$ is unbounded whenever $A \neq X$
  because its second factor $S = \mathbf{L}_{\mathrm{fin}}^\infty(\coprod_{s \in \mathbb{N}} E_s)$
  takes arbitrary real values: `not_isBounded_univ_lldwCompatibleMetric_unitInterval` and
  `exists_unitInterval_wdCollection_not_isBounded_univ` exhibit $X = [0, 1]$ and $A = \{0\}$ with
  bounded $w$, where $\mathrm{L}\$\mathrm{W}_1[m]$ is unbounded on `Set.univ`. What is bounded is
  the restriction to $\mathbf{J}(X)$ (`isBounded_range_jMap_of_isBounded_w`), and more generally
  $\mathrm{L}\$\mathrm{W}_1[d]$ is bounded on $\mathbf{J}(X)$ whenever $d \in \mathfrak{C}$ is
  bounded (`isBounded_range_jMap_of_isBounded_d`, even if $w$ is unbounded).
-/

@[expose] public section

open Filter Function MeasureTheory PaperLib.TopologicalSpace Set Topology TopologicalSpace
open scoped ENNReal NNReal

namespace Papers.arxiv_2407_03030

universe u

/-! ### 0. Weight-Perturbation and Boundedness Estimates for $1$-Wasserstein Spaces -/

section WassersteinWeightBounds

/-- Extending the index `Finset` of a finite convex combination of Dirac measures by zero-weight
indices leaves the `RadonProbMeasure` unchanged. -/
theorem convexCombRadonProb_eq_of_subset {Z : Type u} [TopologicalSpace Z] [T1Space Z]
    {ι : Type*} {F E : Finset ι} (hFE : F ⊆ E) (w : ι → ℝ)
    (hwF0 : ∀ i ∈ F, 0 ≤ w i) (hwF1 : ∑ i ∈ F, w i = 1)
    (hwE0 : ∀ i ∈ E, 0 ≤ w i) (hwE1 : ∑ i ∈ E, w i = 1)
    (hzero : ∀ i ∈ E, i ∉ F → w i = 0) (x : ι → Z) :
    convexCombRadonProb F w hwF0 hwF1 x = convexCombRadonProb E w hwE0 hwE1 x := by
  apply RadonProbMeasure.ext
  rw [convexCombRadonProb_toMeasure, convexCombRadonProb_toMeasure]
  exact Finset.sum_subset hFE fun i hiE hiF ↦ by simp [hzero i hiE hiF]

/-- Weight-perturbation bound for $1$-Wasserstein distance between two finite convex combinations of
Dirac masses supported on the same indexed family `x : ι → Z`: for any basepoint `b : Z`,
`W_d(∑ u_i δ_{x_i}, ∑ v_i δ_{x_i}) ≤ ∑ |u_i - v_i| * d (x_i) b`. -/
theorem wasserstein1Dist_convexComb_weights_le {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    {ι : Type*} (E : Finset ι) (u v : ι → ℝ)
    (hu0 : ∀ i ∈ E, 0 ≤ u i) (hu1 : ∑ i ∈ E, u i = 1)
    (hv0 : ∀ i ∈ E, 0 ≤ v i) (hv1 : ∑ i ∈ E, v i = 1)
    (x : ι → Z) (b : Z) :
    let _ : T1Space Z := (t2Space_of_finiteDistClass ℭ).t1Space
    wasserstein1Dist hd
      ⟨convexCombRadonProb E u hu0 hu1 x, memWasserstein1_convexCombRadonProb ℭ E u hu0 hu1 x⟩
      ⟨convexCombRadonProb E v hv0 hv1 x, memWasserstein1_convexCombRadonProb ℭ E v hv0 hv1 x⟩ ≤
      ∑ i ∈ E, |u i - v i| * d (x i) b := by
  have _ : T2Space Z := t2Space_of_finiteDistClass ℭ
  let α : WassersteinSpace1 Z ℭ :=
    ⟨convexCombRadonProb E u hu0 hu1 x, memWasserstein1_convexCombRadonProb ℭ E u hu0 hu1 x⟩
  let β : WassersteinSpace1 Z ℭ :=
    ⟨convexCombRadonProb E v hv0 hv1 x, memWasserstein1_convexCombRadonProb ℭ E v hv0 hv1 x⟩
  change wasserstein1Dist hd α β ≤ ∑ i ∈ E, |u i - v i| * d (x i) b
  let _ : MetricSpace Z := d.toMetricSpace
  rw [wasserstein1Dist_eq_sSup_lipschitz hd α β]
  refine csSup_le ?_ ?_
  · refine ⟨0, fun _ ↦ 0, (LipschitzWith.const 0).weaken (by simp), ?_⟩
    rw [RadonProbMeasure.integral_def, RadonProbMeasure.integral_def]
    simp
  · rintro r ⟨f, hf, rfl⟩
    rw [convexCombRadonProb_integral, convexCombRadonProb_integral]
    have hdiff : (∑ i ∈ E, u i * f (x i)) - (∑ i ∈ E, v i * f (x i)) =
        ∑ i ∈ E, (u i - v i) * (f (x i) - f b) := by
      have hu_fb : ∑ i ∈ E, u i * f b = f b := by rw [← Finset.sum_mul, hu1, one_mul]
      have hv_fb : ∑ i ∈ E, v i * f b = f b := by rw [← Finset.sum_mul, hv1, one_mul]
      have hexp : ∑ i ∈ E, (u i - v i) * (f (x i) - f b) =
          (∑ i ∈ E, u i * f (x i)) - (∑ i ∈ E, v i * f (x i)) -
            (∑ i ∈ E, u i * f b) + (∑ i ∈ E, v i * f b) := by
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      linarith
    rw [hdiff]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hlip := hf.dist_le_mul (x i) b
    rw [NNReal.coe_one, one_mul, Real.dist_eq, d.toMetricSpace_dist] at hlip
    calc
      (u i - v i) * (f (x i) - f b) ≤ |(u i - v i) * (f (x i) - f b)| := le_abs_self _
      _ = |u i - v i| * |f (x i) - f b| := abs_mul _ _
      _ ≤ |u i - v i| * d (x i) b := mul_le_mul_of_nonneg_left hlip (abs_nonneg _)

/-- `Fin n`-indexed specialization of `wasserstein1Dist_convexComb_weights_le`: for nonnegative
weight vectors `s, t : Fin n → ℝ` summing to `1`, support points `x : Fin n → Z`, and any basepoint
`b : Z`, `W_d(∑ s_i δ_{x_i}, ∑ t_i δ_{x_i}) ≤ ∑ |s_i - t_i| * d (x_i) b`. -/
theorem wasserstein1Dist_convexCombFin_weights_le {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    {n : ℕ} (s t : Fin n → ℝ)
    (hs0 : ∀ i, 0 ≤ s i) (hs1 : ∑ i, s i = 1)
    (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∑ i, t i = 1)
    (x : Fin n → Z) (b : Z) :
    let _ : T1Space Z := (t2Space_of_finiteDistClass ℭ).t1Space
    wasserstein1Dist hd
      ⟨convexCombFinRadonProb s hs0 hs1 x, memWasserstein1_convexCombFinRadonProb ℭ s hs0 hs1 x⟩
      ⟨convexCombFinRadonProb t ht0 ht1 x, memWasserstein1_convexCombFinRadonProb ℭ t ht0 ht1 x⟩ ≤
      ∑ i, |s i - t i| * d (x i) b :=
  wasserstein1Dist_convexComb_weights_le hd Finset.univ s t
    (fun i _ ↦ hs0 i) hs1 (fun i _ ↦ ht0 i) ht1 x b

/-- If `d x y ≤ C` for all `x, y : Z`, then `wasserstein1Dist hd α β ≤ C` for all
`α, β : WassersteinSpace1 Z ℭ`. -/
theorem wasserstein1Dist_le_of_forall_le {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    (α β : WassersteinSpace1 Z ℭ) {C : ℝ} (hC : ∀ x y : Z, d x y ≤ C) :
    wasserstein1Dist hd α β ≤ C := by
  have _ : MetrizableSpace Z := metrizableSpace_of_finiteDistClass ℭ
  have hne : Nonempty Z := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have h0 : α.1.toMeasure Set.univ = 0 := by
      rw [Set.univ_eq_empty_iff.mpr hempty]; exact MeasureTheory.measure_empty
    exact zero_ne_one (h0 ▸ α.1.measure_univ)
  obtain ⟨z₀⟩ := hne
  have hC0 : 0 ≤ C := (d.dist_nonneg z₀ z₀).trans (hC z₀ z₀)
  rw [← ENNReal.ofReal_le_ofReal_iff hC0, ofReal_wasserstein1Dist hd α β]
  refine (wasserstein1EDist_le_of_isRadonCoupling (prod_isRadonCoupling α.1 β.1)).trans ?_
  let _ : MeasurableSpace (Z × Z) := borel (Z × Z)
  rw [RadonProbMeasure.lintegral_def]
  calc
    (∫⁻ q, ENNReal.ofReal (d q.1 q.2) ∂(α.1.prod β.1).toMeasure)
        ≤ ∫⁻ _, ENNReal.ofReal C ∂(α.1.prod β.1).toMeasure :=
          MeasureTheory.lintegral_mono fun q ↦ ENNReal.ofReal_le_ofReal (hC q.1 q.2)
    _ = ENNReal.ofReal C := by
          rw [MeasureTheory.lintegral_const, (α.1.prod β.1).measure_univ, mul_one]

end WassersteinWeightBounds

/-! ### 1. Stage-2 Space $\$\mathrm{W}_1(A)$ and Stage-3 Space $\mathrm{L}\$\mathrm{W}_1(A)$ -/

section StageSpaces

variable {X : Type u} [TopologicalSpace X] {A : Set X} {w : CompatibleMetric X}

/-- The finite-support supremum space `S = FinSuppLInf (Σ s : ℕ, (D s).cover)` attached to a
sequence of Whitney–Dugundji collections `D`. -/
abbrev wdSupSpace (D : ∀ s : ℕ, WDCollection X A s w) : Type u :=
  FinSuppLInf (Σ s : ℕ, (D s).cover)

/-- Stage-2 $\ell^1$-product compatible metric `W₁(d) ×_{ℓ¹} D_{L^∞}` on
`WassersteinSpace1 ↥A ℭ × wdSupSpace D` induced by `d ∈ ℭ`. -/
noncomputable def dwCompatibleMetric (D : ∀ s : ℕ, WDCollection X A s w)
    {ℭ : CompatibleMetric.FiniteDistClass ↥A} {d : CompatibleMetric ↥A} (hd : d ∈ ℭ) :
    CompatibleMetric (WassersteinSpace1 ↥A ℭ × wdSupSpace D) :=
  ell1CompatibleMetric (wdSupSpace D) (wasserstein1CompatibleMetric hd)

/-- Definitional unfolding of `dwCompatibleMetric`. -/
lemma dwCompatibleMetric_def (D : ∀ s : ℕ, WDCollection X A s w)
    {ℭ : CompatibleMetric.FiniteDistClass ↥A} {d : CompatibleMetric ↥A} (hd : d ∈ ℭ) :
    dwCompatibleMetric D hd =
      ell1CompatibleMetric (wdSupSpace D) (wasserstein1CompatibleMetric hd) :=
  rfl

/-- Pointwise evaluation of `dwCompatibleMetric`. -/
@[simp, grind =]
lemma dwCompatibleMetric_apply (D : ∀ s : ℕ, WDCollection X A s w)
    {ℭ : CompatibleMetric.FiniteDistClass ↥A} {d : CompatibleMetric ↥A} (hd : d ∈ ℭ)
    (p q : WassersteinSpace1 ↥A ℭ × wdSupSpace D) :
    dwCompatibleMetric D hd p q = wasserstein1Dist hd p.1 q.1 + dist p.2 q.2 :=
  rfl

/-- Supremum extended distance preservation for `dwCompatibleMetric` on `ℭ`. -/
theorem edist_dwCompatibleMetric (D : ∀ s : ℕ, WDCollection X A s w)
    {ℭ : CompatibleMetric.FiniteDistClass ↥A} {d e : CompatibleMetric ↥A}
    (hd : d ∈ ℭ) (he : e ∈ ℭ) :
    edist (dwCompatibleMetric D hd) (dwCompatibleMetric D he) = edist d e := by
  rw [dwCompatibleMetric_def, dwCompatibleMetric_def,
    (isometry_ell1CompatibleMetric (wdSupSpace D)) _ _, edist_wasserstein1CompatibleMetric]

/-- Stage-2 finite-distance class on `WassersteinSpace1 ↥A ℭ × wdSupSpace D` determined by `ℭ`. -/
noncomputable def dwFiniteDistClass (D : ∀ s : ℕ, WDCollection X A s w)
    (ℭ : CompatibleMetric.FiniteDistClass ↥A) :
    CompatibleMetric.FiniteDistClass (WassersteinSpace1 ↥A ℭ × wdSupSpace D) :=
  CompatibleMetric.FiniteDistClass.mk (dwCompatibleMetric D ℭ.nonempty.some_mem)

/-- Definitional unfolding of `dwFiniteDistClass`. -/
lemma dwFiniteDistClass_def (D : ∀ s : ℕ, WDCollection X A s w)
    (ℭ : CompatibleMetric.FiniteDistClass ↥A) :
    dwFiniteDistClass D ℭ =
      CompatibleMetric.FiniteDistClass.mk (dwCompatibleMetric D ℭ.nonempty.some_mem) :=
  rfl

/-- Every `d ∈ ℭ` induces `dwCompatibleMetric D hd ∈ dwFiniteDistClass D ℭ`. -/
theorem dwCompatibleMetric_mem (D : ∀ s : ℕ, WDCollection X A s w)
    {ℭ : CompatibleMetric.FiniteDistClass ↥A} {d : CompatibleMetric ↥A} (hd : d ∈ ℭ) :
    dwCompatibleMetric D hd ∈ dwFiniteDistClass D ℭ := by
  rw [dwFiniteDistClass_def, CompatibleMetric.FiniteDistClass.mem_mk_iff, edist_dwCompatibleMetric]
  exact CompatibleMetric.FiniteDistClass.edist_lt_top hd ℭ.nonempty.some_mem

/-- Stage-3 dyadic sequence space `L$W₁(A)` of sequences in
`WassersteinSpace1 ↥A ℭ × wdSupSpace D` integrable with respect to `dyadicProbMeasure`. -/
abbrev lldwSpace (D : ∀ s : ℕ, WDCollection X A s w)
    (ℭ : CompatibleMetric.FiniteDistClass ↥A) : Type u :=
  DyadicSeqSpace (WassersteinSpace1 ↥A ℭ × wdSupSpace D) (dwFiniteDistClass D ℭ)

/-- Stage-3 compatible metric `L$W₁[d]` on `lldwSpace D ℭ` associated with `d ∈ ℭ`. -/
noncomputable def lldwCompatibleMetric (D : ∀ s : ℕ, WDCollection X A s w)
    {ℭ : CompatibleMetric.FiniteDistClass ↥A} {d : CompatibleMetric ↥A} (hd : d ∈ ℭ) :
    CompatibleMetric (lldwSpace D ℭ) :=
  dyadicSeqCompatibleMetric (dwCompatibleMetric_mem D hd)

/-- Definitional unfolding of `lldwCompatibleMetric`. -/
lemma lldwCompatibleMetric_def (D : ∀ s : ℕ, WDCollection X A s w)
    {ℭ : CompatibleMetric.FiniteDistClass ↥A} {d : CompatibleMetric ↥A} (hd : d ∈ ℭ) :
    lldwCompatibleMetric D hd = dyadicSeqCompatibleMetric (dwCompatibleMetric_mem D hd) :=
  rfl

/-- Pointwise evaluation of `lldwCompatibleMetric` via `dyadicSeqDist`. -/
@[grind =]
lemma lldwCompatibleMetric_apply (D : ∀ s : ℕ, WDCollection X A s w)
    {ℭ : CompatibleMetric.FiniteDistClass ↥A} {d : CompatibleMetric ↥A} (hd : d ∈ ℭ)
    (f g : lldwSpace D ℭ) :
    lldwCompatibleMetric D hd f g = dyadicSeqDist (dwCompatibleMetric D hd) f g := by
  rw [lldwCompatibleMetric_def, dyadicSeqCompatibleMetric_apply]

/-- Supremum extended distance preservation for `lldwCompatibleMetric` on `ℭ`. -/
theorem edist_lldwCompatibleMetric (D : ∀ s : ℕ, WDCollection X A s w)
    {ℭ : CompatibleMetric.FiniteDistClass ↥A} {d e : CompatibleMetric ↥A}
    (hd : d ∈ ℭ) (he : e ∈ ℭ) :
    edist (lldwCompatibleMetric D hd) (lldwCompatibleMetric D he) = edist d e := by
  rw [lldwCompatibleMetric_def, lldwCompatibleMetric_def, edist_dyadicSeqCompatibleMetric,
    edist_dwCompatibleMetric]

/-- Canonical constant-sequence isometric embedding `I : ↥A → lldwSpace D ℭ` sending `a : ↥A` to
`s ↦ (δ_a, 0)`. -/
noncomputable def lldwEmb (D : ∀ s : ℕ, WDCollection X A s w)
    (ℭ : CompatibleMetric.FiniteDistClass ↥A) (a : ↥A) : lldwSpace D ℭ :=
  dyadicSeqEmb (dwFiniteDistClass D ℭ) (ell1Emb (0 : wdSupSpace D) (wasserstein1Emb ↥A ℭ a))

/-- Definitional unfolding of `lldwEmb`. -/
lemma lldwEmb_def (D : ∀ s : ℕ, WDCollection X A s w)
    (ℭ : CompatibleMetric.FiniteDistClass ↥A) (a : ↥A) :
    lldwEmb D ℭ a =
      dyadicSeqEmb (dwFiniteDistClass D ℭ) (ell1Emb (0 : wdSupSpace D) (wasserstein1Emb ↥A ℭ a)) :=
  rfl

/-- Coordinate evaluation of `lldwEmb`. -/
@[simp, grind =]
lemma lldwEmb_apply (D : ∀ s : ℕ, WDCollection X A s w)
    (ℭ : CompatibleMetric.FiniteDistClass ↥A) (a : ↥A) (s : ℕ) :
    lldwEmb D ℭ a s = (wasserstein1Emb ↥A ℭ a, 0) :=
  rfl

/-- The canonical map `lldwEmb D ℭ : ↥A → lldwSpace D ℭ` is a topological embedding. -/
theorem isEmbedding_lldwEmb (D : ∀ s : ℕ, WDCollection X A s w)
    (ℭ : CompatibleMetric.FiniteDistClass ↥A) :
    Topology.IsEmbedding (lldwEmb D ℭ) := by
  have hcomp : lldwEmb D ℭ =
      dyadicSeqEmb (dwFiniteDistClass D ℭ) ∘
        ell1Emb (0 : wdSupSpace D) ∘ wasserstein1Emb ↥A ℭ := rfl
  rw [hcomp]
  exact (isEmbedding_dyadicSeqEmb (dwFiniteDistClass D ℭ)).comp
    ((isEmbedding_ell1Emb (0 : wdSupSpace D)).comp (isEmbedding_wasserstein1Emb ↥A ℭ))

/-- Isometric property of `lldwEmb` with respect to every `d ∈ ℭ`. -/
@[simp]
theorem lldwCompatibleMetric_emb (D : ∀ s : ℕ, WDCollection X A s w)
    {ℭ : CompatibleMetric.FiniteDistClass ↥A} {d : CompatibleMetric ↥A} (hd : d ∈ ℭ)
    (x y : ↥A) :
    lldwCompatibleMetric D hd (lldwEmb D ℭ x) (lldwEmb D ℭ y) = d x y := by
  rw [lldwCompatibleMetric_def, lldwEmb_def, lldwEmb_def, dyadicSeqCompatibleMetric_emb,
    dwCompatibleMetric_def, ell1CompatibleMetric_emb_eq, wasserstein1CompatibleMetric_apply,
    wasserstein1Dist_emb_eq]

end StageSpaces

/-! ### 2. The Wasserstein Partition Map $\mathbf{H}(x, s)$ and Continuity -/

section HLMap

/-- For `x ∉ A`, the partition of unity functions of `D` sum to `1` over any `Finset` containing
`{O : D.cover | D.partFun O x ≠ 0}`. -/
theorem WDCollection.sum_partFun_eq_one_of_notMem {X : Type u} [TopologicalSpace X]
    {A : Set X} {k : ℕ} {w : CompatibleMetric X} (D : WDCollection X A k w)
    {x : X} (hx : x ∉ A) {E : Finset D.cover}
    (hE : ∀ O : D.cover, D.partFun O x ≠ 0 → O ∈ E) :
    ∑ O ∈ E, D.partFun O x = 1 := by
  have hsub : Function.support (fun O : D.cover ↦ D.partFun O x) ⊆ (E : Set D.cover) :=
    fun O hO ↦ hE O hO
  have hfin := D.finsum_partFun x
  rw [finsum_eq_sum_of_support_subset _ hsub] at hfin
  simpa [hx] using hfin

/-- The Wasserstein partition map `H(x, s) ∈ WassersteinSpace1 ↥A ℭ`, defined as `δ_x` for `x ∈ A`
and as the finite convex combination `∑_{O ∈ E_s} φ_{O, s}(x) δ_{a_{O, s}}` for `x ∉ A`. -/
noncomputable def hlMap {X : Type u} [TopologicalSpace X] {A : Set X} {w : CompatibleMetric X}
    (D : ∀ s : ℕ, WDCollection X A s w) (ℭ : CompatibleMetric.FiniteDistClass ↥A)
    (x : X) (s : ℕ) : WassersteinSpace1 ↥A ℭ :=
  @dite _ (x ∈ A) (Classical.propDecidable (x ∈ A))
    (fun hx ↦ wasserstein1Emb ↥A ℭ ⟨x, hx⟩)
    (fun hx ↦
      let _ : T1Space ↥A := (t2Space_of_finiteDistClass ℭ).t1Space
      let F : Finset (D s).cover := ((D s).finite_support_at x).toFinset
      have hw0 : ∀ O ∈ F, 0 ≤ (D s).partFun O x := fun O _ ↦ (D s).partFun_nonneg O x
      have hw1 : ∑ O ∈ F, (D s).partFun O x = 1 :=
        (D s).sum_partFun_eq_one_of_notMem hx fun _ hO ↦ (Set.Finite.mem_toFinset _).mpr hO
      ⟨convexCombRadonProb F (fun O ↦ (D s).partFun O x) hw0 hw1
          (fun O ↦ ⟨(D s).aPt O, (D s).aPt_mem O⟩),
        memWasserstein1_convexCombRadonProb ℭ F (fun O ↦ (D s).partFun O x) hw0 hw1
          (fun O ↦ ⟨(D s).aPt O, (D s).aPt_mem O⟩)⟩)

/-- At any `x ∈ A`, `hlMap D ℭ x s` equals the Dirac measure `wasserstein1Emb ↥A ℭ ⟨x, hx⟩`. -/
@[simp]
theorem hlMap_of_mem {X : Type u} [TopologicalSpace X] {A : Set X} {w : CompatibleMetric X}
    (D : ∀ s : ℕ, WDCollection X A s w) (ℭ : CompatibleMetric.FiniteDistClass ↥A)
    {x : X} (hx : x ∈ A) (s : ℕ) :
    hlMap D ℭ x s = wasserstein1Emb ↥A ℭ ⟨x, hx⟩ := by
  classical
  unfold hlMap
  split_ifs
  rfl

/-- At any `x ∉ A`, `hlMap D ℭ x s` equals the finite convex combination of anchor Dirac masses
over any `Finset` `E` containing `{O : (D s).cover | (D s).partFun O x ≠ 0}`. -/
theorem hlMap_eq_convexComb_of_subset {X : Type u} [TopologicalSpace X] {A : Set X}
    {w : CompatibleMetric X} (D : ∀ s : ℕ, WDCollection X A s w)
    (ℭ : CompatibleMetric.FiniteDistClass ↥A) {x : X} (hx : x ∉ A) (s : ℕ)
    (E : Finset (D s).cover) (hE : ∀ O : (D s).cover, (D s).partFun O x ≠ 0 → O ∈ E) :
    let _ : T1Space ↥A := (t2Space_of_finiteDistClass ℭ).t1Space
    hlMap D ℭ x s =
      ⟨convexCombRadonProb E (fun O ↦ (D s).partFun O x)
          (fun O _ ↦ (D s).partFun_nonneg O x)
          ((D s).sum_partFun_eq_one_of_notMem hx hE)
          (fun O ↦ ⟨(D s).aPt O, (D s).aPt_mem O⟩),
        memWasserstein1_convexCombRadonProb ℭ E (fun O ↦ (D s).partFun O x)
          (fun O _ ↦ (D s).partFun_nonneg O x)
          ((D s).sum_partFun_eq_one_of_notMem hx hE)
          (fun O ↦ ⟨(D s).aPt O, (D s).aPt_mem O⟩)⟩ := by
  classical
  have _ : T1Space ↥A := (t2Space_of_finiteDistClass ℭ).t1Space
  unfold hlMap
  rw [dite_eq_right (fun h ↦ (hx h).elim)]
  apply WassersteinSpace1.ext
  dsimp only
  let F : Finset (D s).cover := ((D s).finite_support_at x).toFinset
  have hFE : F ⊆ E := fun O hOF ↦
    hE O ((Set.Finite.mem_toFinset ((D s).finite_support_at x)).mp hOF)
  have hzero : ∀ O ∈ E, O ∉ F → (D s).partFun O x = 0 := fun O _ hOF ↦ by
    by_contra hne
    exact hOF ((Set.Finite.mem_toFinset ((D s).finite_support_at x)).mpr hne)
  exact convexCombRadonProb_eq_of_subset hFE _ _ _ _ _ hzero _

/-- At any `x ∉ A`, `hlMap D ℭ x s` equals the finite convex combination of anchor Dirac masses
over `((D s).finite_support_at x).toFinset`. -/
theorem hlMap_of_notMem {X : Type u} [TopologicalSpace X] {A : Set X} {w : CompatibleMetric X}
    (D : ∀ s : ℕ, WDCollection X A s w) (ℭ : CompatibleMetric.FiniteDistClass ↥A)
    {x : X} (hx : x ∉ A) (s : ℕ) :
    let _ : T1Space ↥A := (t2Space_of_finiteDistClass ℭ).t1Space
    hlMap D ℭ x s =
      ⟨convexCombRadonProb ((D s).finite_support_at x).toFinset (fun O ↦ (D s).partFun O x)
          (fun O _ ↦ (D s).partFun_nonneg O x)
          ((D s).sum_partFun_eq_one_of_notMem hx fun _ hO ↦ (Set.Finite.mem_toFinset _).mpr hO)
          (fun O ↦ ⟨(D s).aPt O, (D s).aPt_mem O⟩),
        memWasserstein1_convexCombRadonProb ℭ ((D s).finite_support_at x).toFinset
          (fun O ↦ (D s).partFun O x)
          (fun O _ ↦ (D s).partFun_nonneg O x)
          ((D s).sum_partFun_eq_one_of_notMem hx fun _ hO ↦ (Set.Finite.mem_toFinset _).mpr hO)
          (fun O ↦ ⟨(D s).aPt O, (D s).aPt_mem O⟩)⟩ :=
  hlMap_eq_convexComb_of_subset D ℭ hx s ((D s).finite_support_at x).toFinset
    fun _ hO ↦ (Set.Finite.mem_toFinset _).mpr hO

/-- Whenever `w.restrict A = m` (`m ∈ ℭ`), every `x : X`, `b : ↥A`, and `s : ℕ` satisfy
`wasserstein1Dist hm (hlMap D ℭ x s) (wasserstein1Emb ↥A ℭ b) ≤ 4 * w x b.1`. -/
theorem wasserstein1Dist_hlMap_emb_le {X : Type u} [TopologicalSpace X] {A : Set X}
    {ℭ : CompatibleMetric.FiniteDistClass ↥A} {m : CompatibleMetric ↥A} (hm : m ∈ ℭ)
    {w : CompatibleMetric X} (hw_ext : w.restrict A = m)
    (D : ∀ s : ℕ, WDCollection X A s w) (x : X) (b : ↥A) (s : ℕ) :
    wasserstein1Dist hm (hlMap D ℭ x s) (wasserstein1Emb ↥A ℭ b) ≤ 4 * w x b.1 := by
  by_cases hx : x ∈ A
  · rw [hlMap_of_mem D ℭ hx s, wasserstein1Dist_emb_eq, ← hw_ext, CompatibleMetric.restrict_apply]
    linarith [w.dist_nonneg x b.1]
  · have _ : T1Space ↥A := (t2Space_of_finiteDistClass ℭ).t1Space
    let F : Finset (D s).cover := ((D s).finite_support_at x).toFinset
    rw [hlMap_of_notMem D ℭ hx s, wasserstein1Dist_convexComb_dirac]
    have hsum1 : ∑ O ∈ F, (D s).partFun O x = 1 :=
      (D s).sum_partFun_eq_one_of_notMem hx fun _ hO ↦ (Set.Finite.mem_toFinset _).mpr hO
    calc
      ∑ O ∈ F, (D s).partFun O x * m ⟨(D s).aPt O, (D s).aPt_mem O⟩ b
          ≤ ∑ O ∈ F, (D s).partFun O x * (4 * w x b.1) := by
            refine Finset.sum_le_sum fun O hOF ↦ ?_
            have hne : (D s).partFun O x ≠ 0 :=
              (Set.Finite.mem_toFinset ((D s).finite_support_at x)).mp hOF
            have hpos : 0 < (D s).partFun O x :=
              lt_of_le_of_ne ((D s).partFun_nonneg O x) (Ne.symm hne)
            have haPt : w b.1 ((D s).aPt O) ≤ 4 * w b.1 x := (D s).dist_aPt_le b.2 O hpos
            have hm_eq : m ⟨(D s).aPt O, (D s).aPt_mem O⟩ b = w b.1 ((D s).aPt O) := by
              rw [← hw_ext, CompatibleMetric.restrict_apply, w.dist_comm]
            have hm_le : m ⟨(D s).aPt O, (D s).aPt_mem O⟩ b ≤ 4 * w x b.1 := by
              rw [hm_eq]; linarith [w.dist_comm b.1 x]
            exact mul_le_mul_of_nonneg_left hm_le ((D s).partFun_nonneg O x)
      _ = 4 * w x b.1 := by rw [← Finset.sum_mul, hsum1, one_mul]

private lemma continuous_finset_sum_real {X ι : Type*} [TopologicalSpace X] (E : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ E, Continuous (f i)) :
    Continuous (fun x : X ↦ ∑ i ∈ E, f i x) := by
  classical
  induction E using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd : Continuous (fun x ↦ f a x + ∑ i ∈ s, f i x) := hfa.add hfs
    simpa only [Finset.sum_insert ha] using hadd

/-- For each fixed `s : ℕ`, the map `x ↦ hlMap D ℭ x s` from `X` to `WassersteinSpace1 ↥A ℭ` is
continuous whenever `A` is closed and `w.restrict A = m` (`m ∈ ℭ`). -/
theorem continuous_hlMap {X : Type u} [TopologicalSpace X] {A : Set X} (hA : IsClosed A)
    {ℭ : CompatibleMetric.FiniteDistClass ↥A} {m : CompatibleMetric ↥A} (hm : m ∈ ℭ)
    {w : CompatibleMetric X} (hw_ext : w.restrict A = m)
    (D : ∀ s : ℕ, WDCollection X A s w) (s : ℕ) :
    Continuous (fun x : X ↦ hlMap D ℭ x s) := by
  let _ : MetricSpace X := w.toMetricSpace
  let _ : MetricSpace (WassersteinSpace1 ↥A ℭ) := (wasserstein1CompatibleMetric hm).toMetricSpace
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  by_cases hp : p ∈ A
  · have hδ : 0 < ε / 5 := by positivity
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds p hδ) fun z hz ↦ ?_
    have hwzp : w z p < ε / 5 := Metric.mem_ball.mp hz
    have hle : wasserstein1Dist hm (hlMap D ℭ z s) (hlMap D ℭ p s) ≤ 4 * w z p := by
      rw [hlMap_of_mem D ℭ hp s]
      exact wasserstein1Dist_hlMap_emb_le hm hw_ext D z ⟨p, hp⟩ s
    change wasserstein1Dist hm (hlMap D ℭ z s) (hlMap D ℭ p s) < ε
    linarith [w.dist_nonneg z p]
  · have hpc : p ∈ Aᶜ := hp
    obtain ⟨O₀_set, hO₀_mem, _⟩ := (D s).sUnion_cover.symm ▸ hpc
    let b₀ : ↥A := ⟨(D s).aPt ⟨O₀_set, hO₀_mem⟩, (D s).aPt_mem ⟨O₀_set, hO₀_mem⟩⟩
    obtain ⟨t, ht_nhds, ht_fin⟩ := (D s).locallyFinite_on_compl ⟨p, hpc⟩
    rw [mem_nhds_subtype] at ht_nhds
    obtain ⟨U_raw, hU_nhds, hU_sub⟩ := ht_nhds
    let W : Set X := U_raw ∩ Aᶜ
    have hW_nhds : W ∈ 𝓝 p := Filter.inter_mem hU_nhds (hA.isOpen_compl.mem_nhds hpc)
    have hpW : p ∈ W := ⟨mem_of_mem_nhds hU_nhds, hpc⟩
    let E : Finset (D s).cover := ht_fin.toFinset
    have hsuppW : ∀ z ∈ W, ∀ O : (D s).cover, (D s).partFun O z ≠ 0 → O ∈ E :=
      fun z ⟨hzU, hzc⟩ O hne ↦
        (Set.Finite.mem_toFinset _).mpr ⟨⟨z, hzc⟩, (D s).support_partFun_subset O hne, hU_sub hzU⟩
    let g : X → ℝ := fun z ↦
      ∑ O ∈ E, |(D s).partFun O z - (D s).partFun O p| *
        m ⟨(D s).aPt O, (D s).aPt_mem O⟩ b₀
    have hg_cont : Continuous g :=
      continuous_finset_sum_real E fun O _ ↦
        (((D s).partFun O).continuous.sub continuous_const).abs.mul continuous_const
    have hgp : g p = 0 := by simp [g]
    have hg_nhds : {z : X | g z < ε} ∈ 𝓝 p :=
      (isOpen_lt hg_cont continuous_const).mem_nhds (by simp [hgp, hε])
    refine Filter.eventually_of_mem (Filter.inter_mem hW_nhds hg_nhds) fun z ⟨hzW, hgz⟩ ↦ ?_
    change wasserstein1Dist hm (hlMap D ℭ z s) (hlMap D ℭ p s) < ε
    rw [hlMap_eq_convexComb_of_subset D ℭ hzW.2 s E (hsuppW z hzW),
      hlMap_eq_convexComb_of_subset D ℭ hp s E (hsuppW p hpW)]
    exact (wasserstein1Dist_convexComb_weights_le hm E _ _ _ _ _ _ _ b₀).trans_lt hgz

end HLMap

/-! ### 3. The Map $\mathbf{J}$, Boundedness Properties, Counterexample, and Restriction to $A$ -/

section JMapTermSection

variable {X : Type u} [TopologicalSpace X] {A : Set X} {w : CompatibleMetric X}

/-- Stage-2 coordinate `J_s(x) = (H(x, s), h(x, s))` in `WassersteinSpace1 ↥A ℭ × wdSupSpace D`. -/
noncomputable def jMapTerm (D : ∀ s : ℕ, WDCollection X A s w)
    (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    (ℭ : CompatibleMetric.FiniteDistClass ↥A) (x : X) (s : ℕ) :
    WassersteinSpace1 ↥A ℭ × wdSupSpace D :=
  (hlMap D ℭ x s, hrMap D σ hσ_supp x s)

/-- Definitional unfolding of `jMapTerm`. -/
lemma jMapTerm_def (D : ∀ s : ℕ, WDCollection X A s w)
    (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    (ℭ : CompatibleMetric.FiniteDistClass ↥A) (x : X) (s : ℕ) :
    jMapTerm D σ hσ_supp ℭ x s = (hlMap D ℭ x s, hrMap D σ hσ_supp x s) :=
  rfl

/-- First projection of `jMapTerm`. -/
@[simp, grind =]
lemma jMapTerm_fst (D : ∀ s : ℕ, WDCollection X A s w)
    (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    (ℭ : CompatibleMetric.FiniteDistClass ↥A) (x : X) (s : ℕ) :
    (jMapTerm D σ hσ_supp ℭ x s).1 = hlMap D ℭ x s :=
  rfl

/-- Second projection of `jMapTerm`. -/
@[simp, grind =]
lemma jMapTerm_snd (D : ∀ s : ℕ, WDCollection X A s w)
    (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    (ℭ : CompatibleMetric.FiniteDistClass ↥A) (x : X) (s : ℕ) :
    (jMapTerm D σ hσ_supp ℭ x s).2 = hrMap D σ hσ_supp x s :=
  rfl

/-- On `A`, `jMapTerm` evaluates to `(δ_x, 0)`. -/
@[simp]
lemma jMapTerm_of_mem (D : ∀ s : ℕ, WDCollection X A s w)
    (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    (ℭ : CompatibleMetric.FiniteDistClass ↥A) {x : X} (hx : x ∈ A) (s : ℕ) :
    jMapTerm D σ hσ_supp ℭ x s = (wasserstein1Emb ↥A ℭ ⟨x, hx⟩, 0) := by
  rw [jMapTerm_def, hlMap_of_mem D ℭ hx s, hrMap_eq_zero_of_mem_A D σ hσ_supp hx s]

end JMapTermSection

section JMapAndBoundedness

variable {X : Type u} [TopologicalSpace X] {A : Set X}
  {ℭ : CompatibleMetric.FiniteDistClass ↥A} {m : CompatibleMetric ↥A}
  {w : CompatibleMetric X}

/-- Uniform stage-2 distance bound: for all `x : X`, `y : ↥A`, and `s : ℕ`,
`dwCompatibleMetric D hm (jMapTerm D σ hσ_supp ℭ x s) (ell1Emb 0 (wasserstein1Emb ↥A ℭ y)) ≤
4 * w x y.1 + 1`. -/
theorem dwCompatibleMetric_jMapTerm_emb_le (hm : m ∈ ℭ) (hw_ext : w.restrict A = m)
    (D : ∀ s : ℕ, WDCollection X A s w) (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_range : ∀ s O x, σ s O x ∈ Set.Icc (0 : ℝ) 1)
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    (x : X) (y : ↥A) (s : ℕ) :
    dwCompatibleMetric D hm (jMapTerm D σ hσ_supp ℭ x s)
      (ell1Emb (0 : wdSupSpace D) (wasserstein1Emb ↥A ℭ y)) ≤ 4 * w x y.1 + 1 := by
  rw [dwCompatibleMetric_apply, jMapTerm_fst, jMapTerm_snd, ell1Emb_apply]
  have h1 := wasserstein1Dist_hlMap_emb_le hm hw_ext D x y s
  have h2 : dist (hrMap D σ hσ_supp x s) (0 : wdSupSpace D) ≤ 1 := by
    rw [← hrMap_eq_zero_of_mem_A D σ hσ_supp y.2 s]
    exact dist_hrMap_le_one D σ hσ_range hσ_supp x y.1 s
  linarith

/-- The map `J : X → lldwSpace D ℭ` sending each `x : X` to the dyadic-integrable sequence
`s ↦ (H(x, s), h(x, s))`. -/
noncomputable def jMap (hAne : A.Nonempty) (hm : m ∈ ℭ) (hw_ext : w.restrict A = m)
    (D : ∀ s : ℕ, WDCollection X A s w) (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_range : ∀ s O x, σ s O x ∈ Set.Icc (0 : ℝ) 1)
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    (x : X) : lldwSpace D ℭ :=
  ⟨fun s ↦ jMapTerm D σ hσ_supp ℭ x s,
    let y₀ : ↥A := ⟨hAne.some, hAne.some_mem⟩
    mem_dyadicSeqSpace_of_forall_le (dwCompatibleMetric_mem D hm)
      (a := ell1Emb (0 : wdSupSpace D) (wasserstein1Emb ↥A ℭ y₀))
      (M := 4 * w x y₀.1 + 1)
      fun s ↦ dwCompatibleMetric_jMapTerm_emb_le hm hw_ext D σ hσ_range hσ_supp x y₀ s⟩

/-- Coordinate evaluation of `jMap`. -/
@[simp, grind =]
lemma jMap_apply (hAne : A.Nonempty) (hm : m ∈ ℭ) (hw_ext : w.restrict A = m)
    (D : ∀ s : ℕ, WDCollection X A s w) (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_range : ∀ s O x, σ s O x ∈ Set.Icc (0 : ℝ) 1)
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    (x : X) (s : ℕ) :
    jMap hAne hm hw_ext D σ hσ_range hσ_supp x s = jMapTerm D σ hσ_supp ℭ x s :=
  rfl

/-- At every `a : ↥A`, `jMap` agrees with the canonical constant-sequence embedding `lldwEmb`. -/
@[simp]
theorem jMap_coe_eq_lldwEmb (hAne : A.Nonempty) (hm : m ∈ ℭ) (hw_ext : w.restrict A = m)
    (D : ∀ s : ℕ, WDCollection X A s w) (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_range : ∀ s O x, σ s O x ∈ Set.Icc (0 : ℝ) 1)
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    (a : ↥A) :
    jMap hAne hm hw_ext D σ hσ_range hσ_supp a.1 = lldwEmb D ℭ a := by
  apply DyadicSeqSpace.ext
  intro s
  exact jMapTerm_of_mem D σ hσ_supp ℭ a.2 s

/-- On `A`, `jMap` is isometric with respect to `lldwCompatibleMetric D hd` for every `d ∈ ℭ`. -/
theorem lldwCompatibleMetric_jMap_coe (hAne : A.Nonempty) (hm : m ∈ ℭ) (hw_ext : w.restrict A = m)
    (D : ∀ s : ℕ, WDCollection X A s w) (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_range : ∀ s O x, σ s O x ∈ Set.Icc (0 : ℝ) 1)
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    {d : CompatibleMetric ↥A} (hd : d ∈ ℭ) (x y : ↥A) :
    lldwCompatibleMetric D hd
      (jMap hAne hm hw_ext D σ hσ_range hσ_supp x.1)
      (jMap hAne hm hw_ext D σ hσ_range hσ_supp y.1) = d x y := by
  rw [jMap_coe_eq_lldwEmb, jMap_coe_eq_lldwEmb, lldwCompatibleMetric_emb]

/-- For every `x : X` and `y : ↥A`,
`lldwCompatibleMetric D hm (jMap ... x) (lldwEmb D ℭ y) ≤ 4 * w x y.1 + 1`. -/
theorem lldwCompatibleMetric_jMap_emb_le (hAne : A.Nonempty) (hm : m ∈ ℭ)
    (hw_ext : w.restrict A = m) (D : ∀ s : ℕ, WDCollection X A s w)
    (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_range : ∀ s O x, σ s O x ∈ Set.Icc (0 : ℝ) 1)
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    (x : X) (y : ↥A) :
    lldwCompatibleMetric D hm
      (jMap hAne hm hw_ext D σ hσ_range hσ_supp x) (lldwEmb D ℭ y) ≤ 4 * w x y.1 + 1 := by
  rw [lldwCompatibleMetric_apply]
  exact dyadicSeqDist_le_of_forall_le (dwCompatibleMetric D hm) _ _ fun s ↦
    dwCompatibleMetric_jMapTerm_emb_le hm hw_ext D σ hσ_range hσ_supp x y s

/-- If the ambient metric `w` is bounded on `X`, then `Set.range jMap` is bounded with respect to
`lldwCompatibleMetric D hm`. -/
theorem isBounded_range_jMap_of_isBounded_w (hAne : A.Nonempty) (hm : m ∈ ℭ)
    (hw_ext : w.restrict A = m) (D : ∀ s : ℕ, WDCollection X A s w)
    (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_range : ∀ s O x, σ s O x ∈ Set.Icc (0 : ℝ) 1)
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    (hw_bd : w.IsBounded Set.univ) :
    (lldwCompatibleMetric D hm).IsBounded
      (Set.range (jMap hAne hm hw_ext D σ hσ_range hσ_supp)) := by
  obtain ⟨C, hC⟩ := (w.isBounded_iff Set.univ).mp hw_bd
  let y₀ : ↥A := ⟨hAne.some, hAne.some_mem⟩
  rw [(lldwCompatibleMetric D hm).isBounded_iff]
  refine ⟨8 * C + 2, ?_⟩
  rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩
  have htri := (lldwCompatibleMetric D hm).dist_triangle
    (jMap hAne hm hw_ext D σ hσ_range hσ_supp x₁)
    (lldwEmb D ℭ y₀)
    (jMap hAne hm hw_ext D σ hσ_range hσ_supp x₂)
  rw [(lldwCompatibleMetric D hm).dist_comm (lldwEmb D ℭ y₀)] at htri
  have h1 := lldwCompatibleMetric_jMap_emb_le hAne hm hw_ext D σ hσ_range hσ_supp x₁ y₀
  have h2 := lldwCompatibleMetric_jMap_emb_le hAne hm hw_ext D σ hσ_range hσ_supp x₂ y₀
  have hc1 : w x₁ y₀.1 ≤ C := hC x₁ trivial y₀.1 trivial
  have hc2 : w x₂ y₀.1 ≤ C := hC x₂ trivial y₀.1 trivial
  linarith

/-- For any `d ∈ ℭ` bounded above by `C` on `↥A`, `lldwCompatibleMetric D hd` on `jMap` is bounded
above by `C + 1` on all of `X`, even when the ambient metric `w` is unbounded. -/
theorem lldwCompatibleMetric_jMap_le_of_forall_le (hAne : A.Nonempty) (hm : m ∈ ℭ)
    (hw_ext : w.restrict A = m) (D : ∀ s : ℕ, WDCollection X A s w)
    (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_range : ∀ s O x, σ s O x ∈ Set.Icc (0 : ℝ) 1)
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    {d : CompatibleMetric ↥A} (hd : d ∈ ℭ) {C : ℝ} (hC : ∀ a b : ↥A, d a b ≤ C) (x y : X) :
    lldwCompatibleMetric D hd
      (jMap hAne hm hw_ext D σ hσ_range hσ_supp x)
      (jMap hAne hm hw_ext D σ hσ_range hσ_supp y) ≤ C + 1 := by
  rw [lldwCompatibleMetric_apply]
  refine dyadicSeqDist_le_of_forall_le (dwCompatibleMetric D hd) _ _ fun s ↦ ?_
  rw [jMap_apply, jMap_apply, dwCompatibleMetric_apply, jMapTerm_fst, jMapTerm_fst,
    jMapTerm_snd, jMapTerm_snd]
  exact add_le_add (wasserstein1Dist_le_of_forall_le hd _ _ hC)
    (dist_hrMap_le_one D σ hσ_range hσ_supp x y s)

/-- Whenever `d ∈ ℭ` is bounded on `↥A`, `Set.range jMap` is bounded with respect to
`lldwCompatibleMetric D hd` (without requiring `w` to be bounded). -/
theorem isBounded_range_jMap_of_isBounded_d (hAne : A.Nonempty) (hm : m ∈ ℭ)
    (hw_ext : w.restrict A = m) (D : ∀ s : ℕ, WDCollection X A s w)
    (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_range : ∀ s O x, σ s O x ∈ Set.Icc (0 : ℝ) 1)
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    {d : CompatibleMetric ↥A} (hd : d ∈ ℭ) (hbd : d.IsBounded Set.univ) :
    (lldwCompatibleMetric D hd).IsBounded
      (Set.range (jMap hAne hm hw_ext D σ hσ_range hσ_supp)) := by
  obtain ⟨C, hC⟩ := (d.isBounded_iff Set.univ).mp hbd
  rw [(lldwCompatibleMetric D hd).isBounded_iff]
  refine ⟨C + 1, ?_⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact lldwCompatibleMetric_jMap_le_of_forall_le hAne hm hw_ext D σ hσ_range hσ_supp hd
    (fun a b ↦ hC a trivial b trivial) x y

/-- Counterexample on `X = Set.Icc (0 : ℝ) 1` and `A = {0}` with bounded metric
`w = CompatibleMetric.ofSelf X`: for any sequence of Whitney–Dugundji collections `D`, the ambient
metric `lldwCompatibleMetric D hm` is unbounded on `Set.univ : Set (lldwSpace D ℭ)`. -/
theorem not_isBounded_univ_lldwCompatibleMetric_unitInterval
    (D : ∀ s : ℕ,
      WDCollection (Set.Icc (0 : ℝ) 1) {(⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1)} s
        (CompatibleMetric.ofSelf (Set.Icc (0 : ℝ) 1))) :
    let w := CompatibleMetric.ofSelf (Set.Icc (0 : ℝ) 1)
    let A : Set (Set.Icc (0 : ℝ) 1) := {(⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1)}
    let m := w.restrict A
    let ℭ := CompatibleMetric.FiniteDistClass.mk m
    ¬ (lldwCompatibleMetric D (CompatibleMetric.FiniteDistClass.self_mem_mk m)).IsBounded
        (Set.univ : Set (lldwSpace D ℭ)) := by
  intro w A m ℭ hbd
  let hm : m ∈ ℭ := CompatibleMetric.FiniteDistClass.self_mem_mk m
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have hx₁_compl : x₁ ∈ Aᶜ := by
    change x₁ ≠ x₀
    intro heq
    have hval : (x₁ : ℝ) = (x₀ : ℝ) := congrArg Subtype.val heq
    norm_num [x₁, x₀] at hval
  obtain ⟨O_set, hO_mem, _⟩ := (D 0).sUnion_cover.symm ▸ hx₁_compl
  let O₀ : (D 0).cover := ⟨O_set, hO_mem⟩
  let a₀ : ↥A := ⟨x₀, Set.mem_singleton x₀⟩
  obtain ⟨C, hC⟩ := ((lldwCompatibleMetric D hm).isBounded_iff Set.univ).mp hbd
  let R : ℝ := max C 0 + 1
  have hR_pos : 0 < R := by linarith [le_max_right C 0]
  have hC_lt_R : C < R := by linarith [le_max_left C 0]
  let sR : wdSupSpace D := ⟨Finsupp.single ⟨0, O₀⟩ R⟩
  let fR : lldwSpace D ℭ :=
    dyadicSeqEmb (dwFiniteDistClass D ℭ) (wasserstein1Emb ↥A ℭ a₀, sR)
  let f0 : lldwSpace D ℭ := lldwEmb D ℭ a₀
  have hle_C : lldwCompatibleMetric D hm fR f0 ≤ C := hC fR trivial f0 trivial
  have hdist_eq : lldwCompatibleMetric D hm fR f0 = dist sR 0 := by
    dsimp only [fR, f0]
    rw [lldwCompatibleMetric_def, lldwEmb_def,
      dyadicSeqCompatibleMetric_emb (dwCompatibleMetric_mem D hm),
      dwCompatibleMetric_apply, ell1Emb_apply, wasserstein1Dist_self, zero_add]
  have hcoord : |sR ⟨0, O₀⟩ - (0 : wdSupSpace D) ⟨0, O₀⟩| ≤ dist sR 0 :=
    FinSuppLInf.abs_sub_le_dist sR 0 ⟨0, O₀⟩
  have hsR_eval : sR ⟨0, O₀⟩ = R := by
    change Finsupp.single (⟨0, O₀⟩ : Σ s : ℕ, (D s).cover) R ⟨0, O₀⟩ = R
    exact Finsupp.single_eq_same
  rw [hsR_eval, FinSuppLInf.zero_apply, sub_zero, abs_of_pos hR_pos, ← hdist_eq] at hcoord
  linarith

/-- Non-vacuity witness for `not_isBounded_univ_lldwCompatibleMetric_unitInterval`: on
`X = Set.Icc (0 : ℝ) 1` and `A = {0}`, `w = CompatibleMetric.ofSelf X` is bounded on `Set.univ`,
a family of strong Whitney–Dugundji collections `D` exists, and `lldwCompatibleMetric D hm` is
unbounded on `Set.univ`. -/
theorem exists_unitInterval_wdCollection_not_isBounded_univ :
    let X := Set.Icc (0 : ℝ) 1
    let w := CompatibleMetric.ofSelf X
    let A : Set X := {(⟨0, le_rfl, zero_le_one⟩ : X)}
    let m := w.restrict A
    w.IsBounded Set.univ ∧
      ∃ D : ∀ s : ℕ, WDCollection X A s w,
        (∀ s, (D s).IsStrong) ∧
        ¬ (lldwCompatibleMetric D (CompatibleMetric.FiniteDistClass.self_mem_mk m)).IsBounded
            Set.univ := by
  intro X w A m
  refine ⟨?_, ?_⟩
  · rw [w.isBounded_iff]
    refine ⟨1, fun x _ y _ ↦ ?_⟩
    rw [CompatibleMetric.ofSelf_apply, Subtype.dist_eq, Real.dist_eq, abs_le]
    exact ⟨by linarith [x.2.1, y.2.2], by linarith [x.2.2, y.2.1]⟩
  · have hA_closed : IsClosed A := isClosed_singleton
    have hA_ne : A.Nonempty := ⟨⟨0, le_rfl, zero_le_one⟩, rfl⟩
    choose D hD using fun s : ℕ ↦ exists_strong_wdCollection hA_closed hA_ne w s
    exact ⟨D, hD, not_isBounded_univ_lldwCompatibleMetric_unitInterval D⟩

end JMapAndBoundedness

end Papers.arxiv_2407_03030
