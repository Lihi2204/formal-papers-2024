module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harald Hanche-Olsen, Helge Holden, "The
   Aubin-Lions-Dubinskii theorems on compactness in Bochner spaces", arXiv:2402.07308,
   https://arxiv.org/abs/2402.07308. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Harald Hanche-Olsen and Helge Holden,
"The Aubin-Lions-Dubinskii theorems on compactness in Bochner spaces", arXiv:2402.07308 (v2),
https://arxiv.org/abs/2402.07308 (published in Pure and Applied Functional Analysis, Vol. 9,
No. 5, pp. 1133-1144, 2024). Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import PaperLib.Analysis.BochnerCompactness.ConeCompactness

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.MeasureTheory.Constructions.EuclideanSpace

/-!
# Compactness for Bochner Spaces Based on Euclidean Spaces

This module formalizes Section 2 of Harald Hanche-Olsen and Helge Holden,
*"The Aubin–Lions–Dubinskiĭ theorems on compactness in Bochner spaces"* (`arXiv:2402.07308v2`).

Starting from the Pettis measurability characterization on arbitrary measure spaces (and its
equivalence with almost everywhere limits of finite-measure simple functions on `σ`-finite measure
spaces), we specialize Bochner `Lᵖ` compactness to Euclidean spaces `ℝᵈ` modeled as
`EuclideanSpace ℝ (Fin d)` equipped with Lebesgue `volume` measure (`1 ≤ p < ∞`):

1. **Kolmogorov–Riesz–Aubin–Simon compactness**: Euclidean characterizations of
   `Lᵖ`-equivanishing, `Lᵖ`-equicontinuous, and mean-totally-bounded subsets of `Lᵖ(ℝᵈ; B)`,
   the metric resolution criterion for total boundedness, and the equivalence of total boundedness
   in `Lᵖ(ℝᵈ; B)` with those three properties.
2. **Compactly gauged cones and uniform `Lᵖ`-integrability**: positive-radius sublevel scaling,
   unit-constant gauge rescaling, the upper-half-plane example in `ℂ` showing that Bochner
   measurability does not imply measurability of the composed gauge, uniform `Lᵖ`-integrability
   lemmas, and compactness of bounded cone-valued families in `Lᵖ(ℝᵈ; B)`.
3. **Nonlinear Ehrling / Chen–Jüngel–Liu compactness**: the nonlinear interpolation inequality
   for Banach subspaces of a common real vector space satisfying the sequential zero-limit
   disjointness condition, the resulting compactness theorem in `Lᵖ(ℝᵈ; B)`, and a concrete
   infinite-dimensional Sobolev witness on `W^{1,2}_0(0, 1) ↪ L²(0, 1) ↪ L¹(0, 1)`.

## Main declarations

* `Papers.arxiv_2402_07308.aestronglyMeasurable_iff_weaklyMeasurable_and_separableRange`,
  `Papers.arxiv_2402_07308.aefinStronglyMeasurable_iff_weaklyMeasurable_and_separableRange`:
  Pettis measurability theorem characterizing Bochner measurability via weak measurability and
  essentially separable range.
* `Papers.arxiv_2402_07308.isLpEquivanishing_euclidean_iff`,
  `Papers.arxiv_2402_07308.TotallyBounded.isLpEquivanishing_euclidean`,
  `Papers.arxiv_2402_07308.isLpEquicontinuous_euclidean_iff`,
  `Papers.arxiv_2402_07308.TotallyBounded.isLpEquicontinuous_euclidean`,
  `Papers.arxiv_2402_07308.isTotallyBoundedInMean_euclidean_iff`,
  `Papers.arxiv_2402_07308.TotallyBounded.isTotallyBoundedInMean_euclidean`: Euclidean
  characterizations and necessity of the three `Lᵖ(ℝᵈ; B)` precompactness conditions.
* `Papers.arxiv_2402_07308.totallyBounded_metric_of_approx`: metric resolution criterion for
  total boundedness of a metric space.
* `Papers.arxiv_2402_07308.totallyBounded_bochner_euclidean_iff`: Kolmogorov–Riesz–Aubin–Simon
  compactness characterization in `Lᵖ(ℝᵈ; B)` (`1 ≤ p < ∞`).
* `Papers.arxiv_2402_07308.GaugedCone.isCompact_closure_sublevel_iff_of_pos`,
  `Papers.arxiv_2402_07308.GaugedCone.IsCompactlyGauged.exists_unitRescaledCone`,
  `Papers.arxiv_2402_07308.exists_upperHalfPlane_nonMeasurable_gauge`: positive-radius
  compact-gauge characterization, unit-constant gauge normalization, and the upper-half-plane
  non-measurable gauge counterexample in `ℂ`.
* `Papers.arxiv_2402_07308.TotallyBounded.isUniformlyLpIntegrable_bochner`,
  `Papers.arxiv_2402_07308.isUniformlyLpIntegrable_euclidean_of_isBounded`,
  `Papers.arxiv_2402_07308.exists_setIntegral_norm_rpow_lt_euclidean_of_isUniformlyLpIntegrable`:
  uniform `Lᵖ`-integrability lemmas on Bochner and Euclidean `Lᵖ` spaces.
* `Papers.arxiv_2402_07308.totallyBounded_euclidean_of_compactlyGaugedCone`: compactness in
  `Lᵖ(ℝᵈ; B)` for bounded families in a compactly gauged cone.
* `Papers.arxiv_2402_07308.exists_norm_sub_le_of_no_zero_limit`,
  `Papers.arxiv_2402_07308.exists_norm_sub_le_of_cone_in_inter`: Chen–Jüngel–Liu nonlinear
  interpolation inequality for Banach subspaces of a common real vector space.
* `Papers.arxiv_2402_07308.totallyBounded_euclidean_cjl`: Chen–Jüngel–Liu compactness theorem
  in `Lᵖ(ℝᵈ; B)` under `Lᵖ(ℝᵈ; Y)`-equicontinuity.
* `Papers.arxiv_2402_07308.exists_nontrivial_euclidean_cjl_witness`: concrete
  infinite-dimensional Sobolev cone witness jointly inhabiting all hypotheses of
  `totallyBounded_euclidean_cjl`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.07308v2`), Section 2:
* Section 2 overview (lines 297–335) —
  `aestronglyMeasurable_iff_weaklyMeasurable_and_separableRange`,
  `aefinStronglyMeasurable_iff_weaklyMeasurable_and_separableRange` (together with Mathlib's
  `Lp.completeSpace`, `Lp.simpleFunc.dense`, and `norm_integral_le_integral_norm`).
* Definition 2.1 (`main.tex:365–373`) — `isLpEquivanishing_euclidean_iff`,
  `TotallyBounded.isLpEquivanishing_euclidean`.
* Definition 2.2 (`main.tex:375–381`) — `isLpEquicontinuous_euclidean_iff`,
  `TotallyBounded.isLpEquicontinuous_euclidean`.
* Definition 2.3 (`main.tex:388–393`) — `isTotallyBoundedInMean_euclidean_iff`,
  `TotallyBounded.isTotallyBoundedInMean_euclidean`.
* Theorem 2.4 (`main.tex:408–414`) — `totallyBounded_bochner_euclidean_iff`.
* Lemma 2.5 (`main.tex:421–429`) — `totallyBounded_metric_of_approx`.
* Definitions 2.6 & lines 530–548 — `GaugedCone.isCompact_closure_sublevel_iff_of_pos`,
  `GaugedCone.IsCompactlyGauged.exists_unitRescaledCone`,
  `exists_upperHalfPlane_nonMeasurable_gauge`.
* Theorem 2.7 (`main.tex:551–558`) — `totallyBounded_euclidean_of_compactlyGaugedCone`.
* Definition 2.8 (`main.tex:562–568`), Lemma 2.11 (`main.tex:599–604`) —
  `TotallyBounded.isUniformlyLpIntegrable_bochner`,
  `isUniformlyLpIntegrable_euclidean_of_isBounded`,
  `exists_setIntegral_norm_rpow_lt_euclidean_of_isUniformlyLpIntegrable`.
* Lemma 2.12 (`main.tex:682–695`) — `exists_norm_sub_le_of_no_zero_limit`,
  `exists_norm_sub_le_of_cone_in_inter`.
* Theorem 2.13 (`main.tex:729–741`) — `totallyBounded_euclidean_cjl`,
  `exists_nontrivial_euclidean_cjl_witness`.

## Formalization Notes

None. (In Lemma 2.12, evaluating `⦀u - v⦀_Y` uses the standing context
`X ⊂ B ∩ Y` noted at line 667; we provide both the assumption-free relation form
`exists_norm_sub_le_of_no_zero_limit` valid for arbitrary `X ⊂ B` whenever `u - v ∈ B ∩ Y`, and the
cone-in-intersection form `exists_norm_sub_le_of_cone_in_inter`.)
-/

public section

noncomputable section

namespace Papers.arxiv_2402_07308

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal Pointwise

/-! ### 1. Pettis Measurability Theorem -/

section Pettis

variable {Ω B : Type*} [MeasurableSpace Ω] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {μ : Measure Ω}

/-- **Pettis measurability theorem.** A function `f : Ω → B` into a real normed space `B` is
almost everywhere strongly measurable with respect to `μ` if and only if `ω ↦ φ (f ω)` is almost
everywhere measurable for every bounded linear functional `φ : StrongDual ℝ B` and `f` takes
values `μ`-almost everywhere in a separable subset of `B`. -/
theorem aestronglyMeasurable_iff_weaklyMeasurable_and_separableRange {f : Ω → B} :
    AEStronglyMeasurable f μ ↔
      (∀ φ : StrongDual ℝ B, AEMeasurable (fun ω ↦ φ (f ω)) μ) ∧
        ∃ s : Set B, IsSeparable s ∧ ∀ᵐ ω ∂μ, f ω ∈ s := by
  borelize B
  refine ⟨fun hf ↦ ⟨fun φ ↦ (φ.continuous.comp_aestronglyMeasurable hf).aemeasurable,
    hf.isSeparable_ae_range⟩, ?_⟩
  rintro ⟨hweak, s, hs_sep, hfs⟩
  rw [aestronglyMeasurable_iff_aemeasurable_separable]
  refine ⟨?_, s, hs_sep, hfs⟩
  have hs0 : IsSeparable (s ∪ {(0 : B)}) := hs_sep.union (finite_singleton 0).isSeparable
  obtain ⟨d, -, hd_count, hds⟩ :=
    ((hs0.prod hs0).image (continuous_fst.sub continuous_snd)).exists_countable_dense_subset
  obtain ⟨v, hv⟩ := (hd_count.insert 0).exists_eq_range (insert_nonempty 0 d)
  choose ψ hψ_norm hψ_apply using fun n ↦ exists_dual_vector'' ℝ (v n)
  have hnorm_sup : ∀ x ∈ s ∪ {(0 : B)}, ∀ y ∈ s ∪ {(0 : B)},
      ‖x - y‖ = ⨆ n : ℕ, ‖ψ n (x - y)‖ := by
    intro x hx y hy
    set z : B := x - y
    have hle_all : ∀ n : ℕ, ‖ψ n z‖ ≤ ‖z‖ := fun n ↦
      ((ψ n).le_opNorm z).trans
        (by linarith [mul_le_mul_of_nonneg_right (hψ_norm n) (norm_nonneg z)])
    have hbdd : BddAbove (Set.range fun n : ℕ ↦ ‖ψ n z‖) :=
      ⟨‖z‖, by rintro _ ⟨n, rfl⟩; exact hle_all n⟩
    refine le_antisymm ?_ (ciSup_le hle_all)
    by_contra hlt
    push Not at hlt
    set ε : ℝ := (‖z‖ - ⨆ n : ℕ, ‖ψ n z‖) / 3
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hz_cl : z ∈ closure (Set.range v) :=
      closure_mono (hv ▸ subset_insert 0 d) (hds ⟨(x, y), ⟨hx, hy⟩, rfl⟩)
    obtain ⟨n, hn⟩ := Metric.mem_closure_range_iff.mp hz_cl ε hε
    rw [dist_eq_norm] at hn
    have hvn : ‖v n‖ - ε ≤ ‖ψ n z‖ := by
      have htri : ‖v n‖ ≤ ‖ψ n z‖ + ‖ψ n (v n - z)‖ := by
        calc ‖v n‖ = ‖ψ n (v n)‖ := by
              rw [hψ_apply n]
              exact (Real.norm_of_nonneg (norm_nonneg (v n))).symm
          _ = ‖ψ n z + ψ n (v n - z)‖ := by rw [← map_add, add_sub_cancel]
          _ ≤ ‖ψ n z‖ + ‖ψ n (v n - z)‖ := norm_add_le _ _
      have hdiff : ‖ψ n (v n - z)‖ ≤ ε := by
        calc ‖ψ n (v n - z)‖ ≤ ‖ψ n‖ * ‖v n - z‖ := (ψ n).le_opNorm _
          _ ≤ 1 * ‖z - v n‖ := by
              rw [norm_sub_rev]
              exact mul_le_mul_of_nonneg_right (hψ_norm n) (norm_nonneg _)
          _ ≤ ε := by linarith
      linarith
    have hz_le : ‖z‖ ≤ ‖v n‖ + ε := by linarith [norm_le_insert' z (v n), hn.le]
    have hle_sup : ‖ψ n z‖ ≤ ⨆ k : ℕ, ‖ψ k z‖ := le_ciSup hbdd n
    dsimp only [ε] at hvn hz_le
    linarith
  let g : ℕ → Ω → ℝ := fun n ↦ (hweak (ψ n)).mk (fun ω ↦ ψ n (f ω))
  have hg_meas : ∀ n, Measurable (g n) := fun n ↦ (hweak (ψ n)).measurable_mk
  have hg_ae : ∀ᵐ ω ∂μ, ∀ n, ψ n (f ω) = g n ω := ae_all_iff.mpr fun n ↦ (hweak (ψ n)).ae_eq_mk
  have hae_good : ∀ᵐ ω ∂μ, f ω ∈ s ∪ {(0 : B)} ∧ ∀ n, ψ n (f ω) = g n ω :=
    (hfs.mono fun _ hω ↦ subset_union_left hω).and hg_ae
  let S₀ : Set Ω := toMeasurable μ {ω : Ω | ¬ (f ω ∈ s ∪ {(0 : B)} ∧ ∀ n, ψ n (f ω) = g n ω)}
  have hS₀_meas : MeasurableSet S₀ := measurableSet_toMeasurable μ _
  have hS₀_null : μ S₀ = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp hae_good
  classical
  let f₁ : Ω → B := S₀ᶜ.indicator f
  have hf_ae_f₁ : f =ᵐ[μ] f₁ := by
    filter_upwards [compl_mem_ae_iff.mpr hS₀_null] with ω hω
    dsimp only [f₁]
    rw [Set.indicator_of_mem hω]
  have hf₁_mem : ∀ ω, f₁ ω ∈ s ∪ {(0 : B)} := fun ω ↦ by
    dsimp only [f₁]
    by_cases hω : ω ∈ S₀ᶜ
    · rw [Set.indicator_of_mem hω]
      exact (not_not.mp fun hn ↦ hω (subset_toMeasurable μ _ hn)).1
    · rw [Set.indicator_of_notMem hω]
      exact Or.inr rfl
  have hψ_f₁_meas : ∀ n, Measurable (fun ω ↦ ψ n (f₁ ω)) := fun n ↦ by
    have heq : (fun ω ↦ ψ n (f₁ ω)) = S₀ᶜ.indicator (g n) := by
      ext ω
      dsimp only [f₁]
      by_cases hω : ω ∈ S₀ᶜ
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
        exact (not_not.mp fun hn ↦ hω (subset_toMeasurable μ _ hn)).2 n
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, map_zero]
    rw [heq]
    exact (hg_meas n).indicator hS₀_meas.compl
  let fSub : Ω → ↑(s ∪ {(0 : B)}) := fun ω ↦ ⟨f₁ ω, hf₁_mem ω⟩
  have hdist_meas : ∀ y : ↑(s ∪ {(0 : B)}), Measurable (fun ω ↦ dist (fSub ω) y) := fun y ↦ by
    have heq : (fun ω ↦ dist (fSub ω) y) = fun ω ↦ ⨆ n : ℕ, ‖ψ n (f₁ ω) - ψ n y.1‖ := by
      ext ω
      change dist (f₁ ω) y.1 = _
      rw [dist_eq_norm, hnorm_sup (f₁ ω) (hf₁_mem ω) y.1 y.2]
      simp only [map_sub]
    rw [heq]
    exact Measurable.iSup fun n ↦ ((hψ_f₁_meas n).sub measurable_const).norm
  have : SeparableSpace ↑(s ∪ {(0 : B)}) := hs0.separableSpace
  have : SecondCountableTopology ↑(s ∪ {(0 : B)}) := hs0.secondCountableTopology
  have hfSub_meas : Measurable fSub := by
    refine measurable_of_isOpen fun U hU ↦ ?_
    choose r hr hsub using fun a : U ↦ Metric.isOpen_iff.mp hU a.1 a.2
    have hunion : (⋃ a : U, Metric.ball (a : ↑(s ∪ {(0 : B)})) (r a)) = U :=
      Subset.antisymm (iUnion_subset hsub) fun a ha ↦
        mem_iUnion.mpr ⟨⟨a, ha⟩, Metric.mem_ball_self (hr ⟨a, ha⟩)⟩
    obtain ⟨t, htc, ht⟩ := eq_open_union_countable
      (fun a : U ↦ Metric.ball (a : ↑(s ∪ {(0 : B)})) (r a)) fun _ ↦ Metric.isOpen_ball
    rw [← hunion, ← ht, preimage_iUnion₂]
    refine MeasurableSet.biUnion htc fun a _ ↦ ?_
    have hball : fSub ⁻¹' Metric.ball (a : ↑(s ∪ {(0 : B)})) (r a) =
        {ω : Ω | dist (fSub ω) (a : ↑(s ∪ {(0 : B)})) < r a} := rfl
    rw [hball]
    exact measurableSet_lt (hdist_meas a) measurable_const
  exact ⟨f₁, continuous_subtype_val.measurable.comp hfSub_meas, hf_ae_f₁⟩

/-- **Pettis measurability theorem on `σ`-finite measure spaces.** When `(Ω, μ)` is `σ`-finite,
a function `f : Ω → B` is the `μ`-almost everywhere limit of simple functions supported on sets of
finite measure (`AEFinStronglyMeasurable f μ`) if and only if `f` is weakly measurable and almost
everywhere separably-valued. -/
theorem aefinStronglyMeasurable_iff_weaklyMeasurable_and_separableRange [SigmaFinite μ]
    {f : Ω → B} :
    AEFinStronglyMeasurable f μ ↔
      (∀ φ : StrongDual ℝ B, AEMeasurable (fun ω ↦ φ (f ω)) μ) ∧
        ∃ s : Set B, IsSeparable s ∧ ∀ᵐ ω ∂μ, f ω ∈ s := by
  rw [← aestronglyMeasurable_iff_weaklyMeasurable_and_separableRange]
  exact ⟨fun ⟨g, hg, hfg⟩ ↦ ⟨g, hg.stronglyMeasurable, hfg⟩,
    fun ⟨g, hg, hfg⟩ ↦ ⟨g, hg.finStronglyMeasurable μ, hfg⟩⟩

end Pettis

/-! ### 2. Kolmogorov–Riesz–Aubin–Simon Compactness on Euclidean Spaces -/

section EuclideanKRAS

/-- **Metric approximation criterion for total boundedness.** A metric space `X` is totally bounded
if for every `ε > 0` there exist `δ > 0`, a metric space `W` (in the same universe), and a map
`Φ : X → W` whose range is totally bounded such that `dist (Φ x) (Φ y) < δ` implies
`dist x y < ε`. -/
theorem totallyBounded_metric_of_approx.{u} {X : Type u} [MetricSpace X]
    (h : ∀ ε > 0, ∃ (δ : ℝ) (W : Type u) (_ : MetricSpace W) (Φ : X → W),
      0 < δ ∧ TotallyBounded (Set.range Φ) ∧
        ∀ x y : X, dist (Φ x) (Φ y) < δ → dist x y < ε) :
    TotallyBounded (Set.univ : Set X) :=
  Metric.totallyBounded_univ_of_approx fun ε hε ↦
    let ⟨δ, W, hW, Φ, hδ, htb, hres⟩ := h ε hε
    ⟨W, hW.toPseudoMetricSpace, Φ, δ, hδ, htb, hres⟩

/-- **Euclidean `Lᵖ`-equivanishing characterization.** On
`Lᵖ(ℝᵈ; B) = Lp B p (volume : Measure (EuclideanSpace ℝ (Fin d)))`, `IsLpEquivanishing F` says
that `∫_{‖x‖ > r} ‖f x‖^p dx → 0` as `r → ∞` uniformly over `f ∈ F`. -/
theorem isLpEquivanishing_euclidean_iff {B : Type*} [NormedAddCommGroup B] {d : ℕ} {p : ℝ≥0∞}
    (F : Set (Lp B p (volume : Measure (EuclideanSpace ℝ (Fin d))))) :
    IsLpEquivanishing F ↔
      ∀ ε > 0, ∃ R : ℝ, ∀ r ≥ R, ∀ f ∈ F,
        ∫ x in {x : EuclideanSpace ℝ (Fin d) | r < ‖x‖}, ‖f x‖ ^ p.toReal ∂volume < ε :=
  isLpEquivanishing_def F

/-- Every totally bounded subset of `Lᵖ(ℝᵈ; B)` (`1 ≤ p < ∞`) is `Lᵖ`-equivanishing. -/
theorem TotallyBounded.isLpEquivanishing_euclidean {B : Type*} [NormedAddCommGroup B]
    {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {F : Set (Lp B p (volume : Measure (EuclideanSpace ℝ (Fin d))))} (hF : TotallyBounded F) :
    IsLpEquivanishing F :=
  hF.isLpEquivanishing hp

/-- **Euclidean `Lᵖ`-equicontinuity characterization.** On `Lᵖ(ℝᵈ; B)` with `1 ≤ p < ∞`,
`IsLpEquicontinuous F` is equivalent to `∫_{ℝᵈ} ‖f (x + h) - f x‖^p dx → 0` as `‖h‖ → 0` uniformly
over `f ∈ F`. -/
theorem isLpEquicontinuous_euclidean_iff {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (F : Set (Lp B p (volume : Measure (EuclideanSpace ℝ (Fin d))))) :
    IsLpEquicontinuous F ↔
      ∀ ε > 0, ∃ δ > 0, ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < δ → ∀ f ∈ F,
        ∫ x, ‖f (x + h) - f x‖ ^ p.toReal ∂volume < ε :=
  isLpEquicontinuous_iff_integral hp F

/-- Every totally bounded subset of `Lᵖ(ℝᵈ; B)` (`1 ≤ p < ∞`) is `Lᵖ`-equicontinuous. -/
theorem TotallyBounded.isLpEquicontinuous_euclidean {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {F : Set (Lp B p (volume : Measure (EuclideanSpace ℝ (Fin d))))} (hF : TotallyBounded F) :
    IsLpEquicontinuous F :=
  hF.isLpEquicontinuous hp

/-- **Euclidean total boundedness in the mean.** On `Lᵖ(ℝᵈ; B)`, `IsTotallyBoundedInMean F` says
that for every bounded measurable subset `E ⊆ ℝᵈ`, the set of Bochner integrals
`{∫_E f(x) dx | f ∈ F}` is totally bounded in `B`. -/
theorem isTotallyBoundedInMean_euclidean_iff {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {d : ℕ} {p : ℝ≥0∞}
    (F : Set (Lp B p (volume : Measure (EuclideanSpace ℝ (Fin d))))) :
    IsTotallyBoundedInMean F ↔
      ∀ E : Set (EuclideanSpace ℝ (Fin d)), Bornology.IsBounded E → MeasurableSet E →
        TotallyBounded ((fun f : Lp B p volume ↦ ∫ x in E, f x ∂volume) '' F) :=
  isTotallyBoundedInMean_def F

/-- Every totally bounded subset of `Lᵖ(ℝᵈ; B)` (`1 ≤ p`) is totally bounded in the mean. -/
theorem TotallyBounded.isTotallyBoundedInMean_euclidean {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {F : Set (Lp B p (volume : Measure (EuclideanSpace ℝ (Fin d))))} (hF : TotallyBounded F) :
    IsTotallyBoundedInMean F :=
  hF.isTotallyBoundedInMean

/-- **Kolmogorov–Riesz–Aubin–Simon compactness theorem on `Lᵖ(ℝᵈ; B)`.** For a Banach space `B`,
dimension `d : ℕ`, and `1 ≤ p < ∞`, a subset `F ⊆ Lᵖ(ℝᵈ; B)` is totally bounded if and only if it
is `Lᵖ`-equivanishing, `Lᵖ`-equicontinuous, and totally bounded in the mean. -/
theorem totallyBounded_bochner_euclidean_iff {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (F : Set (Lp B p (volume : Measure (EuclideanSpace ℝ (Fin d))))) :
    TotallyBounded F ↔
      IsLpEquivanishing F ∧ IsLpEquicontinuous F ∧ IsTotallyBoundedInMean F :=
  totallyBounded_Lp_iff hp F

end EuclideanKRAS

/-! ### 3. Compactly Gauged Cones, Non-Measurable Gauge Example, and Uniform `Lᵖ`-Integrability -/

section ConesAndUniformIntegrability

/-- For any positive radius `r > 0`, the `r`-sublevel set of a gauged cone `X` in a normed space
`B` is precompact (`IsCompact (closure (X.sublevel r))`) if and only if `X` is compactly gauged. -/
theorem GaugedCone.isCompact_closure_sublevel_iff_of_pos {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] (X : GaugedCone B) {r : ℝ} (hr : 0 < r) :
    IsCompact (closure (X.sublevel r)) ↔ X.IsCompactlyGauged := by
  refine ⟨fun hcomp ↦ ?_, fun hX ↦ hX.isCompact_closure_sublevel r⟩
  rw [GaugedCone.isCompactlyGauged_def]
  have h1 : X.sublevel 1 = r⁻¹ • X.sublevel r := by
    rw [X.sublevel_eq_smul_one hr, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  rw [h1]
  exact (hcomp.smul r⁻¹).closure_of_subset (Set.smul_set_mono subset_closure)

/-- **Unit-constant gauge normalization.** Given any compactly gauged cone `X` in a normed space
`B`, rescaling `X.gauge` by a positive constant `a ≥ 1` produces a compactly gauged cone `X'` with
the exact same carrier (`X'.carrier = X.carrier`), positively rescaled gauge
`∀ x, X'.gauge x = a * X.gauge x`, and unit norm domination `∀ x ∈ X', ‖x‖ ≤ X'.gauge x`. -/
theorem GaugedCone.IsCompactlyGauged.exists_unitRescaledCone {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] {X : GaugedCone B} (hX : X.IsCompactlyGauged) :
    ∃ (a : ℝ) (X' : GaugedCone B), 1 ≤ a ∧ X'.carrier = X.carrier ∧
      (∀ x, X'.gauge x = a * X.gauge x) ∧ X'.IsCompactlyGauged ∧
      ∀ x ∈ X', ‖x‖ ≤ X'.gauge x := by
  obtain ⟨C, _, hC⟩ := hX.exists_norm_le_mul_gauge
  set a : ℝ := max C 1
  have ha1 : 1 ≤ a := le_max_right C 1
  have ha_pos : 0 < a := zero_lt_one.trans_le ha1
  let X' : GaugedCone B :=
    { carrier := X.carrier
      zero_mem' := X.zero_mem
      smul_mem' := fun {_} hc {_} hx ↦ X.smul_mem hc hx
      gauge := fun x ↦ a * X.gauge x
      gauge_nonneg' := fun x ↦ mul_nonneg ha_pos.le (X.gauge_nonneg x)
      gauge_smul' := fun {_} hc {_} hx ↦ by rw [X.gauge_smul hc hx, mul_left_comm]
      gauge_pos_of_ne_zero' := fun {_} hx hx0 ↦ mul_pos ha_pos (X.gauge_pos_of_ne_zero hx hx0)
      gauge_of_notMem' := fun {_} hx ↦ by rw [X.gauge_of_notMem hx, mul_zero] }
  have hX'_comp : X'.IsCompactlyGauged := by
    rw [GaugedCone.isCompactlyGauged_def]
    refine (hX.isCompact_closure_sublevel 1).closure_of_subset ?_
    rintro x ⟨hx, hgx⟩
    refine subset_closure ⟨hx, ?_⟩
    have h1 : 1 * X.gauge x ≤ a * X.gauge x :=
      mul_le_mul_of_nonneg_right ha1 (X.gauge_nonneg x)
    linarith [show a * X.gauge x ≤ 1 from hgx]
  refine ⟨a, X', ha1, rfl, fun _ ↦ rfl, hX'_comp, fun x hx ↦ ?_⟩
  calc ‖x‖ ≤ C * X.gauge x := hC x hx
    _ ≤ a * X.gauge x := mul_le_mul_of_nonneg_right (le_max_left C 1) (X.gauge_nonneg x)

/-- **Upper-half-plane non-measurable gauge example.** Taking `B = ℂ` as a real Banach space and
the upper-half-plane cone `{z : ℂ | z = 0 ∨ 0 < z.im}`, there exist a function `ψ : ℝ → ℝ` mapping
`(0, π)` into `(0, 1)` and a compactly gauged cone `X : GaugedCone ℂ` with carrier
`{z : ℂ | z = 0 ∨ 0 < z.im}` and polar gauge `X.gauge (t • exp (θ * I)) = t * ψ θ` (`t ≥ 0`,
`θ ∈ (0, π)`) such that `f(θ) = exp (θ * I)` is Bochner measurable (`AEFinStronglyMeasurable`) on
`(0, π)` while `θ ↦ X.gauge (f θ)` is not almost everywhere measurable on `(0, π)`. -/
theorem exists_upperHalfPlane_nonMeasurable_gauge :
    ∃ (ψ : ℝ → ℝ) (X : GaugedCone ℂ),
      (∀ θ ∈ Set.Ioo 0 Real.pi, ψ θ ∈ Set.Ioo (0 : ℝ) 1) ∧
      X.carrier = {z : ℂ | z = 0 ∨ 0 < z.im} ∧
      X.IsCompactlyGauged ∧
      (∀ t : ℝ, 0 ≤ t → ∀ θ ∈ Set.Ioo 0 Real.pi,
        X.gauge (t • Complex.exp ((θ : ℂ) * Complex.I)) = t * ψ θ) ∧
      AEFinStronglyMeasurable (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I))
        (volume.restrict (Set.Ioo 0 Real.pi)) ∧
      ¬ AEMeasurable (fun θ : ℝ ↦ X.gauge (Complex.exp ((θ : ℂ) * Complex.I)))
        (volume.restrict (Set.Ioo 0 Real.pi)) := by
  classical
  obtain ⟨X₀, f₀, _, _, _, hf₀_not_aem⟩ :=
    GaugedCone.exists_compactlyGaugedCone_nonMeasurable_gauge
  have hex_V : ∃ V : Set ℝ, V ⊆ Set.Ioo 0 Real.pi ∧
      ¬ NullMeasurableSet V (volume.restrict (Set.Ioo 0 Real.pi)) := by
    by_contra hall
    push Not at hall
    apply hf₀_not_aem
    have hnm : NullMeasurable (fun θ ↦ X₀.gauge (f₀ θ)) (volume.restrict (Set.Ioo 0 Real.pi)) := by
      have hgen := nullMeasurable_generateFrom (f := fun θ ↦ X₀.gauge (f₀ θ))
        (μ := volume.restrict (Set.Ioo 0 Real.pi)) (s := {U : Set ℝ | IsOpen U}) fun U hU ↦ by
        choose r hr hsub using fun a : U ↦ Metric.isOpen_iff.mp hU a.1 a.2
        have hunion : (⋃ a : U, Metric.ball (a : ℝ) (r a)) = U :=
          Subset.antisymm (iUnion_subset hsub) fun a ha ↦
            mem_iUnion.mpr ⟨⟨a, ha⟩, Metric.mem_ball_self (hr ⟨a, ha⟩)⟩
        obtain ⟨t, htc, ht⟩ := eq_open_union_countable
          (fun a : U ↦ Metric.ball (a : ℝ) (r a)) fun _ ↦ Metric.isOpen_ball
        rw [← hunion, ← ht, preimage_iUnion₂]
        refine NullMeasurableSet.biUnion htc fun a _ ↦ ?_
        set J : Set ℝ := Metric.ball (a : ℝ) (r a)
        have hnm_inter : NullMeasurableSet
            ((fun θ ↦ X₀.gauge (f₀ θ)) ⁻¹' J ∩ Set.Ioo 0 Real.pi)
            (volume.restrict (Set.Ioo 0 Real.pi)) := hall _ inter_subset_right
        have hae_eq : ((fun θ ↦ X₀.gauge (f₀ θ)) ⁻¹' J ∩ Set.Ioo 0 Real.pi : Set ℝ) =ᵐ[
            volume.restrict (Set.Ioo 0 Real.pi)] (fun θ ↦ X₀.gauge (f₀ θ)) ⁻¹' J := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
          simp [hθ]
        exact hnm_inter.congr hae_eq
      rwa [show MeasurableSpace.generateFrom {U : Set ℝ | IsOpen U} = borel ℝ from rfl,
        ← BorelSpace.measurable_eq] at hgen
    exact hnm.aemeasurable_of_aerange (t := Set.univ) (ae_of_all _ fun _ ↦ trivial)
  obtain ⟨V, _, hV_not_nm⟩ := hex_V
  let ψ : ℝ → ℝ := fun θ ↦ if θ ∈ V then (3 / 4 : ℝ) else 1 / 2
  have hψ_Ioo : ∀ θ, ψ θ ∈ Set.Ioo (0 : ℝ) 1 := fun θ ↦ by
    dsimp only [ψ]
    split_ifs <;> norm_num
  have hψ_lo : ∀ θ, (1 / 2 : ℝ) ≤ ψ θ := fun θ ↦ by
    dsimp only [ψ]
    split_ifs <;> norm_num
  let X : GaugedCone ℂ :=
    { carrier := {z : ℂ | z = 0 ∨ 0 < z.im}
      zero_mem' := Or.inl rfl
      smul_mem' := by
        rintro a ha z (rfl | hz)
        · exact Or.inl (smul_zero a)
        · rcases eq_or_lt_of_le ha with rfl | ha_pos
          · exact Or.inl (zero_smul ℝ z)
          · exact Or.inr (by simp [Complex.real_smul, mul_pos ha_pos hz])
      gauge := fun z ↦ if z = 0 ∨ 0 < z.im then ‖z‖ * ψ (Complex.arg z) else 0
      gauge_nonneg' := fun z ↦ by
        split_ifs
        · exact mul_nonneg (norm_nonneg z) (hψ_Ioo _).1.le
        · exact le_rfl
      gauge_smul' := by
        rintro a ha z hz
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · simp
        · rcases hz with rfl | hz_im
          · simp
          · have hmem1 : z = 0 ∨ 0 < z.im := Or.inr hz_im
            have hmem2 : a • z = 0 ∨ 0 < (a • z).im :=
              Or.inr (by simp [Complex.real_smul, mul_pos ha_pos hz_im])
            have harg : Complex.arg (a • z) = Complex.arg z := by
              rw [Complex.real_smul]
              exact Complex.arg_real_mul z ha_pos
            simp only [hmem1, hmem2, ↓reduceIte, norm_smul, Real.norm_of_nonneg ha, harg,
              mul_assoc]
      gauge_pos_of_ne_zero' := by
        intro z hz hz0
        have hz' : z = 0 ∨ 0 < z.im := hz
        simp only [hz', ↓reduceIte]
        exact mul_pos (norm_pos_iff.mpr hz0) (hψ_Ioo _).1
      gauge_of_notMem' := by
        intro z hz
        have hz' : ¬ (z = 0 ∨ 0 < z.im) := hz
        simp only [hz', ↓reduceIte] }
  have hX_comp : X.IsCompactlyGauged := by
    rw [GaugedCone.isCompactlyGauged_def]
    refine (isCompact_closedBall (0 : ℂ) 2).closure_of_subset ?_
    rintro z ⟨hz, hgz⟩
    rw [mem_closedBall_zero_iff]
    have hz' : z = 0 ∨ 0 < z.im := hz
    have hgz' : ‖z‖ * ψ (Complex.arg z) ≤ 1 := by simpa only [X, hz', ↓reduceIte] using hgz
    linarith [mul_le_mul_of_nonneg_left (hψ_lo (Complex.arg z)) (norm_nonneg z)]
  have hexp_mem : ∀ θ ∈ Set.Ioo 0 Real.pi, Complex.exp ((θ : ℂ) * Complex.I) ∈ X := fun θ hθ ↦
    Or.inr (by
      rw [show (Complex.exp ((θ : ℂ) * Complex.I)).im = Real.sin θ by
        simp [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]]
      exact Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have hpolar : ∀ t : ℝ, 0 ≤ t → ∀ θ ∈ Set.Ioo 0 Real.pi,
      X.gauge (t • Complex.exp ((θ : ℂ) * Complex.I)) = t * ψ θ := by
    intro t ht θ hθ
    rw [X.gauge_smul ht (hexp_mem θ hθ)]
    have hmem : Complex.exp ((θ : ℂ) * Complex.I) = 0 ∨
        0 < (Complex.exp ((θ : ℂ) * Complex.I)).im := hexp_mem θ hθ
    have hnorm : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have harg : Complex.arg (Complex.exp ((θ : ℂ) * Complex.I)) = θ := by
      simpa only [Complex.exp_mul_I] using Complex.arg_cos_add_sin_mul_I
        ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩
    have hg1 : X.gauge (Complex.exp ((θ : ℂ) * Complex.I)) = ψ θ := by
      simp only [X, hmem, ↓reduceIte, hnorm, one_mul, harg]
    rw [hg1]
  have hf_cont : Continuous (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have hf_fin : AEFinStronglyMeasurable (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I))
      (volume.restrict (Set.Ioo 0 Real.pi)) :=
    (hf_cont.stronglyMeasurable.finStronglyMeasurable _).aefinStronglyMeasurable
  refine ⟨ψ, X, fun θ _ ↦ hψ_Ioo θ, rfl, hX_comp, hpolar, hf_fin, fun hmeas ↦ hV_not_nm ?_⟩
  have hpre : NullMeasurableSet
      ((fun θ : ℝ ↦ X.gauge (Complex.exp ((θ : ℂ) * Complex.I))) ⁻¹' {(3 / 4 : ℝ)})
      (volume.restrict (Set.Ioo 0 Real.pi)) :=
    hmeas.nullMeasurable (measurableSet_singleton (3 / 4 : ℝ))
  have hae : ((fun θ : ℝ ↦ X.gauge (Complex.exp ((θ : ℂ) * Complex.I))) ⁻¹' {(3 / 4 : ℝ)}) =ᵐ[
      volume.restrict (Set.Ioo 0 Real.pi)] V := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have hg1 : X.gauge (Complex.exp ((θ : ℂ) * Complex.I)) = ψ θ := by
      simpa only [one_smul, one_mul] using hpolar 1 zero_le_one θ hθ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hg1, ψ]
    split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
    · exact ⟨fun heq ↦ absurd heq (by norm_num), fun h' ↦ absurd h' h⟩
  exact hpre.congr hae

/-- **Total boundedness implies uniform `Lᵖ`-integrability.** On any measure space `(Ω, μ)` and
`1 ≤ p < ∞`, every totally bounded subset `F ⊆ Lp B p μ` satisfies `IsUniformlyLpIntegrable F`,
i.e., for each `ε > 0` there exists `r : ℝ` with `∫_{‖f ω‖ > r} ‖f ω‖^p dμ < ε` for all `f ∈ F`. -/
theorem TotallyBounded.isUniformlyLpIntegrable_bochner {Ω B : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup B] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {F : Set (Lp B p μ)} (hF : TotallyBounded F) :
    IsUniformlyLpIntegrable F :=
  hF.isUniformlyLpIntegrable hp

/-- **Uniform `Lᵖ`-integrability on `ℝᵈ` from boundedness, equivanishing, and equicontinuity.**
If `F ⊆ Lᵖ(ℝᵈ; B)` (`1 ≤ p < ∞`) is bounded, `Lᵖ`-equivanishing, and `Lᵖ`-equicontinuous, then
`F` is uniformly `Lᵖ`-integrable. -/
theorem isUniformlyLpIntegrable_euclidean_of_isBounded {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {F : Set (Lp B p (volume : Measure (EuclideanSpace ℝ (Fin d))))}
    (hbdd : Bornology.IsBounded F) (hev : IsLpEquivanishing F) (hec : IsLpEquicontinuous F) :
    IsUniformlyLpIntegrable F :=
  IsUniformlyLpIntegrable.of_isBounded_of_equivanishing_of_equicontinuous hp hbdd hev hec

/-- **Uniform small-measure control from uniform `Lᵖ`-integrability on `ℝᵈ`.** If `F ⊆ Lᵖ(ℝᵈ; B)`
(`1 ≤ p < ∞`) is uniformly `Lᵖ`-integrable, then for each `ε > 0` there exists `δ > 0` such that
`∫_D ‖f x‖^p dx < ε` for every measurable set `D ⊆ ℝᵈ` with `volume D < ENNReal.ofReal δ` and
every `f ∈ F`. -/
theorem exists_setIntegral_norm_rpow_lt_euclidean_of_isUniformlyLpIntegrable {B : Type*}
    [NormedAddCommGroup B] {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {F : Set (Lp B p (volume : Measure (EuclideanSpace ℝ (Fin d))))}
    (hF : IsUniformlyLpIntegrable F) :
    ∀ ε > 0, ∃ δ > 0, ∀ D : Set (EuclideanSpace ℝ (Fin d)),
      MeasurableSet D → volume D < ENNReal.ofReal δ →
        ∀ f ∈ F, ∫ x in D, ‖f x‖ ^ p.toReal ∂volume < ε :=
  hF.exists_setIntegral_norm_rpow_lt hp

/-- **Compactness in `Lᵖ(ℝᵈ; B)` for families bounded in a compactly gauged cone.** Let `X` be a
compactly gauged cone in a Banach space `B`, `d : ℕ`, and `1 ≤ p < ∞`. If `F ⊆ Lᵖ(ℝᵈ; B)` takes
values in `Lᵖ(ℝᵈ; X)` with uniformly bounded `Lᵖ` gauge norm, and `F` is `Lᵖ`-equivanishing and
`Lᵖ`-equicontinuous in `Lᵖ(ℝᵈ; B)`, then `F` is totally bounded in `Lᵖ(ℝᵈ; B)`. -/
theorem totallyBounded_euclidean_of_compactlyGaugedCone {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B] {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {X : GaugedCone B} (hX : X.IsCompactlyGauged)
    {F : Set (Lp B p (volume : Measure (EuclideanSpace ℝ (Fin d))))}
    (hFX : ∀ f ∈ F, MemLpCone X (f : EuclideanSpace ℝ (Fin d) → B) p volume)
    (hbdd : ∃ M : ℝ, ∀ f ∈ F, lpGaugeNorm X (f : EuclideanSpace ℝ (Fin d) → B) p volume ≤ M)
    (hev : IsLpEquivanishing F) (hec : IsLpEquicontinuous F) :
    TotallyBounded F :=
  totallyBounded_of_memLpCone hp hX hFX hbdd hev hec

end ConesAndUniformIntegrability

/-! ### 4. Chen–Jüngel–Liu Nonlinear Ehrling Inequality and Euclidean Compactness -/

section ChenJungelLiuEuclidean

/-- **Chen–Jüngel–Liu nonlinear Ehrling inequality (ambient relation form).** Let `B` and `Y` be
normed spaces linearly mapped into a common real vector space `V` via `ιB : B →ₗ[ℝ] V` and
`ιY : Y →ₗ[ℝ] V`, and let `X` be a compactly gauged cone in `B`. Assume there is no sequence in
`B ∩ Y` converging in `Y` to `0` and in `B` to a nonzero vector. Then for every `η > 0` there
exists `c > 0` such that `‖u - v‖ ≤ η * (X.gauge u + X.gauge v) + c * ‖y‖` for all `u, v ∈ X` and
`y : Y` with `ιB (u - v) = ιY y`. -/
theorem exists_norm_sub_le_of_no_zero_limit {V B Y : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (ιB : B →ₗ[ℝ] V) (ιY : Y →ₗ[ℝ] V)
    {X : GaugedCone B} (hX : X.IsCompactlyGauged)
    (hno_seq : ∀ (wB : ℕ → B) (wY : ℕ → Y) (w : B),
      (∀ n, ιB (wB n) = ιY (wY n)) →
      Tendsto wY atTop (𝓝 0) →
      Tendsto wB atTop (𝓝 w) → w = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ u ∈ X, ∀ v ∈ X, ∀ y : Y, ιB (u - v) = ιY y →
      ‖u - v‖ ≤ η * (X.gauge u + X.gauge v) + c * ‖y‖ :=
  hX.exists_norm_sub_le_mul_add_mul_norm ιB ιY hno_seq hη

/-- **Chen–Jüngel–Liu nonlinear Ehrling inequality for a cone in `B ∩ Y`.** Let `B` and `Y` be
normed spaces linearly mapped into a common real vector space `V` via `ιB : B →ₗ[ℝ] V` and
`ιY : Y →ₗ[ℝ] V`, and let `X` be a compactly gauged cone in `B` contained in `B ∩ Y` via
`toY : B → Y` satisfying `∀ x ∈ X, ιB x = ιY (toY x)`. Under the sequential zero-limit condition,
for every `η > 0` there exists `c > 0` such that
`‖u - v‖ ≤ η * (X.gauge u + X.gauge v) + c * ‖toY u - toY v‖` for all `u, v ∈ X`. -/
theorem exists_norm_sub_le_of_cone_in_inter {V B Y : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (ιB : B →ₗ[ℝ] V) (ιY : Y →ₗ[ℝ] V)
    {X : GaugedCone B} (hX : X.IsCompactlyGauged)
    {toY : B → Y} (hXY : ∀ x ∈ X, ιB x = ιY (toY x))
    (hno_seq : ∀ (wB : ℕ → B) (wY : ℕ → Y) (w : B),
      (∀ n, ιB (wB n) = ιY (wY n)) →
      Tendsto wY atTop (𝓝 0) →
      Tendsto wB atTop (𝓝 w) → w = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ u ∈ X, ∀ v ∈ X,
      ‖u - v‖ ≤ η * (X.gauge u + X.gauge v) + c * ‖toY u - toY v‖ := by
  obtain ⟨c, hc, hbound⟩ := exists_norm_sub_le_of_no_zero_limit ιB ιY hX hno_seq hη
  exact ⟨c, hc, fun u hu v hv ↦
    hbound u hu v hv (toY u - toY v) (by rw [map_sub, map_sub, hXY u hu, hXY v hv])⟩

/-- **Chen–Jüngel–Liu compactness theorem on Euclidean Bochner spaces.** Let `B` be a Banach space
and `Y` be a normed space linearly mapped into a common real vector space `V` via `ιB : B →ₗ[ℝ] V`
and `ιY : Y →ₗ[ℝ] V`, and let `X` be a compactly gauged cone in `B`. Assume there is no sequence in
`B ∩ Y` converging in `Y` to `0` and in `B` to a nonzero vector. Let `1 ≤ p < ∞`, `d : ℕ`, and
`F ⊆ Lᵖ(ℝᵈ; B)` be a family lying in `Lᵖ(ℝᵈ; X) ∩ Lᵖ(ℝᵈ; Y)` (so every `f ∈ F` belongs to
`Lᵖ(ℝᵈ; X)` and agrees almost everywhere in `V` with an element of `Lᵖ(ℝᵈ; Y)`). If `F` is bounded
in `Lᵖ(ℝᵈ; X)`, `Lᵖ`-equivanishing in `Lᵖ(ℝᵈ; B)`, and the corresponding `Y`-valued family
`{g : Lᵖ(ℝᵈ; Y) | ∃ f ∈ F, ∀ᵐ x, ιB (f x) = ιY (g x)}` is `Lᵖ`-equicontinuous in `Lᵖ(ℝᵈ; Y)`, then
`F` is totally bounded in `Lᵖ(ℝᵈ; B)`. -/
theorem totallyBounded_euclidean_cjl {V B Y : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (ιB : B →ₗ[ℝ] V) (ιY : Y →ₗ[ℝ] V)
    {X : GaugedCone B} (hX : X.IsCompactlyGauged)
    (hno_seq : ∀ (wB : ℕ → B) (wY : ℕ → Y) (w : B),
      (∀ n, ιB (wB n) = ιY (wY n)) →
      Tendsto wY atTop (𝓝 0) →
      Tendsto wB atTop (𝓝 w) → w = 0)
    {F : Set (Lp B p (volume : Measure (EuclideanSpace ℝ (Fin d))))}
    (hFX : ∀ f ∈ F, MemLpCone X (f : EuclideanSpace ℝ (Fin d) → B) p volume)
    (hFY : ∀ f ∈ F, ∃ g : Lp Y p (volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∀ᵐ x ∂volume, ιB (f x) = ιY (g x))
    (hbdd : ∃ M : ℝ, ∀ f ∈ F, lpGaugeNorm X (f : EuclideanSpace ℝ (Fin d) → B) p volume ≤ M)
    (hev : IsLpEquivanishing F)
    (hecY : IsLpEquicontinuous
      {g : Lp Y p (volume : Measure (EuclideanSpace ℝ (Fin d))) |
        ∃ f ∈ F, ∀ᵐ x ∂volume, ιB (f x) = ιY (g x)}) :
    TotallyBounded F := by
  choose gY hgY using fun f : F ↦ hFY f.1 f.2
  let fB : F → Lp B p (volume : Measure (EuclideanSpace ℝ (Fin d))) := Subtype.val
  have hrangeB : Set.range fB = F := Subtype.range_coe
  have hsubY : Set.range gY ⊆
      {g : Lp Y p (volume : Measure (EuclideanSpace ℝ (Fin d))) |
        ∃ f ∈ F, ∀ᵐ x ∂volume, ιB (f x) = ιY (g x)} := by
    rintro _ ⟨f, rfl⟩
    exact ⟨f.1, f.2, hgY f⟩
  have htb := totallyBounded_range_of_memLpCone_of_equicontinuous_compatible
    hp hX ιB ιY hno_seq (fB := fB) (fY := gY) hgY
    (fun f ↦ hFX f.1 f.2) (let ⟨M, hM⟩ := hbdd; ⟨M, fun f ↦ hM f.1 f.2⟩)
    (by rwa [hrangeB]) (hecY.subset hsubY)
  rwa [hrangeB] at htb

end ChenJungelLiuEuclidean

/-! ### 5. Concrete Infinite-Dimensional Non-Vacuity Witness on `ℝ¹` -/

section ConcreteWitness

/-- **Concrete infinite-dimensional witness for `totallyBounded_euclidean_cjl`.** Instantiating
`B = L²(0, 1)`, `Y = L¹(0, 1)` embedded as subspaces of `V = ℝ →ₘ[volume.restrict (0, 1)] ℝ` via
their canonical `Lp.LpSubmodule` inclusions, `X = GaugedCone.w1p0Ioo` (the Rellich–Kondrachov cone
of `W^{1,2}_0(0, 1)` in `L²(0, 1)`), `d = 1`, and `p = 2`, there exists a nontrivial family
`F ⊆ L²(ℝ¹; L²(0, 1))` containing a nonzero element that simultaneously satisfies every hypothesis
of `totallyBounded_euclidean_cjl` (hence is totally bounded in `L²(ℝ¹; L²(0, 1))`). -/
theorem exists_nontrivial_euclidean_cjl_witness :
    let μI : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    let V := ℝ →ₘ[μI] ℝ
    let B := Lp ℝ 2 μI
    let Y := Lp ℝ 1 μI
    let ιB : B →ₗ[ℝ] V := (Lp.LpSubmodule ℝ ℝ 2 μI).subtype
    let ιY : Y →ₗ[ℝ] V := (Lp.LpSubmodule ℝ ℝ 1 μI).subtype
    ∃ F : Set (Lp B 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))),
      (∃ f ∈ F, f ≠ 0) ∧
      Function.Injective ιB ∧
      Function.Injective ιY ∧
      GaugedCone.w1p0Ioo.IsCompactlyGauged ∧
      (∀ (wB : ℕ → B) (wY : ℕ → Y) (w : B),
        (∀ n, ιB (wB n) = ιY (wY n)) →
        Tendsto wY atTop (𝓝 0) →
        Tendsto wB atTop (𝓝 w) → w = 0) ∧
      (∀ f ∈ F,
        MemLpCone GaugedCone.w1p0Ioo (f : EuclideanSpace ℝ (Fin 1) → B) 2 volume) ∧
      (∀ f ∈ F, ∃ g : Lp Y 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))),
        ∀ᵐ x ∂volume, ιB (f x) = ιY (g x)) ∧
      (∃ M : ℝ, ∀ f ∈ F,
        lpGaugeNorm GaugedCone.w1p0Ioo (f : EuclideanSpace ℝ (Fin 1) → B) 2 volume ≤ M) ∧
      IsLpEquivanishing F ∧
      IsLpEquicontinuous
        {g : Lp Y 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) |
          ∃ f ∈ F, ∀ᵐ x ∂volume, ιB (f x) = ιY (g x)} ∧
      TotallyBounded F := by
  intro μI V B Y ιB ιY
  have : IsFiniteMeasure μI :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hιB_inj : Function.Injective ιB := (Lp.LpSubmodule ℝ ℝ 2 μI).injective_subtype
  have hιY_inj : Function.Injective ιY := (Lp.LpSubmodule ℝ ℝ 1 μI).injective_subtype
  -- Continuous embedding `j : L²(0, 1) →L[ℝ] L¹(0, 1)` on the finite-measure interval `(0, 1)`.
  have hL2_to_L1_mem (u : B) : MemLp (u : ℝ → ℝ) 1 μI := (Lp.memLp u).mono_exponent one_le_two
  let jLin : B →ₗ[ℝ] Y :=
    { toFun := fun u ↦ (hL2_to_L1_mem u).toLp (u : ℝ → ℝ)
      map_add' := fun u v ↦ by
        ext1
        exact (MemLp.coeFn_toLp _).trans
          ((Lp.coeFn_add u v).trans
            ((EventuallyEq.add (MemLp.coeFn_toLp _).symm (MemLp.coeFn_toLp _).symm).trans
              (Lp.coeFn_add _ _).symm))
      map_smul' := fun c u ↦ by
        ext1
        exact (MemLp.coeFn_toLp _).trans
          ((Lp.coeFn_smul c u).trans
            ((EventuallyEq.const_smul (MemLp.coeFn_toLp _).symm c).trans
              (Lp.coeFn_smul c _).symm)) }
  have hj_eq_ι (u : B) : ιY (jLin u) = ιB u := by
    apply AEEqFun.ext
    exact (MemLp.coeFn_toLp (hL2_to_L1_mem u)).trans EventuallyEq.rfl
  have hj_bound (u : B) : ‖jLin u‖ ≤ ‖u‖ := by
    have hμI_univ : μI Set.univ = 1 := by
      simp [μI, Real.volume_Ioo]
    rw [Lp.norm_def, Lp.norm_def]
    have hcoe : eLpNorm (jLin u : ℝ → ℝ) 1 μI = eLpNorm (u : ℝ → ℝ) 1 μI :=
      eLpNorm_congr_ae (MemLp.coeFn_toLp (hL2_to_L1_mem u))
    rw [hcoe]
    have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two
      (Lp.aestronglyMeasurable u)
    rw [hμI_univ, ENNReal.one_rpow, mul_one] at hle
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) hle
  let j : B →L[ℝ] Y := jLin.mkContinuous 1 fun u ↦ by simpa only [one_mul] using hj_bound u
  have hj_ι (u : B) : ιY (j u) = ιB u := hj_eq_ι u
  have hno_seq : ∀ (wB : ℕ → B) (wY : ℕ → Y) (w : B),
      (∀ n, ιB (wB n) = ιY (wY n)) →
      Tendsto wY atTop (𝓝 0) →
      Tendsto wB atTop (𝓝 w) → w = 0 := by
    intro wB wY w heq hwY hwB
    have heqY : ∀ n, j (wB n) = wY n := fun n ↦ hιY_inj ((hj_ι (wB n)).trans (heq n))
    have hjw : Tendsto (fun n ↦ j (wB n)) atTop (𝓝 (j w)) := (j.continuous.tendsto w).comp hwB
    have hjw0 : Tendsto (fun n ↦ j (wB n)) atTop (𝓝 0) := by rwa [funext heqY]
    have hj0 : j w = 0 := tendsto_nhds_unique hjw hjw0
    exact hιB_inj ((hj_ι w).symm.trans (by rw [hj0, map_zero, map_zero]))
  -- Transport `sobolevConeTrajectories` from `ℝ` to `EuclideanSpace ℝ (Fin 1)` via `eval 0`.
  let proj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hmp_proj : MeasurePreserving proj volume volume := by
    have h1 := PiLp.volume_preserving_ofLp (Fin 1)
    have h2 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume :=
      volume_preserving_funUnique (Fin 1) ℝ
    exact h2.comp h1
  let pullB : Lp B 2 (volume : Measure ℝ) →ₗᵢ[ℝ]
      Lp B 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
    Lp.compMeasurePreservingₗᵢ (E := B) (p := 2) ℝ proj hmp_proj
  let F : Set (Lp B 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :=
    pullB '' sobolevConeTrajectories
  have hF_nonzero : ∃ f ∈ F, f ≠ 0 := by
    obtain ⟨f₀, hf₀, hf₀_ne⟩ := exists_nonzero_mem_sobolevConeTrajectories
    refine ⟨pullB f₀, ⟨f₀, hf₀, rfl⟩, fun h0 ↦ hf₀_ne ?_⟩
    exact pullB.injective (by rw [h0, map_zero])
  have hF_tb_from_iso : TotallyBounded F :=
    totallyBounded_sobolevConeTrajectories.image pullB.isometry.uniformContinuous
  -- Verify `MemLpCone` and uniform gauge norm bound via measure-preserving pullback.
  have hvol_ne : volume (Set.Ioo (0 : ℝ) 1) ≠ ∞ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hIoo_meas : MeasurableSet (Set.Ioo (0 : ℝ) 1) := measurableSet_Ioo
  let E1 : Set (EuclideanSpace ℝ (Fin 1)) := proj ⁻¹' Set.Ioo (0 : ℝ) 1
  have hE1_meas : MeasurableSet E1 := hIoo_meas.preimage proj.continuous.measurable
  have hE1_vol : volume E1 = 1 := by
    rw [hmp_proj.measure_preimage hIoo_meas.nullMeasurableSet, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_one]
  have hE1_ne_top : volume E1 ≠ ∞ := by rw [hE1_vol]; exact ENNReal.one_ne_top
  have hpull_eq (w : TauCeti.W1p0 (volume : Measure ℝ) ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
      pullB (indicatorConstLp 2 hIoo_meas hvol_ne (TauCeti.W1p0.valueL w)) =
        indicatorConstLp 2 hE1_meas hE1_ne_top (TauCeti.W1p0.valueL w) := by
    ext1
    have hcoe1 : (pullB (indicatorConstLp 2 hIoo_meas hvol_ne (TauCeti.W1p0.valueL w)) :
        EuclideanSpace ℝ (Fin 1) → B) =ᵐ[volume]
        (fun x ↦ (indicatorConstLp 2 hIoo_meas hvol_ne (TauCeti.W1p0.valueL w) : ℝ → B)
          (proj x)) :=
      Lp.coeFn_compMeasurePreserving _ hmp_proj
    have hcoe2 := hmp_proj.quasiMeasurePreserving.ae_eq_comp
      (indicatorConstLp_coeFn (p := 2) (hs := hIoo_meas) (hμs := hvol_ne)
        (c := TauCeti.W1p0.valueL w))
    have hcoe3 := indicatorConstLp_coeFn (p := 2) (hs := hE1_meas) (hμs := hE1_ne_top)
      (c := TauCeti.W1p0.valueL w)
    filter_upwards [hcoe1, hcoe2, hcoe3] with x hx1 hx2 hx3
    rw [Function.comp_apply] at hx2
    rw [hx1, hx2, hx3]
    rfl
  have hgauge_ae (w : TauCeti.W1p0 (volume : Measure ℝ) ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ GaugedCone.w1p0Ioo.gauge
        ((indicatorConstLp 2 hE1_meas hE1_ne_top (TauCeti.W1p0.valueL w) :
          EuclideanSpace ℝ (Fin 1) → B) x)) =ᵐ[volume]
        E1.indicator fun _ ↦ ‖w‖ := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hE1_meas) (hμs := hE1_ne_top)
      (c := TauCeti.W1p0.valueL w)] with x hx
    rw [hx]
    by_cases hxE : x ∈ E1
    · rw [Set.indicator_of_mem hxE, Set.indicator_of_mem hxE, GaugedCone.gauge_w1p0Ioo_apply]
    · rw [Set.indicator_of_notMem hxE, Set.indicator_of_notMem hxE, GaugedCone.gauge_zero]
  have hFX : ∀ f ∈ F,
      MemLpCone GaugedCone.w1p0Ioo (f : EuclideanSpace ℝ (Fin 1) → B) 2 volume := by
    rintro _ ⟨f₀, hf₀, rfl⟩
    obtain ⟨w, _, rfl⟩ := mem_sobolevConeTrajectories_iff.mp hf₀
    rw [hpull_eq w, memLpCone_def]
    refine ⟨Lp.aestronglyMeasurable _, ?_,
      (memLp_indicator_const 2 hE1_meas.nullMeasurableSet ‖w‖ (Or.inr hE1_ne_top)).ae_eq
        (hgauge_ae w).symm⟩
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hE1_meas) (hμs := hE1_ne_top)
      (c := TauCeti.W1p0.valueL w)] with x hx
    rw [hx]
    by_cases hxE : x ∈ E1
    · rw [Set.indicator_of_mem hxE]; exact (GaugedCone.mem_w1p0Ioo_iff _).mpr ⟨w, rfl⟩
    · rw [Set.indicator_of_notMem hxE]; exact GaugedCone.zero_mem _
  have hbdd : ∃ M : ℝ, ∀ f ∈ F,
      lpGaugeNorm GaugedCone.w1p0Ioo (f : EuclideanSpace ℝ (Fin 1) → B) 2 volume ≤ M := by
    refine ⟨1, ?_⟩
    rintro _ ⟨f₀, hf₀, rfl⟩
    obtain ⟨w, hw_le, rfl⟩ := mem_sobolevConeTrajectories_iff.mp hf₀
    rw [hpull_eq w, lpGaugeNorm_def, eLpNorm_congr_ae (hgauge_ae w),
      eLpNorm_indicator_const hE1_meas.nullMeasurableSet (by norm_num) (by norm_num),
      hE1_vol, ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal (norm_nonneg w),
      ENNReal.toReal_ofReal (norm_nonneg w)]
    exact hw_le
  have hFY : ∀ f ∈ F, ∃ g : Lp Y 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))),
      ∀ᵐ x ∂volume, ιB (f x) = ιY (g x) := fun f _ ↦
    ⟨j.compLp f, (j.coeFn_compLp f).mono fun x hx ↦ by rw [hx, hj_ι]⟩
  have hGY_eq : {g : Lp Y 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) |
      ∃ f ∈ F, ∀ᵐ x ∂volume, ιB (f x) = ιY (g x)} = j.compLp '' F := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨f, hf, hfg⟩
      refine ⟨f, hf, ?_⟩
      ext1
      filter_upwards [j.coeFn_compLp f, hfg] with x hx1 hx2
      exact hιY_inj (by rw [hx1, hj_ι, hx2])
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f, hf, (j.coeFn_compLp f).mono fun x hx ↦ by rw [hx, hj_ι]⟩
  have hev : IsLpEquivanishing F := hF_tb_from_iso.isLpEquivanishing (by norm_num)
  have hecY : IsLpEquicontinuous
      {g : Lp Y 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) |
        ∃ f ∈ F, ∀ᵐ x ∂volume, ιB (f x) = ιY (g x)} := by
    rw [hGY_eq]
    have hcompLp_uc : UniformContinuous (j.compLp (p := 2)
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin 1))))) :=
      (j.compLpL 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))).uniformContinuous
    exact (hF_tb_from_iso.image hcompLp_uc).isLpEquicontinuous (by norm_num)
  have hF_tb : TotallyBounded F :=
    totallyBounded_euclidean_cjl (by norm_num) ιB ιY GaugedCone.isCompactlyGauged_w1p0Ioo
      hno_seq hFX hFY hbdd hev hecY
  exact ⟨F, hF_nonzero, hιB_inj, hιY_inj, GaugedCone.isCompactlyGauged_w1p0Ioo,
    hno_seq, hFX, hFY, hbdd, hev, hecY, hF_tb⟩

end ConcreteWitness

end Papers.arxiv_2402_07308
