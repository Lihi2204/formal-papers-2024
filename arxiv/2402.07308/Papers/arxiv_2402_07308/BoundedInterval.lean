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
public import PaperLib.Analysis.BochnerCompactness.IntervalEquicontinuity

import TauCeti.MeasureTheory.Constructions.EuclideanSpace

/-!
# Compactness for Bochner Spaces Based on Bounded Intervals

This module formalizes Section 3 of Harald Hanche-Olsen and Helge Holden,
*"The Aubin–Lions–Dubinskiĭ theorems on compactness in Bochner spaces"* (`arXiv:2402.07308v2`).

Specializing Bochner `Lᵖ` spaces (`1 ≤ p < ∞`) to a bounded time interval `(0, T)` modeled as
`Lp B p (volume.restrict (Set.Ioo 0 T))`, we establish:

1. **Interval `Lᵖ`-equicontinuity, power-norm transfer, and zero extension**: the integral
   characterization of `Lᵖ`-equicontinuity on `(0, T)`, transfer of interval `Lᵖ`-equicontinuity to
   interval `L¹`-equicontinuity of the scalar power-norm family `‖F‖ᵖ` for bounded families, and
   preservation of `Lᵖ`-equicontinuity under zero extension to `Lᵖ(ℝ; B)` and `Lᵖ(ℝ¹; B)`.
2. **Cone-valued and Chen–Jüngel–Liu compactness on `(0, T)`**: preservation of `MemLpCone` and
   `lpGaugeNorm` under zero extension, compactness in `Lᵖ(0, T; B)` for families bounded in a
   compactly gauged cone, nonlinear Ehrling transfer of interval `Lᵖ`-equicontinuity from
   `Lᵖ(0, T; Y)` to `Lᵖ(0, T; B)`, and the Chen–Jüngel–Liu compactness theorem in `Lᵖ(0, T; B)`.
3. **Concrete infinite-dimensional PDE witness**: a nontrivial family of time-dependent
   trajectories in `L²(0, 1; L²(0, 1))` containing a nonzero linear-in-time profile `t ↦ t • u₀`
   valued in the Rellich–Kondrachov Sobolev cone `W^{1,2}_0(0, 1) ↪ L²(0, 1) ↪ L¹(0, 1)` that
   jointly inhabits every hypothesis of `totallyBounded_interval_cjl`.

## Main declarations

* `Papers.arxiv_2402_07308.isIntervalLpEquicontinuous_bochner_iff`: integral characterization of
  `IsIntervalLpEquicontinuous` on `Lᵖ(0, T; B)` (`1 ≤ p < ∞`).
* `Papers.arxiv_2402_07308.isIntervalL1Equicontinuous_normRpow_of_isBounded`: interval
  `L¹`-equicontinuity of `Lp.normRpow _ hp '' F` for bounded, interval `Lᵖ`-equicontinuous
  `F ⊆ Lᵖ(0, T; B)`.
* `Papers.arxiv_2402_07308.isLpEquicontinuous_zeroExtend_of_isBounded`: whole-line
  `Lᵖ`-equicontinuity of `extendByZeroIoo T p '' F` in `Lᵖ(ℝ; B)` for bounded, interval
  `Lᵖ`-equicontinuous `F`.
* `Papers.arxiv_2402_07308.extendByZeroEuclideanIoo`,
  `Papers.arxiv_2402_07308.isLpEquivanishing_extendByZeroEuclideanIoo`,
  `Papers.arxiv_2402_07308.isLpEquicontinuous_extendByZeroEuclideanIoo_of_isBounded`: isometric
  zero extension `Lᵖ(0, T; B) →ₗᵢ[ℝ] Lᵖ(ℝ¹; B)` into `EuclideanSpace ℝ (Fin 1)` together with
  automatic `Lᵖ`-equivanishing and `Lᵖ`-equicontinuity preservation.
* `Papers.arxiv_2402_07308.MemLpCone.extendByZeroIoo`,
  `Papers.arxiv_2402_07308.lpGaugeNorm_extendByZeroIoo`: invariance of cone membership and `Lᵖ`
  gauge norm under zero extension from `(0, T)` to `ℝ`.
* `Papers.arxiv_2402_07308.totallyBounded_interval_of_compactlyGaugedCone`: precompactness in
  `Lᵖ(0, T; B)` for bounded cone-valued families that are interval `Lᵖ`-equicontinuous.
* `Papers.arxiv_2402_07308.isIntervalLpEquicontinuous_of_memLpCone_of_compatible`: transfer of
  interval `Lᵖ`-equicontinuity from `Lᵖ(0, T; Y)` to `Lᵖ(0, T; B)` for bounded cone-valued
  families under sequential zero-limit compatibility.
* `Papers.arxiv_2402_07308.totallyBounded_interval_cjl`: Chen–Jüngel–Liu compactness theorem on
  bounded intervals `Lᵖ(0, T; B)`.
* `Papers.arxiv_2402_07308.exists_nontrivial_interval_cjl_witness`: concrete
  infinite-dimensional Sobolev witness on `(0, 1)` with a nonzero time-dependent trajectory
  `t ↦ t • u₀`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.07308v2`), Section 3:
* Section 3 overview (lines 777–781, 800–801) — `extendByZeroEuclideanIoo`,
  `isLpEquivanishing_extendByZeroEuclideanIoo`, `MemLpCone.extendByZeroIoo`,
  `lpGaugeNorm_extendByZeroIoo`, `totallyBounded_interval_of_compactlyGaugedCone`.
* Definition 3.1 (`main.tex:787–792`) — `isIntervalLpEquicontinuous_bochner_iff`.
* Proposition 3.2 (`main.tex:803–810`) — `isLpEquicontinuous_zeroExtend_of_isBounded`,
  `isLpEquicontinuous_extendByZeroEuclideanIoo_of_isBounded`.
* Lemma 3.3 (`main.tex:814–818`) — `isIntervalL1Equicontinuous_normRpow_of_isBounded`.
* Theorem 3.4 (`main.tex:892–904`) — `isIntervalLpEquicontinuous_of_memLpCone_of_compatible`,
  `totallyBounded_interval_cjl`, `exists_nontrivial_interval_cjl_witness`.

## Formalization Notes

None. (In Theorem 3.4, the `$L^p$-equivanishing in $L^p(0, T; B)$` clause is automatically
satisfied after zero extension from `(0, T)` by `isLpEquivanishing_extendByZeroIoo`, so
`totallyBounded_interval_cjl` omits that redundant hypothesis; moreover, transferring interval
`Lᵖ`-equicontinuity from `Y` to `B` on `(0, T)` via the nonlinear Ehrling inequality prior to zero
extension establishes Theorem 3.4 in full generality without requiring boundedness in
`Lᵖ(0, T; Y)`.)
-/

public section

noncomputable section

namespace Papers.arxiv_2402_07308

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-! ### 1. Interval `Lᵖ`-Equicontinuity, Power-Norm Transfer, and Zero Extension -/

section ZeroExtensionAndEquicontinuity

/-- **Interval `Lᵖ`-equicontinuity characterization on `Lᵖ(0, T; B)`.** For `1 ≤ p < ∞`, a subset
`F ⊆ Lp B p (volume.restrict (Set.Ioo 0 T))` is interval `Lᵖ`-equicontinuous if and only if
`∫ t in Set.Ioo 0 (T - h), ‖f (t + h) - f t‖ ^ p.toReal` tends to `0` as `0 < h → 0`, uniformly
over `f ∈ F`. -/
theorem isIntervalLpEquicontinuous_bochner_iff {B : Type*} [NormedAddCommGroup B] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) {T : ℝ}
    (F : Set (Lp B p (volume.restrict (Set.Ioo 0 T)))) :
    IsIntervalLpEquicontinuous F ↔
      ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ → ∀ f ∈ F,
        ∫ t in Set.Ioo 0 (T - h), ‖f (t + h) - f t‖ ^ p.toReal < ε :=
  isIntervalLpEquicontinuous_iff_integral hp F

/-- **Power-norm `Lᵖ → L¹` equicontinuity transfer on `(0, T)`.** If
`F ⊆ Lp B p (volume.restrict (Set.Ioo 0 T))` (`1 ≤ p < ∞`) is bounded and interval
`Lᵖ`-equicontinuous, then its scalar power-norm image `Lp.normRpow _ hp '' F` is interval
`L¹`-equicontinuous in `Lp ℝ 1 (volume.restrict (Set.Ioo 0 T))`. -/
theorem isIntervalL1Equicontinuous_normRpow_of_isBounded {B : Type*} [NormedAddCommGroup B]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {T : ℝ}
    {F : Set (Lp B p (volume.restrict (Set.Ioo 0 T)))}
    (hbdd : Bornology.IsBounded F) (hec : IsIntervalLpEquicontinuous F) :
    IsIntervalLpEquicontinuous (Lp.normRpow (zero_lt_one.trans_le Fact.out).ne' hp '' F) :=
  hec.normRpow hp hbdd

/-- **Zero-extension `Lᵖ`-equicontinuity from `(0, T)` to `ℝ`.** If
`F ⊆ Lp B p (volume.restrict (Set.Ioo 0 T))` (`1 ≤ p < ∞`) is bounded and interval
`Lᵖ`-equicontinuous, then extending each function to `ℝ` by zero outside `(0, T)` via
`extendByZeroIoo T p` yields an `Lᵖ`-equicontinuous family in `Lp B p (volume : Measure ℝ)`. -/
theorem isLpEquicontinuous_zeroExtend_of_isBounded {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {T : ℝ}
    {F : Set (Lp B p (volume.restrict (Set.Ioo 0 T)))}
    (hbdd : Bornology.IsBounded F) (hec : IsIntervalLpEquicontinuous F) :
    IsLpEquicontinuous (extendByZeroIoo T p '' F) :=
  hec.isLpEquicontinuous_extendByZeroIoo hp hbdd

private lemma measurePreserving_proj_fin_one :
    MeasurePreserving (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) (volume : Measure ℝ) :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))

private lemma norm_euclidean_fin_one_eq (x : EuclideanSpace ℝ (Fin 1)) :
    ‖x‖ = ‖EuclideanSpace.proj (𝕜 := ℝ) 0 x‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  exact Real.sqrt_sq (norm_nonneg _)

/-- Linear isometric zero extension from `Lᵖ(0, T; B)` into `Lᵖ(ℝ¹; B)` modeled on
`EuclideanSpace ℝ (Fin 1)` (`1 ≤ p ≤ ∞`), sending `f` to `x ↦ (Set.Ioo 0 T).indicator f (x 0)`
almost everywhere. -/
def extendByZeroEuclideanIoo {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp B p (volume.restrict (Set.Ioo 0 T)) →ₗᵢ[ℝ]
      Lp B p (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
  (Lp.compMeasurePreservingₗᵢ (E := B) (p := p) ℝ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
    ((volume_preserving_funUnique (Fin 1) ℝ).comp
      (PiLp.volume_preserving_ofLp (Fin 1)))).comp (extendByZeroIoo T p)

/-- Definitional unfolding of `MeasureTheory.extendByZeroEuclideanIoo`. -/
theorem extendByZeroEuclideanIoo_def {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    extendByZeroEuclideanIoo (B := B) T p =
      (Lp.compMeasurePreservingₗᵢ (E := B) (p := p) ℝ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
        ((volume_preserving_funUnique (Fin 1) ℝ).comp
          (PiLp.volume_preserving_ofLp (Fin 1)))).comp (extendByZeroIoo T p) := by
  rfl

/-- Almost everywhere on `EuclideanSpace ℝ (Fin 1)`, `extendByZeroEuclideanIoo T p f` evaluates to
`x ↦ (Set.Ioo 0 T).indicator f (EuclideanSpace.proj 0 x)`. -/
theorem coeFn_extendByZeroEuclideanIoo {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp B p (volume.restrict (Set.Ioo 0 T))) :
    (extendByZeroEuclideanIoo T p f : EuclideanSpace ℝ (Fin 1) → B) =ᵐ[volume]
      fun x ↦ (Set.Ioo 0 T).indicator f (EuclideanSpace.proj 0 x) :=
  (Lp.coeFn_compMeasurePreserving (extendByZeroIoo T p f) measurePreserving_proj_fin_one).trans
    (measurePreserving_proj_fin_one.quasiMeasurePreserving.ae_eq_comp (coeFn_extendByZeroIoo f))

/-- Zero extension from `(0, T)` into `Lᵖ(ℝ¹; B)` preserves the `Lᵖ` norm. -/
theorem norm_extendByZeroEuclideanIoo {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp B p (volume.restrict (Set.Ioo 0 T))) :
    ‖extendByZeroEuclideanIoo T p f‖ = ‖f‖ :=
  (extendByZeroEuclideanIoo T p).norm_map f

/-- Every zero-extended family `extendByZeroEuclideanIoo T p '' F` is automatically
`Lᵖ`-equivanishing in `Lp B p (volume : Measure (EuclideanSpace ℝ (Fin 1)))` (`1 ≤ p < ∞`). -/
theorem isLpEquivanishing_extendByZeroEuclideanIoo {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {T : ℝ}
    (F : Set (Lp B p (volume.restrict (Set.Ioo 0 T)))) :
    IsLpEquivanishing (extendByZeroEuclideanIoo T p '' F) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [isLpEquivanishing_def]
  refine fun ε hε ↦ ⟨max T 0, ?_⟩
  rintro r hr _ ⟨f, -, rfl⟩
  have hzero : ∫ x in {x : EuclideanSpace ℝ (Fin 1) | r < ‖x‖},
      ‖extendByZeroEuclideanIoo T p f x‖ ^ p.toReal ∂volume = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae (coeFn_extendByZeroEuclideanIoo f),
      ae_restrict_mem (isOpen_lt continuous_const continuous_norm).measurableSet] with x hx hxr
    dsimp only [Pi.zero_apply]
    have hxr' : r < |EuclideanSpace.proj (𝕜 := ℝ) 0 x| := by
      simpa only [mem_ofPred_eq, norm_euclidean_fin_one_eq, Real.norm_eq_abs] using hxr
    have hnot : EuclideanSpace.proj (𝕜 := ℝ) 0 x ∉ Set.Ioo 0 T := fun hxI ↦ by
      have habs : |EuclideanSpace.proj (𝕜 := ℝ) 0 x| < max T 0 :=
        abs_lt.mpr ⟨by linarith [hxI.1, le_max_right T 0],
          lt_of_lt_of_le hxI.2 (le_max_left T 0)⟩
      linarith
    rw [hx, Set.indicator_of_notMem hnot, norm_zero, Real.zero_rpow hr0.ne']
  rwa [hzero]

/-- **Zero-extension `Lᵖ`-equicontinuity from `(0, T)` to `EuclideanSpace ℝ (Fin 1)`.** If
`F ⊆ Lp B p (volume.restrict (Set.Ioo 0 T))` (`1 ≤ p < ∞`) is bounded and interval
`Lᵖ`-equicontinuous, then `extendByZeroEuclideanIoo T p '' F` is `Lᵖ`-equicontinuous in
`Lp B p (volume : Measure (EuclideanSpace ℝ (Fin 1)))`. -/
theorem isLpEquicontinuous_extendByZeroEuclideanIoo_of_isBounded {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {T : ℝ}
    {F : Set (Lp B p (volume.restrict (Set.Ioo 0 T)))}
    (hbdd : Bornology.IsBounded F) (hec : IsIntervalLpEquicontinuous F) :
    IsLpEquicontinuous (extendByZeroEuclideanIoo T p '' F) := by
  have hecR := isLpEquicontinuous_zeroExtend_of_isBounded hp hbdd hec
  rw [isLpEquicontinuous_def] at hecR ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδR⟩ := hecR ε hε
  refine ⟨δ, hδ, ?_⟩
  rintro h hh _ ⟨f, hf, rfl⟩
  let pull : Lp B p (volume : Measure ℝ) →ₗᵢ[ℝ]
      Lp B p (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
    Lp.compMeasurePreservingₗᵢ (E := B) (p := p) ℝ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
      measurePreserving_proj_fin_one
  set g : Lp B p (volume : Measure ℝ) := extendByZeroIoo T p f
  have htr_eq : (volume : Measure (EuclideanSpace ℝ (Fin 1))).translateLp p h (pull g) =
      pull ((volume : Measure ℝ).translateLp p (EuclideanSpace.proj (𝕜 := ℝ) 0 h) g) := by
    ext1
    have hmpE := (measurePreserving_add_right
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) h).quasiMeasurePreserving
    filter_upwards [Measure.coeFn_translateLp h (pull g),
      hmpE.ae_eq_comp (Lp.coeFn_compMeasurePreserving g measurePreserving_proj_fin_one),
      Lp.coeFn_compMeasurePreserving
        ((volume : Measure ℝ).translateLp p (EuclideanSpace.proj (𝕜 := ℝ) 0 h) g)
        measurePreserving_proj_fin_one,
      measurePreserving_proj_fin_one.quasiMeasurePreserving.ae_eq_comp
        (Measure.coeFn_translateLp (EuclideanSpace.proj (𝕜 := ℝ) 0 h) g)] with x hx1 hx2 hx3 hx4
    simp only [Function.comp_apply] at hx1 hx2 hx3 hx4
    simp only [pull, Lp.compMeasurePreservingₗᵢ_apply] at hx1 ⊢
    rw [hx1, hx2, hx3, hx4, map_add]
  change ‖(volume : Measure (EuclideanSpace ℝ (Fin 1))).translateLp p h (pull g) - pull g‖ < ε
  rw [htr_eq, ← map_sub, pull.norm_map]
  exact hδR (EuclideanSpace.proj (𝕜 := ℝ) 0 h)
    (by rwa [← norm_euclidean_fin_one_eq]) g ⟨f, hf, rfl⟩

end ZeroExtensionAndEquicontinuity

/-! ### 2. Cone-Valued and Chen–Jüngel–Liu Compactness on `(0, T)` -/

private lemma mapsTo_add_Ioo_sub {T h : ℝ} (hh : 0 < h) :
    MapsTo (· + h) (Set.Ioo 0 (T - h)) (Set.Ioo 0 T) :=
  fun _ ht ↦ ⟨add_pos ht.1 hh, lt_sub_iff_add_lt.mp ht.2⟩

private lemma Ioo_sub_subset_Ioo {T h : ℝ} (hh : 0 < h) :
    Set.Ioo 0 (T - h) ⊆ Set.Ioo 0 T :=
  fun _ ht ↦ ⟨ht.1, ht.2.trans (sub_lt_self T hh)⟩

private lemma ae_comp_add_Ioo_sub {T h : ℝ} (hh : 0 < h) {P : ℝ → Prop}
    (hP : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), P t) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 (T - h)), P (t + h) := by
  have hmp := (measurePreserving_add_right (volume : Measure ℝ) h).restrict_preimage_emb
    (measurableEmbedding_addRight h) (Set.Ioo 0 T)
  exact (hmp.quasiMeasurePreserving.tendsto_ae.eventually hP).filter_mono
    (ae_mono (Measure.restrict_mono (mapsTo_add_Ioo_sub hh).subset_preimage le_rfl))

section IntervalCompactness

private lemma gauge_extendByZeroIoo_ae_eq {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : ℝ} (X : GaugedCone B)
    (f : Lp B p (volume.restrict (Set.Ioo 0 T))) :
    (fun t : ℝ ↦ X.gauge (extendByZeroIoo T p f t)) =ᵐ[volume]
      (Set.Ioo 0 T).indicator fun t ↦ X.gauge (f t) := by
  filter_upwards [coeFn_extendByZeroIoo f] with t ht
  rw [ht]
  by_cases htI : t ∈ Set.Ioo 0 T
  · rw [Set.indicator_of_mem htI, Set.indicator_of_mem htI]
  · rw [Set.indicator_of_notMem htI, Set.indicator_of_notMem htI, X.gauge_zero]

/-- Extending `f ∈ Lᵖ(0, T; X)` by zero outside `(0, T)` yields an element of `Lᵖ(ℝ; X)`. -/
theorem MemLpCone.extendByZeroIoo {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : ℝ} {X : GaugedCone B}
    {f : Lp B p (volume.restrict (Set.Ioo 0 T))}
    (hf : MemLpCone X (f : ℝ → B) p (volume.restrict (Set.Ioo 0 T))) :
    MemLpCone X (MeasureTheory.extendByZeroIoo T p f : ℝ → B) p (volume : Measure ℝ) := by
  rw [memLpCone_def]
  refine ⟨Lp.aestronglyMeasurable _, ?_, ?_⟩
  · filter_upwards [coeFn_extendByZeroIoo f,
      (ae_restrict_iff' measurableSet_Ioo).mp hf.ae_mem] with t ht htX
    rw [ht]
    by_cases htI : t ∈ Set.Ioo 0 T
    · rw [Set.indicator_of_mem htI]; exact htX htI
    · rw [Set.indicator_of_notMem htI]; exact X.zero_mem
  · exact ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr
      hf.memLp_gauge).ae_eq (gauge_extendByZeroIoo_ae_eq X f).symm

/-- Zero extension from `(0, T)` to `ℝ` preserves the `Lᵖ` gauge norm relative to any gauged cone
`X`. -/
@[simp, grind =]
theorem lpGaugeNorm_extendByZeroIoo {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : ℝ} (X : GaugedCone B)
    (f : Lp B p (volume.restrict (Set.Ioo 0 T))) :
    lpGaugeNorm X (extendByZeroIoo T p f : ℝ → B) p (volume : Measure ℝ) =
      lpGaugeNorm X (f : ℝ → B) p (volume.restrict (Set.Ioo 0 T)) := by
  rw [lpGaugeNorm_def, lpGaugeNorm_def, eLpNorm_congr_ae (gauge_extendByZeroIoo_ae_eq X f),
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet]

/-- **Compactness in `Lᵖ(0, T; B)` for families bounded in a compactly gauged cone.** Let `X` be a
compactly gauged cone in a Banach space `B`, `1 ≤ p < ∞`, and `T : ℝ`. If
`F ⊆ Lp B p (volume.restrict (Set.Ioo 0 T))` takes values in `Lᵖ(0, T; X)` with uniformly bounded
`Lᵖ` gauge norm and is interval `Lᵖ`-equicontinuous in `Lᵖ(0, T; B)`, then `F` is totally bounded
in `Lᵖ(0, T; B)`. -/
theorem totallyBounded_interval_of_compactlyGaugedCone {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {T : ℝ}
    {X : GaugedCone B} (hX : X.IsCompactlyGauged)
    {F : Set (Lp B p (volume.restrict (Set.Ioo 0 T)))}
    (hFX : ∀ f ∈ F, MemLpCone X (f : ℝ → B) p (volume.restrict (Set.Ioo 0 T)))
    (hbdd : ∃ M : ℝ, ∀ f ∈ F,
      lpGaugeNorm X (f : ℝ → B) p (volume.restrict (Set.Ioo 0 T)) ≤ M)
    (hec : IsIntervalLpEquicontinuous F) :
    TotallyBounded F := by
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨C, hC, hCdom⟩ := MemLpCone.eLpNorm_le_mul_lpGaugeNorm
    (α := ℝ) (p := p) (μ := volume.restrict (Set.Ioo 0 T)) hX
  have hF_bdd : Bornology.IsBounded F := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨C * max M 0, fun f hf ↦ ?_⟩
    rw [mem_closedBall_zero_iff, Lp.norm_def]
    exact (hCdom (f : ℝ → B) (hFX f hf)).trans
      (mul_le_mul_of_nonneg_left ((hM f hf).trans (le_max_left M 0)) hC)
  have htb_ext : TotallyBounded (extendByZeroIoo T p '' F) :=
    totallyBounded_of_memLpCone hp hX
      (by rintro _ ⟨f, hf, rfl⟩; exact MemLpCone.extendByZeroIoo (hFX f hf))
      ⟨M, by rintro _ ⟨f, hf, rfl⟩; rw [lpGaugeNorm_extendByZeroIoo]; exact hM f hf⟩
      (isLpEquivanishing_extendByZeroIoo hp F)
      (isLpEquicontinuous_zeroExtend_of_isBounded hp hF_bdd hec)
  exact (totallyBounded_preimage (extendByZeroIoo T p).isometry.isUniformInducing htb_ext).subset
    (Set.subset_preimage_image _ F)

/-- **Nonlinear Ehrling transfer of interval `Lᵖ`-equicontinuity on `(0, T)`.** Let `B` and `Y` be
normed spaces linearly mapped into a common real vector space `V` via `ιB : B →ₗ[ℝ] V` and
`ιY : Y →ₗ[ℝ] V` satisfying the sequential zero-limit condition, and let `X` be a compactly gauged
cone in `B`. If `F ⊆ Lᵖ(0, T; B)` (`1 ≤ p < ∞`) lies in `Lᵖ(0, T; X) ∩ Lᵖ(0, T; Y)` with uniformly
bounded `Lᵖ(0, T; X)` gauge norm, and the corresponding `Y`-valued family is interval
`Lᵖ`-equicontinuous in `Lᵖ(0, T; Y)`, then `F` is interval `Lᵖ`-equicontinuous in `Lᵖ(0, T; B)`. -/
theorem isIntervalLpEquicontinuous_of_memLpCone_of_compatible {V B Y : Type*}
    [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : ℝ}
    (ιB : B →ₗ[ℝ] V) (ιY : Y →ₗ[ℝ] V)
    {X : GaugedCone B} (hX : X.IsCompactlyGauged)
    (hno_seq : ∀ (wB : ℕ → B) (wY : ℕ → Y) (w : B),
      (∀ n, ιB (wB n) = ιY (wY n)) →
      Tendsto wY atTop (𝓝 0) →
      Tendsto wB atTop (𝓝 w) → w = 0)
    {F : Set (Lp B p (volume.restrict (Set.Ioo 0 T)))}
    (hFX : ∀ f ∈ F, MemLpCone X (f : ℝ → B) p (volume.restrict (Set.Ioo 0 T)))
    (hFY : ∀ f ∈ F, ∃ g : Lp Y p (volume.restrict (Set.Ioo 0 T)),
      ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ιB (f t) = ιY (g t))
    (hbdd : ∃ M : ℝ, ∀ f ∈ F,
      lpGaugeNorm X (f : ℝ → B) p (volume.restrict (Set.Ioo 0 T)) ≤ M)
    (hecY : IsIntervalLpEquicontinuous
      {g : Lp Y p (volume.restrict (Set.Ioo 0 T)) |
        ∃ f ∈ F, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ιB (f t) = ιY (g t)}) :
    IsIntervalLpEquicontinuous F := by
  obtain ⟨M, hM⟩ := hbdd
  set M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  rw [isIntervalLpEquicontinuous_def] at hecY ⊢
  intro ε hε
  set η : ℝ := ε / (4 * (M' + 1))
  have hη : 0 < η := by positivity
  obtain ⟨c, hc, hEhrling⟩ := hX.exists_norm_sub_le_mul_add_mul_norm ιB ιY hno_seq hη
  obtain ⟨δ, hδ, hδY⟩ := hecY (ε / (2 * c)) (by positivity)
  refine ⟨δ, hδ, fun h hh hlt f hf ↦ ?_⟩
  obtain ⟨g, hfg⟩ := hFY f hf
  have hg_mem_set : g ∈ {g : Lp Y p (volume.restrict (Set.Ioo 0 T)) |
      ∃ f ∈ F, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ιB (f t) = ιY (g t)} :=
    ⟨f, hf, hfg⟩
  let μT : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  let ν : Measure ℝ := volume.restrict (Set.Ioo 0 (T - h))
  have hmp := (measurePreserving_add_right (volume : Measure ℝ) h).restrict_preimage_emb
    (measurableEmbedding_addRight h) (Set.Ioo 0 T)
  have hmono_tr : ν ≤ volume.restrict ((· + h) ⁻¹' Set.Ioo 0 T) :=
    Measure.restrict_mono (mapsTo_add_Ioo_sub hh).subset_preimage le_rfl
  have hmono_id : ν ≤ μT := Measure.restrict_mono (Ioo_sub_subset_Ioo hh) le_rfl
  have hfX_id : ∀ᵐ t ∂ν, f t ∈ X := (hFX f hf).ae_mem.filter_mono (ae_mono hmono_id)
  have hfX_tr : ∀ᵐ t ∂ν, f (t + h) ∈ X := ae_comp_add_Ioo_sub hh (hFX f hf).ae_mem
  have hfg_id : ∀ᵐ t ∂ν, ιB (f t) = ιY (g t) := hfg.filter_mono (ae_mono hmono_id)
  have hfg_tr : ∀ᵐ t ∂ν, ιB (f (t + h)) = ιY (g (t + h)) := ae_comp_add_Ioo_sub hh hfg
  have hg_gauge : MemLp (fun t ↦ X.gauge (f t)) p μT := (hFX f hf).memLp_gauge
  have hfB_mem : MemLp (fun t ↦ f (t + h) - f t) p ν :=
    ((Lp.memLp f).comp_add_right_restrict_of_mapsTo (mapsTo_add_Ioo_sub hh)).sub
      ((Lp.memLp f).mono_measure hmono_id)
  let rhs' : ℝ → ℝ :=
    (η • fun t ↦ X.gauge (f (t + h)) + X.gauge (f t)) + c • fun t ↦ ‖g (t + h) - g t‖
  have hae_le : ∀ᵐ t ∂ν, ‖f (t + h) - f t‖ ≤ ‖rhs' t‖ := by
    filter_upwards [hfX_tr, hfX_id, hfg_tr, hfg_id] with t hx1 hx2 hy1 hy2
    dsimp only [rhs', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hrhs_nn : 0 ≤ η * (X.gauge (f (t + h)) + X.gauge (f t)) + c * ‖g (t + h) - g t‖ :=
      add_nonneg (mul_nonneg hη.le (add_nonneg (X.gauge_nonneg _) (X.gauge_nonneg _)))
        (mul_nonneg hc.le (norm_nonneg _))
    rw [Real.norm_of_nonneg hrhs_nn]
    exact hEhrling (f (t + h)) hx1 (f t) hx2 (g (t + h) - g t)
      (by rw [map_sub, map_sub, hy1, hy2])
  have hg_tot_le : eLpNorm (fun t ↦ X.gauge (f t)) p μT ≤ ENNReal.ofReal M' := by
    rw [← ENNReal.ofReal_toReal hg_gauge.eLpNorm_ne_top, ← lpGaugeNorm_def]
    exact ENNReal.ofReal_le_ofReal ((hM f hf).trans (le_max_left M 0))
  have hg1_le : eLpNorm (fun t ↦ X.gauge (f (t + h))) p ν ≤ ENNReal.ofReal M' :=
    ((eLpNorm_mono_measure _ hmono_tr).trans_eq
      (eLpNorm_comp_measurePreserving hg_gauge.aestronglyMeasurable hmp)).trans hg_tot_le
  have hg2_le : eLpNorm (fun t ↦ X.gauge (f t)) p ν ≤ ENNReal.ofReal M' :=
    (eLpNorm_mono_measure _ hmono_id).trans hg_tot_le
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hrhs_bound : eLpNorm rhs' p ν ≤
      ENNReal.ofReal η * (ENNReal.ofReal M' + ENNReal.ofReal M') +
        ENNReal.ofReal c * eLpNorm (fun t ↦ g (t + h) - g t) p ν := by
    have h1 : eLpNorm rhs' p ν ≤
        eLpNorm (η • fun t ↦ X.gauge (f (t + h)) + X.gauge (f t)) p ν +
          eLpNorm (c • fun t ↦ ‖g (t + h) - g t‖) p ν :=
      eLpNorm_add_le hp1
    have h2 : eLpNorm (η • fun t ↦ X.gauge (f (t + h)) + X.gauge (f t)) p ν ≤
        ENNReal.ofReal η * (ENNReal.ofReal M' + ENNReal.ofReal M') := by
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hη.le]
      have hadd_eq : (fun t ↦ X.gauge (f (t + h)) + X.gauge (f t)) =
          (fun t ↦ X.gauge (f (t + h))) + fun t ↦ X.gauge (f t) := rfl
      rw [hadd_eq]
      exact mul_le_mul_right ((eLpNorm_add_le hp1).trans (add_le_add hg1_le hg2_le)) _
    have h3 : eLpNorm (c • fun t ↦ ‖g (t + h) - g t‖) p ν =
        ENNReal.ofReal c * eLpNorm (fun t ↦ g (t + h) - g t) p ν := by
      have hgY_meas : AEStronglyMeasurable (fun t ↦ g (t + h) - g t) ν :=
        (((Lp.memLp g).comp_add_right_restrict_of_mapsTo (mapsTo_add_Ioo_sub hh)).sub
          ((Lp.memLp g).mono_measure hmono_id)).aestronglyMeasurable
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hc.le, eLpNorm_norm _ hgY_meas]
    exact h1.trans (add_le_add h2 h3.le)
  have hterm1 : ENNReal.ofReal η * (ENNReal.ofReal M' + ENNReal.ofReal M') <
      ENNReal.ofReal (ε / 2) := by
    rw [← ENNReal.ofReal_add hM'_nn hM'_nn, ← ENNReal.ofReal_mul hη.le]
    refine (ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).mpr ?_
    have hlt_M : η * (M' + M') < η * (2 * (M' + 1)) :=
      mul_lt_mul_of_pos_left (by linarith) hη
    have heq_ε : η * (2 * (M' + 1)) = ε / 2 := by
      dsimp only [η]
      field_simp [(by positivity : (0 : ℝ) < M' + 1).ne']
      ring
    linarith
  have hterm2 : ENNReal.ofReal c * eLpNorm (fun t ↦ g (t + h) - g t) p ν <
      ENNReal.ofReal (ε / 2) := by
    have hY_lt := hδY h hh hlt g hg_mem_set
    calc ENNReal.ofReal c * eLpNorm (fun t ↦ g (t + h) - g t) p ν
        < ENNReal.ofReal c * ENNReal.ofReal (ε / (2 * c)) :=
          ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top hY_lt
      _ = ENNReal.ofReal (ε / 2) := by
          rw [← ENNReal.ofReal_mul hc.le]
          congr 1
          field_simp [hc.ne']
  calc eLpNorm (fun t ↦ f (t + h) - f t) p ν
      ≤ eLpNorm rhs' p ν := eLpNorm_mono_ae hfB_mem.aestronglyMeasurable hae_le
    _ ≤ ENNReal.ofReal η * (ENNReal.ofReal M' + ENNReal.ofReal M') +
          ENNReal.ofReal c * eLpNorm (fun t ↦ g (t + h) - g t) p ν := hrhs_bound
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hterm1 hterm2
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- **Chen–Jüngel–Liu compactness theorem on bounded intervals `Lᵖ(0, T; B)`.** Let `B` be a Banach
space and `Y` be a normed space linearly mapped into a common real vector space `V` via
`ιB : B →ₗ[ℝ] V` and `ιY : Y →ₗ[ℝ] V`, and let `X` be a compactly gauged cone in `B`. Assume there
is no sequence in `B ∩ Y` converging in `Y` to `0` and in `B` to a nonzero vector. Let
`1 ≤ p < ∞`, `T : ℝ`, and `F ⊆ Lp B p (volume.restrict (Set.Ioo 0 T))` be a family lying in
`Lᵖ(0, T; X) ∩ Lᵖ(0, T; Y)` (so every `f ∈ F` belongs to `Lᵖ(0, T; X)` and agrees almost everywhere
on `(0, T)` in `V` with an element of `Lᵖ(0, T; Y)`). If `F` is bounded in `Lᵖ(0, T; X)` and the
corresponding `Y`-valued family `{g : Lᵖ(0, T; Y) | ∃ f ∈ F, ∀ᵐ t, ιB (f t) = ιY (g t)}` is
interval `Lᵖ`-equicontinuous in `Lᵖ(0, T; Y)`, then `F` is totally bounded in `Lᵖ(0, T; B)`. -/
theorem totallyBounded_interval_cjl {V B Y : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {T : ℝ}
    (ιB : B →ₗ[ℝ] V) (ιY : Y →ₗ[ℝ] V)
    {X : GaugedCone B} (hX : X.IsCompactlyGauged)
    (hno_seq : ∀ (wB : ℕ → B) (wY : ℕ → Y) (w : B),
      (∀ n, ιB (wB n) = ιY (wY n)) →
      Tendsto wY atTop (𝓝 0) →
      Tendsto wB atTop (𝓝 w) → w = 0)
    {F : Set (Lp B p (volume.restrict (Set.Ioo 0 T)))}
    (hFX : ∀ f ∈ F, MemLpCone X (f : ℝ → B) p (volume.restrict (Set.Ioo 0 T)))
    (hFY : ∀ f ∈ F, ∃ g : Lp Y p (volume.restrict (Set.Ioo 0 T)),
      ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ιB (f t) = ιY (g t))
    (hbdd : ∃ M : ℝ, ∀ f ∈ F,
      lpGaugeNorm X (f : ℝ → B) p (volume.restrict (Set.Ioo 0 T)) ≤ M)
    (hecY : IsIntervalLpEquicontinuous
      {g : Lp Y p (volume.restrict (Set.Ioo 0 T)) |
        ∃ f ∈ F, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ιB (f t) = ιY (g t)}) :
    TotallyBounded F :=
  totallyBounded_interval_of_compactlyGaugedCone hp hX hFX hbdd
    (isIntervalLpEquicontinuous_of_memLpCone_of_compatible ιB ιY hX hno_seq hFX hFY hbdd hecY)

end IntervalCompactness

/-! ### 3. Concrete Infinite-Dimensional Non-Vacuity Witness on `(0, 1)` -/

section ConcreteWitness

private abbrev μIoo : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

private lemma μIoo_univ : μIoo Set.univ = 1 := by
  simp [μIoo, Real.volume_Ioo]

private instance : IsFiniteMeasure μIoo :=
  ⟨by rw [μIoo_univ]; exact ENNReal.one_lt_top⟩

private def l2ToL1Ioo : Lp ℝ 2 μIoo →L[ℝ] Lp ℝ 1 μIoo :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ((Lp.memLp u).mono_exponent one_le_two).toLp (u : ℝ → ℝ)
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
    1
    (fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae (MemLp.coeFn_toLp ((Lp.memLp u).mono_exponent one_le_two))]
      have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two
        (Lp.aestronglyMeasurable u)
      rw [μIoo_univ, ENNReal.one_rpow, mul_one] at hle
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) hle)

private lemma subtype_l2ToL1Ioo (u : Lp ℝ 2 μIoo) :
    (Lp.LpSubmodule ℝ ℝ 1 μIoo).subtype (l2ToL1Ioo u) =
      (Lp.LpSubmodule ℝ ℝ 2 μIoo).subtype u := by
  apply AEEqFun.ext
  exact MemLp.coeFn_toLp ((Lp.memLp u).mono_exponent one_le_two)

private lemma norm_l2ToL1Ioo_le (u : Lp ℝ 2 μIoo) : ‖l2ToL1Ioo u‖ ≤ ‖u‖ :=
  (l2ToL1Ioo.le_opNorm u).trans
    (mul_le_of_le_one_left (norm_nonneg u) (LinearMap.mkContinuous_norm_le _ zero_le_one _))

private lemma memLp_id_μIoo : MemLp (fun t : ℝ ↦ t) 2 μIoo :=
  MemLp.of_bound aestronglyMeasurable_id 1 <| by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_of_pos ht.1]
    exact ht.2.le

private def linearTimeTraj (u : Lp ℝ 2 μIoo) : Lp (Lp ℝ 2 μIoo) 2 μIoo :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight u).compLp (memLp_id_μIoo.toLp fun t : ℝ ↦ t)

private lemma coeFn_linearTimeTraj (u : Lp ℝ 2 μIoo) :
    (linearTimeTraj u : ℝ → Lp ℝ 2 μIoo) =ᵐ[μIoo] fun t ↦ t • u := by
  filter_upwards [((ContinuousLinearMap.id ℝ ℝ).smulRight u).coeFn_compLp
    (memLp_id_μIoo.toLp fun t : ℝ ↦ t), memLp_id_μIoo.coeFn_toLp] with t ht1 ht2
  dsimp only [linearTimeTraj]
  rw [ht1, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, ht2]

private def sobolevLinearTrajectories : Set (Lp (Lp ℝ 2 μIoo) 2 μIoo) :=
  (fun w : TauCeti.W1p0 (volume : Measure ℝ) ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 ↦
    linearTimeTraj (TauCeti.W1p0.valueL w)) '' Metric.closedBall 0 1

private lemma gauge_linearTimeTraj_ae
    (w : TauCeti.W1p0 (volume : Measure ℝ) ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    (fun t : ℝ ↦ GaugedCone.w1p0Ioo.gauge (linearTimeTraj (TauCeti.W1p0.valueL w) t)) =ᵐ[μIoo]
      fun t ↦ t * ‖w‖ := by
  filter_upwards [coeFn_linearTimeTraj (TauCeti.W1p0.valueL w),
    ae_restrict_mem measurableSet_Ioo] with t ht htI
  rw [ht, GaugedCone.gauge_smul _ htI.1.le ((GaugedCone.mem_w1p0Ioo_iff _).mpr ⟨w, rfl⟩),
    GaugedCone.gauge_w1p0Ioo_apply]

private lemma memLpCone_sobolevLinearTrajectories :
    ∀ f ∈ sobolevLinearTrajectories,
      MemLpCone GaugedCone.w1p0Ioo (f : ℝ → Lp ℝ 2 μIoo) 2 μIoo := by
  rintro _ ⟨w, -, rfl⟩
  rw [memLpCone_def]
  refine ⟨Lp.aestronglyMeasurable _, ?_,
    (memLp_id_μIoo.mul_const ‖w‖).ae_eq (gauge_linearTimeTraj_ae w).symm⟩
  filter_upwards [coeFn_linearTimeTraj (TauCeti.W1p0.valueL w),
    ae_restrict_mem measurableSet_Ioo] with t ht htI
  rw [ht]
  exact GaugedCone.smul_mem _ htI.1.le ((GaugedCone.mem_w1p0Ioo_iff _).mpr ⟨w, rfl⟩)

private lemma lpGaugeNorm_sobolevLinearTrajectories_bdd :
    ∃ M : ℝ, ∀ f ∈ sobolevLinearTrajectories,
      lpGaugeNorm GaugedCone.w1p0Ioo (f : ℝ → Lp ℝ 2 μIoo) 2 μIoo ≤ M := by
  refine ⟨1, ?_⟩
  rintro _ ⟨w, hw_ball, rfl⟩
  have hw_le : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw_ball
  rw [lpGaugeNorm_def, eLpNorm_congr_ae (gauge_linearTimeTraj_ae w)]
  have hbnd := eLpNorm_le_of_ae_bound (μ := μIoo) (p := 2) (C := 1)
    (memLp_id_μIoo.mul_const ‖w‖).aestronglyMeasurable <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t htI
      rw [Real.norm_of_nonneg (mul_nonneg htI.1.le (norm_nonneg w))]
      nlinarith [htI.2, norm_nonneg w]
  have heLp : eLpNorm (fun t : ℝ ↦ t * ‖w‖) 2 μIoo ≤ ENNReal.ofReal 1 := by
    simpa only [μIoo_univ, ENNReal.one_rpow, one_mul] using hbnd
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one heLp

private lemma isIntervalLpEquicontinuous_l2ToL1Ioo_sobolevLinearTrajectories :
    IsIntervalLpEquicontinuous (l2ToL1Ioo.compLp '' sobolevLinearTrajectories) := by
  rw [isIntervalLpEquicontinuous_def]
  obtain ⟨C, hC, hCdom⟩ := GaugedCone.isCompactlyGauged_w1p0Ioo.exists_norm_le_mul_gauge
  intro ε hε
  refine ⟨ε / (C + 1), by positivity, ?_⟩
  rintro h hh hlt _ ⟨_, ⟨w, hw_ball, rfl⟩, rfl⟩
  have hw_le : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw_ball
  let u : Lp ℝ 2 μIoo := TauCeti.W1p0.valueL w
  have hu_norm : ‖l2ToL1Ioo u‖ ≤ C := by
    calc ‖l2ToL1Ioo u‖ ≤ ‖u‖ := norm_l2ToL1Ioo_le u
      _ ≤ C * GaugedCone.w1p0Ioo.gauge u :=
          hCdom u ((GaugedCone.mem_w1p0Ioo_iff u).mpr ⟨w, rfl⟩)
      _ = C * ‖w‖ := by rw [GaugedCone.gauge_w1p0Ioo_apply]
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hw_le hC
      _ = C := mul_one C
  let g : Lp (Lp ℝ 1 μIoo) 2 μIoo := l2ToL1Ioo.compLp (linearTimeTraj u)
  have hg_ae : (g : ℝ → Lp ℝ 1 μIoo) =ᵐ[μIoo] fun t ↦ t • l2ToL1Ioo u := by
    filter_upwards [l2ToL1Ioo.coeFn_compLp (linearTimeTraj u), coeFn_linearTimeTraj u] with
      t ht1 ht2
    rw [ht1, ht2, map_smul]
  let ν : Measure ℝ := volume.restrict (Set.Ioo 0 (1 - h))
  have hg_tr : ∀ᵐ t ∂ν, g (t + h) = (t + h) • l2ToL1Ioo u := ae_comp_add_Ioo_sub hh hg_ae
  have hg_id : ∀ᵐ t ∂ν, g t = t • l2ToL1Ioo u :=
    hg_ae.filter_mono (ae_mono (Measure.restrict_mono (Ioo_sub_subset_Ioo hh) le_rfl))
  have hg_inc_mem : MemLp (fun t ↦ g (t + h) - g t) 2 ν :=
    ((Lp.memLp g).comp_add_right_restrict_of_mapsTo (mapsTo_add_Ioo_sub hh)).sub
      ((Lp.memLp g).mono_measure (Measure.restrict_mono (Ioo_sub_subset_Ioo hh) le_rfl))
  have hν_le : ν Set.univ ≤ 1 := by
    calc ν Set.univ = volume (Set.Ioo 0 (1 - h)) := Measure.restrict_apply_univ _
      _ ≤ volume (Set.Ioo (0 : ℝ) 1) := measure_mono (Ioo_sub_subset_Ioo hh)
      _ = 1 := by simp [Real.volume_Ioo]
  have hinc_le : eLpNorm (fun t ↦ g (t + h) - g t) 2 ν ≤ ENNReal.ofReal (h * C) := by
    have hbnd := eLpNorm_le_of_ae_bound (μ := ν) (p := 2) (C := h * C)
      hg_inc_mem.aestronglyMeasurable <| by
        filter_upwards [hg_tr, hg_id] with t ht1 ht2
        rw [ht1, ht2, add_smul, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh.le]
        exact mul_le_mul_of_nonneg_left hu_norm hh.le
    calc eLpNorm (fun t ↦ g (t + h) - g t) 2 ν
        ≤ ν Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal (h * C) := hbnd
      _ ≤ 1 ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal (h * C) :=
          mul_le_mul_left (ENNReal.rpow_le_rpow hν_le (by positivity)) _
      _ = ENNReal.ofReal (h * C) := by rw [ENNReal.one_rpow, one_mul]
  have hlt_ε : h * C < ε := by
    calc h * C ≤ h * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) hh.le
      _ < ε / (C + 1) * (C + 1) := mul_lt_mul_of_pos_right hlt (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  exact hinc_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hlt_ε)

private lemma exists_mem_subinterval_of_ae {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {P : ℝ → Prop} (hP : ∀ᵐ t ∂μIoo, P t) :
    ∃ t ∈ Set.Ioo a b, P t := by
  have hne : μIoo (Set.Ioo a b) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo, Set.Ioo_inter_Ioo, max_eq_left ha,
      min_eq_left hb, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  by_contra hall
  push Not at hall
  exact hne (measure_mono_null (fun t ht ↦ hall t ht) (ae_iff.mp hP))

private lemma exists_nonconst_mem_sobolevLinearTrajectories :
    ∃ (u₀ : Lp ℝ 2 μIoo) (f₀ : Lp (Lp ℝ 2 μIoo) 2 μIoo),
      u₀ ∈ GaugedCone.w1p0Ioo ∧ u₀ ≠ 0 ∧
      f₀ ∈ sobolevLinearTrajectories ∧ f₀ ≠ 0 ∧
      (∀ᵐ t ∂μIoo, f₀ t = t • u₀) ∧
      (∀ c : Lp ℝ 2 μIoo, ¬ ((f₀ : ℝ → Lp ℝ 2 μIoo) =ᵐ[μIoo] fun _ ↦ c)) := by
  obtain ⟨uRaw, huRaw, huRaw0⟩ := GaugedCone.exists_nonzero_mem_w1p0Ioo
  obtain ⟨wRaw, rfl⟩ := (GaugedCone.mem_w1p0Ioo_iff uRaw).mp huRaw
  have hwRaw0 : wRaw ≠ 0 := fun h ↦ huRaw0 (by rw [h, map_zero])
  have hwRaw_pos : 0 < ‖wRaw‖ := norm_pos_iff.mpr hwRaw0
  let w₀ : TauCeti.W1p0 (volume : Measure ℝ) ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
    ‖wRaw‖⁻¹ • wRaw
  have hw₀_norm : ‖w₀‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwRaw_pos.le),
      inv_mul_cancel₀ hwRaw_pos.ne']
  let u₀ : Lp ℝ 2 μIoo := TauCeti.W1p0.valueL w₀
  have hu₀_mem : u₀ ∈ GaugedCone.w1p0Ioo := (GaugedCone.mem_w1p0Ioo_iff u₀).mpr ⟨w₀, rfl⟩
  have hu₀_ne : u₀ ≠ 0 := by
    dsimp only [u₀, w₀]
    rw [map_smul]
    exact smul_ne_zero (inv_ne_zero hwRaw_pos.ne') huRaw0
  let f₀ : Lp (Lp ℝ 2 μIoo) 2 μIoo := linearTimeTraj u₀
  have hf₀_mem : f₀ ∈ sobolevLinearTrajectories := ⟨w₀, mem_closedBall_zero_iff.mpr hw₀_norm, rfl⟩
  have hf₀_ae : (f₀ : ℝ → Lp ℝ 2 μIoo) =ᵐ[μIoo] fun t ↦ t • u₀ := coeFn_linearTimeTraj u₀
  have hf₀_nonconst : ∀ c : Lp ℝ 2 μIoo, ¬ ((f₀ : ℝ → Lp ℝ 2 μIoo) =ᵐ[μIoo] fun _ ↦ c) := by
    intro c hc
    have hae_eq : ∀ᵐ t ∂μIoo, t • u₀ = c := hf₀_ae.symm.trans hc
    obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ := exists_mem_subinterval_of_ae le_rfl
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hae_eq
    obtain ⟨t₂, ht₂_mem, ht₂_eq⟩ := exists_mem_subinterval_of_ae
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) le_rfl hae_eq
    have hsub_zero : (t₁ - t₂) • u₀ = 0 := by rw [sub_smul, ht₁_eq, ht₂_eq, sub_self]
    have ht_ne : t₁ - t₂ ≠ 0 := by linarith [ht₁_mem.2, ht₂_mem.1]
    exact hu₀_ne ((smul_eq_zero.mp hsub_zero).resolve_left ht_ne)
  have hf₀_ne : f₀ ≠ 0 := fun h0 ↦
    hf₀_nonconst 0 (by rw [h0]; exact Lp.coeFn_zero (Lp ℝ 2 μIoo) 2 μIoo)
  exact ⟨u₀, f₀, hu₀_mem, hu₀_ne, hf₀_mem, hf₀_ne, hf₀_ae, hf₀_nonconst⟩

/-- **Concrete infinite-dimensional witness for `totallyBounded_interval_cjl`.** Instantiating
`B = L²(0, 1)` and `Y = L¹(0, 1)` embedded as Banach subspaces of
`V = ℝ →ₘ[volume.restrict (0, 1)] ℝ` via their canonical `Lp.LpSubmodule` inclusions,
`X = GaugedCone.w1p0Ioo` (the Rellich–Kondrachov cone of `W^{1,2}_0(0, 1)` in `L²(0, 1)`), `T = 1`,
and `p = 2`, there exist a nonzero spatial profile `u₀ ∈ X`, a nontrivial family
`F ⊆ L²(0, 1; L²(0, 1))`, and a nonzero, non-constant time-dependent trajectory `f₀ ∈ F`
representing `t ↦ t • u₀` on `(0, 1)` such that `F` jointly satisfies every hypothesis of
`totallyBounded_interval_cjl` (and is therefore totally bounded in `L²(0, 1; L²(0, 1))`). -/
theorem exists_nontrivial_interval_cjl_witness :
    let μI : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    let V := ℝ →ₘ[μI] ℝ
    let B := Lp ℝ 2 μI
    let Y := Lp ℝ 1 μI
    let ιB : B →ₗ[ℝ] V := (Lp.LpSubmodule ℝ ℝ 2 μI).subtype
    let ιY : Y →ₗ[ℝ] V := (Lp.LpSubmodule ℝ ℝ 1 μI).subtype
    ∃ (F : Set (Lp B 2 μI)) (u₀ : B) (f₀ : Lp B 2 μI),
      u₀ ∈ GaugedCone.w1p0Ioo ∧ u₀ ≠ 0 ∧
      f₀ ∈ F ∧ f₀ ≠ 0 ∧
      (∀ᵐ t ∂μI, f₀ t = t • u₀) ∧
      (∀ c : B, ¬ ((f₀ : ℝ → B) =ᵐ[μI] fun _ ↦ c)) ∧
      Function.Injective ιB ∧
      Function.Injective ιY ∧
      GaugedCone.w1p0Ioo.IsCompactlyGauged ∧
      (∀ (wB : ℕ → B) (wY : ℕ → Y) (w : B),
        (∀ n, ιB (wB n) = ιY (wY n)) →
        Tendsto wY atTop (𝓝 0) →
        Tendsto wB atTop (𝓝 w) → w = 0) ∧
      (∀ f ∈ F, MemLpCone GaugedCone.w1p0Ioo (f : ℝ → B) 2 μI) ∧
      (∀ f ∈ F, ∃ g : Lp Y 2 μI, ∀ᵐ t ∂μI, ιB (f t) = ιY (g t)) ∧
      (∃ M : ℝ, ∀ f ∈ F, lpGaugeNorm GaugedCone.w1p0Ioo (f : ℝ → B) 2 μI ≤ M) ∧
      IsIntervalLpEquicontinuous
        {g : Lp Y 2 μI | ∃ f ∈ F, ∀ᵐ t ∂μI, ιB (f t) = ιY (g t)} ∧
      TotallyBounded F := by
  intro μI V B Y ιB ιY
  have hιB_inj : Function.Injective ιB := (Lp.LpSubmodule ℝ ℝ 2 μIoo).injective_subtype
  have hιY_inj : Function.Injective ιY := (Lp.LpSubmodule ℝ ℝ 1 μIoo).injective_subtype
  have hno_seq : ∀ (wB : ℕ → B) (wY : ℕ → Y) (w : B),
      (∀ n, ιB (wB n) = ιY (wY n)) →
      Tendsto wY atTop (𝓝 0) →
      Tendsto wB atTop (𝓝 w) → w = 0 := by
    intro wB wY w heq hwY hwB
    have heqY : ∀ n, l2ToL1Ioo (wB n) = wY n :=
      fun n ↦ hιY_inj ((subtype_l2ToL1Ioo (wB n)).trans (heq n))
    have hjw : Tendsto (fun n ↦ l2ToL1Ioo (wB n)) atTop (𝓝 (l2ToL1Ioo w)) :=
      (l2ToL1Ioo.continuous.tendsto w).comp hwB
    have hjw0 : Tendsto (fun n ↦ l2ToL1Ioo (wB n)) atTop (𝓝 0) := by rwa [funext heqY]
    have hj0 : l2ToL1Ioo w = 0 := tendsto_nhds_unique hjw hjw0
    exact hιB_inj ((subtype_l2ToL1Ioo w).symm.trans (by
      change ιY (l2ToL1Ioo w) = ιB 0
      rw [hj0, map_zero, map_zero]))
  have hFY : ∀ f ∈ sobolevLinearTrajectories, ∃ g : Lp Y 2 μI, ∀ᵐ t ∂μI, ιB (f t) = ιY (g t) :=
    fun f _ ↦ ⟨l2ToL1Ioo.compLp f,
      (l2ToL1Ioo.coeFn_compLp f).mono fun t ht ↦ by
        rw [ht]
        exact (subtype_l2ToL1Ioo (f t)).symm⟩
  have hGY_eq :
      {g : Lp Y 2 μI | ∃ f ∈ sobolevLinearTrajectories, ∀ᵐ t ∂μI, ιB (f t) = ιY (g t)} =
        l2ToL1Ioo.compLp '' sobolevLinearTrajectories := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨f, hf, hfg⟩
      refine ⟨f, hf, ?_⟩
      ext1
      filter_upwards [l2ToL1Ioo.coeFn_compLp f, hfg] with t ht1 ht2
      exact hιY_inj (by
        rw [ht1]
        exact (subtype_l2ToL1Ioo (f t)).trans ht2)
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f, hf, (l2ToL1Ioo.coeFn_compLp f).mono fun t ht ↦ by
        rw [ht]
        exact (subtype_l2ToL1Ioo (f t)).symm⟩
  have hecY : IsIntervalLpEquicontinuous
      {g : Lp Y 2 μI | ∃ f ∈ sobolevLinearTrajectories, ∀ᵐ t ∂μI, ιB (f t) = ιY (g t)} := by
    rw [hGY_eq]
    exact isIntervalLpEquicontinuous_l2ToL1Ioo_sobolevLinearTrajectories
  have hF_tb : TotallyBounded sobolevLinearTrajectories :=
    totallyBounded_interval_cjl (by norm_num) ιB ιY GaugedCone.isCompactlyGauged_w1p0Ioo
      hno_seq memLpCone_sobolevLinearTrajectories hFY lpGaugeNorm_sobolevLinearTrajectories_bdd
      hecY
  obtain ⟨u₀, f₀, hu₀_mem, hu₀_ne, hf₀_mem, hf₀_ne, hf₀_ae, hf₀_nonconst⟩ :=
    exists_nonconst_mem_sobolevLinearTrajectories
  exact ⟨sobolevLinearTrajectories, u₀, f₀, hu₀_mem, hu₀_ne, hf₀_mem, hf₀_ne, hf₀_ae,
    hf₀_nonconst, hιB_inj, hιY_inj, GaugedCone.isCompactlyGauged_w1p0Ioo, hno_seq,
    memLpCone_sobolevLinearTrajectories, hFY, lpGaugeNorm_sobolevLinearTrajectories_bdd,
    hecY, hF_tb⟩

end ConcreteWitness

end Papers.arxiv_2402_07308
