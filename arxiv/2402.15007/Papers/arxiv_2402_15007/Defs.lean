module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Schmidt, "Explicit bounds for a
   Gaussian decomposition Lemma of Sellke", arXiv:2402.15007, https://arxiv.org/abs/2402.15007.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Definitions for Explicit Bounds on Sellke's Gaussian Decomposition (`arXiv:2402.15007`)

Core definitions and basic API lemmas for Tobias Schmidt's note
*"Explicit bounds for a Gaussian decomposition Lemma of Sellke"* (`arXiv:2402.15007`):
measure dilation `μ^{× n}`, symmetric non-negative quasi-concave functions, the Gaussian
domination relation `ν ⪯ μ`, and the `C^2` cutoff specification used in Lemma 1.

## Main declarations

- `Papers.arxiv_2402_15007.measureDilate`: the dilated measure `μ^{× r}(B) = μ(B / r)` modeled
  as the pushforward `μ.map (fun x ↦ r • x)`.
- `Papers.arxiv_2402_15007.IsSymmetricQuasiconcaveNonneg`: predicate for non-negative, centrally
  symmetric (`f (-x) = f x`), quasi-concave functions `Ω → ℝ`.
- `Papers.arxiv_2402_15007.IsFiniteProdSymmetricQuasiconcave`: predicate for finite products of
  non-negative, symmetric quasi-concave functions.
- `Papers.arxiv_2402_15007.IsBoundedLimFiniteProdSymmetricQuasiconcave`: predicate for uniformly
  bounded pointwise limits of finite products of non-negative, symmetric quasi-concave functions.
- `Papers.arxiv_2402_15007.GaussianDominated`: the Gaussian domination relation `ν ⪯ μ` on
  probability measures.
- `Papers.arxiv_2402_15007.IsSmoothCutoff`: specification of the `C^2` cutoff function `σ` in
  the proof of Lemma 1.

## Source correspondence

- Measure dilation `μ^{× n}(B) := μ(B / n)`: `main.tex` (L57–L58).
- Gaussian domination `ν ⪯ μ`: `main.tex` (L53–L55).
- `C^2` cutoff `σ`: `main.tex` (L125–L132).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_15007

open MeasureTheory Filter Topology
open scoped ENNReal Pointwise

/-! ### Measure dilation -/

/-- The `r`-dilated measure `μ^{× r}` on `Ω`, defined as the pushforward `μ.map (fun x ↦ r • x)`.
For `r ≠ 0` and measurable `B`, `measureDilate μ r B = μ (r⁻¹ • B) = μ (B / r)`. -/
noncomputable def measureDilate {Ω : Type*} [MeasurableSpace Ω] [SMul ℝ Ω]
    (μ : Measure Ω) (r : ℝ) : Measure Ω :=
  μ.map (fun x ↦ r • x)

lemma measureDilate_def {Ω : Type*} [MeasurableSpace Ω] [SMul ℝ Ω]
    (μ : Measure Ω) (r : ℝ) :
    measureDilate μ r = μ.map (fun x ↦ r • x) := by
  rfl

@[simp]
lemma measureDilate_apply {Ω : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) (r : ℝ)
    {B : Set Ω} (hB : MeasurableSet B) :
    measureDilate μ r B = μ ((fun x ↦ r • x) ⁻¹' B) :=
  Measure.map_apply (continuous_const_smul r).measurable hB

lemma measureDilate_apply_inv_smul {Ω : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) {r : ℝ} (hr : r ≠ 0)
    {B : Set Ω} (hB : MeasurableSet B) :
    measureDilate μ r B = μ (r⁻¹ • B) := by
  rw [measureDilate_apply μ r hB]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hr), inv_inv]

instance isProbabilityMeasure_measureDilate {Ω : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (r : ℝ) :
    IsProbabilityMeasure (measureDilate μ r) :=
  ⟨by rw [measureDilate_apply μ r MeasurableSet.univ]; simp⟩

lemma measureDilate_map_linearMap {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup Ω] [NormedSpace ℝ Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure E) (T : E →L[ℝ] Ω) (r : ℝ) :
    measureDilate (μ.map T) r = (measureDilate μ r).map T := by
  rw [measureDilate_def, measureDilate_def,
    Measure.map_map (continuous_const_smul r).measurable T.continuous.measurable,
    Measure.map_map T.continuous.measurable (continuous_const_smul r).measurable]
  congr 1
  ext x
  simp [map_smul]

/-! ### Symmetric quasi-concave functions and Gaussian domination -/

/-- A function `f : Ω → ℝ` is non-negative, centrally symmetric (`f (-x) = f x`), and
quasi-concave on `Set.univ`. -/
def IsSymmetricQuasiconcaveNonneg {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] (f : Ω → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ (∀ x, f (-x) = f x) ∧ QuasiconcaveOn ℝ Set.univ f

lemma isSymmetricQuasiconcaveNonneg_iff {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] (f : Ω → ℝ) :
    IsSymmetricQuasiconcaveNonneg f ↔
      (∀ x, 0 ≤ f x) ∧ (∀ x, f (-x) = f x) ∧ QuasiconcaveOn ℝ Set.univ f := by
  rfl

lemma IsSymmetricQuasiconcaveNonneg.nonneg {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω]
    {f : Ω → ℝ} (hf : IsSymmetricQuasiconcaveNonneg f) (x : Ω) : 0 ≤ f x :=
  hf.1 x

lemma IsSymmetricQuasiconcaveNonneg.neg {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω]
    {f : Ω → ℝ} (hf : IsSymmetricQuasiconcaveNonneg f) (x : Ω) : f (-x) = f x :=
  hf.2.1 x

lemma IsSymmetricQuasiconcaveNonneg.quasiconcaveOn {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω]
    {f : Ω → ℝ} (hf : IsSymmetricQuasiconcaveNonneg f) : QuasiconcaveOn ℝ Set.univ f :=
  hf.2.2

lemma IsSymmetricQuasiconcaveNonneg.const_mul {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω]
    {f : Ω → ℝ} (hf : IsSymmetricQuasiconcaveNonneg f) {c : ℝ} (hc : 0 ≤ c) :
    IsSymmetricQuasiconcaveNonneg (fun x ↦ c * f x) := by
  refine ⟨fun x ↦ mul_nonneg hc (hf.nonneg x), fun x ↦ by simp [hf.neg x], ?_⟩
  exact hf.quasiconcaveOn.monotone_comp (fun _ _ hab ↦ mul_le_mul_of_nonneg_left hab hc)

lemma IsSymmetricQuasiconcaveNonneg.comp_linearMap {E Ω : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup Ω] [Module ℝ Ω] {f : Ω → ℝ} (hf : IsSymmetricQuasiconcaveNonneg f)
    (T : E →ₗ[ℝ] Ω) :
    IsSymmetricQuasiconcaveNonneg (fun x ↦ f (T x)) := by
  refine ⟨fun x ↦ hf.nonneg (T x), fun x ↦ by simp [hf.neg (T x)], ?_⟩
  have hq := hf.quasiconcaveOn
  rw [quasiconcaveOn_iff_min_le] at hq ⊢
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hxy := hq.2 (Set.mem_univ (T x)) (Set.mem_univ (T y)) ha hb hab
  simpa [map_add, map_smul] using hxy

lemma IsSymmetricQuasiconcaveNonneg.of_antitone_comp_convex {Ω : Type*} [AddCommGroup Ω]
    [Module ℝ Ω] {h : Ω → ℝ} {φ : ℝ → ℝ} (hh : ConvexOn ℝ Set.univ h)
    (hsym : ∀ x, h (-x) = h x) (hh_nonneg : ∀ x, 0 ≤ h x)
    (hφ_anti : AntitoneOn φ (Set.Ici 0)) (hφ_nonneg : ∀ t ≥ 0, 0 ≤ φ t) :
    IsSymmetricQuasiconcaveNonneg (fun x ↦ φ (h x)) := by
  refine ⟨fun x ↦ hφ_nonneg (h x) (hh_nonneg x), fun x ↦ by simp [hsym x], ?_⟩
  rw [quasiconcaveOn_iff_min_le]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hconv : h (a • x + b • y) ≤ a * h x + b * h y := by
    simpa [smul_eq_mul] using hh.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hle_max : h (a • x + b • y) ≤ max (h x) (h y) := by
    refine hconv.trans ?_
    calc
      a * h x + b * h y ≤ a * max (h x) (h y) + b * max (h x) (h y) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
      _ = (a + b) * max (h x) (h y) := by ring
      _ = max (h x) (h y) := by rw [hab, one_mul]
  have h0 : 0 ≤ h (a • x + b • y) := hh_nonneg _
  have hmax0 : 0 ≤ max (h x) (h y) := le_trans h0 hle_max
  have hanti : φ (max (h x) (h y)) ≤ φ (h (a • x + b • y)) := hφ_anti h0 hmax0 hle_max
  rcases le_total (h x) (h y) with hxy | hyx
  · rw [max_eq_right hxy] at hanti
    exact (min_le_right _ _).trans hanti
  · rw [max_eq_left hyx] at hanti
    exact (min_le_left _ _).trans hanti

/-- A function `g : Ω → ℝ` is a finite product of non-negative, symmetric quasi-concave
functions. -/
def IsFiniteProdSymmetricQuasiconcave {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω]
    (g : Ω → ℝ) : Prop :=
  ∃ (n : ℕ) (f : Fin n → Ω → ℝ),
    (∀ i, IsSymmetricQuasiconcaveNonneg (f i)) ∧ g = fun x ↦ ∏ i, f i x

lemma IsSymmetricQuasiconcaveNonneg.toFiniteProd {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω]
    {g : Ω → ℝ} (hg : IsSymmetricQuasiconcaveNonneg g) :
    IsFiniteProdSymmetricQuasiconcave g :=
  ⟨1, fun _ ↦ g, fun _ ↦ hg, by ext x; simp⟩

lemma IsFiniteProdSymmetricQuasiconcave.nonneg {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω]
    {g : Ω → ℝ} (hg : IsFiniteProdSymmetricQuasiconcave g) (x : Ω) : 0 ≤ g x := by
  rcases hg with ⟨n, f, hf, rfl⟩
  exact Finset.prod_nonneg fun i _ ↦ (hf i).nonneg x

lemma IsFiniteProdSymmetricQuasiconcave.comp_linearMap {E Ω : Type*} [AddCommGroup E]
    [Module ℝ E] [AddCommGroup Ω] [Module ℝ Ω] {g : Ω → ℝ}
    (hg : IsFiniteProdSymmetricQuasiconcave g) (T : E →ₗ[ℝ] Ω) :
    IsFiniteProdSymmetricQuasiconcave (fun x ↦ g (T x)) := by
  rcases hg with ⟨n, f, hf, rfl⟩
  exact ⟨n, fun i x ↦ f i (T x), fun i ↦ (hf i).comp_linearMap T, rfl⟩

/-- A function `g : Ω → ℝ` is a uniformly bounded pointwise limit of finite products of
non-negative, symmetric quasi-concave functions. -/
def IsBoundedLimFiniteProdSymmetricQuasiconcave {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω]
    (g : Ω → ℝ) : Prop :=
  ∃ (seq : ℕ → Ω → ℝ) (M : ℝ),
    (∀ k, IsFiniteProdSymmetricQuasiconcave (seq k)) ∧
    (∀ k x, |seq k x| ≤ M) ∧
    ∀ x, Tendsto (fun k ↦ seq k x) atTop (𝓝 (g x))

lemma IsFiniteProdSymmetricQuasiconcave.toBoundedLim {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω]
    {g : Ω → ℝ} (hg : IsFiniteProdSymmetricQuasiconcave g) {M : ℝ} (hM : ∀ x, |g x| ≤ M) :
    IsBoundedLimFiniteProdSymmetricQuasiconcave g :=
  ⟨fun _ ↦ g, M, fun _ ↦ hg, fun _ x ↦ hM x, fun _ ↦ tendsto_const_nhds⟩

lemma IsBoundedLimFiniteProdSymmetricQuasiconcave.comp_linearMap {E Ω : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup Ω] [Module ℝ Ω] {g : Ω → ℝ}
    (hg : IsBoundedLimFiniteProdSymmetricQuasiconcave g) (T : E →ₗ[ℝ] Ω) :
    IsBoundedLimFiniteProdSymmetricQuasiconcave (fun x ↦ g (T x)) := by
  rcases hg with ⟨seq, M, hseq, hM, ht⟩
  exact ⟨fun k x ↦ seq k (T x), M, fun k ↦ (hseq k).comp_linearMap T,
    fun k x ↦ hM k (T x), fun x ↦ ht (T x)⟩

/-- Gaussian domination `ν ⪯ μ` (`arXiv:2402.15007`, L53–L55): `ν` has measurable density `g ≥ 0`
with respect to `μ`, where `g` is a finite product of non-negative, symmetric quasi-concave
functions or a uniformly bounded limit of such functions. -/
def GaussianDominated {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] [MeasurableSpace Ω]
    (ν μ : Measure Ω) : Prop :=
  ∃ g : Ω → ℝ,
    Measurable g ∧
    (∀ x, 0 ≤ g x) ∧
    ν = μ.withDensity (fun x ↦ ENNReal.ofReal (g x)) ∧
    IsBoundedLimFiniteProdSymmetricQuasiconcave g

lemma gaussianDominated_iff {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] [MeasurableSpace Ω]
    (ν μ : Measure Ω) :
    GaussianDominated ν μ ↔
      ∃ g : Ω → ℝ,
        Measurable g ∧
        (∀ x, 0 ≤ g x) ∧
        ν = μ.withDensity (fun x ↦ ENNReal.ofReal (g x)) ∧
        IsBoundedLimFiniteProdSymmetricQuasiconcave g := by
  rfl

lemma IsSymmetricQuasiconcaveNonneg.toGaussianDominated {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω]
    [MeasurableSpace Ω] {ν μ : Measure Ω} {g : Ω → ℝ}
    (hg : IsSymmetricQuasiconcaveNonneg g) (hg_meas : Measurable g) {M : ℝ} (hM : ∀ x, g x ≤ M)
    (hν : ν = μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) :
    GaussianDominated ν μ :=
  ⟨g, hg_meas, hg.nonneg, hν, hg.toFiniteProd.toBoundedLim fun x ↦ by
    rw [abs_of_nonneg (hg.nonneg x)]
    exact hM x⟩

lemma GaussianDominated.map_of_leftInverse {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup Ω] [NormedSpace ℝ Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {ν₀ μ₀ : Measure E}
    (hdom : GaussianDominated ν₀ μ₀) (T : E →L[ℝ] Ω) (P : Ω →L[ℝ] E)
    (hPT : ∀ x, P (T x) = x) :
    GaussianDominated (ν₀.map T) (μ₀.map T) := by
  rcases hdom with ⟨g₀, hg₀_meas, hg₀_nonneg, hν₀, hlim⟩
  have hg_meas : Measurable (fun y ↦ g₀ (P y)) := hg₀_meas.comp P.continuous.measurable
  refine ⟨fun y ↦ g₀ (P y), hg_meas, fun y ↦ hg₀_nonneg (P y), ?_,
    hlim.comp_linearMap P.toLinearMap⟩
  ext B hB
  have hT_meas : Measurable T := T.continuous.measurable
  rw [Measure.map_apply hT_meas hB,
    withDensity_apply _ hB,
    setLIntegral_map (f := fun y ↦ ENNReal.ofReal (g₀ (P y))) hB
      (ENNReal.measurable_ofReal.comp hg_meas) hT_meas,
    hν₀, withDensity_apply _ (hT_meas hB)]
  exact setLIntegral_congr_fun (hT_meas hB) fun x _ ↦ by simp [hPT x]

/-! ### `C^2` cutoff specification -/

/-- Specification of the `C^2` cutoff function `σ : ℝ → ℝ` used in the proof of Lemma 1
(`arXiv:2402.15007`, L125–L132). -/
def IsSmoothCutoff (R C : ℝ) (σ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 σ ∧
  AntitoneOn σ (Set.Ici 0) ∧
  (∀ x, x ≤ 1 → σ x = R ^ 2) ∧
  (∀ x, 3 * C * R ≤ x → σ x = 0) ∧
  (∀ x, 1 ≤ x → |deriv σ x| ≤ (x - 1) / C) ∧
  (∀ x, 0 ≤ x → |iteratedDeriv 2 σ x| ≤ 1 / C)

lemma isSmoothCutoff_iff (R C : ℝ) (σ : ℝ → ℝ) :
    IsSmoothCutoff R C σ ↔
      ContDiff ℝ 2 σ ∧
      AntitoneOn σ (Set.Ici 0) ∧
      (∀ x, x ≤ 1 → σ x = R ^ 2) ∧
      (∀ x, 3 * C * R ≤ x → σ x = 0) ∧
      (∀ x, 1 ≤ x → |deriv σ x| ≤ (x - 1) / C) ∧
      (∀ x, 0 ≤ x → |iteratedDeriv 2 σ x| ≤ 1 / C) := by
  rfl

lemma IsSmoothCutoff.contDiff {R C : ℝ} {σ : ℝ → ℝ} (hσ : IsSmoothCutoff R C σ) :
    ContDiff ℝ 2 σ :=
  hσ.1

lemma IsSmoothCutoff.antitoneOn {R C : ℝ} {σ : ℝ → ℝ} (hσ : IsSmoothCutoff R C σ) :
    AntitoneOn σ (Set.Ici 0) :=
  hσ.2.1

lemma IsSmoothCutoff.eq_sq_of_le_one {R C : ℝ} {σ : ℝ → ℝ} (hσ : IsSmoothCutoff R C σ)
    {x : ℝ} (hx : x ≤ 1) : σ x = R ^ 2 :=
  hσ.2.2.1 x hx

lemma IsSmoothCutoff.eq_zero_of_ge {R C : ℝ} {σ : ℝ → ℝ} (hσ : IsSmoothCutoff R C σ)
    {x : ℝ} (hx : 3 * C * R ≤ x) : σ x = 0 :=
  hσ.2.2.2.1 x hx

lemma IsSmoothCutoff.abs_deriv_le {R C : ℝ} {σ : ℝ → ℝ} (hσ : IsSmoothCutoff R C σ)
    {x : ℝ} (hx : 1 ≤ x) : |deriv σ x| ≤ (x - 1) / C :=
  hσ.2.2.2.2.1 x hx

lemma IsSmoothCutoff.abs_iteratedDeriv_two_le {R C : ℝ} {σ : ℝ → ℝ} (hσ : IsSmoothCutoff R C σ)
    {x : ℝ} (hx : 0 ≤ x) : |iteratedDeriv 2 σ x| ≤ 1 / C :=
  hσ.2.2.2.2.2 x hx

lemma IsSmoothCutoff.nonneg_of_nonneg {R C : ℝ} {σ : ℝ → ℝ} (hσ : IsSmoothCutoff R C σ)
    (hCR : 0 ≤ 3 * C * R) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ σ x := by
  rcases le_total x (3 * C * R) with hle | hge
  · rw [← hσ.eq_zero_of_ge (le_refl _)]
    exact hσ.antitoneOn hx hCR hle
  · rw [hσ.eq_zero_of_ge hge]

lemma IsSmoothCutoff.le_sq_of_nonneg {R C : ℝ} {σ : ℝ → ℝ} (hσ : IsSmoothCutoff R C σ)
    {x : ℝ} (hx : 0 ≤ x) : σ x ≤ R ^ 2 := by
  rw [← hσ.eq_sq_of_le_one zero_le_one]
  exact hσ.antitoneOn le_rfl hx hx

end Papers.arxiv_2402_15007
