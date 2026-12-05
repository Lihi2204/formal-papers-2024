module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Didier Henrion, Alessandro Rudi, "Solving
   Moment and Polynomial Optimization Problems on Sobolev Spaces", arXiv:2401.07734v3,
   https://arxiv.org/abs/2401.07734, DOI: https://doi.org/10.1137/24m163133x. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07734.FourierEmbedding

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Solution Recovery (Proposition 11) and Source Discrepancy Witnesses

Formalization of Section 6 (`\label{sec:recover}`, Proposition 11) of Didier Henrion and
Alessandro Rudi, *Solving Moment and Polynomial Optimization Problems on Sobolev Spaces*,
arXiv:2401.07734v3 (`sobolevmoments-arxiv3.tex`), together with
three compiling counterexamples documenting source discrepancies.

## Main declarations

* `Papers.arxiv_2401_07734.hermitianPolySubalgebra`: the real subalgebra of continuous
  real-valued functions on `fourierEllipsoidReal n m` represented by complex Fourier polynomials.
* `Papers.arxiv_2401_07734.hermitianPolySubalgebra_separatesPoints`,
  `Papers.arxiv_2401_07734.hermitianPolySubalgebra_dense`: point separation and
  Stone–Weierstrass uniform density in `C(fourierEllipsoidReal n m, ℝ)` for `1 ≤ m`.
* `Papers.arxiv_2401_07734.fourierMeasure_eq_of_moments_eq`: determinacy of finite Borel
  measures supported on `fourierEllipsoidReal n m` (`1 ≤ m`) from their infinite moment sequence.
* `Papers.arxiv_2401_07734.sobolevMeasure_eq_of_moments_eq`: **Proposition 11**, determinacy
  of finite Borel measures supported on `sobolevBallReal n m` (`1 ≤ m`) from their infinite
  Sobolev moment sequence.
* `Papers.arxiv_2401_07734.exists_distinct_complex_measures_same_moments`: counterexample
  showing that holomorphic monomial moments alone do not determine finite Borel measures on the
  complex Sobolev ball `sobolevBall 1 1`.
* `Papers.arxiv_2401_07734.propOne_exact_equality_counterexample`: counterexample showing that
  the classical derivative norm squared and the weighted Fourier norm squared in Proposition 1
  are equivalent but not equal for `n = 1, m = 1`.
* `Papers.arxiv_2401_07734.propTwo_omitted_square_counterexample`: counterexample showing that
  the omitted square on `‖c‖` in Proposition 2 fails at `c = 2 • e₀`.

## Source correspondence

* Section 6 (`\label{sec:recover}`, Proposition 11, lines 556–580):
  `hermitianPolySubalgebra`, `hermitianPolySubalgebra_dense`,
  `fourierMeasure_eq_of_moments_eq`, `sobolevMeasure_eq_of_moments_eq`.
* Section 3 (`\label{sec:fourier}`, Proposition 1, lines 145–149):
  `propOne_exact_equality_counterexample`.

All proofs use standard Lean axioms.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology
open scoped ENNReal

namespace Papers.arxiv_2401_07734

/-! ### 1. Hermitian Fourier Polynomials and Stone–Weierstrass Density -/

section StoneWeierstrass

private def mulSobolevPoly {n : ℕ} (p q : SobolevPoly n) : SobolevPoly n :=
  p.sum fun a z ↦ q.sum fun b w ↦ Finsupp.single (a + b) (z * w)

private theorem evalFourierPoly_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → SobolevPoly n) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) :
    evalFourierPoly (∑ i ∈ s, g i) c = ∑ i ∈ s, evalFourierPoly (g i) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, evalFourierPoly_add, ih, Finset.sum_insert hi]

private theorem evalFourierPoly_eq_sum {n : ℕ} (p : SobolevPoly n)
    (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) :
    evalFourierPoly p c = ∑ a ∈ p.support, p a * fourierMonomial a c := by
  classical
  have hp : p = ∑ a ∈ p.support, Finsupp.single a (p a) := (Finsupp.sum_single p).symm
  conv_lhs => rw [hp]
  rw [evalFourierPoly_finset_sum]
  exact Finset.sum_congr rfl fun a _ ↦ evalFourierPoly_single a (p a) c

private theorem evalFourierPoly_mulSobolevPoly {n : ℕ} (p q : SobolevPoly n)
    (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) :
    evalFourierPoly (mulSobolevPoly p q) c = evalFourierPoly p c * evalFourierPoly q c := by
  classical
  simp only [mulSobolevPoly, Finsupp.sum, evalFourierPoly_finset_sum, evalFourierPoly_single,
    fourierMonomial_add]
  have hterm : ∀ a ∈ p.support, ∀ b ∈ q.support,
      p a * q b * (fourierMonomial a c * fourierMonomial b c) =
        (p a * fourierMonomial a c) * (q b * fourierMonomial b c) := fun _ _ _ _ ↦ by ring
  trans ∑ a ∈ p.support, ∑ b ∈ q.support,
      (p a * fourierMonomial a c) * (q b * fourierMonomial b c)
  · refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ hterm a ha b hb
  · rw [← Finset.sum_mul_sum, ← evalFourierPoly_eq_sum, ← evalFourierPoly_eq_sum]

/-- The `ℝ`-subalgebra of `C(fourierEllipsoidReal n m, ℝ)` consisting of continuous real-valued
functions agreeing on `fourierEllipsoidReal n m` with a complex Sobolev Fourier polynomial. -/
def hermitianPolySubalgebra (n m : ℕ) : Subalgebra ℝ C(fourierEllipsoidReal n m, ℝ) where
  carrier := {f : C(fourierEllipsoidReal n m, ℝ) | ∃ p : SobolevPoly n,
    ∀ c : fourierEllipsoidReal n m,
      (f c : ℂ) = evalFourierPoly p (c.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)}
  mul_mem' := by
    rintro f g ⟨p, hp⟩ ⟨q, hq⟩
    refine ⟨mulSobolevPoly p q, fun c ↦ ?_⟩
    rw [ContinuousMap.mul_apply, Complex.ofReal_mul, hp c, hq c, evalFourierPoly_mulSobolevPoly]
  one_mem' := ⟨Finsupp.single 0 1, fun c ↦ by simp⟩
  add_mem' := by
    rintro f g ⟨p, hp⟩ ⟨q, hq⟩
    refine ⟨p + q, fun c ↦ ?_⟩
    rw [ContinuousMap.add_apply, Complex.ofReal_add, hp c, hq c, evalFourierPoly_add]
  zero_mem' := ⟨0, fun c ↦ by simp⟩
  algebraMap_mem' r := ⟨Finsupp.single 0 (r : ℂ), fun c ↦ by simp⟩

theorem mem_hermitianPolySubalgebra_iff {n m : ℕ} {f : C(fourierEllipsoidReal n m, ℝ)} :
    f ∈ hermitianPolySubalgebra n m ↔
      ∃ p : SobolevPoly n, ∀ c : fourierEllipsoidReal n m,
        (f c : ℂ) = evalFourierPoly p (c.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) :=
  Iff.rfl

private def coordReMap (n m : ℕ) (a : Fin n → ℤ) : C(fourierEllipsoidReal n m, ℝ) where
  toFun c := ((c.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a).re
  continuous_toFun := Complex.continuous_re.comp <|
    (lp.evalCLM ℂ (fun _ : Fin n → ℤ ↦ ℂ) 2 a).continuous.comp <|
      continuous_subtype_val.comp continuous_subtype_val

private def coordImMap (n m : ℕ) (a : Fin n → ℤ) : C(fourierEllipsoidReal n m, ℝ) where
  toFun c := ((c.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a).im
  continuous_toFun := Complex.continuous_im.comp <|
    (lp.evalCLM ℂ (fun _ : Fin n → ℤ ↦ ℂ) 2 a).continuous.comp <|
      continuous_subtype_val.comp continuous_subtype_val

private theorem coordReMap_mem (n m : ℕ) (a : Fin n → ℤ) :
    coordReMap n m a ∈ hermitianPolySubalgebra n m := by
  refine ⟨Finsupp.single {a} ((2 : ℂ)⁻¹) + Finsupp.single {-a} ((2 : ℂ)⁻¹), fun c ↦ ?_⟩
  simp only [coordReMap, ContinuousMap.coe_mk, evalFourierPoly_add, evalFourierPoly_single,
    fourierMonomial_singleton, LpReal.coeff_neg_eq_star, star_def]
  set z : ℂ := (c.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a
  apply Complex.ext <;> simp [z]; ring

private theorem coordImMap_mem (n m : ℕ) (a : Fin n → ℤ) :
    coordImMap n m a ∈ hermitianPolySubalgebra n m := by
  refine ⟨Finsupp.single {a} (-(Complex.I / 2)) + Finsupp.single {-a} (Complex.I / 2), fun c ↦ ?_⟩
  simp only [coordImMap, ContinuousMap.coe_mk, evalFourierPoly_add, evalFourierPoly_single,
    fourierMonomial_singleton, LpReal.coeff_neg_eq_star, star_def]
  set z : ℂ := (c.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a
  apply Complex.ext <;> simp [z]; ring

/-- `hermitianPolySubalgebra n m` separates points of `fourierEllipsoidReal n m`. -/
theorem hermitianPolySubalgebra_separatesPoints (n m : ℕ) :
    (hermitianPolySubalgebra n m).SeparatesPoints := by
  intro c₁ c₂ hne
  have hval : (c₁.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) ≠ (c₂.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) :=
    fun h ↦ hne (Subtype.ext (Subtype.ext h))
  have hex : ∃ a : Fin n → ℤ,
      (c₁.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a ≠ (c₂.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a := by
    by_contra h
    push Not at h
    exact hval (lp.ext (funext h))
  rcases hex with ⟨a, ha⟩
  by_cases hre : ((c₁.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a).re ≠
      ((c₂.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a).re
  · exact ⟨coordReMap n m a, ⟨coordReMap n m a, coordReMap_mem n m a, rfl⟩, hre⟩
  · push Not at hre
    have him : ((c₁.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a).im ≠
        ((c₂.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a).im := fun him ↦ ha (Complex.ext hre him)
    exact ⟨coordImMap n m a, ⟨coordImMap n m a, coordImMap_mem n m a, rfl⟩, him⟩

/-- **Stone–Weierstrass density on `E_ℝ`**: for `1 ≤ m`, real-valued Hermitian Fourier
polynomials are uniformly dense in `C(fourierEllipsoidReal n m, ℝ)`. -/
theorem hermitianPolySubalgebra_dense (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    let _ : CompactSpace (fourierEllipsoidReal n m) :=
      isCompact_iff_compactSpace.1 (isCompact_fourierEllipsoidReal n hm)
    (hermitianPolySubalgebra n m).topologicalClosure = ⊤ := by
  have : CompactSpace (fourierEllipsoidReal n m) :=
    isCompact_iff_compactSpace.1 (isCompact_fourierEllipsoidReal n hm)
  exact ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    (hermitianPolySubalgebra n m) (hermitianPolySubalgebra_separatesPoints n m)

end StoneWeierstrass

/-! ### 2. Determinacy of Measures on `E_ℝ` and `B_ℝ` (Proposition 11) -/

section PropositionEleven

private theorem integrable_finset_sum' {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {s : Finset ι} {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem integral_finset_sum' {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Finset ι} {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, Integrable (f j) μ := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [integral_add hfi (integrable_finset_sum' hfs), ih hfs]

private theorem map_subtype_comap_eq_self {α : Type*} [MeasurableSpace α] {s : Set α}
    (hs : MeasurableSet s) {μ : Measure α} (hμ : μ sᶜ = 0) :
    Measure.map (Subtype.val : s → α) (Measure.comap Subtype.val μ) = μ := by
  ext t ht
  rw [Measure.map_apply measurable_subtype_coe ht,
    (MeasurableEmbedding.subtype_coe hs).comap_apply, Set.image_preimage_eq_inter_range,
    Subtype.range_coe]
  have hsub : μ (t \ s) = 0 :=
    le_antisymm ((measure_mono (s := t \ s) (t := sᶜ) fun _ hx ↦ hx.2).trans_eq hμ) bot_le
  have hunion : t ∩ s ∪ t \ s = t := Set.inter_union_sdiff t s
  have hdisj : Disjoint (t ∩ s) (t \ s) := Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.2
  conv_rhs => rw [← hunion]
  rw [measure_union hdisj (ht.diff hs), hsub, add_zero]

private theorem isFiniteMeasure_comap_subtype {α : Type*} [MeasurableSpace α] {s : Set α}
    (hs : MeasurableSet s) (μ : Measure α) [IsFiniteMeasure μ] :
    IsFiniteMeasure (Measure.comap (Subtype.val : s → α) μ) := by
  refine ⟨?_⟩
  rw [(MeasurableEmbedding.subtype_coe hs).comap_apply]
  exact (measure_mono (Set.subset_univ _)).trans_lt (measure_lt_top μ Set.univ)

private theorem integral_comap_fourierMonomial {n m : ℕ} {ν : Measure (LpReal n)}
    (hν : ν (fourierEllipsoidReal n m)ᶜ = 0) (a : Multiset (Fin n → ℤ)) :
    (∫ c : fourierEllipsoidReal n m,
        fourierMonomial a (c.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)
          ∂(Measure.comap Subtype.val ν)) =
      fourierMomentReal m ν a := by
  have hmap := map_subtype_comap_eq_self (measurableSet_fourierEllipsoidReal n m) hν
  have hcont : Continuous (fun c : LpReal n ↦
      fourierMonomial a (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)) :=
    (continuous_fourierMonomial n a).comp continuous_subtype_val
  rw [fourierMomentReal_def, Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hν)]
  conv_rhs => rw [← hmap]
  rw [integral_map measurable_subtype_coe.aemeasurable hcont.aestronglyMeasurable]

private theorem integral_comap_eq_of_mem_hermitianPolySubalgebra {n m : ℕ} (hm : 1 ≤ m)
    {ν₁ ν₂ : Measure (LpReal n)} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hν₁ : ν₁ (fourierEllipsoidReal n m)ᶜ = 0)
    (hν₂ : ν₂ (fourierEllipsoidReal n m)ᶜ = 0)
    (hmom : ∀ a : Multiset (Fin n → ℤ), fourierMomentReal m ν₁ a = fourierMomentReal m ν₂ a)
    {g : C(fourierEllipsoidReal n m, ℝ)} (hg : g ∈ hermitianPolySubalgebra n m) :
    ∫ c, g c ∂(Measure.comap Subtype.val ν₁) = ∫ c, g c ∂(Measure.comap Subtype.val ν₂) := by
  classical
  have : CompactSpace (fourierEllipsoidReal n m) :=
    isCompact_iff_compactSpace.1 (isCompact_fourierEllipsoidReal n hm)
  rcases hg with ⟨p, hp⟩
  have hcalc : ∀ {ν : Measure (LpReal n)} [IsFiniteMeasure ν],
      ν (fourierEllipsoidReal n m)ᶜ = 0 →
      ((∫ c, g c ∂(Measure.comap Subtype.val ν) : ℝ) : ℂ) =
        ∑ a ∈ p.support, p a * fourierMomentReal m ν a := by
    intro ν _ hν
    have : IsFiniteMeasure
        (Measure.comap (Subtype.val : fourierEllipsoidReal n m → LpReal n) ν) :=
      isFiniteMeasure_comap_subtype (measurableSet_fourierEllipsoidReal n m) ν
    rw [← integral_complex_ofReal]
    have hpt : (fun c : fourierEllipsoidReal n m ↦ (g c : ℂ)) =
        fun c ↦ ∑ a ∈ p.support,
          p a * fourierMonomial a (c.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) := by
      ext c; rw [hp c, evalFourierPoly_eq_sum]
    rw [hpt, integral_finset_sum']
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_const_mul, integral_comap_fourierMonomial hν a]
    · intro a _
      have hc : Continuous (fun c : fourierEllipsoidReal n m ↦
          p a * fourierMonomial a (c.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)) :=
        continuous_const.mul ((continuous_fourierMonomial n a).comp
          (continuous_subtype_val.comp continuous_subtype_val))
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply Complex.ofReal_injective
  rw [hcalc hν₁, hcalc hν₂]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [hmom a]

private theorem norm_integral_sub_le_norm {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (ρ : Measure K) [IsFiniteMeasure ρ] (f g : C(K, ℝ)) :
    |∫ c, f c ∂ρ - ∫ c, g c ∂ρ| ≤ ‖f - g‖ * ρ.real Set.univ := by
  have hf : Integrable f ρ := f.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hg : Integrable g ρ := g.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  rw [← integral_sub hf hg, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun c ↦
    ContinuousMap.norm_coe_le_norm (f - g) c)

/-- **Determinacy on the real Fourier ellipsoid `E_ℝ`**: for `1 ≤ m`, any finite Borel measure on
`LpReal n` supported on `fourierEllipsoidReal n m` is uniquely determined by its infinite sequence
of Fourier moments. -/
theorem fourierMeasure_eq_of_moments_eq {n m : ℕ} (hm : 1 ≤ m)
    {ν₁ ν₂ : Measure (LpReal n)} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hν₁ : ν₁ (fourierEllipsoidReal n m)ᶜ = 0)
    (hν₂ : ν₂ (fourierEllipsoidReal n m)ᶜ = 0)
    (hmom : ∀ a : Multiset (Fin n → ℤ), fourierMomentReal m ν₁ a = fourierMomentReal m ν₂ a) :
    ν₁ = ν₂ := by
  have : CompactSpace (fourierEllipsoidReal n m) :=
    isCompact_iff_compactSpace.1 (isCompact_fourierEllipsoidReal n hm)
  let ν₁' : Measure (fourierEllipsoidReal n m) := Measure.comap Subtype.val ν₁
  let ν₂' : Measure (fourierEllipsoidReal n m) := Measure.comap Subtype.val ν₂
  have : IsFiniteMeasure ν₁' :=
    isFiniteMeasure_comap_subtype (measurableSet_fourierEllipsoidReal n m) ν₁
  have : IsFiniteMeasure ν₂' :=
    isFiniteMeasure_comap_subtype (measurableSet_fourierEllipsoidReal n m) ν₂
  have hint_eq : ∀ f : C(fourierEllipsoidReal n m, ℝ), ∫ c, f c ∂ν₁' = ∫ c, f c ∂ν₂' := by
    intro f
    have hmem :
        f ∈ closure (hermitianPolySubalgebra n m : Set C(fourierEllipsoidReal n m, ℝ)) := by
      have hd := hermitianPolySubalgebra_dense n hm
      have hf : f ∈ (hermitianPolySubalgebra n m).topologicalClosure := by rw [hd]; trivial
      exact hf
    have hle : ∀ ε > 0, |∫ c, f c ∂ν₁' - ∫ c, f c ∂ν₂'| ≤
        (ν₁'.real Set.univ + ν₂'.real Set.univ) * ε := by
      intro ε hε
      obtain ⟨g, hg, hdist⟩ := Metric.mem_closure_iff.1 hmem ε hε
      rw [dist_eq_norm] at hdist
      have hge : ∫ c, g c ∂ν₁' = ∫ c, g c ∂ν₂' :=
        integral_comap_eq_of_mem_hermitianPolySubalgebra hm hν₁ hν₂ hmom hg
      have htri : |∫ c, f c ∂ν₁' - ∫ c, f c ∂ν₂'| ≤
          |∫ c, f c ∂ν₁' - ∫ c, g c ∂ν₁'| + |∫ c, f c ∂ν₂' - ∫ c, g c ∂ν₂'| := by
        calc |∫ c, f c ∂ν₁' - ∫ c, f c ∂ν₂'|
            = |(∫ c, f c ∂ν₁' - ∫ c, g c ∂ν₁') - (∫ c, f c ∂ν₂' - ∫ c, g c ∂ν₂')| := by
              rw [hge]; ring_nf
          _ ≤ |∫ c, f c ∂ν₁' - ∫ c, g c ∂ν₁'| + |∫ c, f c ∂ν₂' - ∫ c, g c ∂ν₂'| :=
              abs_sub _ _
      have hb1 := norm_integral_sub_le_norm ν₁' f g
      have hb2 := norm_integral_sub_le_norm ν₂' f g
      have hnonneg : 0 ≤ ν₁'.real Set.univ + ν₂'.real Set.univ := by positivity
      calc |∫ c, f c ∂ν₁' - ∫ c, f c ∂ν₂'|
          ≤ ‖f - g‖ * ν₁'.real Set.univ + ‖f - g‖ * ν₂'.real Set.univ := by linarith
        _ = (ν₁'.real Set.univ + ν₂'.real Set.univ) * ‖f - g‖ := by ring
        _ ≤ (ν₁'.real Set.univ + ν₂'.real Set.univ) * ε :=
            mul_le_mul_of_nonneg_left hdist.le hnonneg
    have hzero : |∫ c, f c ∂ν₁' - ∫ c, f c ∂ν₂'| = 0 := by
      refine le_antisymm ?_ (abs_nonneg _)
      by_contra hpos
      push Not at hpos
      let M : ℝ := ν₁'.real Set.univ + ν₂'.real Set.univ + 1
      have hM : 0 < M := by positivity
      have hε : 0 < |∫ c, f c ∂ν₁' - ∫ c, f c ∂ν₂'| / (2 * M) := by positivity
      have hb := hle _ hε
      have hlt : (ν₁'.real Set.univ + ν₂'.real Set.univ) *
          (|∫ c, f c ∂ν₁' - ∫ c, f c ∂ν₂'| / (2 * M)) < |∫ c, f c ∂ν₁' - ∫ c, f c ∂ν₂'| := by
        have h1 : ν₁'.real Set.univ + ν₂'.real Set.univ < 2 * M := by linarith
        calc (ν₁'.real Set.univ + ν₂'.real Set.univ) *
              (|∫ c, f c ∂ν₁' - ∫ c, f c ∂ν₂'| / (2 * M))
            = (ν₁'.real Set.univ + ν₂'.real Set.univ) / (2 * M) *
              |∫ c, f c ∂ν₁' - ∫ c, f c ∂ν₂'| := by ring
          _ < 1 * |∫ c, f c ∂ν₁' - ∫ c, f c ∂ν₂'| :=
              mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).2 h1) hpos
          _ = |∫ c, f c ∂ν₁' - ∫ c, f c ∂ν₂'| := one_mul _
      linarith
    exact sub_eq_zero.1 (abs_eq_zero.1 hzero)
  have hcomap_eq : ν₁' = ν₂' :=
    Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ hint_eq f.toContinuousMap
  rw [← map_subtype_comap_eq_self (measurableSet_fourierEllipsoidReal n m) hν₁,
    ← map_subtype_comap_eq_self (measurableSet_fourierEllipsoidReal n m) hν₂]
  exact congrArg (Measure.map Subtype.val) hcomap_eq

/-- **Proposition 11 (`\label{sec:recover}`, lines 556–580)**: for `1 ≤ m`, any finite Borel
measure `μ` on `TorusSobolevReal n m` supported on the Sobolev unit ball `sobolevBallReal n m`
is uniquely determined by its infinite sequence of Sobolev moments `sobolevMomentReal μ`. -/
theorem sobolevMeasure_eq_of_moments_eq {n m : ℕ} (hm : 1 ≤ m)
    {μ₁ μ₂ : Measure (TorusSobolevReal n m)} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hμ₁ : μ₁ (sobolevBallReal n m)ᶜ = 0)
    (hμ₂ : μ₂ (sobolevBallReal n m)ᶜ = 0)
    (hmom : ∀ a : Multiset (Fin n → ℤ), sobolevMomentReal μ₁ a = sobolevMomentReal μ₂ a) :
    μ₁ = μ₂ := by
  let F := fourierTransformReal n m
  let G := invFourierEllipsoidReal n m
  have hν_eq : Measure.map F μ₁ = Measure.map F μ₂ := by
    refine fourierMeasure_eq_of_moments_eq hm
      (sobolevMomentReal_eq_fourierMomentReal_map hμ₁ 0).1
      (sobolevMomentReal_eq_fourierMomentReal_map hμ₂ 0).1 fun a ↦ ?_
    rw [(sobolevMomentReal_eq_fourierMomentReal_map hμ₁ a).2,
      (sobolevMomentReal_eq_fourierMomentReal_map hμ₂ a).2, hmom a]
  have hpull : ∀ {μ : Measure (TorusSobolevReal n m)},
      μ (sobolevBallReal n m)ᶜ = 0 → Measure.map G (Measure.map F μ) = μ := by
    intro μ hμ
    rw [Measure.map_map (measurable_invFourierEllipsoidReal n m) F.continuous.measurable]
    have hae : (G ∘ F) =ᵐ[μ] id := by
      filter_upwards [ae_iff.2 hμ] with f hf
      exact invFourierEllipsoidReal_fourierTransformReal hf
    rw [Measure.map_congr hae, Measure.map_id]
  rw [← hpull hμ₁, ← hpull hμ₂, hν_eq]

end PropositionEleven

/-! ### 3. Compiling Errata Counterexamples -/

section ErrataCounterexamples

private theorem sobolevMonomial_replicate {n m : ℕ} (k : ℕ) (v : Fin n → ℤ)
    (f : TorusSobolev n m) :
    sobolevMonomial (Multiset.replicate k v) f = f.coeff v ^ k := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [Multiset.replicate_succ, sobolevMonomial_cons, ih, pow_succ']

private theorem fourier_one_pow {k : ℕ} (t : AddCircle (1 : ℝ)) :
    let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    (fourier (T := (1 : ℝ)) 1 t : ℂ) ^ k = (fourier (T := (1 : ℝ)) (k : ℤ) t : ℂ) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  induction k with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih, Nat.cast_succ, fourier_add, mul_comm]

private theorem integral_fourier_pow_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    ∫ t : AddCircle (1 : ℝ),
      (fourier (T := (1 : ℝ)) 1 t : ℂ) ^ k ∂AddCircle.haarAddCircle = 0 := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  simp_rw [fourier_one_pow]
  have hcoeff : fourierCoeff (fun _ : AddCircle (1 : ℝ) ↦ (1 : ℂ)) (-(k : ℤ)) =
      ∫ t : AddCircle (1 : ℝ), (fourier (T := (1 : ℝ)) (k : ℤ) t : ℂ)
        ∂AddCircle.haarAddCircle := by
    simp [fourierCoeff]
  rw [← hcoeff]
  have hc := congrFun (fourierCoeff_const (T := (1 : ℝ)) (1 : ℂ)) (-(k : ℤ))
  rw [hc, Pi.single_eq_of_ne]
  omega

/-- **Erratum witness (Proposition 11, complex case)**: holomorphic monomial moments
`sobolevMoment` alone do not determine a finite Borel measure supported on the complex Sobolev
unit ball `sobolevBall 1 1`. The uniform measure on the unit circle `{e^{2πit} · e_0}` and the
Dirac mass at `0` have identical complex Sobolev moments of all multi-indices. -/
theorem exists_distinct_complex_measures_same_moments :
    ∃ (μ₁ μ₂ : Measure (TorusSobolev 1 1)),
      IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧
      μ₁ (sobolevBall 1 1)ᶜ = 0 ∧ μ₂ (sobolevBall 1 1)ᶜ = 0 ∧
      μ₁ ≠ μ₂ ∧
      ∀ a : Multiset (Fin 1 → ℤ), sobolevMoment μ₁ a = sobolevMoment μ₂ a := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let φ : AddCircle (1 : ℝ) → TorusSobolev 1 1 :=
    fun t ↦ (fourier (T := (1 : ℝ)) 1 t : ℂ) • single 1 1 0 1
  let μ₁ : Measure (TorusSobolev 1 1) := Measure.map φ AddCircle.haarAddCircle
  let μ₂ : Measure (TorusSobolev 1 1) := Measure.dirac 0
  have hφ_cont : Continuous φ :=
    (fourier (T := (1 : ℝ)) 1).continuous.smul continuous_const
  have hφ_norm : ∀ t : AddCircle (1 : ℝ), ‖φ t‖ = 1 := by
    intro t
    simp only [φ, norm_smul, norm_single, sobolevWeight_zero, Real.sqrt_one, norm_one, mul_one,
      fourier_apply, Circle.norm_coe]
  have hμ₁_supp : μ₁ (sobolevBall 1 1)ᶜ = 0 := by
    rw [Measure.map_apply hφ_cont.measurable (measurableSet_sobolevBall 1 1).compl]
    have hempty : φ ⁻¹' (sobolevBall 1 1)ᶜ = ∅ := by
      ext t; simp [hφ_norm t]
    rw [hempty, measure_empty]
  have hμ₂_supp : μ₂ (sobolevBall 1 1)ᶜ = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_sobolevBall 1 1).compl]
    simp [Set.indicator]
  have hne : μ₁ ≠ μ₂ := by
    intro h
    have h0 := congrArg (fun ρ : Measure (TorusSobolev 1 1) ↦ ρ {0}) h
    have h1 : μ₁ {0} = 0 := by
      rw [Measure.map_apply hφ_cont.measurable (measurableSet_singleton 0)]
      have hempty : φ ⁻¹' {0} = ∅ := by
        ext t; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]
        intro ht
        have hn := hφ_norm t
        rw [ht, norm_zero] at hn
        norm_num at hn
      rw [hempty, measure_empty]
    have h2 : μ₂ {0} = 1 := by
      rw [Measure.dirac_apply' _ (measurableSet_singleton 0)]
      simp
    rw [h1, h2] at h0
    exact zero_ne_one h0
  refine ⟨μ₁, μ₂, inferInstance, inferInstance, hμ₁_supp, hμ₂_supp, hne, fun a ↦ ?_⟩
  rw [sobolevMoment_def, sobolevMoment_def,
    Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hμ₁_supp),
    Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hμ₂_supp),
    integral_map hφ_cont.measurable.aemeasurable
      (continuous_sobolevMonomial 1 1 a).aestronglyMeasurable,
    integral_dirac' _ _ (continuous_sobolevMonomial 1 1 a).stronglyMeasurable]
  by_cases ha0 : a = 0
  · subst ha0; simp
  · have hdirac : sobolevMonomial a (0 : TorusSobolev 1 1) = 0 := by
      obtain ⟨v, hv⟩ := Multiset.exists_mem_of_ne_zero ha0
      obtain ⟨b, rfl⟩ := Multiset.exists_cons_of_mem hv
      simp
    rw [hdirac]
    by_cases hall : ∀ v ∈ a, v = 0
    · have hprod : ∀ t : AddCircle (1 : ℝ),
          sobolevMonomial a (φ t) = (fourier (T := (1 : ℝ)) 1 t : ℂ) ^ a.card := by
        intro t
        have ha_rep : a = Multiset.replicate a.card 0 :=
          Multiset.eq_replicate.2 ⟨rfl, hall⟩
        conv_lhs => rw [ha_rep]
        rw [sobolevMonomial_replicate]
        simp [φ]
      simp_rw [hprod]
      exact integral_fourier_pow_eq_zero (Multiset.card_pos.2 ha0)
    · push Not at hall
      obtain ⟨v, hv, hv0⟩ := hall
      obtain ⟨b, rfl⟩ := Multiset.exists_cons_of_mem hv
      have hzero : ∀ t : AddCircle (1 : ℝ), sobolevMonomial (v ::ₘ b) (φ t) = 0 := by
        intro t
        simp [φ, hv0]
      simp [hzero]

/-- **Erratum witness (Proposition 1, lines 145–149)**: for `n = 1`, `m = 1`, and
`f(x) = e^{2π i x₀}`, the weighted Fourier norm squared is `2` whereas the classical
derivative norm squared is `1 + (2π)² ≠ 2`. -/
theorem propOne_exact_equality_counterexample :
    let f : (Fin 1 → ℝ) → ℂ := fun x ↦ Complex.exp (2 * Real.pi * Complex.I * x 0)
    ∃ (hf : ContDiff ℝ (1 : ℕ) f)
      (hper : ∀ x (k : Fin 1 → ℤ), f (fun i ↦ x i + (k i : ℝ)) = f x),
      ‖ofContDiffPeriodic hf hper‖ ^ 2 = 2 ∧
      derivativeNormSq 1 f = 1 + (2 * Real.pi) ^ 2 ∧
      derivativeNormSq 1 f ≠ ‖ofContDiffPeriodic hf hper‖ ^ 2 := by
  let k1 : Fin 1 → ℤ := ![1]
  let f : (Fin 1 → ℝ) → ℂ := fun x ↦ Complex.exp (2 * Real.pi * Complex.I * x 0)
  have hf_eq : f = PeriodicBox.boxChar (0 : Fin 1 → ℝ) (fun _ ↦ 1) k1 := by
    ext x
    simp only [f, PeriodicBox.boxChar_def,
      PeriodicBox.freq_of_pos (L := fun _ ↦ (1 : ℝ)) zero_lt_one,
      k1, Fin.sum_univ_one, Pi.zero_apply, sub_zero, Matrix.cons_val_zero, Int.cast_one]
    congr 1
    push_cast
    ring
  have hf : ContDiff ℝ (1 : ℕ) f := by
    rw [hf_eq]
    exact PeriodicBox.contDiff_boxChar (0 : Fin 1 → ℝ) (fun _ ↦ 1) k1
  have hper : ∀ x (k : Fin 1 → ℤ), f (fun i ↦ x i + (k i : ℝ)) = f x := by
    intro x k
    simp only [f]
    push_cast
    rw [mul_add, Complex.exp_add]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (k 0 : ℂ)) = 1 := by
      have harg : (2 * Real.pi * Complex.I * (k 0 : ℂ) : ℂ) =
          (k 0 : ℤ) * (2 * Real.pi * Complex.I) := by ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I (k 0)
    rw [hexp, mul_one]
  have hnorm_sobolev : ‖ofContDiffPeriodic hf hper‖ ^ 2 = 2 := by
    have hsingle : ofContDiffPeriodic hf hper = single 1 1 k1 1 := by
      ext k
      rw [ofContDiffPeriodic_coeff, hf_eq,
        PeriodicBox.boxFourierCoeff_boxChar (0 : Fin 1 → ℝ) (fun _ ↦ 1)
          (fun _ ↦ zero_lt_one) k1 k,
        single_coeff]
    rw [hsingle, norm_single, norm_one, mul_one, Real.sq_sqrt (sobolevWeight_nonneg 1 1 k1),
      sobolevWeight_def]
    simp [k1]
    norm_num
  have hnorm_deriv : derivativeNormSq 1 f = 1 + (2 * Real.pi) ^ 2 := by
    have hlen : (fun j : Fin 1 ↦ (1 : ℝ) - (0 : Fin 1 → ℝ) j) = fun _ ↦ (1 : ℝ) :=
      funext fun _ ↦ sub_zero 1
    rw [← norm_sq_periodicBox_ofContDiffPeriodic hf hper, PeriodicBox.norm_sq_eq_tsum]
    simp_rw [hlen, PeriodicBox.ofContDiffPeriodic_coeff, hf_eq,
      PeriodicBox.boxFourierCoeff_boxChar (0 : Fin 1 → ℝ) (fun _ ↦ 1) (fun _ ↦ zero_lt_one) k1]
    rw [PeriodicBox.boxVol_eq_prod (fun _ ↦ zero_lt_one), Finset.prod_const_one, one_mul,
      tsum_eq_single k1]
    · simp only [↓reduceIte, norm_one, one_pow, mul_one, PeriodicBox.freqSq_def, Fin.sum_univ_one]
      have hfreq : PeriodicBox.freq (fun _ : Fin 1 ↦ (1 : ℝ)) k1 0 = 2 * Real.pi := by
        rw [PeriodicBox.freq_of_pos zero_lt_one]
        simp [k1]
      rw [hfreq]
      norm_num
    · intro k hk
      simp [hk]
  refine ⟨hf, hper, hnorm_sobolev, hnorm_deriv, ?_⟩
  rw [hnorm_sobolev, hnorm_deriv]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  nlinarith

/-- **Erratum witness (Proposition 2, line 157)**: the source paper writes
`‖F^* W c‖²_{H^m(Tⁿ)} = ‖c‖_{ℓ²(ℤⁿ)}`, omitting the exponent `2` on the right-hand side.
For `c = 2 • e₀ ∈ ℓ²(ℤ¹)` we have `‖F^* W c‖² = 4 ≠ 2 = ‖c‖`. -/
theorem propTwo_omitted_square_counterexample :
    ∃ c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2,
      ‖invFourierDiagEquiv 1 1 c‖ ^ 2 = 4 ∧ ‖c‖ = 2 ∧
        ‖invFourierDiagEquiv 1 1 c‖ ^ 2 ≠ ‖c‖ := by
  let c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2 := lp.single 2 (0 : Fin 1 → ℤ) (2 : ℂ)
  have hc : ‖c‖ = 2 := by
    rw [lp.norm_single (by norm_num)]
    norm_num
  refine ⟨c, ?_, hc, ?_⟩
  · rw [norm_sq_invFourierDiagEquiv, hc]
    norm_num
  · rw [norm_sq_invFourierDiagEquiv, hc]
    norm_num

end ErrataCounterexamples

end Papers.arxiv_2401_07734
