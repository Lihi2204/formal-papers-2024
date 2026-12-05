module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennadiy Feldman, "Characterization of
   probability distributions on some locally compact Abelian groups containing an element of
   order 2", arXiv:2405.20087, https://arxiv.org/abs/2405.20087, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128579. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2405.20087/README.md.
-/

public import Papers.arxiv_2405_20087.CharFunAndCondSymmetry
public import Papers.arxiv_2405_20087.ProductCharacters
public import Papers.arxiv_2405_20087.ClassTheta

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.VectorMeasure.Order
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Signed-Convolution Positivity Criterion and Odd-Order Finite Abelian Heyde Theorem

Formalization of Lemma 2.7 (`\label{le17.2}`, signed-convolution positivity criterion on
`ℝ × ZMod 2 × G`) and Lemma 2.2 (`\label{le2}`, Heyde's theorem on finite Abelian groups without
elements of order `2`) from Gennadiy Feldman, *Characterization of probability distributions on
some locally compact Abelian groups containing an element of order 2* (`arXiv:2405.20087`,
`main.tex`):

1. **Signed-convolution positivity criterion on `ℝ × ZMod 2 × G`** (Lemma 2.7, `\label{le17.2}`):
   explicit signed measure `lambdaSigned`, discrete probability measure `tauDiscreteMeasure`,
   characteristic function `lambdaSigned_pontryaginCharFun`, discrete-decomposition helper
   `eq_tauDiscreteMeasure_of_ae_fst_eq_zero`, and the exact positivity criterion
   `isProb_conv_lambda_tau_iff`.
2. **Odd-order finite Abelian Heyde theorem** (Lemma 2.2, `\label{le2}`): kernel `kerOneAdd`,
   discrete topological automorphism lift `discreteContinuousAddEquiv`, discrete Fourier transform
   proof of the balanced shift factorization `finiteAbelian_odd_heyde_charFun_factor_balanced`,
   converse conditional symmetry `finiteAbelian_odd_heyde_converse`, and the full probabilistic
   statement `finiteAbelian_odd_heyde_factor`.

All results are proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.20087».lambdaSigned`, `Papers.«arxiv-2405.20087».lambdaSigned_def`,
  `Papers.«arxiv-2405.20087».tauDiscreteMeasure`,
  `Papers.«arxiv-2405.20087».tauDiscreteMeasure_def`,
  `Papers.«arxiv-2405.20087».lambdaSigned_pontryaginCharFun`,
  `Papers.«arxiv-2405.20087».isFiniteMeasure_tauDiscreteMeasure`,
  `Papers.«arxiv-2405.20087».isProbabilityMeasure_tauDiscreteMeasure`,
  `Papers.«arxiv-2405.20087».isProb_conv_lambda_tau_iff`,
  `Papers.«arxiv-2405.20087».eq_tauDiscreteMeasure_of_ae_fst_eq_zero`.
* `Papers.«arxiv-2405.20087».kerOneAdd`, `Papers.«arxiv-2405.20087».mem_kerOneAdd_iff`,
  `Papers.«arxiv-2405.20087».discreteContinuousAddEquiv`,
  `Papers.«arxiv-2405.20087».discreteContinuousAddEquiv_apply`,
  `Papers.«arxiv-2405.20087».discreteContinuousAddEquiv_symm_apply`,
  `Papers.«arxiv-2405.20087».finiteAbelian_odd_heyde_charFun_factor_balanced`,
  `Papers.«arxiv-2405.20087».finiteAbelian_odd_heyde_converse`,
  `Papers.«arxiv-2405.20087».finiteAbelian_odd_heyde_factor`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.20087`):
* Section 2, Lemma 2.7 (`\label{le17.2}`, `main.tex:336-419`): `lambdaSigned`,
  `tauDiscreteMeasure`, `lambdaSigned_pontryaginCharFun`, `isProb_conv_lambda_tau_iff`.
* Section 2, Lemma 2.2 (`\label{le2}`, `main.tex:220-228`): `kerOneAdd`,
  `discreteContinuousAddEquiv`, `finiteAbelian_odd_heyde_charFun_factor_balanced`,
  `finiteAbelian_odd_heyde_converse`, `finiteAbelian_odd_heyde_factor`.
-/

public section

noncomputable section

open ComplexConjugate MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal

namespace Papers.arxiv_2405_20087

private lemma zmodTwo_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma sum_zmodTwo {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ n : ZMod 2, f n = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

/-! ### Part 1: Signed-Convolution Positivity Criterion (`\label{le17.2}`) -/

section SignedConvLambdaTau

/-- Signed measure `λ = (1/2)(γ_{σ,m} + γ_{σ',m'}) + (1/2)(γ_{σ,m} - γ_{σ',m'}) * E_p` on
`ℝ × ZMod 2 × G`, where `p = (0, 1, 0)`. -/
def lambdaSigned (G : Type*) [AddCommGroup G] [MeasurableSpace G]
    (σ σ' m m' : ℝ) : SignedMeasure (ℝ × ZMod 2 × G) :=
  (1 / 2 : ℝ) •
    (((feldmanGaussian σ m).map (fun t : ℝ ↦ (t, (0 : ZMod 2), (0 : G)))).toSignedMeasure +
      ((feldmanGaussian σ' m').map (fun t : ℝ ↦ (t, (0 : ZMod 2), (0 : G)))).toSignedMeasure) +
  (1 / 2 : ℝ) •
    (((feldmanGaussian σ m).map (fun t : ℝ ↦ (t, (1 : ZMod 2), (0 : G)))).toSignedMeasure -
      ((feldmanGaussian σ' m').map (fun t : ℝ ↦ (t, (1 : ZMod 2), (0 : G)))).toSignedMeasure)

/-- Definitional expansion of `lambdaSigned`. -/
theorem lambdaSigned_def (G : Type*) [AddCommGroup G] [MeasurableSpace G]
    (σ σ' m m' : ℝ) :
    lambdaSigned G σ σ' m m' =
      (1 / 2 : ℝ) •
        (((feldmanGaussian σ m).map (fun t : ℝ ↦ (t, (0 : ZMod 2), (0 : G)))).toSignedMeasure +
          ((feldmanGaussian σ' m').map (fun t : ℝ ↦ (t, (0 : ZMod 2), (0 : G)))).toSignedMeasure) +
      (1 / 2 : ℝ) •
        (((feldmanGaussian σ m).map (fun t : ℝ ↦ (t, (1 : ZMod 2), (0 : G)))).toSignedMeasure -
          ((feldmanGaussian σ' m').map
            (fun t : ℝ ↦ (t, (1 : ZMod 2), (0 : G)))).toSignedMeasure) := by
  rfl

/-- Discrete measure `τ = ∑_g a_g E_{(0,0,g)} + ∑_g b_g E_{(0,1,g)}` on `ℝ × ZMod 2 × G`. -/
def tauDiscreteMeasure {G : Type*} [Fintype G] [MeasurableSpace G]
    (a b : G → ℝ) : Measure (ℝ × ZMod 2 × G) :=
  ∑ g : G, ENNReal.ofReal (a g) • Measure.dirac ((0 : ℝ), (0 : ZMod 2), g) +
    ∑ g : G, ENNReal.ofReal (b g) • Measure.dirac ((0 : ℝ), (1 : ZMod 2), g)

/-- Definitional expansion of `tauDiscreteMeasure`. -/
theorem tauDiscreteMeasure_def {G : Type*} [Fintype G] [MeasurableSpace G]
    (a b : G → ℝ) :
    tauDiscreteMeasure a b =
      ∑ g : G, ENNReal.ofReal (a g) • Measure.dirac ((0 : ℝ), (0 : ZMod 2), g) +
        ∑ g : G, ENNReal.ofReal (b g) • Measure.dirac ((0 : ℝ), (1 : ZMod 2), g) := by
  rfl

/-- Characteristic function of `lambdaSigned G σ σ' m m'` at `realZModTwoGroupChar s n h`. -/
theorem lambdaSigned_pontryaginCharFun {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace G]
    {σ σ' : ℝ} (hσ : 0 ≤ σ) (hσ' : 0 ≤ σ') (m m' s : ℝ) (n : ZMod 2)
    (h : PontryaginDual (Multiplicative G)) :
    (lambdaSigned G σ σ' m m').pontryaginCharFun (realZModTwoGroupChar s n h) =
      phiGaussianZModTwo σ σ' m m' 1 s n := by
  have hmap : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (m₀ : ZMod 2),
      (μ.map (fun t : ℝ ↦ (t, m₀, (0 : G)))).pontryaginCharFun (realZModTwoGroupChar s n h) =
        (-1 : ℂ) ^ (m₀.val * n.val) * μ.pontryaginCharFun (PontryaginDual.realChar s) := by
    intro μ _ m₀
    have hmeas : Measurable (fun t : ℝ ↦ (t, m₀, (0 : G))) :=
      measurable_id.prodMk (measurable_const.prodMk measurable_const)
    have hcont : Continuous (fun p : ℝ × ZMod 2 × G ↦
        (realZModTwoGroupChar s n h (Multiplicative.ofAdd p) : ℂ)) :=
      continuous_subtype_val.comp
        ((map_continuous (realZModTwoGroupChar s n h)).comp continuous_ofAdd)
    rw [Measure.pontryaginCharFun_apply, Measure.pontryaginCharFun_apply,
      integral_map hmeas.aemeasurable hcont.aestronglyMeasurable, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [realZModTwoGroupChar_apply, PontryaginDual.realChar_apply, ofAdd_zero, map_one, mul_one,
      Circle.coe_mul, Circle.coe_pow, Circle.coe_neg, Circle.coe_one, mul_comm]
  rw [lambdaSigned, SignedMeasure.pontryaginCharFun_add,
    SignedMeasure.pontryaginCharFun_smul, SignedMeasure.pontryaginCharFun_smul,
    SignedMeasure.pontryaginCharFun_add, SignedMeasure.pontryaginCharFun_sub,
    Measure.pontryaginCharFun_toSignedMeasure, Measure.pontryaginCharFun_toSignedMeasure,
    Measure.pontryaginCharFun_toSignedMeasure, Measure.pontryaginCharFun_toSignedMeasure,
    hmap, hmap, hmap, hmap,
    feldmanGaussian_pontryaginCharFun hσ, feldmanGaussian_pontryaginCharFun hσ']
  rcases zmodTwo_cases n with rfl | rfl
  · simp only [phiGaussianZModTwo_zero, ZMod.val_zero, mul_zero, pow_zero, one_mul,
      Complex.real_smul]
    push_cast; ring
  · simp only [phiGaussianZModTwo_one, ZMod.val_zero, pow_zero, one_mul,
      ZMod.val_one, mul_one, pow_one, Complex.real_smul]
    push_cast; ring

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (t : Finset ι) (f : ι → Measure α) (S : Set α) :
    (∑ i ∈ t, f i) S = ∑ i ∈ t, f i S := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, add_apply, ih]

/-- `tauDiscreteMeasure a b` is always a finite measure. -/
instance isFiniteMeasure_tauDiscreteMeasure {G : Type*} [Fintype G]
    [MeasurableSpace G] (a b : G → ℝ) : IsFiniteMeasure (tauDiscreteMeasure a b) := by
  refine ⟨?_⟩
  simp only [tauDiscreteMeasure, add_apply, measure_finset_sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top,
    ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top⟩

/-- `tauDiscreteMeasure a b` is a probability measure when `a, b ≥ 0` and
`∑ g, (a g + b g) = 1`. -/
theorem isProbabilityMeasure_tauDiscreteMeasure {G : Type*} [Fintype G]
    [MeasurableSpace G] {a b : G → ℝ} (ha : ∀ g, 0 ≤ a g) (hb : ∀ g, 0 ≤ b g)
    (hsum : ∑ g : G, (a g + b g) = 1) :
    IsProbabilityMeasure (tauDiscreteMeasure a b) := by
  refine ⟨?_⟩
  simp only [tauDiscreteMeasure, add_apply, measure_finset_sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← Finset.sum_add_distrib]
  simp_rw [← ENNReal.ofReal_add (ha _) (hb _)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun g _ ↦ add_nonneg (ha g) (hb g)), hsum,
    ENNReal.ofReal_one]

private lemma conv_finset_sum_right {H ι : Type*} [AddMonoid H] [MeasurableSpace H]
    [MeasurableAdd₂ H] (s : SignedMeasure H) (t : Finset ι) (f : ι → SignedMeasure H) :
    s.conv (∑ i ∈ t, f i) = ∑ i ∈ t, s.conv (f i) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, SignedMeasure.conv_add, ih]

private lemma signedMeasure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (t : Finset ι) (f : ι → SignedMeasure α) (S : Set α) :
    (∑ i ∈ t, f i) S = ∑ i ∈ t, f i S := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, add_apply, ih]

private lemma toSignedMeasure_tauDiscreteMeasure {G : Type*} [Fintype G]
    [MeasurableSpace G] {a b : G → ℝ} (ha : ∀ g, 0 ≤ a g) (hb : ∀ g, 0 ≤ b g) :
    (tauDiscreteMeasure a b).toSignedMeasure =
      ∑ g : G, a g • (Measure.dirac ((0 : ℝ), (0 : ZMod 2), g)).toSignedMeasure +
        ∑ g : G, b g • (Measure.dirac ((0 : ℝ), (1 : ZMod 2), g)).toSignedMeasure := by
  ext A hA
  have hfin : ∀ (c : ℝ) (x : ℝ × ZMod 2 × G), (ENNReal.ofReal c • Measure.dirac x) A ≠ ⊤ := by
    intro c x
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [Measure.toSignedMeasure_apply_measurable hA, add_apply, signedMeasure_finset_sum_apply,
    signedMeasure_finset_sum_apply, tauDiscreteMeasure, Measure.real, add_apply,
    measure_finset_sum_apply, measure_finset_sum_apply,
    ENNReal.toReal_add (ENNReal.sum_ne_top.mpr fun g _ ↦ hfin _ _)
      (ENNReal.sum_ne_top.mpr fun g _ ↦ hfin _ _),
    ENNReal.toReal_sum (fun g _ ↦ hfin _ _), ENNReal.toReal_sum (fun g _ ↦ hfin _ _)]
  congr 1 <;> refine Finset.sum_congr rfl fun g _ ↦ by
    rw [smul_apply, smul_eq_mul, smul_apply, smul_eq_mul,
      Measure.toSignedMeasure_apply_measurable hA, Measure.real, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by first | exact ha g | exact hb g)]

private lemma signedMeasure_finset_biUnion {α ι : Type*} [MeasurableSpace α]
    (s : SignedMeasure α) (t : Finset ι) {A : ι → Set α}
    (hmeas : ∀ i ∈ t, MeasurableSet (A i))
    (hdisj : (t : Set ι).PairwiseDisjoint A) :
    s (⋃ i ∈ t, A i) = ∑ i ∈ t, s (A i) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert x t hx ih =>
    have hmem_x : x ∈ insert x t := Finset.mem_insert_self x t
    have hdisj_xt : Disjoint (A x) (⋃ i ∈ t, A i) := Set.disjoint_iUnion₂_right.mpr fun i hi ↦
      hdisj hmem_x (Finset.mem_insert_of_mem hi) (fun h ↦ hx (h ▸ hi))
    have hmeas_t : MeasurableSet (⋃ i ∈ t, A i) :=
      Finset.measurableSet_biUnion t fun i hi ↦ hmeas i (Finset.mem_insert_of_mem hi)
    rw [Finset.set_biUnion_insert, Finset.sum_insert hx,
      VectorMeasure.of_union hdisj_xt (hmeas x hmem_x) hmeas_t,
      ih (fun i hi ↦ hmeas i (Finset.mem_insert_of_mem hi))
        (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert x t)))]

private lemma exists_prob_of_signedMeasure_nonneg {α : Type*} [MeasurableSpace α]
    {s : SignedMeasure α} (huniv : s Set.univ = 1)
    (hnonneg : ∀ A : Set α, MeasurableSet A → 0 ≤ s A) :
    ∃ (μ : Measure α) (_ : IsProbabilityMeasure μ), μ.toSignedMeasure = s := by
  have hle : 0 ≤[Set.univ] s := by
    rw [VectorMeasure.le_restrict_univ_iff_le, VectorMeasure.le_iff]
    exact fun A hA ↦ by simpa using hnonneg A hA
  let μ : Measure α := s.toMeasureOfZeroLE Set.univ MeasurableSet.univ hle
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, SignedMeasure.toMeasureOfZeroLE_apply s hle MeasurableSet.univ MeasurableSet.univ,
      Set.inter_univ, huniv]; rfl⟩
  exact ⟨μ, hprob, SignedMeasure.toMeasureOfZeroLE_toSignedMeasure s hle⟩

private lemma map_real_embed_conv_dirac {G : Type*} [AddCommGroup G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (m₀ m₁ : ZMod 2) (g : G) :
    (μ.map (fun t : ℝ ↦ (t, m₀, (0 : G)))) ∗ Measure.dirac ((0 : ℝ), m₁, g) =
      μ.map (fun t : ℝ ↦ (t, m₀ + m₁, g)) := by
  have hmeas_emb : Measurable (fun t : ℝ ↦ (t, m₀, (0 : G))) :=
    measurable_id.prodMk (measurable_const.prodMk measurable_const)
  rw [Measure.conv_comm, Measure.dirac_conv,
    Measure.map_map (measurable_const_add ((0 : ℝ), m₁, g)) hmeas_emb]
  congr 1; ext t <;> simp [add_comm]

private lemma map_real_embed_conv_dirac_toSignedMeasure {G : Type*} [AddCommGroup G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (m₀ m₁ : ZMod 2) (g : G) :
    ((μ.map (fun t : ℝ ↦ (t, m₀, (0 : G)))).toSignedMeasure).conv
        (Measure.dirac ((0 : ℝ), m₁, g)).toSignedMeasure =
      (μ.map (fun t : ℝ ↦ (t, m₀ + m₁, g))).toSignedMeasure := by
  rw [SignedMeasure.conv_toSignedMeasure]
  ext A hA
  rw [Measure.toSignedMeasure_apply_measurable hA, Measure.toSignedMeasure_apply_measurable hA,
    map_real_embed_conv_dirac]

private lemma map_real_embed_slice {G : Type*} [DecidableEq G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (m₀ m₁ : ZMod 2) (g₀ g₁ : G) {E : Set ℝ}
    (hE : MeasurableSet E) :
    ((μ.map (fun t : ℝ ↦ (t, m₀, g₀))).toSignedMeasure)
        (E ×ˢ ({(m₁, g₁)} : Set (ZMod 2 × G))) =
      if m₀ = m₁ ∧ g₀ = g₁ then μ.real E else 0 := by
  have hprod : MeasurableSet (E ×ˢ ({(m₁, g₁)} : Set (ZMod 2 × G))) :=
    hE.prod (measurableSet_singleton _)
  have hmeas : Measurable (fun t : ℝ ↦ (t, m₀, g₀)) :=
    measurable_id.prodMk (measurable_const.prodMk measurable_const)
  rw [Measure.toSignedMeasure_apply_measurable hprod, Measure.real, Measure.map_apply hmeas hprod]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    have hpre : (fun t : ℝ ↦ (t, m₀, g₀)) ⁻¹' (E ×ˢ ({(m₀, g₀)} : Set (ZMod 2 × G))) = E := by
      ext t; simp
    rw [hpre]; rfl
  · have hpre : (fun t : ℝ ↦ (t, m₀, g₀)) ⁻¹' (E ×ˢ ({(m₁, g₁)} : Set (ZMod 2 × G))) = ∅ := by
      ext t; simp [h]
    rw [hpre, measure_empty, ENNReal.toReal_zero]

private lemma lambdaSigned_conv_dirac_slice {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    (σ σ' m m' : ℝ) (m₁ m₂ : ZMod 2) (g₁ g₂ : G) {E : Set ℝ} (hE : MeasurableSet E) :
    ((lambdaSigned G σ σ' m m').conv (Measure.dirac ((0 : ℝ), m₁, g₁)).toSignedMeasure)
        (E ×ˢ ({(m₂, g₂)} : Set (ZMod 2 × G))) =
      if g₁ = g₂ then
        if m₁ = m₂ then
          (1 / 2 : ℝ) * ((feldmanGaussian σ m).real E + (feldmanGaussian σ' m').real E)
        else
          (1 / 2 : ℝ) * ((feldmanGaussian σ m).real E - (feldmanGaussian σ' m').real E)
      else 0 := by
  rw [lambdaSigned, SignedMeasure.add_conv, SignedMeasure.smul_conv, SignedMeasure.smul_conv,
    SignedMeasure.add_conv, SignedMeasure.sub_conv,
    map_real_embed_conv_dirac_toSignedMeasure, map_real_embed_conv_dirac_toSignedMeasure,
    map_real_embed_conv_dirac_toSignedMeasure, map_real_embed_conv_dirac_toSignedMeasure]
  simp only [add_apply, smul_apply, sub_apply, smul_eq_mul, zero_add,
    map_real_embed_slice _ _ _ _ _ hE]
  by_cases hg : g₁ = g₂
  · subst hg
    rcases zmodTwo_cases m₁ with rfl | rfl <;> rcases zmodTwo_cases m₂ with rfl | rfl <;>
      simp [show (1 : ZMod 2) + 1 = 0 by decide]
  · simp [hg]

private lemma lambdaSigned_conv_tau_slice {G : Type*} [AddCommGroup G] [Fintype G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    (σ σ' m m' : ℝ) {a b : G → ℝ} (ha : ∀ g, 0 ≤ a g) (hb : ∀ g, 0 ≤ b g)
    (m₀ : ZMod 2) (g₀ : G) {E : Set ℝ} (hE : MeasurableSet E) :
    ((lambdaSigned G σ σ' m m').conv (tauDiscreteMeasure a b).toSignedMeasure)
        (E ×ˢ ({(m₀, g₀)} : Set (ZMod 2 × G))) =
      (1 / 2 : ℝ) * ((a g₀ + b g₀) * (feldmanGaussian σ m).real E -
        (if m₀ = 0 then b g₀ - a g₀ else a g₀ - b g₀) * (feldmanGaussian σ' m').real E) := by
  classical
  rw [toSignedMeasure_tauDiscreteMeasure ha hb, SignedMeasure.conv_add,
    conv_finset_sum_right, conv_finset_sum_right,
    add_apply, signedMeasure_finset_sum_apply, signedMeasure_finset_sum_apply]
  have hcollapse : ∀ (w : G → ℝ) (m₁ : ZMod 2),
      (∑ g : G, ((lambdaSigned G σ σ' m m').conv
        (w g • (Measure.dirac ((0 : ℝ), m₁, g)).toSignedMeasure))
          (E ×ˢ ({(m₀, g₀)} : Set (ZMod 2 × G)))) =
      w g₀ * (if m₁ = m₀ then
        (1 / 2 : ℝ) * ((feldmanGaussian σ m).real E + (feldmanGaussian σ' m').real E)
      else (1 / 2 : ℝ) * ((feldmanGaussian σ m).real E - (feldmanGaussian σ' m').real E)) := by
    intro w m₁
    rw [Finset.sum_eq_single g₀]
    · rw [SignedMeasure.conv_smul, smul_apply, smul_eq_mul,
        lambdaSigned_conv_dirac_slice _ _ _ _ _ _ _ _ hE, ite_eq_left rfl]
    · intro g _ hne
      rw [SignedMeasure.conv_smul, smul_apply, smul_eq_mul,
        lambdaSigned_conv_dirac_slice _ _ _ _ _ _ _ _ hE, ite_eq_right hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ g₀) h
  rw [hcollapse a 0, hcollapse b 1]
  rcases zmodTwo_cases m₀ with rfl | rfl <;> simp <;> ring

/-- **Signed-convolution positivity criterion**: for `0 < σ' < σ` and a discrete probability
distribution `τ = ∑_g a_g E_{(0,0,g)} + ∑_g b_g E_{(0,1,g)}` on `ℝ × ZMod 2 × G`, the signed
convolution `λ ∗ τ` is a probability distribution if and only if
`|(a_g - b_g) / (a_g + b_g)| ≤ √(σ' / σ) exp(-(m - m')² / (4(σ - σ')))` whenever `a_g + b_g > 0`. -/
theorem isProb_conv_lambda_tau_iff {G : Type*} [AddCommGroup G] [Fintype G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    {σ σ' : ℝ} (hσ' : 0 < σ') (hσ'σ : σ' < σ) (m m' : ℝ)
    {a b : G → ℝ} (ha : ∀ g, 0 ≤ a g) (hb : ∀ g, 0 ≤ b g)
    (hsum : ∑ g : G, (a g + b g) = 1) :
    (∃ (μ : Measure (ℝ × ZMod 2 × G)) (_ : IsProbabilityMeasure μ),
        μ.toSignedMeasure =
          (lambdaSigned G σ σ' m m').conv (tauDiscreteMeasure a b).toSignedMeasure) ↔
      ∀ g : G, 0 < a g + b g →
        |(a g - b g) / (a g + b g)| ≤
          Real.sqrt (σ' / σ) * Real.exp (-((m - m') ^ 2 / (4 * (σ - σ')))) := by
  let s : SignedMeasure (ℝ × ZMod 2 × G) :=
    (lambdaSigned G σ σ' m m').conv (tauDiscreteMeasure a b).toSignedMeasure
  let C : ℝ := Real.sqrt (σ' / σ) * Real.exp (-((m - m') ^ 2 / (4 * (σ - σ'))))
  have hslice_factor : ∀ (m₀ : ZMod 2) (g : G) (hpos : 0 < a g + b g) (E : Set ℝ)
      (hE : MeasurableSet E),
      s (E ×ˢ ({(m₀, g)} : Set (ZMod 2 × G))) =
        ((a g + b g) / 2) *
          ((feldmanGaussian σ m).toSignedMeasure -
            ((if m₀ = 0 then b g - a g else a g - b g) / (a g + b g)) •
              (feldmanGaussian σ' m').toSignedMeasure) E := by
    intro m₀ g hpos E hE
    dsimp only [s]
    rw [lambdaSigned_conv_tau_slice _ _ _ _ ha hb m₀ g hE, sub_apply, smul_apply, smul_eq_mul,
      Measure.toSignedMeasure_apply_measurable hE, Measure.toSignedMeasure_apply_measurable hE]
    field_simp [hpos.ne']
  constructor
  · rintro ⟨μ, hμ, hEq⟩ g hpos
    have hle : ∀ m₀ : ZMod 2, (if m₀ = 0 then b g - a g else a g - b g) / (a g + b g) ≤ C := by
      intro m₀
      rw [← gaussian_sub_smul_nonneg_iff hσ' hσ'σ m m']
      intro E hE
      have hnn : 0 ≤ s (E ×ˢ ({(m₀, g)} : Set (ZMod 2 × G))) := by
        dsimp only [s]
        rw [← hEq, Measure.toSignedMeasure_apply_measurable (hE.prod (measurableSet_singleton _))]
        exact measureReal_nonneg
      rw [hslice_factor m₀ g hpos E hE] at hnn
      exact nonneg_of_mul_nonneg_right hnn (by positivity)
    have h0 := hle 0
    have h1 := hle 1
    simp only [↓reduceIte, one_ne_zero] at h0 h1
    rw [abs_le]
    refine ⟨?_, h1⟩
    have hneg_eq : -((a g - b g) / (a g + b g)) = (b g - a g) / (a g + b g) := by ring
    linarith
  · intro hbound
    have hslice_decomp : ∀ (A : Set (ℝ × ZMod 2 × G)), MeasurableSet A →
        s A = ∑ p : ZMod 2 × G,
          s (((fun t : ℝ ↦ (t, p.1, p.2)) ⁻¹' A) ×ˢ ({p} : Set (ZMod 2 × G))) := by
      intro A hA
      let slice : ZMod 2 × G → Set (ℝ × ZMod 2 × G) :=
        fun p ↦ ((fun t : ℝ ↦ (t, p.1, p.2)) ⁻¹' A) ×ˢ ({p} : Set (ZMod 2 × G))
      have hA_eq : A = ⋃ p ∈ (Finset.univ : Finset (ZMod 2 × G)), slice p := by
        ext ⟨t, m₀, g₀⟩; simp [slice]
      have hmeas_sl : ∀ p ∈ (Finset.univ : Finset (ZMod 2 × G)), MeasurableSet (slice p) :=
        fun p _ ↦
          (hA.preimage (measurable_id.prodMk (measurable_const.prodMk measurable_const))).prod
            (measurableSet_singleton p)
      have hdisj_sl : ((Finset.univ : Finset (ZMod 2 × G)) : Set (ZMod 2 × G)).PairwiseDisjoint
          slice := by
        intro p _ q _ hpq
        change Disjoint (slice p) (slice q)
        rw [Set.disjoint_left]
        rintro ⟨t, r⟩ ⟨_, hrp⟩ ⟨_, hrq⟩
        exact hpq (hrp.symm.trans hrq)
      conv_lhs => rw [hA_eq]
      exact signedMeasure_finset_biUnion s Finset.univ hmeas_sl hdisj_sl
    have huniv : s Set.univ = 1 := by
      rw [hslice_decomp Set.univ MeasurableSet.univ, Fintype.sum_prod_type, sum_zmodTwo]
      have hpre_u : ∀ (n : ZMod 2) (g : G),
          (fun t : ℝ ↦ (t, n, g)) ⁻¹' (Set.univ : Set (ℝ × ZMod 2 × G)) = Set.univ := fun _ _ ↦ rfl
      simp_rw [hpre_u]
      dsimp only [s]
      simp_rw [lambdaSigned_conv_tau_slice _ _ _ _ ha hb _ _ MeasurableSet.univ,
        probReal_univ, mul_one]
      rw [← Finset.sum_add_distrib]
      convert hsum using 1
      refine Finset.sum_congr rfl fun g _ ↦ by simp; ring
    refine exists_prob_of_signedMeasure_nonneg huniv fun A hA ↦ ?_
    rw [hslice_decomp A hA]
    refine Finset.sum_nonneg fun ⟨m₀, g⟩ _ ↦ ?_
    let E : Set ℝ := (fun t : ℝ ↦ (t, m₀, g)) ⁻¹' A
    have hE : MeasurableSet E :=
      hA.preimage (measurable_id.prodMk (measurable_const.prodMk measurable_const))
    change 0 ≤ s (E ×ˢ ({(m₀, g)} : Set (ZMod 2 × G)))
    rcases eq_or_lt_of_le (add_nonneg (ha g) (hb g)) with hzero | hpos
    · have hag : a g = 0 := by linarith [ha g, hb g]
      have hbg : b g = 0 := by linarith [ha g, hb g]
      dsimp only [s]
      rw [lambdaSigned_conv_tau_slice _ _ _ _ ha hb m₀ g hE, hag, hbg]
      simp
    · rw [hslice_factor m₀ g hpos E hE]
      refine mul_nonneg (by positivity)
        ((gaussian_sub_smul_nonneg_iff hσ' hσ'σ m m' _).mpr ?_ E hE)
      have habs := abs_le.mp (hbound g hpos)
      rcases zmodTwo_cases m₀ with rfl | rfl
      · simp only [↓reduceIte]
        have hneg : -((a g - b g) / (a g + b g)) = (b g - a g) / (a g + b g) := by ring
        linarith [habs.1]
      · simp only [one_ne_zero, ↓reduceIte]
        exact habs.2

/-- Any probability measure `τ` on `ℝ × ZMod 2 × G` concentrated on `{p | p.1 = 0}` equals
`tauDiscreteMeasure a b` with weights `a g = τ.real {(0, 0, g)}` and `b g = τ.real {(0, 1, g)}`
summing to `1`. -/
theorem eq_tauDiscreteMeasure_of_ae_fst_eq_zero {G : Type*} [AddCommGroup G] [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G]
    {τ : Measure (ℝ × ZMod 2 × G)} [IsProbabilityMeasure τ]
    (hτ : ∀ᵐ p ∂τ, p.1 = 0) :
    let a : G → ℝ := fun g ↦ τ.real {((0 : ℝ), (0 : ZMod 2), g)}
    let b : G → ℝ := fun g ↦ τ.real {((0 : ℝ), (1 : ZMod 2), g)}
    (∀ g, 0 ≤ a g) ∧ (∀ g, 0 ≤ b g) ∧ (∑ g : G, (a g + b g) = 1) ∧
      τ = tauDiscreteMeasure a b := by
  intro a b
  have ha : ∀ g, 0 ≤ a g := fun _ ↦ measureReal_nonneg
  have hb : ∀ g, 0 ≤ b g := fun _ ↦ measureReal_nonneg
  have hEq : τ = tauDiscreteMeasure a b := by
    ext S hS
    let Z : Set (ℝ × ZMod 2 × G) := {p | p.1 = 0}
    have hZ_compl : τ Zᶜ = 0 := ae_iff.mp hτ
    have hSZ : τ S = τ (S ∩ Z) := by
      have hZ_meas : MeasurableSet Z := (measurableSet_singleton (0 : ℝ)).preimage measurable_fst
      conv_lhs => rw [(Set.inter_union_compl S Z).symm]
      rw [measure_union (Disjoint.mono Set.inter_subset_right Set.inter_subset_right
          disjoint_compl_right) (hS.inter hZ_meas.compl),
        measure_mono_null Set.inter_subset_right hZ_compl, add_zero]
    have hdecomp : S ∩ Z =
        (⋃ g ∈ (Finset.univ : Finset G), S ∩ {((0 : ℝ), (0 : ZMod 2), g)}) ∪
        (⋃ g ∈ (Finset.univ : Finset G), S ∩ {((0 : ℝ), (1 : ZMod 2), g)}) := by
      ext ⟨t, m, g⟩; rcases zmodTwo_cases m with rfl | rfl <;> simp [Z]
    have hdisj_g : ∀ m₀ : ZMod 2, ((Finset.univ : Finset G) : Set G).PairwiseDisjoint
        (fun g ↦ S ∩ {((0 : ℝ), m₀, g)}) := by
      intro m₀ g₁ _ g₂ _ hne
      change Disjoint (S ∩ {((0 : ℝ), m₀, g₁)}) (S ∩ {((0 : ℝ), m₀, g₂)})
      rw [Set.disjoint_left]
      rintro p ⟨_, hp1⟩ ⟨_, hp2⟩
      simp only [Set.mem_singleton_iff] at hp1 hp2
      exact hne (congrArg (fun q : ℝ × ZMod 2 × G ↦ q.2.2) (hp1.symm.trans hp2))
    have hdisj_01 :
        Disjoint (⋃ g ∈ (Finset.univ : Finset G), S ∩ {((0 : ℝ), (0 : ZMod 2), g)})
          (⋃ g ∈ (Finset.univ : Finset G), S ∩ {((0 : ℝ), (1 : ZMod 2), g)}) := by
      rw [Set.disjoint_iUnion₂_left]; intro g₁ _
      rw [Set.disjoint_iUnion₂_right]; intro g₂ _
      rw [Set.disjoint_left]
      rintro p ⟨_, hp1⟩ ⟨_, hp2⟩
      simp only [Set.mem_singleton_iff] at hp1 hp2
      exact zero_ne_one (congrArg (fun q : ℝ × ZMod 2 × G ↦ q.2.1) (hp1.symm.trans hp2))
    have hpt : ∀ x : ℝ × ZMod 2 × G,
        τ (S ∩ {x}) = ENNReal.ofReal (τ.real {x}) * Measure.dirac x S := fun x ↦ by
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top τ {x}), Measure.dirac_apply' x hS]
      by_cases hx : x ∈ S
      · have hS_inter : S ∩ {x} = {x} := by ext y; simp [hx]
        rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one, hS_inter]
      · have hS_inter : S ∩ {x} = ∅ := by ext y; simp [hx]
        rw [Set.indicator_of_notMem hx, mul_zero, hS_inter, measure_empty]
    rw [hSZ, hdecomp,
      measure_union hdisj_01 (Finset.measurableSet_biUnion _ fun _ _ ↦
        hS.inter (measurableSet_singleton _)),
      measure_biUnion_finset (hdisj_g 0) (fun _ _ ↦ hS.inter (measurableSet_singleton _)),
      measure_biUnion_finset (hdisj_g 1) (fun _ _ ↦ hS.inter (measurableSet_singleton _))]
    simp_rw [hpt]
    simp only [tauDiscreteMeasure, add_apply, measure_finset_sum_apply, smul_apply, smul_eq_mul,
      a, b]
  have hsum : ∑ g : G, (a g + b g) = 1 := by
    have huniv := congrArg (fun μ : Measure (ℝ × ZMod 2 × G) ↦ μ Set.univ) hEq
    rw [measure_univ] at huniv
    simp only [tauDiscreteMeasure, add_apply, measure_finset_sum_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one] at huniv
    rw [← Finset.sum_add_distrib] at huniv
    simp_rw [← ENNReal.ofReal_add (ha _) (hb _)] at huniv
    rw [← ENNReal.ofReal_sum_of_nonneg (fun g _ ↦ add_nonneg (ha g) (hb g)),
      ← ENNReal.ofReal_one] at huniv
    exact (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun g _ ↦ add_nonneg (ha g) (hb g))
      zero_le_one).mp huniv.symm
  exact ⟨ha, hb, hsum, hEq⟩

end SignedConvLambdaTau

/-! ### Part 2: Odd-Order Finite Abelian Heyde Theorem (`\label{le2}`) -/

section OddFiniteAbelianHeyde

/-- The kernel `Ker(I + α) = {g ∈ G | g + α g = 0}` of an automorphism `α : G ≃+ G`. -/
def kerOneAdd {G : Type*} [AddCommGroup G] (α : G ≃+ G) : AddSubgroup G :=
  (AddMonoidHom.id G + α.toAddMonoidHom).ker

/-- Membership criterion for `kerOneAdd α`. -/
@[simp]
theorem mem_kerOneAdd_iff {G : Type*} [AddCommGroup G] (α : G ≃+ G) {g : G} :
    g ∈ kerOneAdd α ↔ g + α g = 0 := by rfl

/-- Lift an algebraic automorphism `α : G ≃+ G` to a topological automorphism on a discrete
additive group `G`. -/
def discreteContinuousAddEquiv {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] (α : G ≃+ G) : G ≃ₜ+ G where
  toAddEquiv := α
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- Evaluation of `discreteContinuousAddEquiv α`. -/
@[simp]
theorem discreteContinuousAddEquiv_apply {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] (α : G ≃+ G) (g : G) :
    discreteContinuousAddEquiv α g = α g := by rfl

/-- Evaluation of `(discreteContinuousAddEquiv α).symm`. -/
@[simp]
theorem discreteContinuousAddEquiv_symm_apply {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] (α : G ≃+ G) (g : G) :
    (discreteContinuousAddEquiv α).symm g = α.symm g := by rfl

private lemma finite_pontryaginDual_of_finite (G : Type*) [AddCommGroup G] [Finite G]
    [TopologicalSpace G] : Finite (PontryaginDual (Multiplicative G)) := by
  let _ : Fintype G := Fintype.ofFinite G
  let n : ℕ+ := ⟨Fintype.card G, Fintype.card_pos⟩
  let f : PontryaginDual (Multiplicative G) → (G → rootsOfUnity n ℂ) := fun χ g ↦
    ⟨Units.mk0 (χ (Multiplicative.ofAdd g) : ℂ) (Circle.coe_ne_zero _), by
      rw [mem_rootsOfUnity]
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
      have hcard : Fintype.card (Multiplicative G) = (n : ℕ) :=
        Fintype.card_congr Multiplicative.toAdd
      have hpow : (Multiplicative.ofAdd g) ^ (n : ℕ) = 1 := by
        rw [← hcard]; exact pow_card_eq_one
      calc ((χ (Multiplicative.ofAdd g) : ℂ) ^ (n : ℕ))
          = ((χ (Multiplicative.ofAdd g) ^ (n : ℕ) : Circle) : ℂ) := by simp
        _ = ((χ ((Multiplicative.ofAdd g) ^ (n : ℕ)) : Circle) : ℂ) := by rw [map_pow]
        _ = 1 := by rw [hpow, map_one, Circle.coe_one]⟩
  refine Finite.of_injective f fun χ₁ χ₂ h ↦ PontryaginDual.ext fun x ↦ ?_
  have hx := congrArg (fun u : G → rootsOfUnity n ℂ ↦ ((u x.toAdd : ℂˣ) : ℂ)) h
  simp only [f, Units.val_mk0, ofAdd_toAdd] at hx
  exact Subtype.ext hx

private lemma sum_char_group_eq {G : Type*} [AddCommGroup G] [Fintype G] [TopologicalSpace G]
    [DecidableEq (PontryaginDual (Multiplicative G))] (χ : PontryaginDual (Multiplicative G)) :
    ∑ g : G, (χ (Multiplicative.ofAdd g) : ℂ) =
      if χ = 1 then (Fintype.card G : ℂ) else 0 := by
  split_ifs with hχ
  · subst hχ; simp
  · have hex : ∃ g₀ : G, χ (Multiplicative.ofAdd g₀) ≠ 1 := by
      by_contra! hall
      exact hχ (PontryaginDual.ext fun x ↦ by rw [← ofAdd_toAdd x]; exact hall x.toAdd)
    obtain ⟨g₀, hg₀⟩ := hex
    set S : ℂ := ∑ g : G, (χ (Multiplicative.ofAdd g) : ℂ)
    have hshift : S = (χ (Multiplicative.ofAdd g₀) : ℂ) * S := by
      calc S = ∑ g : G, (χ (Multiplicative.ofAdd (g + g₀)) : ℂ) :=
            (Equiv.sum_comp (Equiv.addRight g₀) _).symm
        _ = ∑ g : G, (χ (Multiplicative.ofAdd g₀) : ℂ) * (χ (Multiplicative.ofAdd g) : ℂ) :=
            Finset.sum_congr rfl fun g _ ↦ by rw [ofAdd_add, map_mul, Circle.coe_mul, mul_comm]
        _ = (χ (Multiplicative.ofAdd g₀) : ℂ) * S := by rw [← Finset.mul_sum]
    have hsub : ((χ (Multiplicative.ofAdd g₀) : ℂ) - 1) * S = 0 := by linear_combination -hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr fun h ↦ hg₀ (Subtype.ext h))

private lemma sum_char_dual_eq {G : Type*} [AddCommGroup G] [DecidableEq G]
    [TopologicalSpace G] [DiscreteTopology G]
    [Fintype (PontryaginDual (Multiplicative G))] (g : G) :
    ∑ y : PontryaginDual (Multiplicative G), (y (Multiplicative.ofAdd g) : ℂ) =
      if g = 0 then (Fintype.card (PontryaginDual (Multiplicative G)) : ℂ) else 0 := by
  split_ifs with hg
  · subst hg; simp
  · obtain ⟨y₀, hy₀⟩ := PontryaginDual.exists_ne_one_of_ne_zero hg
    set S : ℂ := ∑ y : PontryaginDual (Multiplicative G), (y (Multiplicative.ofAdd g) : ℂ)
    have hshift : S = (y₀ (Multiplicative.ofAdd g) : ℂ) * S := by
      calc S = ∑ y : PontryaginDual (Multiplicative G),
              ((y * y₀) (Multiplicative.ofAdd g) : ℂ) :=
            (Equiv.sum_comp (Equiv.mulRight y₀) _).symm
        _ = ∑ y : PontryaginDual (Multiplicative G),
              (y₀ (Multiplicative.ofAdd g) : ℂ) * (y (Multiplicative.ofAdd g) : ℂ) :=
            Finset.sum_congr rfl fun y _ ↦ by
              rw [PontryaginDual.mul_apply, Circle.coe_mul, mul_comm]
        _ = (y₀ (Multiplicative.ofAdd g) : ℂ) * S := by rw [← Finset.mul_sum]
    have hsub : ((y₀ (Multiplicative.ofAdd g) : ℂ) - 1) * S = 0 := by linear_combination -hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr fun h ↦ hy₀ (Subtype.ext h))

private lemma fourier_inversion_dual {G : Type*} [AddCommGroup G] [Fintype G]
    [TopologicalSpace G] [Fintype (PontryaginDual (Multiplicative G))]
    (f : PontryaginDual (Multiplicative G) → ℂ) (w : PontryaginDual (Multiplicative G)) :
    ∑ g : G, (∑ y : PontryaginDual (Multiplicative G), f y * (y (Multiplicative.ofAdd g) : ℂ)) *
        ((w (Multiplicative.ofAdd g) : ℂ))⁻¹ =
      (Fintype.card G : ℂ) * f w := by
  classical
  calc ∑ g : G,
        (∑ y : PontryaginDual (Multiplicative G), f y * (y (Multiplicative.ofAdd g) : ℂ)) *
          ((w (Multiplicative.ofAdd g) : ℂ))⁻¹
      = ∑ g : G, ∑ y : PontryaginDual (Multiplicative G),
          f y * (((y * w⁻¹) (Multiplicative.ofAdd g) : Circle) : ℂ) := by
        refine Finset.sum_congr rfl fun g _ ↦ by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [mul_assoc, PontryaginDual.mul_apply, PontryaginDual.inv_apply, Circle.coe_mul,
            Circle.coe_inv]
    _ = ∑ y : PontryaginDual (Multiplicative G),
          f y * ∑ g : G, (((y * w⁻¹) (Multiplicative.ofAdd g) : Circle) : ℂ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ by rw [← Finset.mul_sum]
    _ = ∑ y : PontryaginDual (Multiplicative G),
          f y * (if y * w⁻¹ = 1 then (Fintype.card G : ℂ) else 0) :=
        Finset.sum_congr rfl fun y _ ↦ by rw [sum_char_group_eq]
    _ = (Fintype.card G : ℂ) * f w := by
        rw [Finset.sum_eq_single w]
        · simp [mul_comm]
        · intro y _ hne
          have hne' : y * w⁻¹ ≠ 1 := fun h ↦ hne (mul_inv_eq_one.mp h)
          simp [hne']
        · intro h; exact absurd (Finset.mem_univ w) h

private lemma dft_heyde_identity {G : Type*} [AddCommGroup G] [DecidableEq G]
    [TopologicalSpace G] [DiscreteTopology G] [Fintype (PontryaginDual (Multiplicative G))]
    (α : G ≃+ G) (ψ₁ ψ₂ : PontryaginDual (Multiplicative G) → ℂ)
    (hψ : ∀ u v : PontryaginDual (Multiplicative G),
      ψ₁ (u * v) + ψ₂ (u * adjointAut (discreteContinuousAddEquiv α) v) =
        ψ₁ (u * v⁻¹) + ψ₂ (u * (adjointAut (discreteContinuousAddEquiv α) v)⁻¹))
    (g h : G) :
    let c₁ : G → ℂ := fun x ↦
      ∑ y : PontryaginDual (Multiplicative G), ψ₁ y * (y (Multiplicative.ofAdd x) : ℂ)
    let c₂ : G → ℂ := fun x ↦
      ∑ y : PontryaginDual (Multiplicative G), ψ₂ y * (y (Multiplicative.ofAdd x) : ℂ)
    (if h = g then c₁ g else 0) + (if h = α g then c₂ g else 0) =
      (if h = -g then c₁ g else 0) + (if h = -α g then c₂ g else 0) := by
  intro c₁ c₂
  let Y := PontryaginDual (Multiplicative G)
  let αDual := adjointAut (discreteContinuousAddEquiv α)
  have hshift_term : ∀ (ψ : Y → ℂ) (φ : Y → Y) (k : G)
      (_ : ∀ v : Y, φ v (Multiplicative.ofAdd g) = v (Multiplicative.ofAdd k)),
      ∑ v : Y, ∑ u : Y,
          ψ (u * φ v) * (u (Multiplicative.ofAdd g) : ℂ) * (v (Multiplicative.ofAdd h) : ℂ) =
        (Fintype.card Y : ℂ) *
          (if h = k then ∑ y : Y, ψ y * (y (Multiplicative.ofAdd g) : ℂ) else 0) := by
    intro ψ φ k hφ
    have hinner : ∀ v : Y,
        ∑ u : Y, ψ (u * φ v) * (u (Multiplicative.ofAdd g) : ℂ) *
            (v (Multiplicative.ofAdd h) : ℂ) =
          (∑ y : Y, ψ y * (y (Multiplicative.ofAdd g) : ℂ)) *
            (v (Multiplicative.ofAdd (h - k)) : ℂ) := fun v ↦ by
      calc ∑ u : Y, ψ (u * φ v) * (u (Multiplicative.ofAdd g) : ℂ) *
              (v (Multiplicative.ofAdd h) : ℂ)
          = ∑ u : Y, ψ (u * φ v) * (((u * φ v) * (φ v)⁻¹) (Multiplicative.ofAdd g) : ℂ) *
              (v (Multiplicative.ofAdd h) : ℂ) :=
            Finset.sum_congr rfl fun u _ ↦ by simp
        _ = ∑ y : Y, ψ y * ((y * (φ v)⁻¹) (Multiplicative.ofAdd g) : ℂ) *
              (v (Multiplicative.ofAdd h) : ℂ) :=
            Equiv.sum_comp (Equiv.mulRight (φ v)) (fun y ↦
              ψ y * ((y * (φ v)⁻¹) (Multiplicative.ofAdd g) : ℂ) *
                (v (Multiplicative.ofAdd h) : ℂ))
        _ = ∑ y : Y, (ψ y * (y (Multiplicative.ofAdd g) : ℂ)) *
              (v (Multiplicative.ofAdd (h - k)) : ℂ) :=
            Finset.sum_congr rfl fun y _ ↦ by
              rw [PontryaginDual.mul_apply, PontryaginDual.inv_apply, hφ v, Circle.coe_mul,
                Circle.coe_inv, sub_eq_add_neg, ofAdd_add, ofAdd_neg, map_mul, map_inv,
                Circle.coe_mul, Circle.coe_inv]; ring
        _ = (∑ y : Y, ψ y * (y (Multiplicative.ofAdd g) : ℂ)) *
              (v (Multiplicative.ofAdd (h - k)) : ℂ) := by rw [← Finset.sum_mul]
    rw [Finset.sum_congr rfl fun v _ ↦ hinner v, ← Finset.mul_sum, sum_char_dual_eq]
    by_cases hhk : h = k
    · subst hhk; simp [Y, mul_comm]
    · have hsub : h - k ≠ 0 := sub_ne_zero.mpr hhk
      simp [hhk, hsub]
  have h1 := hshift_term ψ₁ (fun v ↦ v) g (fun _ ↦ rfl)
  have h2 := hshift_term ψ₂ (fun v ↦ αDual v) (α g) (fun v ↦ by
    rw [adjointAut_apply, discreteContinuousAddEquiv_apply])
  have h3 := hshift_term ψ₁ (fun v ↦ v⁻¹) (-g) (fun v ↦ by
    rw [PontryaginDual.inv_apply, ofAdd_neg, map_inv])
  have h4 := hshift_term ψ₂ (fun v ↦ (αDual v)⁻¹) (-α g) (fun v ↦ by
    rw [PontryaginDual.inv_apply, adjointAut_apply, discreteContinuousAddEquiv_apply,
      ofAdd_neg, map_inv])
  have hsum_eq :
      (∑ v : Y, ∑ u : Y,
          (ψ₁ (u * v) + ψ₂ (u * αDual v)) *
            (u (Multiplicative.ofAdd g) : ℂ) * (v (Multiplicative.ofAdd h) : ℂ)) =
      (∑ v : Y, ∑ u : Y,
          (ψ₁ (u * v⁻¹) + ψ₂ (u * (αDual v)⁻¹)) *
            (u (Multiplicative.ofAdd g) : ℂ) * (v (Multiplicative.ofAdd h) : ℂ)) :=
    Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by rw [hψ u v]
  simp_rw [add_mul, Finset.sum_add_distrib] at hsum_eq
  rw [h1, h2, h3, h4, ← mul_add, ← mul_add] at hsum_eq
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hsum_eq

private lemma norm_charFun_eq_one_on_im_one_add {G : Type*} [AddCommGroup G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G]
    (hno2 : ∀ g : G, g + g = 0 → g = 0) (α : G ≃+ G)
    {μ₁ μ₂ : Measure G} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁_ne : ∀ y : PontryaginDual (Multiplicative G), μ₁.pontryaginCharFun y ≠ 0)
    (hμ₂_ne : ∀ y : PontryaginDual (Multiplicative G), μ₂.pontryaginCharFun y ≠ 0)
    (hheyde : heydeEq (discreteContinuousAddEquiv α) μ₁ μ₂)
    (w : PontryaginDual (Multiplicative G)) :
    ‖μ₁.pontryaginCharFun (w * adjointAut (discreteContinuousAddEquiv α) w)‖ = 1 ∧
      ‖μ₂.pontryaginCharFun (w * adjointAut (discreteContinuousAddEquiv α) w)‖ = 1 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have _ : Finite (PontryaginDual (Multiplicative G)) := finite_pontryaginDual_of_finite G
  let _ : Fintype (PontryaginDual (Multiplicative G)) := Fintype.ofFinite _
  let Y := PontryaginDual (Multiplicative G)
  let αDual := adjointAut (discreteContinuousAddEquiv α)
  let ψ₁ : Y → ℝ := fun y ↦ Real.log (‖μ₁.pontryaginCharFun y‖ ^ 2)
  let ψ₂ : Y → ℝ := fun y ↦ Real.log (‖μ₂.pontryaginCharFun y‖ ^ 2)
  have hψ_le : ∀ y : Y, ψ₁ y ≤ 0 ∧ ψ₂ y ≤ 0 := fun y ↦
    ⟨Real.log_nonpos (sq_nonneg _) (by
        nlinarith [Measure.norm_pontryaginCharFun_le_one μ₁ y,
          norm_nonneg (μ₁.pontryaginCharFun y)]),
      Real.log_nonpos (sq_nonneg _) (by
        nlinarith [Measure.norm_pontryaginCharFun_le_one μ₂ y,
          norm_nonneg (μ₂.pontryaginCharFun y)])⟩
  have hψ_eq : ∀ u v : Y,
      ((ψ₁ (u * v) : ℂ) + (ψ₂ (u * αDual v) : ℂ)) =
        ((ψ₁ (u * v⁻¹) : ℂ) + (ψ₂ (u * (αDual v)⁻¹) : ℂ)) := fun u v ↦ by
    have hnorm := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) ((heydeEq_def _ _ _).mp hheyde u v)
    simp only [norm_mul, mul_pow] at hnorm
    have hlog := congrArg Real.log hnorm
    rw [Real.log_mul (sq_pos_of_pos (norm_pos_iff.mpr (hμ₁_ne _))).ne'
        (sq_pos_of_pos (norm_pos_iff.mpr (hμ₂_ne _))).ne',
      Real.log_mul (sq_pos_of_pos (norm_pos_iff.mpr (hμ₁_ne _))).ne'
        (sq_pos_of_pos (norm_pos_iff.mpr (hμ₂_ne _))).ne'] at hlog
    exact_mod_cast hlog
  let c₁ : G → ℂ := fun x ↦ ∑ y : Y, (ψ₁ y : ℂ) * (y (Multiplicative.ofAdd x) : ℂ)
  let c₂ : G → ℂ := fun x ↦ ∑ y : Y, (ψ₂ y : ℂ) * (y (Multiplicative.ofAdd x) : ℂ)
  have hc_sum_zero : ∀ g : G, g ∉ kerOneAdd α → c₁ g + c₂ g = 0 := by
    intro g hg
    rw [mem_kerOneAdd_iff] at hg
    have hg_ne_neg_αg : g ≠ -α g := fun h ↦ hg (by nth_rw 1 [h]; exact neg_add_cancel (α g))
    have hαg_ne_neg_g : α g ≠ -g := fun h ↦ hg (by rw [h, add_neg_cancel])
    have hg_ne_zero : g ≠ 0 := fun h ↦ hg (by simp [h])
    have hg_ne_neg : g ≠ -g := fun h ↦ hg_ne_zero (hno2 g (by nth_rw 2 [h]; exact add_neg_cancel g))
    have hαg_ne_neg : α g ≠ -α g := fun h ↦
      hg_ne_zero (α.injective ((hno2 (α g) (by nth_rw 2 [h]; exact add_neg_cancel (α g))).trans
        (map_zero α).symm))
    have hdg := dft_heyde_identity α (fun y ↦ (ψ₁ y : ℂ)) (fun y ↦ (ψ₂ y : ℂ)) hψ_eq g g
    dsimp only at hdg
    by_cases hfix : g = α g
    · rw [ite_eq_left rfl, ite_eq_left hfix, ite_eq_right hg_ne_neg,
        ite_eq_right hg_ne_neg_αg, add_zero] at hdg
      exact hdg
    · rw [ite_eq_left rfl, ite_eq_right hfix, ite_eq_right hg_ne_neg,
        ite_eq_right hg_ne_neg_αg, add_zero, add_zero] at hdg
      have hdα := dft_heyde_identity α (fun y ↦ (ψ₁ y : ℂ)) (fun y ↦ (ψ₂ y : ℂ)) hψ_eq g (α g)
      dsimp only at hdα
      rw [ite_eq_right (Ne.symm hfix), ite_eq_left rfl, ite_eq_right hαg_ne_neg_g,
        ite_eq_right hαg_ne_neg, zero_add, add_zero] at hdα
      dsimp only [c₁, c₂]
      rw [hdg, hdα, add_zero]
  have hinv_const : ∀ u : Y,
      (Fintype.card G : ℂ) * ((ψ₁ (u * αDual u) : ℂ) + (ψ₂ (u * αDual u) : ℂ)) =
        ∑ g ∈ Finset.univ.filter (fun g : G ↦ g ∈ kerOneAdd α), (c₁ g + c₂ g) := by
    intro u
    have hinv : (Fintype.card G : ℂ) * ((ψ₁ (u * αDual u) : ℂ) + (ψ₂ (u * αDual u) : ℂ)) =
        ∑ g : G, (c₁ g + c₂ g) * (((u * αDual u) (Multiplicative.ofAdd g) : ℂ))⁻¹ := by
      rw [← fourier_inversion_dual (fun y : Y ↦ (ψ₁ y : ℂ) + (ψ₂ y : ℂ)) (u * αDual u)]
      refine Finset.sum_congr rfl fun g _ ↦ by
        congr 1; simp_rw [add_mul, Finset.sum_add_distrib]; rfl
    rw [hinv, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun g : G ↦ g ∈ kerOneAdd α)]
    have hnot : ∑ g ∈ Finset.univ.filter (fun g : G ↦ g ∉ kerOneAdd α),
        (c₁ g + c₂ g) * (((u * αDual u) (Multiplicative.ofAdd g) : ℂ))⁻¹ = 0 :=
      Finset.sum_eq_zero fun g hg ↦ by rw [hc_sum_zero g (Finset.mem_filter.mp hg).2, zero_mul]
    rw [hnot, add_zero]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    have hmem : g + α g = 0 := (mem_kerOneAdd_iff α).mp (Finset.mem_filter.mp hg).2
    have hval : (u * αDual u) (Multiplicative.ofAdd g) = 1 := by
      rw [PontryaginDual.mul_apply, adjointAut_apply, discreteContinuousAddEquiv_apply,
        ← map_mul, ← ofAdd_add, hmem, ofAdd_zero, map_one]
    rw [hval, Circle.coe_one, inv_one, mul_one]
  have hval_eq := (hinv_const w).trans (hinv_const 1).symm
  have h1 : (1 : Y) * αDual 1 = 1 := by simp [αDual]
  have hψ1_one : ψ₁ 1 = 0 := by simp [ψ₁]
  have hψ2_one : ψ₂ 1 = 0 := by simp [ψ₂]
  rw [h1, hψ1_one, hψ2_one, Complex.ofReal_zero, add_zero, mul_zero] at hval_eq
  have hsum_zero : ψ₁ (w * αDual w) + ψ₂ (w * αDual w) = 0 := by
    apply Complex.ofReal_eq_zero.mp
    push_cast
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (hval_eq.trans (mul_zero _).symm)
  have hle := hψ_le (w * αDual w)
  have hnorm_one : ∀ {z : ℂ}, z ≠ 0 → Real.log (‖z‖ ^ 2) = 0 → ‖z‖ = 1 := fun {z} hz hlog ↦ by
    have hpos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
    have hsq : ‖z‖ ^ 2 = 1 := by rcases Real.log_eq_zero.mp hlog with h | h | h <;> linarith
    nlinarith [norm_nonneg z]
  exact ⟨hnorm_one (hμ₁_ne _) (by linarith), hnorm_one (hμ₂_ne _) (by linarith)⟩

private lemma exists_pos_singleton_of_prob {G : Type*} [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (μ : Measure G) [IsProbabilityMeasure μ] :
    ∃ g : G, μ {g} ≠ 0 := by
  let _ : Fintype G := Fintype.ofFinite G
  by_contra! hall
  have huniv : μ Set.univ = 0 := by
    have hEq : (Set.univ : Set G) = ⋃ g ∈ (Finset.univ : Finset G), ({g} : Set G) := by
      ext g; simp
    have hdisj : ((Finset.univ : Finset G) : Set G).PairwiseDisjoint (fun g : G ↦ ({g} : Set G)) :=
      fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
    rw [hEq, measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _)]
    exact Finset.sum_eq_zero fun g _ ↦ hall g
  rw [measure_univ] at huniv
  exact one_ne_zero huniv

private lemma measure_compl_eq_zero_of_singletons {G : Type*} [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (μ : Measure G) (S : Set G)
    (h : ∀ g ∉ S, μ {g} = 0) : μ Sᶜ = 0 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hEq : Sᶜ = ⋃ g ∈ Finset.univ.filter (fun g : G ↦ g ∉ S), ({g} : Set G) := by ext g; simp
  have hdisj : ((Finset.univ.filter (fun g : G ↦ g ∉ S) : Finset G) : Set G).PairwiseDisjoint
      (fun g : G ↦ ({g} : Set G)) :=
    fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  rw [hEq, measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _)]
  exact Finset.sum_eq_zero fun g hg ↦ h g (Finset.mem_filter.mp hg).2

private lemma exists_shift_kerOneAdd_of_norm_eq_one {G : Type*} [AddCommGroup G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    (α : G ≃+ G) {μ : Measure G} [IsProbabilityMeasure μ]
    (hnorm : ∀ w : PontryaginDual (Multiplicative G),
      ‖μ.pontryaginCharFun (w * adjointAut (discreteContinuousAddEquiv α) w)‖ = 1) :
    ∃ (ω : Measure G) (_ : IsProbabilityMeasure ω) (g₀ : G),
      ω (kerOneAdd α : Set G)ᶜ = 0 ∧ μ = ω ∗ Measure.dirac g₀ := by
  let αDual := adjointAut (discreteContinuousAddEquiv α)
  let H : Set (PontryaginDual (Multiplicative G)) := Set.range (fun w ↦ w * αDual w)
  let ν : Measure G := μ ∗ μ.map (negAut G)
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    change ((μ.prod (μ.map (negAut G))).map (fun p : G × G ↦ p.1 + p.2)) Set.univ = 1
    rw [Measure.map_apply measurable_add MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hν_char : ∀ y ∈ H, ν.pontryaginCharFun y = 1 := by
    rintro y ⟨w, rfl⟩
    change (μ ∗ μ.map (negAut G : G →ₜ+ G)).pontryaginCharFun (w * αDual w) = 1
    rw [Measure.pontryaginCharFun_conv, Measure.pontryaginCharFun_map, ← adjointAut_def,
      adjointAut_neg, Measure.pontryaginCharFun_inv, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      hnorm w]
    simp
  have hν_ann : ν (annihilator G H : Set G)ᶜ = 0 :=
    ae_mem_annihilator_of_charFun_eq_one hν_char
  have hann_eq : (annihilator G H : Set G) = (kerOneAdd α : Set G) := by
    ext g
    simp only [SetLike.mem_coe, mem_annihilator_iff, mem_kerOneAdd_iff, H, Set.mem_range]
    constructor
    · intro hg
      by_contra hne
      obtain ⟨w, hw⟩ := PontryaginDual.exists_ne_one_of_ne_zero hne
      have h1 := hg (w * αDual w) ⟨w, rfl⟩
      rw [PontryaginDual.mul_apply, adjointAut_apply, discreteContinuousAddEquiv_apply,
        ← map_mul, ← ofAdd_add] at h1
      exact hw h1
    · rintro hg _ ⟨w, rfl⟩
      rw [PontryaginDual.mul_apply, adjointAut_apply, discreteContinuousAddEquiv_apply,
        ← map_mul, ← ofAdd_add, hg, ofAdd_zero, map_one]
  rw [hann_eq] at hν_ann
  obtain ⟨g₀, hg₀_ne⟩ := exists_pos_singleton_of_prob μ
  let ω : Measure G := μ ∗ Measure.dirac (-g₀)
  have hω_map : ω = μ.map (fun x ↦ (-g₀) + x) := by
    dsimp only [ω]; rw [Measure.conv_comm, Measure.dirac_conv]
  have hω_prob : IsProbabilityMeasure ω := by rw [hω_map]; infer_instance
  have hω_supp : ω (kerOneAdd α : Set G)ᶜ = 0 := by
    refine measure_compl_eq_zero_of_singletons ω (kerOneAdd α : Set G) fun z hz ↦ ?_
    have hωz : ω {z} = μ {z + g₀} := by
      rw [hω_map, Measure.map_apply (measurable_const_add (-g₀)) (measurableSet_singleton z)]
      congr 1; ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor <;> intro hx
      · rw [← hx]; abel
      · rw [hx]; abel
    rw [hωz]
    by_contra hne
    have hprod_le : μ {z + g₀} * μ {g₀} ≤ ν {z} := by
      have hmap_neg : (μ.map (negAut G)) {-g₀} = μ {g₀} := by
        rw [Measure.map_apply (map_continuous (negAut G)).measurable (measurableSet_singleton _)]
        congr 1; ext x; simp
      rw [← hmap_neg, ← Measure.prod_prod]
      change (μ.prod (μ.map (negAut G))) ({z + g₀} ×ˢ {-g₀}) ≤
        ((μ.prod (μ.map (negAut G))).map (fun p : G × G ↦ p.1 + p.2)) {z}
      rw [Measure.map_apply measurable_add (measurableSet_singleton z)]
      refine measure_mono ?_
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      simp only [Set.mem_singleton_iff] at hx hy; simp [hx, hy]
    have hνz : ν {z} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hz) hν_ann
    rw [hνz, nonpos_iff_eq_zero, mul_eq_zero] at hprod_le
    exact hprod_le.elim hne hg₀_ne
  refine ⟨ω, hω_prob, g₀, hω_supp, ?_⟩
  dsimp only [ω]
  rw [Measure.conv_assoc, Measure.dirac_conv,
    Measure.map_dirac' (measurable_const_add (-g₀)) g₀, neg_add_cancel, Measure.conv_dirac_zero]

private lemma pontryaginCharFun_adjointAut_of_kerOneAdd {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G]
    (α : G ≃+ G) {ω : Measure G} (hω : ω (kerOneAdd α : Set G)ᶜ = 0)
    (u v : PontryaginDual (Multiplicative G)) :
    ω.pontryaginCharFun (u * adjointAut (discreteContinuousAddEquiv α) v) =
        ω.pontryaginCharFun (u * v⁻¹) ∧
      ω.pontryaginCharFun (u * (adjointAut (discreteContinuousAddEquiv α) v)⁻¹) =
        ω.pontryaginCharFun (u * v) := by
  have hae : ∀ᵐ x ∂ω, x ∈ (kerOneAdd α : Set G) := mem_ae_iff.mpr hω
  constructor <;> rw [Measure.pontryaginCharFun_apply, Measure.pontryaginCharFun_apply] <;>
    refine integral_congr_ae (hae.mono fun x hx ↦ ?_)
  · have hαx : α x = -x := eq_neg_of_add_eq_zero_right ((mem_kerOneAdd_iff α).mp hx)
    change ((u * adjointAut (discreteContinuousAddEquiv α) v) (Multiplicative.ofAdd x) : ℂ) =
      ((u * v⁻¹) (Multiplicative.ofAdd x) : ℂ)
    rw [PontryaginDual.mul_apply, PontryaginDual.mul_apply, adjointAut_apply,
      discreteContinuousAddEquiv_apply, hαx, ofAdd_neg, map_inv, PontryaginDual.inv_apply]
  · have hαx : α x = -x := eq_neg_of_add_eq_zero_right ((mem_kerOneAdd_iff α).mp hx)
    change ((u * (adjointAut (discreteContinuousAddEquiv α) v)⁻¹) (Multiplicative.ofAdd x) : ℂ) =
      ((u * v) (Multiplicative.ofAdd x) : ℂ)
    rw [PontryaginDual.mul_apply, PontryaginDual.mul_apply, PontryaginDual.inv_apply,
      adjointAut_apply, discreteContinuousAddEquiv_apply, hαx, ofAdd_neg, map_inv, inv_inv]

/-- **Odd-order finite Abelian Heyde factorization (characteristic-function balanced form)**: on a
finite Abelian group `G` containing no elements of order `2` with automorphism `α : G ≃+ G`, any
pair of probability measures `μ₁, μ₂` with nonvanishing characteristic functions satisfying the
Heyde functional equation factors as `μ₁ = ω ∗ dirac g₁`, `μ₂ = ω ∗ dirac g₂` with `ω`
concentrated on `kerOneAdd α` and `g₁ + α g₂ = 0`. -/
theorem finiteAbelian_odd_heyde_charFun_factor_balanced {G : Type*} [AddCommGroup G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    (hno2 : ∀ g : G, g + g = 0 → g = 0) (α : G ≃+ G)
    {μ₁ μ₂ : Measure G} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁_ne : ∀ y : PontryaginDual (Multiplicative G), μ₁.pontryaginCharFun y ≠ 0)
    (hμ₂_ne : ∀ y : PontryaginDual (Multiplicative G), μ₂.pontryaginCharFun y ≠ 0)
    (hheyde : heydeEq (discreteContinuousAddEquiv α) μ₁ μ₂) :
    ∃ (ω : Measure G) (_ : IsProbabilityMeasure ω) (g₁ g₂ : G),
      ω (kerOneAdd α : Set G)ᶜ = 0 ∧
      μ₁ = ω ∗ Measure.dirac g₁ ∧
      μ₂ = ω ∗ Measure.dirac g₂ ∧
      g₁ + α g₂ = 0 := by
  have hnorm := norm_charFun_eq_one_on_im_one_add hno2 α hμ₁_ne hμ₂_ne hheyde
  obtain ⟨ω₁, hω₁_prob, g₁, hω₁_supp, hμ₁_eq⟩ :=
    exists_shift_kerOneAdd_of_norm_eq_one α (fun w ↦ (hnorm w).1)
  obtain ⟨ω₂, hω₂_prob, g₂, hω₂_supp, hμ₂_eq⟩ :=
    exists_shift_kerOneAdd_of_norm_eq_one α (fun w ↦ (hnorm w).2)
  let Y := PontryaginDual (Multiplicative G)
  let αDual := adjointAut (discreteContinuousAddEquiv α)
  let g₀ : G := g₁ + α g₂
  have hdouble_surj : Function.Surjective (fun g : G ↦ g + g) :=
    Finite.injective_iff_surjective.mp fun x y hxy ↦
      sub_eq_zero.mp (hno2 (x - y) (by
        calc (x - y) + (x - y) = (x + x) - (y + y) := by abel
          _ = 0 := sub_eq_zero.mpr hxy))
  have hsq_surj : Function.Surjective (fun v : Y ↦ v * v) := by
    have _ : Finite Y := finite_pontryaginDual_of_finite G
    refine Finite.injective_iff_surjective.mp fun v₁ v₂ hv ↦ PontryaginDual.ext fun x ↦ ?_
    obtain ⟨z, hz⟩ := hdouble_surj x.toAdd
    dsimp only at hz
    calc v₁ x = v₁ (Multiplicative.ofAdd z * Multiplicative.ofAdd z) := by
            rw [← ofAdd_add, hz, ofAdd_toAdd]
      _ = (v₁ * v₁) (Multiplicative.ofAdd z) := by rw [map_mul, PontryaginDual.mul_apply]
      _ = (v₂ * v₂) (Multiplicative.ofAdd z) :=
            congrArg (fun χ : Y ↦ χ (Multiplicative.ofAdd z)) hv
      _ = v₂ (Multiplicative.ofAdd z * Multiplicative.ofAdd z) := by
            rw [PontryaginDual.mul_apply, ← map_mul]
      _ = v₂ x := by rw [← ofAdd_add, hz, ofAdd_toAdd]
  have hω₂_char : ∀ v : Y,
      ω₂.pontryaginCharFun (v * v) =
        ω₁.pontryaginCharFun (v * v) * ((v * v) (Multiplicative.ofAdd g₀) : ℂ) := by
    intro v
    have hspec := (heydeEq_def _ _ _).mp hheyde v v
    rw [hμ₁_eq, hμ₂_eq, Measure.pontryaginCharFun_conv, Measure.pontryaginCharFun_conv,
      Measure.pontryaginCharFun_conv, Measure.pontryaginCharFun_conv,
      Measure.pontryaginCharFun_dirac, Measure.pontryaginCharFun_dirac,
      Measure.pontryaginCharFun_dirac, Measure.pontryaginCharFun_dirac,
      (pontryaginCharFun_adjointAut_of_kerOneAdd α hω₂_supp v v).1,
      (pontryaginCharFun_adjointAut_of_kerOneAdd α hω₂_supp v v).2,
      mul_inv_cancel, Measure.pontryaginCharFun_one, Measure.pontryaginCharFun_one,
      probReal_univ, probReal_univ, Complex.ofReal_one, one_mul, one_mul] at hspec
    have hdir_lhs :
        (((v * v) (Multiplicative.ofAdd g₁) : Circle) : ℂ) *
            (((v * αDual v) (Multiplicative.ofAdd g₂) : Circle) : ℂ) =
          ((v (Multiplicative.ofAdd (g₁ + g₂)) : Circle) : ℂ) *
            ((v (Multiplicative.ofAdd g₀) : Circle) : ℂ) := by
      dsimp only [αDual, g₀]
      rw [PontryaginDual.mul_apply, PontryaginDual.mul_apply, adjointAut_apply,
        discreteContinuousAddEquiv_apply, ofAdd_add, ofAdd_add, map_mul, map_mul,
        Circle.coe_mul, Circle.coe_mul, Circle.coe_mul, Circle.coe_mul]
      ring
    have hdir_rhs :
        (((1 : Y) (Multiplicative.ofAdd g₁) : Circle) : ℂ) *
            (((v * (αDual v)⁻¹) (Multiplicative.ofAdd g₂) : Circle) : ℂ) =
          ((v (Multiplicative.ofAdd (g₁ + g₂)) : Circle) : ℂ) *
            ((v (Multiplicative.ofAdd g₀) : Circle) : ℂ)⁻¹ := by
      dsimp only [Y, αDual, g₀]
      rw [PontryaginDual.one_apply, Circle.coe_one, one_mul, PontryaginDual.mul_apply,
        PontryaginDual.inv_apply, adjointAut_apply, discreteContinuousAddEquiv_apply,
        ofAdd_add, ofAdd_add, map_mul, map_mul, Circle.coe_mul, Circle.coe_mul, Circle.coe_mul,
        Circle.coe_inv, mul_inv]
      have hne : (v (Multiplicative.ofAdd g₁) : ℂ) ≠ 0 := Circle.coe_ne_zero _
      field_simp [hne]
    have hspec' :
        ((v (Multiplicative.ofAdd (g₁ + g₂)) : Circle) : ℂ) *
            (ω₁.pontryaginCharFun (v * v) * ((v (Multiplicative.ofAdd g₀) : Circle) : ℂ)) =
          ((v (Multiplicative.ofAdd (g₁ + g₂)) : Circle) : ℂ) *
            (ω₂.pontryaginCharFun (v * v) * ((v (Multiplicative.ofAdd g₀) : Circle) : ℂ)⁻¹) := by
      calc ((v (Multiplicative.ofAdd (g₁ + g₂)) : Circle) : ℂ) *
              (ω₁.pontryaginCharFun (v * v) * ((v (Multiplicative.ofAdd g₀) : Circle) : ℂ))
          = ω₁.pontryaginCharFun (v * v) *
              (((v * v) (Multiplicative.ofAdd g₁) : Circle) : ℂ) *
              (((v * αDual v) (Multiplicative.ofAdd g₂) : Circle) : ℂ) := by
            rw [mul_assoc, hdir_lhs]; ring
        _ = (((1 : Y) (Multiplicative.ofAdd g₁) : Circle) : ℂ) *
              (ω₂.pontryaginCharFun (v * v) *
                (((v * (αDual v)⁻¹) (Multiplicative.ofAdd g₂) : Circle) : ℂ)) := hspec
        _ = ((v (Multiplicative.ofAdd (g₁ + g₂)) : Circle) : ℂ) *
              (ω₂.pontryaginCharFun (v * v) * ((v (Multiplicative.ofAdd g₀) : Circle) : ℂ)⁻¹) := by
            rw [← mul_assoc, mul_comm (((1 : Y) (Multiplicative.ofAdd g₁) : Circle) : ℂ),
              mul_assoc, hdir_rhs]; ring
    have hcancel :=
      mul_left_cancel₀ (Circle.coe_ne_zero (v (Multiplicative.ofAdd (g₁ + g₂)))) hspec'
    have hmul := congrArg (· * ((v (Multiplicative.ofAdd g₀) : Circle) : ℂ)) hcancel
    simp only [mul_assoc, inv_mul_cancel₀ (Circle.coe_ne_zero (v (Multiplicative.ofAdd g₀))),
      mul_one] at hmul
    rw [PontryaginDual.mul_apply, Circle.coe_mul]
    exact hmul.symm
  have hω₂_eq : ω₂ = ω₁ ∗ Measure.dirac g₀ := by
    refine Measure.ext_of_forall_pontryaginCharFun_eq fun y ↦ ?_
    obtain ⟨v, rfl⟩ := hsq_surj y
    rw [hω₂_char v, Measure.pontryaginCharFun_conv, Measure.pontryaginCharFun_dirac]
  have hg₀_mem : g₀ ∈ kerOneAdd α := by
    obtain ⟨x₁, hx₁_ne⟩ := exists_pos_singleton_of_prob ω₁
    have hx₁_mem : x₁ ∈ kerOneAdd α := by
      by_contra hnot
      exact hx₁_ne (measure_mono_null (Set.singleton_subset_iff.mpr hnot) hω₁_supp)
    have hω₂_pos : ω₂ {x₁ + g₀} ≠ 0 := by
      rw [hω₂_eq, Measure.conv_comm, Measure.dirac_conv,
        Measure.map_apply (measurable_const_add g₀) (measurableSet_singleton _)]
      have hpre : (fun x : G ↦ g₀ + x) ⁻¹' {x₁ + g₀} = {x₁} := by
        ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]
        rw [add_comm g₀ x]; exact add_right_cancel_iff
      rw [hpre]; exact hx₁_ne
    have hx₁g₀_mem : x₁ + g₀ ∈ kerOneAdd α := by
      by_contra hnot
      exact hω₂_pos (measure_mono_null (Set.singleton_subset_iff.mpr hnot) hω₂_supp)
    rw [show g₀ = (x₁ + g₀) - x₁ by abel]
    exact (kerOneAdd α).sub_mem hx₁g₀_mem hx₁_mem
  refine ⟨ω₁, hω₁_prob, g₁, g₂ + g₀, hω₁_supp, hμ₁_eq, ?_, ?_⟩
  · rw [hμ₂_eq, hω₂_eq, Measure.conv_assoc, Measure.dirac_conv,
      Measure.map_dirac' (measurable_const_add g₀) g₂, add_comm g₀ g₂]
  · rw [map_add, ← add_assoc]
    exact (mem_kerOneAdd_iff α).mp hg₀_mem

/-- **Converse of odd-order finite Abelian Heyde factorization**: any measure `ω` on a finite
discrete Abelian group `G` concentrated on `kerOneAdd α` satisfies `heydeEq` with itself, and for
any independent identically distributed measurable random variables `ζ₁, ζ₂` with law `ω`, the
conditional distribution of `ζ₁ + α ∘ ζ₂` given `ζ₁ + ζ₂` is symmetric. -/
theorem finiteAbelian_odd_heyde_converse {G : Type*} [AddCommGroup G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    (α : G ≃+ G) {ω : Measure G}
    (hω : ω (kerOneAdd α : Set G)ᶜ = 0) :
    heydeEq (discreteContinuousAddEquiv α) ω ω ∧
      ∀ {Ω : Type _} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ζ₁ ζ₂ : Ω → G}, Measurable ζ₁ → Measurable ζ₂ → IndepFun ζ₁ ζ₂ P →
        P.map ζ₁ = ω → P.map ζ₂ = ω →
        IsCondSymm (fun x ↦ ζ₁ x + α (ζ₂ x)) (fun x ↦ ζ₁ x + ζ₂ x) P := by
  have hheyde : heydeEq (discreteContinuousAddEquiv α) ω ω := by
    rw [heydeEq_def]
    intro u v
    rw [(pontryaginCharFun_adjointAut_of_kerOneAdd α hω u v).1,
      (pontryaginCharFun_adjointAut_of_kerOneAdd α hω u v).2, mul_comm]
  refine ⟨hheyde, fun {Ω _ P _ ζ₁ ζ₂} hζ₁ hζ₂ hindep hlaw₁ hlaw₂ ↦ ?_⟩
  rw [show (fun x ↦ ζ₁ x + α (ζ₂ x)) = fun x ↦ ζ₁ x + discreteContinuousAddEquiv α (ζ₂ x) from rfl,
    isCondSymm_iff_heydeEq (discreteContinuousAddEquiv α) hζ₁ hζ₂ hindep, hlaw₁, hlaw₂]
  exact hheyde

/-- **Odd-order finite Abelian Heyde theorem (full probabilistic form)**: on a finite Abelian
group `G` containing no elements of order `2` with automorphism `α : G ≃+ G`, if independent
`G`-valued random variables `ξ₁, ξ₂` have laws with nonvanishing characteristic functions and the
conditional distribution of `ξ₁ + α ∘ ξ₂` given `ξ₁ + ξ₂` is symmetric, then
`P.map ξ₁ = ω ∗ dirac g₁` and `P.map ξ₂ = ω ∗ dirac g₂` for a probability measure `ω` supported on
`kerOneAdd α` and shifts `g₁, g₂ : G` with `g₁ + α g₂ = 0`; moreover, for any i.i.d. random
variables `ζ₁, ζ₂` with law `ω`, `ζ₁ + α ∘ ζ₂` is conditionally symmetric given `ζ₁ + ζ₂`. -/
theorem finiteAbelian_odd_heyde_factor {G : Type*} [AddCommGroup G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hno2 : ∀ g : G, g + g = 0 → g = 0) (α : G ≃+ G)
    {ξ₁ ξ₂ : Ω → G} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂)
    (hindep : IndepFun ξ₁ ξ₂ P)
    (hμ₁_ne : ∀ y : PontryaginDual (Multiplicative G), (P.map ξ₁).pontryaginCharFun y ≠ 0)
    (hμ₂_ne : ∀ y : PontryaginDual (Multiplicative G), (P.map ξ₂).pontryaginCharFun y ≠ 0)
    (hsymm : IsCondSymm (fun x ↦ ξ₁ x + α (ξ₂ x)) (fun x ↦ ξ₁ x + ξ₂ x) P) :
    ∃ (ω : Measure G) (_ : IsProbabilityMeasure ω) (g₁ g₂ : G),
      ω (kerOneAdd α : Set G)ᶜ = 0 ∧
      P.map ξ₁ = ω ∗ Measure.dirac g₁ ∧
      P.map ξ₂ = ω ∗ Measure.dirac g₂ ∧
      g₁ + α g₂ = 0 ∧
      ∀ {Ω' : Type _} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {ζ₁ ζ₂ : Ω' → G}, Measurable ζ₁ → Measurable ζ₂ → IndepFun ζ₁ ζ₂ P' →
        P'.map ζ₁ = ω → P'.map ζ₂ = ω →
        IsCondSymm (fun x ↦ ζ₁ x + α (ζ₂ x)) (fun x ↦ ζ₁ x + ζ₂ x) P' := by
  have hheyde : heydeEq (discreteContinuousAddEquiv α) (P.map ξ₁) (P.map ξ₂) :=
    (isCondSymm_iff_heydeEq (discreteContinuousAddEquiv α) hξ₁ hξ₂ hindep).mp hsymm
  obtain ⟨ω, hω_prob, g₁, g₂, hω_supp, hμ₁_eq, hμ₂_eq, hbal⟩ :=
    finiteAbelian_odd_heyde_charFun_factor_balanced hno2 α hμ₁_ne hμ₂_ne hheyde
  exact ⟨ω, hω_prob, g₁, g₂, hω_supp, hμ₁_eq, hμ₂_eq, hbal,
    (finiteAbelian_odd_heyde_converse α hω_supp).2⟩

end OddFiniteAbelianHeyde

end Papers.arxiv_2405_20087

end
