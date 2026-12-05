module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian L. von Blanckenburg, Philip K.
   Schwartz, "On gauge transformations in twistless-torsional Newton--Cartan geometry",
   arXiv:2402.05105 (v1), https://arxiv.org/abs/2402.05105v1, DOI:
   https://doi.org/10.1088/1361-6382/ae1801. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05105.GalileiBargmann
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Smooth

/-!
# Locally Galilei-Invariant Fields, Gauge Coincidence, and Intended-Domain Models

This module continues the formalization of Section 2 of von Blanckenburg and
Schwartz (`arXiv:2402.05105v1`), proving local Galilei invariance of `v̂` and `φ̂`, the
representative identity `a_{v̂} = φ̂ τ` (Eqs. 2.7–2.8), uniqueness of `v̂`, coincidence of Type I
and Type II gauge transformations under absolute time (`dτ = 0`), and concrete non-vacuity models
on `ℝ × EuclideanSpace ℝ (Fin n)` (`1 ≤ n`).

## Main results

- `Papers.arxiv_2402_05105.BargmannForm.isUnitTimelikeOn_invariantVectorFieldOn`,
  `BargmannForm.contMDiffOn_invariantVectorFieldOn`,
  `BargmannForm.invariantVectorFieldOn_congr`, `BargmannForm.invariantPotentialOn_congr`,
  `BargmannForm.rep_invariantVectorFieldOn_eq`,
  `BargmannForm.eq_invariantVectorFieldOn_iff_rep_proportional`: local Galilei invariance and
  uniqueness of `v̂` and `φ̂` (Eqs. 2.7–2.8).
- `Papers.arxiv_2402_05105.BargmannForm.typeIIGauge_rep_eq_typeIGauge_of_hasAbsoluteTime`:
  coincidence of Type I and Type II gauge transformations when `dτ = 0`.
- `Papers.arxiv_2402_05105.flatGalileiManifold`, `Papers.arxiv_2402_05105.ttncManifold`,
  `Papers.arxiv_2402_05105.ttncBargmannForm`: concrete intended-domain models for absolute-time
  and genuinely twistless-torsional TTNC geometries.
-/

@[expose] public section

noncomputable section

open Bundle Filter Module Set TauCeti
open scoped ContDiff Manifold Topology BigOperators

namespace Papers.arxiv_2402_05105

section BargmannPropertiesAndGauge

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 2 M] {r : ℕ∞} {n : ℕ}

namespace BargmannForm

variable {G : GalileiManifold I M (r + 1) n} (B : BargmannForm G)

/-- The locally Galilei-invariant vector field `v̂` (Eq. 2.7) is unit timelike (`τ(v̂) = 1`). -/
theorem isUnitTimelikeOn_invariantVectorFieldOn {U : Set M}
    {v : ∀ x : M, TangentSpace I x} (hv : G.IsUnitTimelikeOn v U) :
    G.IsUnitTimelikeOn (B.invariantVectorFieldOn U v) U := fun x hx ↦ by
  rw [invariantVectorFieldOn_def, ← covectorAt_apply, map_add, covectorAt_apply, hv x hx,
    covectorAt_apply, G.clockForm_sharp, add_zero]

/-- Regularity of `v̂` on `U` when `v` is `C^r` unit timelike on `U`. -/
theorem contMDiffOn_invariantVectorFieldOn [T2Space M] [IsManifold I ∞ M]
    {U : Set M} (hU : IsOpen U) {v : ∀ x : M, TangentSpace I x} (hv : G.IsUnitTimelikeOn v U)
    (hvs : ContMDiffOn I I.tangent r (fun x ↦ (v x : TangentBundle I M)) U) :
    ContMDiffOn I I.tangent r (fun x ↦ (B.invariantVectorFieldOn U v x : TangentBundle I M)) U := by
  have : IsManifold I ((r : WithTop ℕ∞) + 1) M :=
    IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.mpr (le_top : r + 1 ≤ ⊤))
  have : IsManifold I (((r + 1 : ℕ∞) : WithTop ℕ∞) + 1) M :=
    IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.mpr (le_top : r + 1 + 1 ≤ ⊤))
  have _ : ContMDiffVectorBundle r E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact hvs.add_section (G.contMDiffOn_sharp_apply le_self_add hU (B.rep_smooth hU hv hvs))

/-- Local Galilei invariance of `v̂` (Section 2, lines 406–414): for any two `C^r` unit timelike
vector fields `v, v'` on open `U`,
`B.invariantVectorFieldOn U v' x = B.invariantVectorFieldOn U v x`. -/
theorem invariantVectorFieldOn_congr [T2Space M] [IsManifold I ∞ M]
    {U : Set M} (hU : IsOpen U) {v v' : ∀ x : M, TangentSpace I x}
    (hv : G.IsUnitTimelikeOn v U) (hv' : G.IsUnitTimelikeOn v' U)
    (hvs : ContMDiffOn I I.tangent r (fun x ↦ (v x : TangentBundle I M)) U)
    (hv's : ContMDiffOn I I.tangent r (fun x ↦ (v' x : TangentBundle I M)) U)
    {x : M} (hx : x ∈ U) : B.invariantVectorFieldOn U v' x = B.invariantVectorFieldOn U v x := by
  have : IsManifold I ((r : WithTop ℕ∞) + 1 + 1) M :=
    IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.mpr (le_top : r + 1 + 1 ≤ ⊤))
  obtain ⟨β, _, hβ, _⟩ := G.exists_boostFormOn hU hv hv' hvs hv's; obtain ⟨hβv, hβs⟩ := hβ x hx
  have hlaw := B.milne_boost_law hU hx hv hv' hvs hv's hβv hβs
  have ha' : covectorAt (B.rep U v') x = covectorAt (B.rep U v) x + covectorAt β x +
        ((1 / 2 : ℝ) * G.spaceMetric x (covectorAt β x) (covectorAt β x)) •
          covectorAt G.clockForm x := by
    ext u; simp only [covectorAt_apply, hlaw, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, add_apply, smul_apply]
  rw [invariantVectorFieldOn_def, invariantVectorFieldOn_def, ha', G.sharp_add, G.sharp_add,
    G.sharp_smul, G.sharp_covectorAt_clockForm, smul_zero, add_zero, hβs]
  abel

/-- Local Galilei invariance of `φ̂` (Eq. 2.8b, lines 444–450): for any two `C^r` unit timelike
vector fields `v, v'` on open `U`,
`B.invariantPotentialOn U v' x = B.invariantPotentialOn U v x`. -/
theorem invariantPotentialOn_congr [T2Space M] [IsManifold I ∞ M]
    {U : Set M} (hU : IsOpen U) {v v' : ∀ x : M, TangentSpace I x}
    (hv : G.IsUnitTimelikeOn v U) (hv' : G.IsUnitTimelikeOn v' U)
    (hvs : ContMDiffOn I I.tangent r (fun x ↦ (v x : TangentBundle I M)) U)
    (hv's : ContMDiffOn I I.tangent r (fun x ↦ (v' x : TangentBundle I M)) U)
    {x : M} (hx : x ∈ U) : B.invariantPotentialOn U v' x = B.invariantPotentialOn U v x := by
  have : IsManifold I ((r : WithTop ℕ∞) + 1 + 1) M :=
    IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.mpr (le_top : r + 1 + 1 ≤ ⊤))
  obtain ⟨β, _, hβ, _⟩ := G.exists_boostFormOn hU hv hv' hvs hv's; obtain ⟨hβv, hβs⟩ := hβ x hx
  have hlaw := B.milne_boost_law hU hx hv hv' hvs hv's hβv hβs
  have hv'_eq : v' x = v x - G.sharp x (covectorAt β x) := by rw [hβs, sub_sub_cancel]
  set a := covectorAt (B.rep U v) x; set b := covectorAt β x; set τ := covectorAt G.clockForm x
  set c := (1 / 2 : ℝ) * G.spaceMetric x b b
  have ha' : covectorAt (B.rep U v') x = a + b + c • τ := by
    ext u; simp only [covectorAt_apply, hlaw, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, add_apply, smul_apply, a, b, τ, c]
  have h1 : B.rep U v' x ![v' x] = a (v x) - G.spaceMetric x a b - c := by
    rw [← covectorAt_apply, ha', hv'_eq]; simp only [add_apply, smul_apply, smul_eq_mul, map_sub]
    have hab : a (G.sharp x b) = G.spaceMetric x a b := by rw [G.apply_sharp, G.spaceMetric_symm]
    have hbb : b (G.sharp x b) = 2 * c := by rw [G.apply_sharp]; dsimp [c]; ring
    have hbv : b (v x) = 0 := by simpa [b] using hβv
    have hτv : τ (v x) = 1 := by simpa [τ] using hv x hx
    have hτb : τ (G.sharp x b) = 0 := by
      dsimp only [τ]; rw [covectorAt_apply]; exact G.clockForm_sharp x b
    rw [hab, hbb, hbv, hτv, hτb]; ring
  have h2 : G.spaceMetric x (covectorAt (B.rep U v') x) (covectorAt (B.rep U v') x) =
      G.spaceMetric x a a + 2 * G.spaceMetric x a b + 2 * c := by
    rw [ha']; have hτ_right : ∀ γ, G.spaceMetric x γ τ = 0 := fun γ ↦ by
      rw [G.spaceMetric_symm, G.spaceMetric_clockForm]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hτ_right, mul_zero, add_zero]
    rw [G.spaceMetric_clockForm, G.spaceMetric_clockForm, G.spaceMetric_symm x b a]
    dsimp [c]; ring
  rw [invariantPotentialOn_def, invariantPotentialOn_def, h1, h2, ← covectorAt_apply]
  change a (v x) - G.spaceMetric x a b - c + (1 / 2 : ℝ) *
      (G.spaceMetric x a a + 2 * G.spaceMetric x a b + 2 * c) =
    a (v x) + (1 / 2 : ℝ) * G.spaceMetric x a a; ring

/-- Representative identity for `v̂` (Eq. 2.8a): `a_{v̂} = φ̂ τ` on `U`. -/
theorem rep_invariantVectorFieldOn_eq [T2Space M] [IsManifold I ∞ M]
    {U : Set M} (hU : IsOpen U) {v : ∀ x : M, TangentSpace I x} (hv : G.IsUnitTimelikeOn v U)
    (hvs : ContMDiffOn I I.tangent r (fun x ↦ (v x : TangentBundle I M)) U) {x : M} (hx : x ∈ U) :
    B.rep U (B.invariantVectorFieldOn U v) x = B.invariantPotentialOn U v x • G.clockForm x := by
  let β : RoughForm I M ℝ 1 := fun y ↦ -B.rep U v y + (B.rep U v y ![v y]) • G.clockForm y
  have hβv : β x ![v x] = 0 := by simp [β, hv x hx]
  have hβ_cov : covectorAt β x =
      -covectorAt (B.rep U v) x + (B.rep U v x ![v x]) • covectorAt G.clockForm x := by
    ext u; simp [β]
  have hβs : G.sharp x (covectorAt β x) = v x - B.invariantVectorFieldOn U v x := by
    rw [hβ_cov, G.sharp_add, ← neg_one_smul ℝ (covectorAt (B.rep U v) x), G.sharp_smul,
      neg_one_smul, G.sharp_smul, G.sharp_covectorAt_clockForm, smul_zero, add_zero,
      invariantVectorFieldOn_def]
    abel
  have hlaw := B.milne_boost_law hU hx hv (B.isUnitTimelikeOn_invariantVectorFieldOn hv)
    hvs (B.contMDiffOn_invariantVectorFieldOn hU hv hvs) hβv hβs
  have hmetric : G.spaceMetric x (covectorAt β x) (covectorAt β x) =
      G.spaceMetric x (covectorAt (B.rep U v) x) (covectorAt (B.rep U v) x) := by
    rw [hβ_cov]; have hτ_right : ∀ γ, G.spaceMetric x γ (covectorAt G.clockForm x) = 0 :=
      fun γ ↦ by rw [G.spaceMetric_symm, G.spaceMetric_clockForm]
    simp only [map_add, map_neg, map_smul, add_apply, neg_apply, smul_apply, smul_eq_mul,
      G.spaceMetric_clockForm, hτ_right, mul_zero, neg_zero, add_zero, neg_neg]
  rw [hlaw, hmetric, invariantPotentialOn_def]; ext u; simp [β, add_smul]

/-- Uniqueness characterization of `v̂` (Section 2, lines 460–463): a `C^r` unit timelike vector
field `v'` on `U` equals `v̂` at `x ∈ U` if and only if its representative `B.rep U v' x` is a
scalar multiple of `G.clockForm x`. -/
theorem eq_invariantVectorFieldOn_iff_rep_proportional [T2Space M] [IsManifold I ∞ M]
    {U : Set M} (hU : IsOpen U) {v v' : ∀ x : M, TangentSpace I x}
    (hv : G.IsUnitTimelikeOn v U) (hv' : G.IsUnitTimelikeOn v' U)
    (hvs : ContMDiffOn I I.tangent r (fun x ↦ (v x : TangentBundle I M)) U)
    (hv's : ContMDiffOn I I.tangent r (fun x ↦ (v' x : TangentBundle I M)) U)
    {x : M} (hx : x ∈ U) :
    v' x = B.invariantVectorFieldOn U v x ↔ ∃ f : ℝ, B.rep U v' x = f • G.clockForm x := by
  constructor
  · intro heq; refine ⟨B.invariantPotentialOn U v x, ?_⟩
    rw [B.rep_congr_at hU hU hx hx hv' (B.isUnitTimelikeOn_invariantVectorFieldOn hv)
      hv's (B.contMDiffOn_invariantVectorFieldOn hU hv hvs) heq]
    exact B.rep_invariantVectorFieldOn_eq hU hv hvs hx
  · rintro ⟨f, hf⟩; rw [← B.invariantVectorFieldOn_congr hU hv hv' hvs hv's hx,
      invariantVectorFieldOn_def]
    have hcov : covectorAt (B.rep U v') x = f • covectorAt G.clockForm x := by ext u; simp [hf]
    rw [hcov, G.sharp_smul, G.sharp_covectorAt_clockForm, smul_zero, add_zero]

/-- Non-invariance of `v̂` under Type I gauge transformations (Section 2, lines 540–543):
under `a ↦ a + dχ`, `v̂` shifts by `h^♯(dχ)` (`v̂ ↦ v̂ + h^♯(dχ)`). -/
theorem invariantVectorFieldOn_typeIGauge (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) (r + 1) χ)
    (U : Set M) (v : ∀ x : M, TangentSpace I x) (x : M) :
    (B.typeIGauge χ hχ).invariantVectorFieldOn U v x =
      B.invariantVectorFieldOn U v x +
        G.sharp x (covectorAt (mextDeriv (RoughForm.ofFunction I χ)) x) := by
  rw [invariantVectorFieldOn_def, invariantVectorFieldOn_def, typeIGauge_rep]
  have hcov : covectorAt (B.rep U v + mextDeriv (RoughForm.ofFunction I χ)) x =
      covectorAt (B.rep U v) x + covectorAt (mextDeriv (RoughForm.ofFunction I χ)) x := by
    ext w; simp [covectorAt_apply]
  rw [hcov, G.sharp_add, add_assoc]

/-- Coincidence of Type I and Type II gauge transformations under absolute time (`dτ = 0`,
Section 2, lines 538–540). -/
theorem typeIIGauge_rep_eq_typeIGauge_of_hasAbsoluteTime (habs : G.HasAbsoluteTime)
    (ζ : ∀ x : M, TangentSpace I x)
    (hζ : ContMDiff I I.tangent (r + 1) (fun x ↦ (ζ x : TangentBundle I M))) :
    ∃ (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) (r + 1) χ), (∀ x, χ x = -G.clockForm x ![ζ x]) ∧
      ∀ (U : Set M) (v : ∀ x : M, TangentSpace I x),
        (B.typeIIGauge ζ hζ).rep U v = (B.typeIGauge χ hχ).rep U v := by
  let χ : M → ℝ := fun x ↦ -G.clockForm x ![ζ x]
  have hι_eq : RoughForm.ofFunction I χ = -G.clockForm.interior ζ := by
    ext x w; have hw : ![ζ x] = Matrix.vecCons (ζ x) w := by ext i; fin_cases i; rfl
    simp [χ, RoughForm.interior_apply, hw]
  have hχ_smooth : ContMDiff I 𝓘(ℝ) (r + 1) χ := by
    have hι : IsSmoothForm I (r + 1) (G.clockForm.interior ζ) := G.clockForm_smooth.interior hζ
    have hneg : IsSmoothForm I (r + 1) (RoughForm.ofFunction I χ) := by rw [hι_eq]; exact hι.neg
    exact (isSmoothForm_ofFunction_iff (n := r + 1) (f := χ)).mp hneg
  refine ⟨χ, hχ_smooth, fun _ ↦ rfl, fun U v ↦ ?_⟩; rw [typeIIGauge_rep, typeIGauge_rep]
  have hτ1 : IsSmoothForm I 1 G.clockForm :=
    G.clockForm_smooth.of_le (by exact_mod_cast le_trans (by norm_num : (1 : ℕ∞) ≤ 2) G.two_le_reg)
  have hζ1 : MDifferentiable I I.tangent (fun x ↦ (ζ x : TangentBundle I M)) :=
    hζ.mdifferentiable (by simp)
  have hcartan := mlieDerivForm_eq_interior_mextDeriv_add
    (((isSmoothForm_def 1 _).mp hτ1).mdifferentiable one_ne_zero) hζ1
  have hdτ : mextDeriv G.clockForm = 0 := habs
  rw [hcartan, hdτ, RoughForm.interior_zero, zero_add, hι_eq, mextDeriv_neg, sub_eq_add_neg]

end BargmannForm

end BargmannPropertiesAndGauge

section IntendedDomainModels

variable {n : ℕ}

/-- Model spacetime `ℝ × EuclideanSpace ℝ (Fin n)`. -/
abbrev GalileiModelSpacetime (n : ℕ) := ℝ × EuclideanSpace ℝ (Fin n)

/-- Identity coercion from `TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x` to the model vector
space. -/
def toModelVec {x : GalileiModelSpacetime n}
    (v : TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x) : GalileiModelSpacetime n := v

/-- Identity coercion from the model vector space to `TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x`.
-/
def ofModelVec (x : GalileiModelSpacetime n) (w : GalileiModelSpacetime n) :
    TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x := w

/-- Identity coercion from a model covector to
`TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x →L[ℝ] ℝ`. -/
def ofModelCovector (x : GalileiModelSpacetime n) (η : GalileiModelSpacetime n →L[ℝ] ℝ) :
    TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x →L[ℝ] ℝ := η

@[simp] theorem toModelVec_ofModelVec (x : GalileiModelSpacetime n) (w : GalileiModelSpacetime n) :
    toModelVec (ofModelVec x w) = w := rfl

@[simp] theorem ofModelVec_toModelVec {x : GalileiModelSpacetime n}
    (v : TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x) :
    ofModelVec x (toModelVec v) = v := rfl

@[simp] theorem ofModelCovector_apply (x : GalileiModelSpacetime n)
    (η : GalileiModelSpacetime n →L[ℝ] ℝ) (v : TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x) :
    ofModelCovector x η v = η (toModelVec v) := rfl

/-- Coordinate `1`-form `dt` on `GalileiModelSpacetime n`. -/
def dtCovector (n : ℕ) : GalileiModelSpacetime n →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))

/-- Coordinate `1`-form `dx^a` on `GalileiModelSpacetime n`. -/
def dxCovector (a : Fin n) : GalileiModelSpacetime n →L[ℝ] ℝ :=
  (EuclideanSpace.proj a).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n)))

/-- Coordinate timelike basis vector `∂_t` on `GalileiModelSpacetime n`. -/
def timelikeBasisVec (n : ℕ) : GalileiModelSpacetime n := (1, 0)

/-- Coordinate spacelike basis vector `∂_a` on `GalileiModelSpacetime n`. -/
def spacelikeBasisVec (a : Fin n) : GalileiModelSpacetime n := (0, EuclideanSpace.single a 1)

@[simp] private lemma dtCovector_timelikeBasisVec : dtCovector n (timelikeBasisVec n) = 1 := rfl
@[simp] private lemma dtCovector_spacelikeBasisVec (a : Fin n) :
    dtCovector n (spacelikeBasisVec a) = 0 := rfl
@[simp] private lemma dxCovector_timelikeBasisVec (a : Fin n) :
    dxCovector a (timelikeBasisVec n) = 0 := by simp [dxCovector, timelikeBasisVec]
@[simp] private lemma dxCovector_spacelikeBasisVec (a b : Fin n) :
    dxCovector a (spacelikeBasisVec b) = if b = a then 1 else 0 := by
  simp [dxCovector, spacelikeBasisVec, EuclideanSpace.single, eq_comm]

private lemma model_vec_decomp (w : GalileiModelSpacetime n) :
    w = dtCovector n w • timelikeBasisVec n +
      ∑ a : Fin n, dxCovector a w • spacelikeBasisVec a := by
  ext i
  · simp [dtCovector, timelikeBasisVec, spacelikeBasisVec, Prod.fst_sum]
  · simp [dxCovector, timelikeBasisVec, spacelikeBasisVec, Prod.snd_sum, EuclideanSpace.single,
      Pi.single_apply]

private lemma model_tangent_decomp (x : GalileiModelSpacetime n)
    (w : TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x) :
    w = dtCovector n (toModelVec w) • ofModelVec x (timelikeBasisVec n) +
      ∑ a : Fin n, dxCovector a (toModelVec w) • ofModelVec x (spacelikeBasisVec a) :=
  model_vec_decomp (toModelVec w)

private lemma covector_eq_dt_of_spacelike_zero {α : GalileiModelSpacetime n →L[ℝ] ℝ}
    (hsp : ∀ a : Fin n, α (spacelikeBasisVec a) = 0) :
    α = α (timelikeBasisVec n) • dtCovector n :=
  ContinuousLinearMap.ext fun w ↦ by
    conv_lhs => rw [model_vec_decomp w, map_add, map_sum]; simp [hsp]
    simp [smul_eq_mul, mul_comm]

/-- Construct a continuous bilinear form on the cotangent fiber at `x : GalileiModelSpacetime n`. -/
def mkModelBilinear (x : GalileiModelSpacetime n)
    (B : (TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x →L[ℝ] ℝ) →
      (TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x →L[ℝ] ℝ) → ℝ)
    (hadd₁ : ∀ α₁ α₂ β, B (α₁ + α₂) β = B α₁ β + B α₂ β)
    (hsmul₁ : ∀ (c : ℝ) α β, B (c • α) β = c * B α β)
    (hadd₂ : ∀ α β₁ β₂, B α (β₁ + β₂) = B α β₁ + B α β₂)
    (hsmul₂ : ∀ (c : ℝ) α β, B α (c • β) = c * B α β) :
    (TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x →L[ℝ] ℝ) →L[ℝ]
      (TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x →L[ℝ] ℝ) →L[ℝ] ℝ where
  toFun α :=
    { toFun := B α
      map_add' := hadd₂ α
      map_smul' := fun c β ↦ hsmul₂ c α β
      cont := LinearMap.continuous_of_finiteDimensional
        { toFun := B α, map_add' := hadd₂ α, map_smul' := fun c β ↦ hsmul₂ c α β } }
  map_add' α₁ α₂ := by ext β; exact hadd₁ α₁ α₂ β
  map_smul' c α := by ext β; exact hsmul₁ c α β
  cont := LinearMap.continuous_of_finiteDimensional
    ({ toFun := fun α ↦
        { toFun := B α
          map_add' := hadd₂ α
          map_smul' := fun c β ↦ hsmul₂ c α β
          cont := LinearMap.continuous_of_finiteDimensional
            ({ toFun := B α, map_add' := hadd₂ α, map_smul' := fun c β ↦ hsmul₂ c α β } :
              (TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x →L[ℝ] ℝ) →ₗ[ℝ] ℝ) }
       map_add' := fun α₁ α₂ ↦ by ext β; exact hadd₁ α₁ α₂ β
       map_smul' := fun c α ↦ by ext β; exact hsmul₁ c α β } :
      (TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x →L[ℝ] ℝ) →ₗ[ℝ]
        (TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x →L[ℝ] ℝ) →L[ℝ] ℝ)

/-- Flat Euclidean spatial cometric `δ^{ab} ∂_a ⊗ ∂_b` on `GalileiModelSpacetime n`. -/
def flatModelSpaceMetric (n : ℕ) :
    ContravariantTwoTensor 𝓘(ℝ, GalileiModelSpacetime n) (GalileiModelSpacetime n) :=
  fun x ↦ mkModelBilinear x
    (fun α β ↦ ∑ a : Fin n, α (ofModelVec x (spacelikeBasisVec a)) *
      β (ofModelVec x (spacelikeBasisVec a)))
    (fun _ _ _ ↦ by simp only [add_apply, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun _ _ _ ↦ by simp only [add_apply, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum])

@[simp] theorem flatModelSpaceMetric_apply (x : GalileiModelSpacetime n)
    (α β : TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x →L[ℝ] ℝ) :
    flatModelSpaceMetric n x α β = ∑ a : Fin n, α (ofModelVec x (spacelikeBasisVec a)) *
        β (ofModelVec x (spacelikeBasisVec a)) := rfl

/-- Smoothness of `flatModelSpaceMetric n`. -/
theorem flatModelSpaceMetric_smooth (n : ℕ) :
    IsContMDiffContravariantTwoTensor 𝓘(ℝ, GalileiModelSpacetime n) ((⊤ : ℕ∞) + 1)
      (flatModelSpaceMetric n) := by
  intro α β hα hβ
  have hvec : ∀ a : Fin n, ContMDiffOn 𝓘(ℝ, GalileiModelSpacetime n)
      𝓘(ℝ, GalileiModelSpacetime n).tangent ((⊤ : ℕ∞) + 1)
      (fun x ↦ (ofModelVec x (spacelikeBasisVec a) :
        TangentBundle 𝓘(ℝ, GalileiModelSpacetime n) (GalileiModelSpacetime n))) univ :=
    fun a ↦ (contMDiffOn_vectorSpace_iff_contDiffOn
      (V := fun x : GalileiModelSpacetime n ↦
        (ofModelVec x (spacelikeBasisVec a) : TangentSpace 𝓘(ℝ, _) x))).mpr contDiffOn_const
  simp only [flatModelSpaceMetric_apply, covectorAt_apply]
  refine Finset.induction_on (Finset.univ : Finset (Fin n)) ?_ ?_
  · simp [contMDiffOn_const]
  · intro a s _ ih
    simp only [Finset.sum_insert ‹a ∉ s›]
    exact (contMDiffOn_mul_real (contMDiffOn_form_apply_vector isOpen_univ hα (hvec a))
      (contMDiffOn_form_apply_vector isOpen_univ hβ (hvec a))).add ih

/-- Coordinate exterior derivative `dt` as a `RoughForm` on `GalileiModelSpacetime n`. -/
def modelDtForm (n : ℕ) :
    RoughForm 𝓘(ℝ, GalileiModelSpacetime n) (GalileiModelSpacetime n) ℝ 1 :=
  mextDeriv (RoughForm.ofFunction 𝓘(ℝ, GalileiModelSpacetime n)
    (fun y : GalileiModelSpacetime n ↦ y.1))

/-- Coordinate exterior derivative `dx^a` as a `RoughForm` on `GalileiModelSpacetime n`. -/
def modelDxForm (a : Fin n) :
    RoughForm 𝓘(ℝ, GalileiModelSpacetime n) (GalileiModelSpacetime n) ℝ 1 :=
  mextDeriv (RoughForm.ofFunction 𝓘(ℝ, GalileiModelSpacetime n)
    (fun y : GalileiModelSpacetime n ↦ (y.2.ofLp a : ℝ)))

@[simp] theorem modelDtForm_apply (x : GalileiModelSpacetime n)
    (u : Fin 1 → TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x) :
    modelDtForm n x u = dtCovector n (toModelVec (u 0)) := by
  have hu : u = ![u 0] := by ext i; fin_cases i; rfl
  rw [hu, modelDtForm, mextDeriv_ofFunction_apply]
  have hmf : mfderiv 𝓘(ℝ, GalileiModelSpacetime n) 𝓘(ℝ)
      (fun y : GalileiModelSpacetime n ↦ y.1) x = dtCovector n :=
    (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))).hasMFDerivAt.mfderiv
  exact congrArg (fun L : GalileiModelSpacetime n →L[ℝ] ℝ ↦ L (u 0)) hmf

@[simp] theorem modelDxForm_apply (a : Fin n) (x : GalileiModelSpacetime n)
    (u : Fin 1 → TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x) :
    modelDxForm a x u = dxCovector a (toModelVec (u 0)) := by
  have hu : u = ![u 0] := by ext i; fin_cases i; rfl
  rw [hu, modelDxForm, mextDeriv_ofFunction_apply]
  have hmf : mfderiv 𝓘(ℝ, GalileiModelSpacetime n) 𝓘(ℝ)
      (fun y : GalileiModelSpacetime n ↦ (y.2.ofLp a : ℝ)) x = dxCovector a :=
    (dxCovector a).hasMFDerivAt.mfderiv
  exact congrArg (fun L : GalileiModelSpacetime n →L[ℝ] ℝ ↦ L (u 0)) hmf

theorem isSmoothForm_modelDtForm (n : ℕ) :
    IsSmoothForm 𝓘(ℝ, GalileiModelSpacetime n) ((⊤ : ℕ∞) + 1) (modelDtForm n) :=
  isSmoothForm_mextDeriv
    ((isSmoothForm_ofFunction_iff (n := (⊤ : ℕ∞) + 1 + 1)
      (f := fun y : GalileiModelSpacetime n ↦ y.1)).mpr
      (contDiff_fst (n := ((⊤ : ℕ∞) + 1 + 1 : WithTop ℕ∞))).contMDiff) le_rfl

theorem isSmoothForm_modelDxForm (a : Fin n) :
    IsSmoothForm 𝓘(ℝ, GalileiModelSpacetime n) ((⊤ : ℕ∞) + 1) (modelDxForm a) :=
  isSmoothForm_mextDeriv
    ((isSmoothForm_ofFunction_iff (n := (⊤ : ℕ∞) + 1 + 1)
      (f := fun y : GalileiModelSpacetime n ↦ (y.2.ofLp a : ℝ))).mpr
      (((EuclideanSpace.proj a).contDiff (n := ((⊤ : ℕ∞) + 1 + 1 : WithTop ℕ∞)) (𝕜 := ℝ)).comp
        (contDiff_snd (n := ((⊤ : ℕ∞) + 1 + 1 : WithTop ℕ∞)))).contMDiff) le_rfl

/-- Model Galilei manifold on `ℝ × EuclideanSpace ℝ (Fin n)` with clock form `τ = f(x) dt`
and flat spatial cometric `δ^{ab} ∂_a ⊗ ∂_b`. -/
def scaledModelGalileiManifold (hn : 1 ≤ n) (f : GalileiModelSpacetime n → ℝ)
    (hf_cd : ContDiff ℝ ((⊤ : ℕ∞) + 1) f) (hf_ne : ∀ x, f x ≠ 0) :
    GalileiManifold 𝓘(ℝ, GalileiModelSpacetime n) (GalileiModelSpacetime n) ((⊤ : ℕ∞) + 1) n where
  dim_eq := by rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin, add_comm]
  one_le_dim := hn
  two_le_reg := le_top
  clockForm x := f x • modelDtForm n x
  clockForm_smooth := by
    rw [isSmoothForm_def]
    exact hf_cd.contMDiff.smul_section
      ((isSmoothForm_def ((⊤ : ℕ∞) + 1) (modelDtForm n)).mp (isSmoothForm_modelDtForm n))
  clockForm_ne_zero x h0 := by
    have h1 := congrArg
      (fun α : TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x [⋀^Fin 1]→L[ℝ] ℝ ↦
        α ![ofModelVec x (timelikeBasisVec n)]) h0
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.coe_zero,
      Pi.zero_apply, smul_eq_mul, modelDtForm_apply, Matrix.cons_val_zero,
      toModelVec_ofModelVec] at h1
    change f x * (1 : ℝ) = 0 at h1
    exact hf_ne x (by linarith)
  spaceMetric := flatModelSpaceMetric n
  spaceMetric_smooth := flatModelSpaceMetric_smooth n
  spaceMetric_symm x α β := by simp [mul_comm]
  spaceMetric_nonneg x α := by
    rw [flatModelSpaceMetric_apply]
    exact Finset.sum_nonneg fun a _ ↦ mul_self_nonneg _
  spaceMetric_clockForm x α := by
    rw [flatModelSpaceMetric_apply]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    simp [spacelikeBasisVec, dtCovector]
  spaceMetric_ker_eq_span_clockForm x α h0 := by
    have hsum : ∑ a : Fin n, (α (ofModelVec x (spacelikeBasisVec a))) ^ 2 = 0 := by
      simpa [sq] using h0
    have hsp : ∀ a : Fin n, (α : GalileiModelSpacetime n →L[ℝ] ℝ) (spacelikeBasisVec a) = 0 :=
      fun a ↦ sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg _).mp hsum a
        (Finset.mem_univ a))
    have hcov : covectorAt (fun y ↦ f y • modelDtForm n y) x =
        ofModelCovector x (f x • dtCovector n) := by ext w; simp
    rw [Submodule.mem_span_singleton]; refine ⟨α (ofModelVec x (timelikeBasisVec n)) / f x, ?_⟩
    change (α (ofModelVec x (timelikeBasisVec n)) / f x) •
      covectorAt (fun y ↦ f y • modelDtForm n y) x = α
    rw [hcov]; ext w
    change (α (ofModelVec x (timelikeBasisVec n)) / f x) * (f x * dtCovector n (toModelVec w)) =
      (α : GalileiModelSpacetime n →L[ℝ] ℝ) (toModelVec w)
    rw [← mul_assoc, div_mul_cancel₀ _ (hf_ne x)]
    have h1 := congrArg (fun γ : GalileiModelSpacetime n →L[ℝ] ℝ ↦ γ (toModelVec w))
      (covector_eq_dt_of_spacelike_zero hsp)
    simp only [smul_apply, smul_eq_mul] at h1
    exact h1.symm

/-- Canonical Bargmann form on `scaledModelGalileiManifold`. -/
def scaledModelBargmannForm (hn : 1 ≤ n) (f : GalileiModelSpacetime n → ℝ)
    (hf_cd : ContDiff ℝ ((⊤ : ℕ∞) + 1) f) (hf_ne : ∀ x, f x ≠ 0) (c₀ : ℝ) :
    BargmannForm (scaledModelGalileiManifold hn f hf_cd hf_ne) where
  one_le_reg := le_top
  rep _U v x := c₀ • (scaledModelGalileiManifold hn f hf_cd hf_ne).clockForm x +
      (∑ a : Fin n, -((toModelVec (v x)).2.ofLp a) • modelDxForm a x) +
      ((1 / 2 : ℝ) * ∑ a : Fin n, ((toModelVec (v x)).2.ofLp a) ^ 2) •
        (scaledModelGalileiManifold hn f hf_cd hf_ne).clockForm x
  rep_smooth {U v} _hU _hv hvs := by
    have hv_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ toModelVec (v x)) U :=
      (contMDiffOn_vectorSpace_iff_contDiffOn
        (V := fun x : GalileiModelSpacetime n ↦ (v x : TangentSpace 𝓘(ℝ, _) x))).mp hvs
    have hcoord_cd : ∀ a : Fin n, ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x : GalileiModelSpacetime n ↦ (toModelVec (v x)).2.ofLp a) U := fun a ↦
      (((EuclideanSpace.proj a).contDiff (n := (⊤ : ℕ∞)) (𝕜 := ℝ)).comp
        contDiff_snd).contDiffOn.comp hv_cd (mapsTo_univ _ _)
    have hτ_on : ContMDiffOn 𝓘(ℝ, GalileiModelSpacetime n)
        (𝓘(ℝ, GalileiModelSpacetime n).prod 𝓘(ℝ, GalileiModelSpacetime n [⋀^Fin 1]→L[ℝ] ℝ))
        (⊤ : ℕ∞) (fun x ↦ TotalSpace.mk' (GalileiModelSpacetime n [⋀^Fin 1]→L[ℝ] ℝ) x
          ((scaledModelGalileiManifold hn f hf_cd hf_ne).clockForm x)) U :=
      (((isSmoothForm_def ((⊤ : ℕ∞) + 1) _).mp
        (scaledModelGalileiManifold hn f hf_cd hf_ne).clockForm_smooth).contMDiffOn).of_le
        (WithTop.coe_le_coe.mpr le_top)
    have h1 : ContMDiffOn 𝓘(ℝ, GalileiModelSpacetime n)
        (𝓘(ℝ, GalileiModelSpacetime n).prod 𝓘(ℝ, GalileiModelSpacetime n [⋀^Fin 1]→L[ℝ] ℝ))
        (⊤ : ℕ∞) (fun x ↦ TotalSpace.mk' (GalileiModelSpacetime n [⋀^Fin 1]→L[ℝ] ℝ) x
          (∑ a : Fin n, -((toModelVec (v x)).2.ofLp a) • modelDxForm a x)) U :=
      ContMDiffOn.sum_section fun a _ ↦
        (hcoord_cd a).neg.contMDiffOn.smul_section
          ((((isSmoothForm_def ((⊤ : ℕ∞) + 1) (modelDxForm a)).mp
            (isSmoothForm_modelDxForm a)).contMDiffOn).of_le (WithTop.coe_le_coe.mpr le_top))
    have h2 : ContMDiffOn 𝓘(ℝ, GalileiModelSpacetime n)
        (𝓘(ℝ, GalileiModelSpacetime n).prod 𝓘(ℝ, GalileiModelSpacetime n [⋀^Fin 1]→L[ℝ] ℝ))
        (⊤ : ℕ∞) (fun x ↦ TotalSpace.mk' (GalileiModelSpacetime n [⋀^Fin 1]→L[ℝ] ℝ) x
          (((1 / 2 : ℝ) * ∑ a : Fin n, ((toModelVec (v x)).2.ofLp a) ^ 2) •
            (scaledModelGalileiManifold hn f hf_cd hf_ne).clockForm x)) U :=
      ((contDiffOn_const (c := (1 / 2 : ℝ))).mul
        (ContDiffOn.sum fun a _ ↦ (hcoord_cd a).pow 2)).contMDiffOn.smul_section hτ_on
    exact ((contMDiffOn_const (c := c₀)).smul_section hτ_on).add_section h1 |>.add_section h2
  rep_congr_at _ _ _ _ _ _ _ _ hvv' := by simp [hvv']
  milne_boost_law {U v v' β x} _ hx hv hv' _ _ hβv hβsharp := by
    let G := scaledModelGalileiManifold hn f hf_cd hf_ne
    have hβ_sp : ∀ a : Fin n, β x ![ofModelVec x (spacelikeBasisVec a)] =
        (toModelVec (v x)).2.ofLp a - (toModelVec (v' x)).2.ofLp a := fun a ↦ by
      have h1 := congrArg (fun w : TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x ↦
        ofModelCovector x (dxCovector a) w) hβsharp
      rw [G.apply_sharp] at h1
      dsimp [G, scaledModelGalileiManifold] at h1
      simp only [dxCovector_spacelikeBasisVec, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, covectorAt_apply] at h1
      exact h1
    have hv1 : f x * (toModelVec (v x)).1 = 1 := by
      have h := hv x hx
      dsimp [scaledModelGalileiManifold] at h
      simpa [dtCovector] using h
    have hβ_t : β x ![ofModelVec x (timelikeBasisVec n)] = -f x * ∑ a : Fin n,
        (toModelVec (v x)).2.ofLp a * ((toModelVec (v x)).2.ofLp a - (toModelVec (v' x)).2.ofLp a)
        := by
      have h0 : covectorAt β x (v x) = 0 := by rw [covectorAt_apply]; exact hβv
      rw [model_tangent_decomp x (v x), map_add, map_sum] at h0
      simp only [map_smul, smul_eq_mul, covectorAt_apply, hβ_sp] at h0
      have hmul := congrArg (f x * ·) h0; simp only [mul_zero, mul_add] at hmul
      have hcancel : f x * (dtCovector n (toModelVec (v x)) *
          β x ![ofModelVec x (timelikeBasisVec n)]) =
          β x ![ofModelVec x (timelikeBasisVec n)] := by
        change f x * ((toModelVec (v x)).1 * β x ![ofModelVec x (timelikeBasisVec n)]) = _
        rw [← mul_assoc, hv1, one_mul]
      rw [hcancel] at hmul
      change β x ![ofModelVec x (timelikeBasisVec n)] +
        f x * ∑ a : Fin n, (toModelVec (v x)).2.ofLp a *
          ((toModelVec (v x)).2.ofLp a - (toModelVec (v' x)).2.ofLp a) = 0 at hmul
      linarith
    have hmet : (scaledModelGalileiManifold hn f hf_cd hf_ne).spaceMetric x
        (covectorAt β x) (covectorAt β x) =
        ∑ a : Fin n, ((toModelVec (v x)).2.ofLp a - (toModelVec (v' x)).2.ofLp a) ^ 2 := by
      dsimp [scaledModelGalileiManifold]
      simp only [covectorAt_apply, hβ_sp, sq]
    ext u; have hu_vec : u = ![u 0] := by ext i; fin_cases i; rfl
    have hclock_u : (scaledModelGalileiManifold hn f hf_cd hf_ne).clockForm x ![u 0] =
        f x * dtCovector n (toModelVec (u 0)) := by
      dsimp [scaledModelGalileiManifold]; simp
    have hβu : β x ![u 0] =
        dtCovector n (toModelVec (u 0)) * β x ![ofModelVec x (timelikeBasisVec n)] +
        ∑ a : Fin n, dxCovector a (toModelVec (u 0)) *
          β x ![ofModelVec x (spacelikeBasisVec a)] := by
      conv_lhs =>
        rw [← covectorAt_apply, model_tangent_decomp x (u 0)]
        simp only [map_add, map_sum, map_smul, smul_eq_mul, covectorAt_apply]
    rw [hu_vec]
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.sum_apply, hclock_u, modelDxForm_apply, Matrix.cons_val_zero,
      smul_eq_mul, hmet]
    rw [hβu, hβ_t]
    simp only [hβ_sp]
    have hsum_id : (1 / 2 * ∑ a : Fin n, ((toModelVec (v' x)).2.ofLp a) ^ 2) *
          (f x * dtCovector n (toModelVec (u 0))) +
        ∑ a : Fin n, -((toModelVec (v' x)).2.ofLp a) * dxCovector a (toModelVec (u 0)) =
        ((1 / 2 * ∑ a : Fin n, ((toModelVec (v x)).2.ofLp a) ^ 2) *
          (f x * dtCovector n (toModelVec (u 0))) +
          ∑ a : Fin n, -((toModelVec (v x)).2.ofLp a) * dxCovector a (toModelVec (u 0))) +
        (dtCovector n (toModelVec (u 0)) *
          (-f x * ∑ a : Fin n, (toModelVec (v x)).2.ofLp a *
            ((toModelVec (v x)).2.ofLp a - (toModelVec (v' x)).2.ofLp a)) +
          ∑ a : Fin n, dxCovector a (toModelVec (u 0)) *
            ((toModelVec (v x)).2.ofLp a - (toModelVec (v' x)).2.ofLp a)) +
        ((1 / 2 : ℝ) * ∑ a : Fin n,
          ((toModelVec (v x)).2.ofLp a - (toModelVec (v' x)).2.ofLp a) ^ 2)
          * (f x * dtCovector n (toModelVec (u 0))) := by
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    linarith [hsum_id]

/-- Flat Galilei manifold `(ℝ × EuclideanSpace ℝ (Fin n), dt, δ^{ab} ∂_a ⊗ ∂_b)` (`1 ≤ n`). -/
def flatGalileiManifold (hn : 1 ≤ n) :
    GalileiManifold 𝓘(ℝ, GalileiModelSpacetime n) (GalileiModelSpacetime n) ((⊤ : ℕ∞) + 1) n :=
  scaledModelGalileiManifold hn (fun _ ↦ 1) contDiff_const (fun _ ↦ one_ne_zero)

/-- The flat Galilei manifold has absolute time (`dτ = 0`). -/
theorem flatGalileiManifold_hasAbsoluteTime (hn : 1 ≤ n) :
    (flatGalileiManifold hn).HasAbsoluteTime := by
  have hω : (flatGalileiManifold hn).clockForm = modelDtForm n := by
    ext y u; simp [flatGalileiManifold, scaledModelGalileiManifold]
  change mextDeriv (flatGalileiManifold hn).clockForm = 0
  rw [hω, modelDtForm]
  exact mextDeriv_mextDeriv _
    ((isSmoothBundleForm_def 2 _).mpr ((isSmoothForm_def 2 _).mp
      ((isSmoothForm_ofFunction_iff (I := 𝓘(ℝ, GalileiModelSpacetime n)) (n := 2)
        (f := fun y : GalileiModelSpacetime n ↦ y.1)).mpr
        (contDiff_fst (n := (2 : WithTop ℕ∞))).contMDiff)))

/-- The flat Galilei manifold satisfies the twistless torsion condition (`τ ∧ dτ = 0`). -/
theorem flatGalileiManifold_isTwistlessTorsional (hn : 1 ≤ n) :
    (flatGalileiManifold hn).IsTwistlessTorsional :=
  GalileiManifold.IsTwistlessTorsional.of_hasAbsoluteTime _ (flatGalileiManifold_hasAbsoluteTime hn)

/-- Canonical Bargmann form on `flatGalileiManifold hn` vanishing along `v₀ = ∂_t`. -/
def flatBargmannForm (hn : 1 ≤ n) : BargmannForm (flatGalileiManifold hn) :=
  scaledModelBargmannForm hn (fun _ ↦ 1) contDiff_const (fun _ ↦ one_ne_zero) 0

/-- Non-vacuity of `GalileiManifold` on `ℝ × EuclideanSpace ℝ (Fin n)` (`1 ≤ n`). -/
theorem nonempty_galileiManifold (hn : 1 ≤ n) :
    Nonempty (GalileiManifold 𝓘(ℝ, GalileiModelSpacetime n) (GalileiModelSpacetime n)
      ((⊤ : ℕ∞) + 1) n) :=
  ⟨flatGalileiManifold hn⟩

/-- Non-vacuity of `BargmannForm` on `flatGalileiManifold hn`. -/
theorem nonempty_bargmannForm (hn : 1 ≤ n) : Nonempty (BargmannForm (flatGalileiManifold hn)) :=
  ⟨flatBargmannForm hn⟩

/-- Exponential scale factor `exp(x¹)` for the twistless-torsional clock form `τ = exp(x¹) dt`. -/
def ttncScale (hn : 1 ≤ n) (x : GalileiModelSpacetime n) : ℝ := Real.exp (x.2.ofLp ⟨0, hn⟩)

/-- `ttncScale` is everywhere nonzero. -/
theorem ttncScale_ne_zero (hn : 1 ≤ n) (x : GalileiModelSpacetime n) :
    ttncScale hn x ≠ 0 := Real.exp_ne_zero _

/-- `ttncScale` is smooth. -/
theorem ttncScale_contDiff (hn : 1 ≤ n) : ContDiff ℝ ((⊤ : ℕ∞) + 1) (ttncScale hn) :=
  Real.contDiff_exp.comp (((EuclideanSpace.proj (⟨0, hn⟩ : Fin n)).contDiff
    (n := ((⊤ : ℕ∞) + 1)) (𝕜 := ℝ)).comp contDiff_snd)

/-- Genuinely twistless-torsional Newton--Cartan manifold on `ℝ × EuclideanSpace ℝ (Fin n)`
(`1 ≤ n`) with `τ = exp(x¹) dt`, satisfying `τ ∧ dτ = 0` and `dτ ≠ 0`. -/
def ttncManifold (hn : 1 ≤ n) :
    GalileiManifold 𝓘(ℝ, GalileiModelSpacetime n) (GalileiModelSpacetime n) ((⊤ : ℕ∞) + 1) n :=
  scaledModelGalileiManifold hn (ttncScale hn) (ttncScale_contDiff hn) (ttncScale_ne_zero hn)

private lemma ttncManifold_mextDeriv_apply (hn : 1 ≤ n) (x u w : GalileiModelSpacetime n) :
    mextDeriv (ttncManifold hn).clockForm x ![ofModelVec x u, ofModelVec x w] =
      fderiv ℝ (ttncScale hn) x u * dtCovector n w -
        fderiv ℝ (ttncScale hn) x w * dtCovector n u := by
  let dt1 : GalileiModelSpacetime n [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := GalileiModelSpacetime n)
      (F := ℝ) (0 : Fin 1) (dtCovector n)
  let clockFormR : GalileiModelSpacetime n → GalileiModelSpacetime n [⋀^Fin 1]→L[ℝ] ℝ :=
    fun y ↦ ttncScale hn y • dt1
  have hω : (ttncManifold hn).clockForm = clockFormR := by
    ext y v
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv]
    change (ttncScale hn y • modelDtForm n y) ![v 0] = (ttncScale hn y • dt1) ![v 0]
    simp [dt1, toModelVec]
  have hclock_cd : ContDiff ℝ ((⊤ : ℕ∞) + 1) clockFormR :=
    (ttncScale_contDiff hn).smul contDiff_const
  rw [hω, mextDeriv_eq_extDeriv clockFormR x]
  change (extDeriv clockFormR x) ![u, w] = _
  rw [extDeriv_apply_pair_of_differentiableAt
    (hclock_cd.differentiable (by decide : ((⊤ : ℕ∞) + 1 : WithTop ℕ∞) ≠ 0) x) u w]
  have hf : ∀ v : GalileiModelSpacetime n,
      fderiv ℝ (fun y ↦ clockFormR y (fun _ ↦ v)) x = dtCovector n v • fderiv ℝ (ttncScale hn) x :=
    fun v ↦ by
      have heq : (fun y ↦ clockFormR y (fun _ ↦ v)) = fun y ↦ ttncScale hn y * dtCovector n v := by
        ext y; dsimp [clockFormR, dt1]; change (ttncScale hn y • dtCovector n) v = _; simp
      rw [heq, fderiv_mul_const
        ((ttncScale_contDiff hn).differentiable (by decide : ((⊤ : ℕ∞) + 1 : WithTop ℕ∞) ≠ 0) x)]
  rw [hf w, hf u]; simp [mul_comm]

private lemma wedge_one_two_apply
    (α : RoughForm 𝓘(ℝ, GalileiModelSpacetime n) (GalileiModelSpacetime n) ℝ 1)
    (β : RoughForm 𝓘(ℝ, GalileiModelSpacetime n) (GalileiModelSpacetime n) ℝ 2)
    (x : GalileiModelSpacetime n) (v : Fin 3 → TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x) :
    (α.wedge β x) v = α x ![v 0] * β x ![v 1, v 2] -
      α x ![v 1] * β x ![v 0, v 2] + α x ![v 2] * β x ![v 0, v 1] := by
  rw [RoughForm.wedge_apply]; have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
        Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have h1 : ∀ g : Fin 1 → TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x, g = ![g 0] :=
    fun g ↦ by ext i; fin_cases i; rfl
  have h2 : ∀ g : Fin 2 → TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x, g = ![g 0, g 1] :=
    fun g ↦ by ext i; fin_cases i <;> rfl
  have hswap : ∀ u w, β x ![w, u] = -β x ![u, w] := fun u w ↦ by
    simpa using (β x).map_swap ![u, w] (i := 0) (j := 1) Fin.zero_ne_one
  have hs1 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := by decide
  have hs2 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 := by decide
  have hs3 : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 := by decide
  have hca0 : Fin.castAdd 2 (0 : Fin 1) = (0 : Fin 3) := rfl
  have hna0 : Fin.natAdd 1 (0 : Fin 2) = (1 : Fin 3) := rfl
  have hna1 : Fin.natAdd 1 (1 : Fin 2) = (2 : Fin 3) := rfl
  simp only [Equiv.Perm.sign_one, Equiv.Perm.sign_mul, hs1, hs2, hs3, one_smul, smul_eq_mul]
  rw [h1 (fun i ↦ v _), h2 (fun i ↦ v _), h1 (fun i ↦ v _), h2 (fun i ↦ v _),
    h1 (fun i ↦ v _), h2 (fun i ↦ v _), h1 (fun i ↦ v _), h2 (fun i ↦ v _),
    h1 (fun i ↦ v _), h2 (fun i ↦ v _), h1 (fun i ↦ v _), h2 (fun i ↦ v _)]
  simp only [hca0, hna0, hna1, Equiv.Perm.coe_one, Equiv.Perm.coe_mul, Equiv.swap_apply_def,
    Function.comp_apply, id_eq, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_ne_one,
    one_ne_zero]
  have hfac : ((↑(Nat.factorial 1) * ↑(Nat.factorial 2) : ℝ))⁻¹ = (2 : ℝ)⁻¹ := by
    norm_num [Nat.factorial]
  rw [hfac, hswap (v 1) (v 2), hswap (v 0) (v 2), hswap (v 0) (v 1)]
  simp only [Units.smul_def, Units.val_neg, Units.val_one, Units.val_mul]
  ring

/-- `ttncManifold hn` satisfies the twistless torsion condition `τ ∧ dτ = 0`. -/
theorem ttncManifold_isTwistlessTorsional (hn : 1 ≤ n) :
    (ttncManifold hn).IsTwistlessTorsional := by
  ext x v; rw [wedge_one_two_apply]; change _ = (0 : ℝ)
  have h0 : v 0 = ofModelVec x (toModelVec (v 0)) := rfl
  have h1 : v 1 = ofModelVec x (toModelVec (v 1)) := rfl
  have h2 : v 2 = ofModelVec x (toModelVec (v 2)) := rfl
  rw [h0, h1, h2, ttncManifold_mextDeriv_apply, ttncManifold_mextDeriv_apply,
    ttncManifold_mextDeriv_apply]
  have hclock (w : GalileiModelSpacetime n) :
      (ttncManifold hn).clockForm x ![ofModelVec x w] = ttncScale hn x * dtCovector n w := by
    dsimp [ttncManifold, scaledModelGalileiManifold]; simp
  rw [hclock, hclock, hclock]
  ring

/-- `ttncManifold hn` does NOT have absolute time (`dτ ≠ 0`). -/
theorem ttncManifold_not_hasAbsoluteTime (hn : 1 ≤ n) : ¬ (ttncManifold hn).HasAbsoluteTime := by
  intro habs; rw [GalileiManifold.hasAbsoluteTime_iff] at habs
  let u₁ := ofModelVec 0 (spacelikeBasisVec ⟨0, hn⟩); let u₂ := ofModelVec 0 (timelikeBasisVec n)
  have h0 : mextDeriv (ttncManifold hn).clockForm 0 ![u₁, u₂] = 0 := by rw [habs]; rfl
  rw [ttncManifold_mextDeriv_apply] at h0
  have hderiv : fderiv ℝ (ttncScale hn) 0 (spacelikeBasisVec ⟨0, hn⟩) = 1 := by
    have hline : HasDerivAt (fun s : ℝ ↦ ttncScale hn (s • spacelikeBasisVec ⟨0, hn⟩)) 1 0 := by
      have heq : (fun s : ℝ ↦ ttncScale hn (s • spacelikeBasisVec ⟨0, hn⟩)) = Real.exp := by
        ext s; simp [ttncScale, spacelikeBasisVec, EuclideanSpace.single]
      rw [heq]; simpa using Real.hasDerivAt_exp 0
    have hf : HasFDerivAt (ttncScale hn) (fderiv ℝ (ttncScale hn) 0)
        ((0 : ℝ) • spacelikeBasisVec ⟨0, hn⟩) := by
      rw [zero_smul]
      exact ((ttncScale_contDiff hn).differentiable
        (by decide : ((⊤ : ℕ∞) + 1 : WithTop ℕ∞) ≠ 0) (0 : GalileiModelSpacetime n)).hasFDerivAt
    have hcomp := hf.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).smul_const (spacelikeBasisVec ⟨0, hn⟩))
    simp only [id_eq, one_smul] at hcomp; exact hcomp.unique hline
  simp [hderiv] at h0

/-- Bargmann form on `ttncManifold hn` with nonvanishing invariant potential `φ̂`. -/
def ttncBargmannForm (hn : 1 ≤ n) : BargmannForm (ttncManifold hn) :=
  scaledModelBargmannForm hn (ttncScale hn) (ttncScale_contDiff hn) (ttncScale_ne_zero hn) 1

/-- On `ttncManifold hn`, the locally Galilei-invariant potential `φ̂` of `ttncBargmannForm hn` is
nonzero (`φ̂ = 1 ≠ 0`). -/
theorem ttncBargmannForm_invariantPotentialOn_ne_zero (hn : 1 ≤ n) :
    let v₀ : ∀ x : GalileiModelSpacetime n, TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x :=
      fun x ↦ ofModelVec x ((ttncScale hn x)⁻¹, 0)
    (ttncBargmannForm hn).invariantPotentialOn univ v₀ 0 ≠ 0 := by
  intro v₀
  have hclock0 : (scaledModelGalileiManifold hn (ttncScale hn) (ttncScale_contDiff hn)
      (ttncScale_ne_zero hn)).clockForm 0 ![v₀ 0] = 1 := by
    dsimp [scaledModelGalileiManifold]
    simp [v₀, dtCovector, mul_inv_cancel₀ (ttncScale_ne_zero hn 0)]
  have hclock_sp (a : Fin n) :
      (scaledModelGalileiManifold hn (ttncScale hn) (ttncScale_contDiff hn)
        (ttncScale_ne_zero hn)).clockForm 0 ![ofModelVec 0 (spacelikeBasisVec a)] = 0 := by
    dsimp [scaledModelGalileiManifold]; simp
  have h1 : (ttncBargmannForm hn).rep univ v₀ 0 ![v₀ 0] = 1 := by
    dsimp only [ttncBargmannForm, scaledModelBargmannForm, BargmannForm.rep]
    simp [hclock0, v₀]
  have h2 : (ttncManifold hn).spaceMetric 0 (covectorAt ((ttncBargmannForm hn).rep univ v₀) 0)
      (covectorAt ((ttncBargmannForm hn).rep univ v₀) 0) = 0 := by
    dsimp only [ttncManifold, scaledModelGalileiManifold]
    rw [flatModelSpaceMetric_apply]; refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hsp : covectorAt ((ttncBargmannForm hn).rep univ v₀) 0
        (ofModelVec 0 (spacelikeBasisVec a)) = 0 := by
      rw [covectorAt_apply]
      dsimp only [ttncBargmannForm, scaledModelBargmannForm, BargmannForm.rep]
      simp [hclock_sp a, v₀]
    rw [hsp, mul_zero]
  rw [BargmannForm.invariantPotentialOn_def, h1, h2]
  norm_num

end IntendedDomainModels

end Papers.arxiv_2402_05105
