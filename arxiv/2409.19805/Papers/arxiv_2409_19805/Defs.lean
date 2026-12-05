module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
José Afonso Barrionuevo, Felipe Gonçalves, José Victor Medeiros, Lucas Oliveira, "On the Uniqueness
of the Norton-Sullivan Quasiconformal extension", arXiv:2409.19805v2 (2026-01-30),
https://arxiv.org/abs/2409.19805v2. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2409.19805/README.md. -/

public import PaperLib.Analysis.Quasiconformal.Quasisymmetric
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Definitions for the Uniqueness of the Norton–Sullivan Extension (`arxiv-2409.19805`)

Core definitions and API lemmas for Sections 1.1–1.2 of Barrionuevo, Gonçalves, Medeiros, and
Oliveira, *On the Uniqueness of the Norton-Sullivan Quasiconformal extension*
(`FinalBGOM.tex`), in `namespace Papers.«arxiv-2409.19805»`:

- Real-line homeomorphism classes: `IsBiLipschitzHomeo`, `BiLipschitzHomeo`, `IsBiLipschitzC1`,
  `BiLipschitzC1`, `TendstoBLPlus`.
- Upper half-plane classes: `uhpPt`, `uhpSetEquiv`, `extendUHP`, `IsQuasiconformalUHP`,
  `QCHomeoUHP`.
- Admissible extensions (Definition 1): `IsAdmissibleExtension`.
- Affine group and action: `AffineParam`, `shearScale`, `AffineUHP`,
  `affineParamEquivAffineUHP`, `actExtension`.
- Norton–Sullivan family (Definition 2, Eqs. (3)–(5)) & Conjecture 1: `nortonSullivanRaw`,
  `nortonSullivanExt`, `nortonSullivanBase`, `nortonSullivanZero`, `nortonSullivanMap`,
  `BrazilianDreamConjecture`.

## Source correspondence

- `FinalBGOM.tex`: Section 1.1 (`BLip(ℝ)`, `QC(ℍ)`,
  `\label{triang-ext}`), Section 1.2 (`BL₊(ℝ)`, Definition 1, affine group action, Definition 2,
  Conjecture 1 `\label{conj}`).
-/

@[expose] public section

open Filter Set Topology UpperHalfPlane
open scoped UpperHalfPlane

namespace Papers.arxiv_2409_19805

/-! ### 1. Real-Line Bi-Lipschitz Homeomorphisms (`BLip(ℝ)` and `BL₊(ℝ)`) -/

section RealHomeos

/-- An increasing homeomorphism `f : ℝ → ℝ` is *bi-Lipschitz* (`f ∈ BLip(ℝ)`) if there exists
`c ≥ 1` such that `c⁻¹ * |x - y| ≤ |f x - f y| ≤ c * |x - y|` for all `x, y ∈ ℝ`. -/
def IsBiLipschitzHomeo (f : ℝ → ℝ) : Prop :=
  Real.IsIncreasingHomeo f ∧
    ∃ c : ℝ, 1 ≤ c ∧ ∀ x y : ℝ, c⁻¹ * |x - y| ≤ |f x - f y| ∧ |f x - f y| ≤ c * |x - y|

lemma isBiLipschitzHomeo_def (f : ℝ → ℝ) : IsBiLipschitzHomeo f = (Real.IsIncreasingHomeo f ∧
    ∃ c : ℝ, 1 ≤ c ∧ ∀ x y : ℝ, c⁻¹ * |x - y| ≤ |f x - f y| ∧ |f x - f y| ≤ c * |x - y|) := rfl

@[simp, grind =] lemma isBiLipschitzHomeo_iff {f : ℝ → ℝ} :
    IsBiLipschitzHomeo f ↔ Real.IsIncreasingHomeo f ∧
      ∃ c : ℝ, 1 ≤ c ∧ ∀ x y : ℝ, c⁻¹ * |x - y| ≤ |f x - f y| ∧ |f x - f y| ≤ c * |x - y| :=
  Iff.rfl

theorem IsBiLipschitzHomeo.isIncreasingHomeo {f : ℝ → ℝ} (hf : IsBiLipschitzHomeo f) :
    Real.IsIncreasingHomeo f := hf.1
theorem IsBiLipschitzHomeo.strictMono {f : ℝ → ℝ} (hf : IsBiLipschitzHomeo f) : StrictMono f :=
  hf.1.1
theorem IsBiLipschitzHomeo.continuous {f : ℝ → ℝ} (hf : IsBiLipschitzHomeo f) : Continuous f :=
  hf.1.2.1
theorem IsBiLipschitzHomeo.surjective {f : ℝ → ℝ} (hf : IsBiLipschitzHomeo f) :
    Function.Surjective f := hf.1.2.2
theorem IsBiLipschitzHomeo.injective {f : ℝ → ℝ} (hf : IsBiLipschitzHomeo f) :
    Function.Injective f := hf.strictMono.injective

/-- The bundled `ℝ ≃ₜ ℝ` homeomorphism underlying an increasing homeomorphism of `ℝ`. -/
noncomputable def increasingHomeoToHomeomorph {f : ℝ → ℝ} (hf : Real.IsIncreasingHomeo f) :
    ℝ ≃ₜ ℝ := (StrictMono.orderIsoOfSurjective f hf.1 hf.2.2).toHomeomorph

@[simp] lemma increasingHomeoToHomeomorph_apply {f : ℝ → ℝ} (hf : Real.IsIncreasingHomeo f)
    (x : ℝ) : increasingHomeoToHomeomorph hf x = f x := rfl

lemma increasingHomeoToHomeomorph_symm_strictMono {f : ℝ → ℝ} (hf : Real.IsIncreasingHomeo f) :
    StrictMono (increasingHomeoToHomeomorph hf).symm :=
  (StrictMono.orderIsoOfSurjective f hf.1 hf.2.2).symm.strictMono

/-- The identity `id : ℝ → ℝ` is a bi-Lipschitz homeomorphism. -/
theorem isBiLipschitzHomeo_id : IsBiLipschitzHomeo id :=
  ⟨Real.isIncreasingHomeo_id, 1, le_rfl, fun _ _ ↦ by simp⟩

/-- Composition of bi-Lipschitz homeomorphisms of `ℝ` is bi-Lipschitz. -/
theorem IsBiLipschitzHomeo.comp {f g : ℝ → ℝ} (hf : IsBiLipschitzHomeo f)
    (hg : IsBiLipschitzHomeo g) : IsBiLipschitzHomeo (f ∘ g) := by
  refine ⟨⟨hf.strictMono.comp hg.strictMono, hf.continuous.comp hg.continuous,
    hf.surjective.comp hg.surjective⟩, ?_⟩
  obtain ⟨cf, hcf, hbf⟩ := hf.2; obtain ⟨cg, hcg, hbg⟩ := hg.2
  refine ⟨cf * cg, by nlinarith, fun x y ↦ ?_⟩
  have h1 := hbf (g x) (g y); have h2 := hbg x y; have hcf_pos : 0 < cf := by linarith
  exact ⟨(by rw [mul_inv, mul_assoc]; exact
      (mul_le_mul_of_nonneg_left h2.1 (inv_nonneg.mpr hcf_pos.le)).trans h1.1),
    h1.2.trans ((mul_le_mul_of_nonneg_left h2.2 hcf_pos.le).trans_eq (mul_assoc _ _ _).symm)⟩

/-- Positive affine maps `x ↦ a * x + b` (`0 < a`) are bi-Lipschitz homeomorphisms of `ℝ`. -/
theorem isBiLipschitzHomeo_affine {a : ℝ} (b : ℝ) (ha : 0 < a) :
    IsBiLipschitzHomeo (fun x : ℝ ↦ a * x + b) := by
  refine ⟨⟨(strictMono_mul_left_of_pos ha).add_const b, by fun_prop, fun y ↦
    ⟨(y - b) / a, by field_simp [ha.ne']; ring⟩⟩, max a a⁻¹, ?_, fun x y ↦ ?_⟩
  · exact le_max_iff.mpr (le_total 1 a |>.imp id fun h ↦ one_le_inv₀ ha |>.mpr h)
  · have hmax_pos : 0 < max a a⁻¹ := lt_of_lt_of_le (inv_pos.mpr ha) (le_max_right a a⁻¹)
    have hinv : (max a a⁻¹)⁻¹ ≤ a := (inv_le_comm₀ ha hmax_pos).mp (le_max_right a a⁻¹)
    rw [show (a * x + b) - (a * y + b) = a * (x - y) by ring, abs_mul, abs_of_pos ha]
    exact ⟨mul_le_mul_of_nonneg_right hinv (abs_nonneg _),
      mul_le_mul_of_nonneg_right (le_max_left a a⁻¹) (abs_nonneg _)⟩

/-- The inverse of a bi-Lipschitz homeomorphism of `ℝ` is bi-Lipschitz. -/
theorem IsBiLipschitzHomeo.symm_toHomeomorph {f : ℝ → ℝ} (hf : IsBiLipschitzHomeo f) :
    IsBiLipschitzHomeo ((increasingHomeoToHomeomorph hf.isIncreasingHomeo).symm : ℝ → ℝ) := by
  let e := increasingHomeoToHomeomorph hf.isIncreasingHomeo
  refine ⟨⟨increasingHomeoToHomeomorph_symm_strictMono hf.isIncreasingHomeo,
    e.symm.continuous, e.symm.surjective⟩, ?_⟩
  obtain ⟨c, hc, hbd⟩ := hf.2; refine ⟨c, hc, fun u v ↦ ?_⟩
  have huv := hbd (e.symm u) (e.symm v)
  have hu : f (e.symm u) = u := e.apply_symm_apply u
  have hv : f (e.symm v) = v := e.apply_symm_apply v
  rw [hu, hv] at huv; have hc_pos : 0 < c := by linarith
  exact ⟨(mul_le_mul_of_nonneg_left huv.2 (by positivity)).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]),
    (by rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] :
      |e.symm u - e.symm v| = c * (c⁻¹ * |e.symm u - e.symm v|)).symm ▸
      mul_le_mul_of_nonneg_left huv.1 hc_pos.le⟩

/-- The group `BLip(ℝ)` of orientation-preserving bi-Lipschitz homeomorphisms of `ℝ`. -/
structure BiLipschitzHomeo where
  /-- Underlying real function. -/
  toFun : ℝ → ℝ
  /-- Proof that `toFun` is an increasing bi-Lipschitz homeomorphism of `ℝ`. -/
  isBiLipschitzHomeo' : IsBiLipschitzHomeo toFun

instance : FunLike BiLipschitzHomeo ℝ ℝ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem BiLipschitzHomeo.ext {f g : BiLipschitzHomeo} (h : ∀ x : ℝ, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp] lemma BiLipschitzHomeo.coe_mk (f : ℝ → ℝ) (hf : IsBiLipschitzHomeo f) :
    ((⟨f, hf⟩ : BiLipschitzHomeo) : ℝ → ℝ) = f := rfl
@[simp] lemma BiLipschitzHomeo.toFun_eq_coe (f : BiLipschitzHomeo) : f.toFun = f := rfl

theorem BiLipschitzHomeo.isBiLipschitzHomeo (f : BiLipschitzHomeo) : IsBiLipschitzHomeo f :=
  f.isBiLipschitzHomeo'

/-- The underlying `ℝ ≃ₜ ℝ` homeomorphism of a `BiLipschitzHomeo`. -/
noncomputable def BiLipschitzHomeo.toHomeomorph (f : BiLipschitzHomeo) : ℝ ≃ₜ ℝ :=
  increasingHomeoToHomeomorph f.isBiLipschitzHomeo.isIncreasingHomeo

@[simp] lemma BiLipschitzHomeo.toHomeomorph_apply (f : BiLipschitzHomeo) (x : ℝ) :
    f.toHomeomorph x = f x := rfl

instance : One BiLipschitzHomeo := ⟨⟨id, isBiLipschitzHomeo_id⟩⟩
instance : Mul BiLipschitzHomeo :=
  ⟨fun f g ↦ ⟨f ∘ g, f.isBiLipschitzHomeo.comp g.isBiLipschitzHomeo⟩⟩
noncomputable instance : Inv BiLipschitzHomeo :=
  ⟨fun f ↦ ⟨f.toHomeomorph.symm, f.isBiLipschitzHomeo.symm_toHomeomorph⟩⟩

@[simp] lemma BiLipschitzHomeo.one_apply (x : ℝ) : (1 : BiLipschitzHomeo) x = x := rfl
@[simp] lemma BiLipschitzHomeo.mul_apply (f g : BiLipschitzHomeo) (x : ℝ) :
    (f * g) x = f (g x) := rfl
lemma BiLipschitzHomeo.inv_apply (f : BiLipschitzHomeo) (x : ℝ) :
    f⁻¹ x = f.toHomeomorph.symm x := rfl

noncomputable instance : Group BiLipschitzHomeo where
  mul_assoc _ _ _ := BiLipschitzHomeo.ext fun _ ↦ rfl
  one_mul _ := BiLipschitzHomeo.ext fun _ ↦ rfl
  mul_one _ := BiLipschitzHomeo.ext fun _ ↦ rfl
  inv_mul_cancel f := BiLipschitzHomeo.ext fun x ↦ f.toHomeomorph.symm_apply_apply x

@[simp] lemma BiLipschitzHomeo.apply_inv_apply (f : BiLipschitzHomeo) (x : ℝ) : f (f⁻¹ x) = x :=
  f.toHomeomorph.apply_symm_apply x
@[simp] lemma BiLipschitzHomeo.inv_apply_apply (f : BiLipschitzHomeo) (x : ℝ) : f⁻¹ (f x) = x :=
  f.toHomeomorph.symm_apply_apply x
@[simp] lemma BiLipschitzHomeo.toHomeomorph_symm_apply (f : BiLipschitzHomeo) (x : ℝ) :
    f.toHomeomorph.symm x = f⁻¹ x := rfl

theorem BiLipschitzHomeo.strictMono (f : BiLipschitzHomeo) : StrictMono f :=
  f.isBiLipschitzHomeo.strictMono
theorem BiLipschitzHomeo.continuous (f : BiLipschitzHomeo) : Continuous f :=
  f.isBiLipschitzHomeo.continuous
theorem BiLipschitzHomeo.surjective (f : BiLipschitzHomeo) : Function.Surjective f :=
  f.isBiLipschitzHomeo.surjective
theorem BiLipschitzHomeo.injective (f : BiLipschitzHomeo) : Function.Injective f :=
  f.isBiLipschitzHomeo.injective

/-- Positive affine map `x ↦ a * x + b` (`0 < a`) as an element of `BiLipschitzHomeo`. -/
def BiLipschitzHomeo.affine (a b : ℝ) (ha : 0 < a) : BiLipschitzHomeo :=
  ⟨fun x ↦ a * x + b, isBiLipschitzHomeo_affine b ha⟩

@[simp] lemma BiLipschitzHomeo.affine_apply (a b : ℝ) (ha : 0 < a) (x : ℝ) :
    BiLipschitzHomeo.affine a b ha x = a * x + b := rfl

/-- A function `f : ℝ → ℝ` belongs to `BL₊(ℝ)` (`IsBiLipschitzC1 f`) if `f ∈ C¹(ℝ)` and there
exist `b, B` with `0 < b` such that `b ≤ deriv f x ≤ B` for all `x ∈ ℝ`. -/
def IsBiLipschitzC1 (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ ∃ b B : ℝ, 0 < b ∧ ∀ x : ℝ, b ≤ deriv f x ∧ deriv f x ≤ B

lemma isBiLipschitzC1_def (f : ℝ → ℝ) :
    IsBiLipschitzC1 f =
      (ContDiff ℝ 1 f ∧ ∃ b B : ℝ, 0 < b ∧ ∀ x : ℝ, b ≤ deriv f x ∧ deriv f x ≤ B) := rfl

@[simp, grind =]
lemma isBiLipschitzC1_iff {f : ℝ → ℝ} :
    IsBiLipschitzC1 f ↔
      ContDiff ℝ 1 f ∧ ∃ b B : ℝ, 0 < b ∧ ∀ x : ℝ, b ≤ deriv f x ∧ deriv f x ≤ B := Iff.rfl

theorem IsBiLipschitzC1.contDiff {f : ℝ → ℝ} (hf : IsBiLipschitzC1 f) : ContDiff ℝ 1 f := hf.1
theorem IsBiLipschitzC1.differentiable {f : ℝ → ℝ} (hf : IsBiLipschitzC1 f) :
    Differentiable ℝ f := hf.1.differentiable one_ne_zero
theorem IsBiLipschitzC1.continuous {f : ℝ → ℝ} (hf : IsBiLipschitzC1 f) :
    Continuous f := hf.differentiable.continuous
theorem IsBiLipschitzC1.continuous_deriv {f : ℝ → ℝ} (hf : IsBiLipschitzC1 f) :
    Continuous (deriv f) := hf.1.continuous_deriv le_rfl
theorem IsBiLipschitzC1.deriv_pos {f : ℝ → ℝ} (hf : IsBiLipschitzC1 f) (x : ℝ) :
    0 < deriv f x := by obtain ⟨_, _, hb, hbd⟩ := hf.2; exact lt_of_lt_of_le hb (hbd x).1

/-- Every `IsBiLipschitzC1` function is an increasing bi-Lipschitz homeomorphism (`BL₊ ⊆ BLip`). -/
theorem IsBiLipschitzC1.isBiLipschitzHomeo {f : ℝ → ℝ} (hf : IsBiLipschitzC1 f) :
    IsBiLipschitzHomeo f := by
  obtain ⟨b, B, hb, hbd⟩ := hf.2
  have hmono : StrictMono f := strictMono_of_deriv_pos fun x ↦ lt_of_lt_of_le hb (hbd x).1
  have hdiff := hf.differentiable
  have hsurj : Function.Surjective f := fun y ↦ by
    have hlow : ∃ a : ℝ, f a ≤ y := by
      refine ⟨min 0 ((y - f 0) / b), ?_⟩
      have hmvt := mul_sub_le_image_sub_of_le_deriv hdiff (fun x ↦ (hbd x).1)
        (min_le_left 0 ((y - f 0) / b))
      have hmul : b * (-((y - f 0) / b)) ≤ b * (0 - min 0 ((y - f 0) / b)) :=
        mul_le_mul_of_nonneg_left (by linarith [min_le_right 0 ((y - f 0) / b)]) hb.le
      have hcalc : b * (-((y - f 0) / b)) = f 0 - y := by field_simp [hb.ne']; ring
      linarith
    have hhigh : ∃ c : ℝ, y ≤ f c := by
      refine ⟨max 0 ((y - f 0) / b), ?_⟩
      have hmvt := mul_sub_le_image_sub_of_le_deriv hdiff (fun x ↦ (hbd x).1)
        (le_max_left 0 ((y - f 0) / b))
      have hmul : b * ((y - f 0) / b) ≤ b * (max 0 ((y - f 0) / b) - 0) :=
        mul_le_mul_of_nonneg_left (by linarith [le_max_right 0 ((y - f 0) / b)]) hb.le
      have hcalc : b * ((y - f 0) / b) = y - f 0 := by field_simp [hb.ne']
      linarith
    obtain ⟨a, ha⟩ := hlow; obtain ⟨c, hc⟩ := hhigh
    rcases le_total a c with hac | hca
    · exact (intermediate_value_Icc hac hf.continuous.continuousOn ⟨ha, hc⟩).imp fun _ h ↦ h.2
    · exact ⟨a, le_antisymm ha (hc.trans (hmono.monotone hca))⟩
  refine ⟨⟨hmono, hf.continuous, hsurj⟩, max (max B b⁻¹) 1, le_max_right _ _, fun x y ↦ ?_⟩
  set C := max (max B b⁻¹) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hB : B ≤ C := (le_max_left B b⁻¹).trans (le_max_left _ 1)
  have hinv : C⁻¹ ≤ b := (inv_le_comm₀ hb hC_pos).mp ((le_max_right B b⁻¹).trans (le_max_left _ 1))
  have hxy : ∀ u v : ℝ, u ≤ v → C⁻¹ * (v - u) ≤ f v - f u ∧ f v - f u ≤ C * (v - u) :=
    fun u v huv ↦
      ⟨(mul_le_mul_of_nonneg_right hinv (sub_nonneg.mpr huv)).trans
          (mul_sub_le_image_sub_of_le_deriv hdiff (fun t ↦ (hbd t).1) huv),
        (image_sub_le_mul_sub_of_deriv_le hdiff (fun t ↦ (hbd t).2) huv).trans
          (mul_le_mul_of_nonneg_right hB (sub_nonneg.mpr huv))⟩
  rcases le_total x y with hle | hle
  · have hres := hxy x y hle
    rw [← abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm y x,
      ← abs_of_nonneg (sub_nonneg.mpr (hmono.monotone hle)), abs_sub_comm (f y) (f x)] at hres
    exact hres
  · have hres := hxy y x hle
    rw [← abs_of_nonneg (sub_nonneg.mpr hle),
      ← abs_of_nonneg (sub_nonneg.mpr (hmono.monotone hle))] at hres
    exact hres

/-- The identity map belongs to `BL₊(ℝ)`. -/
theorem isBiLipschitzC1_id : IsBiLipschitzC1 id :=
  ⟨contDiff_id, 1, 1, zero_lt_one, fun _ ↦ by simp⟩

/-- Composition of `BL₊(ℝ)` maps belongs to `BL₊(ℝ)`. -/
theorem IsBiLipschitzC1.comp {f g : ℝ → ℝ} (hf : IsBiLipschitzC1 f) (hg : IsBiLipschitzC1 g) :
    IsBiLipschitzC1 (f ∘ g) := by
  refine ⟨hf.contDiff.comp hg.contDiff, ?_⟩
  obtain ⟨bf, Bf, hbf, hbdf⟩ := hf.2; obtain ⟨bg, Bg, hbg, hbdg⟩ := hg.2
  refine ⟨bf * bg, Bf * Bg, mul_pos hbf hbg, fun x ↦ ?_⟩
  rw [deriv_comp x (hf.differentiable _) (hg.differentiable _)]
  exact ⟨mul_le_mul (hbdf (g x)).1 (hbdg x).1 hbg.le (hbf.le.trans (hbdf (g x)).1),
    mul_le_mul (hbdf (g x)).2 (hbdg x).2 (hbg.le.trans (hbdg x).1)
      (hbf.le.trans (hbdf (g x)).1 |>.trans (hbdf (g x)).2)⟩

/-- Positive affine maps `x ↦ a * x + b` (`0 < a`) belong to `BL₊(ℝ)`. -/
theorem isBiLipschitzC1_affine {a : ℝ} (b : ℝ) (ha : 0 < a) :
    IsBiLipschitzC1 (fun x : ℝ ↦ a * x + b) := by
  refine ⟨(contDiff_const.mul contDiff_id).add contDiff_const, a, a, ha, fun x ↦ ?_⟩
  rw [(by simpa using ((hasDerivAt_id x).const_mul a).add_const b :
    HasDerivAt (fun t : ℝ ↦ a * t + b) a x).deriv]
  exact ⟨le_rfl, le_rfl⟩

/-- The inverse of a `BL₊(ℝ)` map belongs to `BL₊(ℝ)`. -/
theorem IsBiLipschitzC1.symm_toHomeomorph {f : ℝ → ℝ} (hf : IsBiLipschitzC1 f) :
    IsBiLipschitzC1 ((increasingHomeoToHomeomorph hf.isBiLipschitzHomeo.isIncreasingHomeo).symm :
      ℝ → ℝ) := by
  let e := increasingHomeoToHomeomorph hf.isBiLipschitzHomeo.isIncreasingHomeo
  have hc1 : ContDiff ℝ 1 (e.symm : ℝ → ℝ) :=
    e.contDiff_symm_deriv (f' := deriv f) (fun x ↦ (hf.deriv_pos x).ne')
      (fun x ↦ (hf.differentiable x).hasDerivAt) hf.contDiff
  obtain ⟨b, B, hb, hbd⟩ := hf.2
  have hB_pos : 0 < B := lt_of_lt_of_le hb ((hbd 0).1.trans (hbd 0).2)
  refine ⟨hc1, B⁻¹, b⁻¹, inv_pos.mpr hB_pos, fun y ↦ ?_⟩
  have hder : HasDerivAt (e.symm : ℝ → ℝ) (deriv f (e.symm y))⁻¹ y :=
    ((hf.differentiable (e.symm y)).hasDerivAt).of_local_left_inverse
      e.symm.continuous.continuousAt (hf.deriv_pos (e.symm y)).ne'
      (Eventually.of_forall fun w ↦ e.apply_symm_apply w)
  rw [hder.deriv]
  exact ⟨(inv_le_inv₀ hB_pos (hf.deriv_pos _)).mpr (hbd (e.symm y)).2,
    (inv_le_inv₀ (hf.deriv_pos _) hb).mpr (hbd (e.symm y)).1⟩

/-- The group `BL₊(ℝ)` of orientation-preserving `C¹` bi-Lipschitz homeomorphisms of `ℝ`. -/
structure BiLipschitzC1 where
  /-- Underlying real function. -/
  toFun : ℝ → ℝ
  /-- Proof that `toFun` belongs to `BL₊(ℝ)`. -/
  isBiLipschitzC1' : IsBiLipschitzC1 toFun

instance : FunLike BiLipschitzC1 ℝ ℝ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem BiLipschitzC1.ext {f g : BiLipschitzC1} (h : ∀ x : ℝ, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp] lemma BiLipschitzC1.coe_mk (f : ℝ → ℝ) (hf : IsBiLipschitzC1 f) :
    ((⟨f, hf⟩ : BiLipschitzC1) : ℝ → ℝ) = f := rfl
@[simp] lemma BiLipschitzC1.toFun_eq_coe (f : BiLipschitzC1) : f.toFun = f := rfl

theorem BiLipschitzC1.isBiLipschitzC1 (f : BiLipschitzC1) : IsBiLipschitzC1 f := f.isBiLipschitzC1'

instance : One BiLipschitzC1 := ⟨⟨id, isBiLipschitzC1_id⟩⟩
instance : Mul BiLipschitzC1 := ⟨fun f g ↦ ⟨f ∘ g, f.isBiLipschitzC1.comp g.isBiLipschitzC1⟩⟩
noncomputable instance : Inv BiLipschitzC1 :=
  ⟨fun f ↦ ⟨increasingHomeoToHomeomorph
      f.isBiLipschitzC1.isBiLipschitzHomeo.isIncreasingHomeo |>.symm,
    f.isBiLipschitzC1.symm_toHomeomorph⟩⟩

@[simp] lemma BiLipschitzC1.one_apply (x : ℝ) : (1 : BiLipschitzC1) x = x := rfl
@[simp] lemma BiLipschitzC1.mul_apply (f g : BiLipschitzC1) (x : ℝ) : (f * g) x = f (g x) := rfl
lemma BiLipschitzC1.inv_apply (f : BiLipschitzC1) (x : ℝ) :
    f⁻¹ x = (increasingHomeoToHomeomorph
      f.isBiLipschitzC1.isBiLipschitzHomeo.isIncreasingHomeo).symm x := rfl

noncomputable instance : Group BiLipschitzC1 where
  mul_assoc _ _ _ := BiLipschitzC1.ext fun _ ↦ rfl
  one_mul _ := BiLipschitzC1.ext fun _ ↦ rfl
  mul_one _ := BiLipschitzC1.ext fun _ ↦ rfl
  inv_mul_cancel f := BiLipschitzC1.ext fun x ↦
    (increasingHomeoToHomeomorph
      f.isBiLipschitzC1.isBiLipschitzHomeo.isIncreasingHomeo).symm_apply_apply x

@[simp] lemma BiLipschitzC1.apply_inv_apply (f : BiLipschitzC1) (x : ℝ) : f (f⁻¹ x) = x :=
  (increasingHomeoToHomeomorph
    f.isBiLipschitzC1.isBiLipschitzHomeo.isIncreasingHomeo).apply_symm_apply x
@[simp] lemma BiLipschitzC1.inv_apply_apply (f : BiLipschitzC1) (x : ℝ) : f⁻¹ (f x) = x :=
  (increasingHomeoToHomeomorph
    f.isBiLipschitzC1.isBiLipschitzHomeo.isIncreasingHomeo).symm_apply_apply x

/-- Group homomorphism embedding `BL₊(ℝ)` into `BLip(ℝ)`. -/
noncomputable def BiLipschitzC1.toBiLipschitzHomeo : BiLipschitzC1 →* BiLipschitzHomeo where
  toFun f := ⟨f, f.isBiLipschitzC1.isBiLipschitzHomeo⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma BiLipschitzC1.toBiLipschitzHomeo_apply (f : BiLipschitzC1) (x : ℝ) :
    f.toBiLipschitzHomeo x = f x := rfl

theorem BiLipschitzC1.toBiLipschitzHomeo_injective :
    Function.Injective BiLipschitzC1.toBiLipschitzHomeo := fun _ _ h ↦
  BiLipschitzC1.ext fun x ↦ DFunLike.congr_fun h x

/-- Positive affine map `x ↦ a * x + b` (`0 < a`) as an element of `BiLipschitzC1`. -/
def BiLipschitzC1.affine (a b : ℝ) (ha : 0 < a) : BiLipschitzC1 :=
  ⟨fun x ↦ a * x + b, isBiLipschitzC1_affine b ha⟩

@[simp] lemma BiLipschitzC1.affine_apply (a b : ℝ) (ha : 0 < a) (x : ℝ) :
    BiLipschitzC1.affine a b ha x = a * x + b := rfl
@[simp] lemma BiLipschitzC1.affine_one_zero : BiLipschitzC1.affine 1 0 zero_lt_one = 1 :=
  BiLipschitzC1.ext fun x ↦ by simp
lemma BiLipschitzC1.affine_mul_affine (a b : ℝ) (ha : 0 < a) (c d : ℝ) (hc : 0 < c) :
    BiLipschitzC1.affine a b ha * BiLipschitzC1.affine c d hc =
      BiLipschitzC1.affine (a * c) (a * d + b) (mul_pos ha hc) :=
  BiLipschitzC1.ext fun x ↦ by simp; ring

theorem BiLipschitzC1.contDiff (f : BiLipschitzC1) : ContDiff ℝ 1 f := f.isBiLipschitzC1.contDiff
theorem BiLipschitzC1.differentiable (f : BiLipschitzC1) : Differentiable ℝ f :=
  f.isBiLipschitzC1.differentiable
theorem BiLipschitzC1.continuous (f : BiLipschitzC1) : Continuous f := f.isBiLipschitzC1.continuous
theorem BiLipschitzC1.continuous_deriv (f : BiLipschitzC1) : Continuous (deriv f) :=
  f.isBiLipschitzC1.continuous_deriv
theorem BiLipschitzC1.strictMono (f : BiLipschitzC1) : StrictMono f :=
  f.isBiLipschitzC1.isBiLipschitzHomeo.strictMono
theorem BiLipschitzC1.surjective (f : BiLipschitzC1) : Function.Surjective f :=
  f.isBiLipschitzC1.isBiLipschitzHomeo.surjective
theorem BiLipschitzC1.injective (f : BiLipschitzC1) : Function.Injective f :=
  f.isBiLipschitzC1.isBiLipschitzHomeo.injective
theorem BiLipschitzC1.deriv_pos (f : BiLipschitzC1) (x : ℝ) : 0 < deriv f x :=
  f.isBiLipschitzC1.deriv_pos x
theorem BiLipschitzC1.exists_deriv_bounds (f : BiLipschitzC1) :
    ∃ b B : ℝ, 0 < b ∧ ∀ x : ℝ, b ≤ deriv f x ∧ deriv f x ≤ B := f.isBiLipschitzC1.2

/-- Convergence `fn → f` in `BL₊(ℝ)` (`TendstoBLPlus`): `fn n → f` and `deriv (fn n) → deriv f`
uniformly on compact subsets of `ℝ`, with uniform derivative bounds `0 < b ≤ (fn n)' ≤ B`. -/
def TendstoBLPlus (fn : ℕ → BiLipschitzC1) (f : BiLipschitzC1) : Prop :=
  (∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn (fun n x ↦ fn n x) f atTop K) ∧
    (∀ K : Set ℝ, IsCompact K →
      TendstoUniformlyOn (fun n x ↦ deriv (fn n) x) (deriv f) atTop K) ∧
    (∃ b B : ℝ, 0 < b ∧ ∀ (n : ℕ) (x : ℝ), b ≤ deriv (fn n) x ∧ deriv (fn n) x ≤ B)

lemma tendstoBLPlus_def (fn : ℕ → BiLipschitzC1) (f : BiLipschitzC1) :
    TendstoBLPlus fn f =
      ((∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn (fun n x ↦ fn n x) f atTop K) ∧
        (∀ K : Set ℝ, IsCompact K →
          TendstoUniformlyOn (fun n x ↦ deriv (fn n) x) (deriv f) atTop K) ∧
        (∃ b B : ℝ, 0 < b ∧ ∀ (n : ℕ) (x : ℝ), b ≤ deriv (fn n) x ∧ deriv (fn n) x ≤ B)) := rfl

@[simp, grind =]
lemma tendstoBLPlus_iff {fn : ℕ → BiLipschitzC1} {f : BiLipschitzC1} :
    TendstoBLPlus fn f ↔
      (∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn (fun n x ↦ fn n x) f atTop K) ∧
        (∀ K : Set ℝ, IsCompact K →
          TendstoUniformlyOn (fun n x ↦ deriv (fn n) x) (deriv f) atTop K) ∧
        (∃ b B : ℝ, 0 < b ∧ ∀ (n : ℕ) (x : ℝ), b ≤ deriv (fn n) x ∧ deriv (fn n) x ≤ B) :=
  Iff.rfl

end RealHomeos

/-! ### 2. Upper Half-Plane Classes (`extendUHP`, `IsQuasiconformalUHP`, `QCHomeoUHP`) -/

section UpperHalfPlaneClasses

/-- Point `(x + i y : ℂ)` in `ℍ` for `x : ℝ` and `y > 0`. -/
def uhpPt (x y : ℝ) (hy : 0 < y) : ℍ :=
  ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩

@[simp, norm_cast]
lemma coe_uhpPt (x y : ℝ) (hy : 0 < y) : (uhpPt x y hy : ℂ) = (x : ℂ) + (y : ℂ) * Complex.I := rfl
@[simp] lemma uhpPt_re (x y : ℝ) (hy : 0 < y) : (uhpPt x y hy).re = x := by
  simp [uhpPt, UpperHalfPlane.re]
@[simp] lemma uhpPt_im (x y : ℝ) (hy : 0 < y) : (uhpPt x y hy).im = y := by
  simp [uhpPt, UpperHalfPlane.im]

/-- Canonical homeomorphism `ℍ ≃ₜ UpperHalfPlane.upperHalfPlaneSet`. -/
noncomputable def uhpSetEquiv : ℍ ≃ₜ UpperHalfPlane.upperHalfPlaneSet :=
  UpperHalfPlane.isOpenEmbedding_coe.toHomeomorph.trans (.setCongr UpperHalfPlane.range_coe)

@[simp] lemma uhpSetEquiv_apply_coe (z : ℍ) : (uhpSetEquiv z : ℂ) = (z : ℂ) := rfl
@[simp] lemma uhpSetEquiv_symm_apply (z : UpperHalfPlane.upperHalfPlaneSet) :
    uhpSetEquiv.symm z = ⟨z.1, z.2⟩ :=
  UpperHalfPlane.coe_injective (congrArg Subtype.val (uhpSetEquiv.apply_symm_apply z))

/-- Extension of a map `F : ℍ → ℍ` to `ℂ`, agreeing with `F` on `upperHalfPlaneSet` and taking
value `0` elsewhere. -/
noncomputable def extendUHP (F : ℍ → ℍ) (z : ℂ) : ℂ :=
  if hz : 0 < z.im then (F ⟨z, hz⟩ : ℂ) else 0

lemma extendUHP_def (F : ℍ → ℍ) :
    extendUHP F = fun z ↦ if hz : 0 < z.im then (F ⟨z, hz⟩ : ℂ) else 0 := rfl

@[simp, grind =]
lemma extendUHP_apply_of_pos (F : ℍ → ℍ) {z : ℂ} (hz : 0 < z.im) :
    extendUHP F z = (F ⟨z, hz⟩ : ℂ) := by
  dsimp only [extendUHP]
  split_ifs
  rfl

@[simp, grind =]
lemma extendUHP_coe (F : ℍ → ℍ) (z : ℍ) : extendUHP F (z : ℂ) = (F z : ℂ) :=
  extendUHP_apply_of_pos F z.im_pos

@[simp]
lemma extendUHP_apply_of_nonpos (F : ℍ → ℍ) {z : ℂ} (hz : z.im ≤ 0) : extendUHP F z = 0 := by
  dsimp only [extendUHP]
  split_ifs
  · linarith
  · rfl

/-- A homeomorphism `F : ℍ ≃ₜ ℍ` is *quasiconformal* (`F ∈ QC(ℍ)`) if its extension `extendUHP F`
is an analytic `K`-quasiconformal homeomorphism of `upperHalfPlaneSet` onto itself for some
`K ≥ 1`. -/
def IsQuasiconformalUHP (F : ℍ ≃ₜ ℍ) : Prop :=
  ∃ K : ℝ, Complex.IsQuasiconformalHomeomorphOn K (extendUHP F)
    UpperHalfPlane.upperHalfPlaneSet UpperHalfPlane.upperHalfPlaneSet

lemma isQuasiconformalUHP_def (F : ℍ ≃ₜ ℍ) :
    IsQuasiconformalUHP F = (∃ K : ℝ, Complex.IsQuasiconformalHomeomorphOn K (extendUHP F)
      UpperHalfPlane.upperHalfPlaneSet UpperHalfPlane.upperHalfPlaneSet) := rfl

@[simp, grind =]
lemma isQuasiconformalUHP_iff {F : ℍ ≃ₜ ℍ} :
    IsQuasiconformalUHP F ↔ ∃ K : ℝ, Complex.IsQuasiconformalHomeomorphOn K (extendUHP F)
      UpperHalfPlane.upperHalfPlaneSet UpperHalfPlane.upperHalfPlaneSet := Iff.rfl

/-- The collection `QC(ℍ)` of quasiconformal automorphisms of `ℍ`. -/
abbrev QCHomeoUHP := { F : ℍ ≃ₜ ℍ // IsQuasiconformalUHP F }

end UpperHalfPlaneClasses

/-! ### 3. Admissible Extensions (Definition 1) -/

section AdmissibleExtensions

/-- Definition 1: an extension operator `E : BL₊(ℝ) → Hom(ℍ)` is an *admissible extension*
(`E ∈ 𝒜`) if:
- (P1) `E f (x + i y) → f x` as `y → 0⁺`, uniformly on compact subsets `K ⊆ ℝ`;
- (P2) `E (a * id + b) z = a * z + b` for all `a > 0`, `b ∈ ℝ`, `z ∈ ℍ`;
- (P3) `E (f ∘ g) = E f ∘ E g` for all `f, g ∈ BL₊(ℝ)`;
- (P4) `fn →BL+ f` implies `E (fn n) z → E f z` for all `z ∈ ℍ`. -/
def IsAdmissibleExtension (E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)) : Prop :=
  (∀ (f : BiLipschitzC1) (K : Set ℝ), IsCompact K →
    ∀ ε > 0, ∃ δ > 0, ∀ y (hy : y ∈ Set.Ioo 0 δ), ∀ x ∈ K,
      ‖((E f (uhpPt x y hy.1) : ℍ) : ℂ) - (f x : ℂ)‖ < ε) ∧
  (∀ (a b : ℝ) (ha : 0 < a) (z : ℍ),
    (E (BiLipschitzC1.affine a b ha) z : ℂ) = (a : ℂ) * (z : ℂ) + (b : ℂ)) ∧
  (∀ f g : BiLipschitzC1, ∀ z : ℍ, E (f * g) z = E f (E g z)) ∧
  (∀ (fn : ℕ → BiLipschitzC1) (f : BiLipschitzC1), TendstoBLPlus fn f →
    ∀ z : ℍ, Tendsto (fun n ↦ E (fn n) z) atTop (𝓝 (E f z)))

lemma isAdmissibleExtension_def (E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)) :
    IsAdmissibleExtension E =
      ((∀ (f : BiLipschitzC1) (K : Set ℝ), IsCompact K →
        ∀ ε > 0, ∃ δ > 0, ∀ y (hy : y ∈ Set.Ioo 0 δ), ∀ x ∈ K,
          ‖((E f (uhpPt x y hy.1) : ℍ) : ℂ) - (f x : ℂ)‖ < ε) ∧
      (∀ (a b : ℝ) (ha : 0 < a) (z : ℍ),
        (E (BiLipschitzC1.affine a b ha) z : ℂ) = (a : ℂ) * (z : ℂ) + (b : ℂ)) ∧
      (∀ f g : BiLipschitzC1, ∀ z : ℍ, E (f * g) z = E f (E g z)) ∧
      (∀ (fn : ℕ → BiLipschitzC1) (f : BiLipschitzC1), TendstoBLPlus fn f →
        ∀ z : ℍ, Tendsto (fun n ↦ E (fn n) z) atTop (𝓝 (E f z)))) := rfl

@[simp, grind =]
lemma isAdmissibleExtension_iff {E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)} :
    IsAdmissibleExtension E ↔
      (∀ (f : BiLipschitzC1) (K : Set ℝ), IsCompact K →
        ∀ ε > 0, ∃ δ > 0, ∀ y (hy : y ∈ Set.Ioo 0 δ), ∀ x ∈ K,
          ‖((E f (uhpPt x y hy.1) : ℍ) : ℂ) - (f x : ℂ)‖ < ε) ∧
      (∀ (a b : ℝ) (ha : 0 < a) (z : ℍ),
        (E (BiLipschitzC1.affine a b ha) z : ℂ) = (a : ℂ) * (z : ℂ) + (b : ℂ)) ∧
      (∀ f g : BiLipschitzC1, ∀ z : ℍ, E (f * g) z = E f (E g z)) ∧
      (∀ (fn : ℕ → BiLipschitzC1) (f : BiLipschitzC1), TendstoBLPlus fn f →
        ∀ z : ℍ, Tendsto (fun n ↦ E (fn n) z) atTop (𝓝 (E f z))) := Iff.rfl

end AdmissibleExtensions

/-! ### 4. Affine Group `G = ℝ × ℝ₊` and its Action on `𝒜` -/

section AffineGroupAndAction

/-- Parameters `(a, α) ∈ ℝ × ℝ₊` of the affine group `G`. -/
@[ext]
structure AffineParam where
  /-- Horizontal translation / shear parameter `a ∈ ℝ`. -/
  shift : ℝ
  /-- Positive vertical scaling parameter `α > 0`. -/
  scale : ℝ
  /-- Positivity of the scaling parameter. -/
  scale_pos : 0 < scale

instance : One AffineParam := ⟨⟨0, 1, zero_lt_one⟩⟩
instance : Mul AffineParam :=
  ⟨fun g h ↦ ⟨g.shift + g.scale * h.shift, g.scale * h.scale, mul_pos g.scale_pos h.scale_pos⟩⟩
noncomputable instance : Inv AffineParam :=
  ⟨fun g ↦ ⟨-g.shift / g.scale, g.scale⁻¹, inv_pos.mpr g.scale_pos⟩⟩

@[simp] lemma AffineParam.one_shift : (1 : AffineParam).shift = 0 := rfl
@[simp] lemma AffineParam.one_scale : (1 : AffineParam).scale = 1 := rfl
@[simp] lemma AffineParam.mul_shift (g h : AffineParam) :
    (g * h).shift = g.shift + g.scale * h.shift := rfl
@[simp] lemma AffineParam.mul_scale (g h : AffineParam) : (g * h).scale = g.scale * h.scale := rfl
@[simp] lemma AffineParam.inv_shift (g : AffineParam) : g⁻¹.shift = -g.shift / g.scale := rfl
@[simp] lemma AffineParam.inv_scale (g : AffineParam) : g⁻¹.scale = g.scale⁻¹ := rfl

noncomputable instance : Group AffineParam where
  mul_assoc _ _ _ := AffineParam.ext (by simp; ring) (by simp; ring)
  one_mul _ := AffineParam.ext (by simp) (by simp)
  mul_one _ := AffineParam.ext (by simp) (by simp)
  inv_mul_cancel g := AffineParam.ext (by simp; field_simp [g.scale_pos.ne']; ring)
    (by simp [g.scale_pos.ne'])

private lemma ofReal_add_I_re (x y : ℝ) : ((x : ℂ) + Complex.I * (y : ℂ)).re = x := by simp
private lemma ofReal_add_I_im (x y : ℝ) : ((x : ℂ) + Complex.I * (y : ℂ)).im = y := by simp
private lemma ofReal_add_mul_I_re (x y : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
private lemma ofReal_add_mul_I_im (x y : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp

/-- Shear-scale homeomorphism `S_a^α : ℍ ≃ₜ ℍ` sending `x + i y ↦ x + a y + i α y`. -/
noncomputable def shearScale (a α : ℝ) (hα : 0 < α) : ℍ ≃ₜ ℍ where
  toFun z := ⟨((z.re + a * z.im : ℝ) : ℂ) + ((α * z.im : ℝ) : ℂ) * Complex.I,
    by simpa using mul_pos hα z.im_pos⟩
  invFun w := ⟨((w.re + (-a / α) * w.im : ℝ) : ℂ) + ((α⁻¹ * w.im : ℝ) : ℂ) * Complex.I,
    by simpa using mul_pos (inv_pos.mpr hα) w.im_pos⟩
  left_inv z := UpperHalfPlane.ext_re_im
    (by simp only [UpperHalfPlane.mk_re, UpperHalfPlane.mk_im, ofReal_add_mul_I_re,
      ofReal_add_mul_I_im]; field_simp [hα.ne']; ring)
    (by simp only [UpperHalfPlane.mk_im, ofReal_add_mul_I_im]; field_simp [hα.ne'])
  right_inv w := UpperHalfPlane.ext_re_im
    (by simp only [UpperHalfPlane.mk_re, UpperHalfPlane.mk_im, ofReal_add_mul_I_re,
      ofReal_add_mul_I_im]; field_simp [hα.ne']; ring)
    (by simp only [UpperHalfPlane.mk_im, ofReal_add_mul_I_im]; field_simp [hα.ne'])
  continuous_toFun := Continuous.upperHalfPlaneMk
    ((Complex.continuous_ofReal.comp (continuous_re.add (continuous_const.mul
      continuous_im))).add ((Complex.continuous_ofReal.comp (continuous_const.mul
        continuous_im)).mul continuous_const)) _
  continuous_invFun := Continuous.upperHalfPlaneMk
    ((Complex.continuous_ofReal.comp (continuous_re.add (continuous_const.mul
      continuous_im))).add ((Complex.continuous_ofReal.comp (continuous_const.mul
        continuous_im)).mul continuous_const)) _

@[simp] lemma coe_shearScale (a α : ℝ) (hα : 0 < α) (z : ℍ) :
    (shearScale a α hα z : ℂ) = ((z.re + a * z.im : ℝ) : ℂ) + ((α * z.im : ℝ) : ℂ) * Complex.I :=
  rfl
@[simp] lemma coe_shearScale_symm (a α : ℝ) (hα : 0 < α) (w : ℍ) :
    ((shearScale a α hα).symm w : ℂ) =
      ((w.re + (-a / α) * w.im : ℝ) : ℂ) + ((α⁻¹ * w.im : ℝ) : ℂ) * Complex.I := rfl
@[simp] lemma shearScale_re (a α : ℝ) (hα : 0 < α) (z : ℍ) :
    (shearScale a α hα z).re = z.re + a * z.im := by
  rw [← UpperHalfPlane.coe_re, coe_shearScale]; simp
@[simp] lemma shearScale_im (a α : ℝ) (hα : 0 < α) (z : ℍ) :
    (shearScale a α hα z).im = α * z.im := by
  rw [← UpperHalfPlane.coe_im, coe_shearScale]; simp
@[simp] lemma shearScale_symm_re (a α : ℝ) (hα : 0 < α) (w : ℍ) :
    ((shearScale a α hα).symm w).re = w.re + (-a / α) * w.im := by
  rw [← UpperHalfPlane.coe_re, coe_shearScale_symm]; simp
@[simp] lemma shearScale_symm_im (a α : ℝ) (hα : 0 < α) (w : ℍ) :
    ((shearScale a α hα).symm w).im = α⁻¹ * w.im := by
  rw [← UpperHalfPlane.coe_im, coe_shearScale_symm]; simp

lemma shearScale_symm_eq (a α : ℝ) (hα : 0 < α) :
    (shearScale a α hα).symm = shearScale (-a / α) α⁻¹ (inv_pos.mpr hα) := by
  ext z; apply Complex.ext <;> simp

lemma shearScale_zero_one : shearScale 0 1 zero_lt_one = Homeomorph.refl ℍ := by
  ext z; apply Complex.ext <;> simp

lemma shearScale_trans_shearScale (a α : ℝ) (hα : 0 < α) (b β : ℝ) (hβ : 0 < β) :
    (shearScale a α hα).trans (shearScale b β hβ) =
      shearScale (a + α * b) (α * β) (mul_pos hα hβ) := by
  ext z; apply Complex.ext <;> simp <;> ring

/-- The group `Aff(ℍ)` of positive real-affine automorphisms `z ↦ a + α z` (`α > 0`) of `ℍ`. -/
abbrev AffineUHP :=
  { F : ℍ ≃ₜ ℍ // ∃ a α : ℝ, 0 < α ∧ ∀ z : ℍ, (F z : ℂ) = (a : ℂ) + (α : ℂ) * (z : ℂ) }

noncomputable instance : Group AffineUHP where
  one := ⟨Homeomorph.refl ℍ, 0, 1, zero_lt_one, fun z ↦ by simp⟩
  mul F H := ⟨H.1.trans F.1, by
    obtain ⟨a, α, hα, hF⟩ := F.2; obtain ⟨b, β, hβ, hH⟩ := H.2
    refine ⟨a + α * b, α * β, mul_pos hα hβ, fun z ↦ ?_⟩
    simp only [Homeomorph.trans_apply, hF, hH]; push_cast; ring⟩
  inv F := ⟨F.1.symm, by
    obtain ⟨a, α, hα, hF⟩ := F.2
    refine ⟨-a / α, α⁻¹, inv_pos.mpr hα, fun w ↦ ?_⟩
    have h1 := hF (F.1.symm w)
    rw [F.1.apply_symm_apply] at h1
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    have h2 : (F.1.symm w : ℂ) = ((w : ℂ) - (a : ℂ)) / (α : ℂ) := by
      rw [eq_div_iff hαc, mul_comm, h1]; ring
    rw [h2]; push_cast; field_simp [hαc]; ring⟩
  mul_assoc _ _ _ := Subtype.ext (Homeomorph.ext fun _ ↦ rfl)
  one_mul _ := Subtype.ext (Homeomorph.ext fun _ ↦ rfl)
  mul_one _ := Subtype.ext (Homeomorph.ext fun _ ↦ rfl)
  inv_mul_cancel F := Subtype.ext (Homeomorph.ext fun z ↦ F.1.symm_apply_apply z)

@[simp] lemma AffineUHP.mul_apply (F H : AffineUHP) (z : ℍ) : (F * H).1 z = F.1 (H.1 z) := rfl
@[simp] lemma AffineUHP.one_apply (z : ℍ) : (1 : AffineUHP).1 z = z := rfl
@[simp] lemma AffineUHP.inv_apply (F : AffineUHP) (z : ℍ) : (F⁻¹).1 z = F.1.symm z := rfl

/-- Positive real-affine homeomorphism `z ↦ g.shift + g.scale * z` as an element of `Aff(ℍ)`. -/
noncomputable def affineParamToAffineUHP (g : AffineParam) : AffineUHP :=
  ⟨{
    toFun := fun z ↦ ⟨(g.shift : ℂ) + (g.scale : ℂ) * (z : ℂ),
      by simpa using mul_pos g.scale_pos z.im_pos⟩
    invFun := fun w ↦ ⟨(-g.shift / g.scale : ℂ) + (g.scale⁻¹ : ℂ) * (w : ℂ),
      by simpa using mul_pos (inv_pos.mpr g.scale_pos) w.im_pos⟩
    left_inv := fun z ↦ UpperHalfPlane.ext (by
      have hsc : (g.scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr g.scale_pos.ne'
      push_cast; field_simp [hsc]; ring)
    right_inv := fun w ↦ UpperHalfPlane.ext (by
      have hsc : (g.scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr g.scale_pos.ne'
      push_cast; field_simp [hsc]; ring)
    continuous_toFun := Continuous.upperHalfPlaneMk
      (continuous_const.add (continuous_const.mul UpperHalfPlane.continuous_coe)) _
    continuous_invFun := Continuous.upperHalfPlaneMk
      (continuous_const.add (continuous_const.mul UpperHalfPlane.continuous_coe)) _ },
    g.shift, g.scale, g.scale_pos, fun _ ↦ rfl⟩

@[simp] lemma affineParamToAffineUHP_apply_coe (g : AffineParam) (z : ℍ) :
    ((affineParamToAffineUHP g).1 z : ℂ) = (g.shift : ℂ) + (g.scale : ℂ) * (z : ℂ) := rfl

/-- Group isomorphism `G = ℝ × ℝ₊ ≃* Aff(ℍ)` sending `(a, α)` to `z ↦ a + α z`. -/
noncomputable def affineParamEquivAffineUHP : AffineParam ≃* AffineUHP where
  toFun := affineParamToAffineUHP
  invFun F := ⟨Classical.choose F.2, Classical.choose (Classical.choose_spec F.2),
    (Classical.choose_spec (Classical.choose_spec F.2)).1⟩
  left_inv g := by
    have hI := (Classical.choose_spec (Classical.choose_spec (affineParamToAffineUHP g).2)).2
      UpperHalfPlane.I
    rw [affineParamToAffineUHP_apply_coe, UpperHalfPlane.coe_I] at hI
    have hreI := congrArg Complex.re hI
    have himI := congrArg Complex.im hI
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one,
      zero_add] at hreI himI
    exact AffineParam.ext hreI.symm himI.symm
  right_inv F := Subtype.ext (Homeomorph.ext fun z ↦ UpperHalfPlane.ext
    ((Classical.choose_spec (Classical.choose_spec F.2)).2 z).symm)
  map_mul' g h := by
    refine Subtype.ext (Homeomorph.ext fun z ↦ UpperHalfPlane.ext ?_)
    simp only [AffineUHP.mul_apply, affineParamToAffineUHP_apply_coe, AffineParam.mul_shift,
      AffineParam.mul_scale]
    push_cast; ring

@[simp] lemma affineParamEquivAffineUHP_apply_coe (g : AffineParam) (z : ℍ) :
    ((affineParamEquivAffineUHP g).1 z : ℂ) = (g.shift : ℂ) + (g.scale : ℂ) * (z : ℂ) := rfl

/-- Group action of `G = ℝ × ℝ₊` on extension maps `E : BL₊(ℝ) → Hom(ℍ)`:
`((a, α) • E) f = S_{-a/α}^{1/α} ∘ E f ∘ S_a^α`. -/
noncomputable def actExtension (g : AffineParam) (E : BiLipschitzC1 → (ℍ ≃ₜ ℍ))
    (f : BiLipschitzC1) : ℍ ≃ₜ ℍ :=
  (shearScale g.shift g.scale g.scale_pos).trans
    ((E f).trans (shearScale g.shift g.scale g.scale_pos).symm)

lemma actExtension_def (g : AffineParam) (E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)) (f : BiLipschitzC1) :
    actExtension g E f = (shearScale g.shift g.scale g.scale_pos).trans
      ((E f).trans (shearScale g.shift g.scale g.scale_pos).symm) := rfl

@[simp, grind =]
lemma actExtension_apply (g : AffineParam) (E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)) (f : BiLipschitzC1)
    (z : ℍ) :
    actExtension g E f z =
      (shearScale g.shift g.scale g.scale_pos).symm
        (E f (shearScale g.shift g.scale g.scale_pos z)) := rfl

end AffineGroupAndAction

/-! ### 5. The Norton–Sullivan Family `ℰ_{a, α}` and `ℰ_{NS}` (Definition 2, Eqs. (3)–(5)) -/

section NortonSullivanFamily

/-- Raw Norton–Sullivan extension formula on `ℂ`:
`ℰ_{NS}(f)(x + i y) = (f(x + y) + f(x - y)) / 2 + i (f(x + y) - f(x - y)) / 2`. -/
noncomputable def nortonSullivanRaw (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  ((f (z.re + z.im) + f (z.re - z.im)) / 2 : ℂ) +
    Complex.I * ((f (z.re + z.im) - f (z.re - z.im)) / 2 : ℂ)

lemma nortonSullivanRaw_def (f : ℝ → ℝ) :
    nortonSullivanRaw f = fun z ↦
      ((f (z.re + z.im) + f (z.re - z.im)) / 2 : ℂ) +
        Complex.I * ((f (z.re + z.im) - f (z.re - z.im)) / 2 : ℂ) := rfl

@[grind =]
lemma nortonSullivanRaw_apply (f : ℝ → ℝ) (z : ℂ) :
    nortonSullivanRaw f z =
      ((f (z.re + z.im) + f (z.re - z.im)) / 2 : ℂ) +
        Complex.I * ((f (z.re + z.im) - f (z.re - z.im)) / 2 : ℂ) := rfl

@[simp] lemma nortonSullivanRaw_re (f : ℝ → ℝ) (z : ℂ) :
    (nortonSullivanRaw f z).re = (f (z.re + z.im) + f (z.re - z.im)) / 2 := by
  simp [nortonSullivanRaw_apply]

@[simp] lemma nortonSullivanRaw_im (f : ℝ → ℝ) (z : ℂ) :
    (nortonSullivanRaw f z).im = (f (z.re + z.im) - f (z.re - z.im)) / 2 := by
  simp [nortonSullivanRaw_apply]

private lemma nortonSullivanRaw_re_add_im (f : ℝ → ℝ) (z : ℂ) :
    (nortonSullivanRaw f z).re + (nortonSullivanRaw f z).im = f (z.re + z.im) := by
  simp; ring

private lemma nortonSullivanRaw_re_sub_im (f : ℝ → ℝ) (z : ℂ) :
    (nortonSullivanRaw f z).re - (nortonSullivanRaw f z).im = f (z.re - z.im) := by
  simp; ring

/-- The Norton–Sullivan extension `ℰ_{NS}(f) : ℍ ≃ₜ ℍ` for `f ∈ BLip(ℝ)`. -/
noncomputable def nortonSullivanExt (f : BiLipschitzHomeo) : ℍ ≃ₜ ℍ where
  toFun z := ⟨nortonSullivanRaw f (z : ℂ), by
    rw [nortonSullivanRaw_im, UpperHalfPlane.coe_im]
    exact div_pos (sub_pos.mpr (f.strictMono (by linarith [z.im_pos]))) zero_lt_two⟩
  invFun w := ⟨nortonSullivanRaw (⇑(f⁻¹)) (w : ℂ), by
    rw [nortonSullivanRaw_im, UpperHalfPlane.coe_im]
    exact div_pos (sub_pos.mpr (f⁻¹.strictMono (by linarith [w.im_pos]))) zero_lt_two⟩
  left_inv z := UpperHalfPlane.ext (Complex.ext
    (by rw [UpperHalfPlane.coe_mk, nortonSullivanRaw_re, nortonSullivanRaw_re_add_im,
      nortonSullivanRaw_re_sub_im, BiLipschitzHomeo.inv_apply_apply,
      BiLipschitzHomeo.inv_apply_apply]; ring)
    (by rw [UpperHalfPlane.coe_mk, nortonSullivanRaw_im, nortonSullivanRaw_re_add_im,
      nortonSullivanRaw_re_sub_im, BiLipschitzHomeo.inv_apply_apply,
      BiLipschitzHomeo.inv_apply_apply]; ring))
  right_inv w := UpperHalfPlane.ext (Complex.ext
    (by rw [UpperHalfPlane.coe_mk, nortonSullivanRaw_re, nortonSullivanRaw_re_add_im,
      nortonSullivanRaw_re_sub_im, BiLipschitzHomeo.apply_inv_apply,
      BiLipschitzHomeo.apply_inv_apply]; ring)
    (by rw [UpperHalfPlane.coe_mk, nortonSullivanRaw_im, nortonSullivanRaw_re_add_im,
      nortonSullivanRaw_re_sub_im, BiLipschitzHomeo.apply_inv_apply,
      BiLipschitzHomeo.apply_inv_apply]; ring))
  continuous_toFun := by
    have := f.continuous; refine Continuous.upperHalfPlaneMk ?_ _
    unfold nortonSullivanRaw; fun_prop
  continuous_invFun := by
    have := f⁻¹.continuous; refine Continuous.upperHalfPlaneMk ?_ _
    unfold nortonSullivanRaw; fun_prop

lemma nortonSullivanExt_def (f : BiLipschitzHomeo) (z : ℍ) :
    (nortonSullivanExt f z : ℂ) = nortonSullivanRaw f (z : ℂ) := rfl
@[simp, grind =] lemma coe_nortonSullivanExt (f : BiLipschitzHomeo) (z : ℍ) :
    (nortonSullivanExt f z : ℂ) = nortonSullivanRaw f (z : ℂ) := rfl
@[simp] lemma nortonSullivanExt_re (f : BiLipschitzHomeo) (z : ℍ) :
    (nortonSullivanExt f z).re = (f (z.re + z.im) + f (z.re - z.im)) / 2 := by
  rw [← UpperHalfPlane.coe_re, coe_nortonSullivanExt, nortonSullivanRaw_re]; rfl
@[simp] lemma nortonSullivanExt_im (f : BiLipschitzHomeo) (z : ℍ) :
    (nortonSullivanExt f z).im = (f (z.re + z.im) - f (z.re - z.im)) / 2 := by
  rw [← UpperHalfPlane.coe_im, coe_nortonSullivanExt, nortonSullivanRaw_im]; rfl
@[simp] lemma nortonSullivanExt_symm_apply (f : BiLipschitzHomeo) (w : ℍ) :
    (nortonSullivanExt f).symm w = nortonSullivanExt f⁻¹ w :=
  UpperHalfPlane.coe_injective rfl

/-- Base extension `ℰ_{0, 1}(f)(x + i y) = f(x) + i (f(x) - f(x - y))` on `BL₊(ℝ)`. -/
noncomputable def nortonSullivanBase (f : BiLipschitzC1) : ℍ ≃ₜ ℍ where
  toFun z := ⟨((f z.re : ℝ) : ℂ) + Complex.I * ((f z.re - f (z.re - z.im) : ℝ) : ℂ),
    by simpa using sub_pos.mpr (f.strictMono (by linarith [z.im_pos]))⟩
  invFun w := ⟨((f⁻¹ w.re : ℝ) : ℂ) + Complex.I * ((f⁻¹ w.re - f⁻¹ (w.re - w.im) : ℝ) : ℂ),
    by simpa using sub_pos.mpr (f⁻¹.strictMono (by linarith [w.im_pos]))⟩
  left_inv z := UpperHalfPlane.ext_re_im
    (by rw [UpperHalfPlane.mk_re, ofReal_add_I_re, UpperHalfPlane.mk_re, ofReal_add_I_re,
      f.inv_apply_apply])
    (by rw [UpperHalfPlane.mk_im, ofReal_add_I_im, UpperHalfPlane.mk_re, ofReal_add_I_re,
      UpperHalfPlane.mk_im, ofReal_add_I_im, sub_sub_cancel, f.inv_apply_apply, f.inv_apply_apply]
        ring)
  right_inv w := UpperHalfPlane.ext_re_im
    (by rw [UpperHalfPlane.mk_re, ofReal_add_I_re, UpperHalfPlane.mk_re, ofReal_add_I_re,
      f.apply_inv_apply])
    (by rw [UpperHalfPlane.mk_im, ofReal_add_I_im, UpperHalfPlane.mk_re, ofReal_add_I_re,
      UpperHalfPlane.mk_im, ofReal_add_I_im, sub_sub_cancel, f.apply_inv_apply, f.apply_inv_apply]
        ring)
  continuous_toFun := by
    have := f.continuous; refine Continuous.upperHalfPlaneMk ?_ _; fun_prop
  continuous_invFun := by
    have := f⁻¹.continuous; refine Continuous.upperHalfPlaneMk ?_ _; fun_prop

@[simp] lemma coe_nortonSullivanBase (f : BiLipschitzC1) (z : ℍ) :
    (nortonSullivanBase f z : ℂ) =
      (f z.re : ℂ) + Complex.I * ((f z.re - f (z.re - z.im) : ℝ) : ℂ) := rfl
@[simp] lemma nortonSullivanBase_re (f : BiLipschitzC1) (z : ℍ) :
    (nortonSullivanBase f z).re = f z.re := by
  rw [← UpperHalfPlane.coe_re, coe_nortonSullivanBase]; simp
@[simp] lemma nortonSullivanBase_im (f : BiLipschitzC1) (z : ℍ) :
    (nortonSullivanBase f z).im = f z.re - f (z.re - z.im) := by
  rw [← UpperHalfPlane.coe_im, coe_nortonSullivanBase]; simp

/-- Limiting `α = 0` extension
`ℰ_{a, 0}(f)(x + i y) = f(x + a y) - a y f'(x + a y) + i y f'(x + a y)`
with explicit continuous inverse `s = f⁻¹(u + a v)`, `y = v / f'(s)`, `x = s - a y`. -/
noncomputable def nortonSullivanZero (a : ℝ) (f : BiLipschitzC1) : ℍ ≃ₜ ℍ where
  toFun z := ⟨((f (z.re + a * z.im) - a * z.im * deriv f (z.re + a * z.im) : ℝ) : ℂ) +
      Complex.I * ((z.im * deriv f (z.re + a * z.im) : ℝ) : ℂ),
    by simpa using mul_pos z.im_pos (f.deriv_pos _)⟩
  invFun w := ⟨((f⁻¹ (w.re + a * w.im) -
        a * (w.im / deriv f (f⁻¹ (w.re + a * w.im))) : ℝ) : ℂ) +
      Complex.I * ((w.im / deriv f (f⁻¹ (w.re + a * w.im)) : ℝ) : ℂ),
    by simpa using div_pos w.im_pos (f.deriv_pos _)⟩
  left_inv z := by
    have hs : (f (z.re + a * z.im) - a * z.im * deriv f (z.re + a * z.im)) +
        a * (z.im * deriv f (z.re + a * z.im)) = f (z.re + a * z.im) := by ring
    have hd : deriv f (z.re + a * z.im) ≠ 0 := (f.deriv_pos _).ne'
    apply UpperHalfPlane.ext_re_im
    · simp only [UpperHalfPlane.mk_re, UpperHalfPlane.mk_im, ofReal_add_I_re, ofReal_add_I_im]
      rw [hs, f.inv_apply_apply]; field_simp [hd]; ring
    · simp only [UpperHalfPlane.mk_re, UpperHalfPlane.mk_im, ofReal_add_I_re, ofReal_add_I_im]
      rw [hs, f.inv_apply_apply, mul_div_cancel_right₀ _ hd]
  right_inv w := by
    set s := f⁻¹ (w.re + a * w.im); set y := w.im / deriv f s
    have hd : deriv f s ≠ 0 := (f.deriv_pos s).ne'
    have hxy : s - a * y + a * y = s := sub_add_cancel s (a * y)
    apply UpperHalfPlane.ext_re_im
    · simp only [UpperHalfPlane.mk_re, UpperHalfPlane.mk_im, ofReal_add_I_re, ofReal_add_I_im]
      change f (s - a * y + a * y) - a * y * deriv f (s - a * y + a * y) = w.re
      rw [hxy, f.apply_inv_apply]; dsimp [y]; field_simp [hd]; ring
    · simp only [UpperHalfPlane.mk_re, UpperHalfPlane.mk_im, ofReal_add_I_re, ofReal_add_I_im]
      change y * deriv f (s - a * y + a * y) = w.im
      rw [hxy]; dsimp [y]; field_simp [hd]
  continuous_toFun := by
    have := f.continuous; have := f.continuous_deriv
    refine Continuous.upperHalfPlaneMk ?_ _; fun_prop
  continuous_invFun := by
    have := f⁻¹.continuous; have := f.continuous_deriv
    have hd : ∀ w : ℍ, deriv f (f⁻¹ (w.re + a * w.im)) ≠ 0 := fun w ↦ (f.deriv_pos _).ne'
    refine Continuous.upperHalfPlaneMk ?_ _; fun_prop (disch := exact hd)

@[simp] lemma coe_nortonSullivanZero (a : ℝ) (f : BiLipschitzC1) (z : ℍ) :
    (nortonSullivanZero a f z : ℂ) =
      ((f (z.re + a * z.im) - a * z.im * deriv f (z.re + a * z.im) : ℝ) : ℂ) +
        Complex.I * ((z.im * deriv f (z.re + a * z.im) : ℝ) : ℂ) := rfl
@[simp] lemma nortonSullivanZero_re (a : ℝ) (f : BiLipschitzC1) (z : ℍ) :
    (nortonSullivanZero a f z).re = f (z.re + a * z.im) - a * z.im * deriv f (z.re + a * z.im) := by
  rw [← UpperHalfPlane.coe_re, coe_nortonSullivanZero]; simp
@[simp] lemma nortonSullivanZero_im (a : ℝ) (f : BiLipschitzC1) (z : ℍ) :
    (nortonSullivanZero a f z).im = z.im * deriv f (z.re + a * z.im) := by
  rw [← UpperHalfPlane.coe_im, coe_nortonSullivanZero]; simp

/-- Definition 2: two-parameter family of Norton–Sullivan extensions `ℰ_{a, α} : BL₊(ℝ) → Hom(ℍ)`
for `a ∈ ℝ` and `α ≥ 0`. -/
noncomputable def nortonSullivanMap (a α : ℝ) (_ : 0 ≤ α) (f : BiLipschitzC1) : ℍ ≃ₜ ℍ :=
  if hpos : 0 < α then actExtension ⟨a, α, hpos⟩ nortonSullivanBase f
  else nortonSullivanZero a f

lemma nortonSullivanMap_def (a α : ℝ) (hα : 0 ≤ α) (f : BiLipschitzC1) :
    nortonSullivanMap a α hα f =
      if hpos : 0 < α then actExtension ⟨a, α, hpos⟩ nortonSullivanBase f
      else nortonSullivanZero a f := rfl

@[simp]
lemma nortonSullivanMap_re_of_pos (a : ℝ) {α : ℝ} (hα : 0 < α) (f : BiLipschitzC1) (z : ℍ) :
    (nortonSullivanMap a α hα.le f z).re =
      (1 - a / α) * f (z.re + a * z.im) + (a / α) * f (z.re - (α - a) * z.im) := by
  rw [nortonSullivanMap_def]
  split_ifs
  simp only [actExtension_apply, shearScale_symm_re, nortonSullivanBase_re, shearScale_re,
    nortonSullivanBase_im, shearScale_im]
  have hα0 : α ≠ 0 := hα.ne'
  rw [show z.re + a * z.im - α * z.im = z.re - (α - a) * z.im by ring]
  field_simp [hα0]; ring

@[simp]
lemma nortonSullivanMap_im_of_pos (a : ℝ) {α : ℝ} (hα : 0 < α) (f : BiLipschitzC1) (z : ℍ) :
    (nortonSullivanMap a α hα.le f z).im =
      α⁻¹ * (f (z.re + a * z.im) - f (z.re - (α - a) * z.im)) := by
  rw [nortonSullivanMap_def]
  split_ifs
  simp only [actExtension_apply, shearScale_symm_im, nortonSullivanBase_im, shearScale_re,
    shearScale_im]
  rw [show z.re + a * z.im - α * z.im = z.re - (α - a) * z.im by ring]

lemma nortonSullivanMap_apply_of_pos (a : ℝ) {α : ℝ} (hα : 0 < α) (f : BiLipschitzC1) (z : ℍ) :
    (nortonSullivanMap a α hα.le f z : ℂ) =
      (((1 - a / α) * f (z.re + a * z.im) + (a / α) * f (z.re - (α - a) * z.im) : ℝ) : ℂ) +
        Complex.I * ((α⁻¹ * (f (z.re + a * z.im) - f (z.re - (α - a) * z.im)) : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [nortonSullivanMap_re_of_pos a hα f z]
  · simp [nortonSullivanMap_im_of_pos a hα f z]

@[simp] lemma nortonSullivanMap_re_zero (a : ℝ) (f : BiLipschitzC1) (z : ℍ) :
    (nortonSullivanMap a 0 le_rfl f z).re =
      f (z.re + a * z.im) - a * z.im * deriv f (z.re + a * z.im) := by
  rw [nortonSullivanMap_def]; simp

@[simp] lemma nortonSullivanMap_im_zero (a : ℝ) (f : BiLipschitzC1) (z : ℍ) :
    (nortonSullivanMap a 0 le_rfl f z).im = z.im * deriv f (z.re + a * z.im) := by
  rw [nortonSullivanMap_def]; simp

lemma nortonSullivanMap_apply_zero (a : ℝ) (f : BiLipschitzC1) (z : ℍ) :
    (nortonSullivanMap a 0 le_rfl f z : ℂ) =
      ((f (z.re + a * z.im) - a * z.im * deriv f (z.re + a * z.im) : ℝ) : ℂ) +
        Complex.I * ((z.im * deriv f (z.re + a * z.im) : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [nortonSullivanMap_re_zero]
  · simp [nortonSullivanMap_im_zero]

@[simp] lemma nortonSullivanMap_zero_one (f : BiLipschitzC1) :
    nortonSullivanMap 0 1 zero_le_one f = nortonSullivanBase f := by
  ext z; apply Complex.ext
  · simp [nortonSullivanMap_re_of_pos 0 zero_lt_one f z]
  · simp [nortonSullivanMap_im_of_pos 0 zero_lt_one f z]

end NortonSullivanFamily

/-! ### 6. The Brazilian Dream Problem (Conjecture 1) -/

section Conjecture

/-- Conjecture 1 (The Brazilian Dream Problem): every admissible extension `E : BL₊(ℝ) → QC(ℍ)`
coincides with `nortonSullivanMap a α hα.le` for some `a ∈ ℝ` and `α > 0`. -/
def BrazilianDreamConjecture : Prop :=
  ∀ E : BiLipschitzC1 → QCHomeoUHP, IsAdmissibleExtension (fun f ↦ (E f).1) →
    ∃ (a α : ℝ) (hα : 0 < α), ∀ f z, (E f).1 z = nortonSullivanMap a α hα.le f z

lemma brazilianDreamConjecture_def : BrazilianDreamConjecture =
    (∀ E : BiLipschitzC1 → QCHomeoUHP, IsAdmissibleExtension (fun f ↦ (E f).1) →
      ∃ (a α : ℝ) (hα : 0 < α), ∀ f z, (E f).1 z = nortonSullivanMap a α hα.le f z) := rfl

@[simp, grind =] lemma brazilianDreamConjecture_iff : BrazilianDreamConjecture ↔
    ∀ E : BiLipschitzC1 → QCHomeoUHP, IsAdmissibleExtension (fun f ↦ (E f).1) →
      ∃ (a α : ℝ) (hα : 0 < α), ∀ f z, (E f).1 z = nortonSullivanMap a α hα.le f z := Iff.rfl

end Conjecture

end Papers.arxiv_2409_19805
