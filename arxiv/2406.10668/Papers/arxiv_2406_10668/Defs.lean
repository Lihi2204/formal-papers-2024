module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "On boundedness of
   Hausdorff-type operators on Sobolev spaces", arXiv:2406.10668v1,
   https://arxiv.org/abs/2406.10668v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.CompactOpen
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import PaperLib.Analysis.Sobolev.Duality.Basic

import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Core Definitions for Hausdorff-Type Operators on Sobolev Spaces

Defines the canonical carriers and operators for A. R. Mirotin's *On boundedness of Hausdorff-type
operators on Sobolev spaces* (`arXiv:2406.10668v1`):

- `Papers.arxiv_2406_10668.Euclid`: `n`-dimensional Euclidean space `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2406_10668.IsEuclideanDomain`: connectedness of an open subset `Ω ⊆ ℝⁿ`.
- `Papers.arxiv_2406_10668.toCompactOpenMap`: embedding `Iso(Ω) → C(Ω, Ω)` into the compact-open
  space of continuous self-maps of `Ω`.
- `Papers.arxiv_2406_10668.IsMeasurableIsoFamily`: Borel `μ`-measurability of a family
  `(A(u))_{u ∈ T} ⊆ Iso(Ω)` with respect to the compact-open topology on `C(Ω, Ω)`.
- `Papers.arxiv_2406_10668.hausdorffOp`: the Hausdorff-type operator
  `(H_{μ, Φ, A} f)(x) = ∫ u, Φ(u) f(A(u)(x)) ∂μ(u)`.
- `Papers.arxiv_2406_10668.ComplexW1p`: complex-valued first-order Sobolev space `W^{1,p}(Ω; ℂ)`
  built on `TauCeti.W1p volume Ω p` with norm `‖f‖_{W^{1,p}} = ‖f‖_{L^p} + ∑ k, ‖∂_k f‖_{L^p}`.
- `Papers.arxiv_2406_10668.IsW1pExtensionDomain`: `W^{1,p}`-extension domains in `ℝⁿ`.

## Main declarations

- `Papers.arxiv_2406_10668.Euclid`
- `Papers.arxiv_2406_10668.IsEuclideanDomain`
- `Papers.arxiv_2406_10668.toCompactOpenMap`
- `Papers.arxiv_2406_10668.IsMeasurableIsoFamily`
- `Papers.arxiv_2406_10668.hausdorffOp`
- `Papers.arxiv_2406_10668.ComplexW1p`
- `Papers.arxiv_2406_10668.IsW1pExtensionDomain`

## Source correspondence

Corresponds to `arXiv:2406.10668v1`: Definition 1 and Eq. (2) (Section 1), and the Sobolev space
norm and extension domain definitions (Section 2).
-/

public section

noncomputable section

namespace Papers.arxiv_2406_10668

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Topology

/-! ### Euclidean Domains, Surjective Isometries, and Hausdorff-Type Operators -/

/-- `n`-dimensional Euclidean space `ℝⁿ` with its standard inner product and Lebesgue measure. -/
abbrev Euclid (n : ℕ) :=
  EuclideanSpace ℝ (Fin n)

/-- A domain in `ℝⁿ` is a connected open subset (in particular nonempty). -/
@[expose]
def IsEuclideanDomain {n : ℕ} (Ω : Opens (Euclid n)) : Prop :=
  IsConnected (Ω : Set (Euclid n))

theorem isEuclideanDomain_def {n : ℕ} (Ω : Opens (Euclid n)) :
    IsEuclideanDomain Ω = IsConnected (Ω : Set (Euclid n)) :=
  rfl

@[simp]
theorem isEuclideanDomain_iff {n : ℕ} {Ω : Opens (Euclid n)} :
    IsEuclideanDomain Ω ↔ IsConnected (Ω : Set (Euclid n)) :=
  Iff.rfl

/-- `ℝⁿ` (`⊤ : Opens (Euclid n)`) is a Euclidean domain. -/
theorem isEuclideanDomain_top (n : ℕ) : IsEuclideanDomain (⊤ : Opens (Euclid n)) := by
  rw [isEuclideanDomain_iff, Opens.coe_top]
  exact isConnected_univ

/-- View a surjective isometry `e : Ω ≃ᵢ Ω` as an element of `C(Ω, Ω)` (endowed with the
compact-open topology). -/
@[expose]
def toCompactOpenMap {n : ℕ} {Ω : Opens (Euclid n)} (e : Ω ≃ᵢ Ω) : C(Ω, Ω) :=
  ⟨e, e.continuous⟩

@[simp]
theorem toCompactOpenMap_apply {n : ℕ} {Ω : Opens (Euclid n)} (e : Ω ≃ᵢ Ω) (x : Ω) :
    toCompactOpenMap e x = e x :=
  rfl

/-- A family `(A(u))_{u ∈ T}` of surjective isometries of `Ω` is measurable with respect to the
Borel `σ`-algebra of the compact-open topology on `C(Ω, Ω)`. -/
@[expose]
def IsMeasurableIsoFamily {n : ℕ} {T : Type*} [MeasurableSpace T]
    {Ω : Opens (Euclid n)} (A : T → (Ω ≃ᵢ Ω)) : Prop :=
  @Measurable T C(Ω, Ω) _ (borel C(Ω, Ω)) (fun u ↦ toCompactOpenMap (A u))

theorem isMeasurableIsoFamily_def {n : ℕ} {T : Type*} [MeasurableSpace T]
    {Ω : Opens (Euclid n)} (A : T → (Ω ≃ᵢ Ω)) :
    IsMeasurableIsoFamily A =
      @Measurable T C(Ω, Ω) _ (borel C(Ω, Ω)) (fun u ↦ toCompactOpenMap (A u)) :=
  rfl

@[simp]
theorem isMeasurableIsoFamily_iff {n : ℕ} {T : Type*} [MeasurableSpace T]
    {Ω : Opens (Euclid n)} {A : T → (Ω ≃ᵢ Ω)} :
    IsMeasurableIsoFamily A ↔
      @Measurable T C(Ω, Ω) _ (borel C(Ω, Ω)) (fun u ↦ toCompactOpenMap (A u)) :=
  Iff.rfl

/-- Evaluation of a measurable family of isometries at any point `x : Ω` is measurable. -/
theorem IsMeasurableIsoFamily.measurable_eval {n : ℕ} {T : Type*} [MeasurableSpace T]
    {Ω : Opens (Euclid n)} {A : T → (Ω ≃ᵢ Ω)} (hA : IsMeasurableIsoFamily A) (x : Ω) :
    Measurable (fun u ↦ A u x) := by
  let _ : MeasurableSpace C(Ω, Ω) := borel C(Ω, Ω)
  have _ : BorelSpace C(Ω, Ω) := ⟨rfl⟩
  have heval : Continuous (fun g : C(Ω, Ω) ↦ g x) := continuous_eval_const x
  exact heval.measurable.comp (isMeasurableIsoFamily_iff.mp hA)

/-- The Hausdorff-type operator `(H_{μ, Φ, A} f)(x) := ∫ u, Φ(u) * f(A(u)(x)) ∂μ(u)` on complex
functions on `Ω`. -/
@[expose]
def hausdorffOp {n : ℕ} {T : Type*} [MeasurableSpace T] {Ω : Opens (Euclid n)}
    (μ : Measure T) (Φ : T → ℂ) (A : T → (Ω ≃ᵢ Ω)) (f : Ω → ℂ) (x : Ω) : ℂ :=
  ∫ u, Φ u * f (A u x) ∂μ

theorem hausdorffOp_def {n : ℕ} {T : Type*} [MeasurableSpace T] {Ω : Opens (Euclid n)}
    (μ : Measure T) (Φ : T → ℂ) (A : T → (Ω ≃ᵢ Ω)) (f : Ω → ℂ) (x : Ω) :
    hausdorffOp μ Φ A f x = ∫ u, Φ u * f (A u x) ∂μ :=
  rfl

@[simp]
theorem hausdorffOp_apply {n : ℕ} {T : Type*} [MeasurableSpace T] {Ω : Opens (Euclid n)}
    (μ : Measure T) (Φ : T → ℂ) (A : T → (Ω ≃ᵢ Ω)) (f : Ω → ℂ) (x : Ω) :
    hausdorffOp μ Φ A f x = ∫ u, Φ u * f (A u x) ∂μ :=
  rfl

/-! ### Complex First-Order Sobolev Space `W^{1,p}(Ω; ℂ)` -/

/-- Complex first-order Sobolev space `W^{1,p}(Ω; ℂ)` on an open subset `Ω ⊆ ℝⁿ`, modeled via its
real and imaginary components in `TauCeti.W1p volume Ω p` and normed by
`‖f‖_{W^{1,p}} = ‖f‖_{L^p} + ∑ k : Fin n, ‖∂_k f‖_{L^p}`. -/
structure ComplexW1p {n : ℕ} (Ω : Opens (Euclid n)) (p : ℝ≥0∞) [Fact (1 ≤ p)] where
  /-- Real part in `TauCeti.W1p volume Ω p`. -/
  re : TauCeti.W1p (volume : Measure (Euclid n)) Ω p
  /-- Imaginary part in `TauCeti.W1p volume Ω p`. -/
  im : TauCeti.W1p (volume : Measure (Euclid n)) Ω p

namespace ComplexW1p

section BasicOps

variable {n : ℕ} {Ω : Opens (Euclid n)} {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]

/-- Extensionality for `ComplexW1p` via real and imaginary Sobolev parts. -/
@[ext]
theorem ext {u v : ComplexW1p Ω p} (hre : u.re = v.re) (him : u.im = v.im) : u = v := by
  cases u
  cases v
  congr

/-- Assemble a complex Sobolev function from its real and imaginary parts. -/
@[expose]
def ofPair (u v : TauCeti.W1p (volume : Measure (Euclid n)) Ω p) : ComplexW1p Ω p :=
  ⟨u, v⟩

theorem ofPair_def (u v : TauCeti.W1p (volume : Measure (Euclid n)) Ω p) :
    ofPair u v = ⟨u, v⟩ :=
  rfl

@[simp]
theorem re_ofPair (u v : TauCeti.W1p (volume : Measure (Euclid n)) Ω p) :
    (ofPair u v).re = u :=
  rfl

@[simp]
theorem im_ofPair (u v : TauCeti.W1p (volume : Measure (Euclid n)) Ω p) :
    (ofPair u v).im = v :=
  rfl

@[simp]
theorem ofPair_re_im (u : ComplexW1p Ω p) : ofPair u.re u.im = u :=
  rfl

instance : Zero (ComplexW1p Ω p) := ⟨⟨0, 0⟩⟩
instance : Add (ComplexW1p Ω p) := ⟨fun u v ↦ ⟨u.re + v.re, u.im + v.im⟩⟩
instance : Neg (ComplexW1p Ω p) := ⟨fun u ↦ ⟨-u.re, -u.im⟩⟩
instance : Sub (ComplexW1p Ω p) := ⟨fun u v ↦ ⟨u.re - v.re, u.im - v.im⟩⟩
instance : SMul ℕ (ComplexW1p Ω p) := ⟨fun k u ↦ ⟨k • u.re, k • u.im⟩⟩
instance : SMul ℤ (ComplexW1p Ω p) := ⟨fun k u ↦ ⟨k • u.re, k • u.im⟩⟩
instance : SMul ℝ (ComplexW1p Ω p) := ⟨fun r u ↦ ⟨r • u.re, r • u.im⟩⟩
instance : SMul ℂ (ComplexW1p Ω p) :=
  ⟨fun c u ↦ ⟨c.re • u.re - c.im • u.im, c.im • u.re + c.re • u.im⟩⟩

@[simp] theorem re_zero : (0 : ComplexW1p Ω p).re = 0 := rfl
@[simp] theorem im_zero : (0 : ComplexW1p Ω p).im = 0 := rfl
@[simp] theorem re_add (u v : ComplexW1p Ω p) : (u + v).re = u.re + v.re := rfl
@[simp] theorem im_add (u v : ComplexW1p Ω p) : (u + v).im = u.im + v.im := rfl
@[simp] theorem re_neg (u : ComplexW1p Ω p) : (-u).re = -u.re := rfl
@[simp] theorem im_neg (u : ComplexW1p Ω p) : (-u).im = -u.im := rfl
@[simp] theorem re_sub (u v : ComplexW1p Ω p) : (u - v).re = u.re - v.re := rfl
@[simp] theorem im_sub (u v : ComplexW1p Ω p) : (u - v).im = u.im - v.im := rfl
@[simp] theorem re_nsmul (k : ℕ) (u : ComplexW1p Ω p) : (k • u).re = k • u.re := rfl
@[simp] theorem im_nsmul (k : ℕ) (u : ComplexW1p Ω p) : (k • u).im = k • u.im := rfl
@[simp] theorem re_zsmul (k : ℤ) (u : ComplexW1p Ω p) : (k • u).re = k • u.re := rfl
@[simp] theorem im_zsmul (k : ℤ) (u : ComplexW1p Ω p) : (k • u).im = k • u.im := rfl
@[simp] theorem re_real_smul (r : ℝ) (u : ComplexW1p Ω p) : (r • u).re = r • u.re := rfl
@[simp] theorem im_real_smul (r : ℝ) (u : ComplexW1p Ω p) : (r • u).im = r • u.im := rfl
@[simp] theorem re_smul (c : ℂ) (u : ComplexW1p Ω p) :
    (c • u).re = c.re • u.re - c.im • u.im := rfl
@[simp] theorem im_smul (c : ℂ) (u : ComplexW1p Ω p) :
    (c • u).im = c.im • u.re + c.re • u.im := rfl

instance : AddCommGroup (ComplexW1p Ω p) where
  add_assoc u v w := by apply ext <;> exact add_assoc _ _ _
  zero_add u := by apply ext <;> exact zero_add _
  add_zero u := by apply ext <;> exact add_zero _
  nsmul := (· • ·)
  nsmul_zero u := by apply ext <;> exact zero_nsmul _
  nsmul_succ k u := by apply ext <;> exact succ_nsmul _ _
  zsmul := (· • ·)
  zsmul_zero' u := by apply ext <;> exact zero_zsmul _
  zsmul_succ' k u := by apply ext <;> exact SubNegMonoid.zsmul_succ' k _
  zsmul_neg' k u := by apply ext <;> exact SubNegMonoid.zsmul_neg' k _
  neg_add_cancel u := by apply ext <;> exact neg_add_cancel _
  add_comm u v := by apply ext <;> exact add_comm _ _
  sub_eq_add_neg u v := by apply ext <;> exact sub_eq_add_neg _ _

instance : Module ℝ (ComplexW1p Ω p) where
  one_smul u := by apply ext <;> exact one_smul ℝ _
  mul_smul r s u := by apply ext <;> exact mul_smul r s _
  smul_zero r := by apply ext <;> exact smul_zero r
  smul_add r u v := by apply ext <;> exact smul_add r _ _
  add_smul r s u := by apply ext <;> exact add_smul r s _
  zero_smul u := by apply ext <;> exact zero_smul ℝ _

instance : Module ℂ (ComplexW1p Ω p) where
  one_smul u := by
    apply ext
    · simp only [re_smul, Complex.one_re, Complex.one_im, one_smul, zero_smul, sub_zero]
    · simp only [im_smul, Complex.one_re, Complex.one_im, zero_smul, one_smul, zero_add]
  mul_smul c d u := by
    apply ext
    · simp only [re_smul, im_smul, Complex.mul_re, Complex.mul_im]
      module
    · simp only [re_smul, im_smul, Complex.mul_re, Complex.mul_im]
      module
  smul_zero c := by
    apply ext
    · simp only [re_smul, re_zero, im_zero, smul_zero, sub_self]
    · simp only [im_smul, re_zero, im_zero, smul_zero, add_zero]
  smul_add c u v := by
    apply ext
    · simp only [re_smul, re_add, im_add]
      module
    · simp only [im_smul, re_add, im_add]
      module
  add_smul c d u := by
    apply ext
    · simp only [re_smul, re_add, Complex.add_re, Complex.add_im]
      module
    · simp only [im_smul, im_add, Complex.add_re, Complex.add_im]
      module
  zero_smul u := by
    apply ext
    · simp only [re_smul, re_zero, Complex.zero_re, Complex.zero_im, zero_smul, sub_self]
    · simp only [im_smul, im_zero, Complex.zero_re, Complex.zero_im, zero_smul, add_zero]

instance : IsScalarTower ℝ ℂ (ComplexW1p Ω p) where
  smul_assoc r c u := by
    apply ext
    · simp only [re_real_smul, re_smul, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      module
    · simp only [im_real_smul, im_smul, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      module

include hp in
private def ofRealLpL :
    Lp ℝ p (volume.restrict (Ω : Set (Euclid n))) →L[ℝ]
      Lp ℂ p (volume.restrict (Ω : Set (Euclid n))) :=
  Complex.ofRealCLM.compLpL p (volume.restrict (Ω : Set (Euclid n)))

private theorem ofRealLpL_apply_ae (f : Lp ℝ p (volume.restrict (Ω : Set (Euclid n)))) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid n)), ofRealLpL f x = (f x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL f

omit [Fact (1 ≤ p)] in
private theorem real_smul_lp (r : ℝ) (x : Lp ℂ p (volume.restrict (Ω : Set (Euclid n)))) :
    (r : ℂ) • x = r • x := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (r : ℂ) x, Lp.coeFn_smul r x] with y h1 h2
  rw [h1, h2, Pi.smul_apply, Pi.smul_apply, Complex.coe_smul]

omit [Fact (1 ≤ p)] in
private theorem complexI_smul_real_smul_lp (r : ℝ)
    (x : Lp ℂ p (volume.restrict (Ω : Set (Euclid n)))) :
    Complex.I • (r • x) = ((r : ℂ) * Complex.I) • x := by
  rw [mul_comm, mul_smul, real_smul_lp]

private theorem ofRealLpL_combine (c : ℂ)
    (u v : Lp ℝ p (volume.restrict (Ω : Set (Euclid n)))) :
    ofRealLpL (c.re • u - c.im • v) + Complex.I • ofRealLpL (c.im • u + c.re • v) =
      c • (ofRealLpL u + Complex.I • ofRealLpL v) := by
  simp only [map_sub, map_add, map_smul, smul_add]
  conv_rhs => rw [← Complex.re_add_im c]
  simp only [add_smul, real_smul_lp, complexI_smul_real_smul_lp]
  have hI : ((c.im : ℂ) * Complex.I) • (Complex.I • ofRealLpL v) =
      -(c.im • ofRealLpL v) := by
    rw [smul_smul, mul_assoc, Complex.I_mul_I, mul_neg_one, neg_smul, real_smul_lp]
  rw [hI, ← complexI_smul_real_smul_lp c.re, smul_comm c.re Complex.I]
  abel

private theorem ofRealLpL_combine_eq_zero_iff
    (u v : Lp ℝ p (volume.restrict (Ω : Set (Euclid n)))) :
    ofRealLpL u + Complex.I • ofRealLpL v = 0 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    have hae : ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid n)),
        (u x : ℂ) + Complex.I * (v x : ℂ) = 0 := by
      filter_upwards [Lp.coeFn_add (ofRealLpL u) (Complex.I • ofRealLpL v),
        Lp.coeFn_smul Complex.I (ofRealLpL v),
        ofRealLpL_apply_ae u, ofRealLpL_apply_ae v,
        Lp.coeFn_zero ℂ p (volume.restrict (Ω : Set (Euclid n)))] with x ha hs hr hi hz
      have h0 : (ofRealLpL u + Complex.I • ofRealLpL v) x = 0 := by
        rw [h, hz, Pi.zero_apply]
      rwa [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hr, hi] at h0
    refine ⟨Lp.ext ?_, Lp.ext ?_⟩
    · filter_upwards [hae, Lp.coeFn_zero ℝ p (volume.restrict (Ω : Set (Euclid n)))] with x hx hz
      have hre := congrArg Complex.re hx
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.zero_re] at hre
      rw [hz, Pi.zero_apply, hre]
    · filter_upwards [hae, Lp.coeFn_zero ℝ p (volume.restrict (Ω : Set (Euclid n)))] with x hx hz
      have him := congrArg Complex.im hx
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_re, one_mul, zero_add, Complex.zero_im] at him
      rw [hz, Pi.zero_apply, him]
  · rintro ⟨rfl, rfl⟩
    simp

private def coordLp (k : Fin n) (g : Lp (Euclid n) p (volume.restrict (Ω : Set (Euclid n)))) :
    Lp ℝ p (volume.restrict (Ω : Set (Euclid n))) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) k).compLp g

omit [Fact (1 ≤ p)] in
private theorem coordLp_apply_ae (k : Fin n)
    (g : Lp (Euclid n) p (volume.restrict (Ω : Set (Euclid n)))) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid n)), coordLp k g x = g x k := by
  filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) k).coeFn_compLp g] with x hx
  exact hx

/-- The underlying `Lᵖ(Ω; ℂ)` value of a complex Sobolev function `u : ComplexW1p Ω p`. -/
def value (u : ComplexW1p Ω p) : Lp ℂ p (volume.restrict (Ω : Set (Euclid n))) :=
  ofRealLpL (TauCeti.W1p.value u.re) + Complex.I • ofRealLpL (TauCeti.W1p.value u.im)

theorem value_apply_ae (u : ComplexW1p Ω p) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid n)),
      u.value x = (TauCeti.W1p.value u.re x : ℂ) + Complex.I * (TauCeti.W1p.value u.im x : ℂ) := by
  change ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid n)),
    (ofRealLpL (TauCeti.W1p.value u.re) +
      Complex.I • ofRealLpL (TauCeti.W1p.value u.im)) x = _
  filter_upwards [Lp.coeFn_add (ofRealLpL (TauCeti.W1p.value u.re))
      (Complex.I • ofRealLpL (TauCeti.W1p.value u.im)),
    Lp.coeFn_smul Complex.I (ofRealLpL (TauCeti.W1p.value u.im)),
    ofRealLpL_apply_ae (TauCeti.W1p.value u.re),
    ofRealLpL_apply_ae (TauCeti.W1p.value u.im)] with x ha hs hr hi
  rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hr, hi]

@[simp]
theorem value_add (u v : ComplexW1p Ω p) : (u + v).value = u.value + v.value := by
  simp only [value, re_add, im_add, ← TauCeti.W1p.valueL_apply, map_add, smul_add]
  abel

@[simp]
theorem value_smul (c : ℂ) (u : ComplexW1p Ω p) : (c • u).value = c • u.value := by
  have hv1 : TauCeti.W1p.value (c.re • u.re - c.im • u.im) =
      c.re • TauCeti.W1p.value u.re - c.im • TauCeti.W1p.value u.im := by
    simp only [← TauCeti.W1p.valueL_apply, map_sub, map_smul]
  have hv2 : TauCeti.W1p.value (c.im • u.re + c.re • u.im) =
      c.im • TauCeti.W1p.value u.re + c.re • TauCeti.W1p.value u.im := by
    simp only [← TauCeti.W1p.valueL_apply, map_add, map_smul]
  simp only [value, re_smul, im_smul, hv1, hv2]
  exact ofRealLpL_combine c (TauCeti.W1p.value u.re) (TauCeti.W1p.value u.im)

/-- The `k`-th weak partial derivative `∂_k u ∈ Lᵖ(Ω; ℂ)` of `u : ComplexW1p Ω p`. -/
def partialDeriv (k : Fin n) (u : ComplexW1p Ω p) :
    Lp ℂ p (volume.restrict (Ω : Set (Euclid n))) :=
  ofRealLpL (coordLp k (TauCeti.W1p.gradient u.re)) +
    Complex.I • ofRealLpL (coordLp k (TauCeti.W1p.gradient u.im))

theorem partialDeriv_apply_ae (k : Fin n) (u : ComplexW1p Ω p) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid n)),
      u.partialDeriv k x =
        (TauCeti.W1p.gradient u.re x k : ℂ) + Complex.I * (TauCeti.W1p.gradient u.im x k : ℂ) := by
  change ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid n)),
    (ofRealLpL (coordLp k (TauCeti.W1p.gradient u.re)) +
      Complex.I • ofRealLpL (coordLp k (TauCeti.W1p.gradient u.im))) x = _
  filter_upwards [Lp.coeFn_add (ofRealLpL (coordLp k (TauCeti.W1p.gradient u.re)))
      (Complex.I • ofRealLpL (coordLp k (TauCeti.W1p.gradient u.im))),
    Lp.coeFn_smul Complex.I (ofRealLpL (coordLp k (TauCeti.W1p.gradient u.im))),
    ofRealLpL_apply_ae (coordLp k (TauCeti.W1p.gradient u.re)),
    ofRealLpL_apply_ae (coordLp k (TauCeti.W1p.gradient u.im)),
    coordLp_apply_ae (p := p) k (TauCeti.W1p.gradient u.re),
    coordLp_apply_ae (p := p) k (TauCeti.W1p.gradient u.im)] with x ha hs hr hi hcr hci
  rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hr, hi, hcr, hci]

@[simp]
theorem partialDeriv_add (k : Fin n) (u v : ComplexW1p Ω p) :
    (u + v).partialDeriv k = u.partialDeriv k + v.partialDeriv k := by
  have hcoord : ∀ g₁ g₂ : Lp (Euclid n) p (volume.restrict (Ω : Set (Euclid n))),
      coordLp k (g₁ + g₂) = coordLp k g₁ + coordLp k g₂ := by
    intro g₁ g₂
    apply Lp.ext
    filter_upwards [coordLp_apply_ae (p := p) k (g₁ + g₂), coordLp_apply_ae (p := p) k g₁,
      coordLp_apply_ae (p := p) k g₂, Lp.coeFn_add g₁ g₂,
      Lp.coeFn_add (coordLp k g₁) (coordLp k g₂)] with x h12 h1 h2 hg hc
    rw [h12, hg, Pi.add_apply, PiLp.add_apply, hc, Pi.add_apply, h1, h2]
  simp only [partialDeriv, re_add, im_add, TauCeti.W1p.gradient_add, hcoord, map_add, smul_add]
  abel

@[simp]
theorem partialDeriv_smul (k : Fin n) (c : ℂ) (u : ComplexW1p Ω p) :
    (c • u).partialDeriv k = c • u.partialDeriv k := by
  have hgrad_smul : ∀ (r : ℝ) (a : TauCeti.W1p (volume : Measure (Euclid n)) Ω p),
      TauCeti.W1p.gradient (r • a) = r • TauCeti.W1p.gradient a := by
    intro r a
    rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
  have hcoord_sub : ∀ g₁ g₂ : Lp (Euclid n) p (volume.restrict (Ω : Set (Euclid n))),
      coordLp k (g₁ - g₂) = coordLp k g₁ - coordLp k g₂ := by
    intro g₁ g₂
    apply Lp.ext
    filter_upwards [coordLp_apply_ae (p := p) k (g₁ - g₂), coordLp_apply_ae (p := p) k g₁,
      coordLp_apply_ae (p := p) k g₂, Lp.coeFn_sub g₁ g₂,
      Lp.coeFn_sub (coordLp k g₁) (coordLp k g₂)] with x h12 h1 h2 hg hc
    rw [h12, hg, Pi.sub_apply, PiLp.sub_apply, hc, Pi.sub_apply, h1, h2]
  have hcoord_add : ∀ g₁ g₂ : Lp (Euclid n) p (volume.restrict (Ω : Set (Euclid n))),
      coordLp k (g₁ + g₂) = coordLp k g₁ + coordLp k g₂ := by
    intro g₁ g₂
    apply Lp.ext
    filter_upwards [coordLp_apply_ae (p := p) k (g₁ + g₂), coordLp_apply_ae (p := p) k g₁,
      coordLp_apply_ae (p := p) k g₂, Lp.coeFn_add g₁ g₂,
      Lp.coeFn_add (coordLp k g₁) (coordLp k g₂)] with x h12 h1 h2 hg hc
    rw [h12, hg, Pi.add_apply, PiLp.add_apply, hc, Pi.add_apply, h1, h2]
  have hcoord_smul : ∀ (r : ℝ) (g : Lp (Euclid n) p (volume.restrict (Ω : Set (Euclid n)))),
      coordLp k (r • g) = r • coordLp k g := by
    intro r g
    apply Lp.ext
    filter_upwards [coordLp_apply_ae (p := p) k (r • g), coordLp_apply_ae (p := p) k g,
      Lp.coeFn_smul r g, Lp.coeFn_smul r (coordLp k g)] with x hrg hg hs1 hs2
    rw [hrg, hs1, Pi.smul_apply, PiLp.smul_apply, hs2, Pi.smul_apply, hg]
  simp only [partialDeriv, re_smul, im_smul, TauCeti.W1p.gradient_sub, TauCeti.W1p.gradient_add,
    hgrad_smul, hcoord_sub, hcoord_add, hcoord_smul]
  exact ofRealLpL_combine c (coordLp k (TauCeti.W1p.gradient u.re))
    (coordLp k (TauCeti.W1p.gradient u.im))

/-- The paper's Sobolev norm `‖u‖_{W^{1,p}} = ‖u‖_{L^p} + ∑ k : Fin n, ‖∂_k u‖_{L^p}`. -/
instance : Norm (ComplexW1p Ω p) where
  norm u := ‖u.value‖ + ∑ k : Fin n, ‖u.partialDeriv k‖

theorem norm_def (u : ComplexW1p Ω p) :
    ‖u‖ = ‖u.value‖ + ∑ k : Fin n, ‖u.partialDeriv k‖ :=
  rfl

theorem norm_value_le (u : ComplexW1p Ω p) : ‖u.value‖ ≤ ‖u‖ := by
  rw [norm_def]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ norm_nonneg (u.partialDeriv k))

theorem norm_partialDeriv_le (u : ComplexW1p Ω p) (k : Fin n) :
    ‖u.partialDeriv k‖ ≤ ‖u‖ := by
  rw [norm_def]
  have hk : ‖u.partialDeriv k‖ ≤ ∑ j : Fin n, ‖u.partialDeriv j‖ :=
    Finset.single_le_sum (fun j _ ↦ norm_nonneg (u.partialDeriv j)) (Finset.mem_univ k)
  linarith [norm_nonneg u.value]

private theorem value_zero_eq : (0 : ComplexW1p Ω p).value = 0 := by
  have hval0 : TauCeti.W1p.value (0 : TauCeti.W1p (volume : Measure (Euclid n)) Ω p) = 0 := by
    rw [← TauCeti.W1p.valueL_apply, map_zero]
  exact (ofRealLpL_combine_eq_zero_iff _ _).2 ⟨hval0, hval0⟩

private theorem partialDeriv_zero_eq (k : Fin n) : (0 : ComplexW1p Ω p).partialDeriv k = 0 := by
  have hgrad0 : TauCeti.W1p.gradient (0 : TauCeti.W1p (volume : Measure (Euclid n)) Ω p) = 0 := by
    rw [← TauCeti.W1p.gradientL_apply, map_zero]
  have hc0 : coordLp k (0 : Lp (Euclid n) p (volume.restrict (Ω : Set (Euclid n)))) = 0 := by
    apply Lp.ext
    filter_upwards [coordLp_apply_ae (p := p) k
      (0 : Lp (Euclid n) p (volume.restrict (Ω : Set (Euclid n)))),
      Lp.coeFn_zero (Euclid n) p (volume.restrict (Ω : Set (Euclid n))),
      Lp.coeFn_zero ℝ p (volume.restrict (Ω : Set (Euclid n)))] with x h1 h2 h3
    rw [h1, h2, Pi.zero_apply, PiLp.zero_apply, h3, Pi.zero_apply]
  exact (ofRealLpL_combine_eq_zero_iff _ _).2 ⟨by simp [hgrad0, hc0], by simp [hgrad0, hc0]⟩

instance : NormedAddCommGroup (ComplexW1p Ω p) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun u ↦ ‖u.value‖ + ∑ k : Fin n, ‖u.partialDeriv k‖
      map_zero' := by simp [value_zero_eq, partialDeriv_zero_eq]
      add_le' := fun u v ↦ by
        simp only [value_add, partialDeriv_add]
        calc ‖u.value + v.value‖ + ∑ k : Fin n, ‖u.partialDeriv k + v.partialDeriv k‖
            ≤ (‖u.value‖ + ‖v.value‖) + ∑ k : Fin n, (‖u.partialDeriv k‖ + ‖v.partialDeriv k‖) := by
              gcongr
              · exact norm_add_le _ _
              · exact norm_add_le _ _
          _ = (‖u.value‖ + ∑ k : Fin n, ‖u.partialDeriv k‖) +
              (‖v.value‖ + ∑ k : Fin n, ‖v.partialDeriv k‖) := by
              rw [Finset.sum_add_distrib]
              ring
      neg' := fun u ↦ by
        have hneg : -u = (-1 : ℂ) • u := by
          apply ext <;> simp
        rw [hneg]
        simp only [value_smul, partialDeriv_smul, norm_smul, norm_neg, norm_one, one_mul]
      eq_zero_of_map_eq_zero' := fun u hu ↦ by
        have h1 : ‖u.value‖ = 0 := by
          have hs : 0 ≤ ∑ k : Fin n, ‖u.partialDeriv k‖ :=
            Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
          linarith [norm_nonneg u.value]
        have hv0 : u.value = 0 := norm_eq_zero.mp h1
        have hpair := (ofRealLpL_combine_eq_zero_iff _ _).mp hv0
        have hval0 : TauCeti.W1p.value (0 : TauCeti.W1p (volume : Measure (Euclid n)) Ω p) = 0 := by
          rw [← TauCeti.W1p.valueL_apply, map_zero]
        apply ext
        · exact TauCeti.W1p.ext_value (hpair.1.trans hval0.symm)
        · exact TauCeti.W1p.ext_value (hpair.2.trans hval0.symm) }

instance : NormedSpace ℂ (ComplexW1p Ω p) where
  norm_smul_le c u := by
    rw [norm_def, norm_def, value_smul]
    simp only [partialDeriv_smul, norm_smul, ← Finset.mul_sum]
    linarith

/-- Continuous `ℂ`-linear evaluation map `ComplexW1p Ω p →L[ℂ] Lᵖ(Ω; ℂ)`. -/
def valueL : ComplexW1p Ω p →L[ℂ] Lp ℂ p (volume.restrict (Ω : Set (Euclid n))) :=
  LinearMap.mkContinuous
    { toFun := value, map_add' := value_add, map_smul' := value_smul }
    1 (fun u ↦ by simpa using norm_value_le u)

theorem valueL_apply (u : ComplexW1p Ω p) : valueL u = u.value := by
  simp [valueL]

/-- Continuous `ℂ`-linear `k`-th partial derivative `∂_k : ComplexW1p Ω p →L[ℂ] Lᵖ(Ω; ℂ)`. -/
def partialDerivL (k : Fin n) :
    ComplexW1p Ω p →L[ℂ] Lp ℂ p (volume.restrict (Ω : Set (Euclid n))) :=
  LinearMap.mkContinuous
    { toFun := partialDeriv k, map_add' := partialDeriv_add k, map_smul' := partialDeriv_smul k }
    1 (fun u ↦ by simpa using norm_partialDeriv_le u k)

theorem partialDerivL_apply (k : Fin n) (u : ComplexW1p Ω p) :
    partialDerivL k u = u.partialDeriv k := by
  simp [partialDerivL]

private theorem norm_ofRealLpL_combine_le (u v : Lp ℝ p (volume.restrict (Ω : Set (Euclid n)))) :
    ‖ofRealLpL u + Complex.I • ofRealLpL v‖ ≤ ‖u‖ + ‖v‖ := by
  have h1 : ‖ofRealLpL u‖ ≤ ‖u‖ := by
    refine (Complex.ofRealCLM.norm_compLp_le u).trans ?_
    refine mul_le_of_le_one_left (norm_nonneg u) ?_
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by simp
  have h2 : ‖ofRealLpL v‖ ≤ ‖v‖ := by
    refine (Complex.ofRealCLM.norm_compLp_le v).trans ?_
    refine mul_le_of_le_one_left (norm_nonneg v) ?_
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by simp
  calc ‖ofRealLpL u + Complex.I • ofRealLpL v‖
      ≤ ‖ofRealLpL u‖ + ‖Complex.I • ofRealLpL v‖ := norm_add_le _ _
    _ = ‖ofRealLpL u‖ + ‖ofRealLpL v‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    _ ≤ ‖u‖ + ‖v‖ := add_le_add h1 h2

private theorem norm_le_norm_ofRealLpL_combine
    (u v : Lp ℝ p (volume.restrict (Ω : Set (Euclid n)))) :
    ‖u‖ ≤ ‖ofRealLpL u + Complex.I • ofRealLpL v‖ ∧
      ‖v‖ ≤ ‖ofRealLpL u + Complex.I • ofRealLpL v‖ := by
  have hu : u = Complex.reCLM.compLp (ofRealLpL u + Complex.I • ofRealLpL v) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (ofRealLpL u) (Complex.I • ofRealLpL v),
      Lp.coeFn_smul Complex.I (ofRealLpL v),
      ofRealLpL_apply_ae u, ofRealLpL_apply_ae v,
      Complex.reCLM.coeFn_compLp (ofRealLpL u + Complex.I • ofRealLpL v)]
      with x ha hs hr hi hre
    rw [hre, ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hr, hi]
    simp
  have hv : v = Complex.imCLM.compLp (ofRealLpL u + Complex.I • ofRealLpL v) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (ofRealLpL u) (Complex.I • ofRealLpL v),
      Lp.coeFn_smul Complex.I (ofRealLpL v),
      ofRealLpL_apply_ae u, ofRealLpL_apply_ae v,
      Complex.imCLM.coeFn_compLp (ofRealLpL u + Complex.I • ofRealLpL v)]
      with x ha hs hr hi him
    rw [him, ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hr, hi]
    simp
  have hre_norm : ‖Complex.reCLM‖ ≤ 1 :=
    Complex.reCLM.opNorm_le_bound zero_le_one fun z ↦ by
      simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm z
  have him_norm : ‖Complex.imCLM‖ ≤ 1 :=
    Complex.imCLM.opNorm_le_bound zero_le_one fun z ↦ by
      simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm z
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [hu]
    exact (Complex.reCLM.norm_compLp_le _).trans (mul_le_of_le_one_left (norm_nonneg _) hre_norm)
  · conv_lhs => rw [hv]
    exact (Complex.imCLM.norm_compLp_le _).trans (mul_le_of_le_one_left (norm_nonneg _) him_norm)

private theorem norm_coordLp_le (k : Fin n)
    (g : Lp (Euclid n) p (volume.restrict (Ω : Set (Euclid n)))) :
    ‖coordLp k g‖ ≤ ‖g‖ := by
  rw [coordLp]
  refine ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) k).norm_compLp_le g).trans ?_
  refine mul_le_of_le_one_left (norm_nonneg g) ?_
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  exact PiLp.norm_apply_le v k

omit [Fact (1 ≤ p)] in
private theorem coeFn_finset_sum_lp {ι α : Type*} [NormedAddCommGroup α]
    (s : Finset ι) (f : ι → Lp α p (volume.restrict (Ω : Set (Euclid n)))) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid n)), (∑ k ∈ s, f k) x = ∑ k ∈ s, f k x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero α p (volume.restrict (Ω : Set (Euclid n)))] with x hx
    rw [Finset.sum_empty, hx, Pi.zero_apply, Finset.sum_empty]
  | @insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ k ∈ s, f k), ih] with x hadd hsum
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, Pi.add_apply, hsum]

omit [Fact (1 ≤ p)] in
private theorem norm_euclid_single_le (k : Fin n) (r : ℝ) :
    ‖(EuclideanSpace.single k r : Euclid n)‖ ≤ ‖r‖ := by
  have hsq : ‖(EuclideanSpace.single k r : Euclid n)‖ ^ 2 = ‖r‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [hj]
    · intro hk
      exact (hk (Finset.mem_univ k)).elim
  nlinarith [norm_nonneg (EuclideanSpace.single k r : Euclid n), norm_nonneg r]

private def singleEuclidCLM (k : Fin n) : ℝ →L[ℝ] Euclid n :=
  LinearMap.mkContinuous
    { toFun := EuclideanSpace.single k
      map_add' := fun a b ↦ by
        ext i
        by_cases hi : i = k <;> simp [hi]
      map_smul' := fun r a ↦ by
        ext i
        by_cases hi : i = k <;> simp [hi] }
    1
    (fun r ↦ by
      rw [one_mul]
      exact norm_euclid_single_le k r)

omit [Fact (1 ≤ p)] in
private theorem euclid_eq_sum_single (v : Euclid n) :
    v = ∑ k : Fin n, EuclideanSpace.single k (v k) := by
  ext i
  simp [Pi.single_apply]

private theorem norm_gradient_le_sum_coordLp
    (g : Lp (Euclid n) p (volume.restrict (Ω : Set (Euclid n)))) :
    ‖g‖ ≤ ∑ k : Fin n, ‖coordLp k g‖ := by
  have hsum : g = ∑ k : Fin n, (singleEuclidCLM k).compLp (coordLp k g) := by
    apply Lp.ext
    have hfin := coeFn_finset_sum_lp (p := p) (Ω := Ω) Finset.univ
      (fun k : Fin n ↦ (singleEuclidCLM k).compLp (coordLp k g))
    have hall : ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid n)), ∀ k : Fin n,
        ((singleEuclidCLM k).compLp (coordLp k g)) x = EuclideanSpace.single k (g x k) := by
      rw [eventually_all]
      intro k
      filter_upwards [(singleEuclidCLM k).coeFn_compLp (coordLp k g),
        coordLp_apply_ae (p := p) k g] with x h1 h2
      rw [h1, h2]
      rfl
    filter_upwards [hfin, hall] with x hx hk
    rw [hx]
    simp_rw [hk]
    exact euclid_eq_sum_single (g x)
  calc ‖g‖
      = ‖∑ k : Fin n, (singleEuclidCLM k).compLp (coordLp k g)‖ := by rw [← hsum]
    _ ≤ ∑ k : Fin n, ‖(singleEuclidCLM k).compLp (coordLp k g)‖ := norm_sum_le _ _
    _ ≤ ∑ k : Fin n, ‖coordLp k g‖ := by
          gcongr with k _
          refine ((singleEuclidCLM k).norm_compLp_le (coordLp k g)).trans ?_
          exact mul_le_of_le_one_left (norm_nonneg (coordLp k g))
            (LinearMap.mkContinuous_norm_le _ zero_le_one _)

private theorem norm_re_le_norm (u : ComplexW1p Ω p) : ‖u.re‖ ≤ ‖u‖ := by
  have hv := norm_le_norm_ofRealLpL_combine
    (TauCeti.W1p.value u.re) (TauCeti.W1p.value u.im)
  have hre_g : ‖TauCeti.W1p.gradient u.re‖ ≤ ∑ k : Fin n, ‖u.partialDeriv k‖ := by
    refine (norm_gradient_le_sum_coordLp (TauCeti.W1p.gradient u.re)).trans ?_
    gcongr with k _
    exact (norm_le_norm_ofRealLpL_combine
      (coordLp k (TauCeti.W1p.gradient u.re))
      (coordLp k (TauCeti.W1p.gradient u.im))).1
  calc ‖u.re‖
      ≤ ‖TauCeti.W1p.value u.re‖ + ‖TauCeti.W1p.gradient u.re‖ :=
        TauCeti.W1p.norm_le_norm_value_add_norm_gradient u.re
    _ ≤ ‖u.value‖ + ∑ k : Fin n, ‖u.partialDeriv k‖ := add_le_add hv.1 hre_g
    _ = ‖u‖ := rfl

private theorem norm_im_le_norm (u : ComplexW1p Ω p) : ‖u.im‖ ≤ ‖u‖ := by
  have hv := norm_le_norm_ofRealLpL_combine
    (TauCeti.W1p.value u.re) (TauCeti.W1p.value u.im)
  have him_g : ‖TauCeti.W1p.gradient u.im‖ ≤ ∑ k : Fin n, ‖u.partialDeriv k‖ := by
    refine (norm_gradient_le_sum_coordLp (TauCeti.W1p.gradient u.im)).trans ?_
    gcongr with k _
    exact (norm_le_norm_ofRealLpL_combine
      (coordLp k (TauCeti.W1p.gradient u.re))
      (coordLp k (TauCeti.W1p.gradient u.im))).2
  calc ‖u.im‖
      ≤ ‖TauCeti.W1p.value u.im‖ + ‖TauCeti.W1p.gradient u.im‖ :=
        TauCeti.W1p.norm_le_norm_value_add_norm_gradient u.im
    _ ≤ ‖u.value‖ + ∑ k : Fin n, ‖u.partialDeriv k‖ := add_le_add hv.2 him_g
    _ = ‖u‖ := rfl

private theorem norm_ofPair_le (u v : TauCeti.W1p (volume : Measure (Euclid n)) Ω p) :
    ‖ofPair u v‖ ≤ (n + 1 : ℝ) * (‖u‖ + ‖v‖) := by
  have hv : ‖(ofPair u v).value‖ ≤ ‖u‖ + ‖v‖ := by
    refine (norm_ofRealLpL_combine_le _ _).trans ?_
    exact add_le_add (TauCeti.W1p.norm_value_le u) (TauCeti.W1p.norm_value_le v)
  have hp : ∀ k : Fin n, ‖(ofPair u v).partialDeriv k‖ ≤ ‖u‖ + ‖v‖ := by
    intro k
    refine (norm_ofRealLpL_combine_le _ _).trans ?_
    exact add_le_add ((norm_coordLp_le k _).trans (TauCeti.W1p.norm_gradient_le u))
      ((norm_coordLp_le k _).trans (TauCeti.W1p.norm_gradient_le v))
  have hsum : ∑ k : Fin n, ‖(ofPair u v).partialDeriv k‖ ≤ (n : ℝ) * (‖u‖ + ‖v‖) := by
    calc ∑ k : Fin n, ‖(ofPair u v).partialDeriv k‖
        ≤ ∑ _ : Fin n, (‖u‖ + ‖v‖) := Finset.sum_le_sum fun k _ ↦ hp k
      _ = (n : ℝ) * (‖u‖ + ‖v‖) := by simp; ring
  rw [norm_def]
  linarith

/-- Continuous `ℝ`-linear equivalence between `ComplexW1p Ω p` and
`TauCeti.W1p volume Ω p × TauCeti.W1p volume Ω p`. -/
@[expose]
def toProdCLE :
    ComplexW1p Ω p ≃L[ℝ]
      TauCeti.W1p (volume : Measure (Euclid n)) Ω p ×
        TauCeti.W1p (volume : Measure (Euclid n)) Ω p :=
  LinearEquiv.toContinuousLinearEquivOfBounds
    { toFun := fun u ↦ (u.re, u.im)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun uv ↦ ofPair uv.1 uv.2
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    2 (2 * (n + 1 : ℝ))
    (fun u ↦ by
      change ‖(u.re, u.im)‖ ≤ 2 * ‖u‖
      rw [Prod.norm_def]
      exact (max_le (norm_re_le_norm u) (norm_im_le_norm u)).trans (by linarith [norm_nonneg u]))
    (fun uv ↦ by
      rcases uv with ⟨u, v⟩
      change ‖ofPair u v‖ ≤ 2 * (n + 1 : ℝ) * ‖(u, v)‖
      have hu : ‖u‖ ≤ ‖(u, v)‖ := le_max_left _ _
      have hvv : ‖v‖ ≤ ‖(u, v)‖ := le_max_right _ _
      calc ‖ofPair u v‖
          ≤ (n + 1 : ℝ) * (‖u‖ + ‖v‖) := norm_ofPair_le u v
        _ ≤ (n + 1 : ℝ) * (‖(u, v)‖ + ‖(u, v)‖) := by gcongr
        _ = 2 * (n + 1 : ℝ) * ‖(u, v)‖ := by ring)

@[simp]
theorem toProdCLE_apply (u : ComplexW1p Ω p) : toProdCLE u = (u.re, u.im) :=
  rfl

@[simp]
theorem toProdCLE_symm_apply
    (uv : TauCeti.W1p (volume : Measure (Euclid n)) Ω p ×
      TauCeti.W1p (volume : Measure (Euclid n)) Ω p) :
    toProdCLE.symm uv = ofPair uv.1 uv.2 :=
  rfl

instance : CompleteSpace (ComplexW1p Ω p) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    have hre : CauchySeq (fun k ↦ (u k).re) := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      intro ε hε
      rcases hu ε hε with ⟨N, hN⟩
      refine ⟨N, fun m hm k hk ↦ ?_⟩
      rw [dist_eq_norm, ← re_sub]
      exact (norm_re_le_norm (u m - u k)).trans_lt (by simpa [dist_eq_norm] using hN m hm k hk)
    have him : CauchySeq (fun k ↦ (u k).im) := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      intro ε hε
      rcases hu ε hε with ⟨N, hN⟩
      refine ⟨N, fun m hm k hk ↦ ?_⟩
      rw [dist_eq_norm, ← im_sub]
      exact (norm_im_le_norm (u m - u k)).trans_lt (by simpa [dist_eq_norm] using hN m hm k hk)
    rcases cauchySeq_tendsto_of_complete hre with ⟨ur, hur⟩
    rcases cauchySeq_tendsto_of_complete him with ⟨ui, hui⟩
    refine ⟨ofPair ur ui, ?_⟩
    have hlim := ((toProdCLE (Ω := Ω) (p := p)).symm.continuous.tendsto (ur, ui)).comp
      (hur.prodMk_nhds hui)
    simpa [Function.comp_def] using hlim

instance [Fact (p ≠ ∞)] : SecondCountableTopology (ComplexW1p Ω p) := by
  have hp_top : p ≠ ∞ := Fact.out
  have : SecondCountableTopology (TauCeti.W1p (volume : Measure (Euclid n)) Ω p) :=
    TauCeti.W1p.secondCountableTopology hp_top
  exact (toProdCLE (Ω := Ω) (p := p)).toHomeomorph.isInducing.secondCountableTopology

instance [Fact (p ≠ ∞)] : SeparableSpace (ComplexW1p Ω p) :=
  inferInstance

/-- Embed a real Sobolev function `u : TauCeti.W1p volume Ω p` into `ComplexW1p Ω p`. -/
@[expose]
def ofRealW1p : TauCeti.W1p (volume : Measure (Euclid n)) Ω p →L[ℝ] ComplexW1p Ω p where
  toFun u := ofPair u 0
  map_add' _ _ := by apply ext <;> simp
  map_smul' _ _ := by apply ext <;> simp
  cont :=
    (toProdCLE (Ω := Ω) (p := p)).symm.continuous.comp
      (continuous_id.prodMk
        (continuous_const (y := (0 : TauCeti.W1p (volume : Measure (Euclid n)) Ω p))))

@[simp]
theorem re_ofRealW1p (u : TauCeti.W1p (volume : Measure (Euclid n)) Ω p) :
    (ofRealW1p u).re = u :=
  rfl

@[simp]
theorem im_ofRealW1p (u : TauCeti.W1p (volume : Measure (Euclid n)) Ω p) :
    (ofRealW1p u).im = 0 :=
  rfl

theorem norm_ofRealW1p_le (u : TauCeti.W1p (volume : Measure (Euclid n)) Ω p) :
    ‖ofRealW1p u‖ ≤ (n + 1 : ℝ) * ‖u‖ := by
  change ‖ofPair u 0‖ ≤ (n + 1 : ℝ) * ‖u‖
  simpa using norm_ofPair_le u (0 : TauCeti.W1p (volume : Measure (Euclid n)) Ω p)

end BasicOps

end ComplexW1p

/-! ### `W^{1,p}`-Extension Domains -/

/-- A domain `Ω ⊆ ℝⁿ` is a `W^{1,p}`-extension domain if there exists `C > 0` such that every
`f ∈ W^{1,p}(Ω; ℂ)` extends to `f̃ ∈ W^{1,p}(ℝⁿ; ℂ)` with `f̃ = f` a.e. on `Ω` and
`‖f̃‖_{W^{1,p}(ℝⁿ)} ≤ C * ‖f‖_{W^{1,p}(Ω)}`. -/
@[expose]
def IsW1pExtensionDomain {n : ℕ} (Ω : Opens (Euclid n)) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∃ C > 0, ∀ f : ComplexW1p Ω p, ∃ fExt : ComplexW1p (⊤ : Opens (Euclid n)) p,
    (∀ᵐ x ∂volume.restrict (Ω : Set (Euclid n)), fExt.value x = f.value x) ∧
      ‖fExt‖ ≤ C * ‖f‖

theorem isW1pExtensionDomain_def {n : ℕ} (Ω : Opens (Euclid n)) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsW1pExtensionDomain Ω p =
      (∃ C > 0, ∀ f : ComplexW1p Ω p, ∃ fExt : ComplexW1p (⊤ : Opens (Euclid n)) p,
        (∀ᵐ x ∂volume.restrict (Ω : Set (Euclid n)), fExt.value x = f.value x) ∧
          ‖fExt‖ ≤ C * ‖f‖) :=
  rfl

@[simp]
theorem isW1pExtensionDomain_iff {n : ℕ} {Ω : Opens (Euclid n)} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    IsW1pExtensionDomain Ω p ↔
      ∃ C > 0, ∀ f : ComplexW1p Ω p, ∃ fExt : ComplexW1p (⊤ : Opens (Euclid n)) p,
        (∀ᵐ x ∂volume.restrict (Ω : Set (Euclid n)), fExt.value x = f.value x) ∧
          ‖fExt‖ ≤ C * ‖f‖ :=
  Iff.rfl

/-- `ℝⁿ` itself (`⊤ : Opens (Euclid n)`) is a `W^{1,p}`-extension domain with constant `1`. -/
theorem isW1pExtensionDomain_top (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsW1pExtensionDomain (⊤ : Opens (Euclid n)) p := by
  refine ⟨1, zero_lt_one, fun f ↦ ⟨f, Eventually.of_forall fun _ ↦ rfl, by simp⟩⟩

end Papers.arxiv_2406_10668
