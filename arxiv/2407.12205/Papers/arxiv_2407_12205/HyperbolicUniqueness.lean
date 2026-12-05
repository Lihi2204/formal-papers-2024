module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Imanuvilov, Masahiro Yamamoto,
   "One-dimensional coefficient inverse problems by transformation operators", arXiv:2407.12205,
   https://arxiv.org/abs/2407.12205, DOI: https://doi.org/10.1088/1361-6420/adcf13. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2407_12205.Defs
public import Papers.arxiv_2407_12205.GoursatVolterra

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.ContinuousOn

/-!
# Hyperbolic Cauchy Triangle Uniqueness and Even Extension

Proves uniqueness for `∂_x^2 U - ∂_y^2 U = Q(x) U - U P(y)` on characteristic light-cone
triangles (`hyperbolic_cauchy_triangle_uniqueness`), Section 3 half-triangle uniqueness
(`hyperbolic_half_triangle_uniqueness`), and Section 4 even-extension regularity and uniqueness
(`evenExtendMatrix_isC2`, `even_extension_hyperbolic_uniqueness`) via 1D FTC along characteristic
rays and a Bielecki exponential-weighted sup-norm contraction.

## Main declarations

* `Papers.«arxiv-2407.12205».hyperbolicTriangle`, `halfOmegaClosed`, `evenOmegaClosed`:
  characteristic Cauchy triangle, half-domain triangle, and symmetric cone domain.
* `Papers.«arxiv-2407.12205».evenExtendMatrix`, `evenExtendPot`: even extensions in `y`.
* `Papers.«arxiv-2407.12205».hyperbolic_cauchy_triangle_uniqueness`: uniqueness on triangles.
* `Papers.«arxiv-2407.12205».hyperbolic_half_triangle_uniqueness`: Section 3 uniqueness.
* `Papers.«arxiv-2407.12205».evenExtendMatrix_isC2`,
  `Papers.«arxiv-2407.12205».even_extension_hyperbolic_uniqueness`: Section 4 even extension.
* `Papers.«arxiv-2407.12205».hyperbolic_uniqueness_nonvacuous`: joint non-vacuity check.

## Source correspondence

* `main.tex` (`arXiv:2407.12205v1`):
  - Section 3, lines 1308–1313 (`halfOmegaClosed`, `hyperbolic_half_triangle_uniqueness`).
  - Section 4, lines 1431–1456 (`(4.7)` even extension and Cauchy uniqueness).
-/

public section

noncomputable section

namespace Papers.arxiv_2407_12205

open Filter Matrix MeasureTheory Set Topology
open scoped ContDiff

/-! ### 1. Characteristic Light-Cone Domains and Even Extensions -/

section Domains

/-- Closed characteristic light-cone triangle with initial base `{x₀} × [a, b]` and height `δ`. -/
def hyperbolicTriangle (x₀ a b δ : ℝ) : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ |
    x₀ ≤ p.1 ∧ p.1 ≤ x₀ + δ ∧ a + (p.1 - x₀) ≤ p.2 ∧ p.2 ≤ b - (p.1 - x₀) }

/-- Open interior of `hyperbolicTriangle x₀ a b δ`. -/
def hyperbolicTriangleOpen (x₀ a b δ : ℝ) : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ |
    x₀ < p.1 ∧ p.1 < x₀ + δ ∧ a + (p.1 - x₀) < p.2 ∧ p.2 < b - (p.1 - x₀) }

/-- Section 3 half-triangle `{ (x, y) : 0 ≤ y ≤ x, x + y ≤ ℓ }`. -/
def halfOmegaClosed (ℓ : ℝ) : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 + p.2 ≤ ℓ }

/-- Section 4 symmetric cone domain `{ (x, y) : |y| ≤ x ≤ ℓ₀ }`. -/
def evenOmegaClosed (ℓ₀ : ℝ) : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ | |p.2| ≤ p.1 ∧ p.1 ≤ ℓ₀ }

/-- Even extension in `y` of a matrix kernel `K(x, y)` to `K(x, |y|)`. -/
def evenExtendMatrix {N : ℕ} (K : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ) (x y : ℝ) :
    Matrix (Fin N) (Fin N) ℂ := K x |y|

/-- Even extension in `y` of a matrix potential `P(y)` to `P(|y|)`. -/
def evenExtendPot {N : ℕ} (P : ℝ → Matrix (Fin N) (Fin N) ℂ) (y : ℝ) :
    Matrix (Fin N) (Fin N) ℂ := P |y|

theorem hyperbolicTriangle_def (x₀ a b δ : ℝ) :
    hyperbolicTriangle x₀ a b δ =
      { p : ℝ × ℝ |
        x₀ ≤ p.1 ∧ p.1 ≤ x₀ + δ ∧ a + (p.1 - x₀) ≤ p.2 ∧ p.2 ≤ b - (p.1 - x₀) } := by rfl

@[simp]
theorem mem_hyperbolicTriangle_iff {x₀ a b δ : ℝ} {p : ℝ × ℝ} :
    p ∈ hyperbolicTriangle x₀ a b δ ↔
      x₀ ≤ p.1 ∧ p.1 ≤ x₀ + δ ∧ a + (p.1 - x₀) ≤ p.2 ∧ p.2 ≤ b - (p.1 - x₀) := by rfl

@[simp]
theorem mem_hyperbolicTriangleOpen_iff {x₀ a b δ : ℝ} {p : ℝ × ℝ} :
    p ∈ hyperbolicTriangleOpen x₀ a b δ ↔
      x₀ < p.1 ∧ p.1 < x₀ + δ ∧ a + (p.1 - x₀) < p.2 ∧ p.2 < b - (p.1 - x₀) := by rfl

theorem halfOmegaClosed_def (ℓ : ℝ) :
    halfOmegaClosed ℓ = { p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 + p.2 ≤ ℓ } := by rfl

@[simp]
theorem mem_halfOmegaClosed_iff {ℓ : ℝ} {p : ℝ × ℝ} :
    p ∈ halfOmegaClosed ℓ ↔ 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 + p.2 ≤ ℓ := by rfl

theorem evenOmegaClosed_def (ℓ₀ : ℝ) :
    evenOmegaClosed ℓ₀ = { p : ℝ × ℝ | |p.2| ≤ p.1 ∧ p.1 ≤ ℓ₀ } := by rfl

@[simp]
theorem mem_evenOmegaClosed_iff {ℓ₀ : ℝ} {p : ℝ × ℝ} :
    p ∈ evenOmegaClosed ℓ₀ ↔ |p.2| ≤ p.1 ∧ p.1 ≤ ℓ₀ := by rfl

theorem evenExtendMatrix_def {N : ℕ} (K : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ) (x y : ℝ) :
    evenExtendMatrix K x y = K x |y| := by rfl

@[simp]
theorem evenExtendMatrix_apply {N : ℕ} (K : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ) (x y : ℝ) :
    evenExtendMatrix K x y = K x |y| := by rfl

theorem evenExtendPot_def {N : ℕ} (P : ℝ → Matrix (Fin N) (Fin N) ℂ) (y : ℝ) :
    evenExtendPot P y = P |y| := by rfl

@[simp]
theorem evenExtendPot_apply {N : ℕ} (P : ℝ → Matrix (Fin N) (Fin N) ℂ) (y : ℝ) :
    evenExtendPot P y = P |y| := by rfl

theorem hyperbolicTriangle_subset_evenOmegaClosed {x₀ ℓ₀ δ : ℝ} (hδ_le : δ ≤ ℓ₀ - x₀) :
    hyperbolicTriangle x₀ (-x₀) x₀ δ ⊆ evenOmegaClosed ℓ₀ := by
  intro p hp; rw [mem_hyperbolicTriangle_iff] at hp
  exact mem_evenOmegaClosed_iff.mpr ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩

private lemma isOpen_hyperbolicTriangleOpen (x₀ a b δ : ℝ) :
    IsOpen (hyperbolicTriangleOpen x₀ a b δ) := by
  have h : hyperbolicTriangleOpen x₀ a b δ = { p : ℝ × ℝ | x₀ < p.1 } ∩
      { p : ℝ × ℝ | p.1 < x₀ + δ } ∩ { p : ℝ × ℝ | a + (p.1 - x₀) < p.2 } ∩
      { p : ℝ × ℝ | p.2 < b - (p.1 - x₀) } := by ext p; simp [and_assoc]
  rw [h]
  exact (((isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_fst continuous_const)).inter (isOpen_lt
    (continuous_const.add (continuous_fst.sub continuous_const)) continuous_snd)).inter
    (isOpen_lt continuous_snd (continuous_const.sub (continuous_fst.sub continuous_const)))

private lemma isClosed_hyperbolicTriangle (x₀ a b δ : ℝ) :
    IsClosed (hyperbolicTriangle x₀ a b δ) := by
  have h : hyperbolicTriangle x₀ a b δ = { p : ℝ × ℝ | x₀ ≤ p.1 } ∩
      { p : ℝ × ℝ | p.1 ≤ x₀ + δ } ∩ { p : ℝ × ℝ | a + (p.1 - x₀) ≤ p.2 } ∩
      { p : ℝ × ℝ | p.2 ≤ b - (p.1 - x₀) } := by ext p; simp [and_assoc]
  rw [h]
  exact (((isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_fst continuous_const)).inter (isClosed_le
    (continuous_const.add (continuous_fst.sub continuous_const)) continuous_snd)).inter
    (isClosed_le continuous_snd (continuous_const.sub (continuous_fst.sub continuous_const)))

private lemma convex_hyperbolicTriangle (x₀ a b δ : ℝ) :
    Convex ℝ (hyperbolicTriangle x₀ a b δ) := fun p hp q hq u v hu hv huv ↦ by
  rw [mem_hyperbolicTriangle_iff] at hp hq ⊢
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← mul_one x₀, ← huv]; nlinarith [hp.1, hq.1]
  · rw [← mul_one (x₀ + δ), ← huv]; nlinarith [hp.2.1, hq.2.1]
  · have : a + (u * p.1 + v * q.1 - x₀) = u * (a + (p.1 - x₀)) + v * (a + (q.1 - x₀)) := by
      linear_combination (a - x₀) * huv.symm
    nlinarith [hp.2.2.1, hq.2.2.1]
  · have : b - (u * p.1 + v * q.1 - x₀) = u * (b - (p.1 - x₀)) + v * (b - (q.1 - x₀)) := by
      linear_combination (b + x₀) * huv.symm
    nlinarith [hp.2.2.2, hq.2.2.2]

private lemma closure_hyperbolicTriangleOpen {x₀ a b δ : ℝ} (hδ : 0 < δ) (hδab : 2 * δ ≤ b - a) :
    closure (hyperbolicTriangleOpen x₀ a b δ) = hyperbolicTriangle x₀ a b δ := by
  refine subset_antisymm ((isClosed_hyperbolicTriangle x₀ a b δ).closure_subset_iff.mpr
    fun _ h ↦ mem_hyperbolicTriangle_iff.mpr ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩)
    fun p hp ↦ ?_
  rw [mem_hyperbolicTriangle_iff] at hp
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let p₀ : ℝ × ℝ := (x₀ + δ / 2, (a + b) / 2)
  let seq : ℕ → ℝ × ℝ := fun n ↦ (1 - t n) • p + t n • p₀
  have ht : Tendsto t atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend : Tendsto seq atTop (𝓝 p) := by
    simpa [seq] using
      ((tendsto_const_nhds (x := (1 : ℝ)).sub ht).smul_const p).add (ht.smul_const p₀)
  refine mem_closure_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
  have htp : 0 < t n := by positivity
  have ht1 : 0 ≤ 1 - t n := sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))
  have h1 : (1 - t n) * p.1 + t n * p₀.1 - x₀ =
      (1 - t n) * (p.1 - x₀) + t n * (δ / 2) := by simp [p₀]; ring
  have h2 : (1 - t n) * p.2 + t n * p₀.2 - (a + ((1 - t n) * p.1 + t n * p₀.1 - x₀)) =
      (1 - t n) * (p.2 - (a + (p.1 - x₀))) + t n * ((b - a - δ) / 2) := by simp [p₀]; ring
  have h3 : (b - ((1 - t n) * p.1 + t n * p₀.1 - x₀)) - ((1 - t n) * p.2 + t n * p₀.2) =
      (1 - t n) * (b - (p.1 - x₀) - p.2) + t n * ((b - a - δ) / 2) := by simp [p₀]; ring
  rw [mem_hyperbolicTriangleOpen_iff]
  simp only [seq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hbad : 0 < (b - a - δ) / 2 := by linarith
  refine ⟨by nlinarith [hp.1], ?_, by nlinarith [hp.2.2.1], by nlinarith [hp.2.2.2]⟩
  have h4 : x₀ + δ - ((1 - t n) * p.1 + t n * p₀.1) =
      (1 - t n) * (x₀ + δ - p.1) + t n * (δ / 2) := by simp [p₀]; ring
  nlinarith [hp.2.1]

end Domains

/-! ### 2. Characteristic Cauchy Triangle Uniqueness -/

section CauchyTriangle

private def fromCharCLM : ℝ × ℝ →L[ℝ] ℝ × ℝ where
  toLinearMap :=
    { toFun := fun p ↦ (p.1 + p.2, p.1 - p.2)
      map_add' := fun p q ↦ by ext <;> simp <;> ring
      map_smul' := fun c p ↦ by ext <;> simp <;> ring }
  cont := (continuous_fst.add continuous_snd).prodMk (continuous_fst.sub continuous_snd)

private lemma fromCharCLM_eq (q : ℝ × ℝ) : fromCharCLM q = fromChar q :=
  (fromChar_apply q.1 q.2).symm

private lemma deriv_deriv_fst_eq_fderiv {f : ℝ × ℝ → ℂ} {x y : ℝ} (hf : ContDiffAt ℝ 2 f (x, y)) :
    deriv (deriv (fun ξ ↦ f (ξ, y))) x = fderiv ℝ (fderiv ℝ f) (x, y) (1, 0) (1, 0) := by
  have hev : ∀ᶠ ξ in 𝓝 x, ContDiffAt ℝ 2 f (ξ, y) :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto (hf.eventually (by simp))
  have hd1 : ∀ᶠ ξ in 𝓝 x, deriv (fun ξ' ↦ f (ξ', y)) ξ = fderiv ℝ f (ξ, y) (1, 0) := by
    filter_upwards [hev] with ξ hξ
    exact ((hξ.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt ξ
      (HasDerivAt.prodMk (hasDerivAt_id ξ) (hasDerivAt_const ξ y))).deriv
  rw [Filter.EventuallyEq.deriv_eq hd1]
  have hdf := ((hf.fderiv_right le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hc := (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (x, y) hdf
  exact (hc.comp_hasDerivAt x (HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x y))).deriv

private lemma deriv_deriv_snd_eq_fderiv {f : ℝ × ℝ → ℂ} {x y : ℝ} (hf : ContDiffAt ℝ 2 f (x, y)) :
    deriv (deriv (fun η ↦ f (x, η))) y = fderiv ℝ (fderiv ℝ f) (x, y) (0, 1) (0, 1) := by
  have hev : ∀ᶠ η in 𝓝 y, ContDiffAt ℝ 2 f (x, η) :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto (hf.eventually (by simp))
  have hd1 : ∀ᶠ η in 𝓝 y, deriv (fun η' ↦ f (x, η')) η = fderiv ℝ f (x, η) (0, 1) := by
    filter_upwards [hev] with η hη
    exact ((hη.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt η
      (HasDerivAt.prodMk (hasDerivAt_const η x) (hasDerivAt_id η))).deriv
  rw [Filter.EventuallyEq.deriv_eq hd1]
  have hdf := ((hf.fderiv_right le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hc := (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (x, y) hdf
  exact (hc.comp_hasDerivAt y (HasDerivAt.prodMk (hasDerivAt_const y x) (hasDerivAt_id y))).deriv

private lemma hasDerivWithinAt_unique_val {f : ℝ → ℂ} {a b : ℂ} {s : Set ℝ} {x : ℝ}
    (hs : UniqueDiffWithinAt ℝ s x) (ha : HasDerivWithinAt f a s x)
    (hb : HasDerivWithinAt f b s x) : a = b :=
  (ha.derivWithin hs).symm.trans (hb.derivWithin hs)

private lemma integral_exp_shift_le {lam x₀ ξ a b : ℝ} (hlam : 0 < lam) :
    ∫ t in a..b, Real.exp (lam * (ξ + t - x₀)) ≤ Real.exp (lam * (ξ + b - x₀)) / lam := by
  have hderiv : ∀ t ∈ uIcc a b, HasDerivAt (fun s ↦ Real.exp (lam * (ξ + s - x₀)) / lam)
      (Real.exp (lam * (ξ + t - x₀))) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun s ↦ lam * (ξ + s - x₀)) lam t := by
      simpa using (((hasDerivAt_id t).const_add ξ).sub_const x₀).const_mul lam
    simpa [mul_div_cancel_right₀ _ hlam.ne'] using hlin.exp.div_const lam
  have hint : IntervalIntegrable (fun t ↦ Real.exp (lam * (ξ + t - x₀))) volume a b :=
    (Real.continuous_exp.comp (continuous_const.mul
      ((continuous_const.add continuous_id).sub continuous_const))).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  linarith [div_nonneg (Real.exp_pos (lam * (ξ + a - x₀))).le hlam.le]

/-- Uniqueness on `hyperbolicTriangle x₀ a b δ` for a `C²` matrix solution to
`∂_x^2 U - ∂_y^2 U = Q(x) U - U P(y)` with zero Cauchy data at `x = x₀`. -/
theorem hyperbolic_cauchy_triangle_uniqueness {N : ℕ} {x₀ a b δ : ℝ} (hδ : 0 < δ)
    (hδab : 2 * δ ≤ b - a) {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hQ : ∀ i j : Fin N, ContinuousOn (fun x ↦ Q x i j) (Icc x₀ (x₀ + δ)))
    (hP : ∀ i j : Fin N, ContinuousOn (fun y ↦ P y i j) (Icc a b))
    {U : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hU : ∀ i j : Fin N, ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ U p.1 p.2 i j)
      (hyperbolicTriangle x₀ a b δ))
    (hPDE : ∀ x y : ℝ, x₀ < x → x < x₀ + δ → a + (x - x₀) < y → y < b - (x - x₀) →
      ∀ i j : Fin N,
        deriv (deriv (fun ξ ↦ U ξ y i j)) x - deriv (deriv (fun η ↦ U x η i j)) y =
          (Q x * U x y - U x y * P y) i j)
    (hU₀ : ∀ y ∈ Icc a b, U x₀ y = 0)
    (hUx₀ : ∀ y ∈ Ioo a b, ∀ i j : Fin N, HasDerivWithinAt (fun x ↦ U x y i j) 0 (Ici x₀) x₀) :
    ∀ p ∈ hyperbolicTriangle x₀ a b δ, U p.1 p.2 = 0 := by
  let T := hyperbolicTriangle x₀ a b δ
  let To := hyperbolicTriangleOpen x₀ a b δ
  let C : Set (ℝ × ℝ) := fromChar ⁻¹' T
  let Co : Set (ℝ × ℝ) := fromChar ⁻¹' To
  have hCo_open : IsOpen Co := (isOpen_hyperbolicTriangleOpen x₀ a b δ).preimage continuous_fromChar
  have hCo_sub : Co ⊆ C := preimage_mono fun _ h ↦
    mem_hyperbolicTriangle_iff.mpr ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩
  have hC_closed : IsClosed C := (isClosed_hyperbolicTriangle x₀ a b δ).preimage continuous_fromChar
  have hC_udiff : UniqueDiffOn ℝ C := by
    have hlin : C = fromCharCLM ⁻¹' T := by ext q; simp [C, fromCharCLM_eq]
    refine uniqueDiffOn_convex
      (hlin ▸ (convex_hyperbolicTriangle x₀ a b δ).linear_preimage fromCharCLM.toLinearMap)
      ⟨toChar (x₀ + δ / 2, (a + b) / 2), interior_maximal hCo_sub hCo_open ?_⟩
    rw [Set.mem_preimage, fromChar_toChar, mem_hyperbolicTriangleOpen_iff]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hC_closure : C ⊆ closure Co := fun q hq ↦ by
    have hp : fromChar q ∈ closure To := by rw [closure_hyperbolicTriangleOpen hδ hδab]; exact hq
    have hm := image_closure_subset_closure_image continuous_toChar (mem_image_of_mem toChar hp)
    rw [toChar_fromChar] at hm
    exact closure_mono (by rintro _ ⟨p, hp', rfl⟩; simpa [Co, fromChar_toChar] using hp') hm
  have hC_compact : IsCompact C := by
    refine ((isCompact_Icc (a := (x₀ + a) / 2) (b := (x₀ + b) / 2)).prod
      (isCompact_Icc (a := (x₀ - b) / 2) (b := (x₀ - a) / 2))).of_isClosed_subset hC_closed
      fun q hq ↦ ?_
    have hq' : fromChar q ∈ T := hq
    rw [mem_hyperbolicTriangle_iff, fromChar_apply] at hq'
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let V : Fin N → Fin N → ℝ × ℝ → ℂ := fun i j q ↦ U (q.1 + q.2) (q.1 - q.2) i j
  have hV_cd : ∀ i j, ContDiffOn ℝ 2 (V i j) C := fun i j ↦
    (hU i j).comp fromCharCLM.contDiff.contDiffOn fun q hq ↦ by rw [fromCharCLM_eq]; exact hq
  let Vξ : Fin N → Fin N → ℝ × ℝ → ℂ := fun i j q ↦ fderivWithin ℝ (V i j) C q (1, 0)
  have hVξ_cont : ∀ i j, ContinuousOn (Vξ i j) C := fun i j ↦ by
    have h2 : (2 : ℕ∞ω) = 1 + 1 := by norm_num
    exact (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
      ((contDiffOn_succ_iff_fderivWithin hC_udiff).mp (h2 ▸ hV_cd i j)).2.2.continuousOn
  have hVξ_init : ∀ i j, ∀ ξ, (x₀ + a) / 2 < ξ → ξ < (x₀ + b) / 2 → Vξ i j (ξ, x₀ - ξ) = 0 := by
    intro i j ξ hξa hξb
    let y : ℝ := 2 * ξ - x₀
    have hy : y ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hp_mem : (x₀, y) ∈ T := mem_hyperbolicTriangle_iff.mpr
      ⟨le_rfl, by linarith, by linarith [hy.1], by linarith [hy.2]⟩
    have hDf := ((hU i j).differentiableOn (by norm_num) (x₀, y) hp_mem).hasFDerivWithinAt
    have hdy := hDf.comp_hasDerivWithinAt y
      ((HasDerivAt.prodMk (hasDerivAt_const y x₀) (hasDerivAt_id y)).hasDerivWithinAt
        (s := Icc a b))
      fun t ht ↦ mem_hyperbolicTriangle_iff.mpr
        ⟨le_rfl, by linarith, by linarith [ht.1], by linarith [ht.2]⟩
    have hdy0 : HasDerivWithinAt (fun t ↦ U x₀ t i j) 0 (Icc a b) y :=
      (hasDerivWithinAt_const y (Icc a b) (0 : ℂ)).congr
        (fun t ht ↦ by simp [hU₀ t ht]) (by simp [hU₀ y (Ioo_subset_Icc_self hy)])
    have hfy_zero := hasDerivWithinAt_unique_val
      (uniqueDiffOn_Icc (by linarith [hy.1, hy.2]) y (Ioo_subset_Icc_self hy)) hdy hdy0
    let r : ℝ := min δ (min (y - a) (b - y))
    have hr : 0 < r := lt_min hδ (lt_min (by linarith [hy.1]) (by linarith [hy.2]))
    have hr1 : r ≤ δ := min_le_left _ _
    have hr2 : r ≤ y - a := (min_le_right _ _).trans (min_le_left _ _)
    have hr3 : r ≤ b - y := (min_le_right _ _).trans (min_le_right _ _)
    have hdx := hDf.comp_hasDerivWithinAt x₀
      ((HasDerivAt.prodMk (hasDerivAt_id x₀) (hasDerivAt_const x₀ y)).hasDerivWithinAt
        (s := Icc x₀ (x₀ + r)))
      fun t ht ↦ by
        dsimp only [id_eq]
        exact mem_hyperbolicTriangle_iff.mpr ⟨ht.1, ht.2.trans (by linarith),
          by linarith [ht.2, hr2], by linarith [ht.2, hr3]⟩
    have hfx_zero := hasDerivWithinAt_unique_val
      (uniqueDiffOn_Icc (by linarith) x₀ ⟨le_rfl, by linarith⟩) hdx
      ((hUx₀ y hy i j).mono fun _ ht ↦ ht.1)
    have hDf_zero : fderivWithin ℝ (fun p ↦ U p.1 p.2 i j) T (x₀, y) = 0 := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      dsimp only [T]
      rw [hv, map_add, map_smul, map_smul, hfx_zero, hfy_zero, smul_zero, smul_zero, add_zero]
      simp
    have hq_mem : (ξ, x₀ - ξ) ∈ C := by
      rw [Set.mem_preimage, fromChar_apply]
      simpa [show ξ + (x₀ - ξ) = x₀ by ring, show ξ - (x₀ - ξ) = y by ring] using hp_mem
    have hDf0 : HasFDerivWithinAt (fun p ↦ U p.1 p.2 i j) 0 T (x₀, y) := hDf_zero ▸ hDf
    have hV_deriv0 : HasFDerivWithinAt (V i j) (0 : ℝ × ℝ →L[ℝ] ℂ) C (ξ, x₀ - ξ) := by
      have hpt : fromCharCLM (ξ, x₀ - ξ) = (x₀, y) := by
        ext <;> simp [fromCharCLM, y]; ring
      rw [← hpt] at hDf0
      have hc := hDf0.comp (ξ, x₀ - ξ) (fromCharCLM.hasFDerivAt.hasFDerivWithinAt (s := C))
        fun q hq ↦ by rw [fromCharCLM_eq]; exact hq
      rwa [ContinuousLinearMap.zero_comp] at hc
    change fderivWithin ℝ (V i j) C (ξ, x₀ - ξ) (1, 0) = 0
    rw [hV_deriv0.fderivWithin (hC_udiff (ξ, x₀ - ξ) hq_mem)]; simp
  let G : Fin N → Fin N → ℝ → ℝ → ℂ := fun i j ξ η ↦
    (Q (ξ + η) * U (ξ + η) (ξ - η) - U (ξ + η) (ξ - η) * P (ξ - η)) i j
  have hV_xi_deriv : ∀ i j, ∀ q ∈ Co, HasDerivAt (fun ξ' ↦ V i j (ξ', q.2)) (Vξ i j q) q.1 :=
    fun i j q hq ↦ by
      have hVat := (hV_cd i j).contDiffAt (mem_of_superset (hCo_open.mem_nhds hq) hCo_sub)
      have heq : Vξ i j q = fderiv ℝ (V i j) q (1, 0) := by
        dsimp only [Vξ]
        rw [fderivWithin_of_mem_nhds (mem_of_superset (hCo_open.mem_nhds hq) hCo_sub)]
      rw [heq]
      exact (hVat.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt q.1
        (HasDerivAt.prodMk (hasDerivAt_id q.1) (hasDerivAt_const q.1 q.2))
  have hVξ_eta_deriv : ∀ i j, ∀ q ∈ Co,
      HasDerivAt (fun η' ↦ Vξ i j (q.1, η')) (G i j q.1 q.2) q.2 := fun i j q hq ↦ by
    let p : ℝ × ℝ := (q.1 + q.2, q.1 - q.2)
    have hp_open : p ∈ To := by
      have hq' : fromChar (q.1, q.2) ∈ To := (Prod.eta q).symm ▸ hq
      rwa [fromChar_apply] at hq'
    have hp_nhds : T ∈ 𝓝 p := mem_of_superset ((isOpen_hyperbolicTriangleOpen x₀ a b δ).mem_nhds
      hp_open) fun _ h ↦ mem_hyperbolicTriangle_iff.mpr ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩
    have hUat := (hU i j).contDiffAt hp_nhds
    have hVξ_ev : (fun η' ↦ Vξ i j (q.1, η')) =ᶠ[𝓝 q.2]
        fun η' ↦ fderiv ℝ (fun p' ↦ U p'.1 p'.2 i j) (q.1 + η', q.1 - η') (1, 1) := by
      have hη_nhds : ∀ᶠ η' in 𝓝 q.2, (q.1, η') ∈ Co :=
        (continuous_const.prodMk continuous_id).continuousAt.tendsto (hCo_open.mem_nhds hq)
      filter_upwards [hη_nhds] with η' hη'
      have hT' : T ∈ 𝓝 (q.1 + η', q.1 - η') := by
        simpa [fromChar_apply] using mem_of_superset
          ((isOpen_hyperbolicTriangleOpen x₀ a b δ).mem_nhds hη')
          fun _ h ↦ mem_hyperbolicTriangle_iff.mpr ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩
      dsimp only [Vξ]
      rw [fderivWithin_of_mem_nhds (mem_of_superset (hCo_open.mem_nhds hη') hCo_sub)]
      have hU' := (((hU i j).contDiffAt hT').differentiableAt two_ne_zero).hasFDerivAt
      change fderiv ℝ ((fun p' ↦ U p'.1 p'.2 i j) ∘ fromCharCLM) (q.1, η') (1, 0) = _
      rw [(hU'.comp (q.1, η') fromCharCLM.hasFDerivAt).fderiv]
      simp [fromCharCLM]
    have hclm := (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (1 : ℝ))).hasFDerivAt.comp p
      ((hUat.fderiv_right le_rfl).differentiableAt one_ne_zero).hasFDerivAt
    have hD_rhs := hclm.comp_hasDerivAt q.2 (HasDerivAt.prodMk
      ((hasDerivAt_const q.2 q.1).add (hasDerivAt_id q.2))
      ((hasDerivAt_const q.2 q.1).sub (hasDerivAt_id q.2)))
    have hsymm := (hUat.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
    have hsplit : fderiv ℝ (fderiv ℝ (fun p' ↦ U p'.1 p'.2 i j)) p (1, -1) (1, 1) =
        fderiv ℝ (fderiv ℝ (fun p' ↦ U p'.1 p'.2 i j)) p (1, 0) (1, 0) -
        fderiv ℝ (fderiv ℝ (fun p' ↦ U p'.1 p'.2 i j)) p (0, 1) (0, 1) := by
      have hv1 : ((1 : ℝ), (-1 : ℝ)) = ((1 : ℝ), (0 : ℝ)) - ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      have hv2 : ((1 : ℝ), (1 : ℝ)) = ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hv1, hv2, map_sub, sub_apply, map_add, map_add, hsymm]; abel
    have hPDE_eq : fderiv ℝ (fderiv ℝ (fun p' ↦ U p'.1 p'.2 i j)) p (1, 0) (1, 0) -
        fderiv ℝ (fderiv ℝ (fun p' ↦ U p'.1 p'.2 i j)) p (0, 1) (0, 1) = G i j q.1 q.2 := by
      rw [← deriv_deriv_fst_eq_fderiv hUat, ← deriv_deriv_snd_eq_fderiv hUat]
      rw [mem_hyperbolicTriangleOpen_iff] at hp_open
      simpa [G, p] using hPDE p.1 p.2 hp_open.1 hp_open.2.1 hp_open.2.2.1 hp_open.2.2.2 i j
    have hlin' : ((0 : ℝ) + 1, (0 : ℝ) - 1) = (1, -1) := by ext <;> simp
    rw [hlin', ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      hsplit, hPDE_eq] at hD_rhs
    exact hD_rhs.congr_of_eventuallyEq hVξ_ev
  have hG_cont : ∀ i j, ContinuousOn (fun q : ℝ × ℝ ↦ G i j q.1 q.2) C := fun i j ↦ by
    have hQc : ∀ r s, ContinuousOn (fun q : ℝ × ℝ ↦ Q (q.1 + q.2) r s) C := fun r s ↦
      (hQ r s).comp (continuous_fst.add continuous_snd).continuousOn fun q hq ↦ by
        have hq' : fromChar q ∈ T := hq; rw [mem_hyperbolicTriangle_iff, fromChar_apply] at hq'
        exact ⟨hq'.1, hq'.2.1⟩
    have hPc : ∀ r s, ContinuousOn (fun q : ℝ × ℝ ↦ P (q.1 - q.2) r s) C := fun r s ↦
      (hP r s).comp (continuous_fst.sub continuous_snd).continuousOn fun q hq ↦ by
        have hq' : fromChar q ∈ T := hq; rw [mem_hyperbolicTriangle_iff, fromChar_apply] at hq'
        exact ⟨by linarith [hq'.1, hq'.2.2.1], by linarith [hq'.1, hq'.2.2.2]⟩
    have hL := continuousOn_finsetSum Finset.univ fun k _ ↦ (hQc i k).mul (hV_cd k j).continuousOn
    have hR := continuousOn_finsetSum Finset.univ fun k _ ↦ (hV_cd i k).continuousOn.mul (hPc k j)
    exact (hL.sub hR).congr fun q _ ↦ by simp [G, V, Matrix.sub_apply, Matrix.mul_apply]
  have hV_int : ∀ i j, ∀ q ∈ Co,
      V i j q = ∫ ξ' in (x₀ - q.2)..q.1, ∫ η' in (x₀ - ξ')..q.2, G i j ξ' η' := by
    intro i j q hq
    have hq' : fromChar q ∈ To := hq; rw [mem_hyperbolicTriangleOpen_iff, fromChar_apply] at hq'
    rcases hq' with ⟨h1, h2, h3, h4⟩
    have hV_sub : V i j (x₀ - q.2, q.2) = 0 := by
      have hy : x₀ - 2 * q.2 ∈ Icc a b := ⟨by linarith, by linarith⟩
      simpa [V, show (x₀ - q.2) + q.2 = x₀ by ring, show (x₀ - q.2) - q.2 = x₀ - 2 * q.2 by ring]
        using congrFun (congrFun (hU₀ (x₀ - 2 * q.2) hy) i) j
    have hmem1 : ∀ ξ' ∈ Icc (x₀ - q.2) q.1, (ξ', q.2) ∈ C := fun ξ' hξ' ↦ by
      rw [Set.mem_preimage, fromChar_apply, mem_hyperbolicTriangle_iff]
      exact ⟨by linarith [hξ'.1], by linarith [hξ'.2, h2],
        by linarith [h3], by linarith [hξ'.2, h4]⟩
    have houter : V i j q = ∫ ξ' in (x₀ - q.2)..q.1, Vξ i j (ξ', q.2) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
        ((hV_cd i j).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          fun ξ' hξ' ↦ hmem1 ξ' hξ')
        (fun ξ' hξ' ↦ hV_xi_deriv i j (ξ', q.2) (by
          rw [Set.mem_preimage, fromChar_apply, mem_hyperbolicTriangleOpen_iff]
          exact ⟨by linarith [hξ'.1], by linarith [hξ'.2, h2],
            by linarith [h3], by linarith [hξ'.2, h4]⟩))
        (((hVξ_cont i j).comp (continuous_id.prodMk continuous_const).continuousOn fun ξ' hξ' ↦
          hmem1 ξ' ((uIcc_of_le (by linarith : x₀ - q.2 ≤ q.1)) ▸ hξ')).intervalIntegrable)
      dsimp only [Function.comp_def, id_eq] at hftc
      rw [hV_sub, sub_zero] at hftc; exact hftc.symm
    rw [houter]
    refine intervalIntegral.integral_congr fun ξ' hξ' ↦ ?_
    rw [uIcc_of_le (by linarith : x₀ - q.2 ≤ q.1)] at hξ'
    have hmem2 : ∀ η' ∈ Icc (x₀ - ξ') q.2, (ξ', η') ∈ C := fun η' hη' ↦ by
      rw [Set.mem_preimage, fromChar_apply, mem_hyperbolicTriangle_iff]
      exact ⟨by linarith [hη'.1], by linarith [hη'.2, hξ'.2, h2],
        by linarith [hη'.2, h3], by linarith [hξ'.2, h4]⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith [hξ'.1])
      ((hVξ_cont i j).comp (continuous_const.prodMk continuous_id).continuousOn
        fun η' hη' ↦ hmem2 η' hη')
      (fun η' hη' ↦ hVξ_eta_deriv i j (ξ', η') (by
        rw [Set.mem_preimage, fromChar_apply, mem_hyperbolicTriangleOpen_iff]
        exact ⟨by linarith [hη'.1], by linarith [hη'.2, hξ'.2, h2],
          by linarith [hη'.2, h3], by linarith [hξ'.2, h4]⟩))
      (((hG_cont i j).comp (continuous_const.prodMk continuous_id).continuousOn fun η' hη' ↦
        hmem2 η' ((uIcc_of_le (by linarith [hξ'.1] : x₀ - ξ' ≤ q.2)) ▸ hη')).intervalIntegrable)
    dsimp only [Function.comp_def, id_eq] at hftc
    rw [hVξ_init i j ξ' (by linarith [hξ'.1, h3]) (by linarith [hξ'.2, h4]), sub_zero] at hftc
    exact hftc.symm
  let sQ : Fin N → Fin N → ℝ := fun r s ↦ sSup ((fun x ↦ ‖Q x r s‖) '' Icc x₀ (x₀ + δ))
  let sP : Fin N → Fin N → ℝ := fun r s ↦ sSup ((fun y ↦ ‖P y r s‖) '' Icc a b)
  let M_Q : ℝ := ∑ r : Fin N, ∑ s : Fin N, sQ r s
  let M_P : ℝ := ∑ r : Fin N, ∑ s : Fin N, sP r s
  let M : ℝ := M_Q + M_P
  let lam : ℝ := 2 * ((N : ℝ) ^ 2 + 1) * M + 1
  have hsQ_nn : ∀ r s, 0 ≤ sQ r s := fun _ _ ↦
    Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)
  have hsP_nn : ∀ r s, 0 ≤ sP r s := fun _ _ ↦
    Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)
  have hM_nn : 0 ≤ M := add_nonneg
    (Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦ hsQ_nn r s)
    (Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦ hsP_nn r s)
  have hlam : 0 < lam := by positivity
  have hQ_sum : ∀ i, ∀ x ∈ Icc x₀ (x₀ + δ), ∑ k : Fin N, ‖Q x i k‖ ≤ M_Q := fun i x hx ↦
    (Finset.sum_le_sum fun k _ ↦ le_csSup
      (isCompact_Icc.image_of_continuousOn (hQ i k).norm).bddAbove (mem_image_of_mem _ hx)).trans
      (Finset.single_le_sum (f := fun r ↦ ∑ k, sQ r k)
        (fun r _ ↦ Finset.sum_nonneg fun k _ ↦ hsQ_nn r k) (Finset.mem_univ i))
  have hP_sum : ∀ j, ∀ y ∈ Icc a b, ∑ k : Fin N, ‖P y k j‖ ≤ M_P := fun j y hy ↦ by
    calc ∑ k, ‖P y k j‖ ≤ ∑ k, sP k j := Finset.sum_le_sum fun k _ ↦ le_csSup
            (isCompact_Icc.image_of_continuousOn (hP k j).norm).bddAbove (mem_image_of_mem _ hy)
      _ ≤ ∑ s, ∑ k, sP k s := Finset.single_le_sum (f := fun s ↦ ∑ k, sP k s)
            (fun s _ ↦ Finset.sum_nonneg fun k _ ↦ hsP_nn k s) (Finset.mem_univ j)
      _ = M_P := Finset.sum_comm
  let W : Fin N → Fin N → ℝ × ℝ → ℝ := fun i j q ↦ Real.exp (-lam * (q.1 + q.2 - x₀)) * ‖V i j q‖
  let Wsum : ℝ × ℝ → ℝ := fun q ↦ ∑ i : Fin N, ∑ j : Fin N, W i j q
  have hW_nn : ∀ i j q, 0 ≤ W i j q := fun _ _ _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hWsum_cont : ContinuousOn Wsum C :=
    continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_finsetSum Finset.univ fun j _ ↦
      ((Real.continuous_exp.comp (continuous_const.mul
        ((continuous_fst.add continuous_snd).sub continuous_const))).continuousOn).mul
        (hV_cd i j).continuousOn.norm
  have hWsum_bdd : BddAbove (Wsum '' C) := (hC_compact.image_of_continuousOn hWsum_cont).bddAbove
  have hWsum_ne : (Wsum '' C).Nonempty := ⟨Wsum (toChar (x₀, a)), toChar (x₀, a), by
    rw [Set.mem_preimage, fromChar_toChar, mem_hyperbolicTriangle_iff]
    exact ⟨le_rfl, by linarith, by linarith, by linarith⟩, rfl⟩
  let S : ℝ := sSup (Wsum '' C)
  have hS_nn : 0 ≤ S := Real.sSup_nonneg (by
    rintro _ ⟨q, _, rfl⟩
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hW_nn i j q)
  have hV_le_S : ∀ i j, ∀ q ∈ C, ‖V i j q‖ ≤ S * Real.exp (lam * (q.1 + q.2 - x₀)) :=
    fun i j q hq ↦ by
      have hWq : W i j q ≤ S :=
        ((Finset.single_le_sum (fun s _ ↦ hW_nn i s q) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun s _ ↦ hW_nn r s q)
            (Finset.mem_univ i))).trans (le_csSup hWsum_bdd (mem_image_of_mem _ hq))
      calc ‖V i j q‖ = Real.exp (lam * (q.1 + q.2 - x₀)) * W i j q := by
            simp only [W, ← mul_assoc, ← Real.exp_add]; simp
        _ ≤ Real.exp (lam * (q.1 + q.2 - x₀)) * S :=
            mul_le_mul_of_nonneg_left hWq (Real.exp_pos _).le
        _ = S * Real.exp (lam * (q.1 + q.2 - x₀)) := mul_comm _ _
  have hW_open_le : ∀ i j, ∀ q ∈ Co, W i j q ≤ (1 / (2 * ((N : ℝ) ^ 2 + 1))) * S := by
    intro i j q hq
    have hq' : fromChar q ∈ To := hq; rw [mem_hyperbolicTriangleOpen_iff, fromChar_apply] at hq'
    rcases hq' with ⟨h1, h2, h3, h4⟩
    have hinner_le : ∀ ξ' ∈ Ioc (x₀ - q.2) q.1,
        ‖∫ η' in (x₀ - ξ')..q.2, G i j ξ' η'‖ ≤
          (M * S / lam) * Real.exp (lam * (ξ' + q.2 - x₀)) := fun ξ' hξ' ↦ by
      have hG_bound : ∀ η' ∈ Ioc (x₀ - ξ') q.2,
          ‖G i j ξ' η'‖ ≤ (M * S) * Real.exp (lam * (ξ' + η' - x₀)) := fun η' hη' ↦ by
        have hmem : (ξ', η') ∈ C := by
          rw [Set.mem_preimage, fromChar_apply, mem_hyperbolicTriangle_iff]
          exact ⟨by linarith [hη'.1], by linarith [hη'.2, hξ'.2, h2],
            by linarith [hη'.2, h3], by linarith [hξ'.2, h4]⟩
        have hmem' : fromChar (ξ', η') ∈ T := hmem
        rw [mem_hyperbolicTriangle_iff, fromChar_apply] at hmem'
        have hQx := hQ_sum i (ξ' + η') ⟨hmem'.1, hmem'.2.1⟩
        have hPy := hP_sum j (ξ' - η') ⟨by linarith [hmem'.1, hmem'.2.2.1],
          by linarith [hmem'.1, hmem'.2.2.2]⟩
        have hSexp : 0 ≤ S * Real.exp (lam * (ξ' + η' - x₀)) := mul_nonneg hS_nn (Real.exp_pos _).le
        have hsum1 : ∑ k, ‖Q (ξ' + η') i k * U (ξ' + η') (ξ' - η') k j‖ ≤
            M_Q * (S * Real.exp (lam * (ξ' + η' - x₀))) :=
          ((Finset.sum_le_sum fun k _ ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hV_le_S k j (ξ', η') hmem)
              (norm_nonneg _)).trans_eq (Finset.sum_mul _ _ _).symm).trans
            (mul_le_mul_of_nonneg_right hQx hSexp)
        have hsum2 : ∑ k, ‖U (ξ' + η') (ξ' - η') i k * P (ξ' - η') k j‖ ≤
            (S * Real.exp (lam * (ξ' + η' - x₀))) * M_P :=
          ((Finset.sum_le_sum fun k _ ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hV_le_S i k (ξ', η') hmem)
              (norm_nonneg _)).trans_eq (Finset.mul_sum _ _ _).symm).trans
            (mul_le_mul_of_nonneg_left hPy hSexp)
        dsimp only [G]; rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
        exact ((norm_sub_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))).trans
          ((add_le_add hsum1 hsum2).trans_eq (by simp only [M]; ring))
      have hb : IntervalIntegrable (fun η' ↦ (M * S) * Real.exp (lam * (ξ' + η' - x₀)))
          volume (x₀ - ξ') q.2 :=
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
          ((continuous_const.add continuous_id).sub continuous_const)))).intervalIntegrable _ _
      calc ‖∫ η' in (x₀ - ξ')..q.2, G i j ξ' η'‖
          ≤ ∫ η' in (x₀ - ξ')..q.2, (M * S) * Real.exp (lam * (ξ' + η' - x₀)) :=
            intervalIntegral.norm_integral_le_of_norm_le (by linarith [hξ'.1])
              (ae_of_all _ hG_bound) hb
        _ = (M * S) * ∫ η' in (x₀ - ξ')..q.2, Real.exp (lam * (ξ' + η' - x₀)) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (M * S) * (Real.exp (lam * (ξ' + q.2 - x₀)) / lam) := by
            gcongr; exact integral_exp_shift_le hlam
        _ = (M * S / lam) * Real.exp (lam * (ξ' + q.2 - x₀)) := by ring
    have hb2 : IntervalIntegrable (fun ξ' ↦ (M * S / lam) * Real.exp (lam * (ξ' + q.2 - x₀)))
        volume (x₀ - q.2) q.1 :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
        ((continuous_id.add continuous_const).sub continuous_const)))).intervalIntegrable _ _
    have hV_norm : ‖V i j q‖ ≤ (M * S / lam ^ 2) * Real.exp (lam * (q.1 + q.2 - x₀)) := by
      rw [hV_int i j q hq]
      calc ‖∫ ξ' in (x₀ - q.2)..q.1, ∫ η' in (x₀ - ξ')..q.2, G i j ξ' η'‖
          ≤ ∫ ξ' in (x₀ - q.2)..q.1, (M * S / lam) * Real.exp (lam * (ξ' + q.2 - x₀)) :=
            intervalIntegral.norm_integral_le_of_norm_le (by linarith) (ae_of_all _ hinner_le) hb2
        _ = (M * S / lam) * ∫ ξ' in (x₀ - q.2)..q.1, Real.exp (lam * (q.2 + ξ' - x₀)) := by
            rw [intervalIntegral.integral_const_mul]
            congr 1; exact intervalIntegral.integral_congr fun ξ' _ ↦ by rw [add_comm ξ' q.2]
        _ ≤ (M * S / lam) * (Real.exp (lam * (q.2 + q.1 - x₀)) / lam) := by
            gcongr; exact integral_exp_shift_le hlam
        _ = (M * S / lam ^ 2) * Real.exp (lam * (q.1 + q.2 - x₀)) := by
            rw [add_comm q.2 q.1]; field_simp
    calc W i j q = Real.exp (-lam * (q.1 + q.2 - x₀)) * ‖V i j q‖ := rfl
      _ ≤ Real.exp (-lam * (q.1 + q.2 - x₀)) *
            ((M * S / lam ^ 2) * Real.exp (lam * (q.1 + q.2 - x₀))) := by gcongr
      _ = (M / lam ^ 2) * S := by
          have hmul : Real.exp (-lam * (q.1 + q.2 - x₀)) * Real.exp (lam * (q.1 + q.2 - x₀)) =
              1 := by rw [← Real.exp_add]; simp
          linear_combination (M * S / lam ^ 2) * hmul
      _ ≤ (1 / (2 * ((N : ℝ) ^ 2 + 1))) * S := by
          refine mul_le_mul_of_nonneg_right ?_ hS_nn
          have hlam1 : 1 ≤ lam := by simp only [lam]; nlinarith
          have hsq : lam ≤ lam ^ 2 := by nlinarith
          have h2M : 2 * ((N : ℝ) ^ 2 + 1) * M ≤ lam ^ 2 := by simp only [lam]; linarith
          rw [div_le_div_iff₀ (sq_pos_of_pos hlam) (by positivity)]; linarith
  have hWsum_closed_le : ∀ q ∈ C, Wsum q ≤ (1 / 2 : ℝ) * S := fun q hq ↦ by
    have _ne : (𝓝[Co] q).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hC_closure hq)
    refine le_of_tendsto ((hWsum_cont q hq).mono_left (nhdsWithin_mono _ hCo_sub))
      (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
    calc Wsum y ≤ ∑ _i : Fin N, ∑ _j : Fin N, (1 / (2 * ((N : ℝ) ^ 2 + 1))) * S :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hW_open_le i j y hy
      _ = ((N : ℝ) ^ 2 / (2 * ((N : ℝ) ^ 2 + 1))) * S := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      _ ≤ (1 / 2 : ℝ) * S :=
          mul_le_mul_of_nonneg_right
            ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)) hS_nn
  have hS_zero : S = 0 := by
    have hS_le : S ≤ (1 / 2 : ℝ) * S :=
      csSup_le hWsum_ne (by rintro _ ⟨q, hq, rfl⟩; exact hWsum_closed_le q hq)
    linarith
  rintro ⟨x, y⟩ hp; ext i j
  have hq : toChar (x, y) ∈ C := by rw [Set.mem_preimage, fromChar_toChar]; exact hp
  have hle : ‖V i j (toChar (x, y))‖ ≤ 0 := by simpa [hS_zero] using hV_le_S i j (toChar (x, y)) hq
  simpa [V, toChar_apply, show (x + y) / 2 + (x - y) / 2 = x by ring,
    show (x + y) / 2 - (x - y) / 2 = y by ring] using norm_le_zero_iff.mp hle

end CauchyTriangle

/-! ### 3. Section 3 Half-Triangle Uniqueness -/

section HalfTriangle

private def swapCLM : ℝ × ℝ →L[ℝ] ℝ × ℝ where
  toLinearMap :=
    { toFun := fun p ↦ (p.2, p.1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  cont := continuous_snd.prodMk continuous_fst

private lemma swapCLM_apply (p : ℝ × ℝ) : swapCLM p = (p.2, p.1) := rfl

/-- Section 3 uniqueness on `halfOmegaClosed ℓ` for a `C²` solution to
`∂_x^2 K - ∂_y^2 K = Q(x) K - K P(y)` with `K(x, 0) = 0` and `∂_y K(x, 0) = 0`. -/
theorem hyperbolic_half_triangle_uniqueness {N : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC0MatrixOn ℓ P) (hQ : IsC0MatrixOn ℓ Q)
    {K : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hK : ∀ i j : Fin N, ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ K p.1 p.2 i j) (omegaClosed ℓ))
    (hPDE : ∀ p ∈ omegaOpen ℓ, ∀ i j : Fin N,
      deriv (deriv (fun ξ ↦ K ξ p.2 i j)) p.1 -
        deriv (deriv (fun η ↦ K p.1 η i j)) p.2 =
      (Q p.1 * K p.1 p.2 - K p.1 p.2 * P p.2) i j)
    (hK₀ : ∀ x ∈ Ioo 0 ℓ, K x 0 = 0)
    (hKy₀ : ∀ x ∈ Ioo 0 ℓ, ∀ i j : Fin N,
      HasDerivWithinAt (fun y ↦ K x y i j) 0 (Icc 0 x) 0) :
    ∀ p ∈ halfOmegaClosed ℓ, K p.1 p.2 = 0 := by
  have hP' := (isC0MatrixOn_def ℓ P).mp hP
  have hQ' := (isC0MatrixOn_def ℓ Q).mp hQ
  let U : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ := fun t s ↦ (K s t)ᵀ
  have hQ_U : ∀ i j : Fin N, ContinuousOn (fun t ↦ (P t)ᵀ i j) (Icc 0 (0 + ℓ / 2)) :=
    fun i j ↦ (hP' j i).mono fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩
  have hP_U : ∀ i j : Fin N, ContinuousOn (fun s ↦ (Q s)ᵀ i j) (Icc 0 ℓ) := fun i j ↦ hQ' j i
  have hU : ∀ i j : Fin N, ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ U p.1 p.2 i j)
      (hyperbolicTriangle 0 0 ℓ (ℓ / 2)) := fun i j ↦ by
    change ContDiffOn ℝ 2 ((fun p : ℝ × ℝ ↦ K p.1 p.2 j i) ∘ swapCLM) _
    exact (hK j i).comp swapCLM.contDiff.contDiffOn fun p hp ↦ by
      rw [mem_hyperbolicTriangle_iff] at hp
      rw [swapCLM_apply]
      exact mem_omegaClosed_iff.mpr ⟨hp.1, by linarith [hp.2.2.1], by linarith [hp.1, hp.2.2.2]⟩
  have hPDE_U : ∀ t s : ℝ, 0 < t → t < 0 + ℓ / 2 → 0 + (t - 0) < s → s < ℓ - (t - 0) →
      ∀ i j : Fin N,
        deriv (deriv (fun τ ↦ U τ s i j)) t - deriv (deriv (fun ξ ↦ U t ξ i j)) s =
          ((P t)ᵀ * U t s - U t s * (Q s)ᵀ) i j := by
    intro t s ht _ hts hsℓ i j
    have hpde := hPDE (s, t) (mem_omegaOpen_iff.mpr ⟨ht, by linarith [hts], by linarith⟩) j i
    dsimp only at hpde; rw [Matrix.sub_apply] at hpde
    have hmul1 : ((P t)ᵀ * (K s t)ᵀ) i j = (K s t * P t) j i := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    have hmul2 : ((K s t)ᵀ * (Q s)ᵀ) i j = (Q s * K s t) j i := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    dsimp only [U, Matrix.transpose_apply]; rw [Matrix.sub_apply, hmul1, hmul2]
    linear_combination -hpde
  have hU₀ : ∀ s ∈ Icc 0 ℓ, U 0 s = 0 := fun s hs ↦ by
    ext i j
    have hcont : ContinuousOn (fun r ↦ K r 0 j i) (Icc 0 ℓ) :=
      (hK j i).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun r hr ↦ mem_omegaClosed_iff.mpr ⟨le_rfl, hr.1, hr.2⟩
    have hcl : Icc 0 ℓ ⊆ closure (Ioo 0 ℓ) := by rw [closure_Ioo hℓ.ne]
    exact EqOn.of_subset_closure (fun r hr ↦ by simp [hK₀ r hr]) hcont continuousOn_const
      Ioo_subset_Icc_self hcl hs
  have hUt₀ : ∀ s ∈ Ioo 0 ℓ, ∀ i j : Fin N,
      HasDerivWithinAt (fun t ↦ U t s i j) 0 (Ici 0) 0 := fun s hs i j ↦ by
    have hset : Icc 0 s =ᶠ[𝓝 0] Ici 0 := by
      filter_upwards [Iio_mem_nhds hs.1] with t ht
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (mem_Iio.mp ht).le⟩⟩
    exact (hKy₀ s hs j i).congr_set hset
  have huniq := hyperbolic_cauchy_triangle_uniqueness (half_pos hℓ) (by linarith)
    hQ_U hP_U hU hPDE_U hU₀ hUt₀
  rintro ⟨x, y⟩ hp; rw [mem_halfOmegaClosed_iff] at hp
  have hzero := huniq (y, x) (mem_hyperbolicTriangle_iff.mpr
    ⟨hp.1, by linarith [hp.2.1, hp.2.2], by linarith [hp.2.1], by linarith [hp.2.2]⟩)
  ext i j; exact congrFun (congrFun hzero j) i

/-- Specialization of `hyperbolic_half_triangle_uniqueness` to `y = x` for `x ∈ [0, ℓ / 2]`. -/
theorem hyperbolic_half_triangle_diag_eq_zero {N : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC0MatrixOn ℓ P) (hQ : IsC0MatrixOn ℓ Q)
    {K : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hK : ∀ i j : Fin N, ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ K p.1 p.2 i j) (omegaClosed ℓ))
    (hPDE : ∀ p ∈ omegaOpen ℓ, ∀ i j : Fin N,
      deriv (deriv (fun ξ ↦ K ξ p.2 i j)) p.1 -
        deriv (deriv (fun η ↦ K p.1 η i j)) p.2 =
      (Q p.1 * K p.1 p.2 - K p.1 p.2 * P p.2) i j)
    (hK₀ : ∀ x ∈ Ioo 0 ℓ, K x 0 = 0)
    (hKy₀ : ∀ x ∈ Ioo 0 ℓ, ∀ i j : Fin N,
      HasDerivWithinAt (fun y ↦ K x y i j) 0 (Icc 0 x) 0) :
    ∀ x ∈ Icc 0 (ℓ / 2), K x x = 0 := fun x hx ↦
  hyperbolic_half_triangle_uniqueness hℓ hP hQ hK hPDE hK₀ hKy₀ (x, x)
    (mem_halfOmegaClosed_iff.mpr ⟨hx.1, le_rfl, by linarith [hx.2]⟩)

end HalfTriangle

/-! ### 4. Section 4 Even Extension Regularity and Uniqueness -/

section EvenExtension

private def reflCLM : ℝ × ℝ →L[ℝ] ℝ × ℝ where
  toLinearMap :=
    { toFun := fun p ↦ (p.1, -p.2)
      map_add' := fun _ _ ↦ by ext <;> simp [add_comm]
      map_smul' := fun _ _ ↦ by ext <;> simp }
  cont := continuous_fst.prodMk continuous_snd.neg

private lemma reflCLM_apply (p : ℝ × ℝ) : reflCLM p = (p.1, -p.2) := rfl

private def extSign (s : ℂ) (h : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  if 0 ≤ p.2 then h (p.1, p.2) else s * h (p.1, -p.2)

private lemma uniqueDiffOn_evenOmegaClosed {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀) :
    UniqueDiffOn ℝ (evenOmegaClosed ℓ₀) := by
  have hcvx : Convex ℝ (evenOmegaClosed ℓ₀) := fun p hp q hq u v hu hv huv ↦ by
    rw [mem_evenOmegaClosed_iff] at hp hq ⊢
    have hp' := abs_le.mp hp.1; have hq' := abs_le.mp hq.1
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, ?_⟩ <;>
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    · nlinarith
    · nlinarith
    · rw [← mul_one ℓ₀, ← huv]; nlinarith [hp.2, hq.2]
  have hO : IsOpen { p : ℝ × ℝ | |p.2| < p.1 ∧ p.1 < ℓ₀ } :=
    (isOpen_lt continuous_snd.abs continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  have hsub : { p : ℝ × ℝ | |p.2| < p.1 ∧ p.1 < ℓ₀ } ⊆ interior (evenOmegaClosed ℓ₀) :=
    interior_maximal (fun (_ : ℝ × ℝ) hp ↦ mem_evenOmegaClosed_iff.mpr ⟨hp.1.le, hp.2.le⟩) hO
  exact uniqueDiffOn_convex hcvx
    ⟨(ℓ₀ / 2, 0), hsub ⟨by simp [abs_zero, half_pos hℓ₀], by linarith⟩⟩

private lemma hasFDerivWithinAt_union_of_isClosed {f : ℝ × ℝ → ℂ} {f' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℂ}
    {s t : Set (ℝ × ℝ)} (hs : IsClosed s) (ht : IsClosed t)
    (hfs : ∀ p ∈ s, HasFDerivWithinAt f (f' p) s p)
    (hft : ∀ p ∈ t, HasFDerivWithinAt f (f' p) t p) :
    ∀ p ∈ s ∪ t, HasFDerivWithinAt f (f' p) (s ∪ t) p := fun p _ ↦ by
  have hs' : HasFDerivWithinAt f (f' p) s p := by
    by_cases hps : p ∈ s
    · exact hfs p hps
    · exact .of_notMem_closure (by rwa [hs.closure_eq])
  have ht' : HasFDerivWithinAt f (f' p) t p := by
    by_cases hpt : p ∈ t
    · exact hft p hpt
    · exact .of_notMem_closure (by rwa [ht.closure_eq])
  exact hs'.union ht'

private lemma evenOmega_eq_union (ℓ₀ : ℝ) :
    evenOmegaClosed ℓ₀ = omegaClosed ℓ₀ ∪ (reflCLM ⁻¹' omegaClosed ℓ₀) := by
  ext ⟨x, y⟩
  simp only [mem_evenOmegaClosed_iff, Set.mem_union, Set.mem_preimage, mem_omegaClosed_iff,
    reflCLM_apply]
  constructor
  · rintro ⟨hy, hx⟩; rcases le_total 0 y with hy0 | hy0
    · left; exact ⟨hy0, by rwa [abs_of_nonneg hy0] at hy, hx⟩
    · right; exact ⟨by linarith, by rwa [abs_of_nonpos hy0] at hy, hx⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨by rwa [abs_of_nonneg h1], h3⟩
    · exact ⟨by rw [abs_of_nonpos (by linarith)]; exact h2, h3⟩

private lemma continuousOn_extSign {ℓ₀ : ℝ} (s : ℂ) {g : ℝ × ℝ → ℂ}
    (hg : ContinuousOn g (omegaClosed ℓ₀)) (hg₀ : s ≠ 1 → ∀ x ∈ Icc 0 ℓ₀, g (x, 0) = 0) :
    ContinuousOn (extSign s g) (evenOmegaClosed ℓ₀) := by
  rw [evenOmega_eq_union ℓ₀, continuousOn_union_iff_of_isClosed (isClosed_omegaClosed ℓ₀)
    ((isClosed_omegaClosed ℓ₀).preimage reflCLM.continuous)]
  refine ⟨hg.congr fun p hp ↦ by simp [extSign, (mem_omegaClosed_iff.mp hp).1], ?_⟩
  refine ((hg.comp reflCLM.continuous.continuousOn fun _ hp ↦ hp).const_smul s).congr
    fun p hp ↦ ?_
  have hp' := mem_omegaClosed_iff.mp (show reflCLM p ∈ omegaClosed ℓ₀ from hp)
  rw [reflCLM_apply] at hp'
  simp only [Pi.smul_apply, Function.comp_def, reflCLM_apply, smul_eq_mul]
  by_cases h0 : p.2 = 0
  · by_cases hs : s = 1
    · simp [extSign, h0, hs]
    · have hzx := hg₀ hs p.1 ⟨by linarith [hp'.1, hp'.2.1], hp'.2.2⟩
      simp [extSign, h0, hzx]
  · simp [extSign, not_le.mpr (lt_of_le_of_ne (by linarith [hp'.1]) h0)]

private lemma signedExt_contDiffOn_one {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀) (s : ℂ) (hs : s = 1 ∨ s = -1)
    {h : ℝ × ℝ → ℂ} (hh : ContDiffOn ℝ 1 h (omegaClosed ℓ₀))
    (h_val : s ≠ 1 → ∀ x ∈ Icc 0 ℓ₀, h (x, 0) = 0)
    (hx₀ : s ≠ 1 → ∀ x ∈ Icc 0 ℓ₀, fderivWithin ℝ h (omegaClosed ℓ₀) (x, 0) (1, 0) = 0)
    (hy₀ : s = 1 → ∀ x ∈ Icc 0 ℓ₀, fderivWithin ℝ h (omegaClosed ℓ₀) (x, 0) (0, 1) = 0) :
    ContDiffOn ℝ 1 (extSign s h) (evenOmegaClosed ℓ₀) ∧
    (∀ p ∈ evenOmegaClosed ℓ₀, HasFDerivWithinAt (extSign s h)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (extSign s (fun q ↦ fderivWithin ℝ h (omegaClosed ℓ₀) q (1, 0)) p) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (extSign (-s) (fun q ↦ fderivWithin ℝ h (omegaClosed ℓ₀) q (0, 1)) p))
      (evenOmegaClosed ℓ₀) p) := by
  let Ω := omegaClosed ℓ₀
  let omegaNeg : Set (ℝ × ℝ) := reflCLM ⁻¹' Ω
  let hx : ℝ × ℝ → ℂ := fun p ↦ fderivWithin ℝ h Ω p (1, 0)
  let hy : ℝ × ℝ → ℂ := fun p ↦ fderivWithin ℝ h Ω p (0, 1)
  have hDh : ContinuousOn (fderivWithin ℝ h Ω) Ω :=
    hh.continuousOn_fderivWithin (uniqueDiffOn_omegaClosed hℓ₀) le_rfl
  have hx_cont : ContinuousOn hx Ω :=
    (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn hDh
  have hy_cont : ContinuousOn hy Ω :=
    (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn hDh
  let A : ℝ × ℝ → ℂ := extSign s hx
  let B : ℝ × ℝ → ℂ := extSign (-s) hy
  let L : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℂ := fun p ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (A p) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (B p)
  have hL_eq : ∀ p ∈ Ω, fderivWithin ℝ h Ω p = (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (hx p) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (hy p) := fun p _ ↦ by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hv, map_add, map_smul, map_smul]
    simp [hx, hy, Complex.real_smul]
  have hval_neg : ∀ p ∈ omegaNeg, extSign s h p = s * h (reflCLM p) := fun p hp ↦ by
    have hp' := mem_omegaClosed_iff.mp hp; rw [reflCLM_apply] at hp' ⊢
    by_cases h0 : p.2 = 0
    · rcases hs with rfl | rfl
      · simp [extSign, h0]
      · have hzx := h_val (by norm_num) p.1 ⟨by linarith [hp'.1, hp'.2.1], hp'.2.2⟩
        simp [extSign, h0, hzx]
    · simp [extSign, not_le.mpr (lt_of_le_of_ne (by linarith [hp'.1]) h0)]
  have hf_pos : ∀ p ∈ Ω, HasFDerivWithinAt (extSign s h) (L p) Ω p := fun p hp ↦ by
    have hp' := mem_omegaClosed_iff.mp hp
    have heq : fderivWithin ℝ h Ω p = L p := by rw [hL_eq p hp]; simp [L, A, B, extSign, hp'.1]
    exact (heq ▸ ((hh.differentiableOn one_ne_zero) p hp).hasFDerivWithinAt).congr
      (fun q hq ↦ by simp [extSign, (mem_omegaClosed_iff.mp hq).1]) (by simp [extSign, hp'.1])
  have hf_neg : ∀ p ∈ omegaNeg, HasFDerivWithinAt (extSign s h) (L p) omegaNeg p := fun p hp ↦ by
    have hp_Ω : reflCLM p ∈ Ω := hp; have hp' := mem_omegaClosed_iff.mp hp_Ω
    rw [reflCLM_apply] at hp'
    have hD : HasFDerivWithinAt (fun q ↦ s * h q) (s • fderivWithin ℝ h Ω (reflCLM p)) Ω
        (reflCLM p) :=
      ((hh.differentiableOn one_ne_zero) _ hp_Ω).hasFDerivWithinAt.const_smul s
    have hcomp := hD.comp p (reflCLM.hasFDerivAt.hasFDerivWithinAt (s := omegaNeg)) fun _ hq ↦ hq
    have heq_L : (s • fderivWithin ℝ h Ω (reflCLM p)).comp reflCLM = L p := by
      have hA_neg : A p = s * hx (p.1, -p.2) := by
        by_cases h0 : p.2 = 0
        · rcases hs with rfl | rfl
          · simp [A, extSign, h0]
          · have hzx : hx (p.1, 0) = 0 :=
              hx₀ (by norm_num) p.1 ⟨by linarith [hp'.1, hp'.2.1], hp'.2.2⟩
            simp [A, extSign, h0, hzx]
        · simp [A, extSign, not_le.mpr (lt_of_le_of_ne (by linarith [hp'.1]) h0)]
      have hB_neg : B p = (-s) * hy (p.1, -p.2) := by
        by_cases h0 : p.2 = 0
        · rcases hs with rfl | rfl
          · have hzy : hy (p.1, 0) = 0 :=
              hy₀ rfl p.1 ⟨by linarith [hp'.1, hp'.2.1], hp'.2.2⟩
            simp [B, extSign, h0, hzy]
          · simp [B, extSign, h0]
        · simp [B, extSign, not_le.mpr (lt_of_le_of_ne (by linarith [hp'.1]) h0)]
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hL_eq _ hp_Ω]; conv_lhs => rw [hv]
      simp [L, reflCLM_apply, hA_neg, hB_neg, Complex.real_smul]; ring
    rw [heq_L] at hcomp
    dsimp only [Function.comp_def] at hcomp
    exact hcomp.congr (fun q hq ↦ hval_neg q hq) (hval_neg p hp)
  have hderiv_all : ∀ p ∈ evenOmegaClosed ℓ₀,
      HasFDerivWithinAt (extSign s h) (L p) (evenOmegaClosed ℓ₀) p := by
    rw [evenOmega_eq_union ℓ₀]
    exact hasFDerivWithinAt_union_of_isClosed (isClosed_omegaClosed ℓ₀)
      ((isClosed_omegaClosed ℓ₀).preimage reflCLM.continuous) hf_pos hf_neg
  have hA_cont : ContinuousOn A (evenOmegaClosed ℓ₀) := continuousOn_extSign s hx_cont hx₀
  have hB_cont : ContinuousOn B (evenOmegaClosed ℓ₀) :=
    continuousOn_extSign (-s) hy_cont fun hne ↦ by
      rcases hs with rfl | rfl
      · exact hy₀ rfl
      · exact absurd (by norm_num : -(-1 : ℂ) = 1) hne
  have hudiff := uniqueDiffOn_evenOmegaClosed hℓ₀
  refine ⟨contDiffOn_succ_of_fderiv_apply (n := (0 : ℕ∞ω))
    (fun p hp ↦ (hderiv_all p hp).differentiableWithinAt) (fun h ↦ by simp at h) fun v ↦ ?_,
    hderiv_all⟩
  exact contDiffOn_zero.mpr
    (((hA_cont.const_smul v.1).add (hB_cont.const_smul v.2)).congr fun p hp ↦ by
      rw [(hderiv_all p hp).fderivWithin (hudiff p hp)]
      simp [L])

private lemma evenExtend_scalar_isC2 {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀) {f : ℝ × ℝ → ℂ}
    (hf : ContDiffOn ℝ 2 f (omegaClosed ℓ₀))
    (hfy₀ : ∀ x ∈ Ioo 0 ℓ₀, HasDerivWithinAt (fun y ↦ f (x, y)) 0 (Icc 0 x) 0) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ f (p.1, |p.2|)) (evenOmegaClosed ℓ₀) := by
  let Ω := omegaClosed ℓ₀
  have hudiff := uniqueDiffOn_omegaClosed hℓ₀
  have h2 : (2 : ℕ∞ω) = 1 + 1 := by norm_num
  have hDf_cd : ContDiffOn ℝ 1 (fderivWithin ℝ f Ω) Ω :=
    ((contDiffOn_succ_iff_fderivWithin hudiff).mp (h2 ▸ hf)).2.2
  let fx : ℝ × ℝ → ℂ := fun p ↦ fderivWithin ℝ f Ω p (1, 0)
  let fy : ℝ × ℝ → ℂ := fun p ↦ fderivWithin ℝ f Ω p (0, 1)
  have hfx_cd : ContDiffOn ℝ 1 fx Ω := hDf_cd.clm_apply contDiffOn_const
  have hfy_cd : ContDiffOn ℝ 1 fy Ω := hDf_cd.clm_apply contDiffOn_const
  have hfy_zero : ∀ x ∈ Icc 0 ℓ₀, fy (x, 0) = 0 := by
    have hIoo : ∀ x ∈ Ioo 0 ℓ₀, fy (x, 0) = 0 := fun x hx ↦ by
      have hDf := (hf.differentiableOn (by norm_num) (x, 0)
        (mem_omegaClosed_iff.mpr ⟨le_rfl, hx.1.le, hx.2.le⟩)).hasFDerivWithinAt
      have hdy := hDf.comp_hasDerivWithinAt 0
        ((HasDerivAt.prodMk (hasDerivAt_const 0 x) (hasDerivAt_id 0)).hasDerivWithinAt
          (s := Icc 0 x))
        fun y (hy : y ∈ Icc 0 x) ↦ mem_omegaClosed_iff.mpr ⟨hy.1, hy.2, hx.2.le⟩
      exact hasDerivWithinAt_unique_val (uniqueDiffOn_Icc hx.1 0 ⟨le_rfl, hx.1.le⟩) hdy (hfy₀ x hx)
    have hcont := hfy_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x (hx : x ∈ Icc 0 ℓ₀) ↦ mem_omegaClosed_iff.mpr ⟨le_rfl, hx.1, hx.2⟩
    have hcl : Icc 0 ℓ₀ ⊆ closure (Ioo 0 ℓ₀) := by rw [closure_Ioo hℓ₀.ne]
    exact EqOn.of_subset_closure hIoo hcont continuousOn_const Ioo_subset_Icc_self hcl
  have hfyx_zero : ∀ x ∈ Icc 0 ℓ₀, fderivWithin ℝ fy Ω (x, 0) (1, 0) = 0 := fun x hx ↦ by
    have hD := (hfy_cd.differentiableOn one_ne_zero (x, 0)
      (mem_omegaClosed_iff.mpr ⟨le_rfl, hx.1, hx.2⟩)).hasFDerivWithinAt
    have hdx := hD.comp_hasDerivWithinAt x
      ((HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x 0)).hasDerivWithinAt
        (s := Icc 0 ℓ₀))
      fun t ht ↦ mem_omegaClosed_iff.mpr ⟨le_rfl, ht.1, ht.2⟩
    have hdx0 : HasDerivWithinAt (fun t ↦ fy (t, 0)) 0 (Icc 0 ℓ₀) x :=
      (hasDerivWithinAt_const x (Icc 0 ℓ₀) (0 : ℂ)).congr (fun t ht ↦ hfy_zero t ht) (hfy_zero x hx)
    exact hasDerivWithinAt_unique_val (uniqueDiffOn_Icc hℓ₀ x hx) hdx hdx0
  have hfxy_zero : ∀ x ∈ Icc 0 ℓ₀, fderivWithin ℝ fx Ω (x, 0) (0, 1) = 0 := fun x hx ↦ by
    have hmem : (x, 0) ∈ Ω := mem_omegaClosed_iff.mpr ⟨le_rfl, hx.1, hx.2⟩
    have hcl : (x, 0) ∈ closure (interior Ω) := closure_mono
      (interior_maximal (omegaOpen_subset_omegaClosed ℓ₀) (isOpen_omegaOpen ℓ₀))
      (closure_omegaOpen hℓ₀ ▸ hmem)
    have hsymm := (hf (x, 0) hmem).isSymmSndFDerivWithinAt (by simp) hudiff hcl hmem
    have hD2 : ∀ u v : ℝ × ℝ, fderivWithin ℝ (fun q ↦ fderivWithin ℝ f Ω q u) Ω (x, 0) v =
        fderivWithin ℝ (fderivWithin ℝ f Ω) Ω (x, 0) v u := fun u v ↦ by
      have h1 := (hDf_cd.differentiableOn one_ne_zero (x, 0) hmem).hasFDerivWithinAt
      have h2 := (ContinuousLinearMap.apply ℝ ℂ u).hasFDerivWithinAt.comp (x, 0) h1
        (mapsTo_univ _ _)
      simpa [Function.comp_def] using
        congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ ↦ L v) (h2.fderivWithin (hudiff (x, 0) hmem))
    rw [hD2 (1, 0) (0, 1), hsymm.eq (0, 1) (1, 0), ← hD2 (0, 1) (1, 0), hfyx_zero x hx]
  have hf_step := signedExt_contDiffOn_one hℓ₀ 1 (Or.inl rfl) (hf.of_le (by norm_num))
    (fun h _ _ ↦ absurd rfl h) (fun h _ _ ↦ absurd rfl h) (fun _ ↦ hfy_zero)
  have hgx_cd := (signedExt_contDiffOn_one hℓ₀ 1 (Or.inl rfl) hfx_cd
    (fun h _ _ ↦ absurd rfl h) (fun h _ _ ↦ absurd rfl h) (fun _ ↦ hfxy_zero)).1
  have hgy_cd := (signedExt_contDiffOn_one hℓ₀ (-1) (Or.inr rfl) hfy_cd
    (fun _ ↦ hfy_zero) (fun _ ↦ hfyx_zero) (fun h _ _ ↦ by norm_num at h)).1
  have heq_f : (fun p : ℝ × ℝ ↦ f (p.1, |p.2|)) = extSign 1 f := by
    ext p; by_cases hy : 0 ≤ p.2
    · simp [extSign, hy, abs_of_nonneg hy]
    · simp [extSign, hy, abs_of_neg (not_le.mp hy)]
  rw [heq_f]
  refine contDiffOn_succ_of_fderiv_apply (n := (1 : ℕ∞ω))
    (fun p hp ↦ (hf_step.2 p hp).differentiableWithinAt) (fun h ↦ by simp at h) fun v ↦ ?_
  exact ((hgx_cd.const_smul v.1).add (hgy_cd.const_smul v.2)).congr fun p hp ↦ by
    rw [(hf_step.2 p hp).fderivWithin (uniqueDiffOn_evenOmegaClosed hℓ₀ p hp)]
    simp [Ω, fx, fy]

/-- Section 4 `C²` regularity of `evenExtendMatrix K` on `evenOmegaClosed ℓ₀`. -/
theorem evenExtendMatrix_isC2 {N : ℕ} {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀)
    {K : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hK : ∀ i j : Fin N, ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ K p.1 p.2 i j) (omegaClosed ℓ₀))
    (hKy₀ : ∀ x ∈ Ioo 0 ℓ₀, ∀ i j : Fin N,
      HasDerivWithinAt (fun y ↦ K x y i j) 0 (Icc 0 x) 0) :
    ∀ i j : Fin N,
      ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ evenExtendMatrix K p.1 p.2 i j) (evenOmegaClosed ℓ₀) :=
  fun i j ↦ evenExtend_scalar_isC2 hℓ₀ (hK i j) (fun x hx ↦ hKy₀ x hx i j)

/-- Section 4 uniqueness: if `K` solves the hyperbolic wave equation on `omegaOpen ℓ₀` with
`∂_y K(x, 0) = 0` and vanishes on `omegaSub x₀`, then `K(x, 0) = 0` for `x ∈ [0, x₀ + δ]`. -/
theorem even_extension_hyperbolic_uniqueness {N : ℕ} {x₀ ℓ₀ δ : ℝ}
    (hx₀ : 0 < x₀) (hx₀ℓ : x₀ < ℓ₀) (hδ : 0 < δ) (hδ_le : δ ≤ min x₀ (ℓ₀ - x₀))
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC0MatrixOn ℓ₀ P) (hQ : IsC0MatrixOn ℓ₀ Q)
    {K : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hK : ∀ i j : Fin N, ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ K p.1 p.2 i j) (omegaClosed ℓ₀))
    (hPDE : ∀ p ∈ omegaOpen ℓ₀, ∀ i j : Fin N,
      deriv (deriv (fun ξ ↦ K ξ p.2 i j)) p.1 -
        deriv (deriv (fun η ↦ K p.1 η i j)) p.2 =
      (Q p.1 * K p.1 p.2 - K p.1 p.2 * P p.2) i j)
    (hKy₀ : ∀ x ∈ Ioo 0 ℓ₀, ∀ i j : Fin N,
      HasDerivWithinAt (fun y ↦ K x y i j) 0 (Icc 0 x) 0)
    (hKsub : ∀ p ∈ omegaSub x₀, K p.1 p.2 = 0) :
    ∀ x ∈ Icc 0 (x₀ + δ), K x 0 = 0 := by
  have hℓ₀ : 0 < ℓ₀ := hx₀.trans hx₀ℓ
  have hδx₀ : δ ≤ x₀ := hδ_le.trans (min_le_left _ _)
  have hδℓ : δ ≤ ℓ₀ - x₀ := hδ_le.trans (min_le_right _ _)
  have hP_c0 := (isC0MatrixOn_def ℓ₀ P).mp hP; have hQ_c0 := (isC0MatrixOn_def ℓ₀ Q).mp hQ
  let U := evenExtendMatrix K
  have hU_even := evenExtendMatrix_isC2 hℓ₀ hK hKy₀
  have hU : ∀ i j : Fin N, ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ U p.1 p.2 i j)
      (hyperbolicTriangle x₀ (-x₀) x₀ δ) := fun i j ↦
    (hU_even i j).mono (hyperbolicTriangle_subset_evenOmegaClosed hδℓ)
  have hQ' : ∀ i j : Fin N, ContinuousOn (fun x ↦ Q x i j) (Icc x₀ (x₀ + δ)) :=
    fun i j ↦ (hQ_c0 i j).mono fun x hx ↦ ⟨hx₀.le.trans hx.1, by linarith [hx.2]⟩
  have hP' : ∀ i j : Fin N, ContinuousOn (fun y ↦ evenExtendPot P y i j) (Icc (-x₀) x₀) :=
    fun i j ↦ (hP_c0 i j).comp continuous_abs.continuousOn fun y hy ↦
      ⟨abs_nonneg y, (abs_le.mpr ⟨hy.1, hy.2⟩).trans hx₀ℓ.le⟩
  have hO_sub : { p : ℝ × ℝ | |p.2| < p.1 ∧ p.1 < ℓ₀ } ⊆ evenOmegaClosed ℓ₀ :=
    fun _ hp ↦ mem_evenOmegaClosed_iff.mpr ⟨hp.1.le, hp.2.le⟩
  have hO_open : IsOpen { p : ℝ × ℝ | |p.2| < p.1 ∧ p.1 < ℓ₀ } :=
    (isOpen_lt continuous_snd.abs continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  have hU_PDE : ∀ x y : ℝ, x₀ < x → x < x₀ + δ → -x₀ + (x - x₀) < y → y < x₀ - (x - x₀) →
      ∀ i j : Fin N,
        deriv (deriv (fun ξ ↦ U ξ y i j)) x - deriv (deriv (fun η ↦ U x η i j)) y =
          (Q x * U x y - U x y * evenExtendPot P y) i j := by
    have hpos : ∀ x y : ℝ, x₀ < x → x < x₀ + δ → 0 < y → y < x₀ - (x - x₀) → ∀ i j : Fin N,
        deriv (deriv (fun ξ ↦ U ξ y i j)) x - deriv (deriv (fun η ↦ U x η i j)) y =
          (Q x * U x y - U x y * evenExtendPot P y) i j := fun x y hx1 hx2 hy0 hy_up i j ↦ by
      have hev : (fun η ↦ U x η i j) =ᶠ[𝓝 y] fun η ↦ K x η i j := by
        filter_upwards [Ioi_mem_nhds hy0] with η hη; simp [U, abs_of_pos hη]
      have hev1 : deriv (fun η ↦ U x η i j) =ᶠ[𝓝 y] deriv (fun η ↦ K x η i j) := by
        filter_upwards [eventually_eventuallyEq_nhds.mpr hev] with η hη; exact hη.deriv_eq
      rw [show deriv (deriv (fun ξ ↦ U ξ y i j)) x = deriv (deriv (fun ξ ↦ K ξ y i j)) x by
        simp [U, abs_of_pos hy0], hev1.deriv_eq]
      simpa [U, evenExtendPot, abs_of_pos hy0] using
        hPDE (x, y) (mem_omegaOpen_iff.mpr ⟨hy0, by linarith, by linarith⟩) i j
    have hneg : ∀ x y : ℝ, x₀ < x → x < x₀ + δ → -x₀ + (x - x₀) < y → y < 0 → ∀ i j : Fin N,
        deriv (deriv (fun ξ ↦ U ξ y i j)) x - deriv (deriv (fun η ↦ U x η i j)) y =
          (Q x * U x y - U x y * evenExtendPot P y) i j := fun x y hx1 hx2 hy_lo hy0 i j ↦ by
      have hmem_int : (x, -y) ∈ omegaOpen ℓ₀ :=
        mem_omegaOpen_iff.mpr ⟨neg_pos.mpr hy0, by linarith, by linarith⟩
      have hKy : ContDiffAt ℝ 2 (fun η ↦ K x η i j) (-y) :=
        ((hK i j).contDiffAt (mem_of_superset ((isOpen_omegaOpen ℓ₀).mem_nhds hmem_int)
          (omegaOpen_subset_omegaClosed ℓ₀))).comp (-y) (contDiffAt_const.prodMk contDiffAt_id)
      have hev : (fun η ↦ U x η i j) =ᶠ[𝓝 y] fun η ↦ K x (-η) i j := by
        filter_upwards [Iio_mem_nhds hy0] with η hη; simp [U, abs_of_neg hη]
      have hd1 : deriv (fun η ↦ U x η i j) =ᶠ[𝓝 y]
          fun η ↦ -deriv (fun η' ↦ K x η' i j) (-η) := by
        have hev_y : ∀ᶠ η in 𝓝 y, ContDiffAt ℝ 2 (fun η' ↦ K x η' i j) (-η) :=
          continuousAt_neg.tendsto (hKy.eventually (by simp))
        filter_upwards [eventually_eventuallyEq_nhds.mpr hev, hev_y] with η hη hKη
        rw [hη.deriv_eq]
        simpa [Function.comp_def] using
          ((hKη.differentiableAt two_ne_zero).hasDerivAt.scomp η (hasDerivAt_neg η)).deriv
      have h2 : deriv (deriv (fun η ↦ U x η i j)) y = deriv (deriv (fun η ↦ K x η i j)) (-y) := by
        rw [hd1.deriv_eq]
        have hev_d : deriv (fun η' ↦ K x η' i j) =ᶠ[𝓝 (-y)]
            fun η' ↦ fderiv ℝ (fun η'' ↦ K x η'' i j) η' 1 := by
          filter_upwards [hKy.eventually (by simp)] with η' (hKη' : ContDiffAt ℝ 2 _ η')
          exact (hKη'.differentiableAt two_ne_zero).hasDerivAt.deriv
        have hda2 : DifferentiableAt ℝ (deriv (fun η' ↦ K x η' i j)) (-y) := by
          have hdf : DifferentiableAt ℝ
              (fun η' ↦ fderiv ℝ (fun η'' ↦ K x η'' i j) η' 1) (-y) :=
            (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).differentiableAt.comp (-y)
              ((hKy.fderiv_right le_rfl).differentiableAt one_ne_zero)
          exact hdf.congr_of_eventuallyEq hev_d
        simpa [Function.comp_def] using
          ((hda2.hasDerivAt.neg).scomp y (hasDerivAt_neg y)).deriv
      rw [show deriv (deriv (fun ξ ↦ U ξ y i j)) x = deriv (deriv (fun ξ ↦ K ξ (-y) i j)) x by
        simp [U, abs_of_neg hy0], h2]
      simpa [U, evenExtendPot, abs_of_neg hy0] using hPDE (x, -y) hmem_int i j
    intro x y hx1 hx2 hy_lo hy_up i j
    rcases lt_trichotomy y 0 with hy0 | rfl | hy0
    · exact hneg x y hx1 hx2 hy_lo hy0 i j
    · have hxℓ : x < ℓ₀ := by linarith
      have hUat : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ U p.1 p.2 i j) (x, 0) :=
        (hU_even i j).contDiffAt (mem_of_superset
          (hO_open.mem_nhds ⟨by simpa using hx₀.trans hx1, hxℓ⟩) hO_sub)
      have hev_U : ∀ᶠ η in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ U p.1 p.2 i j) (x, η) :=
        (continuous_const.prodMk continuous_id).continuousAt.tendsto (hUat.eventually (by simp))
      have hD2_cont : ContinuousAt
          (fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ ↦ U p.1 p.2 i j))) (x, 0) :=
        ((hUat.fderiv_right le_rfl).fderiv_right (m := 0) le_rfl).continuousAt
      have hDc : ∀ v : ℝ × ℝ, ContinuousAt
          (fun η ↦ fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ ↦ U p.1 p.2 i j)) (x, η) v v) 0 := fun v ↦
        ((ContinuousLinearMap.apply ℝ ℂ v).continuous.comp
          (ContinuousLinearMap.apply ℝ (ℝ × ℝ →L[ℝ] ℂ) v).continuous).continuousAt.comp
          (hD2_cont.comp (continuous_const.prodMk continuous_id).continuousAt)
      have hLHS_cont : ContinuousAt (fun η ↦ deriv (deriv (fun ξ ↦ U ξ η i j)) x -
          deriv (deriv (fun η' ↦ U x η' i j)) η) 0 :=
        ((hDc (1, 0)).congr (by
          filter_upwards [hev_U] with η hη; exact (deriv_deriv_fst_eq_fderiv hη).symm)).sub
          ((hDc (0, 1)).congr (by
            filter_upwards [hev_U] with η hη; exact (deriv_deriv_snd_eq_fderiv hη).symm))
      have hRHS_cont : ContinuousAt
          (fun η ↦ (Q x * U x η - U x η * evenExtendPot P η) i j) 0 := by
        have hUc : ∀ a b, ContinuousAt (fun η ↦ U x η a b) 0 := fun a b ↦
          ((hU_even a b).contDiffAt (mem_of_superset
            (hO_open.mem_nhds ⟨by simpa using hx₀.trans hx1, hxℓ⟩) hO_sub)).continuousAt.comp
            (continuous_const.prodMk continuous_id).continuousAt
        have hPc : ∀ a b, ContinuousAt (fun η ↦ evenExtendPot P η a b) 0 := fun a b ↦
          (hP' a b).continuousAt (Icc_mem_nhds (by linarith) hx₀)
        simp only [Matrix.sub_apply, Matrix.mul_apply]
        exact (tendsto_finsetSum Finset.univ fun k _ ↦ continuousAt_const.mul (hUc k j)).sub
          (tendsto_finsetSum Finset.univ fun k _ ↦ (hUc i k).mul (hPc k j))
      have h_ev : ∀ᶠ η in 𝓝[>] (0 : ℝ),
          (Q x * U x η - U x η * evenExtendPot P η) i j =
            deriv (deriv (fun ξ ↦ U ξ η i j)) x - deriv (deriv (fun η' ↦ U x η' i j)) η := by
        filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < x₀ - (x - x₀))] with η hη
        exact (hpos x η hx1 hx2 hη.1 hη.2 i j).symm
      exact tendsto_nhds_unique (hLHS_cont.tendsto.mono_left nhdsWithin_le_nhds)
        ((hRHS_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' h_ev)
    · exact hpos x y hx1 hx2 hy0 hy_up i j
  have hU₀ : ∀ y ∈ Icc (-x₀) x₀, U x₀ y = 0 := fun y hy ↦
    hKsub (x₀, |y|) (mem_omegaSub_iff.mpr ⟨abs_nonneg y, abs_le.mpr hy, le_rfl⟩)
  have hUx₀ : ∀ y ∈ Ioo (-x₀) x₀, ∀ i j : Fin N,
      HasDerivWithinAt (fun x ↦ U x y i j) 0 (Ici x₀) x₀ := fun y hy i j ↦ by
    have hy_abs : |y| < x₀ := abs_lt.mpr hy
    have hUat := (hU_even i j).contDiffAt (mem_of_superset
      (hO_open.mem_nhds (show (x₀, y) ∈ { p : ℝ × ℝ | |p.2| < p.1 ∧ p.1 < ℓ₀ } from
        ⟨hy_abs, hx₀ℓ⟩)) hO_sub)
    have hUx : ContDiffAt ℝ 2 (fun x ↦ U x y i j) x₀ :=
      hUat.comp x₀ (contDiffAt_id.prodMk contDiffAt_const)
    have hdiff : HasDerivAt (fun x ↦ U x y i j) (deriv (fun x ↦ U x y i j) x₀) x₀ :=
      (hUx.differentiableAt two_ne_zero).hasDerivAt
    have hleft : HasDerivWithinAt (fun x ↦ U x y i j) 0 (Icc |y| x₀) x₀ :=
      (hasDerivWithinAt_const x₀ (Icc |y| x₀) (0 : ℂ)).congr
        (fun x hx ↦ by simp [U, hKsub (x, |y|) (mem_omegaSub_iff.mpr ⟨abs_nonneg y, hx.1, hx.2⟩)])
        (by simp [U, hKsub (x₀, |y|) (mem_omegaSub_iff.mpr ⟨abs_nonneg y, hy_abs.le, le_rfl⟩)])
    rw [hasDerivWithinAt_unique_val (uniqueDiffOn_Icc hy_abs x₀ ⟨hy_abs.le, le_rfl⟩)
      hdiff.hasDerivWithinAt hleft] at hdiff
    exact hdiff.hasDerivWithinAt
  have huniq := hyperbolic_cauchy_triangle_uniqueness hδ (by linarith) hQ' hP' hU hU_PDE hU₀ hUx₀
  intro x hx; rcases le_or_gt x x₀ with hxx₀ | hxx₀
  · exact hKsub (x, 0) (mem_omegaSub_iff.mpr ⟨le_rfl, hx.1, hxx₀⟩)
  · have hmem : (x, 0) ∈ hyperbolicTriangle x₀ (-x₀) x₀ δ := mem_hyperbolicTriangle_iff.mpr
      ⟨hxx₀.le, hx.2, by linarith [hx.2, hδx₀], by linarith [hx.2, hδx₀]⟩
    simpa [U] using huniq (x, 0) hmem

end EvenExtension

/-! ### 5. Non-Vacuity Check -/

section NonVacuity

/-- Joint non-vacuity check: exhibits nonzero potentials `P`, `Q`, a nonzero `C²` kernel
`K_nz(x, y) = y^2 I` satisfying `evenExtendMatrix_isC2`, and the Section 4 domain hypotheses. -/
theorem hyperbolic_uniqueness_nonvacuous :
    ∃ (x₀ ℓ₀ δ : ℝ) (P Q : ℝ → Matrix (Fin 1) (Fin 1) ℂ)
      (K_nz : ℝ → ℝ → Matrix (Fin 1) (Fin 1) ℂ),
      0 < x₀ ∧ x₀ < ℓ₀ ∧ 0 < δ ∧ δ ≤ min x₀ (ℓ₀ - x₀) ∧
      P 0 ≠ 0 ∧ Q 0 ≠ 0 ∧ K_nz 1 1 ≠ 0 ∧
      IsC0MatrixOn ℓ₀ P ∧ IsC0MatrixOn ℓ₀ Q ∧
      (∀ i j : Fin 1, ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ K_nz p.1 p.2 i j) (omegaClosed ℓ₀)) ∧
      (∀ x ∈ Ioo 0 ℓ₀, ∀ i j : Fin 1,
        HasDerivWithinAt (fun y ↦ K_nz x y i j) 0 (Icc 0 x) 0) ∧
      (∀ i j : Fin 1, ContDiffOn ℝ 2
        (fun p : ℝ × ℝ ↦ evenExtendMatrix K_nz p.1 p.2 i j) (evenOmegaClosed ℓ₀)) := by
  let P : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
  let Q : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun x ↦ (x + 1 : ℂ) • 1
  let K_nz : ℝ → ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun _ y ↦ ((y ^ 2 : ℝ) : ℂ) • 1
  have hK_cd : ∀ i j : Fin 1,
      ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ K_nz p.1 p.2 i j) (omegaClosed 3) := fun i j ↦ by
    fin_cases i; fin_cases j
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_snd.pow 2)).contDiffOn.congr
      fun p _ ↦ by simp [K_nz]
  have hKy₀ : ∀ x ∈ Ioo 0 (3 : ℝ), ∀ i j : Fin 1,
      HasDerivWithinAt (fun y ↦ K_nz x y i j) 0 (Icc 0 x) 0 := fun x _ i j ↦ by
    fin_cases i; fin_cases j
    have hd : HasDerivAt (fun y : ℝ ↦ ((y ^ 2 : ℝ) : ℂ)) 0 0 := by
      have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * (0 : ℝ)) 0 := by
        simpa using hasDerivAt_pow 2 (0 : ℝ)
      simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h1
    exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [K_nz])).hasDerivWithinAt
  have hP0 : IsC0MatrixOn 3 P := (isC0MatrixOn_def 3 P).mpr fun i j ↦ continuousOn_const
  have hQ0 : IsC0MatrixOn 3 Q := (isC0MatrixOn_def 3 Q).mpr fun i j ↦ by
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi hj
    exact ((Complex.continuous_ofReal.add (continuous_const (y := (1 : ℂ)))).continuousOn).congr
      fun x _ ↦ by simp [Q]
  refine ⟨1, 3, 1, P, Q, K_nz, by norm_num, by norm_num, by norm_num, by norm_num,
    by simp [P], by simp [Q], by simp [K_nz], hP0, hQ0, hK_cd, hKy₀,
    evenExtendMatrix_isC2 (by norm_num) hK_cd hKy₀⟩

end NonVacuity

end Papers.arxiv_2407_12205
