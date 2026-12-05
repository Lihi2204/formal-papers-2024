module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "A Characterization of Curves
   that Lie on a Totally Umbilical Surface of a Space Form", arXiv:2411.19501,
   https://arxiv.org/abs/2411.19501. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.MovingFrame
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Tangent

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Hyperquadric Space-Form Model, Induced Connection, and Totally Umbilical Classification

This module formalizes the hyperquadric model of non-Euclidean space forms of constant sectional
curvature $c \in \{-1, 1\}$ under standard Lean axioms, built on `PseudoEuclidean.signedInner`,
Mathlib's `Metric.sphere`, and `TauCeti.hyperboloid`:

1. Ambient pseudo-Euclidean sign vector `spaceFormSign`, bilinear pairing `spaceFormInner`
   `\eqref{me}`, hyperquadric `spaceFormQuadric`, and homeomorphic bridges to
   `Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1` (for $c = 1$) and
   `TauCeti.hyperboloid (EuclideanSpace ℝ (Fin m))` (for $c = -1$).
2. Tangent hyperplane predicate `IsTangentAt`, Riemannian positive-definiteness on tangent
   spaces, and the induced Levi-Civita covariant derivative `spaceFormCovDeriv` satisfying the
   ambient Gauss relation `\eqref{nn}`, metric compatibility, and the Leibniz rule.
3. Totally umbilical hypersurfaces `umbilicalSlice` (and $3$-dimensional specializations
   `hypUmbilicalSurface`, `sphUmbilicalSurface`), complete hyperbolic and spherical
   classifications (`IsHypTotallyGeodesic`, `IsHypEquidistant`, `IsHypHorosphere`,
   `IsHypGeodesicSphere`, `IsHypUmbilical`, `IsSphTotallyGeodesic`, `IsSphGeodesicSphere`,
   `IsSphUmbilical`, `IsSpaceFormUmbilical`), mutual exclusivity, and nonemptiness criteria.
4. Unit normal fields `hypUmbilicalNormal` and `sphUmbilicalNormal`, Weingarten umbilicity, mean
   curvature `\eqref{hh}`, extrinsic/intrinsic Gaussian curvatures, and benchmark witnesses in
   dimension `m = 3`.

## Main declarations

- `Papers.arxiv_2411_19501.spaceFormSign`, `Papers.arxiv_2411_19501.spaceFormInner`,
  `Papers.arxiv_2411_19501.spaceFormQuadric`
- `Papers.arxiv_2411_19501.spaceFormQuadricOneHomeomorphSphere`,
  `Papers.arxiv_2411_19501.toTauCetiHyperboloidVec`,
  `Papers.arxiv_2411_19501.spaceFormQuadricNegOneHomeomorphHyperboloid`
- `Papers.arxiv_2411_19501.IsTangentAt`,
  `Papers.arxiv_2411_19501.spaceFormInner_self_pos_of_isTangentAt`,
  `Papers.arxiv_2411_19501.spaceFormCovDeriv`,
  `Papers.arxiv_2411_19501.deriv_eq_spaceFormCovDeriv_sub`
- `Papers.arxiv_2411_19501.umbilicalSlice`,
  `Papers.arxiv_2411_19501.hypUmbilicalSurface`,
  `Papers.arxiv_2411_19501.sphUmbilicalSurface`,
  `Papers.arxiv_2411_19501.IsHypUmbilical`, `Papers.arxiv_2411_19501.IsSphUmbilical`,
  `Papers.arxiv_2411_19501.isHypUmbilical_iff_causal`
- `Papers.arxiv_2411_19501.hypMeanCurvature`, `Papers.arxiv_2411_19501.sphMeanCurvature`,
  `Papers.arxiv_2411_19501.umbilicalMeanCurvature`,
  `Papers.arxiv_2411_19501.hypUmbilicalNormal`,
  `Papers.arxiv_2411_19501.sphUmbilicalNormal`,
  `Papers.arxiv_2411_19501.hypIntrinsicCurvature`,
  `Papers.arxiv_2411_19501.sphIntrinsicCurvature`

## Source correspondence

- `characterization-curve-v3.tex`:
  - Section 1 (hyperquadric model, `\eqref{me}`, umbilical classification, unit normals,
    `\eqref{hh}`, intrinsic curvature): `spaceFormSign`, `spaceFormInner`, `spaceFormQuadric`,
    `umbilicalSlice`, `IsHypUmbilical`, `IsSphUmbilical`, `hypMeanCurvature`, `sphMeanCurvature`,
    `hypUmbilicalNormal`, `sphUmbilicalNormal`, `hypExtrinsicCurvature`, `hypIntrinsicCurvature`,
    `sphIntrinsicCurvature`.
  - Section 2 (`\eqref{nn}`): `spaceFormCovDeriv`, `deriv_eq_spaceFormCovDeriv_sub`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_19501

open scoped BigOperators
open Set

/-! ### 1. Ambient Metric and Hyperquadric Model -/

section AmbientMetric

/-- Causal sign vector `![1, ..., 1, c]` on `Fin (m + 1)` defining the ambient metric `\eqref{me}`
for the space form of curvature `c ∈ {-1, 1}`. -/
def spaceFormSign (m : ℕ) (c : ℝ) : Fin (m + 1) → ℝ := Fin.snoc (fun _ : Fin m ↦ 1) c
/-- Definitional unfolding of `spaceFormSign`. -/
theorem spaceFormSign_def (m : ℕ) (c : ℝ) :
    spaceFormSign m c = Fin.snoc (fun _ : Fin m ↦ 1) c := rfl
/-- Spatial coordinates `i.castSucc` of `spaceFormSign` equal `1`. -/
@[simp, grind =] theorem spaceFormSign_castSucc (m : ℕ) (c : ℝ) (i : Fin m) :
    spaceFormSign m c i.castSucc = 1 := by simp [spaceFormSign]
/-- Final coordinate `Fin.last m` of `spaceFormSign` equals `c`. -/
@[simp, grind =] theorem spaceFormSign_last (m : ℕ) (c : ℝ) :
    spaceFormSign m c (Fin.last m) = c := by simp [spaceFormSign]
/-- Explicit four-dimensional sign vector `![1, 1, 1, c]`. -/
theorem spaceFormSign_three_eq (c : ℝ) : spaceFormSign 3 c = ![1, 1, 1, c] := by
  ext i; fin_cases i
  · exact spaceFormSign_castSucc 3 c 0
  · exact spaceFormSign_castSucc 3 c 1
  · exact spaceFormSign_castSucc 3 c 2
  · exact spaceFormSign_last 3 c

/-- Any `c ∈ {-1, 1}` satisfies `c ^ 2 = 1`. -/
theorem sq_eq_one_of_eq_neg_one_or_one {c : ℝ} (hc : c = -1 ∨ c = 1) : c ^ 2 = 1 := by
  rcases hc with rfl | rfl <;> norm_num

/-- For `c ∈ {-1, 1}`, `spaceFormSign m c` is a causal sign vector. -/
theorem isCausalSignVec_spaceFormSign {m : ℕ} {c : ℝ} (hc : c = -1 ∨ c = 1) :
    PseudoEuclidean.IsCausalSignVec (spaceFormSign m c) := fun i ↦
  Fin.lastCases (by rw [spaceFormSign_last]; exact sq_eq_one_of_eq_neg_one_or_one hc)
    (fun j ↦ by rw [spaceFormSign_castSucc]; norm_num) i

/-- The product of all coordinates of `spaceFormSign m c` equals `c`. -/
theorem prod_spaceFormSign (m : ℕ) (c : ℝ) :
    (∏ i : Fin (m + 1), spaceFormSign m c i) = c := by
  rw [Fin.prod_univ_castSucc, spaceFormSign_last]; simp

/-- Ambient bilinear pairing `∑ i, x i * y i + c * x (Fin.last m) * y (Fin.last m)`. -/
def spaceFormInner {m : ℕ} (c : ℝ) (x y : Fin (m + 1) → ℝ) : ℝ :=
  PseudoEuclidean.signedInner (spaceFormSign m c) x y
/-- Definitional unfolding of `spaceFormInner`. -/
theorem spaceFormInner_def {m : ℕ} (c : ℝ) (x y : Fin (m + 1) → ℝ) :
    spaceFormInner c x y = PseudoEuclidean.signedInner (spaceFormSign m c) x y := rfl
/-- Coordinate expansion of `spaceFormInner`. -/
@[simp, grind =] theorem spaceFormInner_apply {m : ℕ} (c : ℝ) (x y : Fin (m + 1) → ℝ) :
    spaceFormInner c x y =
      ∑ i : Fin m, x i.castSucc * y i.castSucc + c * x (Fin.last m) * y (Fin.last m) := by
  rw [spaceFormInner_def, PseudoEuclidean.signedInner_apply, Fin.sum_univ_castSucc,
    spaceFormSign_last]; simp [spaceFormSign_castSucc]
/-- Explicit four-dimensional coordinate expansion of `spaceFormInner`. -/
theorem spaceFormInner_three_apply (c : ℝ) (x y : Fin 4 → ℝ) :
    spaceFormInner c x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + c * x 3 * y 3 := by
  rw [spaceFormInner_apply, Fin.sum_univ_three]; rfl
/-- Symmetry of `spaceFormInner`. -/
theorem spaceFormInner_comm {m : ℕ} (c : ℝ) (x y : Fin (m + 1) → ℝ) :
    spaceFormInner c x y = spaceFormInner c y x :=
  PseudoEuclidean.signedInner_comm (spaceFormSign m c) x y
/-- Left zero vanishing of `spaceFormInner`. -/
theorem spaceFormInner_zero_left {m : ℕ} (c : ℝ) (y : Fin (m + 1) → ℝ) :
    spaceFormInner c 0 y = 0 := PseudoEuclidean.signedInner_zero_left (spaceFormSign m c) y
/-- Right zero vanishing of `spaceFormInner`. -/
theorem spaceFormInner_zero_right {m : ℕ} (c : ℝ) (x : Fin (m + 1) → ℝ) :
    spaceFormInner c x 0 = 0 := PseudoEuclidean.signedInner_zero_right (spaceFormSign m c) x
/-- Left additivity of `spaceFormInner`. -/
theorem spaceFormInner_add_left {m : ℕ} (c : ℝ) (x₁ x₂ y : Fin (m + 1) → ℝ) :
    spaceFormInner c (x₁ + x₂) y = spaceFormInner c x₁ y + spaceFormInner c x₂ y :=
  PseudoEuclidean.signedInner_add_left (spaceFormSign m c) x₁ x₂ y
/-- Right additivity of `spaceFormInner`. -/
theorem spaceFormInner_add_right {m : ℕ} (c : ℝ) (x y₁ y₂ : Fin (m + 1) → ℝ) :
    spaceFormInner c x (y₁ + y₂) = spaceFormInner c x y₁ + spaceFormInner c x y₂ :=
  PseudoEuclidean.signedInner_add_right (spaceFormSign m c) x y₁ y₂
/-- Left subtractivity of `spaceFormInner`. -/
theorem spaceFormInner_sub_left {m : ℕ} (c : ℝ) (x₁ x₂ y : Fin (m + 1) → ℝ) :
    spaceFormInner c (x₁ - x₂) y = spaceFormInner c x₁ y - spaceFormInner c x₂ y :=
  PseudoEuclidean.signedInner_sub_left (spaceFormSign m c) x₁ x₂ y
/-- Right subtractivity of `spaceFormInner`. -/
theorem spaceFormInner_sub_right {m : ℕ} (c : ℝ) (x y₁ y₂ : Fin (m + 1) → ℝ) :
    spaceFormInner c x (y₁ - y₂) = spaceFormInner c x y₁ - spaceFormInner c x y₂ :=
  PseudoEuclidean.signedInner_sub_right (spaceFormSign m c) x y₁ y₂
/-- Left scalar homogeneity of `spaceFormInner`. -/
theorem spaceFormInner_smul_left {m : ℕ} (c r : ℝ) (x y : Fin (m + 1) → ℝ) :
    spaceFormInner c (r • x) y = r * spaceFormInner c x y :=
  PseudoEuclidean.signedInner_smul_left (spaceFormSign m c) r x y
/-- Right scalar homogeneity of `spaceFormInner`. -/
theorem spaceFormInner_smul_right {m : ℕ} (c r : ℝ) (x y : Fin (m + 1) → ℝ) :
    spaceFormInner c x (r • y) = r * spaceFormInner c x y :=
  PseudoEuclidean.signedInner_smul_right (spaceFormSign m c) r x y
/-- Left negation compatibility of `spaceFormInner`. -/
theorem spaceFormInner_neg_left {m : ℕ} (c : ℝ) (x y : Fin (m + 1) → ℝ) :
    spaceFormInner c (-x) y = -spaceFormInner c x y :=
  PseudoEuclidean.signedInner_neg_left (spaceFormSign m c) x y
/-- Right negation compatibility of `spaceFormInner`. -/
theorem spaceFormInner_neg_right {m : ℕ} (c : ℝ) (x y : Fin (m + 1) → ℝ) :
    spaceFormInner c x (-y) = -spaceFormInner c x y :=
  PseudoEuclidean.signedInner_neg_right (spaceFormSign m c) x y
/-- Product rule for differentiating `spaceFormInner` along curves `ℝ → Fin (m + 1) → ℝ`. -/
theorem hasDerivAt_spaceFormInner {m : ℕ} (c : ℝ) {u v : ℝ → Fin (m + 1) → ℝ}
    {u' v' : Fin (m + 1) → ℝ} {t : ℝ} (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ spaceFormInner c (u s) (v s))
      (spaceFormInner c u' (v t) + spaceFormInner c (u t) v') t :=
  PseudoEuclidean.hasDerivAt_signedInner (spaceFormSign m c) hu hv

/-- Hyperquadric model of the `m`-dimensional space form of constant curvature `c`:
unit sphere for `c = 1`, upper-sheet hyperboloid for `c = -1`. -/
def spaceFormQuadric (m : ℕ) (c : ℝ) : Set (Fin (m + 1) → ℝ) :=
  {p | spaceFormInner c p p = c ∧ (c = -1 → 0 < p (Fin.last m))}
/-- Definitional unfolding of `spaceFormQuadric`. -/
theorem spaceFormQuadric_def (m : ℕ) (c : ℝ) :
    spaceFormQuadric m c = {p | spaceFormInner c p p = c ∧ (c = -1 → 0 < p (Fin.last m))} := rfl
/-- Membership equivalence for `spaceFormQuadric`. -/
@[simp, grind =] theorem mem_spaceFormQuadric_iff {m : ℕ} {c : ℝ} {p : Fin (m + 1) → ℝ} :
    p ∈ spaceFormQuadric m c ↔ spaceFormInner c p p = c ∧ (c = -1 → 0 < p (Fin.last m)) :=
  Iff.rfl
/-- Every point on `spaceFormQuadric m (-1)` has positive last coordinate. -/
theorem last_pos_of_mem_spaceFormQuadric_neg_one {m : ℕ} {p : Fin (m + 1) → ℝ}
    (hp : p ∈ spaceFormQuadric m (-1)) : 0 < p (Fin.last m) := hp.2 rfl
/-- Every point on `spaceFormQuadric m (-1)` satisfies `1 ≤ p (Fin.last m)`. -/
theorem last_ge_one_of_mem_spaceFormQuadric_neg_one {m : ℕ} {p : Fin (m + 1) → ℝ}
    (hp : p ∈ spaceFormQuadric m (-1)) : 1 ≤ p (Fin.last m) := by
  have hpos := last_pos_of_mem_spaceFormQuadric_neg_one hp
  have hsq : spaceFormInner (-1) p p = -1 := hp.1
  rw [spaceFormInner_apply] at hsq
  have hsum : 0 ≤ ∑ i : Fin m, p i.castSucc * p i.castSucc :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (p i.castSucc)
  nlinarith
/-- Every point on `spaceFormQuadric m c` with `c ∈ {-1, 1}` is nonzero. -/
theorem ne_zero_of_mem_spaceFormQuadric {m : ℕ} {c : ℝ} (hc : c = -1 ∨ c = 1)
    {p : Fin (m + 1) → ℝ} (hp : p ∈ spaceFormQuadric m c) : p ≠ 0 := by
  intro h0; have h := hp.1; rw [h0, spaceFormInner_zero_left] at h
  rcases hc with rfl | rfl <;> norm_num at h

end AmbientMetric

section LayerBridges

/-- Equivalence between membership in `spaceFormQuadric m 1` and the Euclidean unit sphere. -/
theorem mem_spaceFormQuadric_one_iff_mem_sphere {m : ℕ} {p : Fin (m + 1) → ℝ} :
    p ∈ spaceFormQuadric m 1 ↔
      WithLp.toLp 2 p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
  rw [mem_spaceFormQuadric_iff, EuclideanSpace.sphere_zero_eq 1 zero_le_one]
  simp only [Set.mem_ofPred_eq, spaceFormInner_apply, one_mul, Fin.sum_univ_castSucc, sq]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun h1 ↦ by norm_num at h1⟩⟩

/-- Canonical homeomorphism identifying `spaceFormQuadric m 1` with the unit sphere in
`EuclideanSpace ℝ (Fin (m + 1))`. -/
noncomputable def spaceFormQuadricOneHomeomorphSphere (m : ℕ) :
    spaceFormQuadric m 1 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 where
  toFun p := ⟨WithLp.toLp 2 p.1, mem_spaceFormQuadric_one_iff_mem_sphere.mp p.2⟩
  invFun q := ⟨WithLp.ofLp q.1, mem_spaceFormQuadric_one_iff_mem_sphere.mpr q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) ↦ ℝ)).symm.continuous.comp
      continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) ↦ ℝ)).continuous.comp
      continuous_subtype_val).subtype_mk _

/-- Coordinate map sending `p : Fin (m + 1) → ℝ` to `(p (Fin.last m), p ∘ Fin.castSucc)` in
`ℝ × EuclideanSpace ℝ (Fin m)`. -/
noncomputable def toTauCetiHyperboloidVec {m : ℕ} (p : Fin (m + 1) → ℝ) :
    ℝ × EuclideanSpace ℝ (Fin m) :=
  (p (Fin.last m), WithLp.toLp 2 (fun i : Fin m ↦ p i.castSucc))
/-- Definitional unfolding of `toTauCetiHyperboloidVec`. -/
theorem toTauCetiHyperboloidVec_def {m : ℕ} (p : Fin (m + 1) → ℝ) :
    toTauCetiHyperboloidVec p = (p (Fin.last m), WithLp.toLp 2 (fun i : Fin m ↦ p i.castSucc)) :=
  rfl
/-- Time coordinate of `toTauCetiHyperboloidVec`. -/
@[simp] theorem toTauCetiHyperboloidVec_fst {m : ℕ} (p : Fin (m + 1) → ℝ) :
    (toTauCetiHyperboloidVec p).1 = p (Fin.last m) := rfl
/-- Spatial coordinate of `toTauCetiHyperboloidVec`. -/
@[simp] theorem toTauCetiHyperboloidVec_snd {m : ℕ} (p : Fin (m + 1) → ℝ) :
    (toTauCetiHyperboloidVec p).2 = WithLp.toLp 2 (fun i : Fin m ↦ p i.castSucc) := rfl

private lemma toTauCetiHyperboloidVec_zero {m : ℕ} :
    toTauCetiHyperboloidVec (0 : Fin (m + 1) → ℝ) = 0 := by ext <;> rfl

private lemma toTauCetiHyperboloidVec_injective {m : ℕ} :
    Function.Injective (toTauCetiHyperboloidVec (m := m)) := by
  intro p q hpq; ext i
  refine Fin.lastCases (congrArg Prod.fst hpq) (fun j ↦ ?_) i
  exact congrArg (fun x : EuclideanSpace ℝ (Fin m) ↦ x j) (congrArg Prod.snd hpq)

/-- `toTauCetiHyperboloidVec` intertwines `TauCeti.lorentzForm` with `spaceFormInner (-1)`. -/
theorem lorentzForm_toTauCetiHyperboloidVec {m : ℕ} (p q : Fin (m + 1) → ℝ) :
    TauCeti.lorentzForm (toTauCetiHyperboloidVec p) (toTauCetiHyperboloidVec q) =
      spaceFormInner (-1) p q := by
  rw [TauCeti.lorentzForm_apply, toTauCetiHyperboloidVec_fst, toTauCetiHyperboloidVec_fst,
    toTauCetiHyperboloidVec_snd, toTauCetiHyperboloidVec_snd, EuclideanSpace.inner_toLp_toLp,
    spaceFormInner_apply]
  simp only [dotProduct, star_trivial, neg_mul, one_mul, sub_eq_add_neg]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Equivalence between membership in `spaceFormQuadric m (-1)` and `TauCeti.hyperboloid`. -/
theorem mem_spaceFormQuadric_neg_one_iff_mem_hyperboloid {m : ℕ} {p : Fin (m + 1) → ℝ} :
    p ∈ spaceFormQuadric m (-1) ↔
      toTauCetiHyperboloidVec p ∈ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin m)) := by
  rw [mem_spaceFormQuadric_iff, TauCeti.mem_hyperboloid, toTauCetiHyperboloidVec_fst]
  have hnorm : -TauCeti.minkowskiNormSq (toTauCetiHyperboloidVec p) =
      spaceFormInner (-1) p p := by
    rw [← TauCeti.lorentzForm_self, lorentzForm_toTauCetiHyperboloidVec]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2 rfl, by linarith⟩, fun ⟨hpos, hmink⟩ ↦ ⟨by linarith, fun _ ↦ hpos⟩⟩

private lemma continuous_toTauCetiHyperboloidVec {m : ℕ} :
    Continuous (toTauCetiHyperboloidVec (m := m)) :=
  Continuous.prodMk (continuous_apply (Fin.last m))
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun i ↦ continuous_apply i.castSucc))

/-- Canonical homeomorphism identifying `spaceFormQuadric m (-1)` with
`TauCeti.hyperboloid (EuclideanSpace ℝ (Fin m))`. -/
noncomputable def spaceFormQuadricNegOneHomeomorphHyperboloid (m : ℕ) :
    spaceFormQuadric m (-1) ≃ₜ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin m)) where
  toFun p := ⟨toTauCetiHyperboloidVec p.1,
    mem_spaceFormQuadric_neg_one_iff_mem_hyperboloid.mp p.2⟩
  invFun q := ⟨Fin.snoc (fun i : Fin m ↦ q.1.2 i) q.1.1, by
    rw [mem_spaceFormQuadric_neg_one_iff_mem_hyperboloid]
    have hq : toTauCetiHyperboloidVec (Fin.snoc (fun i : Fin m ↦ q.1.2 i) q.1.1) = q.1 := by
      ext <;> simp
    rw [hq]; exact q.2⟩
  left_inv p := Subtype.ext (by ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp) i)
  right_inv q := Subtype.ext (by ext <;> simp)
  continuous_toFun := by
    exact (continuous_toTauCetiHyperboloidVec.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last]; exact continuous_fst.comp continuous_subtype_val
    · simp only [Fin.snoc_castSucc]
      exact (continuous_apply j).comp
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).continuous.comp
          (continuous_snd.comp continuous_subtype_val))

end LayerBridges

/-! ### 2. Tangent Spaces and Induced Levi-Civita Connection -/

section TangentAndConnection

/-- Tangency predicate `⟨p, v⟩_c = 0` at `p` in `(ℝ^{m+1}, ⟨·, ·⟩_c)`. -/
def IsTangentAt {m : ℕ} (c : ℝ) (p v : Fin (m + 1) → ℝ) : Prop := spaceFormInner c p v = 0
/-- Definitional unfolding of `IsTangentAt`. -/
theorem isTangentAt_def {m : ℕ} (c : ℝ) (p v : Fin (m + 1) → ℝ) :
    IsTangentAt c p v = (spaceFormInner c p v = 0) := rfl
/-- Equivalence unfolding `IsTangentAt`. -/
@[simp, grind =] theorem isTangentAt_iff {m : ℕ} {c : ℝ} {p v : Fin (m + 1) → ℝ} :
    IsTangentAt c p v ↔ spaceFormInner c p v = 0 := Iff.rfl
/-- The zero vector is tangent at any point. -/
theorem isTangentAt_zero {m : ℕ} (c : ℝ) (p : Fin (m + 1) → ℝ) : IsTangentAt c p 0 := by simp
/-- Tangent vectors at `p` are closed under addition. -/
theorem IsTangentAt.add {m : ℕ} {c : ℝ} {p u v : Fin (m + 1) → ℝ}
    (hu : IsTangentAt c p u) (hv : IsTangentAt c p v) : IsTangentAt c p (u + v) := by
  rw [isTangentAt_iff, spaceFormInner_add_right, hu, hv, add_zero]
/-- Tangent vectors at `p` are closed under subtraction. -/
theorem IsTangentAt.sub {m : ℕ} {c : ℝ} {p u v : Fin (m + 1) → ℝ}
    (hu : IsTangentAt c p u) (hv : IsTangentAt c p v) : IsTangentAt c p (u - v) := by
  rw [isTangentAt_iff, spaceFormInner_sub_right, hu, hv, sub_zero]
/-- Tangent vectors at `p` are closed under scalar multiplication. -/
theorem IsTangentAt.smul {m : ℕ} {c : ℝ} {p v : Fin (m + 1) → ℝ} (r : ℝ)
    (hv : IsTangentAt c p v) : IsTangentAt c p (r • v) := by
  rw [isTangentAt_iff, spaceFormInner_smul_right, hv, mul_zero]
/-- Tangent vectors at `p` are closed under negation. -/
theorem IsTangentAt.neg {m : ℕ} {c : ℝ} {p v : Fin (m + 1) → ℝ}
    (hv : IsTangentAt c p v) : IsTangentAt c p (-v) := by
  rw [isTangentAt_iff, spaceFormInner_neg_right, hv, neg_zero]

/-- Velocity of a differentiable curve locally lying on `spaceFormQuadric m c` is tangent. -/
theorem isTangentAt_deriv_of_mem_spaceFormQuadric {m : ℕ} {c : ℝ}
    {α : ℝ → Fin (m + 1) → ℝ} {s : ℝ}
    (hmem : ∀ᶠ u in nhds s, α u ∈ spaceFormQuadric m c) (hα : HasDerivAt α (deriv α s) s) :
    IsTangentAt c (α s) (deriv α s) := by
  have hd := hasDerivAt_spaceFormInner c hα hα
  have hev : (fun u ↦ spaceFormInner c (α u) (α u)) =ᶠ[nhds s] (fun _ ↦ c) :=
    hmem.mono fun _ hu ↦ hu.1
  have h0 := (hd.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const s c)
  rw [spaceFormInner_comm c (deriv α s) (α s)] at h0
  rw [isTangentAt_iff]; linarith

private lemma mem_tauCeti_tangent_of_isTangentAt {m : ℕ} {p v : Fin (m + 1) → ℝ}
    (hp : p ∈ spaceFormQuadric m (-1)) (hv : IsTangentAt (-1) p v) :
    toTauCetiHyperboloidVec v ∈ TauCeti.Hyperboloid.tangent
      ⟨toTauCetiHyperboloidVec p, mem_spaceFormQuadric_neg_one_iff_mem_hyperboloid.mp hp⟩ := by
  rw [TauCeti.Hyperboloid.mem_tangent]
  have h0 : TauCeti.lorentzForm (toTauCetiHyperboloidVec p) (toTauCetiHyperboloidVec v) = 0 := by
    rw [lorentzForm_toTauCetiHyperboloidVec]; exact hv
  rw [TauCeti.lorentzForm_apply] at h0; exact sub_eq_zero.mp h0

/-- Positive-semidefiniteness of `spaceFormInner c` on the tangent space `IsTangentAt c p`. -/
theorem spaceFormInner_self_nonneg_of_isTangentAt {m : ℕ} {c : ℝ} (hc : c = -1 ∨ c = 1)
    {p v : Fin (m + 1) → ℝ} (hp : p ∈ spaceFormQuadric m c) (hv : IsTangentAt c p v) :
    0 ≤ spaceFormInner c v v := by
  rcases hc with rfl | rfl
  · let p' : TauCeti.hyperboloid (EuclideanSpace ℝ (Fin m)) :=
      ⟨toTauCetiHyperboloidVec p, mem_spaceFormQuadric_neg_one_iff_mem_hyperboloid.mp hp⟩
    have hbound := TauCeti.Hyperboloid.norm_snd_sq_div_le_lorentzForm_self p'
      ⟨_, mem_tauCeti_tangent_of_isTangentAt hp hv⟩
    rw [lorentzForm_toTauCetiHyperboloidVec] at hbound
    exact (div_nonneg (sq_nonneg _) (sq_nonneg _)).trans hbound
  · rw [spaceFormInner_apply, one_mul]
    exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) (mul_self_nonneg _)

/-- Positive-definiteness (`= 0 ↔ v = 0`) of `spaceFormInner c` on `IsTangentAt c p`. -/
theorem spaceFormInner_self_eq_zero_iff_of_isTangentAt {m : ℕ} {c : ℝ} (hc : c = -1 ∨ c = 1)
    {p v : Fin (m + 1) → ℝ} (hp : p ∈ spaceFormQuadric m c) (hv : IsTangentAt c p v) :
    spaceFormInner c v v = 0 ↔ v = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  rcases hc with rfl | rfl
  · by_contra hne
    let p' : TauCeti.hyperboloid (EuclideanSpace ℝ (Fin m)) :=
      ⟨toTauCetiHyperboloidVec p, mem_spaceFormQuadric_neg_one_iff_mem_hyperboloid.mp hp⟩
    have hv' := mem_tauCeti_tangent_of_isTangentAt hp hv
    have hne' : (⟨toTauCetiHyperboloidVec v, hv'⟩ : TauCeti.Hyperboloid.tangent p') ≠ 0 := by
      intro hsub
      exact hne (toTauCetiHyperboloidVec_injective (by
        simpa [toTauCetiHyperboloidVec_zero] using congrArg Subtype.val hsub))
    have hpos := TauCeti.Hyperboloid.lorentzForm_self_pos p' ⟨_, hv'⟩ hne'
    rw [lorentzForm_toTauCetiHyperboloidVec, h0] at hpos; exact lt_irrefl 0 hpos
  · rw [spaceFormInner_apply, one_mul] at h0
    have hsum : 0 ≤ ∑ i : Fin m, v i.castSucc * v i.castSucc :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hlast : v (Fin.last m) * v (Fin.last m) = 0 := by
      nlinarith [mul_self_nonneg (v (Fin.last m))]
    have hcast : ∑ i : Fin m, v i.castSucc * v i.castSucc = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg (v i.castSucc))] at hcast
    ext i
    exact Fin.lastCases (mul_self_eq_zero.mp hlast)
      (fun j ↦ mul_self_eq_zero.mp (hcast j (Finset.mem_univ j))) i

/-- Strict positivity of `spaceFormInner c v v` for nonzero tangent vectors `v`. -/
theorem spaceFormInner_self_pos_of_isTangentAt {m : ℕ} {c : ℝ} (hc : c = -1 ∨ c = 1)
    {p v : Fin (m + 1) → ℝ} (hp : p ∈ spaceFormQuadric m c) (hv : IsTangentAt c p v)
    (hne : v ≠ 0) : 0 < spaceFormInner c v v :=
  lt_of_le_of_ne (spaceFormInner_self_nonneg_of_isTangentAt hc hp hv)
    (Ne.symm (mt (spaceFormInner_self_eq_zero_iff_of_isTangentAt hc hp hv).mp hne))

/-- Induced Levi-Civita covariant derivative `∇_{α'} V = V' - c ⟨V', α⟩_c α` along `α`. -/
noncomputable def spaceFormCovDeriv {m : ℕ} (c : ℝ) (α V : ℝ → Fin (m + 1) → ℝ) (s : ℝ) :
    Fin (m + 1) → ℝ :=
  deriv V s - (c * spaceFormInner c (deriv V s) (α s)) • α s
/-- Definitional unfolding of `spaceFormCovDeriv`. -/
theorem spaceFormCovDeriv_def {m : ℕ} (c : ℝ) (α V : ℝ → Fin (m + 1) → ℝ) (s : ℝ) :
    spaceFormCovDeriv c α V s = deriv V s - (c * spaceFormInner c (deriv V s) (α s)) • α s := rfl

/-- The induced covariant derivative `spaceFormCovDeriv c α V s` is tangent at `α s`. -/
theorem isTangentAt_spaceFormCovDeriv {m : ℕ} {c : ℝ} (hc : c = -1 ∨ c = 1)
    {α V : ℝ → Fin (m + 1) → ℝ} {s : ℝ} (hα : α s ∈ spaceFormQuadric m c) :
    IsTangentAt c (α s) (spaceFormCovDeriv c α V s) := by
  rw [isTangentAt_iff, spaceFormCovDeriv_def, spaceFormInner_sub_right, spaceFormInner_smul_right,
    hα.1, spaceFormInner_comm c (α s) (deriv V s)]
  have hc2 : c * c = 1 := by simpa [sq] using sq_eq_one_of_eq_neg_one_or_one hc
  calc
    spaceFormInner c (deriv V s) (α s) - c * spaceFormInner c (deriv V s) (α s) * c
        = spaceFormInner c (deriv V s) (α s) * (1 - c * c) := by ring
    _ = 0 := by rw [hc2]; ring

/-- Differentiating `⟨α u, V u⟩_c = 0` yields `⟨V', α⟩_c + ⟨V, α'⟩_c = 0`. -/
theorem spaceFormInner_deriv_add_eq_zero_of_isTangentAt {m : ℕ} {c : ℝ}
    {α V : ℝ → Fin (m + 1) → ℝ} {s : ℝ}
    (hα : HasDerivAt α (deriv α s) s) (hV : HasDerivAt V (deriv V s) s)
    (htan : ∀ᶠ u in nhds s, IsTangentAt c (α u) (V u)) :
    spaceFormInner c (deriv V s) (α s) + spaceFormInner c (V s) (deriv α s) = 0 := by
  have hd := hasDerivAt_spaceFormInner c hα hV
  have hev : (fun u ↦ spaceFormInner c (α u) (V u)) =ᶠ[nhds s] (fun _ ↦ (0 : ℝ)) :=
    htan.mono fun _ hu ↦ hu
  have h0 := (hd.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const s (0 : ℝ))
  rw [spaceFormInner_comm c (deriv α s) (V s), spaceFormInner_comm c (α s) (deriv V s)] at h0
  linarith

/-- Ambient Gauss formula `\eqref{nn}`: `∇^0_{α'} V = ∇_{α'} V - c ⟨α', V⟩_c α`. -/
theorem deriv_eq_spaceFormCovDeriv_sub {m : ℕ} {c : ℝ} {α V : ℝ → Fin (m + 1) → ℝ} {s : ℝ}
    (hα : HasDerivAt α (deriv α s) s) (hV : HasDerivAt V (deriv V s) s)
    (htan : ∀ᶠ u in nhds s, IsTangentAt c (α u) (V u)) :
    deriv V s = spaceFormCovDeriv c α V s - (c * spaceFormInner c (deriv α s) (V s)) • α s := by
  have horth := spaceFormInner_deriv_add_eq_zero_of_isTangentAt hα hV htan
  rw [spaceFormInner_comm c (V s) (deriv α s)] at horth
  have hneg : spaceFormInner c (deriv V s) (α s) = -spaceFormInner c (deriv α s) (V s) := by
    linarith
  rw [spaceFormCovDeriv_def, hneg]
  ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Induced covariant derivative expressed as `∇_{α'} V = ∇^0_{α'} V + c ⟨α', V⟩_c α`. -/
theorem spaceFormCovDeriv_eq_deriv_add {m : ℕ} {c : ℝ} {α V : ℝ → Fin (m + 1) → ℝ} {s : ℝ}
    (hα : HasDerivAt α (deriv α s) s) (hV : HasDerivAt V (deriv V s) s)
    (htan : ∀ᶠ u in nhds s, IsTangentAt c (α u) (V u)) :
    spaceFormCovDeriv c α V s = deriv V s + (c * spaceFormInner c (deriv α s) (V s)) • α s := by
  rw [deriv_eq_spaceFormCovDeriv_sub hα hV htan]; simp

/-- When `V s` is orthogonal to `α' s`, `spaceFormCovDeriv` equals the ambient derivative. -/
theorem spaceFormCovDeriv_eq_deriv_of_orth {m : ℕ} {c : ℝ} {α V : ℝ → Fin (m + 1) → ℝ} {s : ℝ}
    (hα : HasDerivAt α (deriv α s) s) (hV : HasDerivAt V (deriv V s) s)
    (htan : ∀ᶠ u in nhds s, IsTangentAt c (α u) (V u))
    (horth : spaceFormInner c (deriv α s) (V s) = 0) :
    spaceFormCovDeriv c α V s = deriv V s := by
  rw [spaceFormCovDeriv_eq_deriv_add hα hV htan, horth, mul_zero, zero_smul, add_zero]

/-- For a unit-speed curve `α`, `∇_{α'} α' = α'' + c α`. -/
theorem spaceFormCovDeriv_deriv_of_unitSpeed {m : ℕ} {c : ℝ} {α : ℝ → Fin (m + 1) → ℝ} {s : ℝ}
    (hα : HasDerivAt α (deriv α s) s) (hα2 : HasDerivAt (deriv α) (deriv (deriv α) s) s)
    (htan : ∀ᶠ u in nhds s, IsTangentAt c (α u) (deriv α u))
    (hunit : spaceFormInner c (deriv α s) (deriv α s) = 1) :
    spaceFormCovDeriv c α (deriv α) s = deriv (deriv α) s + c • α s := by
  rw [spaceFormCovDeriv_eq_deriv_add hα hα2 htan, hunit, mul_one]

/-- Metric compatibility of `spaceFormCovDeriv` for differentiable tangent vector fields. -/
theorem hasDerivAt_spaceFormInner_of_isTangentAt {m : ℕ} {c : ℝ}
    {α V W : ℝ → Fin (m + 1) → ℝ} {s : ℝ}
    (hV : DifferentiableAt ℝ V s) (hW : DifferentiableAt ℝ W s)
    (hVT : IsTangentAt c (α s) (V s)) (hWT : IsTangentAt c (α s) (W s)) :
    HasDerivAt (fun u ↦ spaceFormInner c (V u) (W u))
      (spaceFormInner c (spaceFormCovDeriv c α V s) (W s) +
        spaceFormInner c (V s) (spaceFormCovDeriv c α W s)) s := by
  have hd := hasDerivAt_spaceFormInner c hV.hasDerivAt hW.hasDerivAt
  have h1 : spaceFormInner c (spaceFormCovDeriv c α V s) (W s) =
      spaceFormInner c (deriv V s) (W s) := by
    rw [spaceFormCovDeriv_def, spaceFormInner_sub_left, spaceFormInner_smul_left,
      hWT, mul_zero, sub_zero]
  have h2 : spaceFormInner c (V s) (spaceFormCovDeriv c α W s) =
      spaceFormInner c (V s) (deriv W s) := by
    rw [spaceFormCovDeriv_def, spaceFormInner_sub_right, spaceFormInner_smul_right,
      spaceFormInner_comm c (V s) (α s), hVT, mul_zero, sub_zero]
  rwa [h1, h2]

/-- Additivity of `spaceFormCovDeriv`. -/
theorem spaceFormCovDeriv_add {m : ℕ} {c : ℝ} {α V W : ℝ → Fin (m + 1) → ℝ} {s : ℝ}
    (hV : DifferentiableAt ℝ V s) (hW : DifferentiableAt ℝ W s) :
    spaceFormCovDeriv c α (fun u ↦ V u + W u) s =
      spaceFormCovDeriv c α V s + spaceFormCovDeriv c α W s := by
  have hd : deriv (fun u ↦ V u + W u) s = deriv V s + deriv W s :=
    (hV.hasDerivAt.add hW.hasDerivAt).deriv
  rw [spaceFormCovDeriv_def, spaceFormCovDeriv_def, spaceFormCovDeriv_def, hd,
    spaceFormInner_add_left, mul_add, add_smul]; abel

/-- Constant scalar homogeneity of `spaceFormCovDeriv`. -/
theorem spaceFormCovDeriv_smul_const {m : ℕ} (c r : ℝ) (α V : ℝ → Fin (m + 1) → ℝ) (s : ℝ) :
    spaceFormCovDeriv c α (fun u ↦ r • V u) s = r • spaceFormCovDeriv c α V s := by
  rw [spaceFormCovDeriv_def, spaceFormCovDeriv_def, deriv_fun_const_smul_field,
    spaceFormInner_smul_left, smul_sub, smul_smul]
  congr 2; ring

/-- Leibniz rule for multiplying a tangent field `V` by a scalar function `f`. -/
theorem spaceFormCovDeriv_smul_fn {m : ℕ} {c : ℝ} {α V : ℝ → Fin (m + 1) → ℝ}
    {f : ℝ → ℝ} {s : ℝ} (hf : DifferentiableAt ℝ f s) (hV : DifferentiableAt ℝ V s)
    (hVT : IsTangentAt c (α s) (V s)) :
    spaceFormCovDeriv c α (fun u ↦ f u • V u) s =
      deriv f s • V s + f s • spaceFormCovDeriv c α V s := by
  have hd : deriv (fun u ↦ f u • V u) s = f s • deriv V s + deriv f s • V s :=
    (hf.hasDerivAt.smul hV.hasDerivAt).deriv
  rw [spaceFormCovDeriv_def, spaceFormCovDeriv_def, hd, spaceFormInner_add_left,
    spaceFormInner_smul_left, spaceFormInner_smul_left, spaceFormInner_comm c (V s) (α s),
    hVT, mul_zero, add_zero, smul_sub, smul_smul]
  have hmul : c * (f s * spaceFormInner c (deriv V s) (α s)) =
      f s * (c * spaceFormInner c (deriv V s) (α s)) := by ring
  rw [hmul]; abel

end TangentAndConnection

/-! ### 3. Totally Umbilical Slices and Classification -/

section UmbilicalClassification

/-- Hyperplane slice `U_{a, σ} = {p ∈ spaceFormQuadric m c | ⟨p, a⟩_c = σ}`. -/
def umbilicalSlice (m : ℕ) (c : ℝ) (a : Fin (m + 1) → ℝ) (σ : ℝ) : Set (Fin (m + 1) → ℝ) :=
  {p ∈ spaceFormQuadric m c | spaceFormInner c p a = σ}
/-- Definitional unfolding of `umbilicalSlice`. -/
theorem umbilicalSlice_def (m : ℕ) (c : ℝ) (a : Fin (m + 1) → ℝ) (σ : ℝ) :
    umbilicalSlice m c a σ = {p ∈ spaceFormQuadric m c | spaceFormInner c p a = σ} := rfl
/-- Membership equivalence for `umbilicalSlice`. -/
@[simp, grind =] theorem mem_umbilicalSlice_iff {m : ℕ} {c : ℝ} {a : Fin (m + 1) → ℝ} {σ : ℝ}
    {p : Fin (m + 1) → ℝ} :
    p ∈ umbilicalSlice m c a σ ↔ p ∈ spaceFormQuadric m c ∧ spaceFormInner c p a = σ := Iff.rfl

/-- Totally umbilical surface `U^h_{a, σ}` in hyperbolic `3`-space `ℍ³`. -/
def hypUmbilicalSurface (a : Fin 4 → ℝ) (σ : ℝ) : Set (Fin 4 → ℝ) := umbilicalSlice 3 (-1) a σ
/-- Definitional unfolding of `hypUmbilicalSurface`. -/
theorem hypUmbilicalSurface_def (a : Fin 4 → ℝ) (σ : ℝ) :
    hypUmbilicalSurface a σ = umbilicalSlice 3 (-1) a σ := rfl
/-- Membership equivalence for `hypUmbilicalSurface`. -/
@[simp, grind =] theorem mem_hypUmbilicalSurface_iff {a : Fin 4 → ℝ} {σ : ℝ} {p : Fin 4 → ℝ} :
    p ∈ hypUmbilicalSurface a σ ↔ p ∈ spaceFormQuadric 3 (-1) ∧ spaceFormInner (-1) p a = σ :=
  Iff.rfl

/-- Totally umbilical surface `U^s_{a, σ}` in the unit `3`-sphere `𝕊³`. -/
def sphUmbilicalSurface (a : Fin 4 → ℝ) (σ : ℝ) : Set (Fin 4 → ℝ) := umbilicalSlice 3 1 a σ
/-- Definitional unfolding of `sphUmbilicalSurface`. -/
theorem sphUmbilicalSurface_def (a : Fin 4 → ℝ) (σ : ℝ) :
    sphUmbilicalSurface a σ = umbilicalSlice 3 1 a σ := rfl
/-- Membership equivalence for `sphUmbilicalSurface`. -/
@[simp, grind =] theorem mem_sphUmbilicalSurface_iff {a : Fin 4 → ℝ} {σ : ℝ} {p : Fin 4 → ℝ} :
    p ∈ sphUmbilicalSurface a σ ↔ p ∈ spaceFormQuadric 3 1 ∧ spaceFormInner 1 p a = σ :=
  Iff.rfl

/-- Hyperbolic totally geodesic hyperplane condition: `⟨a, a⟩_{-1} = 1` and `σ = 0`. -/
def IsHypTotallyGeodesic (m : ℕ) (a : Fin (m + 1) → ℝ) (σ : ℝ) : Prop :=
  spaceFormInner (-1) a a = 1 ∧ σ = 0
/-- Definitional unfolding of `IsHypTotallyGeodesic`. -/
theorem isHypTotallyGeodesic_def (m : ℕ) (a : Fin (m + 1) → ℝ) (σ : ℝ) :
    IsHypTotallyGeodesic m a σ = (spaceFormInner (-1) a a = 1 ∧ σ = 0) := rfl
/-- Equivalence unfolding `IsHypTotallyGeodesic`. -/
@[simp, grind =] theorem isHypTotallyGeodesic_iff {m : ℕ} {a : Fin (m + 1) → ℝ} {σ : ℝ} :
    IsHypTotallyGeodesic m a σ ↔ spaceFormInner (-1) a a = 1 ∧ σ = 0 := Iff.rfl

/-- Hyperbolic equidistant hypersurface condition: `⟨a, a⟩_{-1} = 1` and `σ ≠ 0`. -/
def IsHypEquidistant (m : ℕ) (a : Fin (m + 1) → ℝ) (σ : ℝ) : Prop :=
  spaceFormInner (-1) a a = 1 ∧ σ ≠ 0
/-- Definitional unfolding of `IsHypEquidistant`. -/
theorem isHypEquidistant_def (m : ℕ) (a : Fin (m + 1) → ℝ) (σ : ℝ) :
    IsHypEquidistant m a σ = (spaceFormInner (-1) a a = 1 ∧ σ ≠ 0) := rfl
/-- Equivalence unfolding `IsHypEquidistant`. -/
@[simp, grind =] theorem isHypEquidistant_iff {m : ℕ} {a : Fin (m + 1) → ℝ} {σ : ℝ} :
    IsHypEquidistant m a σ ↔ spaceFormInner (-1) a a = 1 ∧ σ ≠ 0 := Iff.rfl

/-- Hyperbolic horosphere condition: `a ≠ 0`, `⟨a, a⟩_{-1} = 0`, `σ ≠ 0`, and nonempty slice. -/
def IsHypHorosphere (m : ℕ) (a : Fin (m + 1) → ℝ) (σ : ℝ) : Prop :=
  a ≠ 0 ∧ spaceFormInner (-1) a a = 0 ∧ σ ≠ 0 ∧ (umbilicalSlice m (-1) a σ).Nonempty
/-- Definitional unfolding of `IsHypHorosphere`. -/
theorem isHypHorosphere_def (m : ℕ) (a : Fin (m + 1) → ℝ) (σ : ℝ) :
    IsHypHorosphere m a σ =
      (a ≠ 0 ∧ spaceFormInner (-1) a a = 0 ∧ σ ≠ 0 ∧ (umbilicalSlice m (-1) a σ).Nonempty) :=
  rfl
/-- Equivalence unfolding `IsHypHorosphere`. -/
@[simp, grind =] theorem isHypHorosphere_iff {m : ℕ} {a : Fin (m + 1) → ℝ} {σ : ℝ} :
    IsHypHorosphere m a σ ↔
      a ≠ 0 ∧ spaceFormInner (-1) a a = 0 ∧ σ ≠ 0 ∧ (umbilicalSlice m (-1) a σ).Nonempty :=
  Iff.rfl

/-- Hyperbolic geodesic sphere condition: `⟨a, a⟩_{-1} = -1`, `1 < |σ|`, and nonempty slice. -/
def IsHypGeodesicSphere (m : ℕ) (a : Fin (m + 1) → ℝ) (σ : ℝ) : Prop :=
  spaceFormInner (-1) a a = -1 ∧ 1 < |σ| ∧ (umbilicalSlice m (-1) a σ).Nonempty
/-- Definitional unfolding of `IsHypGeodesicSphere`. -/
theorem isHypGeodesicSphere_def (m : ℕ) (a : Fin (m + 1) → ℝ) (σ : ℝ) :
    IsHypGeodesicSphere m a σ =
      (spaceFormInner (-1) a a = -1 ∧ 1 < |σ| ∧ (umbilicalSlice m (-1) a σ).Nonempty) := rfl
/-- Equivalence unfolding `IsHypGeodesicSphere`. -/
@[simp, grind =] theorem isHypGeodesicSphere_iff {m : ℕ} {a : Fin (m + 1) → ℝ} {σ : ℝ} :
    IsHypGeodesicSphere m a σ ↔
      spaceFormInner (-1) a a = -1 ∧ 1 < |σ| ∧ (umbilicalSlice m (-1) a σ).Nonempty :=
  Iff.rfl

/-- Hyperbolic totally umbilical hypersurface classification predicate. -/
def IsHypUmbilical (m : ℕ) (a : Fin (m + 1) → ℝ) (σ : ℝ) : Prop :=
  IsHypTotallyGeodesic m a σ ∨ IsHypEquidistant m a σ ∨
    IsHypHorosphere m a σ ∨ IsHypGeodesicSphere m a σ
/-- Definitional unfolding of `IsHypUmbilical`. -/
theorem isHypUmbilical_def (m : ℕ) (a : Fin (m + 1) → ℝ) (σ : ℝ) :
    IsHypUmbilical m a σ =
      (IsHypTotallyGeodesic m a σ ∨ IsHypEquidistant m a σ ∨
        IsHypHorosphere m a σ ∨ IsHypGeodesicSphere m a σ) := rfl
/-- Equivalence unfolding `IsHypUmbilical`. -/
@[simp, grind =] theorem isHypUmbilical_iff {m : ℕ} {a : Fin (m + 1) → ℝ} {σ : ℝ} :
    IsHypUmbilical m a σ ↔
      IsHypTotallyGeodesic m a σ ∨ IsHypEquidistant m a σ ∨
        IsHypHorosphere m a σ ∨ IsHypGeodesicSphere m a σ :=
  Iff.rfl

/-- Totally geodesic and equidistant slices are disjoint. -/
theorem not_isHypTotallyGeodesic_and_isHypEquidistant {m : ℕ} {a : Fin (m + 1) → ℝ} {σ : ℝ} :
    ¬ (IsHypTotallyGeodesic m a σ ∧ IsHypEquidistant m a σ) := fun ⟨h1, h2⟩ ↦ h2.2 h1.2
/-- Totally geodesic slices and horospheres are disjoint. -/
theorem not_isHypTotallyGeodesic_and_isHypHorosphere {m : ℕ} {a : Fin (m + 1) → ℝ} {σ : ℝ} :
    ¬ (IsHypTotallyGeodesic m a σ ∧ IsHypHorosphere m a σ) :=
  fun ⟨h1, h2⟩ ↦ by linarith [h1.1, h2.2.1]
/-- Totally geodesic slices and geodesic spheres are disjoint. -/
theorem not_isHypTotallyGeodesic_and_isHypGeodesicSphere {m : ℕ} {a : Fin (m + 1) → ℝ} {σ : ℝ} :
    ¬ (IsHypTotallyGeodesic m a σ ∧ IsHypGeodesicSphere m a σ) :=
  fun ⟨h1, h2⟩ ↦ by linarith [h1.1, h2.1]
/-- Equidistant slices and horospheres are disjoint. -/
theorem not_isHypEquidistant_and_isHypHorosphere {m : ℕ} {a : Fin (m + 1) → ℝ} {σ : ℝ} :
    ¬ (IsHypEquidistant m a σ ∧ IsHypHorosphere m a σ) :=
  fun ⟨h1, h2⟩ ↦ by linarith [h1.1, h2.2.1]
/-- Equidistant slices and geodesic spheres are disjoint. -/
theorem not_isHypEquidistant_and_isHypGeodesicSphere {m : ℕ} {a : Fin (m + 1) → ℝ} {σ : ℝ} :
    ¬ (IsHypEquidistant m a σ ∧ IsHypGeodesicSphere m a σ) :=
  fun ⟨h1, h2⟩ ↦ by linarith [h1.1, h2.1]
/-- Horospheres and geodesic spheres are disjoint. -/
theorem not_isHypHorosphere_and_isHypGeodesicSphere {m : ℕ} {a : Fin (m + 1) → ℝ} {σ : ℝ} :
    ¬ (IsHypHorosphere m a σ ∧ IsHypGeodesicSphere m a σ) :=
  fun ⟨h1, h2⟩ ↦ by linarith [h1.2.1, h2.1]

private lemma sum_castSucc_smul_mul {m : ℕ} (r : ℝ) (f g : Fin m → ℝ) :
    ∑ i : Fin m, (r * f i) * g i = r * ∑ i : Fin m, f i * g i := by
  simp_rw [mul_assoc, ← Finset.mul_sum]

private lemma sum_castSucc_smul_sq {m : ℕ} (r : ℝ) (f : Fin m → ℝ) :
    ∑ i : Fin m, (r * f i) * (r * f i) = r ^ 2 * ∑ i : Fin m, f i * f i := by
  calc
    ∑ i : Fin m, (r * f i) * (r * f i) = ∑ i : Fin m, r ^ 2 * (f i * f i) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = r ^ 2 * ∑ i : Fin m, f i * f i := by rw [← Finset.mul_sum]

private lemma nonempty_umbilicalSlice_hyp_spacelike {m : ℕ} {a : Fin (m + 1) → ℝ}
    (ha : spaceFormInner (-1) a a = 1) (σ : ℝ) :
    (umbilicalSlice m (-1) a σ).Nonempty := by
  let S : ℝ := ∑ i : Fin m, a i.castSucc * a i.castSucc
  have ha_eq : S - a (Fin.last m) * a (Fin.last m) = 1 := by
    rw [spaceFormInner_apply] at ha; dsimp only [S]; linarith
  have hS_ge : 1 ≤ S := by nlinarith [mul_self_nonneg (a (Fin.last m))]
  let r : ℝ := Real.sqrt S
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr_sq : r ^ 2 = S := Real.sq_sqrt (by linarith)
  let s : ℝ := Real.sqrt (1 + σ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 1 + σ ^ 2 := Real.sq_sqrt (by positivity)
  let u : ℝ := σ * r + a (Fin.last m) * s
  let pt : ℝ := r * s + σ * a (Fin.last m)
  have hpt_pos : 0 < pt := by
    have h1 : (σ * a (Fin.last m)) ^ 2 < (r * s) ^ 2 := by
      have : (r * s) ^ 2 - (σ * a (Fin.last m)) ^ 2 =
          r ^ 2 * s ^ 2 - σ ^ 2 * a (Fin.last m) ^ 2 := by ring
      rw [hr_sq, hs_sq] at this; nlinarith [sq_nonneg (a (Fin.last m)), sq_nonneg σ]
    nlinarith [abs_lt_of_sq_lt_sq' h1 (mul_pos hr_pos hs_pos).le]
  let p : Fin (m + 1) → ℝ := Fin.snoc (fun i : Fin m ↦ (u / r) * a i.castSucc) pt
  have hp_last : p (Fin.last m) = pt := by simp [p]
  have hp_cast : ∀ i : Fin m, p i.castSucc = (u / r) * a i.castSucc := fun i ↦ by simp [p]
  refine ⟨p, mem_umbilicalSlice_iff.mpr ⟨⟨?_, fun _ ↦ hp_last ▸ hpt_pos⟩, ?_⟩⟩
  · rw [spaceFormInner_apply, hp_last]; simp_rw [hp_cast, sum_castSucc_smul_sq]
    change (u / r) ^ 2 * S + -1 * pt * pt = -1
    rw [← hr_sq, show (u / r) ^ 2 * r ^ 2 + -1 * pt * pt = u ^ 2 - pt ^ 2 by
      field_simp [hr_pos.ne']; ring]
    have halg : u ^ 2 - pt ^ 2 =
        (σ ^ 2 - s ^ 2) * r ^ 2 + (s ^ 2 - σ ^ 2) * (a (Fin.last m) * a (Fin.last m)) := by
      dsimp only [u, pt]; ring
    rw [halg, hr_sq, hs_sq]; nlinarith [ha_eq]
  · rw [spaceFormInner_apply, hp_last]; simp_rw [hp_cast, sum_castSucc_smul_mul]
    change (u / r) * S + -1 * pt * a (Fin.last m) = σ
    rw [← hr_sq, show (u / r) * r ^ 2 + -1 * pt * a (Fin.last m) = u * r - pt * a (Fin.last m) by
      field_simp [hr_pos.ne']; ring]
    have halg : u * r - pt * a (Fin.last m) = σ * (r ^ 2 - a (Fin.last m) * a (Fin.last m)) := by
      dsimp only [u, pt]; ring
    rw [halg, hr_sq, ha_eq, mul_one]

/-- Every hyperbolic totally geodesic slice is nonempty. -/
theorem IsHypTotallyGeodesic.nonempty_umbilicalSlice {m : ℕ} {a : Fin (m + 1) → ℝ} {σ : ℝ}
    (h : IsHypTotallyGeodesic m a σ) : (umbilicalSlice m (-1) a σ).Nonempty :=
  nonempty_umbilicalSlice_hyp_spacelike h.1 σ

/-- Every hyperbolic equidistant slice is nonempty. -/
theorem IsHypEquidistant.nonempty_umbilicalSlice {m : ℕ} {a : Fin (m + 1) → ℝ} {σ : ℝ}
    (h : IsHypEquidistant m a σ) : (umbilicalSlice m (-1) a σ).Nonempty :=
  nonempty_umbilicalSlice_hyp_spacelike h.1 σ

private lemma spatial_cauchy_schwarz {m : ℕ} (p a : Fin (m + 1) → ℝ) :
    (∑ i : Fin m, p i.castSucc * a i.castSucc) ^ 2 ≤
      (∑ i : Fin m, p i.castSucc ^ 2) * (∑ i : Fin m, a i.castSucc ^ 2) := by
  let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i : Fin m ↦ p i.castSucc)
  let y : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i : Fin m ↦ a i.castSucc)
  have hcs := abs_real_inner_le_norm x y
  have hsq := sq_le_sq' (neg_le_of_abs_le hcs) (le_of_abs_le hcs)
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hsq
  have hinner : inner ℝ x y = ∑ i : Fin m, p i.castSucc * a i.castSucc := by
    rw [EuclideanSpace.inner_toLp_toLp]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  simpa [x, y, hinner] using hsq

private lemma last_mul_sigma_neg_of_mem_umbilicalSlice {m : ℕ} {a p : Fin (m + 1) → ℝ} {σ : ℝ}
    (ha_ne : a ≠ 0) (ha_le : spaceFormInner (-1) a a ≤ 0) (hp : p ∈ umbilicalSlice m (-1) a σ) :
    a (Fin.last m) * σ < 0 := by
  have ha_sq : ∑ i : Fin m, a i.castSucc ^ 2 ≤ a (Fin.last m) ^ 2 := by
    rw [spaceFormInner_apply] at ha_le
    have h2 : ∑ i : Fin m, a i.castSucc * a i.castSucc = ∑ i : Fin m, a i.castSucc ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
    linarith
  have hat_ne : a (Fin.last m) ≠ 0 := by
    intro h0; rw [h0] at ha_sq
    have h0' : ∑ i : Fin m, a i.castSucc ^ 2 = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at h0'
    exact ha_ne (by
      ext i; exact Fin.lastCases h0 (fun j ↦ sq_eq_zero_iff.mp (h0' j (Finset.mem_univ j))) i)
  have hp_pos : 0 < p (Fin.last m) := hp.1.2 rfl
  have hp_lt : ∑ i : Fin m, p i.castSucc ^ 2 < p (Fin.last m) ^ 2 := by
    have h1 := hp.1.1; rw [spaceFormInner_apply] at h1
    have h2 : ∑ i : Fin m, p i.castSucc * p i.castSucc = ∑ i : Fin m, p i.castSucc ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
    linarith
  have hstrict : (∑ i : Fin m, p i.castSucc * a i.castSucc) ^ 2 <
      (p (Fin.last m) * |a (Fin.last m)|) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left ha_sq
      (Finset.sum_nonneg (s := Finset.univ) fun (i : Fin m) _ ↦ sq_nonneg (p i.castSucc))
    have h2 := mul_lt_mul_of_pos_right hp_lt (sq_pos_of_ne_zero hat_ne)
    calc
      (∑ i : Fin m, p i.castSucc * a i.castSucc) ^ 2 ≤ _ := spatial_cauchy_schwarz p a
      _ ≤ (∑ i : Fin m, p i.castSucc ^ 2) * a (Fin.last m) ^ 2 := h1
      _ < p (Fin.last m) ^ 2 * a (Fin.last m) ^ 2 := h2
      _ = (p (Fin.last m) * |a (Fin.last m)|) ^ 2 := by rw [mul_pow, sq_abs]
  have hbounds := abs_lt_of_sq_lt_sq' hstrict (mul_pos hp_pos (abs_pos.mpr hat_ne)).le
  have hσeq : σ = ∑ i : Fin m, p i.castSucc * a i.castSucc - p (Fin.last m) * a (Fin.last m) := by
    have h2 := hp.2; rw [spaceFormInner_apply] at h2; linarith
  rw [hσeq]
  rcases lt_or_gt_of_ne hat_ne with hlt | hgt
  · rw [abs_of_neg hlt] at hbounds; nlinarith
  · rw [abs_of_pos hgt] at hbounds; nlinarith

/-- For a nonzero null vector `a` and `σ ≠ 0`, `umbilicalSlice m (-1) a σ` is nonempty iff
`a (Fin.last m) * σ < 0`. -/
theorem nonempty_umbilicalSlice_horosphere_iff {m : ℕ}
    {a : Fin (m + 1) → ℝ} {σ : ℝ}
    (ha_ne : a ≠ 0) (ha_null : spaceFormInner (-1) a a = 0) (hσ : σ ≠ 0) :
    (umbilicalSlice m (-1) a σ).Nonempty ↔ a (Fin.last m) * σ < 0 := by
  refine ⟨fun ⟨_, hp⟩ ↦ last_mul_sigma_neg_of_mem_umbilicalSlice ha_ne ha_null.le hp, fun hneg ↦ ?_⟩
  let S : ℝ := ∑ i : Fin m, a i.castSucc * a i.castSucc
  have ha_eq : S = a (Fin.last m) ^ 2 := by
    rw [spaceFormInner_apply] at ha_null; dsimp only [S]; linarith
  have hat_ne : a (Fin.last m) ≠ 0 := fun h0 ↦ by rw [h0] at hneg; norm_num at hneg
  let k : ℝ := -σ / a (Fin.last m)
  have hk_pos : 0 < k := by
    rw [show k = -(a (Fin.last m) * σ) / a (Fin.last m) ^ 2 by dsimp only [k]; field_simp [hat_ne]]
    exact div_pos (neg_pos.mpr hneg) (sq_pos_of_ne_zero hat_ne)
  let t : ℝ := (1 - k ^ 2) / (2 * k * a (Fin.last m))
  let pt : ℝ := (1 + k ^ 2) / (2 * k)
  let p : Fin (m + 1) → ℝ := Fin.snoc (fun i : Fin m ↦ t * a i.castSucc) pt
  have hp_last : p (Fin.last m) = pt := by simp [p]
  have hp_cast : ∀ i : Fin m, p i.castSucc = t * a i.castSucc := fun i ↦ by simp [p]
  refine ⟨p, mem_umbilicalSlice_iff.mpr
    ⟨⟨?_, fun _ ↦ hp_last ▸ div_pos (by positivity) (by positivity)⟩, ?_⟩⟩
  · rw [spaceFormInner_apply, hp_last]; simp_rw [hp_cast, sum_castSucc_smul_sq]
    change t ^ 2 * S + -1 * pt * pt = -1
    rw [ha_eq]; dsimp only [t, pt, k]; field_simp [hat_ne, hσ]; ring
  · rw [spaceFormInner_apply, hp_last]; simp_rw [hp_cast, sum_castSucc_smul_mul]
    change t * S + -1 * pt * a (Fin.last m) = σ
    rw [ha_eq]; dsimp only [t, pt, k]; field_simp [hat_ne, hσ]; ring

/-- For a timelike vector `a` (`⟨a, a⟩_{-1} = -1`) and `1 < |σ|`, `umbilicalSlice m (-1) a σ` is
nonempty iff `a (Fin.last m) * σ < 0` when `1 ≤ m`. -/
theorem nonempty_umbilicalSlice_geodesicSphere_iff {m : ℕ} (hm : 1 ≤ m)
    {a : Fin (m + 1) → ℝ} {σ : ℝ}
    (ha : spaceFormInner (-1) a a = -1) (hσ : 1 < |σ|) :
    (umbilicalSlice m (-1) a σ).Nonempty ↔ a (Fin.last m) * σ < 0 := by
  have ha_ne : a ≠ 0 := fun h0 ↦ by rw [h0, spaceFormInner_zero_left] at ha; norm_num at ha
  refine ⟨fun ⟨_, hp⟩ ↦ last_mul_sigma_neg_of_mem_umbilicalSlice ha_ne (by linarith) hp, ?_⟩
  intro hneg
  let S : ℝ := ∑ i : Fin m, a i.castSucc ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have ha_eq : a (Fin.last m) ^ 2 = 1 + S := by
    rw [spaceFormInner_apply] at ha
    have hS : S = ∑ i : Fin m, a i.castSucc * a i.castSucc :=
      Finset.sum_congr rfl fun _ _ ↦ sq _
    linarith
  have hat_ne : a (Fin.last m) ≠ 0 := fun h0 ↦ by rw [h0] at hneg; norm_num at hneg
  let R := Real.sqrt S; have hR_sq : R ^ 2 = S := Real.sq_sqrt hS_nonneg
  let A := |a (Fin.last m)|; have hA_pos : 0 < A := abs_pos.mpr hat_ne
  have hA_sq : A ^ 2 = 1 + R ^ 2 := by dsimp only [A]; rw [sq_abs, ha_eq, hR_sq]
  let B := |σ|; have hB_pos : 0 < B := by linarith
  let T := Real.sqrt (B ^ 2 - 1); have hT_sq : T ^ 2 = B ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  let pt := A * B - R * T
  have hpt_pos : 0 < pt := by
    have hlt : (R * T) ^ 2 < (A * B) ^ 2 := by
      have hB_sq : B ^ 2 = 1 + T ^ 2 := by linarith [hT_sq]
      nlinarith [sq_nonneg R, sq_nonneg T, hA_sq]
    linarith [(abs_lt_of_sq_lt_sq' hlt (mul_pos hA_pos hB_pos).le).2]
  let u : ℝ := (a (Fin.last m) / A) * (R * B - A * T)
  let w : Fin m → ℝ := if R = 0 then Pi.single ⟨0, hm⟩ 1 else (1 / R) • fun i : Fin m ↦ a i.castSucc
  have hw_norm : ∑ i : Fin m, w i * w i = 1 := by
    by_cases hR0 : R = 0
    · simp only [w, hR0, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨0, hm⟩]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [w, hR0, ↓reduceIte, Pi.smul_apply, smul_eq_mul, one_div]
      rw [show (∑ i : Fin m, R⁻¹ * a i.castSucc * (R⁻¹ * a i.castSucc)) = R⁻¹ ^ 2 * S by
        simp_rw [show ∀ i : Fin m, R⁻¹ * a i.castSucc * (R⁻¹ * a i.castSucc) =
          R⁻¹ ^ 2 * a i.castSucc ^ 2 from fun _ ↦ by ring, ← Finset.mul_sum]; rfl]
      rw [← hR_sq]; field_simp [hR0]
  have hw_dot : ∑ i : Fin m, w i * a i.castSucc = R := by
    by_cases hR0 : R = 0
    · have hS0 : S = 0 := by rw [← hR_sq, hR0]; norm_num
      have ha0 : ∀ i : Fin m, a i.castSucc = 0 := fun i ↦ by
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hS0
        exact sq_eq_zero_iff.mp (hS0 i (Finset.mem_univ i))
      simp [w, hR0, ha0]
    · simp only [w, hR0, ↓reduceIte, Pi.smul_apply, smul_eq_mul, one_div]
      rw [show (∑ i : Fin m, R⁻¹ * a i.castSucc * a i.castSucc) = R⁻¹ * S by
        simp_rw [show ∀ i : Fin m, R⁻¹ * a i.castSucc * a i.castSucc =
          R⁻¹ * a i.castSucc ^ 2 from fun _ ↦ by ring, ← Finset.mul_sum]; rfl]
      rw [← hR_sq]; field_simp [hR0]
  let p : Fin (m + 1) → ℝ := Fin.snoc (fun i : Fin m ↦ u * w i) pt
  have hp_last : p (Fin.last m) = pt := by simp [p]
  have hp_cast : ∀ i : Fin m, p i.castSucc = u * w i := fun i ↦ by simp [p]
  have hsign_sq : (a (Fin.last m) / A) ^ 2 = 1 := by
    dsimp only [A]; rw [div_pow, sq_abs, div_self (sq_pos_of_ne_zero hat_ne).ne']
  have hσ_sign : -(a (Fin.last m) / A) * B = σ := by
    rcases lt_or_gt_of_ne hat_ne with hlt | hgt
    · rw [show A = -a (Fin.last m) from abs_of_neg hlt,
        show B = σ from abs_of_pos (by nlinarith)]; field_simp [hat_ne]
    · rw [show A = a (Fin.last m) from abs_of_pos hgt,
        show B = -σ from abs_of_neg (by nlinarith)]; field_simp [hat_ne]
  have hRA : R ^ 2 - A ^ 2 = -1 := by linarith [hA_sq]
  have hBT : B ^ 2 - T ^ 2 = 1 := by linarith [hT_sq]
  refine ⟨p, mem_umbilicalSlice_iff.mpr ⟨⟨?_, fun _ ↦ hp_last ▸ hpt_pos⟩, ?_⟩⟩
  · rw [spaceFormInner_apply, hp_last]; simp_rw [hp_cast, sum_castSucc_smul_sq, hw_norm, mul_one]
    have hu2 : u ^ 2 = (R * B - A * T) ^ 2 := by dsimp only [u]; rw [mul_pow, hsign_sq, one_mul]
    rw [neg_one_mul, neg_mul, ← sub_eq_add_neg, hu2, ← sq pt,
      show (R * B - A * T) ^ 2 - pt ^ 2 = (R ^ 2 - A ^ 2) * (B ^ 2 - T ^ 2) by
        dsimp only [pt]; ring, hRA, hBT, mul_one]
  · rw [spaceFormInner_apply, hp_last]; simp_rw [hp_cast, sum_castSucc_smul_mul, hw_dot]
    have hcalc : u * R + -1 * pt * a (Fin.last m) =
        (a (Fin.last m) / A) * ((R * B - A * T) * R - A * pt) := by
      dsimp only [u]; field_simp [hA_pos.ne']; ring
    have hinner : (R * B - A * T) * R - A * pt = -B := by
      dsimp only [pt]
      rw [show (R * B - A * T) * R - A * (A * B - R * T) = (R ^ 2 - A ^ 2) * B by ring,
        hRA, neg_one_mul]
    rw [hcalc, hinner]; simpa [mul_neg, neg_mul] using hσ_sign

/-- Unified causal-characterization equivalence for `IsHypUmbilical m a σ`. -/
theorem isHypUmbilical_iff_causal {m : ℕ} {a : Fin (m + 1) → ℝ} {σ : ℝ} :
    IsHypUmbilical m a σ ↔
      a ≠ 0 ∧ (spaceFormInner (-1) a a = -1 ∨ spaceFormInner (-1) a a = 0 ∨
        spaceFormInner (-1) a a = 1) ∧
      0 < spaceFormInner (-1) a a + σ ^ 2 ∧ (umbilicalSlice m (-1) a σ).Nonempty := by
  constructor
  · rintro (htg | heq | hhor | hgs)
    · exact ⟨fun h0 ↦ by have h := htg.1; rw [h0, spaceFormInner_zero_left] at h; norm_num at h,
        Or.inr (Or.inr htg.1), by rw [htg.1, htg.2]; norm_num, htg.nonempty_umbilicalSlice⟩
    · exact ⟨fun h0 ↦ by have h := heq.1; rw [h0, spaceFormInner_zero_left] at h; norm_num at h,
        Or.inr (Or.inr heq.1), by rw [heq.1]; positivity, heq.nonempty_umbilicalSlice⟩
    · exact ⟨hhor.1, Or.inr (Or.inl hhor.2.1),
        by rw [hhor.2.1, zero_add]; exact sq_pos_of_ne_zero hhor.2.2.1, hhor.2.2.2⟩
    · exact ⟨fun h0 ↦ by have h := hgs.1; rw [h0, spaceFormInner_zero_left] at h; norm_num at h,
        Or.inl hgs.1, by
          rw [hgs.1]
          have hsq : 1 < σ ^ 2 := by simpa [sq_abs] using sq_lt_sq' (by linarith [hgs.2.1]) hgs.2.1
          linarith, hgs.2.2⟩
  · rintro ⟨ha_ne, hneg | hzero | hone, hpos, hne⟩
    · right; right; right
      have hsq : 1 < |σ| ^ 2 := by simpa [sq_abs] using (by linarith : 1 < σ ^ 2)
      exact ⟨hneg, by nlinarith [abs_nonneg σ], hne⟩
    · exact Or.inr (Or.inr (Or.inl
        ⟨ha_ne, hzero, fun h0 ↦ by rw [hzero, h0] at hpos; norm_num at hpos, hne⟩))
    · by_cases hσ : σ = 0
      · exact Or.inl ⟨hone, hσ⟩
      · exact Or.inr (Or.inl ⟨hone, hσ⟩)

/-- Under `IsHypUmbilical m a σ`, `σ = 0` holds iff the slice is totally geodesic. -/
theorem IsHypUmbilical.sigma_eq_zero_iff {m : ℕ} {a : Fin (m + 1) → ℝ} {σ : ℝ}
    (h : IsHypUmbilical m a σ) : σ = 0 ↔ IsHypTotallyGeodesic m a σ := by
  refine ⟨fun hσ ↦ ?_, fun htg ↦ htg.2⟩
  rcases h with htg | heq | hhor | hgs
  · exact htg
  · exact absurd hσ heq.2
  · exact absurd hσ hhor.2.2.1
  · have h1 := hgs.2.1; rw [hσ, abs_zero] at h1; linarith

/-- Spherical totally geodesic sphere condition: `⟨a, a⟩_1 = 1` and `σ = 0`. -/
def IsSphTotallyGeodesic (m : ℕ) (a : Fin (m + 1) → ℝ) (σ : ℝ) : Prop :=
  spaceFormInner 1 a a = 1 ∧ σ = 0
/-- Definitional unfolding of `IsSphTotallyGeodesic`. -/
theorem isSphTotallyGeodesic_def (m : ℕ) (a : Fin (m + 1) → ℝ) (σ : ℝ) :
    IsSphTotallyGeodesic m a σ = (spaceFormInner 1 a a = 1 ∧ σ = 0) := rfl
/-- Equivalence unfolding `IsSphTotallyGeodesic`. -/
@[simp, grind =] theorem isSphTotallyGeodesic_iff {m : ℕ} {a : Fin (m + 1) → ℝ} {σ : ℝ} :
    IsSphTotallyGeodesic m a σ ↔ spaceFormInner 1 a a = 1 ∧ σ = 0 := Iff.rfl

/-- Spherical geodesic sphere condition: `⟨a, a⟩_1 = 1`, `|σ| < 1`, and `σ ≠ 0`. -/
def IsSphGeodesicSphere (m : ℕ) (a : Fin (m + 1) → ℝ) (σ : ℝ) : Prop :=
  spaceFormInner 1 a a = 1 ∧ |σ| < 1 ∧ σ ≠ 0
/-- Definitional unfolding of `IsSphGeodesicSphere`. -/
theorem isSphGeodesicSphere_def (m : ℕ) (a : Fin (m + 1) → ℝ) (σ : ℝ) :
    IsSphGeodesicSphere m a σ = (spaceFormInner 1 a a = 1 ∧ |σ| < 1 ∧ σ ≠ 0) := rfl
/-- Equivalence unfolding `IsSphGeodesicSphere`. -/
@[simp, grind =] theorem isSphGeodesicSphere_iff {m : ℕ} {a : Fin (m + 1) → ℝ} {σ : ℝ} :
    IsSphGeodesicSphere m a σ ↔ spaceFormInner 1 a a = 1 ∧ |σ| < 1 ∧ σ ≠ 0 := Iff.rfl

/-- Spherical totally umbilical hypersurface condition: `⟨a, a⟩_1 = 1` and `|σ| < 1`. -/
def IsSphUmbilical (m : ℕ) (a : Fin (m + 1) → ℝ) (σ : ℝ) : Prop :=
  spaceFormInner 1 a a = 1 ∧ |σ| < 1
/-- Definitional unfolding of `IsSphUmbilical`. -/
theorem isSphUmbilical_def (m : ℕ) (a : Fin (m + 1) → ℝ) (σ : ℝ) :
    IsSphUmbilical m a σ = (spaceFormInner 1 a a = 1 ∧ |σ| < 1) := rfl
/-- Equivalence unfolding `IsSphUmbilical`. -/
@[simp, grind =] theorem isSphUmbilical_iff {m : ℕ} {a : Fin (m + 1) → ℝ} {σ : ℝ} :
    IsSphUmbilical m a σ ↔ spaceFormInner 1 a a = 1 ∧ |σ| < 1 := Iff.rfl

/-- Unified totally umbilical hypersurface predicate in `spaceFormQuadric m c`. -/
def IsSpaceFormUmbilical (m : ℕ) (c : ℝ) (a : Fin (m + 1) → ℝ) (σ : ℝ) : Prop :=
  (c = -1 ∧ IsHypUmbilical m a σ) ∨ (c = 1 ∧ IsSphUmbilical m a σ)
/-- Definitional unfolding of `IsSpaceFormUmbilical`. -/
theorem isSpaceFormUmbilical_def (m : ℕ) (c : ℝ) (a : Fin (m + 1) → ℝ) (σ : ℝ) :
    IsSpaceFormUmbilical m c a σ =
      ((c = -1 ∧ IsHypUmbilical m a σ) ∨ (c = 1 ∧ IsSphUmbilical m a σ)) := rfl
/-- Equivalence unfolding `IsSpaceFormUmbilical`. -/
@[simp, grind =] theorem isSpaceFormUmbilical_iff {m : ℕ} {c : ℝ} {a : Fin (m + 1) → ℝ} {σ : ℝ} :
    IsSpaceFormUmbilical m c a σ ↔
      (c = -1 ∧ IsHypUmbilical m a σ) ∨ (c = 1 ∧ IsSphUmbilical m a σ) := Iff.rfl

/-- Disjunction characterization of `IsSphUmbilical` into totally geodesic and geodesic spheres. -/
theorem isSphUmbilical_iff_disj {m : ℕ} {a : Fin (m + 1) → ℝ} {σ : ℝ} :
    IsSphUmbilical m a σ ↔ IsSphTotallyGeodesic m a σ ∨ IsSphGeodesicSphere m a σ := by
  refine ⟨fun ⟨ha, hσ⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases h0 : σ = 0
    · exact Or.inl ⟨ha, h0⟩
    · exact Or.inr ⟨ha, hσ, h0⟩
  · rcases h with ⟨ha, rfl⟩ | ⟨ha, hσ, _⟩
    · exact ⟨ha, by norm_num⟩
    · exact ⟨ha, hσ⟩

/-- Spherical totally geodesic spheres and non-totally-geodesic spheres are disjoint. -/
theorem not_isSphTotallyGeodesic_and_isSphGeodesicSphere {m : ℕ} {a : Fin (m + 1) → ℝ} {σ : ℝ} :
    ¬ (IsSphTotallyGeodesic m a σ ∧ IsSphGeodesicSphere m a σ) :=
  fun ⟨h1, h2⟩ ↦ h2.2.2 h1.2

private lemma exists_unit_orth_fin_succ {m : ℕ} (hm : 1 ≤ m) {a : Fin (m + 1) → ℝ}
    (ha : spaceFormInner 1 a a = 1) :
    ∃ w : Fin (m + 1) → ℝ, spaceFormInner 1 w w = 1 ∧ spaceFormInner 1 w a = 0 := by
  have hsum_all : ∑ i : Fin (m + 1), a i ^ 2 = 1 := by
    rw [Fin.sum_univ_castSucc]
    have h1 := ha; rw [spaceFormInner_apply, one_mul] at h1
    simpa [sq] using h1
  let j0 : Fin m := ⟨0, hm⟩
  let i0 : Fin (m + 1) := j0.castSucc
  let il : Fin (m + 1) := Fin.last m
  have hi0_ne : i0 ≠ il := Fin.castSucc_ne_last j0
  by_cases ha0 : a i0 ^ 2 = 1
  · have hal : a il = 0 := by
      have hle := Finset.add_sum_erase (s := Finset.univ) (f := fun i ↦ a i ^ 2)
        (Finset.mem_univ i0)
      rw [hsum_all, ha0] at hle
      have hrem : ∑ i ∈ Finset.univ.erase i0, a i ^ 2 = 0 := by linarith
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hrem
      exact sq_eq_zero_iff.mp (hrem il (Finset.mem_erase.mpr ⟨hi0_ne.symm, Finset.mem_univ il⟩))
    refine ⟨Pi.single il 1, ?_, ?_⟩
    · rw [spaceFormInner_def, PseudoEuclidean.signedInner_pi_single]; simp [il]
    · rw [spaceFormInner_def, PseudoEuclidean.signedInner_single_left]; simp [il, hal]
  · have ha0_le : a i0 ^ 2 ≤ 1 := by
      have := Finset.single_le_sum (f := fun i : Fin (m + 1) ↦ a i ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i0)
      linarith [hsum_all]
    have hdiff_pos : 0 < 1 - a i0 ^ 2 := sub_pos.mpr (lt_of_le_of_ne ha0_le ha0)
    let v : Fin (m + 1) → ℝ := Pi.single i0 1 - a i0 • a
    have hea : spaceFormInner 1 (Pi.single i0 1) a = a i0 := by
      rw [spaceFormInner_def, PseudoEuclidean.signedInner_single_left]
      dsimp only [i0]; rw [spaceFormSign_castSucc, one_mul]
    have hev : spaceFormInner 1 (Pi.single i0 1) (Pi.single i0 1) = 1 := by
      rw [spaceFormInner_def, PseudoEuclidean.signedInner_pi_single]
      simp only [↓reduceIte]; dsimp only [i0]; exact spaceFormSign_castSucc m 1 j0
    have hva : spaceFormInner 1 v a = 0 := by
      rw [spaceFormInner_sub_left, spaceFormInner_smul_left, ha, mul_one, hea, sub_self]
    have hvv : spaceFormInner 1 v v = 1 - a i0 ^ 2 := by
      dsimp only [v]
      simp only [spaceFormInner_sub_left, spaceFormInner_sub_right, spaceFormInner_smul_left,
        spaceFormInner_smul_right]
      rw [spaceFormInner_comm 1 a (Pi.single i0 1), hev, hea, ha]; ring
    let r := Real.sqrt (1 - a i0 ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hdiff_pos
    refine ⟨(1 / r) • v, ?_, ?_⟩
    · rw [spaceFormInner_smul_left, spaceFormInner_smul_right, hvv]
      have hr2 : r ^ 2 = 1 - a i0 ^ 2 := Real.sq_sqrt hdiff_pos.le
      rw [← hr2]; field_simp [hr_pos.ne']
    · rw [spaceFormInner_smul_left, hva, mul_zero]

/-- For `1 ≤ m`, every spherical totally umbilical slice `umbilicalSlice m 1 a σ` is nonempty. -/
theorem IsSphUmbilical.nonempty_umbilicalSlice {m : ℕ} (hm : 1 ≤ m)
    {a : Fin (m + 1) → ℝ} {σ : ℝ} (h : IsSphUmbilical m a σ) :
    (umbilicalSlice m 1 a σ).Nonempty := by
  obtain ⟨w, hww, hwa⟩ := exists_unit_orth_fin_succ hm h.1
  have hdiff : 0 < 1 - σ ^ 2 := by
    have hsq : σ ^ 2 < 1 := by
      simpa [sq_abs] using sq_lt_sq' (by linarith [abs_nonneg σ, h.2]) h.2
    linarith
  let r := Real.sqrt (1 - σ ^ 2)
  have hr2 : r ^ 2 = 1 - σ ^ 2 := Real.sq_sqrt hdiff.le
  let p : Fin (m + 1) → ℝ := σ • a + r • w
  refine ⟨p, mem_umbilicalSlice_iff.mpr ⟨⟨?_, fun h1 ↦ by norm_num at h1⟩, ?_⟩⟩
  · dsimp only [p]
    simp only [spaceFormInner_add_left, spaceFormInner_add_right, spaceFormInner_smul_left,
      spaceFormInner_smul_right]
    rw [spaceFormInner_comm 1 a w, h.1, hwa, hww]; linarith [hr2]
  · dsimp only [p]
    rw [spaceFormInner_add_left, spaceFormInner_smul_left, spaceFormInner_smul_left, h.1, hwa]
    ring

/-- Under `IsSpaceFormUmbilical m c a σ`, `⟨a, a⟩_c - c σ^2 > 0`. -/
theorem IsSpaceFormUmbilical.inner_sub_mul_sq_pos {m : ℕ} {c : ℝ}
    {a : Fin (m + 1) → ℝ} {σ : ℝ} (h : IsSpaceFormUmbilical m c a σ) :
    0 < spaceFormInner c a a - c * σ ^ 2 := by
  rcases h with ⟨rfl, hhyp⟩ | ⟨rfl, hsph⟩
  · rw [show spaceFormInner (-1) a a - (-1) * σ ^ 2 = spaceFormInner (-1) a a + σ ^ 2 by ring]
    rcases hhyp with htg | heq | hhor | hgs
    · rw [htg.1, htg.2]; norm_num
    · rw [heq.1]; positivity
    · rw [hhor.2.1, zero_add]; exact sq_pos_of_ne_zero hhor.2.2.1
    · rw [hgs.1]
      have hsq : 1 < σ ^ 2 := by simpa [sq_abs] using sq_lt_sq' (by linarith [hgs.2.1]) hgs.2.1
      linarith
  · rw [hsph.1, one_mul]
    have hsq : σ ^ 2 < 1 := by
      simpa [sq_abs] using sq_lt_sq' (by linarith [abs_nonneg σ, hsph.2]) hsph.2
    linarith

/-- Any `IsSpaceFormUmbilical m c a σ` enforces `c = -1 ∨ c = 1`. -/
theorem IsSpaceFormUmbilical.isCausal {m : ℕ} {c : ℝ} {a : Fin (m + 1) → ℝ} {σ : ℝ}
    (h : IsSpaceFormUmbilical m c a σ) : c = -1 ∨ c = 1 := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [left; right] <;> rfl

/-- Any `IsSpaceFormUmbilical m c a σ` ensures `a ≠ 0`. -/
theorem IsSpaceFormUmbilical.ne_zero {m : ℕ} {c : ℝ} {a : Fin (m + 1) → ℝ} {σ : ℝ}
    (h : IsSpaceFormUmbilical m c a σ) : a ≠ 0 := by
  intro h0
  rcases h with ⟨rfl, hhyp⟩ | ⟨rfl, hsph⟩
  · rcases hhyp with htg | heq | hhor | hgs
    · have h1 := htg.1; rw [h0, spaceFormInner_zero_left] at h1; norm_num at h1
    · have h1 := heq.1; rw [h0, spaceFormInner_zero_left] at h1; norm_num at h1
    · exact hhor.1 h0
    · have h1 := hgs.1; rw [h0, spaceFormInner_zero_left] at h1; norm_num at h1
  · have h1 := hsph.1; rw [h0, spaceFormInner_zero_left] at h1; norm_num at h1

end UmbilicalClassification

/-! ### 4. Mean Curvature, Unit Normal, Weingarten Umbilicity, and Intrinsic Curvature -/

section CurvatureAndNormal

private lemma one_sub_sq_pos_of_abs_lt_one {σ : ℝ} (hσ : |σ| < 1) : 0 < 1 - σ ^ 2 := by
  have hsq : σ ^ 2 < 1 := by
    simpa [sq_abs] using sq_lt_sq' (by linarith [abs_nonneg σ, hσ]) hσ
  linarith

/-- Mean curvature `\eqref{hh}` of `U^h_{a, σ}`: `H = σ / √(⟨a, a⟩_{-1} + σ^2)`. -/
noncomputable def hypMeanCurvature {m : ℕ} (a : Fin (m + 1) → ℝ) (σ : ℝ) : ℝ :=
  σ / Real.sqrt (spaceFormInner (-1) a a + σ ^ 2)
/-- Definitional unfolding of `hypMeanCurvature`. -/
theorem hypMeanCurvature_def {m : ℕ} (a : Fin (m + 1) → ℝ) (σ : ℝ) :
    hypMeanCurvature a σ = σ / Real.sqrt (spaceFormInner (-1) a a + σ ^ 2) := rfl
/-- Mean curvature of `U^s_{a, σ}`: `H = σ / √(1 - σ^2)`. -/
noncomputable def sphMeanCurvature (σ : ℝ) : ℝ := σ / Real.sqrt (1 - σ ^ 2)
/-- Definitional unfolding of `sphMeanCurvature`. -/
theorem sphMeanCurvature_def (σ : ℝ) : sphMeanCurvature σ = σ / Real.sqrt (1 - σ ^ 2) := rfl
/-- Unified mean curvature formula `σ / √(⟨a, a⟩_c - c σ^2)` of `umbilicalSlice m c a σ`. -/
noncomputable def umbilicalMeanCurvature {m : ℕ} (c : ℝ) (a : Fin (m + 1) → ℝ) (σ : ℝ) : ℝ :=
  σ / Real.sqrt (spaceFormInner c a a - c * σ ^ 2)
/-- Definitional unfolding of `umbilicalMeanCurvature`. -/
theorem umbilicalMeanCurvature_def {m : ℕ} (c : ℝ) (a : Fin (m + 1) → ℝ) (σ : ℝ) :
    umbilicalMeanCurvature c a σ = σ / Real.sqrt (spaceFormInner c a a - c * σ ^ 2) := rfl
/-- For `c = -1`, `umbilicalMeanCurvature (-1) a σ = hypMeanCurvature a σ`. -/
theorem umbilicalMeanCurvature_neg_one {m : ℕ} (a : Fin (m + 1) → ℝ) (σ : ℝ) :
    umbilicalMeanCurvature (-1) a σ = hypMeanCurvature a σ := by
  rw [umbilicalMeanCurvature_def, hypMeanCurvature_def]; congr 2; ring
/-- For `c = 1` and `⟨a, a⟩_1 = 1`, `umbilicalMeanCurvature 1 a σ = sphMeanCurvature σ`. -/
theorem umbilicalMeanCurvature_one {m : ℕ} {a : Fin (m + 1) → ℝ} (ha : spaceFormInner 1 a a = 1)
    (σ : ℝ) : umbilicalMeanCurvature 1 a σ = sphMeanCurvature σ := by
  rw [umbilicalMeanCurvature_def, sphMeanCurvature_def, ha, one_mul]
/-- Under `IsSpaceFormUmbilical`, the mean curvature vanishes iff `σ = 0`. -/
theorem umbilicalMeanCurvature_eq_zero_iff {m : ℕ} {c : ℝ} {a : Fin (m + 1) → ℝ} {σ : ℝ}
    (h : IsSpaceFormUmbilical m c a σ) : umbilicalMeanCurvature c a σ = 0 ↔ σ = 0 := by
  rw [umbilicalMeanCurvature_def, div_eq_zero_iff]
  exact or_iff_left (Real.sqrt_pos.mpr h.inner_sub_mul_sq_pos).ne'
/-- Under `IsHypUmbilical`, `hypMeanCurvature a σ = 0 ↔ σ = 0`. -/
theorem hypMeanCurvature_eq_zero_iff {m : ℕ} {a : Fin (m + 1) → ℝ} {σ : ℝ}
    (h : IsHypUmbilical m a σ) : hypMeanCurvature a σ = 0 ↔ σ = 0 := by
  rw [← umbilicalMeanCurvature_neg_one]
  exact umbilicalMeanCurvature_eq_zero_iff (Or.inl ⟨rfl, h⟩)
/-- For `|σ| < 1`, `sphMeanCurvature σ = 0 ↔ σ = 0`. -/
theorem sphMeanCurvature_eq_zero_iff {σ : ℝ} (hσ : |σ| < 1) :
    sphMeanCurvature σ = 0 ↔ σ = 0 := by
  rw [sphMeanCurvature_def, div_eq_zero_iff]
  exact or_iff_left (Real.sqrt_pos.mpr (one_sub_sq_pos_of_abs_lt_one hσ)).ne'
/-- Inverse-square formula `1 / H^2 = 1 + ⟨a, a⟩_{-1} / σ^2` for hyperbolic umbilical slices. -/
theorem one_div_hypMeanCurvature_sq {m : ℕ} {a : Fin (m + 1) → ℝ} {σ : ℝ}
    (h : IsHypUmbilical m a σ) (hσ : σ ≠ 0) :
    1 / hypMeanCurvature a σ ^ 2 = 1 + spaceFormInner (-1) a a / σ ^ 2 := by
  have hpos : 0 < spaceFormInner (-1) a a + σ ^ 2 := by
    simpa using IsSpaceFormUmbilical.inner_sub_mul_sq_pos (m := m) (c := -1) (Or.inl ⟨rfl, h⟩)
  rw [hypMeanCurvature_def, div_pow, Real.sq_sqrt hpos.le, one_div_div]
  field_simp [hσ]; ring
/-- Inverse-square formula `1 / H^2 = (1 - σ^2) / σ^2` for spherical geodesic spheres. -/
theorem one_div_sphMeanCurvature_sq {σ : ℝ} (hσ1 : |σ| < 1) (hσ0 : σ ≠ 0) :
    1 / sphMeanCurvature σ ^ 2 = (1 - σ ^ 2) / σ ^ 2 := by
  rw [sphMeanCurvature_def, div_pow, Real.sq_sqrt (one_sub_sq_pos_of_abs_lt_one hσ1).le]
  field_simp [hσ0]

/-- Unit normal vector field on `U^h_{a, σ}`: `ξ(p) = -(1 / √(⟨a, a⟩_{-1} + σ^2)) (a + σ p)`. -/
noncomputable def hypUmbilicalNormal {m : ℕ} (a : Fin (m + 1) → ℝ) (σ : ℝ)
    (p : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  -(1 / Real.sqrt (spaceFormInner (-1) a a + σ ^ 2)) • (a + σ • p)
/-- Definitional unfolding of `hypUmbilicalNormal`. -/
theorem hypUmbilicalNormal_def {m : ℕ} (a : Fin (m + 1) → ℝ) (σ : ℝ) (p : Fin (m + 1) → ℝ) :
    hypUmbilicalNormal a σ p =
      -(1 / Real.sqrt (spaceFormInner (-1) a a + σ ^ 2)) • (a + σ • p) := rfl
/-- Unit normal vector field on `U^s_{a, σ}`: `ξ(p) = (1 / √(1 - σ^2)) (a - σ p)`. -/
noncomputable def sphUmbilicalNormal {m : ℕ} (a : Fin (m + 1) → ℝ) (σ : ℝ)
    (p : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  (1 / Real.sqrt (1 - σ ^ 2)) • (a - σ • p)
/-- Definitional unfolding of `sphUmbilicalNormal`. -/
theorem sphUmbilicalNormal_def {m : ℕ} (a : Fin (m + 1) → ℝ) (σ : ℝ) (p : Fin (m + 1) → ℝ) :
    sphUmbilicalNormal a σ p = (1 / Real.sqrt (1 - σ ^ 2)) • (a - σ • p) := rfl
/-- Unified normal field `(c / √(⟨a, a⟩_c - c σ^2)) (a - c σ p)` on `umbilicalSlice m c a σ`. -/
noncomputable def umbilicalNormal {m : ℕ} (c : ℝ) (a : Fin (m + 1) → ℝ) (σ : ℝ)
    (p : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  (c / Real.sqrt (spaceFormInner c a a - c * σ ^ 2)) • (a - (c * σ) • p)
/-- Definitional unfolding of `umbilicalNormal`. -/
theorem umbilicalNormal_def {m : ℕ} (c : ℝ) (a : Fin (m + 1) → ℝ) (σ : ℝ) (p : Fin (m + 1) → ℝ) :
    umbilicalNormal c a σ p =
      (c / Real.sqrt (spaceFormInner c a a - c * σ ^ 2)) • (a - (c * σ) • p) := rfl

/-- For `c = -1`, `umbilicalNormal (-1) = hypUmbilicalNormal`. -/
theorem umbilicalNormal_neg_one {m : ℕ} (a : Fin (m + 1) → ℝ) (σ : ℝ) (p : Fin (m + 1) → ℝ) :
    umbilicalNormal (-1) a σ p = hypUmbilicalNormal a σ p := by
  rw [umbilicalNormal_def, hypUmbilicalNormal_def,
    show spaceFormInner (-1) a a - -1 * σ ^ 2 = spaceFormInner (-1) a a + σ ^ 2 by ring, neg_div,
    show a - (-1 * σ) • p = a + σ • p by rw [neg_one_mul, neg_smul, sub_neg_eq_add]]

/-- For `c = 1` and `⟨a, a⟩_1 = 1`, `umbilicalNormal 1 = sphUmbilicalNormal`. -/
theorem umbilicalNormal_one {m : ℕ} {a : Fin (m + 1) → ℝ} (ha : spaceFormInner 1 a a = 1)
    (σ : ℝ) (p : Fin (m + 1) → ℝ) : umbilicalNormal 1 a σ p = sphUmbilicalNormal a σ p := by
  rw [umbilicalNormal_def, sphUmbilicalNormal_def, ha, one_mul, one_mul]

/-- `hypUmbilicalNormal a σ p` is tangent to `spaceFormQuadric m (-1)` at `p ∈ U^h_{a, σ}`. -/
theorem isTangentAt_hypUmbilicalNormal {m : ℕ} {a : Fin (m + 1) → ℝ} {σ : ℝ}
    {p : Fin (m + 1) → ℝ} (hp : p ∈ umbilicalSlice m (-1) a σ) :
    IsTangentAt (-1) p (hypUmbilicalNormal a σ p) := by
  rw [isTangentAt_iff, hypUmbilicalNormal_def, spaceFormInner_smul_right,
    spaceFormInner_add_right, spaceFormInner_smul_right, hp.2, hp.1.1]; ring
/-- `sphUmbilicalNormal a σ p` is tangent to `spaceFormQuadric m 1` at `p ∈ U^s_{a, σ}`. -/
theorem isTangentAt_sphUmbilicalNormal {m : ℕ} {a : Fin (m + 1) → ℝ} {σ : ℝ}
    {p : Fin (m + 1) → ℝ} (hp : p ∈ umbilicalSlice m 1 a σ) :
    IsTangentAt 1 p (sphUmbilicalNormal a σ p) := by
  rw [isTangentAt_iff, sphUmbilicalNormal_def, spaceFormInner_smul_right,
    spaceFormInner_sub_right, spaceFormInner_smul_right, hp.2, hp.1.1]; ring
/-- `umbilicalNormal c a σ p` is tangent to `spaceFormQuadric m c` when `c ∈ {-1, 1}`. -/
theorem isTangentAt_umbilicalNormal {m : ℕ} {c : ℝ} (hc : c = -1 ∨ c = 1)
    {a : Fin (m + 1) → ℝ} {σ : ℝ} {p : Fin (m + 1) → ℝ} (hp : p ∈ umbilicalSlice m c a σ) :
    IsTangentAt c p (umbilicalNormal c a σ p) := by
  rw [isTangentAt_iff, umbilicalNormal_def, spaceFormInner_smul_right, spaceFormInner_sub_right,
    spaceFormInner_smul_right, hp.2, hp.1.1]
  have hc2 : c * c = 1 := by simpa [sq] using sq_eq_one_of_eq_neg_one_or_one hc
  rw [show c / Real.sqrt (spaceFormInner c a a - c * σ ^ 2) * (σ - c * σ * c) =
    c / Real.sqrt (spaceFormInner c a a - c * σ ^ 2) * (σ * (1 - c * c)) by ring, hc2]; ring

/-- `hypUmbilicalNormal a σ p` is orthogonal to every tangent vector `v` of the slice. -/
theorem spaceFormInner_hypUmbilicalNormal_of_orth {m : ℕ} {a : Fin (m + 1) → ℝ} {σ : ℝ}
    {p v : Fin (m + 1) → ℝ} (hv : spaceFormInner (-1) p v = 0 ∧ spaceFormInner (-1) a v = 0) :
    spaceFormInner (-1) (hypUmbilicalNormal a σ p) v = 0 := by
  rw [hypUmbilicalNormal_def, spaceFormInner_smul_left, spaceFormInner_add_left,
    spaceFormInner_smul_left, hv.1, hv.2]; ring
/-- `sphUmbilicalNormal a σ p` is orthogonal to every tangent vector `v` of the slice. -/
theorem spaceFormInner_sphUmbilicalNormal_of_orth {m : ℕ} {a : Fin (m + 1) → ℝ} {σ : ℝ}
    {p v : Fin (m + 1) → ℝ} (hv : spaceFormInner 1 p v = 0 ∧ spaceFormInner 1 a v = 0) :
    spaceFormInner 1 (sphUmbilicalNormal a σ p) v = 0 := by
  rw [sphUmbilicalNormal_def, spaceFormInner_smul_left, spaceFormInner_sub_left,
    spaceFormInner_smul_left, hv.1, hv.2]; ring
/-- `umbilicalNormal c a σ p` is orthogonal to every tangent vector `v` of the slice. -/
theorem spaceFormInner_umbilicalNormal_of_orth {m : ℕ} {c : ℝ} {a : Fin (m + 1) → ℝ} {σ : ℝ}
    {p v : Fin (m + 1) → ℝ} (hv : spaceFormInner c p v = 0 ∧ spaceFormInner c a v = 0) :
    spaceFormInner c (umbilicalNormal c a σ p) v = 0 := by
  rw [umbilicalNormal_def, spaceFormInner_smul_left, spaceFormInner_sub_left,
    spaceFormInner_smul_left, hv.1, hv.2]; ring

/-- `hypUmbilicalNormal a σ p` has unit norm on `umbilicalSlice m (-1) a σ`. -/
theorem spaceFormInner_hypUmbilicalNormal_self {m : ℕ} {a : Fin (m + 1) → ℝ} {σ : ℝ}
    (h : IsHypUmbilical m a σ) {p : Fin (m + 1) → ℝ} (hp : p ∈ umbilicalSlice m (-1) a σ) :
    spaceFormInner (-1) (hypUmbilicalNormal a σ p) (hypUmbilicalNormal a σ p) = 1 := by
  have hpos : 0 < spaceFormInner (-1) a a + σ ^ 2 := by
    simpa using IsSpaceFormUmbilical.inner_sub_mul_sq_pos (m := m) (c := -1) (Or.inl ⟨rfl, h⟩)
  rw [hypUmbilicalNormal_def]
  simp only [spaceFormInner_smul_left, spaceFormInner_smul_right,
    spaceFormInner_add_left, spaceFormInner_add_right]
  rw [spaceFormInner_comm (-1) a p, hp.2, hp.1.1]
  field_simp [(Real.sqrt_pos.mpr hpos).ne']; rw [Real.sq_sqrt hpos.le]; ring

/-- `sphUmbilicalNormal a σ p` has unit norm on `umbilicalSlice m 1 a σ`. -/
theorem spaceFormInner_sphUmbilicalNormal_self {m : ℕ} {a : Fin (m + 1) → ℝ} {σ : ℝ}
    (h : IsSphUmbilical m a σ) {p : Fin (m + 1) → ℝ} (hp : p ∈ umbilicalSlice m 1 a σ) :
    spaceFormInner 1 (sphUmbilicalNormal a σ p) (sphUmbilicalNormal a σ p) = 1 := by
  have hpos : 0 < 1 - σ ^ 2 := one_sub_sq_pos_of_abs_lt_one h.2
  rw [sphUmbilicalNormal_def]
  simp only [spaceFormInner_smul_left, spaceFormInner_smul_right,
    spaceFormInner_sub_left, spaceFormInner_sub_right]
  rw [spaceFormInner_comm 1 a p, hp.2, hp.1.1, h.1]
  field_simp [(Real.sqrt_pos.mpr hpos).ne']; rw [Real.sq_sqrt hpos.le]; ring

/-- `umbilicalNormal c a σ p` has unit norm on `umbilicalSlice m c a σ`. -/
theorem spaceFormInner_umbilicalNormal_self {m : ℕ} {c : ℝ} {a : Fin (m + 1) → ℝ} {σ : ℝ}
    (h : IsSpaceFormUmbilical m c a σ) {p : Fin (m + 1) → ℝ}
    (hp : p ∈ umbilicalSlice m c a σ) :
    spaceFormInner c (umbilicalNormal c a σ p) (umbilicalNormal c a σ p) = 1 := by
  rcases h with ⟨rfl, hhyp⟩ | ⟨rfl, hsph⟩
  · rw [umbilicalNormal_neg_one]; exact spaceFormInner_hypUmbilicalNormal_self hhyp hp
  · rw [umbilicalNormal_one hsph.1]; exact spaceFormInner_sphUmbilicalNormal_self hsph hp

private lemma neg_spaceFormCovDeriv_affine {m : ℕ} {c : ℝ} (k r : ℝ) (a : Fin (m + 1) → ℝ)
    {α : ℝ → Fin (m + 1) → ℝ} {s : ℝ}
    (hmem : ∀ᶠ u in nhds s, α u ∈ spaceFormQuadric m c) (hα : DifferentiableAt ℝ α s) :
    -spaceFormCovDeriv c α (fun u ↦ k • (a + r • α u)) s = (-(k * r)) • deriv α s := by
  have htan := isTangentAt_deriv_of_mem_spaceFormQuadric hmem hα.hasDerivAt
  have hd : HasDerivAt (fun u ↦ k • (a + r • α u)) ((k * r) • deriv α s) s := by
    have h1 : HasDerivAt (fun u ↦ a + r • α u) (r • deriv α s) s := by
      convert (hasDerivAt_const s a).add (hα.hasDerivAt.const_smul r) using 1; simp
    convert h1.const_smul k using 1; simp [smul_smul]
  rw [spaceFormCovDeriv_def, hd.deriv, spaceFormInner_smul_left,
    spaceFormInner_comm c (deriv α s) (α s), htan, mul_zero, mul_zero, zero_smul, sub_zero,
    neg_smul]

/-- Weingarten umbilicity along a curve in a hyperbolic slice: `-∇_{α'} (ξ ∘ α) = H • α'`. -/
theorem neg_spaceFormCovDeriv_hypUmbilicalNormal {m : ℕ} {a : Fin (m + 1) → ℝ} {σ : ℝ}
    {α : ℝ → Fin (m + 1) → ℝ} {s : ℝ}
    (hmem : ∀ᶠ u in nhds s, α u ∈ umbilicalSlice m (-1) a σ) (hα : DifferentiableAt ℝ α s) :
    -spaceFormCovDeriv (-1) α (hypUmbilicalNormal a σ ∘ α) s =
      hypMeanCurvature a σ • deriv α s := by
  have h := neg_spaceFormCovDeriv_affine (-(1 / Real.sqrt (spaceFormInner (-1) a a + σ ^ 2))) σ a
    (hmem.mono fun _ hu ↦ hu.1) hα
  simpa [Function.comp_def, hypUmbilicalNormal_def, hypMeanCurvature_def, neg_mul, neg_neg,
    div_eq_mul_inv, mul_comm] using h

/-- Weingarten umbilicity along a curve in a spherical slice: `-∇_{α'} (ξ ∘ α) = H • α'`. -/
theorem neg_spaceFormCovDeriv_sphUmbilicalNormal {m : ℕ} {a : Fin (m + 1) → ℝ} {σ : ℝ}
    {α : ℝ → Fin (m + 1) → ℝ} {s : ℝ}
    (hmem : ∀ᶠ u in nhds s, α u ∈ umbilicalSlice m 1 a σ) (hα : DifferentiableAt ℝ α s) :
    -spaceFormCovDeriv 1 α (sphUmbilicalNormal a σ ∘ α) s = sphMeanCurvature σ • deriv α s := by
  have hfun : (sphUmbilicalNormal a σ ∘ α) =
      fun u ↦ (1 / Real.sqrt (1 - σ ^ 2)) • (a + (-σ) • α u) := by
    funext u; simp [sphUmbilicalNormal_def, sub_eq_add_neg, neg_smul]
  rw [hfun]
  have h := neg_spaceFormCovDeriv_affine (1 / Real.sqrt (1 - σ ^ 2)) (-σ) a
    (hmem.mono fun _ hu ↦ hu.1) hα
  simpa [sphMeanCurvature_def, mul_neg, neg_neg, div_eq_mul_inv, mul_comm] using h

/-- Unified Weingarten umbilicity `-∇_{α'} (ξ ∘ α) = H • α'` along any differentiable curve `α`
in `umbilicalSlice m c a σ` under `IsSpaceFormUmbilical m c a σ`. -/
theorem neg_spaceFormCovDeriv_umbilicalNormal {m : ℕ} {c : ℝ} {a : Fin (m + 1) → ℝ} {σ : ℝ}
    (h : IsSpaceFormUmbilical m c a σ) {α : ℝ → Fin (m + 1) → ℝ} {s : ℝ}
    (hmem : ∀ᶠ u in nhds s, α u ∈ umbilicalSlice m c a σ) (hα : DifferentiableAt ℝ α s) :
    -spaceFormCovDeriv c α (umbilicalNormal c a σ ∘ α) s =
      umbilicalMeanCurvature c a σ • deriv α s := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, hsph⟩
  · have hcomp : umbilicalNormal (-1) a σ ∘ α = hypUmbilicalNormal a σ ∘ α :=
      funext fun u ↦ umbilicalNormal_neg_one a σ (α u)
    rw [hcomp, umbilicalMeanCurvature_neg_one]
    exact neg_spaceFormCovDeriv_hypUmbilicalNormal hmem hα
  · have hcomp : umbilicalNormal 1 a σ ∘ α = sphUmbilicalNormal a σ ∘ α :=
      funext fun u ↦ umbilicalNormal_one hsph.1 σ (α u)
    rw [hcomp, umbilicalMeanCurvature_one hsph.1]
    exact neg_spaceFormCovDeriv_sphUmbilicalNormal hmem hα

/-- Extrinsic curvature `K_{ex} = σ^2 / (⟨a, a⟩_{-1} + σ^2)` of `U^h_{a, σ}`. -/
noncomputable def hypExtrinsicCurvature {m : ℕ} (a : Fin (m + 1) → ℝ) (σ : ℝ) : ℝ :=
  σ ^ 2 / (spaceFormInner (-1) a a + σ ^ 2)
/-- Definitional unfolding of `hypExtrinsicCurvature`. -/
theorem hypExtrinsicCurvature_def {m : ℕ} (a : Fin (m + 1) → ℝ) (σ : ℝ) :
    hypExtrinsicCurvature a σ = σ ^ 2 / (spaceFormInner (-1) a a + σ ^ 2) := rfl
/-- Intrinsic Gaussian curvature `K = -⟨a, a⟩_{-1} / (⟨a, a⟩_{-1} + σ^2)` of `U^h_{a, σ}`. -/
noncomputable def hypIntrinsicCurvature {m : ℕ} (a : Fin (m + 1) → ℝ) (σ : ℝ) : ℝ :=
  -spaceFormInner (-1) a a / (spaceFormInner (-1) a a + σ ^ 2)
/-- Definitional unfolding of `hypIntrinsicCurvature`. -/
theorem hypIntrinsicCurvature_def {m : ℕ} (a : Fin (m + 1) → ℝ) (σ : ℝ) :
    hypIntrinsicCurvature a σ = -spaceFormInner (-1) a a / (spaceFormInner (-1) a a + σ ^ 2) := rfl
/-- Extrinsic curvature `K_{ex} = σ^2 / (1 - σ^2)` of `U^s_{a, σ}`. -/
noncomputable def sphExtrinsicCurvature (σ : ℝ) : ℝ := σ ^ 2 / (1 - σ ^ 2)
/-- Definitional unfolding of `sphExtrinsicCurvature`. -/
theorem sphExtrinsicCurvature_def (σ : ℝ) :
    sphExtrinsicCurvature σ = σ ^ 2 / (1 - σ ^ 2) := rfl
/-- Intrinsic Gaussian curvature `K = 1 / (1 - σ^2)` of `U^s_{a, σ}`. -/
noncomputable def sphIntrinsicCurvature (σ : ℝ) : ℝ := 1 / (1 - σ ^ 2)
/-- Definitional unfolding of `sphIntrinsicCurvature`. -/
theorem sphIntrinsicCurvature_def (σ : ℝ) : sphIntrinsicCurvature σ = 1 / (1 - σ ^ 2) := rfl
/-- Under `IsHypUmbilical`, `hypExtrinsicCurvature a σ = hypMeanCurvature a σ ^ 2`. -/
theorem hypExtrinsicCurvature_eq_meanCurvature_sq {m : ℕ} {a : Fin (m + 1) → ℝ} {σ : ℝ}
    (h : IsHypUmbilical m a σ) : hypExtrinsicCurvature a σ = hypMeanCurvature a σ ^ 2 := by
  have hpos : 0 < spaceFormInner (-1) a a + σ ^ 2 := by
    simpa using IsSpaceFormUmbilical.inner_sub_mul_sq_pos (m := m) (c := -1) (Or.inl ⟨rfl, h⟩)
  rw [hypExtrinsicCurvature_def, hypMeanCurvature_def, div_pow, Real.sq_sqrt hpos.le]
/-- Gauss equation in `ℍ³`: `hypIntrinsicCurvature a σ = hypExtrinsicCurvature a σ - 1`. -/
theorem hypIntrinsicCurvature_eq_extrinsic_sub_one {m : ℕ} {a : Fin (m + 1) → ℝ} {σ : ℝ}
    (h : IsHypUmbilical m a σ) : hypIntrinsicCurvature a σ = hypExtrinsicCurvature a σ - 1 := by
  have hpos : 0 < spaceFormInner (-1) a a + σ ^ 2 := by
    simpa using IsSpaceFormUmbilical.inner_sub_mul_sq_pos (m := m) (c := -1) (Or.inl ⟨rfl, h⟩)
  rw [hypIntrinsicCurvature_def, hypExtrinsicCurvature_def]; field_simp [hpos.ne']; ring
/-- Gauss equation in `ℍ³` in mean-curvature form: `K = H^2 - 1`. -/
theorem hypIntrinsicCurvature_eq_meanCurvature_sq_sub_one {m : ℕ} {a : Fin (m + 1) → ℝ} {σ : ℝ}
    (h : IsHypUmbilical m a σ) : hypIntrinsicCurvature a σ = hypMeanCurvature a σ ^ 2 - 1 := by
  rw [hypIntrinsicCurvature_eq_extrinsic_sub_one h, hypExtrinsicCurvature_eq_meanCurvature_sq h]
/-- Gauss equation in `𝕊³`: `sphIntrinsicCurvature σ = sphMeanCurvature σ ^ 2 + 1`. -/
theorem sphIntrinsicCurvature_eq_meanCurvature_sq_add_one {σ : ℝ} (hσ : |σ| < 1) :
    sphIntrinsicCurvature σ = sphMeanCurvature σ ^ 2 + 1 := by
  have hpos := one_sub_sq_pos_of_abs_lt_one hσ
  rw [sphIntrinsicCurvature_def, sphMeanCurvature_def, div_pow, Real.sq_sqrt hpos.le]
  field_simp [hpos.ne']; ring

end CurvatureAndNormal

/-! ### 5. Dimension-3 Benchmark Witnesses -/

section Benchmarks

/-- Concrete benchmark inhabiting a hyperbolic totally geodesic plane in `ℍ³`. -/
theorem exists_hypTotallyGeodesic_benchmark :
    ∃ a : Fin 4 → ℝ, ∃ σ : ℝ,
      IsHypTotallyGeodesic 3 a σ ∧ (![0, 0, 0, 1] : Fin 4 → ℝ) ∈ hypUmbilicalSurface a σ ∧
      hypMeanCurvature a σ = 0 ∧ hypIntrinsicCurvature a σ = -1 :=
  ⟨![1, 0, 0, 0], 0,
    by rw [isHypTotallyGeodesic_iff, spaceFormInner_three_apply]; norm_num,
    by rw [mem_hypUmbilicalSurface_iff, mem_spaceFormQuadric_iff,
      spaceFormInner_three_apply, spaceFormInner_three_apply]; norm_num,
    by rw [hypMeanCurvature_def, spaceFormInner_three_apply]; norm_num,
    by rw [hypIntrinsicCurvature_def, spaceFormInner_three_apply]; norm_num⟩

/-- Concrete benchmark inhabiting a hyperbolic equidistant surface in `ℍ³`. -/
theorem exists_hypEquidistant_benchmark :
    ∃ a : Fin 4 → ℝ, ∃ σ : ℝ,
      IsHypEquidistant 3 a σ ∧
      (![3 / 4, 0, 0, 5 / 4] : Fin 4 → ℝ) ∈ hypUmbilicalSurface a σ ∧
      hypMeanCurvature a σ = 3 / 5 ∧ hypIntrinsicCurvature a σ = -16 / 25 := by
  refine ⟨![1, 0, 0, 0], 3 / 4,
    by rw [isHypEquidistant_iff, spaceFormInner_three_apply]; norm_num,
    by rw [mem_hypUmbilicalSurface_iff, mem_spaceFormQuadric_iff,
      spaceFormInner_three_apply, spaceFormInner_three_apply]; norm_num, ?_,
    by rw [hypIntrinsicCurvature_def, spaceFormInner_three_apply]; norm_num⟩
  rw [hypMeanCurvature_def, show spaceFormInner (-1) (![1, 0, 0, 0] : Fin 4 → ℝ) ![1, 0, 0, 0] +
    (3 / 4) ^ 2 = (5 / 4) ^ 2 by rw [spaceFormInner_three_apply]; norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- Concrete benchmark inhabiting a hyperbolic horosphere in `ℍ³` (`U^h_{(0,0,1,-1), 1}`). -/
theorem exists_hypHorosphere_benchmark :
    ∃ a : Fin 4 → ℝ, ∃ σ : ℝ,
      IsHypHorosphere 3 a σ ∧ (![0, 0, 0, 1] : Fin 4 → ℝ) ∈ hypUmbilicalSurface a σ ∧
      hypMeanCurvature a σ = 1 ∧ hypIntrinsicCurvature a σ = 0 :=
  ⟨![0, 0, 1, -1], 1,
    ⟨fun h ↦ by have h2 := congrFun h 2; norm_num at h2,
      by rw [spaceFormInner_three_apply]; norm_num, one_ne_zero,
      ⟨![0, 0, 0, 1], by rw [mem_umbilicalSlice_iff, mem_spaceFormQuadric_iff,
        spaceFormInner_three_apply, spaceFormInner_three_apply]; norm_num⟩⟩,
    by rw [mem_hypUmbilicalSurface_iff, mem_spaceFormQuadric_iff,
      spaceFormInner_three_apply, spaceFormInner_three_apply]; norm_num,
    by rw [hypMeanCurvature_def, spaceFormInner_three_apply]; norm_num,
    by rw [hypIntrinsicCurvature_def, spaceFormInner_three_apply]; norm_num⟩

/-- Concrete benchmark inhabiting a hyperbolic geodesic sphere in `ℍ³`. -/
theorem exists_hypGeodesicSphere_benchmark :
    ∃ a : Fin 4 → ℝ, ∃ σ : ℝ,
      IsHypGeodesicSphere 3 a σ ∧
      (![3 / 4, 0, 0, 5 / 4] : Fin 4 → ℝ) ∈ hypUmbilicalSurface a σ ∧
      hypMeanCurvature a σ = -5 / 3 ∧ hypIntrinsicCurvature a σ = 16 / 9 := by
  refine ⟨![0, 0, 0, 1], -5 / 4,
    ⟨by rw [spaceFormInner_three_apply]; norm_num, by norm_num,
      ⟨![3 / 4, 0, 0, 5 / 4], by rw [mem_umbilicalSlice_iff, mem_spaceFormQuadric_iff,
        spaceFormInner_three_apply, spaceFormInner_three_apply]; norm_num⟩⟩,
    by rw [mem_hypUmbilicalSurface_iff, mem_spaceFormQuadric_iff,
      spaceFormInner_three_apply, spaceFormInner_three_apply]; norm_num, ?_,
    by rw [hypIntrinsicCurvature_def, spaceFormInner_three_apply]; norm_num⟩
  rw [hypMeanCurvature_def, show spaceFormInner (-1) (![0, 0, 0, 1] : Fin 4 → ℝ) ![0, 0, 0, 1] +
    (-5 / 4) ^ 2 = (3 / 4) ^ 2 by rw [spaceFormInner_three_apply]; norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- Concrete benchmark inhabiting a spherical totally geodesic sphere in `𝕊³`. -/
theorem exists_sphTotallyGeodesic_benchmark :
    ∃ a : Fin 4 → ℝ, ∃ σ : ℝ,
      IsSphTotallyGeodesic 3 a σ ∧ (![1, 0, 0, 0] : Fin 4 → ℝ) ∈ sphUmbilicalSurface a σ ∧
      sphMeanCurvature σ = 0 ∧ sphIntrinsicCurvature σ = 1 :=
  ⟨![0, 0, 0, 1], 0,
    by rw [isSphTotallyGeodesic_iff, spaceFormInner_three_apply]; norm_num,
    by rw [mem_sphUmbilicalSurface_iff, mem_spaceFormQuadric_iff,
      spaceFormInner_three_apply, spaceFormInner_three_apply]; norm_num,
    by rw [sphMeanCurvature_def]; norm_num,
    by rw [sphIntrinsicCurvature_def]; norm_num⟩

/-- Concrete benchmark inhabiting a spherical geodesic sphere in `𝕊³` (`U^s_{(0,0,0,1), 1/2}`). -/
theorem exists_sphGeodesicSphere_benchmark :
    ∃ a : Fin 4 → ℝ, ∃ σ : ℝ,
      IsSphGeodesicSphere 3 a σ ∧
      (![1 / 2, 1 / 2, 1 / 2, 1 / 2] : Fin 4 → ℝ) ∈ sphUmbilicalSurface a σ ∧
      sphIntrinsicCurvature σ = 4 / 3 :=
  ⟨![0, 0, 0, 1], 1 / 2,
    by rw [isSphGeodesicSphere_iff, spaceFormInner_three_apply]; norm_num,
    by rw [mem_sphUmbilicalSurface_iff, mem_spaceFormQuadric_iff,
      spaceFormInner_three_apply, spaceFormInner_three_apply]; norm_num,
    by rw [sphIntrinsicCurvature_def]; norm_num⟩

/-- Negative separation benchmark: flipping the sign of `σ` on a null vector yields an empty
hyperbolic slice. -/
theorem umbilicalSlice_hypHorosphere_empty_benchmark :
    umbilicalSlice 3 (-1) (![0, 0, 1, -1] : Fin 4 → ℝ) (-1) = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty]
  have hne : (![0, 0, 1, -1] : Fin 4 → ℝ) ≠ 0 := fun h ↦ by
    have h2 := congrFun h 2; norm_num at h2
  have hnull : spaceFormInner (-1) (![0, 0, 1, -1] : Fin 4 → ℝ) ![0, 0, 1, -1] = 0 := by
    rw [spaceFormInner_three_apply]; norm_num
  rw [nonempty_umbilicalSlice_horosphere_iff hne hnull (by norm_num)]
  norm_num

end Benchmarks

end Papers.arxiv_2411_19501
