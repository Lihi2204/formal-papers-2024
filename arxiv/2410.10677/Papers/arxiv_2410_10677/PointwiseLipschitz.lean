module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Kumar Karn and Arindam Mandal,
   "A generalization of Lipschitz mappings", arXiv:2410.10677 (v2),
   https://arxiv.org/abs/2410.10677v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_2410_10677.ExtBoundedDefs

/-!
# Modulus of Continuity and Pointwise Lipschitz Mappings

This module formalizes Section 2 (`merge.tex`, lines 144–246) and the Section 3 bridge
(`merge.tex`, lines 253–258) of Anil Kumar Karn and Arindam Mandal, *A generalization of Lipschitz
mappings*, `arXiv:2410.10677v2`.

We define the global modulus of continuity $\omega_f(t)$ and the modulus of continuity at a point
$\omega_f^{x_0}(t)$, establish continuity at $x_0$ via $\lim_{t \to 0^+} \omega_f^{x_0}(t) = 0$,
and characterize mappings Lipschitz at $x_0$ (`IsLipschitzAt x₀ f`). On the real vector space
`LipAtPointMap M x₀ Y` ($Lip^{x_0}(M, Y)$), we define the seminorm `pointLipSeminorm` and the norm
$\|f\|_{L^{x_0}} = \max \{ \|f\|_{x_0}, \|f(x_0)\| \}$, construct an explicit linear isometric
equivalence `lipAtPointIsoBounded` with $\ell_\infty(M, Y)$ (`Discrete M →ᵇ Y`), characterize
bounded global Lipschitz mappings via pointwise Lipschitz mappings, prove the fixed-point rigidity
theorem for the canonical isometric identifications $\Phi_{x_2} \circ \Phi_{x_1}^{-1}$, and
identify the zero-at-basepoint subspace `LipAtPointZeroMap M x Y` ($Lip_x^x(M, Y)$) linearly and
isometrically with both `ExtBoundedMap M x Y 0` and $\ell_\infty(M \setminus \{x\}, Y)$.

## Main declarations

* `Papers.arxiv_2410_10677.modulusOfCont`, `Papers.arxiv_2410_10677.modulusOfContAt`,
  `Papers.arxiv_2410_10677.continuousAt_iff_tendsto_modulusOfContAt`: global and pointed moduli of
  continuity and characterization of continuity at `x₀`.
* `Papers.arxiv_2410_10677.IsLipschitzAt`, `Papers.arxiv_2410_10677.IsPointwiseLipschitz`,
  `Papers.arxiv_2410_10677.isLipschitzAt_iff_exists_pos`,
  `Papers.arxiv_2410_10677.isLipschitzAt_iff_isExtBounded`: Definition 2.1, Proposition 2.2, and
  equivalence with extensive boundedness relative to `(x₀, f x₀)`.
* `Papers.arxiv_2410_10677.LipAtPointMap`, `Papers.arxiv_2410_10677.pointLipSeminorm`,
  `Papers.arxiv_2410_10677.pointLipSeminorm_eq_sSup`,
  `Papers.arxiv_2410_10677.pointLipSeminorm_eq_zero_iff`: normed space $Lip^{x_0}(M, Y)$.
* `Papers.arxiv_2410_10677.phiAtPoint`, `Papers.arxiv_2410_10677.phiAtPointInv`,
  `Papers.arxiv_2410_10677.lipAtPointIsoBounded`,
  `Papers.arxiv_2410_10677.completeSpace_lipAtPointMap_iff`: Proposition 2.3 isometric isomorphism
  $(Lip^x(M, Y), \|\cdot\|_{L^x}) \cong \ell_\infty(M, Y)$ and completeness criterion.
* `Papers.arxiv_2410_10677.isLipschitz_and_isBounded_iff_pointwise`,
  `Papers.arxiv_2410_10677.max_lipschitzSeminorm_iSup_norm_eq`: Proposition 2.4 characterization
  of $Lip^b(M, Y)$ and supremum norm identity.
* `Papers.arxiv_2410_10677.lipAtPointIso`,
  `Papers.arxiv_2410_10677.eq_zero_of_lipAtPointIso_eq_self`: Remark 2.5 and Proposition 2.6
  rigidity of fixed points under $\Phi_{x_2} \circ \Phi_{x_1}^{-1}$.
* `Papers.arxiv_2410_10677.lipAtPointZeroSubmodule`,
  `Papers.arxiv_2410_10677.LipAtPointZeroMap`,
  `Papers.arxiv_2410_10677.lipAtPointZeroIsoExtBounded`,
  `Papers.arxiv_2410_10677.lipAtPointZeroIsoBoundedSubtype`: Section 3 identifications of
  $Lip_x^x(M, Y)$.

## Source correspondence

* Section 2, lines 146–155 — `modulusOfCont`, `modulusOfContAt`, `modulusOfCont_mono`,
  `modulusOfContAt_mono`, `continuousAt_iff_tendsto_modulusOfContAt`.
* Definition 2.1 (`merge.tex`, lines 158–162) — `IsLipschitzAt`.
* Proposition 2.2 (`merge.tex`, lines 163–174) — `isLipschitzAt_iff_exists_pos`.
* Section 2, lines 179–188 — `IsPointwiseLipschitz`, `LipAtPointMap`, `pointLipSeminorm`,
  `pointLipSeminorm_eq_sSup`, `pointLipSeminorm_eq_zero_iff`, `LipAtPointMap.instNormedSpace`.
* Proposition 2.3 (`\label{Lip0p}`, `merge.tex`, lines 189–209) — `phiAtPoint`, `phiAtPointInv`,
  `lipAtPointIsoBounded`, `completeSpace_lipAtPointMap_iff`.
* Proposition 2.4 (`\label{Lip0}`, `merge.tex`, lines 210–222) —
  `isLipschitz_and_isBounded_iff_pointwise`, `max_lipschitzSeminorm_iSup_norm_eq`.
* Remark 2.5 (`merge.tex`, lines 223–225) — `lipAtPointIso`.
* Proposition 2.6 (`merge.tex`, lines 226–246) — `eq_zero_of_lipAtPointIso_eq_self`.
* Section 3, lines 253–258 — `lipAtPointZeroSubmodule`, `LipAtPointZeroMap`,
  `lipAtPointZeroIsoExtBounded`, `lipAtPointZeroIsoBoundedSubtype`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_10677

open Filter Metric Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

universe u v

/-- Copy of a type `α` equipped with the discrete topology (`WithDiscreteTopology α`), used so
`Discrete M →ᵇ Y` models $\ell_\infty(M, Y)$. -/
abbrev Discrete (α : Type u) : Type u := WithDiscreteTopology α

section ModulusOfContinuity

variable {M : Type u} [MetricSpace M] {N : Type v} [MetricSpace N]

/-- The global modulus of continuity $\omega_f(t) := \sup \{ d(f(x), f(y)) : d(x, y) \le t \}$ of a
mapping `f : M → N` between metric spaces, valued in `ℝ≥0∞`. -/
noncomputable def modulusOfCont (f : M → N) (t : ℝ) : ℝ≥0∞ :=
  ⨆ (x : M) (y : M) (_ : dist x y ≤ t), ENNReal.ofReal (dist (f x) (f y))

/-- Explicit equational unfolding of `modulusOfCont`. -/
lemma modulusOfCont_def (f : M → N) (t : ℝ) :
    modulusOfCont f t =
      ⨆ (x : M) (y : M) (_ : dist x y ≤ t), ENNReal.ofReal (dist (f x) (f y)) := rfl

/-- The modulus of continuity of `f : M → N` at `x₀ : M`, defined by
$\omega_f^{x_0}(t) := \sup \{ d(f(x), f(x_0)) : d(x, x_0) \le t \}$ in `ℝ≥0∞`. -/
noncomputable def modulusOfContAt (f : M → N) (x₀ : M) (t : ℝ) : ℝ≥0∞ :=
  ⨆ (x : M) (_ : dist x x₀ ≤ t), ENNReal.ofReal (dist (f x) (f x₀))

/-- Explicit equational unfolding of `modulusOfContAt`. -/
lemma modulusOfContAt_def (f : M → N) (x₀ : M) (t : ℝ) :
    modulusOfContAt f x₀ t =
      ⨆ (x : M) (_ : dist x x₀ ≤ t), ENNReal.ofReal (dist (f x) (f x₀)) := rfl

/-- The global modulus of continuity `modulusOfCont f` is monotone in `t : ℝ`. -/
theorem modulusOfCont_mono (f : M → N) : Monotone (modulusOfCont f) := fun _ _ ht ↦
  iSup_mono fun _ ↦ iSup_mono fun _ ↦ iSup_le fun hxy ↦ le_iSup_of_le (hxy.trans ht) le_rfl

/-- The modulus of continuity at `x₀`, `modulusOfContAt f x₀`, is monotone in `t : ℝ`. -/
theorem modulusOfContAt_mono (f : M → N) (x₀ : M) : Monotone (modulusOfContAt f x₀) :=
  fun _ _ ht ↦ iSup_mono fun _ ↦ iSup_le fun hx ↦ le_iSup_of_le (hx.trans ht) le_rfl

/-- Any `x : M` within distance `t` of `x₀` satisfies
`ENNReal.ofReal (dist (f x) (f x₀)) ≤ modulusOfContAt f x₀ t`. -/
theorem ofReal_dist_le_modulusOfContAt (f : M → N) {x x₀ : M} {t : ℝ} (hx : dist x x₀ ≤ t) :
    ENNReal.ofReal (dist (f x) (f x₀)) ≤ modulusOfContAt f x₀ t :=
  le_iSup_of_le x (le_iSup_of_le hx le_rfl)

/-- Upper-bound characterization for `modulusOfContAt f x₀ t`. -/
theorem modulusOfContAt_le {f : M → N} {x₀ : M} {t : ℝ} {c : ℝ≥0∞}
    (h : ∀ x : M, dist x x₀ ≤ t → ENNReal.ofReal (dist (f x) (f x₀)) ≤ c) :
    modulusOfContAt f x₀ t ≤ c :=
  iSup₂_le h

/-- A mapping `f : M → N` between metric spaces is continuous at `x₀` if and only if its modulus
of continuity at `x₀` tends to `0` as `t → 0⁺`. -/
theorem continuousAt_iff_tendsto_modulusOfContAt (f : M → N) (x₀ : M) :
    ContinuousAt f x₀ ↔
      Tendsto (modulusOfContAt f x₀) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  constructor
  · intro hf
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    have hex : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
      rcases eq_top_or_lt_top ε with rfl | htop
      · exact ⟨1, zero_lt_one, le_top⟩
      · exact ⟨ε.toReal / 2, half_pos (ENNReal.toReal_pos hε.ne' htop.ne),
          (ENNReal.ofReal_le_ofReal (half_le_self ENNReal.toReal_nonneg)).trans
            ENNReal.ofReal_toReal_le⟩
    obtain ⟨r, hr0, hrε⟩ := hex
    obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp hf r hr0
    refine Filter.mem_of_superset (Ioo_mem_nhdsGT hδ0) fun t ht ↦ ?_
    exact (modulusOfContAt_le fun x hx ↦ ENNReal.ofReal_le_ofReal (hδ (hx.trans_lt ht.2)).le).trans
      hrε
  · intro hlim
    refine Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    have hmem : ∀ᶠ t in nhdsWithin 0 (Ioi 0), modulusOfContAt f x₀ t ≤ ENNReal.ofReal (ε / 2) :=
      (ENNReal.tendsto_nhds_zero.mp hlim) (ENNReal.ofReal (ε / 2))
        (ENNReal.ofReal_pos.mpr (half_pos hε))
    rcases mem_nhdsWithin.mp hmem with ⟨U, hU_open, h0U, hU_sub⟩
    obtain ⟨δ, hδ0, hδ_ball⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
    refine ⟨δ / 2, half_pos hδ0, fun x hx ↦ ?_⟩
    have hmem_ball : δ / 2 ∈ ball (0 : ℝ) δ ∩ Ioi 0 := by
      refine ⟨?_, half_pos hδ0⟩
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ0)]
      exact half_lt_self hδ0
    have hmod := (ofReal_dist_le_modulusOfContAt f hx.le).trans
      (hU_sub ⟨hδ_ball hmem_ball.1, hmem_ball.2⟩)
    have hreal : dist (f x) (f x₀) ≤ ε / 2 :=
      (ENNReal.ofReal_le_ofReal_iff (half_pos hε).le).mp hmod
    linarith

end ModulusOfContinuity

section PointwiseLipschitzDefs

variable {M : Type u} [MetricSpace M] {N : Type v} [MetricSpace N]

/-- Definition 2.1: a mapping `f : M → N` between metric spaces is *Lipschitz at `x₀ : M`* if
$\sup \{ \omega_f^{x_0}(t) / t : t > 0 \} < \infty$. -/
def IsLipschitzAt (x₀ : M) (f : M → N) : Prop :=
  (⨆ (t : ℝ) (_ : 0 < t), modulusOfContAt f x₀ t / ENNReal.ofReal t) < ⊤

/-- Explicit equational unfolding of `IsLipschitzAt`. -/
lemma isLipschitzAt_def (x₀ : M) (f : M → N) :
    IsLipschitzAt x₀ f =
      ((⨆ (t : ℝ) (_ : 0 < t), modulusOfContAt f x₀ t / ENNReal.ofReal t) < ⊤) := rfl

@[simp, grind =]
lemma isLipschitzAt_iff {x₀ : M} {f : M → N} :
    IsLipschitzAt x₀ f ↔
      (⨆ (t : ℝ) (_ : 0 < t), modulusOfContAt f x₀ t / ENNReal.ofReal t) < ⊤ := Iff.rfl

/-- A mapping `f : M → N` is *pointwise Lipschitz in `M`* if it is Lipschitz at every `x : M`. -/
def IsPointwiseLipschitz (f : M → N) : Prop :=
  ∀ x : M, IsLipschitzAt x f

/-- Explicit equational unfolding of `IsPointwiseLipschitz`. -/
lemma isPointwiseLipschitz_def (f : M → N) :
    IsPointwiseLipschitz f = (∀ x : M, IsLipschitzAt x f) := rfl

@[simp, grind =]
lemma isPointwiseLipschitz_iff {f : M → N} :
    IsPointwiseLipschitz f ↔ ∀ x : M, IsLipschitzAt x f := Iff.rfl

/-- Proposition 2.2: `f : M → N` is Lipschitz at `x₀` if and only if there exists `k > 0` such
that `dist (f x) (f x₀) ≤ k * dist x x₀` for all `x : M`. -/
theorem isLipschitzAt_iff_exists_pos {x₀ : M} {f : M → N} :
    IsLipschitzAt x₀ f ↔ ∃ k : ℝ, 0 < k ∧ ∀ x : M, dist (f x) (f x₀) ≤ k * dist x x₀ := by
  constructor
  · intro h
    set S : ℝ≥0∞ := ⨆ (t : ℝ) (_ : 0 < t), modulusOfContAt f x₀ t / ENNReal.ofReal t
    refine ⟨S.toReal + 1, by positivity, fun x ↦ ?_⟩
    by_cases hx : x = x₀
    · rw [hx]; simp
    · have ht : 0 < dist x x₀ := dist_pos.mpr hx
      have hdiv : ENNReal.ofReal (dist (f x) (f x₀) / dist x x₀) ≤ S := by
        rw [ENNReal.ofReal_div_of_pos ht]
        exact (ENNReal.div_le_div_right (ofReal_dist_le_modulusOfContAt f le_rfl) _).trans
          (le_iSup_of_le (dist x x₀) (le_iSup_of_le ht le_rfl))
      have hreal : dist (f x) (f x₀) / dist x x₀ ≤ S.toReal :=
        (ENNReal.ofReal_le_iff_le_toReal h.ne).mp hdiv
      exact (div_le_iff₀ ht).mp (hreal.trans (by linarith))
  · rintro ⟨k, hk0, hk⟩
    refine lt_of_le_of_lt (iSup₂_le (a := ENNReal.ofReal k) fun t ht ↦ ?_) ENNReal.ofReal_lt_top
    have ht_pos : 0 < ENNReal.ofReal t := ENNReal.ofReal_pos.mpr ht
    refine (ENNReal.div_le_iff ht_pos.ne' ENNReal.ofReal_ne_top).mpr ?_
    refine modulusOfContAt_le fun x hx ↦ ?_
    calc ENNReal.ofReal (dist (f x) (f x₀))
      _ ≤ ENNReal.ofReal (k * dist x x₀) := ENNReal.ofReal_le_ofReal (hk x)
      _ ≤ ENNReal.ofReal (k * t) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hx hk0.le)
      _ = ENNReal.ofReal k * ENNReal.ofReal t := ENNReal.ofReal_mul hk0.le

/-- Equivalence between `IsLipschitzAt x₀ f` and `IsExtBounded x₀ (f x₀) f`. -/
theorem isLipschitzAt_iff_isExtBounded {x₀ : M} {f : M → N} :
    IsLipschitzAt x₀ f ↔ IsExtBounded x₀ (f x₀) f :=
  isLipschitzAt_iff_exists_pos.trans isExtBounded_iff.symm

/-- Every map Lipschitz at `x₀` is continuous at `x₀`. -/
theorem IsLipschitzAt.continuousAt {x₀ : M} {f : M → N} (hf : IsLipschitzAt x₀ f) :
    ContinuousAt f x₀ := by
  obtain ⟨k, hk0, hk⟩ := isLipschitzAt_iff_exists_pos.mp hf
  refine Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε / k, div_pos hε hk0, fun x hx ↦ ?_⟩
  exact (hk x).trans_lt ((mul_lt_mul_of_pos_left hx hk0).trans_eq (mul_div_cancel₀ ε hk0.ne'))

/-- Every constant map is Lipschitz at every point. -/
theorem isLipschitzAt_const (x₀ : M) (y : N) : IsLipschitzAt x₀ (fun _ : M ↦ y) :=
  isLipschitzAt_iff_exists_pos.mpr ⟨1, zero_lt_one, fun _ ↦ by simp [dist_nonneg]⟩

/-- Every globally Lipschitz map is Lipschitz at every point. -/
theorem isLipschitzAt_of_isLipschitz {f : M → N} (hf : IsLipschitz f) (x₀ : M) :
    IsLipschitzAt x₀ f :=
  isLipschitzAt_iff_isExtBounded.mpr (isExtBounded_of_isLipschitz hf rfl)

/-- Every globally Lipschitz map is pointwise Lipschitz. -/
theorem isPointwiseLipschitz_of_isLipschitz {f : M → N} (hf : IsLipschitz f) :
    IsPointwiseLipschitz f :=
  fun x ↦ isLipschitzAt_of_isLipschitz hf x

end PointwiseLipschitzDefs

section LipAtPointSpace

/-- The space $Lip^{x_0}(M, Y)$ of mappings from a metric space `M` into a normed space `Y`
that are Lipschitz at the designated point `x₀ : M`. -/
structure LipAtPointMap (M : Type u) [MetricSpace M] (x₀ : M)
    (Y : Type v) [NormedAddCommGroup Y] where
  /-- Underlying function `M → Y`. -/
  toFun : M → Y
  /-- Certificate that `toFun` is Lipschitz at `x₀`. -/
  isLipschitzAt : IsLipschitzAt x₀ toFun

namespace LipAtPointMap

section VectorSpace

variable {M : Type u} [MetricSpace M] {x₀ : M} {Y : Type v} [NormedAddCommGroup Y]

/-- `FunLike` coercion sending `f : LipAtPointMap M x₀ Y` to `M → Y`. -/
instance instFunLike : FunLike (LipAtPointMap M x₀ Y) M Y where
  coe f := f.toFun
  coe_injective := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by subst h; rfl

@[simp] lemma toFun_eq_coe (f : LipAtPointMap M x₀ Y) : f.toFun = f := rfl
@[simp, grind =] lemma coe_mk (f : M → Y) (hf : IsLipschitzAt x₀ f) :
    ((⟨f, hf⟩ : LipAtPointMap M x₀ Y) : M → Y) = f := rfl
@[simp, grind =] lemma mk_apply (f : M → Y) (hf : IsLipschitzAt x₀ f) (x : M) :
    (⟨f, hf⟩ : LipAtPointMap M x₀ Y) x = f x := rfl

/-- Two mappings in `LipAtPointMap M x₀ Y` are equal if and only if they agree pointwise. -/
@[ext, grind ext]
theorem ext {f g : LipAtPointMap M x₀ Y} (h : ∀ x : M, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Zero element of `LipAtPointMap M x₀ Y`. -/
instance instZero : Zero (LipAtPointMap M x₀ Y) where
  zero := ⟨0, isLipschitzAt_const x₀ 0⟩

/-- Pointwise addition on `LipAtPointMap M x₀ Y`. -/
instance instAdd : Add (LipAtPointMap M x₀ Y) where
  add f g := ⟨fun x ↦ f x + g x, by
    obtain ⟨kf, hkf0, hkf⟩ := isLipschitzAt_iff_exists_pos.mp f.isLipschitzAt
    obtain ⟨kg, hkg0, hkg⟩ := isLipschitzAt_iff_exists_pos.mp g.isLipschitzAt
    refine isLipschitzAt_iff_exists_pos.mpr ⟨kf + kg, add_pos hkf0 hkg0, fun x ↦ ?_⟩
    rw [dist_eq_norm, show f x + g x - (f x₀ + g x₀) = (f x - f x₀) + (g x - g x₀) by abel]
    have hfx : ‖f x - f x₀‖ ≤ kf * dist x x₀ := by rw [← dist_eq_norm]; exact hkf x
    have hgx : ‖g x - g x₀‖ ≤ kg * dist x x₀ := by rw [← dist_eq_norm]; exact hkg x
    exact (norm_add_le _ _).trans ((add_le_add hfx hgx).trans_eq (add_mul _ _ _).symm)⟩

/-- Pointwise negation on `LipAtPointMap M x₀ Y`. -/
instance instNeg : Neg (LipAtPointMap M x₀ Y) where
  neg f := ⟨fun x ↦ -f x, by
    obtain ⟨kf, hkf0, hkf⟩ := isLipschitzAt_iff_exists_pos.mp f.isLipschitzAt
    refine isLipschitzAt_iff_exists_pos.mpr ⟨kf, hkf0, fun x ↦ ?_⟩
    rw [dist_eq_norm, neg_sub_neg, norm_sub_rev, ← dist_eq_norm]
    exact hkf x⟩

/-- Pointwise subtraction on `LipAtPointMap M x₀ Y`. -/
instance instSub : Sub (LipAtPointMap M x₀ Y) where
  sub f g := ⟨fun x ↦ f x - g x, by
    obtain ⟨kf, hkf0, hkf⟩ := isLipschitzAt_iff_exists_pos.mp f.isLipschitzAt
    obtain ⟨kg, hkg0, hkg⟩ := isLipschitzAt_iff_exists_pos.mp g.isLipschitzAt
    refine isLipschitzAt_iff_exists_pos.mpr ⟨kf + kg, add_pos hkf0 hkg0, fun x ↦ ?_⟩
    rw [dist_eq_norm, show f x - g x - (f x₀ - g x₀) = (f x - f x₀) - (g x - g x₀) by abel]
    have hfx : ‖f x - f x₀‖ ≤ kf * dist x x₀ := by rw [← dist_eq_norm]; exact hkf x
    have hgx : ‖g x - g x₀‖ ≤ kg * dist x x₀ := by rw [← dist_eq_norm]; exact hkg x
    exact (norm_sub_le _ _).trans ((add_le_add hfx hgx).trans_eq (add_mul _ _ _).symm)⟩

/-- Pointwise natural scalar multiplication on `LipAtPointMap M x₀ Y`. -/
instance instNSMul : SMul ℕ (LipAtPointMap M x₀ Y) where
  smul n f := ⟨fun x ↦ n • f x, by
    obtain ⟨kf, hkf0, hkf⟩ := isLipschitzAt_iff_exists_pos.mp f.isLipschitzAt
    refine isLipschitzAt_iff_exists_pos.mpr ⟨(n : ℝ) * kf + 1, by positivity, fun x ↦ ?_⟩
    have hfx : ‖f x - f x₀‖ ≤ kf * dist x x₀ := by rw [← dist_eq_norm]; exact hkf x
    calc dist (n • f x) (n • f x₀)
      _ = ‖n • (f x - f x₀)‖ := by rw [dist_eq_norm, ← nsmul_sub]
      _ ≤ (n : ℝ) * ‖f x - f x₀‖ := norm_nsmul_le
      _ ≤ (n : ℝ) * (kf * dist x x₀) := mul_le_mul_of_nonneg_left hfx (Nat.cast_nonneg n)
      _ = ((n : ℝ) * kf) * dist x x₀ := (mul_assoc _ _ _).symm
      _ ≤ ((n : ℝ) * kf + 1) * dist x x₀ := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg⟩

/-- Pointwise integer scalar multiplication on `LipAtPointMap M x₀ Y`. -/
instance instZSMul : SMul ℤ (LipAtPointMap M x₀ Y) where
  smul z f := ⟨fun x ↦ z • f x, by
    obtain ⟨kf, hkf0, hkf⟩ := isLipschitzAt_iff_exists_pos.mp f.isLipschitzAt
    refine isLipschitzAt_iff_exists_pos.mpr ⟨|(z : ℝ)| * kf + 1, by positivity, fun x ↦ ?_⟩
    have hfx : ‖f x - f x₀‖ ≤ kf * dist x x₀ := by rw [← dist_eq_norm]; exact hkf x
    calc dist (z • f x) (z • f x₀)
      _ = ‖z • (f x - f x₀)‖ := by rw [dist_eq_norm, ← zsmul_sub]
      _ ≤ |(z : ℝ)| * ‖f x - f x₀‖ := by rw [← Int.norm_eq_abs]; exact norm_zsmul_le z (f x - f x₀)
      _ ≤ |(z : ℝ)| * (kf * dist x x₀) := mul_le_mul_of_nonneg_left hfx (abs_nonneg _)
      _ = (|(z : ℝ)| * kf) * dist x x₀ := (mul_assoc _ _ _).symm
      _ ≤ (|(z : ℝ)| * kf + 1) * dist x x₀ := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg⟩

@[simp] lemma coe_zero : ((0 : LipAtPointMap M x₀ Y) : M → Y) = 0 := rfl
@[simp] lemma zero_apply (x : M) : (0 : LipAtPointMap M x₀ Y) x = 0 := rfl
@[simp] lemma coe_add (f g : LipAtPointMap M x₀ Y) :
    ((f + g : LipAtPointMap M x₀ Y) : M → Y) = (f : M → Y) + (g : M → Y) := rfl
@[simp] lemma add_apply (f g : LipAtPointMap M x₀ Y) (x : M) : (f + g) x = f x + g x := rfl
@[simp] lemma coe_neg (f : LipAtPointMap M x₀ Y) :
    ((-f : LipAtPointMap M x₀ Y) : M → Y) = -(f : M → Y) := rfl
@[simp] lemma neg_apply (f : LipAtPointMap M x₀ Y) (x : M) : (-f) x = -(f x) := rfl
@[simp] lemma coe_sub (f g : LipAtPointMap M x₀ Y) :
    ((f - g : LipAtPointMap M x₀ Y) : M → Y) = (f : M → Y) - (g : M → Y) := rfl
@[simp] lemma sub_apply (f g : LipAtPointMap M x₀ Y) (x : M) : (f - g) x = f x - g x := rfl

/-- Additive commutative group structure on `LipAtPointMap M x₀ Y`. -/
instance instAddCommGroup : AddCommGroup (LipAtPointMap M x₀ Y) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Pointwise real scalar multiplication on `LipAtPointMap M x₀ Y`. -/
instance instSMul [NormedSpace ℝ Y] : SMul ℝ (LipAtPointMap M x₀ Y) where
  smul c f := ⟨fun x ↦ c • f x, by
    obtain ⟨kf, hkf0, hkf⟩ := isLipschitzAt_iff_exists_pos.mp f.isLipschitzAt
    refine isLipschitzAt_iff_exists_pos.mpr ⟨|c| * kf + 1, by positivity, fun x ↦ ?_⟩
    have hfx : ‖f x - f x₀‖ ≤ kf * dist x x₀ := by rw [← dist_eq_norm]; exact hkf x
    calc dist (c • f x) (c • f x₀)
      _ = |c| * ‖f x - f x₀‖ := by rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
      _ ≤ |c| * (kf * dist x x₀) := mul_le_mul_of_nonneg_left hfx (abs_nonneg c)
      _ = (|c| * kf) * dist x x₀ := (mul_assoc _ _ _).symm
      _ ≤ (|c| * kf + 1) * dist x x₀ := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg⟩

@[simp] lemma coe_smul [NormedSpace ℝ Y] (c : ℝ) (f : LipAtPointMap M x₀ Y) :
    ((c • f : LipAtPointMap M x₀ Y) : M → Y) = c • (f : M → Y) := rfl
@[simp] lemma smul_apply [NormedSpace ℝ Y] (c : ℝ) (f : LipAtPointMap M x₀ Y) (x : M) :
    (c • f) x = c • f x := rfl

/-- Real module structure on `LipAtPointMap M x₀ Y`. -/
instance instModule [NormedSpace ℝ Y] : Module ℝ (LipAtPointMap M x₀ Y) :=
  DFunLike.coe_injective.module ℝ
    { toFun := fun f : LipAtPointMap M x₀ Y ↦ (f : M → Y)
      map_add' := coe_add
      map_zero' := coe_zero }
    coe_smul

/-- Re-center `f : LipAtPointMap M x₀ Y` at `x₀` as an element `x ↦ f x - f x₀` of
`ExtBoundedMap M x₀ Y 0`. -/
def toCenteredExtBounded (f : LipAtPointMap M x₀ Y) : ExtBoundedMap M x₀ Y (0 : Y) :=
  ⟨fun x ↦ f x - f x₀, by
    obtain ⟨k, hk0, hk⟩ := isLipschitzAt_iff_exists_pos.mp f.isLipschitzAt
    exact isExtBounded_iff.mpr ⟨k, hk0, fun x ↦ by
      rw [dist_zero_right, ← dist_eq_norm]; exact hk x⟩⟩

@[simp] lemma toCenteredExtBounded_apply (f : LipAtPointMap M x₀ Y) (x : M) :
    f.toCenteredExtBounded x = f x - f x₀ := rfl

end VectorSpace

end LipAtPointMap

section SeminormAndNorm

variable {M : Type u} [MetricSpace M] {x₀ : M} {Y : Type v} [NormedAddCommGroup Y]

/-- The seminorm
$\|f\|_{x_0} := \inf \{ k \ge 0 : \forall x \in M,\ \|f(x) - f(x_0)\| \le k\,d(x, x_0) \}$
on `LipAtPointMap M x₀ Y`. -/
noncomputable def pointLipSeminorm (f : LipAtPointMap M x₀ Y) : ℝ :=
  sInf { k : ℝ | 0 ≤ k ∧ ∀ x : M, ‖f x - f x₀‖ ≤ k * dist x x₀ }

/-- Explicit equational unfolding of `pointLipSeminorm`. -/
lemma pointLipSeminorm_def (f : LipAtPointMap M x₀ Y) :
    pointLipSeminorm f = sInf { k : ℝ | 0 ≤ k ∧ ∀ x : M, ‖f x - f x₀‖ ≤ k * dist x x₀ } := rfl

/-- Identification of `pointLipSeminorm f` with the extensively bounded norm of `x ↦ f x - f x₀`. -/
theorem pointLipSeminorm_eq_norm_toCenteredExtBounded (f : LipAtPointMap M x₀ Y) :
    pointLipSeminorm f = ‖f.toCenteredExtBounded‖ := by
  rw [pointLipSeminorm_def, ExtBoundedMap.norm_def, ExtBoundedMap.dist_def]
  congr 1; ext k
  simp only [mem_ofPred_eq, LipAtPointMap.toCenteredExtBounded_apply, ExtBoundedMap.zero_apply,
    dist_zero_right]

/-- `pointLipSeminorm f` is always nonnegative. -/
theorem pointLipSeminorm_nonneg (f : LipAtPointMap M x₀ Y) : 0 ≤ pointLipSeminorm f := by
  rw [pointLipSeminorm_eq_norm_toCenteredExtBounded]; exact norm_nonneg _

/-- Pointwise bound `‖f x - f x₀‖ ≤ pointLipSeminorm f * dist x x₀`. -/
theorem norm_sub_apply_le (f : LipAtPointMap M x₀ Y) (x : M) :
    ‖f x - f x₀‖ ≤ pointLipSeminorm f * dist x x₀ := by
  rw [pointLipSeminorm_eq_norm_toCenteredExtBounded]
  exact f.toCenteredExtBounded.norm_apply_le x

/-- Order characterization of `pointLipSeminorm f`. -/
theorem pointLipSeminorm_le_iff {f : LipAtPointMap M x₀ Y} {c : ℝ} (hc : 0 ≤ c) :
    pointLipSeminorm f ≤ c ↔ ∀ x : M, ‖f x - f x₀‖ ≤ c * dist x x₀ := by
  rw [pointLipSeminorm_eq_norm_toCenteredExtBounded, ExtBoundedMap.norm_le_iff hc]
  simp only [LipAtPointMap.toCenteredExtBounded_apply]

/-- Supremum characterization
$\|f\|_{x_0} = \sup \{ \|f(x) - f(x_0)\| / d(x, x_0) : x \in M,\ x \ne x_0 \}$. -/
theorem pointLipSeminorm_eq_sSup (f : LipAtPointMap M x₀ Y) :
    pointLipSeminorm f =
      sSup { r : ℝ | ∃ x : M, x ≠ x₀ ∧ r = ‖f x - f x₀‖ / dist x x₀ } := by
  rw [pointLipSeminorm_eq_norm_toCenteredExtBounded, ExtBoundedMap.norm_eq_sSup]
  simp only [LipAtPointMap.toCenteredExtBounded_apply]

/-- Kernel characterization: `pointLipSeminorm f = 0` if and only if `f` is constant on `M`. -/
theorem pointLipSeminorm_eq_zero_iff (f : LipAtPointMap M x₀ Y) :
    pointLipSeminorm f = 0 ↔ ∀ x : M, f x = f x₀ := by
  rw [pointLipSeminorm_eq_norm_toCenteredExtBounded, norm_eq_zero, ExtBoundedMap.ext_iff]
  simp only [LipAtPointMap.toCenteredExtBounded_apply, ExtBoundedMap.zero_apply, sub_eq_zero]

@[simp] theorem pointLipSeminorm_zero :
    pointLipSeminorm (0 : LipAtPointMap M x₀ Y) = 0 :=
  (pointLipSeminorm_eq_zero_iff 0).mpr fun _ ↦ rfl

theorem pointLipSeminorm_neg (f : LipAtPointMap M x₀ Y) :
    pointLipSeminorm (-f) = pointLipSeminorm f := by
  have h : (-f).toCenteredExtBounded = -f.toCenteredExtBounded := by
    ext x; simp [sub_eq_add_neg, add_comm]
  rw [pointLipSeminorm_eq_norm_toCenteredExtBounded, h, norm_neg,
    ← pointLipSeminorm_eq_norm_toCenteredExtBounded]

theorem pointLipSeminorm_add_le (f g : LipAtPointMap M x₀ Y) :
    pointLipSeminorm (f + g) ≤ pointLipSeminorm f + pointLipSeminorm g := by
  have h : (f + g).toCenteredExtBounded = f.toCenteredExtBounded + g.toCenteredExtBounded := by
    ext x; simp [sub_eq_add_neg]; abel
  rw [pointLipSeminorm_eq_norm_toCenteredExtBounded, h,
    pointLipSeminorm_eq_norm_toCenteredExtBounded, pointLipSeminorm_eq_norm_toCenteredExtBounded]
  exact norm_add_le _ _

@[simp] theorem pointLipSeminorm_smul [NormedSpace ℝ Y] (c : ℝ) (f : LipAtPointMap M x₀ Y) :
    pointLipSeminorm (c • f) = |c| * pointLipSeminorm f := by
  have h : (c • f).toCenteredExtBounded = c • f.toCenteredExtBounded := by
    ext x; simp [smul_sub]
  rw [pointLipSeminorm_eq_norm_toCenteredExtBounded, h, norm_smul, Real.norm_eq_abs,
    ← pointLipSeminorm_eq_norm_toCenteredExtBounded]

namespace LipAtPointMap

/-- Metric space structure on `LipAtPointMap M x₀ Y` induced by `d(f, g) = ‖f - g‖_{L^{x_0}}`. -/
noncomputable instance instMetricSpace : MetricSpace (LipAtPointMap M x₀ Y) where
  dist f g := max (pointLipSeminorm (f - g)) ‖(f - g) x₀‖
  dist_self f := by
    rw [sub_self, pointLipSeminorm_zero, zero_apply, norm_zero, max_self]
  dist_comm f g := by
    have h : f - g = -(g - f) := (neg_sub g f).symm
    rw [h, pointLipSeminorm_neg, neg_apply, norm_neg]
  dist_triangle f g h := by
    have hsum : f - h = (f - g) + (g - h) := (sub_add_sub_cancel f g h).symm
    rw [hsum, max_le_iff]
    exact ⟨(pointLipSeminorm_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)),
      (norm_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))⟩
  eq_of_dist_eq_zero {f g} h := by
    rw [max_eq_iff] at h
    have hsub : f - g = 0 := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1] at h2
        have h0 : (f - g) x₀ = 0 := norm_eq_zero.mp (le_antisymm h2 (norm_nonneg _))
        ext x; rw [(pointLipSeminorm_eq_zero_iff (f - g)).mp h1 x, h0, zero_apply]
      · rw [h1] at h2
        have h0 : (f - g) x₀ = 0 := norm_eq_zero.mp h1
        have hs : pointLipSeminorm (f - g) = 0 := le_antisymm h2 (pointLipSeminorm_nonneg _)
        ext x; rw [(pointLipSeminorm_eq_zero_iff (f - g)).mp hs x, h0, zero_apply]
    exact sub_eq_zero.mp hsub

/-- Norm $\|f\|_{L^{x_0}} := \max \{ \|f\|_{x_0}, \|f(x_0)\| \}$ on `LipAtPointMap M x₀ Y`. -/
noncomputable instance instNorm : Norm (LipAtPointMap M x₀ Y) where
  norm f := max (pointLipSeminorm f) ‖f x₀‖

/-- Explicit equational unfolding of the norm on `LipAtPointMap M x₀ Y`. -/
theorem norm_def (f : LipAtPointMap M x₀ Y) :
    ‖f‖ = max (pointLipSeminorm f) ‖f x₀‖ := rfl

/-- Normed additive commutative group structure on `LipAtPointMap M x₀ Y`. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (LipAtPointMap M x₀ Y) :=
  { instNorm, instAddCommGroup, instMetricSpace with
    dist_eq _ _ := by rw [neg_add_eq_sub]; exact instMetricSpace.dist_comm _ _ }

/-- Real normed vector space structure on `LipAtPointMap M x₀ Y`. -/
noncomputable instance instNormedSpace [NormedSpace ℝ Y] :
    NormedSpace ℝ (LipAtPointMap M x₀ Y) :=
  { toModule := instModule
    norm_smul_le := fun c f ↦ by
      rw [norm_def, norm_def, pointLipSeminorm_smul, smul_apply, norm_smul, Real.norm_eq_abs,
        mul_max_of_nonneg _ _ (abs_nonneg c)] }

end LipAtPointMap

end SeminormAndNorm

end LipAtPointSpace

section Proposition2_3

variable {M : Type u} [MetricSpace M] {Y : Type v} [NormedAddCommGroup Y]

/-- Underlying function of Proposition 2.3's forward map $\Phi_x$. -/
def phiAtPointFn [NormedSpace ℝ Y] (x : M) (f : Discrete M →ᵇ Y) : LipAtPointMap M x Y :=
  ⟨fun x' ↦ dist x' x • f (WithTopology.toTopology ⊥ x') + f (WithTopology.toTopology ⊥ x), by
    refine isLipschitzAt_iff_exists_pos.mpr ⟨‖f‖ + 1, by positivity, fun x' ↦ ?_⟩
    simp only [dist_self, zero_smul, zero_add, add_sub_cancel_right, dist_eq_norm, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
    rw [mul_comm (dist x' x)]
    exact (mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) dist_nonneg).trans
      (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)⟩

/-- Norm preservation of `phiAtPointFn`. -/
theorem norm_phiAtPointFn [NormedSpace ℝ Y] (x : M) (f : Discrete M →ᵇ Y) :
    ‖phiAtPointFn x f‖ = ‖f‖ := by
  have hg_x : phiAtPointFn x f x = f (WithTopology.toTopology ⊥ x) := by simp [phiAtPointFn]
  have hle : ‖phiAtPointFn x f‖ ≤ ‖f‖ := by
    rw [LipAtPointMap.norm_def, max_le_iff]
    refine ⟨(pointLipSeminorm_le_iff (norm_nonneg f)).mpr fun x' ↦ ?_, ?_⟩
    · rw [hg_x]
      simp only [phiAtPointFn, LipAtPointMap.mk_apply, add_sub_cancel_right, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
      rw [mul_comm (dist x' x)]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) dist_nonneg
    · rw [hg_x]; exact f.norm_coe_le_norm _
  have hge : ‖f‖ ≤ ‖phiAtPointFn x f‖ := by
    refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun a ↦ ?_
    by_cases ha : a.ofTopology = x
    · have ha' : a = WithTopology.toTopology ⊥ x := by rw [← ha]
      rw [ha', ← hg_x, LipAtPointMap.norm_def]
      exact le_max_right _ _
    · have hpos : 0 < dist a.ofTopology x := dist_pos.mpr ha
      have hsub : ‖phiAtPointFn x f a.ofTopology - phiAtPointFn x f x‖ =
          dist a.ofTopology x * ‖f a‖ := by
        rw [hg_x]
        simp only [phiAtPointFn, LipAtPointMap.mk_apply, add_sub_cancel_right, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
      have hbound : dist a.ofTopology x * ‖f a‖ ≤ ‖phiAtPointFn x f‖ * dist a.ofTopology x := by
        rw [← hsub, LipAtPointMap.norm_def]
        exact (norm_sub_apply_le _ a.ofTopology).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
      rw [mul_comm (dist a.ofTopology x)] at hbound
      exact le_of_mul_le_mul_right hbound hpos
  exact le_antisymm hle hge

/-- Proposition 2.3 forward map $\Phi_x : \ell_\infty(M, Y) \to Lip^x(M, Y)$, sending
`f ↦ (fun x' ↦ dist x' x • f (WithTopology.toTopology ⊥ x') + f (WithTopology.toTopology ⊥ x))`
as a linear isometry. -/
noncomputable def phiAtPoint [NormedSpace ℝ Y] (x : M) :
    (Discrete M →ᵇ Y) →ₗᵢ[ℝ] LipAtPointMap M x Y where
  toFun := phiAtPointFn x
  map_add' f g := by
    ext x'
    simp only [phiAtPointFn, LipAtPointMap.mk_apply, FunLike.coe_add, Pi.add_apply, smul_add]
    exact add_add_add_comm _ _ _ _
  map_smul' c f := by
    ext x'
    simp only [phiAtPointFn, LipAtPointMap.mk_apply, FunLike.coe_smul, Pi.smul_apply,
      LipAtPointMap.smul_apply, RingHom.id_apply, smul_add, smul_comm c]
  norm_map' := norm_phiAtPointFn x

@[simp] theorem phiAtPoint_apply [NormedSpace ℝ Y] (x : M) (f : Discrete M →ᵇ Y) (x' : M) :
    phiAtPoint x f x' =
      dist x' x • f (WithTopology.toTopology ⊥ x') + f (WithTopology.toTopology ⊥ x) := rfl

/-- Underlying function of Proposition 2.3's inverse map $\Phi_x^{-1}$. -/
noncomputable def phiAtPointInvFn [NormedSpace ℝ Y] (x : M) (g : LipAtPointMap M x Y) :
    Discrete M →ᵇ Y :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun a : Discrete M ↦
      @ite _ (a.ofTopology = x) (Classical.propDecidable _)
        (g x) ((dist a.ofTopology x)⁻¹ • (g a.ofTopology - g x)))
    ‖g‖
    (fun a ↦ by
      split_ifs with ha
      · rw [LipAtPointMap.norm_def]; exact le_max_right _ _
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr dist_nonneg)]
        have hpos : 0 < dist a.ofTopology x := dist_pos.mpr ha
        calc (dist a.ofTopology x)⁻¹ * ‖g a.ofTopology - g x‖
          _ ≤ (dist a.ofTopology x)⁻¹ * (pointLipSeminorm g * dist a.ofTopology x) :=
            mul_le_mul_of_nonneg_left (norm_sub_apply_le g a.ofTopology)
              (inv_nonneg.mpr dist_nonneg)
          _ = pointLipSeminorm g := by field_simp [hpos.ne']
          _ ≤ ‖g‖ := by rw [LipAtPointMap.norm_def]; exact le_max_left _ _)

/-- Left inverse identity $\Phi_x^{-1}(\Phi_x(f)) = f$. -/
theorem phiAtPoint_left_inv_aux [NormedSpace ℝ Y] (x : M) (f : Discrete M →ᵇ Y) :
    phiAtPointInvFn x (phiAtPointFn x f) = f := by
  classical
  ext a
  simp only [phiAtPointInvFn, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete,
    phiAtPointFn, LipAtPointMap.mk_apply, dist_self, zero_smul, zero_add, add_sub_cancel_right]
  split_ifs with ha
  · have ha' : WithTopology.toTopology ⊥ x = a := by rw [← ha]
    rw [ha']
  · have hpos : dist a.ofTopology x ≠ 0 := (dist_pos.mpr ha).ne'
    rw [smul_smul, inv_mul_cancel₀ hpos, one_smul]

/-- Right inverse identity $\Phi_x(\Phi_x^{-1}(g)) = g$. -/
theorem phiAtPoint_right_inv_aux [NormedSpace ℝ Y] (x : M) (g : LipAtPointMap M x Y) :
    phiAtPointFn x (phiAtPointInvFn x g) = g := by
  classical
  ext x'
  simp only [phiAtPointFn, LipAtPointMap.mk_apply, phiAtPointInvFn,
    BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete, ite_true]
  split_ifs with hx
  · subst hx; simp
  · have hpos : dist x' x ≠ 0 := (dist_pos.mpr hx).ne'
    rw [smul_smul, mul_inv_cancel₀ hpos, one_smul, sub_add_cancel]

/-- Explicit inverse linear isometry $\Phi_x^{-1} : Lip^x(M, Y) \to \ell_\infty(M, Y)$ sending
`g ↦ fun a ↦ if a.ofTopology = x then g x else (dist a.ofTopology x)⁻¹ • (g a.ofTopology - g x)`. -/
noncomputable def phiAtPointInv [NormedSpace ℝ Y] (x : M) :
    LipAtPointMap M x Y →ₗᵢ[ℝ] (Discrete M →ᵇ Y) where
  toFun := phiAtPointInvFn x
  map_add' g₁ g₂ := by
    classical
    ext a
    simp only [phiAtPointInvFn, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete,
      FunLike.coe_add, Pi.add_apply]
    split_ifs with ha
    · rfl
    · change (dist a.ofTopology x)⁻¹ • ((g₁ a.ofTopology + g₂ a.ofTopology) - (g₁ x + g₂ x)) = _
      rw [show g₁ a.ofTopology + g₂ a.ofTopology - (g₁ x + g₂ x) =
        (g₁ a.ofTopology - g₁ x) + (g₂ a.ofTopology - g₂ x) by abel, smul_add]
  map_smul' c g := by
    classical
    ext a
    simp only [phiAtPointInvFn, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete,
      FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply]
    split_ifs with ha
    · rfl
    · change (dist a.ofTopology x)⁻¹ • (c • g a.ofTopology - c • g x) = _
      rw [← smul_sub, smul_comm]
  norm_map' g := by
    calc ‖phiAtPointInvFn x g‖
      _ = ‖phiAtPointFn x (phiAtPointInvFn x g)‖ := (norm_phiAtPointFn x _).symm
      _ = ‖g‖ := by rw [phiAtPoint_right_inv_aux]

@[simp] theorem phiAtPointInv_apply [NormedSpace ℝ Y] (x : M) (g : LipAtPointMap M x Y)
    (a : Discrete M) :
    phiAtPointInv x g a =
      @ite _ (a.ofTopology = x) (Classical.propDecidable _)
        (g x) ((dist a.ofTopology x)⁻¹ • (g a.ofTopology - g x)) := rfl

/-- Proposition 2.3: linear isometric equivalence
$(Lip^x(M, Y), \|\cdot\|_{L^x}) \simeq_{\mathrm{li}} \ell_\infty(M, Y)$. -/
noncomputable def lipAtPointIsoBounded [NormedSpace ℝ Y] (x : M) :
    (Discrete M →ᵇ Y) ≃ₗᵢ[ℝ] LipAtPointMap M x Y where
  toFun := phiAtPointFn x
  invFun := phiAtPointInvFn x
  left_inv := phiAtPoint_left_inv_aux x
  right_inv := phiAtPoint_right_inv_aux x
  map_add' := (phiAtPoint x).map_add'
  map_smul' := (phiAtPoint x).map_smul'
  norm_map' := norm_phiAtPointFn x

@[simp] theorem lipAtPointIsoBounded_apply [NormedSpace ℝ Y] (x : M) (f : Discrete M →ᵇ Y) :
    lipAtPointIsoBounded x f = phiAtPoint x f := rfl

@[simp] theorem lipAtPointIsoBounded_symm_apply [NormedSpace ℝ Y] (x : M)
    (g : LipAtPointMap M x Y) :
    (lipAtPointIsoBounded x).symm g = phiAtPointInv x g := rfl

/-- If `Y` is complete, then `LipAtPointMap M x Y` is complete. -/
instance LipAtPointMap.instCompleteSpace [NormedSpace ℝ Y] [CompleteSpace Y] (x : M) :
    CompleteSpace (LipAtPointMap M x Y) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hbdd : CauchySeq (fun n ↦ (lipAtPointIsoBounded x).symm (u n)) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := hu ε hε
    refine ⟨K, fun m hm n hn ↦ ?_⟩
    rw [LinearIsometryEquiv.dist_map]
    exact hK m hm n hn
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hbdd
  refine ⟨lipAtPointIsoBounded x L, ?_⟩
  have h1 := ((lipAtPointIsoBounded x).continuous.tendsto L).comp hL
  simpa only [Function.comp_def, LinearIsometryEquiv.apply_symm_apply] using h1

/-- Proposition 2.3 completeness equivalence: for any basepoint `x : M`, `LipAtPointMap M x Y` is a
Banach space if and only if `Y` is a Banach space. -/
theorem completeSpace_lipAtPointMap_iff [NormedSpace ℝ Y] (x : M) :
    CompleteSpace (LipAtPointMap M x Y) ↔ CompleteSpace Y := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let G : ℕ → LipAtPointMap M x Y :=
    fun n ↦ lipAtPointIsoBounded x (BoundedContinuousFunction.const (Discrete M) (u n))
  have hG : CauchySeq G := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := hu ε hε
    refine ⟨K, fun m hm n hn ↦ ?_⟩
    have hsub : G m - G n =
        lipAtPointIsoBounded x (BoundedContinuousFunction.const (Discrete M) (u m - u n)) := by
      have hconst : BoundedContinuousFunction.const (Discrete M) (u m) -
          BoundedContinuousFunction.const (Discrete M) (u n) =
          BoundedContinuousFunction.const (Discrete M) (u m - u n) := by
        ext a; rfl
      rw [← hconst, map_sub]
    rw [dist_eq_norm, hsub, LinearIsometryEquiv.norm_map]
    exact (BoundedContinuousFunction.norm_const_le (u m - u n)).trans_lt
      (by simpa only [dist_eq_norm] using hK m hm n hn)
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hG
  let L : Discrete M →ᵇ Y := (lipAtPointIsoBounded x).symm g
  have hL : Tendsto (fun n ↦ BoundedContinuousFunction.const (Discrete M) (u n)) atTop (𝓝 L) := by
    have h1 := ((lipAtPointIsoBounded x).symm.continuous.tendsto g).comp hg
    simpa only [Function.comp_def, G, L, LinearIsometryEquiv.symm_apply_apply] using h1
  refine ⟨L (WithTopology.toTopology ⊥ x), tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) (tendsto_iff_dist_tendsto_zero.mp hL)
  exact @BoundedContinuousFunction.dist_coe_le_dist (Discrete M) Y _ _
    (BoundedContinuousFunction.const (Discrete M) (u n)) L (WithTopology.toTopology ⊥ x)

end Proposition2_3

section Proposition2_4

variable {M : Type u} [MetricSpace M] {Y : Type v} [NormedAddCommGroup Y]

/-- Proposition 2.4: a mapping `f : M → Y` is bounded and globally Lipschitz if and only if `f`
is bounded, pointwise Lipschitz, and $\sup_{x \in M} \|f\|_x < \infty$. -/
theorem isLipschitz_and_isBounded_iff_pointwise (f : M → Y) :
    (IsLipschitz f ∧ Bornology.IsBounded (Set.range f)) ↔
      (Bornology.IsBounded (Set.range f) ∧
        ∃ hf : IsPointwiseLipschitz f,
          BddAbove (Set.range fun x : M ↦ pointLipSeminorm ⟨f, hf x⟩)) := by
  constructor
  · rintro ⟨hf_lip, hbdd⟩
    refine ⟨hbdd, isPointwiseLipschitz_of_isLipschitz hf_lip, ⟨lipschitzSeminorm f, ?_⟩⟩
    rintro _ ⟨x, rfl⟩
    refine (pointLipSeminorm_le_iff (lipschitzSeminorm_nonneg f)).mpr fun x' ↦ ?_
    simpa only [LipAtPointMap.mk_apply, ← dist_eq_norm] using
      dist_le_lipschitzSeminorm_mul_dist hf_lip x' x
  · rintro ⟨hbdd, hf, K, hK⟩
    refine ⟨isLipschitz_iff_exists_real.mpr ⟨max K 0, le_max_right K 0, fun x y ↦ ?_⟩, hbdd⟩
    have hsemi_le : pointLipSeminorm ⟨f, hf y⟩ ≤ K := hK ⟨y, rfl⟩
    calc dist (f x) (f y)
      _ = ‖f x - f y‖ := dist_eq_norm _ _
      _ ≤ pointLipSeminorm ⟨f, hf y⟩ * dist x y := norm_sub_apply_le ⟨f, hf y⟩ x
      _ ≤ K * dist x y := mul_le_mul_of_nonneg_right hsemi_le dist_nonneg
      _ ≤ max K 0 * dist x y := mul_le_mul_of_nonneg_right (le_max_left K 0) dist_nonneg

/-- Proposition 2.4 norm identity: for a nonempty metric space `M` and a bounded globally
Lipschitz mapping `f : M → Y`,
$\max \{ \|f\|_{\mathrm{Lip}}, \sup_{x \in M} \|f(x)\| \} = \sup_{x \in M} \|f\|_{L^x}$. -/
theorem max_lipschitzSeminorm_iSup_norm_eq [Nonempty M] {f : M → Y}
    (hf_lip : IsLipschitz f) (hbdd : Bornology.IsBounded (Set.range f))
    (hf : IsPointwiseLipschitz f := isPointwiseLipschitz_of_isLipschitz hf_lip) :
    max (lipschitzSeminorm f) (⨆ x : M, ‖f x‖) =
      ⨆ x : M, ‖(⟨f, hf x⟩ : LipAtPointMap M x Y)‖ := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hbdd_norm : BddAbove (Set.range fun x : M ↦ ‖f x‖) :=
    ⟨C, by rintro _ ⟨x, rfl⟩; exact hC (f x) ⟨x, rfl⟩⟩
  have hpt_le : ∀ x : M,
      ‖(⟨f, hf x⟩ : LipAtPointMap M x Y)‖ ≤ max (lipschitzSeminorm f) (⨆ y : M, ‖f y‖) := by
    intro x
    rw [LipAtPointMap.norm_def, max_le_iff]
    refine ⟨le_trans ((pointLipSeminorm_le_iff (lipschitzSeminorm_nonneg f)).mpr fun x' ↦ ?_)
      (le_max_left _ _), (le_ciSup hbdd_norm x).trans (le_max_right _ _)⟩
    simpa only [LipAtPointMap.mk_apply, ← dist_eq_norm] using
      dist_le_lipschitzSeminorm_mul_dist hf_lip x' x
  have hbdd_lip : BddAbove (Set.range fun x : M ↦ ‖(⟨f, hf x⟩ : LipAtPointMap M x Y)‖) :=
    ⟨max (lipschitzSeminorm f) (⨆ y : M, ‖f y‖), by rintro _ ⟨x, rfl⟩; exact hpt_le x⟩
  refine le_antisymm ?_ (ciSup_le hpt_le)
  rw [max_le_iff]
  refine ⟨lipschitzSeminorm_le_of_forall
      (Real.iSup_nonneg fun x : M ↦ norm_nonneg (⟨f, hf x⟩ : LipAtPointMap M x Y)) fun x y ↦ ?_,
    ciSup_le fun x ↦ ?_⟩
  · calc dist (f x) (f y)
      _ = ‖f x - f y‖ := dist_eq_norm _ _
      _ ≤ pointLipSeminorm ⟨f, hf y⟩ * dist x y := norm_sub_apply_le ⟨f, hf y⟩ x
      _ ≤ ‖(⟨f, hf y⟩ : LipAtPointMap M y Y)‖ * dist x y :=
        mul_le_mul_of_nonneg_right (by rw [LipAtPointMap.norm_def]; exact le_max_left _ _)
          dist_nonneg
      _ ≤ (⨆ z : M, ‖(⟨f, hf z⟩ : LipAtPointMap M z Y)‖) * dist x y :=
        mul_le_mul_of_nonneg_right (le_ciSup hbdd_lip y) dist_nonneg
  · have hfx : ‖f x‖ ≤ ‖(⟨f, hf x⟩ : LipAtPointMap M x Y)‖ := by
      rw [LipAtPointMap.norm_def]; exact le_max_right _ _
    exact hfx.trans (le_ciSup hbdd_lip x)

end Proposition2_4

section Remark2_5AndProposition2_6

/-- Remark 2.5: canonical linear isometric equivalence
$\Phi_{x_2} \circ \Phi_{x_1}^{-1} :
(Lip^{x_1}(M, Y), \|\cdot\|_{L^{x_1}}) \simeq_{\mathrm{li}} (Lip^{x_2}(M, Y), \|\cdot\|_{L^{x_2}})$.
-/
noncomputable def lipAtPointIso {M : Type u} [MetricSpace M]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (x₁ x₂ : M) :
    LipAtPointMap M x₁ Y ≃ₗᵢ[ℝ] LipAtPointMap M x₂ Y :=
  (lipAtPointIsoBounded x₁).symm.trans (lipAtPointIsoBounded x₂)

@[simp] theorem lipAtPointIso_apply_at {M : Type u} [MetricSpace M]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (x₁ x₂ : M) (g : LipAtPointMap M x₁ Y) (x : M) :
    lipAtPointIso x₁ x₂ g x =
      dist x x₂ • (@ite _ (x = x₁) (Classical.propDecidable _)
        (g x₁) ((dist x x₁)⁻¹ • (g x - g x₁))) +
        (@ite _ (x₂ = x₁) (Classical.propDecidable _)
          (g x₁) ((dist x₂ x₁)⁻¹ • (g x₂ - g x₁))) := rfl

/-- Proposition 2.6: if `X, Y` are real normed spaces, `x₁ ≠ x₂`, and `f : X → Y` is fixed by
$\Phi_{x_2} \circ \Phi_{x_1}^{-1} : Lip^{x_1}(X, Y) \to Lip^{x_2}(X, Y)$, then `f x = 0` for
every `x : X` with `‖x - x₁‖ ≠ ‖x - x₂‖`, and in particular `f x₁ = 0 ∧ f x₂ = 0`. -/
theorem eq_zero_of_lipAtPointIso_eq_self {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {x₁ x₂ : X} (hx₁₂ : x₁ ≠ x₂) {f : X → Y}
    (hf₁ : IsLipschitzAt x₁ f) (hf₂ : IsLipschitzAt x₂ f)
    (h : lipAtPointIso x₁ x₂ ⟨f, hf₁⟩ = ⟨f, hf₂⟩) :
    (∀ x : X, ‖x - x₁‖ ≠ ‖x - x₂‖ → f x = 0) ∧ f x₁ = 0 ∧ f x₂ = 0 := by
  classical
  have heval : ∀ x : X,
      ‖x - x₂‖ • (if x = x₁ then f x₁ else ‖x - x₁‖⁻¹ • (f x - f x₁)) +
        ‖x₂ - x₁‖⁻¹ • (f x₂ - f x₁) = f x := by
    intro x
    have hx := DFunLike.congr_fun h x
    simpa only [lipAtPointIso_apply_at, LipAtPointMap.mk_apply, dist_eq_norm,
      ite_eq_right_iff.mpr fun heq ↦ (hx₁₂.symm heq).elim] using hx
  set d : ℝ := ‖x₁ - x₂‖
  have hd_pos : 0 < d := norm_sub_pos_iff.mpr hx₁₂
  have hd_ne : d ≠ 0 := hd_pos.ne'
  have hd_symm : ‖x₂ - x₁‖ = d := norm_sub_rev x₂ x₁
  have h_inv_eq : d⁻¹ • (f x₂ - f x₁) = f x₂ := by
    have h2 := heval x₂
    simpa only [ite_eq_right_iff.mpr fun heq ↦ (hx₁₂.symm heq).elim, sub_self, norm_zero,
      zero_smul, zero_add, hd_symm] using h2
  have h_at_x₂ : d • f x₂ = f x₂ - f x₁ := by
    calc d • f x₂
      _ = d • (d⁻¹ • (f x₂ - f x₁)) := by rw [h_inv_eq]
      _ = (d * d⁻¹) • (f x₂ - f x₁) := smul_smul d d⁻¹ _
      _ = f x₂ - f x₁ := by rw [mul_inv_cancel₀ hd_ne, one_smul]
  have h_at_x₁ : d • f x₁ = f x₁ - f x₂ := by
    have h1 := heval x₁
    rw [ite_eq_left_iff.mpr fun hne ↦ (hne rfl).elim, hd_symm, h_inv_eq] at h1
    exact eq_sub_of_add_eq h1
  have hsum : f x₁ + f x₂ = 0 := by
    have h0 : d • (f x₁ + f x₂) = 0 := by
      rw [smul_add, h_at_x₁, h_at_x₂]
      abel
    exact (smul_eq_zero.mp h0).resolve_left hd_ne
  have hfx₂_neg : f x₂ = -f x₁ := eq_neg_of_add_eq_zero_right hsum
  have h_id : ∀ x : X, (‖x - x₂‖ - ‖x - x₁‖) • f x = (‖x - x₂‖ + ‖x - x₁‖) • f x₁ := by
    intro x
    by_cases hx : x = x₁
    · subst hx; simp
    · have hnx₁ : ‖x - x₁‖ ≠ 0 := (norm_sub_pos_iff.mpr hx).ne'
      have hx_eq := heval x
      rw [ite_eq_right_iff.mpr fun heq ↦ (hx heq).elim, hd_symm, h_inv_eq, hfx₂_neg,
        ← sub_eq_add_neg] at hx_eq
      have hx_add : f x + f x₁ = ‖x - x₂‖ • ‖x - x₁‖⁻¹ • (f x - f x₁) :=
        (sub_eq_iff_eq_add.mp hx_eq).symm
      have hmul : ‖x - x₁‖ • (f x + f x₁) = ‖x - x₂‖ • (f x - f x₁) := by
        calc ‖x - x₁‖ • (f x + f x₁)
          _ = ‖x - x₁‖ • (‖x - x₂‖ • ‖x - x₁‖⁻¹ • (f x - f x₁)) := by rw [hx_add]
          _ = (‖x - x₁‖ * ‖x - x₂‖) • ‖x - x₁‖⁻¹ • (f x - f x₁) := smul_smul _ _ _
          _ = (‖x - x₂‖ * ‖x - x₁‖) • ‖x - x₁‖⁻¹ • (f x - f x₁) := by rw [mul_comm]
          _ = ‖x - x₂‖ • ((‖x - x₁‖ * ‖x - x₁‖⁻¹) • (f x - f x₁)) := by
            rw [smul_smul, mul_assoc, ← smul_smul]
          _ = ‖x - x₂‖ • (f x - f x₁) := by rw [mul_inv_cancel₀ hnx₁, one_smul]
      rw [smul_add, smul_sub] at hmul
      rw [sub_smul, add_smul]
      exact sub_eq_iff_eq_add.mpr (by
        calc ‖x - x₂‖ • f x
          _ = ‖x - x₂‖ • f x - ‖x - x₂‖ • f x₁ + ‖x - x₂‖ • f x₁ := (sub_add_cancel _ _).symm
          _ = ‖x - x₁‖ • f x + ‖x - x₁‖ • f x₁ + ‖x - x₂‖ • f x₁ := by rw [← hmul]
          _ = ‖x - x₂‖ • f x₁ + ‖x - x₁‖ • f x₁ + ‖x - x₁‖ • f x := by abel)
  let x₀ : X := (1 / 2 : ℝ) • (x₁ + x₂)
  have hx₀₁ : ‖x₀ - x₁‖ = (1 / 2) * d := by
    have hdiff : x₀ - x₁ = (1 / 2 : ℝ) • (x₂ - x₁) := by simp only [x₀]; module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), hd_symm]
  have hx₀₂ : ‖x₀ - x₂‖ = (1 / 2) * d := by
    have hdiff : x₀ - x₂ = (1 / 2 : ℝ) • (x₁ - x₂) := by simp only [x₀]; module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  have hmid := h_id x₀
  rw [hx₀₂, hx₀₁, sub_self, zero_smul] at hmid
  have hhalf : (1 / 2 : ℝ) * d + (1 / 2) * d = d := by ring
  rw [hhalf] at hmid
  have hfx₁ : f x₁ = 0 := (smul_eq_zero.mp hmid.symm).resolve_left hd_ne
  have hfx₂ : f x₂ = 0 := by rw [hfx₂_neg, hfx₁, neg_zero]
  refine ⟨fun x hx ↦ ?_, hfx₁, hfx₂⟩
  have hxx := h_id x
  rw [hfx₁, smul_zero] at hxx
  exact (smul_eq_zero.mp hxx).resolve_left (sub_ne_zero.mpr hx.symm)

/-- Function-equality form of Proposition 2.6. -/
theorem eq_zero_of_coe_lipAtPointIso_eq_self {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {x₁ x₂ : X} (hx₁₂ : x₁ ≠ x₂) {f : X → Y} (hf₁ : IsLipschitzAt x₁ f)
    (h : (lipAtPointIso x₁ x₂ ⟨f, hf₁⟩ : X → Y) = f) :
    (∀ x : X, ‖x - x₁‖ ≠ ‖x - x₂‖ → f x = 0) ∧ f x₁ = 0 ∧ f x₂ = 0 := by
  have hf₂ : IsLipschitzAt x₂ f := by
    rw [← h]; exact (lipAtPointIso x₁ x₂ ⟨f, hf₁⟩).isLipschitzAt
  exact eq_zero_of_lipAtPointIso_eq_self hx₁₂ hf₁ hf₂ (LipAtPointMap.ext (congr_fun h))

end Remark2_5AndProposition2_6

section Section3Bridge

/-- The closed subspace $Lip_x^x(M, Y) := \{ f \in Lip^x(M, Y) : f(x) = 0 \}$ of mappings
Lipschitz at `x` that vanish at `x`. -/
def lipAtPointZeroSubmodule (M : Type u) [MetricSpace M] (x : M)
    (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    Submodule ℝ (LipAtPointMap M x Y) where
  carrier := { f : LipAtPointMap M x Y | f x = 0 }
  zero_mem' := LipAtPointMap.zero_apply x
  add_mem' {f g} hf hg := by
    change (f + g) x = 0
    rw [LipAtPointMap.add_apply, hf, hg, add_zero]
  smul_mem' c {f} hf := by
    change (c • f) x = 0
    rw [LipAtPointMap.smul_apply, hf, smul_zero]

/-- The subspace $Lip_x^x(M, Y) = \{ f \in Lip^x(M, Y) : f(x) = 0 \}$ with the induced normed
vector space structure. -/
abbrev LipAtPointZeroMap (M : Type u) [MetricSpace M] (x : M)
    (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Type (max u v) :=
  lipAtPointZeroSubmodule M x Y

variable {M : Type u} [MetricSpace M] {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- On `LipAtPointZeroMap M x Y`, the norm agrees with `pointLipSeminorm`. -/
theorem norm_lipAtPointZeroMap_eq (x : M) (f : LipAtPointZeroMap M x Y) :
    ‖f‖ = pointLipSeminorm f.1 := by
  change ‖f.1‖ = pointLipSeminorm f.1
  have h0 : f.1 x = 0 := f.2
  rw [LipAtPointMap.norm_def, h0, norm_zero, max_eq_left (pointLipSeminorm_nonneg f.1)]

/-- Section 3 bridge: linear isometric equivalence
$Lip_x^x(M, Y) \simeq_{\mathrm{li}} E(M, Y)$ with basepoints `x` and `0`. -/
noncomputable def lipAtPointZeroIsoExtBounded (x : M) :
    LipAtPointZeroMap M x Y ≃ₗᵢ[ℝ] ExtBoundedMap M x Y (0 : Y) where
  toFun f := ⟨f.1, by
    have h0 : f.1 x = 0 := f.2
    have hlip : IsExtBounded x (f.1 x) f.1 := isLipschitzAt_iff_isExtBounded.mp f.1.isLipschitzAt
    exact h0 ▸ hlip⟩
  invFun g := ⟨⟨g, isLipschitzAt_iff_isExtBounded.mpr
    (g.map_basepoint.symm ▸ g.isExtBounded)⟩, g.map_basepoint⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    rw [norm_lipAtPointZeroMap_eq, pointLipSeminorm_def, ExtBoundedMap.norm_def,
      ExtBoundedMap.dist_def]
    congr 1; ext k
    have h0 : f.1 x = 0 := f.2
    simp only [mem_ofPred_eq, h0, sub_zero, ExtBoundedMap.zero_apply, dist_zero_right]
    rfl

@[simp] theorem lipAtPointZeroIsoExtBounded_apply (x : M)
    (f : LipAtPointZeroMap M x Y) (x' : M) :
    lipAtPointZeroIsoExtBounded x f x' = f.1 x' := rfl

@[simp] theorem lipAtPointZeroIsoExtBounded_symm_apply (x : M)
    (g : ExtBoundedMap M x Y (0 : Y)) (x' : M) :
    (((lipAtPointZeroIsoExtBounded x).symm g).1 : M → Y) x' = g x' := rfl

/-- Forward map of $Lip_x^x(M, Y) \simeq_{\mathrm{li}} \ell_\infty(M \setminus \{x\}, Y)$. -/
noncomputable def zeroToBoundedFn (x : M) (f : LipAtPointZeroMap M x Y) :
    Discrete { x' : M // x' ≠ x } →ᵇ Y :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun a : Discrete { x' : M // x' ≠ x } ↦ (dist a.ofTopology.1 x)⁻¹ • f.1 a.ofTopology.1)
    ‖f‖
    (fun a ↦ by
      have hpos : 0 < dist a.ofTopology.1 x := dist_pos.mpr a.ofTopology.2
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr dist_nonneg),
        norm_lipAtPointZeroMap_eq]
      have h0 : f.1 x = 0 := f.2
      have hsub : ‖f.1 a.ofTopology.1‖ ≤ pointLipSeminorm f.1 * dist a.ofTopology.1 x := by
        simpa only [h0, sub_zero] using norm_sub_apply_le f.1 a.ofTopology.1
      calc (dist a.ofTopology.1 x)⁻¹ * ‖f.1 a.ofTopology.1‖
        _ ≤ (dist a.ofTopology.1 x)⁻¹ * (pointLipSeminorm f.1 * dist a.ofTopology.1 x) :=
          mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr dist_nonneg)
        _ = pointLipSeminorm f.1 := by field_simp [hpos.ne'])

/-- Inverse map of $Lip_x^x(M, Y) \simeq_{\mathrm{li}} \ell_\infty(M \setminus \{x\}, Y)$. -/
noncomputable def boundedToZeroFn (x : M)
    (h : Discrete { x' : M // x' ≠ x } →ᵇ Y) : LipAtPointZeroMap M x Y :=
  ⟨⟨fun x' ↦ @dite _ (x' = x) (Classical.propDecidable _)
      (fun _ ↦ 0) (fun hx ↦ dist x' x • h (WithTopology.toTopology ⊥ ⟨x', hx⟩)), by
    classical
    refine isLipschitzAt_iff_exists_pos.mpr ⟨‖h‖ + 1, by positivity, fun x' ↦ ?_⟩
    rw [dite_eq_left_iff.mpr fun hne ↦ (hne rfl).elim]
    split_ifs with hx
    · simp [hx]
    · rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg dist_nonneg,
        mul_comm (dist x' x)]
      exact (mul_le_mul_of_nonneg_right (h.norm_coe_le_norm _) dist_nonneg).trans
        (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)⟩, by
    classical
    exact dite_eq_left_iff.mpr fun hne ↦ (hne rfl).elim⟩

/-- Section 3 bridge (`merge.tex`, line 256): linear isometric equivalence
$(Lip_x^x(M, Y), \|\cdot\|_x) \simeq_{\mathrm{li}} \ell_\infty(M \setminus \{x\}, Y)$. -/
noncomputable def lipAtPointZeroIsoBoundedSubtype (x : M) :
    LipAtPointZeroMap M x Y ≃ₗᵢ[ℝ] (Discrete { x' : M // x' ≠ x } →ᵇ Y) where
  toFun := zeroToBoundedFn x
  invFun := boundedToZeroFn x
  left_inv f := by
    classical
    ext x'
    simp only [boundedToZeroFn, zeroToBoundedFn, LipAtPointMap.mk_apply,
      BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
    split_ifs with hx
    · have hf0 : f.1 x = 0 := f.2
      rw [hx, hf0]
    · have hne : dist x' x ≠ 0 := (dist_pos.mpr hx).ne'
      change (dist x' x) • ((dist x' x)⁻¹ • f.1 x') = f.1 x'
      rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
  right_inv h := by
    classical
    ext a
    simp only [zeroToBoundedFn, boundedToZeroFn, LipAtPointMap.mk_apply,
      BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
    split_ifs with heq
    · exact (a.ofTopology.2 heq).elim
    · have hne : dist a.ofTopology.1 x ≠ 0 := (dist_pos.mpr a.ofTopology.2).ne'
      rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
  map_add' f g := by
    ext a
    simp [zeroToBoundedFn, smul_add]
  map_smul' c f := by
    ext a
    simp [zeroToBoundedFn, smul_comm c]
  norm_map' f := by
    classical
    refine le_antisymm ?_ ?_
    · refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun a ↦ ?_
      have hpos : 0 < dist a.ofTopology.1 x := dist_pos.mpr a.ofTopology.2
      change ‖zeroToBoundedFn x f a‖ ≤ ‖f‖
      rw [norm_lipAtPointZeroMap_eq]
      simp only [zeroToBoundedFn, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr dist_nonneg)]
      have h0 : f.1 x = 0 := f.2
      have hsub : ‖f.1 a.ofTopology.1‖ ≤ pointLipSeminorm f.1 * dist a.ofTopology.1 x := by
        simpa only [h0, sub_zero] using norm_sub_apply_le f.1 a.ofTopology.1
      calc (dist a.ofTopology.1 x)⁻¹ * ‖f.1 a.ofTopology.1‖
        _ ≤ (dist a.ofTopology.1 x)⁻¹ * (pointLipSeminorm f.1 * dist a.ofTopology.1 x) :=
          mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr dist_nonneg)
        _ = pointLipSeminorm f.1 := by field_simp [hpos.ne']
    · rw [norm_lipAtPointZeroMap_eq]
      refine (pointLipSeminorm_le_iff (norm_nonneg _)).mpr fun x' ↦ ?_
      have h0 : f.1 x = 0 := f.2
      rw [h0, sub_zero]
      by_cases hx : x' = x
      · rw [hx, h0, norm_zero, dist_self, mul_zero]
      · have hne : dist x' x ≠ 0 := (dist_pos.mpr hx).ne'
        have hcoe := (zeroToBoundedFn x f).norm_coe_le_norm (WithTopology.toTopology ⊥ ⟨x', hx⟩)
        simp only [zeroToBoundedFn, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete,
          norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr dist_nonneg)] at hcoe
        change (dist x' x)⁻¹ * ‖f.1 x'‖ ≤ ‖zeroToBoundedFn x f‖ at hcoe
        calc ‖f.1 x'‖
          _ = ((dist x' x)⁻¹ * ‖f.1 x'‖) * dist x' x := by field_simp [hne]
          _ ≤ ‖zeroToBoundedFn x f‖ * dist x' x :=
            mul_le_mul_of_nonneg_right hcoe dist_nonneg

@[simp] theorem lipAtPointZeroIsoBoundedSubtype_apply (x : M)
    (f : LipAtPointZeroMap M x Y) (a : Discrete { x' : M // x' ≠ x }) :
    lipAtPointZeroIsoBoundedSubtype x f a = (dist a.ofTopology.1 x)⁻¹ • f.1 a.ofTopology.1 := rfl

end Section3Bridge

end Papers.arxiv_2410_10677
