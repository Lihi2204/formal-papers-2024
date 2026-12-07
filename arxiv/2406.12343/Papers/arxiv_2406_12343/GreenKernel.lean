module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gobinda Rakshit, Shashank K. Shukla, Akshay
   S. Rane, "A note on improvement by iteration for the approximate solutions of second kind
   Fredholm integral equations with Green's kernels", arXiv:2406.12343v2,
   https://arxiv.org/abs/2406.12343, DOI: https://doi.org/10.1007/s41478-025-00882-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Green's Function Kernels and Smoothness Norms on `[0, 1]`

This module formalizes the foundational spaces, smoothness norms, and Green's function kernel
machinery for second-kind Fredholm integral equations on $C([0, 1], \mathbb{R})$:

1. **Continuous-to-$L^\infty$ isometric embeddings on compact intervals**: the canonical
   interval embedding `Papers.arxiv_2406_12343.continuousIccToLp` on $[a, b]$ ($a < b$) and
   its $[0, 1]$ specialization `Papers.arxiv_2406_12343.continuousToLpInftyIcc` into
   $L^\infty([0, 1])$ via `Set.IccExtend`.
2. **Smoothness norms $\lVert x \rVert_{m, \infty}$ on `[0, 1]`**: iterated-derivative supremum
   semi-norms `Papers.arxiv_2406_12343.derivSupNormIcc` and $C^m([0, 1])$ norms
   `Papers.arxiv_2406_12343.cNormIcc`, with nonnegativity, monotonicity, and pointwise derivative
   bounds.
3. **Green's function type kernels**: closed triangles `Papers.arxiv_2406_12343.lowerTriangle`
   ($\Omega_1$) and `Papers.arxiv_2406_12343.upperTriangle` ($\Omega_2$), compactness, convexity,
   and `UniqueDiffOn`, the Green kernel predicate `Papers.arxiv_2406_12343.IsGreenKernel`,
   diagonal-compatible gluing `Papers.arxiv_2406_12343.greenGlue` and
   `Papers.arxiv_2406_12343.greenContinuousKernel`, mixed partial derivatives
   `Papers.arxiv_2406_12343.partialDeriv2D` with Schwarz slice differentiability in both
   variables, and kernel derivative constants `Papers.arxiv_2406_12343.greenConstC1` ($C_1$) and
   `Papers.arxiv_2406_12343.greenSubintervalConst` ($M_l$).

## Main declarations

* `Papers.arxiv_2406_12343.unitIntervalMeasure`,
  `Papers.arxiv_2406_12343.continuous_le_of_ae_restrict_Icc`,
  `Papers.arxiv_2406_12343.memLp_top_iccExtend`,
  `Papers.arxiv_2406_12343.continuousIccToLp`,
  `Papers.arxiv_2406_12343.continuousToLpInftyIcc`.
* `Papers.arxiv_2406_12343.derivSupNormIcc`, `Papers.arxiv_2406_12343.cNormIcc`.
* `Papers.arxiv_2406_12343.lowerTriangle`, `Papers.arxiv_2406_12343.upperTriangle`,
  `Papers.arxiv_2406_12343.IsGreenKernel`, `Papers.arxiv_2406_12343.greenGlue`,
  `Papers.arxiv_2406_12343.greenContinuousKernel`, `Papers.arxiv_2406_12343.partialDeriv2D`,
  `Papers.arxiv_2406_12343.greenConstC1`, `Papers.arxiv_2406_12343.greenSubintervalConst`.

## Source correspondence

* `GR-AR-SS_F.tex` (`arXiv:2406.12343v2`), Section 2: Green's function type kernels on
  $\Omega_1, \Omega_2$, mixed partial
  derivatives $D^{(j, k)} \kappa_i$, constants $C_1$ and $M_l$, and $C^m$-supremum norms
  $\lVert x \rVert_{m, \infty}$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal

namespace Papers.arxiv_2406_12343


/-! ### 1. Interval continuous vs $L^\infty$ bridge -/

/-- Lebesgue measure restricted to the closed unit interval `[0, 1]`. -/
abbrev unitIntervalMeasure : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

/-- If a continuous real function satisfies `f t ≤ B` almost everywhere on `[a, b]` (`a < b`),
then `f x ≤ B` holds everywhere on `[a, b]`. -/
theorem continuous_le_of_ae_restrict_Icc {a b B : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : Continuous f) (hae : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), f t ≤ B) :
    ∀ x ∈ Set.Icc a b, f x ≤ B := by
  intro x hx
  by_contra hlt
  push Not at hlt
  obtain ⟨δ, _, hδ⟩ :=
    Metric.continuousAt_iff.mp hf.continuousAt ((f x - B) / 2) (by linarith)
  let u := max a (x - δ / 2)
  let v := min b (x + δ / 2)
  have huv : u < v :=
    max_lt (lt_min hab (by linarith [hx.1])) (lt_min (by linarith [hx.2]) (by linarith))
  have hsub : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hgt : ∀ t ∈ Set.Icc u v, B < f t := fun t ht ↦ by
    have hclose := hδ (Real.dist_eq t x ▸ abs_lt.mpr
      ⟨by linarith [le_max_right a (x - δ / 2), ht.1],
       by linarith [min_le_right b (x + δ / 2), ht.2]⟩)
    rw [Real.dist_eq] at hclose
    linarith [(abs_lt.mp hclose).1]
  have hmem_null : volume ({t : ℝ | t ∈ Set.Icc a b → f t ≤ B}ᶜ) = 0 := by
    rw [← mem_ae_iff]
    exact (ae_restrict_iff' measurableSet_Icc).mp hae
  have hnull : volume (Set.Icc u v) = 0 :=
    measure_mono_null (t := {t : ℝ | t ∈ Set.Icc a b → f t ≤ B}ᶜ)
      (fun t ht h ↦ not_lt_of_ge (h (hsub ht)) (hgt t ht)) hmem_null
  have hpos : 0 < volume (Set.Icc u v) := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)
  exact hpos.ne' hnull

/-- The `Set.IccExtend` extension of a continuous function on `[a, b]` belongs to
`L^∞([a, b])`. -/
theorem memLp_top_iccExtend {a b : ℝ} (hab : a ≤ b) (f : C(Set.Icc a b, ℝ)) :
    MemLp (Set.IccExtend hab f) ⊤ (volume.restrict (Set.Icc a b)) :=
  memLp_top_of_bound (f.continuous.comp continuous_projIcc).aestronglyMeasurable ‖f‖
    (.of_forall fun t ↦ ContinuousMap.norm_coe_le_norm f (Set.projIcc a b hab t))

private theorem iccExtend_add {a b : ℝ} (hab : a ≤ b) (f g : C(Set.Icc a b, ℝ)) :
    Set.IccExtend hab (f + g) = Set.IccExtend hab f + Set.IccExtend hab g := by
  ext t
  simp [Set.IccExtend_apply]

private theorem iccExtend_smul {a b : ℝ} (hab : a ≤ b) (c : ℝ) (f : C(Set.Icc a b, ℝ)) :
    Set.IccExtend hab (c • f) = c • Set.IccExtend hab f := by
  ext t
  simp [Set.IccExtend_apply]

/-- Canonical isometric linear embedding of `C(Set.Icc a b, ℝ)` into
`Lp ℝ ⊤ (volume.restrict (Set.Icc a b))` via `Set.IccExtend` for `a < b`. -/
def continuousIccToLp {a b : ℝ} (hab : a < b) :
    C(Set.Icc a b, ℝ) →ₗᵢ[ℝ] Lp ℝ ⊤ (volume.restrict (Set.Icc a b)) where
  toFun f := (memLp_top_iccExtend hab.le f).toLp (Set.IccExtend hab.le f)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_top_iccExtend hab.le (f + g)).coeFn_toLp,
      (memLp_top_iccExtend hab.le f).coeFn_toLp,
      (memLp_top_iccExtend hab.le g).coeFn_toLp,
      Lp.coeFn_add ((memLp_top_iccExtend hab.le f).toLp _)
        ((memLp_top_iccExtend hab.le g).toLp _)] with t hfg hf hg hadd
    rw [hfg, hadd, Pi.add_apply, hf, hg, iccExtend_add hab.le, Pi.add_apply]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(memLp_top_iccExtend hab.le (c • f)).coeFn_toLp,
      (memLp_top_iccExtend hab.le f).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_top_iccExtend hab.le f).toLp _)] with t hcf hf hsmul
    rw [RingHom.id_apply, hsmul, hcf, Pi.smul_apply, hf, iccExtend_smul hab.le, Pi.smul_apply]
  norm_map' f := by
    let y : Lp ℝ ⊤ (volume.restrict (Set.Icc a b)) :=
      (memLp_top_iccExtend hab.le f).toLp (Set.IccExtend hab.le f)
    refine le_antisymm ?_ ?_
    · refine Lp.norm_top_le_of_ae_bound (norm_nonneg f) ?_
      filter_upwards [(memLp_top_iccExtend hab.le f).coeFn_toLp] with t ht
      change ‖y t‖ ≤ ‖f‖
      rw [ht]
      exact ContinuousMap.norm_coe_le_norm f (Set.projIcc a b hab.le t)
    · refine (ContinuousMap.norm_le f (norm_nonneg y)).mpr fun x ↦ ?_
      have hae : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
          ‖Set.IccExtend hab.le f t‖ ≤ ‖y‖ := by
        filter_upwards [Lp.ae_norm_le_norm_top y,
          (memLp_top_iccExtend hab.le f).coeFn_toLp] with t hle ht
        rwa [← ht]
      have hx := continuous_le_of_ae_restrict_Icc hab
        (continuous_norm.comp (f.continuous.comp continuous_projIcc)) hae x.1 x.2
      simpa [Set.IccExtend_of_mem hab.le f x.2] using hx

/-- Definitional formula for `Papers.arxiv_2406_12343.continuousIccToLp`. -/
theorem continuousIccToLp_def {a b : ℝ} (hab : a < b) (f : C(Set.Icc a b, ℝ)) :
    continuousIccToLp hab f = (memLp_top_iccExtend hab.le f).toLp (Set.IccExtend hab.le f) := rfl

/-- The embedding `continuousIccToLp hab` preserves norms: `‖continuousIccToLp hab f‖ = ‖f‖`. -/
theorem norm_continuousIccToLp {a b : ℝ} (hab : a < b) (f : C(Set.Icc a b, ℝ)) :
    ‖continuousIccToLp hab f‖ = ‖f‖ :=
  (continuousIccToLp hab).norm_map f

/-- Almost-everywhere representative of `continuousIccToLp hab f` on `[a, b]`. -/
theorem coeFn_continuousIccToLp {a b : ℝ} (hab : a < b) (f : C(Set.Icc a b, ℝ)) :
    (continuousIccToLp hab f : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc a b)]
      Set.IccExtend hab.le f :=
  (memLp_top_iccExtend hab.le f).coeFn_toLp

/-- Isometric linear embedding of `C(Set.Icc (0 : ℝ) 1, ℝ)` into
`Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))` via `Set.IccExtend`, specialized from
`continuousIccToLp zero_lt_one`. -/
def continuousToLpInftyIcc :
    C(Set.Icc (0 : ℝ) 1, ℝ) →ₗᵢ[ℝ] Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  continuousIccToLp zero_lt_one

/-- Definitional formula for `Papers.arxiv_2406_12343.continuousToLpInftyIcc`. -/
theorem continuousToLpInftyIcc_def (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    continuousToLpInftyIcc f =
      (memLp_top_iccExtend zero_le_one f).toLp (Set.IccExtend zero_le_one f) := rfl

/-- The embedding `continuousToLpInftyIcc` preserves norms: `‖continuousToLpInftyIcc f‖ = ‖f‖`. -/
theorem norm_continuousToLpInftyIcc (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ‖continuousToLpInftyIcc f‖ = ‖f‖ :=
  continuousToLpInftyIcc.norm_map f

/-- Almost-everywhere representative of `continuousToLpInftyIcc f` on `[0, 1]`. -/
theorem coeFn_continuousToLpInftyIcc (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    (continuousToLpInftyIcc f : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      Set.IccExtend zero_le_one f :=
  (memLp_top_iccExtend zero_le_one f).coeFn_toLp

/-! ### 2. Smoothness norms `‖x‖_{m, ∞}` on `[0, 1]` -/

/-- Supremum semi-norm `sup_{t ∈ [0, 1]} |x^{(i)}(t)|` of the `i`-th derivative within `[0, 1]`. -/
def derivSupNormIcc (i : ℕ) (x : ℝ → ℝ) : ℝ :=
  sSup ((fun t ↦ |iteratedDerivWithin i x (Set.Icc (0 : ℝ) 1) t|) '' Set.Icc (0 : ℝ) 1)

/-- Definitional formula for `Papers.arxiv_2406_12343.derivSupNormIcc`. -/
theorem derivSupNormIcc_def (i : ℕ) (x : ℝ → ℝ) :
    derivSupNormIcc i x =
      sSup ((fun t ↦ |iteratedDerivWithin i x (Set.Icc (0 : ℝ) 1) t|) '' Set.Icc (0 : ℝ) 1) :=
  rfl

/-- Smoothness norm `‖x‖_{m, ∞} = max_{0 ≤ i ≤ m} sup_{t ∈ [0, 1]} |x^{(i)}(t)|` on `[0, 1]`. -/
def cNormIcc (m : ℕ) (x : ℝ → ℝ) : ℝ :=
  (Finset.range (m + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
    (fun i ↦ derivSupNormIcc i x)

/-- Definitional formula for `Papers.arxiv_2406_12343.cNormIcc`. -/
theorem cNormIcc_def (m : ℕ) (x : ℝ → ℝ) :
    cNormIcc m x =
      (Finset.range (m + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
        (fun i ↦ derivSupNormIcc i x) :=
  rfl

/-- `derivSupNormIcc i x` is always nonnegative. -/
theorem derivSupNormIcc_nonneg (i : ℕ) (x : ℝ → ℝ) : 0 ≤ derivSupNormIcc i x :=
  Real.sSup_nonneg <| by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _

/-- Each `i`-th derivative semi-norm for `i ≤ m` is bounded by `cNormIcc m x`. -/
theorem derivSupNormIcc_le_cNormIcc {i m : ℕ} (him : i ≤ m) (x : ℝ → ℝ) :
    derivSupNormIcc i x ≤ cNormIcc m x :=
  Finset.le_sup' (fun j ↦ derivSupNormIcc j x) (Finset.mem_range.mpr (Nat.lt_succ_of_le him))

/-- `cNormIcc m x` is always nonnegative. -/
theorem cNormIcc_nonneg (m : ℕ) (x : ℝ → ℝ) : 0 ≤ cNormIcc m x :=
  (derivSupNormIcc_nonneg 0 x).trans (derivSupNormIcc_le_cNormIcc (Nat.zero_le m) x)

@[simp, grind =]
theorem cNormIcc_zero (x : ℝ → ℝ) : cNormIcc 0 x = derivSupNormIcc 0 x := by
  simp [cNormIcc_def]

/-- Monotonicity of `cNormIcc m x` in the smoothness order `m`. -/
theorem cNormIcc_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (x : ℝ → ℝ) :
    cNormIcc m₁ x ≤ cNormIcc m₂ x :=
  Finset.sup'_mono (fun j ↦ derivSupNormIcc j x)
    (Finset.range_mono (Nat.add_le_add_right h 1))
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m₁)⟩

/-- Upper bound criterion for `derivSupNormIcc i x`. -/
theorem derivSupNormIcc_le_of_forall {i : ℕ} {x : ℝ → ℝ} {C : ℝ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, |iteratedDerivWithin i x (Set.Icc (0 : ℝ) 1) t| ≤ C) :
    derivSupNormIcc i x ≤ C := by
  refine csSup_le ⟨|iteratedDerivWithin i x (Set.Icc (0 : ℝ) 1) 0|, 0, ?_, rfl⟩ ?_
  · exact ⟨le_rfl, zero_le_one⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact h t ht

/-- Upper bound criterion for `cNormIcc m x`. -/
theorem cNormIcc_le_of_forall {m : ℕ} {x : ℝ → ℝ} {C : ℝ}
    (h : ∀ i ≤ m, derivSupNormIcc i x ≤ C) :
    cNormIcc m x ≤ C :=
  Finset.sup'_le _ _ fun i hi ↦ h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

/-- Pointwise bound `|x^{(i)}(t)| ≤ derivSupNormIcc i x` for `x` of class `C^m` on `[0, 1]` with
`i ≤ m` and `t ∈ [0, 1]`. -/
theorem abs_iteratedDerivWithin_le_derivSupNormIcc {i m : ℕ} {x : ℝ → ℝ}
    (hx : ContDiffOn ℝ m x (Set.Icc (0 : ℝ) 1)) (hi : i ≤ m) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |iteratedDerivWithin i x (Set.Icc (0 : ℝ) 1) t| ≤ derivSupNormIcc i x := by
  have hcont : ContinuousOn (fun u ↦ |iteratedDerivWithin i x (Set.Icc (0 : ℝ) 1) u|)
      (Set.Icc (0 : ℝ) 1) :=
    (hx.continuousOn_iteratedDerivWithin (by exact_mod_cast hi)
      (uniqueDiffOn_Icc zero_lt_one)).abs
  exact le_csSup (isCompact_Icc.image_of_continuousOn hcont).bddAbove ⟨t, ht, rfl⟩

/-- Pointwise bound `|x^{(i)}(t)| ≤ cNormIcc m x` for `x` of class `C^m` on `[0, 1]` with
`i ≤ m` and `t ∈ [0, 1]`. -/
theorem abs_iteratedDerivWithin_le_cNormIcc {i m : ℕ} {x : ℝ → ℝ}
    (hx : ContDiffOn ℝ m x (Set.Icc (0 : ℝ) 1)) (hi : i ≤ m) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |iteratedDerivWithin i x (Set.Icc (0 : ℝ) 1) t| ≤ cNormIcc m x :=
  (abs_iteratedDerivWithin_le_derivSupNormIcc hx hi ht).trans (derivSupNormIcc_le_cNormIcc hi x)

@[simp, grind =]
theorem derivSupNormIcc_zero_iccExtend (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    derivSupNormIcc 0 (Set.IccExtend zero_le_one f) = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · refine derivSupNormIcc_le_of_forall fun t ht ↦ ?_
    rw [iteratedDerivWithin_zero, Set.IccExtend_of_mem zero_le_one f ht, ← Real.norm_eq_abs]
    exact ContinuousMap.norm_coe_le_norm f ⟨t, ht⟩
  · refine (ContinuousMap.norm_le f (derivSupNormIcc_nonneg 0 _)).mpr fun x ↦ ?_
    have hcont : ContDiffOn ℝ (0 : ℕ) (Set.IccExtend zero_le_one f) (Set.Icc (0 : ℝ) 1) :=
      contDiffOn_zero.mpr f.continuous.Icc_extend'.continuousOn
    have hle := abs_iteratedDerivWithin_le_derivSupNormIcc hcont le_rfl x.2
    rwa [iteratedDerivWithin_zero, Set.IccExtend_of_mem zero_le_one f x.2, ← Real.norm_eq_abs]
      at hle

/-! ### 3. Green's function type kernels -/

/-- The lower triangle `Ω₁ = {(s, t) : 0 ≤ t ≤ s ≤ 1}` in `ℝ × ℝ`. -/
def lowerTriangle : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1}

/-- Definitional formula for `Papers.arxiv_2406_12343.lowerTriangle`. -/
theorem lowerTriangle_def : lowerTriangle = {p | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1} := rfl

@[simp, grind =]
theorem mem_lowerTriangle_iff {p : ℝ × ℝ} :
    p ∈ lowerTriangle ↔ 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1 := Iff.rfl

/-- The upper triangle `Ω₂ = {(s, t) : 0 ≤ s ≤ t ≤ 1}` in `ℝ × ℝ`. -/
def upperTriangle : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1}

/-- Definitional formula for `Papers.arxiv_2406_12343.upperTriangle`. -/
theorem upperTriangle_def : upperTriangle = {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1} := rfl

@[simp, grind =]
theorem mem_upperTriangle_iff {p : ℝ × ℝ} :
    p ∈ upperTriangle ↔ 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1 := Iff.rfl

/-- `lowerTriangle` is contained in `[0, 1] × [0, 1]`. -/
theorem lowerTriangle_subset_icc_prod :
    lowerTriangle ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  rintro ⟨s, t⟩ ⟨ht0, hts, hs1⟩
  exact ⟨⟨ht0.trans hts, hs1⟩, ⟨ht0, hts.trans hs1⟩⟩

/-- `upperTriangle` is contained in `[0, 1] × [0, 1]`. -/
theorem upperTriangle_subset_icc_prod :
    upperTriangle ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  rintro ⟨s, t⟩ ⟨hs0, hst, ht1⟩
  exact ⟨⟨hs0, hst.trans ht1⟩, ⟨hs0.trans hst, ht1⟩⟩

/-- The union of `lowerTriangle` and `upperTriangle` is the unit square `[0, 1] × [0, 1]`. -/
theorem lowerTriangle_union_upperTriangle :
    lowerTriangle ∪ upperTriangle = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  ext ⟨s, t⟩
  simp only [Set.mem_union, mem_lowerTriangle_iff, mem_upperTriangle_iff, Set.mem_prod,
    Set.mem_Icc]
  constructor
  · rintro (⟨ht0, hts, hs1⟩ | ⟨hs0, hst, ht1⟩)
    · exact ⟨⟨ht0.trans hts, hs1⟩, ⟨ht0, hts.trans hs1⟩⟩
    · exact ⟨⟨hs0, hst.trans ht1⟩, ⟨hs0.trans hst, ht1⟩⟩
  · rintro ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩
    rcases le_total t s with hts | hst
    · exact Or.inl ⟨ht0, hts, hs1⟩
    · exact Or.inr ⟨hs0, hst, ht1⟩

/-- `lowerTriangle` is closed in `ℝ × ℝ`. -/
theorem isClosed_lowerTriangle : IsClosed lowerTriangle :=
  (isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_snd continuous_fst).inter
      (isClosed_le continuous_fst continuous_const))

/-- `upperTriangle` is closed in `ℝ × ℝ`. -/
theorem isClosed_upperTriangle : IsClosed upperTriangle :=
  (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_snd).inter
      (isClosed_le continuous_snd continuous_const))

/-- `lowerTriangle` is compact. -/
theorem isCompact_lowerTriangle : IsCompact lowerTriangle :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_lowerTriangle
    lowerTriangle_subset_icc_prod

/-- `upperTriangle` is compact. -/
theorem isCompact_upperTriangle : IsCompact upperTriangle :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_upperTriangle
    upperTriangle_subset_icc_prod

/-- `lowerTriangle` is convex over `ℝ`. -/
theorem convex_lowerTriangle : Convex ℝ lowerTriangle := by
  rintro ⟨s₁, t₁⟩ ⟨ht₁0, ht₁s₁, hs₁1⟩ ⟨s₂, t₂⟩ ⟨ht₂0, ht₂s₂, hs₂1⟩ a b ha hb hab
  change 0 ≤ a * t₁ + b * t₂ ∧ a * t₁ + b * t₂ ≤ a * s₁ + b * s₂ ∧ a * s₁ + b * s₂ ≤ 1
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- `upperTriangle` is convex over `ℝ`. -/
theorem convex_upperTriangle : Convex ℝ upperTriangle := by
  rintro ⟨s₁, t₁⟩ ⟨hs₁0, hs₁t₁, ht₁1⟩ ⟨s₂, t₂⟩ ⟨hs₂0, hs₂t₂, ht₂1⟩ a b ha hb hab
  change 0 ≤ a * s₁ + b * s₂ ∧ a * s₁ + b * s₂ ≤ a * t₁ + b * t₂ ∧ a * t₁ + b * t₂ ≤ 1
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

private theorem interior_lowerTriangle_nonempty : (interior lowerTriangle).Nonempty := by
  refine ⟨(2 / 3, 1 / 3), mem_interior_iff_mem_nhds.mpr <|
    Filter.mem_of_superset (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 6)) ?_⟩
  rintro ⟨s, t⟩ hp
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt] at hp
  rcases hp with ⟨⟨hs1, hs2⟩, ⟨ht1, ht2⟩⟩
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem interior_upperTriangle_nonempty : (interior upperTriangle).Nonempty := by
  refine ⟨(1 / 3, 2 / 3), mem_interior_iff_mem_nhds.mpr <|
    Filter.mem_of_superset (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 6)) ?_⟩
  rintro ⟨s, t⟩ hp
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt] at hp
  rcases hp with ⟨⟨hs1, hs2⟩, ⟨ht1, ht2⟩⟩
  exact ⟨by linarith, by linarith, by linarith⟩

/-- `lowerTriangle` is nonempty. -/
theorem lowerTriangle_nonempty : lowerTriangle.Nonempty :=
  interior_lowerTriangle_nonempty.mono interior_subset

/-- `upperTriangle` is nonempty. -/
theorem upperTriangle_nonempty : upperTriangle.Nonempty :=
  interior_upperTriangle_nonempty.mono interior_subset

/-- `lowerTriangle` has unique derivatives (`UniqueDiffOn ℝ`). -/
theorem uniqueDiffOn_lowerTriangle : UniqueDiffOn ℝ lowerTriangle :=
  uniqueDiffOn_convex convex_lowerTriangle interior_lowerTriangle_nonempty

/-- `upperTriangle` has unique derivatives (`UniqueDiffOn ℝ`). -/
theorem uniqueDiffOn_upperTriangle : UniqueDiffOn ℝ upperTriangle :=
  uniqueDiffOn_convex convex_upperTriangle interior_upperTriangle_nonempty

private theorem lowerTriangle_subset_closure_interior :
    lowerTriangle ⊆ closure (interior lowerTriangle) := by
  rw [convex_lowerTriangle.closure_interior_eq_closure_of_nonempty_interior
    interior_lowerTriangle_nonempty]
  exact subset_closure

private theorem upperTriangle_subset_closure_interior :
    upperTriangle ⊆ closure (interior upperTriangle) := by
  rw [convex_upperTriangle.closure_interior_eq_closure_of_nonempty_interior
    interior_upperTriangle_nonempty]
  exact subset_closure

/-- Predicate stating that `(κ₁, κ₂)` forms a Green's function type kernel of smoothness order `α`:
`κ₁ ∈ C^α(Ω₁)`, `κ₂ ∈ C^α(Ω₂)`, and `κ₁(s, s) = κ₂(s, s)` for all `s ∈ [0, 1]`. -/
def IsGreenKernel (α : ℕ) (κ₁ κ₂ : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ α κ₁ lowerTriangle ∧
    ContDiffOn ℝ α κ₂ upperTriangle ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, κ₁ (s, s) = κ₂ (s, s)

/-- Definitional formula for `Papers.arxiv_2406_12343.IsGreenKernel`. -/
theorem isGreenKernel_def (α : ℕ) (κ₁ κ₂ : ℝ × ℝ → ℝ) :
    IsGreenKernel α κ₁ κ₂ =
      (ContDiffOn ℝ α κ₁ lowerTriangle ∧
        ContDiffOn ℝ α κ₂ upperTriangle ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, κ₁ (s, s) = κ₂ (s, s)) :=
  rfl

@[simp, grind =]
theorem isGreenKernel_iff {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ} :
    IsGreenKernel α κ₁ κ₂ ↔
      ContDiffOn ℝ α κ₁ lowerTriangle ∧
        ContDiffOn ℝ α κ₂ upperTriangle ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, κ₁ (s, s) = κ₂ (s, s) :=
  Iff.rfl

/-- Smoothness monotonicity for `IsGreenKernel`: if `α ≤ β` and `(κ₁, κ₂)` is a `C^β` Green kernel,
then `(κ₁, κ₂)` is also a `C^α` Green kernel. -/
theorem IsGreenKernel.mono {α β : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel β κ₁ κ₂) (h : α ≤ β) :
    IsGreenKernel α κ₁ κ₂ :=
  ⟨hκ.1.of_le (by exact_mod_cast h), hκ.2.1.of_le (by exact_mod_cast h), hκ.2.2⟩

/-- Alias reducing any `IsGreenKernel α κ₁ κ₂` to `IsGreenKernel 0 κ₁ κ₂`. -/
theorem IsGreenKernel.of_ge {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreenKernel α κ₁ κ₂) :
    IsGreenKernel 0 κ₁ κ₂ :=
  hκ.mono (Nat.zero_le α)

/-- Piecewise glued Green kernel `κ(s, t) = κ₁(s, t)` for `t ≤ s` and `κ₂(s, t)` for `s < t`. -/
def greenGlue (κ₁ κ₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.2 ≤ p.1 then κ₁ p else κ₂ p

/-- Definitional formula for `Papers.arxiv_2406_12343.greenGlue`. -/
theorem greenGlue_def (κ₁ κ₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    greenGlue κ₁ κ₂ p = if p.2 ≤ p.1 then κ₁ p else κ₂ p := rfl

@[simp, grind =]
theorem greenGlue_of_snd_le_fst {κ₁ κ₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : p.2 ≤ p.1) :
    greenGlue κ₁ κ₂ p = κ₁ p :=
  ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

@[simp, grind =]
theorem greenGlue_of_fst_lt_snd {κ₁ κ₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : p.1 < p.2) :
    greenGlue κ₁ κ₂ p = κ₂ p :=
  ite_eq_right_iff.mpr fun hle ↦ absurd h (not_lt.mpr hle)

/-- On `upperTriangle`, diagonal agreement guarantees `greenGlue κ₁ κ₂ p = κ₂ p`. -/
theorem IsGreenKernel.greenGlue_of_mem_upperTriangle {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) {p : ℝ × ℝ} (hp : p ∈ upperTriangle) :
    greenGlue κ₁ κ₂ p = κ₂ p := by
  rcases p with ⟨s, t⟩
  rcases hp with ⟨hs0, hst, ht1⟩
  by_cases hts : t ≤ s
  · have hst_eq : t = s := le_antisymm hts hst
    subst hst_eq
    rw [greenGlue_of_snd_le_fst le_rfl]
    exact hκ.2.2 t ⟨hs0, ht1⟩
  · exact greenGlue_of_fst_lt_snd (lt_of_not_ge hts)

/-- Continuity of `greenGlue κ₁ κ₂` on `[0, 1] × [0, 1]` for any `C^0` Green kernel. -/
theorem IsGreenKernel.continuousOn_greenGlue {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) :
    ContinuousOn (greenGlue κ₁ κ₂) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  rw [← lowerTriangle_union_upperTriangle]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_lowerTriangle isClosed_upperTriangle
  · exact hκ.1.continuousOn.congr fun p hp ↦ greenGlue_of_snd_le_fst hp.2.1
  · exact hκ.2.1.continuousOn.congr fun p hp ↦ hκ.greenGlue_of_mem_upperTriangle hp

/-- Bundled continuous kernel on `Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1` obtained by gluing a
Green kernel `(κ₁, κ₂)`. -/
def greenContinuousKernel (κ₁ κ₂ : ℝ × ℝ → ℝ) (hκ : IsGreenKernel 0 κ₁ κ₂) :
    C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ) where
  toFun p := greenGlue κ₁ κ₂ (p.1.1, p.2.1)
  continuous_toFun :=
    hκ.continuousOn_greenGlue.comp_continuous
      (continuous_subtype_val.fst'.prodMk continuous_subtype_val.snd')
      fun p ↦ ⟨p.1.2, p.2.2⟩

/-- Definitional formula for `Papers.arxiv_2406_12343.greenContinuousKernel`. -/
theorem greenContinuousKernel_def (κ₁ κ₂ : ℝ × ℝ → ℝ) (hκ : IsGreenKernel 0 κ₁ κ₂) :
    (greenContinuousKernel κ₁ κ₂ hκ :
        Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → ℝ) =
      fun p ↦ greenGlue κ₁ κ₂ (p.1.1, p.2.1) :=
  rfl

@[simp, grind =]
theorem greenContinuousKernel_apply (κ₁ κ₂ : ℝ × ℝ → ℝ) (hκ : IsGreenKernel 0 κ₁ κ₂)
    (p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    greenContinuousKernel κ₁ κ₂ hκ p = greenGlue κ₁ κ₂ (p.1.1, p.2.1) :=
  rfl

/-- Mixed partial derivative `D^{(j, k)} g(p) = ∂^{j+k} g / (∂s^j ∂t^k)` within `Ω ⊆ ℝ × ℝ`. -/
def partialDeriv2D (j k : ℕ) (g : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) (p : ℝ × ℝ) : ℝ :=
  iteratedFDerivWithin ℝ (j + k) g Ω p (fun i : Fin (j + k) ↦ if i.val < j then (1, 0) else (0, 1))

/-- Definitional formula for `Papers.arxiv_2406_12343.partialDeriv2D`. -/
theorem partialDeriv2D_def (j k : ℕ) (g : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    partialDeriv2D j k g Ω p =
      iteratedFDerivWithin ℝ (j + k) g Ω p
        (fun i : Fin (j + k) ↦ if i.val < j then (1, 0) else (0, 1)) :=
  rfl

@[simp, grind =]
theorem partialDeriv2D_zero_zero (g : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    partialDeriv2D 0 0 g Ω p = g p := by
  simp [partialDeriv2D_def]

private def dirTuple2D (j k : ℕ) : Fin (j + k) → ℝ × ℝ :=
  fun i ↦ if i.val < j then (1, 0) else (0, 1)

private theorem iteratedFDerivWithin_congr_arity {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (g : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) (p : ℝ × ℝ) (m : Fin n₂ → ℝ × ℝ) :
    iteratedFDerivWithin ℝ n₂ g Ω p m =
      iteratedFDerivWithin ℝ n₁ g Ω p (m ∘ finCongr h) := by
  subst h; rfl

/-- Smoothness of `partialDeriv2D j k g Ω` on `Ω`: if `g` is `C^α` on `Ω` with `UniqueDiffOn ℝ Ω`
and `m + (j + k) ≤ α`, then `partialDeriv2D j k g Ω` is `C^m` on `Ω`. -/
theorem contDiffOn_partialDeriv2D {α m j k : ℕ} {g : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hg : ContDiffOn ℝ α g Ω) (hΩ : UniqueDiffOn ℝ Ω) (hjk : m + (j + k) ≤ α) :
    ContDiffOn ℝ m (partialDeriv2D j k g Ω) Ω := fun p hp ↦ by
  have h1 : ContDiffWithinAt ℝ m (iteratedFDerivWithin ℝ (j + k) g Ω) Ω p :=
    (hg p hp).iteratedFDerivWithin_right hΩ (by exact_mod_cast hjk) hp
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (j + k) ↦ ℝ × ℝ) ℝ
    (dirTuple2D j k)).contDiff.comp_contDiffWithinAt h1

/-- Continuity of `partialDeriv2D j k g Ω` on `Ω` when `g` is `C^α` on `Ω`, `UniqueDiffOn ℝ Ω`,
and `j + k ≤ α`. -/
theorem continuousOn_partialDeriv2D {α j k : ℕ} {g : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hg : ContDiffOn ℝ α g Ω) (hΩ : UniqueDiffOn ℝ Ω) (hjk : j + k ≤ α) :
    ContinuousOn (partialDeriv2D j k g Ω) Ω :=
  contDiffOn_zero.mp (contDiffOn_partialDeriv2D hg hΩ (by omega))

private theorem hasFDerivWithinAt_partialDeriv2D_raw {α j k : ℕ} {g : ℝ × ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} (hg : ContDiffOn ℝ α g Ω) (hΩ : UniqueDiffOn ℝ Ω)
    (hjk : j + k + 1 ≤ α) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    HasFDerivWithinAt (partialDeriv2D j k g Ω)
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (j + k) ↦ ℝ × ℝ) ℝ (dirTuple2D j k)).comp
        (fderivWithin ℝ (iteratedFDerivWithin ℝ (j + k) g Ω) Ω p)) Ω p := by
  have hd : DifferentiableWithinAt ℝ (iteratedFDerivWithin ℝ (j + k) g Ω) Ω p :=
    ((hg p hp).iteratedFDerivWithin_right (m := 1) hΩ
      (by exact_mod_cast (by omega : 1 + (j + k) ≤ α)) hp).differentiableWithinAt one_ne_zero
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (j + k) ↦ ℝ × ℝ) ℝ
    (dirTuple2D j k)).hasFDerivAt.comp_hasFDerivWithinAt p hd.hasFDerivWithinAt

private theorem fderivWithin_partialDeriv2D_fst {α j k : ℕ} {g : ℝ × ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} (hg : ContDiffOn ℝ α g Ω) (hΩ : UniqueDiffOn ℝ Ω)
    (hjk : j + k + 1 ≤ α) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    fderivWithin ℝ (partialDeriv2D j k g Ω) Ω p (1, 0) =
      partialDeriv2D (j + 1) k g Ω p := by
  rw [(hasFDerivWithinAt_partialDeriv2D_raw hg hΩ hjk hp).fderivWithin (hΩ p hp)]
  simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply]
  have har : j + k + 1 = (j + 1) + k := by omega
  rw [partialDeriv2D_def, iteratedFDerivWithin_congr_arity har]
  let m' : Fin (j + k + 1) → ℝ × ℝ :=
    (fun i : Fin ((j + 1) + k) ↦ if i.val < j + 1 then (1, 0) else (0, 1)) ∘ finCongr har
  change fderivWithin ℝ (iteratedFDerivWithin ℝ (j + k) g Ω) Ω p (1, 0) (dirTuple2D j k) =
    iteratedFDerivWithin ℝ (j + k + 1) g Ω p m'
  rw [iteratedFDerivWithin_succ_apply_left]
  have hm0 : m' 0 = (1, 0) := by
    simp [m']
  have hmtail : Fin.tail m' = dirTuple2D j k := by
    ext i <;> simp [Fin.tail, m', dirTuple2D]
  rw [hm0, hmtail]

private theorem fderivWithin_partialDeriv2D_snd {α j k : ℕ} {g : ℝ × ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} (hg : ContDiffOn ℝ α g Ω) (hΩ : UniqueDiffOn ℝ Ω)
    (hcl : Ω ⊆ closure (interior Ω)) (hjk : j + k + 1 ≤ α) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    fderivWithin ℝ (partialDeriv2D j k g Ω) Ω p (0, 1) =
      partialDeriv2D j (k + 1) g Ω p := by
  induction j generalizing p α with
  | zero =>
    rw [(hasFDerivWithinAt_partialDeriv2D_raw hg hΩ hjk hp).fderivWithin (hΩ p hp)]
    simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply]
    have har : 0 + k + 1 = 0 + (k + 1) := by omega
    rw [partialDeriv2D_def, iteratedFDerivWithin_congr_arity har]
    let m' : Fin (0 + k + 1) → ℝ × ℝ :=
      (fun i : Fin (0 + (k + 1)) ↦ if i.val < 0 then (1, 0) else (0, 1)) ∘ finCongr har
    change fderivWithin ℝ (iteratedFDerivWithin ℝ (0 + k) g Ω) Ω p (0, 1) (dirTuple2D 0 k) =
      iteratedFDerivWithin ℝ (0 + k + 1) g Ω p m'
    rw [iteratedFDerivWithin_succ_apply_left]
    have hm0 : m' 0 = (0, 1) := by simp [m']
    have hmtail : Fin.tail m' = dirTuple2D 0 k := by
      ext i <;> simp [Fin.tail, m', dirTuple2D]
    rw [hm0, hmtail]
  | succ j ih =>
    have hF : ContDiffOn ℝ 2 (iteratedFDerivWithin ℝ (j + k) g Ω) Ω := fun q hq ↦
      (hg q hq).iteratedFDerivWithin_right hΩ
        (by exact_mod_cast (by omega : 2 + (j + k) ≤ α)) hq
    have hsymm : IsSymmSndFDerivWithinAt ℝ (iteratedFDerivWithin ℝ (j + k) g Ω) Ω p :=
      (hF p hp).isSymmSndFDerivWithinAt (by simp) hΩ (hcl hp) hp
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (j + k) ↦ ℝ × ℝ) ℝ (dirTuple2D j k)
    have hcongr1 : Set.EqOn (partialDeriv2D (j + 1) k g Ω)
        (fun q ↦ L (fderivWithin ℝ (iteratedFDerivWithin ℝ (j + k) g Ω) Ω q (1, 0))) Ω := by
      intro q hq
      have hq' := fderivWithin_partialDeriv2D_fst hg hΩ (by omega : j + k + 1 ≤ α) hq
      rw [← hq', (hasFDerivWithinAt_partialDeriv2D_raw hg hΩ (by omega) hq).fderivWithin (hΩ q hq)]
      rfl
    have hcongr2 : Set.EqOn (partialDeriv2D j (k + 1) g Ω)
        (fun q ↦ L (fderivWithin ℝ (iteratedFDerivWithin ℝ (j + k) g Ω) Ω q (0, 1))) Ω := by
      intro q hq
      have hq' := ih hg (by omega : j + k + 1 ≤ α) hq
      rw [← hq', (hasFDerivWithinAt_partialDeriv2D_raw hg hΩ (by omega) hq).fderivWithin (hΩ q hq)]
      rfl
    have hd1 : DifferentiableWithinAt ℝ (fderivWithin ℝ (iteratedFDerivWithin ℝ (j + k) g Ω) Ω)
        Ω p :=
      ((hF p hp).fderivWithin_right hΩ (m := 1) (by norm_num) hp).differentiableWithinAt
        one_ne_zero
    let ev10 : (ℝ × ℝ →L[ℝ] ℝ × ℝ [×j + k]→L[ℝ] ℝ) →L[ℝ] ℝ × ℝ [×j + k]→L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ (ℝ × ℝ [×j + k]→L[ℝ] ℝ) (1, 0)
    let ev01 : (ℝ × ℝ →L[ℝ] ℝ × ℝ [×j + k]→L[ℝ] ℝ) →L[ℝ] ℝ × ℝ [×j + k]→L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ (ℝ × ℝ [×j + k]→L[ℝ] ℝ) (0, 1)
    have heval10 : HasFDerivWithinAt
        (fun q ↦ L (fderivWithin ℝ (iteratedFDerivWithin ℝ (j + k) g Ω) Ω q (1, 0)))
        ((L.comp ev10).comp
          (fderivWithin ℝ (fderivWithin ℝ (iteratedFDerivWithin ℝ (j + k) g Ω) Ω) Ω p)) Ω p :=
      HasFDerivAt.comp_hasFDerivWithinAt p (L.comp ev10).hasFDerivAt hd1.hasFDerivWithinAt
    have heval01 : HasFDerivWithinAt
        (fun q ↦ L (fderivWithin ℝ (iteratedFDerivWithin ℝ (j + k) g Ω) Ω q (0, 1)))
        ((L.comp ev01).comp
          (fderivWithin ℝ (fderivWithin ℝ (iteratedFDerivWithin ℝ (j + k) g Ω) Ω) Ω p)) Ω p :=
      HasFDerivAt.comp_hasFDerivWithinAt p (L.comp ev01).hasFDerivAt hd1.hasFDerivWithinAt
    rw [fderivWithin_congr hcongr1 (hcongr1 hp), heval10.fderivWithin (hΩ p hp)]
    have hfst := fderivWithin_partialDeriv2D_fst hg hΩ (by omega : j + (k + 1) + 1 ≤ α) hp
    rw [← hfst, fderivWithin_congr hcongr2 (hcongr2 hp), heval01.fderivWithin (hΩ p hp)]
    simp only [ContinuousLinearMap.comp_apply]
    exact congrArg L (hsymm.eq (0, 1) (1, 0))

/-- Differentiating `u ↦ partialDeriv2D j k κ₁ lowerTriangle (u, t)` along `[t, 1]` yields
`partialDeriv2D (j + 1) k κ₁ lowerTriangle (s, t)`. -/
theorem hasDerivWithinAt_partialDeriv2D_lowerTriangle_fst {α j k : ℕ} {κ₁ : ℝ × ℝ → ℝ}
    (hκ₁ : ContDiffOn ℝ α κ₁ lowerTriangle) (hjk : j + k + 1 ≤ α) {t s : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc t 1) :
    HasDerivWithinAt (fun u ↦ partialDeriv2D j k κ₁ lowerTriangle (u, t))
      (partialDeriv2D (j + 1) k κ₁ lowerTriangle (s, t)) (Set.Icc t 1) s := by
  have hp : (s, t) ∈ lowerTriangle := ⟨ht.1, hs.1, hs.2⟩
  have hf := hasFDerivWithinAt_partialDeriv2D_raw hκ₁ uniqueDiffOn_lowerTriangle hjk hp
  have hg : HasDerivWithinAt (fun u : ℝ ↦ (u, t)) (1, 0) (Set.Icc t 1) s :=
    (hasDerivWithinAt_id s (Set.Icc t 1)).prodMk (hasDerivWithinAt_const s (Set.Icc t 1) t)
  have hmaps : Set.MapsTo (fun u : ℝ ↦ (u, t)) (Set.Icc t 1) lowerTriangle :=
    fun u hu ↦ ⟨ht.1, hu.1, hu.2⟩
  have hcomp := hf.comp_hasDerivWithinAt s hg hmaps
  rwa [(hf.fderivWithin (uniqueDiffOn_lowerTriangle _ hp)).symm,
    fderivWithin_partialDeriv2D_fst hκ₁ uniqueDiffOn_lowerTriangle hjk hp] at hcomp

/-- Differentiating `v ↦ partialDeriv2D j k κ₁ lowerTriangle (s, v)` along `[0, s]` yields
`partialDeriv2D j (k + 1) κ₁ lowerTriangle (s, t)`. -/
theorem hasDerivWithinAt_partialDeriv2D_lowerTriangle_snd {α j k : ℕ} {κ₁ : ℝ × ℝ → ℝ}
    (hκ₁ : ContDiffOn ℝ α κ₁ lowerTriangle) (hjk : j + k + 1 ≤ α) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) s) :
    HasDerivWithinAt (fun v ↦ partialDeriv2D j k κ₁ lowerTriangle (s, v))
      (partialDeriv2D j (k + 1) κ₁ lowerTriangle (s, t)) (Set.Icc (0 : ℝ) s) t := by
  have hp : (s, t) ∈ lowerTriangle := ⟨ht.1, ht.2, hs.2⟩
  have hf := hasFDerivWithinAt_partialDeriv2D_raw hκ₁ uniqueDiffOn_lowerTriangle hjk hp
  have hg : HasDerivWithinAt (fun v : ℝ ↦ (s, v)) (0, 1) (Set.Icc (0 : ℝ) s) t :=
    (hasDerivWithinAt_const t (Set.Icc (0 : ℝ) s) s).prodMk
      (hasDerivWithinAt_id t (Set.Icc (0 : ℝ) s))
  have hmaps : Set.MapsTo (fun v : ℝ ↦ (s, v)) (Set.Icc (0 : ℝ) s) lowerTriangle :=
    fun v hv ↦ ⟨hv.1, hv.2, hs.2⟩
  have hcomp := hf.comp_hasDerivWithinAt t hg hmaps
  rwa [(hf.fderivWithin (uniqueDiffOn_lowerTriangle _ hp)).symm,
    fderivWithin_partialDeriv2D_snd hκ₁ uniqueDiffOn_lowerTriangle
      lowerTriangle_subset_closure_interior hjk hp] at hcomp

/-- Differentiating `u ↦ partialDeriv2D j k κ₂ upperTriangle (u, t)` along `[0, t]` yields
`partialDeriv2D (j + 1) k κ₂ upperTriangle (s, t)`. -/
theorem hasDerivWithinAt_partialDeriv2D_upperTriangle_fst {α j k : ℕ} {κ₂ : ℝ × ℝ → ℝ}
    (hκ₂ : ContDiffOn ℝ α κ₂ upperTriangle) (hjk : j + k + 1 ≤ α) {t s : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) t) :
    HasDerivWithinAt (fun u ↦ partialDeriv2D j k κ₂ upperTriangle (u, t))
      (partialDeriv2D (j + 1) k κ₂ upperTriangle (s, t)) (Set.Icc (0 : ℝ) t) s := by
  have hp : (s, t) ∈ upperTriangle := ⟨hs.1, hs.2, ht.2⟩
  have hf := hasFDerivWithinAt_partialDeriv2D_raw hκ₂ uniqueDiffOn_upperTriangle hjk hp
  have hg : HasDerivWithinAt (fun u : ℝ ↦ (u, t)) (1, 0) (Set.Icc (0 : ℝ) t) s :=
    (hasDerivWithinAt_id s (Set.Icc (0 : ℝ) t)).prodMk
      (hasDerivWithinAt_const s (Set.Icc (0 : ℝ) t) t)
  have hmaps : Set.MapsTo (fun u : ℝ ↦ (u, t)) (Set.Icc (0 : ℝ) t) upperTriangle :=
    fun u hu ↦ ⟨hu.1, hu.2, ht.2⟩
  have hcomp := hf.comp_hasDerivWithinAt s hg hmaps
  rwa [(hf.fderivWithin (uniqueDiffOn_upperTriangle _ hp)).symm,
    fderivWithin_partialDeriv2D_fst hκ₂ uniqueDiffOn_upperTriangle hjk hp] at hcomp

/-- Differentiating `v ↦ partialDeriv2D j k κ₂ upperTriangle (s, v)` along `[s, 1]` yields
`partialDeriv2D j (k + 1) κ₂ upperTriangle (s, t)`. -/
theorem hasDerivWithinAt_partialDeriv2D_upperTriangle_snd {α j k : ℕ} {κ₂ : ℝ × ℝ → ℝ}
    (hκ₂ : ContDiffOn ℝ α κ₂ upperTriangle) (hjk : j + k + 1 ≤ α) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc s 1) :
    HasDerivWithinAt (fun v ↦ partialDeriv2D j k κ₂ upperTriangle (s, v))
      (partialDeriv2D j (k + 1) κ₂ upperTriangle (s, t)) (Set.Icc s 1) t := by
  have hp : (s, t) ∈ upperTriangle := ⟨hs.1, ht.1, ht.2⟩
  have hf := hasFDerivWithinAt_partialDeriv2D_raw hκ₂ uniqueDiffOn_upperTriangle hjk hp
  have hg : HasDerivWithinAt (fun v : ℝ ↦ (s, v)) (0, 1) (Set.Icc s 1) t :=
    (hasDerivWithinAt_const t (Set.Icc s 1) s).prodMk (hasDerivWithinAt_id t (Set.Icc s 1))
  have hmaps : Set.MapsTo (fun v : ℝ ↦ (s, v)) (Set.Icc s 1) upperTriangle :=
    fun v hv ↦ ⟨hs.1, hv.1, hv.2⟩
  have hcomp := hf.comp_hasDerivWithinAt t hg hmaps
  rwa [(hf.fderivWithin (uniqueDiffOn_upperTriangle _ hp)).symm,
    fderivWithin_partialDeriv2D_snd hκ₂ uniqueDiffOn_upperTriangle
      upperTriangle_subset_closure_interior hjk hp] at hcomp

/-- Global kernel constant
`C₁ = max_{j, k ∈ {0, 1, 2}} max(sup_{Ω₁} |D^{(j, k)} κ₁|, sup_{Ω₂} |D^{(j, k)} κ₂|)`. -/
def greenConstC1 (κ₁ κ₂ : ℝ × ℝ → ℝ) : ℝ :=
  (Finset.range 3 ×ˢ Finset.range 3).sup' ⟨(0, 0), by simp⟩ fun jk ↦
    max (sSup ((fun p ↦ |partialDeriv2D jk.1 jk.2 κ₁ lowerTriangle p|) '' lowerTriangle))
      (sSup ((fun p ↦ |partialDeriv2D jk.1 jk.2 κ₂ upperTriangle p|) '' upperTriangle))

/-- Definitional formula for `Papers.arxiv_2406_12343.greenConstC1`. -/
theorem greenConstC1_def (κ₁ κ₂ : ℝ × ℝ → ℝ) :
    greenConstC1 κ₁ κ₂ =
      (Finset.range 3 ×ˢ Finset.range 3).sup' ⟨(0, 0), by simp⟩ fun jk ↦
        max (sSup ((fun p ↦ |partialDeriv2D jk.1 jk.2 κ₁ lowerTriangle p|) '' lowerTriangle))
          (sSup ((fun p ↦ |partialDeriv2D jk.1 jk.2 κ₂ upperTriangle p|) '' upperTriangle)) :=
  rfl

/-- `greenConstC1 κ₁ κ₂` is always nonnegative. -/
theorem greenConstC1_nonneg (κ₁ κ₂ : ℝ × ℝ → ℝ) : 0 ≤ greenConstC1 κ₁ κ₂ := by
  have h0 : 0 ≤ sSup ((fun p ↦ |partialDeriv2D 0 0 κ₁ lowerTriangle p|) '' lowerTriangle) :=
    Real.sSup_nonneg <| by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _
  exact (h0.trans (le_max_left _ _)).trans <|
    Finset.le_sup'
      (fun jk : ℕ × ℕ ↦
        max (sSup ((fun p ↦ |partialDeriv2D jk.1 jk.2 κ₁ lowerTriangle p|) '' lowerTriangle))
          (sSup ((fun p ↦ |partialDeriv2D jk.1 jk.2 κ₂ upperTriangle p|) '' upperTriangle)))
      (by simp : ((0 : ℕ), (0 : ℕ)) ∈ Finset.range 3 ×ˢ Finset.range 3)

/-- Pointwise bound `|D^{(j, k)} κ₁(p)| ≤ greenConstC1 κ₁ κ₂` on `lowerTriangle` when `j ≤ 2`,
`k ≤ 2`, and `j + k ≤ α`. -/
theorem abs_partialDeriv2D_lowerTriangle_le_greenConstC1 {α j k : ℕ} (κ₁ κ₂ : ℝ × ℝ → ℝ)
    (hκ₁ : ContDiffOn ℝ α κ₁ lowerTriangle) (hj : j ≤ 2) (hk : k ≤ 2) (hjk : j + k ≤ α)
    {p : ℝ × ℝ} (hp : p ∈ lowerTriangle) :
    |partialDeriv2D j k κ₁ lowerTriangle p| ≤ greenConstC1 κ₁ κ₂ := by
  have hcont : ContinuousOn (fun q ↦ |partialDeriv2D j k κ₁ lowerTriangle q|) lowerTriangle :=
    (continuousOn_partialDeriv2D hκ₁ uniqueDiffOn_lowerTriangle hjk).abs
  have hle1 : |partialDeriv2D j k κ₁ lowerTriangle p| ≤
      sSup ((fun q ↦ |partialDeriv2D j k κ₁ lowerTriangle q|) '' lowerTriangle) :=
    le_csSup (isCompact_lowerTriangle.image_of_continuousOn hcont).bddAbove ⟨p, hp, rfl⟩
  have hmem : (j, k) ∈ Finset.range 3 ×ˢ Finset.range 3 := by
    simp only [Finset.mem_product, Finset.mem_range]; omega
  exact (hle1.trans (le_max_left _ _)).trans <|
    Finset.le_sup'
      (fun jk : ℕ × ℕ ↦
        max (sSup ((fun q ↦ |partialDeriv2D jk.1 jk.2 κ₁ lowerTriangle q|) '' lowerTriangle))
          (sSup ((fun q ↦ |partialDeriv2D jk.1 jk.2 κ₂ upperTriangle q|) '' upperTriangle)))
      hmem

/-- Pointwise bound `|D^{(j, k)} κ₂(p)| ≤ greenConstC1 κ₁ κ₂` on `upperTriangle` when `j ≤ 2`,
`k ≤ 2`, and `j + k ≤ α`. -/
theorem abs_partialDeriv2D_upperTriangle_le_greenConstC1 {α j k : ℕ} (κ₁ κ₂ : ℝ × ℝ → ℝ)
    (hκ₂ : ContDiffOn ℝ α κ₂ upperTriangle) (hj : j ≤ 2) (hk : k ≤ 2) (hjk : j + k ≤ α)
    {p : ℝ × ℝ} (hp : p ∈ upperTriangle) :
    |partialDeriv2D j k κ₂ upperTriangle p| ≤ greenConstC1 κ₁ κ₂ := by
  have hcont : ContinuousOn (fun q ↦ |partialDeriv2D j k κ₂ upperTriangle q|) upperTriangle :=
    (continuousOn_partialDeriv2D hκ₂ uniqueDiffOn_upperTriangle hjk).abs
  have hle1 : |partialDeriv2D j k κ₂ upperTriangle p| ≤
      sSup ((fun q ↦ |partialDeriv2D j k κ₂ upperTriangle q|) '' upperTriangle) :=
    le_csSup (isCompact_upperTriangle.image_of_continuousOn hcont).bddAbove ⟨p, hp, rfl⟩
  have hmem : (j, k) ∈ Finset.range 3 ×ˢ Finset.range 3 := by
    simp only [Finset.mem_product, Finset.mem_range]; omega
  exact (hle1.trans (le_max_right _ _)).trans <|
    Finset.le_sup'
      (fun jk : ℕ × ℕ ↦
        max (sSup ((fun q ↦ |partialDeriv2D jk.1 jk.2 κ₁ lowerTriangle q|) '' lowerTriangle))
          (sSup ((fun q ↦ |partialDeriv2D jk.1 jk.2 κ₂ upperTriangle q|) '' upperTriangle)))
      hmem

/-- Subinterval diagonal-triangle constant
`M_l = max_{0 ≤ i < n} max(sup_{i/n ≤ t ≤ s ≤ (i+1)/n} |D^{(l,0)} κ₁|,
  sup_{i/n ≤ s ≤ t ≤ (i+1)/n} |D^{(l,0)} κ₂|)` (defaulting to `0` when `n = 0`). -/
def greenSubintervalConst (κ₁ κ₂ : ℝ × ℝ → ℝ) (n l : ℕ) : ℝ :=
  if hn : 1 ≤ n then
    (Finset.range n).sup' ⟨0, Finset.mem_range.mpr hn⟩ fun i ↦
      max
        (sSup ((fun p ↦ |partialDeriv2D l 0 κ₁ lowerTriangle p|) ''
          {p : ℝ × ℝ | (i : ℝ) / n ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ ((i + 1 : ℕ) : ℝ) / n}))
        (sSup ((fun p ↦ |partialDeriv2D l 0 κ₂ upperTriangle p|) ''
          {p : ℝ × ℝ | (i : ℝ) / n ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ ((i + 1 : ℕ) : ℝ) / n}))
  else 0

/-- Definitional formula for `Papers.arxiv_2406_12343.greenSubintervalConst`. -/
theorem greenSubintervalConst_def (κ₁ κ₂ : ℝ × ℝ → ℝ) (n l : ℕ) :
    greenSubintervalConst κ₁ κ₂ n l =
      if hn : 1 ≤ n then
        (Finset.range n).sup' ⟨0, Finset.mem_range.mpr hn⟩ fun i ↦
          max
            (sSup ((fun p ↦ |partialDeriv2D l 0 κ₁ lowerTriangle p|) ''
              {p : ℝ × ℝ | (i : ℝ) / n ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ ((i + 1 : ℕ) : ℝ) / n}))
            (sSup ((fun p ↦ |partialDeriv2D l 0 κ₂ upperTriangle p|) ''
              {p : ℝ × ℝ | (i : ℝ) / n ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ ((i + 1 : ℕ) : ℝ) / n}))
      else 0 :=
  rfl

/-- `greenSubintervalConst κ₁ κ₂ n l` is always nonnegative. -/
theorem greenSubintervalConst_nonneg (κ₁ κ₂ : ℝ × ℝ → ℝ) (n l : ℕ) :
    0 ≤ greenSubintervalConst κ₁ κ₂ n l := by
  rw [greenSubintervalConst_def]
  split_ifs with hn
  · have h0 : 0 ≤ sSup ((fun p ↦ |partialDeriv2D l 0 κ₁ lowerTriangle p|) ''
        {p : ℝ × ℝ | ((0 : ℕ) : ℝ) / n ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ ((0 + 1 : ℕ) : ℝ) / n}) :=
      Real.sSup_nonneg <| by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _
    exact (h0.trans (le_max_left _ _)).trans <|
      Finset.le_sup'
        (fun i : ℕ ↦
          max
            (sSup ((fun p ↦ |partialDeriv2D l 0 κ₁ lowerTriangle p|) ''
              {p : ℝ × ℝ | (i : ℝ) / n ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ ((i + 1 : ℕ) : ℝ) / n}))
            (sSup ((fun p ↦ |partialDeriv2D l 0 κ₂ upperTriangle p|) ''
              {p : ℝ × ℝ | (i : ℝ) / n ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ ((i + 1 : ℕ) : ℝ) / n})))
        (Finset.mem_range.mpr hn)
  · exact le_rfl

/-- Pointwise bound on the `i`-th lower sub-triangle `i/n ≤ t ≤ s ≤ (i+1)/n` in terms of
`greenSubintervalConst κ₁ κ₂ n l`. -/
theorem abs_partialDeriv2D_lowerTriangle_le_greenSubintervalConst {α n l i : ℕ}
    (κ₁ κ₂ : ℝ × ℝ → ℝ) (hκ₁ : ContDiffOn ℝ α κ₁ lowerTriangle) (hl : l ≤ α) (hi : i < n)
    {p : ℝ × ℝ} (hp1 : (i : ℝ) / n ≤ p.2) (hp2 : p.2 ≤ p.1)
    (hp3 : p.1 ≤ ((i + 1 : ℕ) : ℝ) / n) :
    |partialDeriv2D l 0 κ₁ lowerTriangle p| ≤ greenSubintervalConst κ₁ κ₂ n l := by
  have hn : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let T : Set (ℝ × ℝ) :=
    {q : ℝ × ℝ | (i : ℝ) / n ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 ≤ ((i + 1 : ℕ) : ℝ) / n}
  have hT_sub : T ⊆ lowerTriangle := by
    rintro ⟨s, t⟩ ⟨ht, hts, hs⟩
    refine ⟨(div_nonneg (Nat.cast_nonneg i) hn_pos.le).trans ht, hts, hs.trans ?_⟩
    exact (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : i + 1 ≤ n))
  have hT_closed : IsClosed T :=
    (isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_snd continuous_fst).inter
        (isClosed_le continuous_fst continuous_const))
  have hT_compact : IsCompact T :=
    isCompact_lowerTriangle.of_isClosed_subset hT_closed hT_sub
  have hcont : ContinuousOn (fun q ↦ |partialDeriv2D l 0 κ₁ lowerTriangle q|) T :=
    ((continuousOn_partialDeriv2D hκ₁ uniqueDiffOn_lowerTriangle (by omega : l + 0 ≤ α)).mono
      hT_sub).abs
  have hle1 : |partialDeriv2D l 0 κ₁ lowerTriangle p| ≤
      sSup ((fun q ↦ |partialDeriv2D l 0 κ₁ lowerTriangle q|) '' T) :=
    le_csSup (hT_compact.image_of_continuousOn hcont).bddAbove ⟨p, ⟨hp1, hp2, hp3⟩, rfl⟩
  rw [greenSubintervalConst_def]
  split_ifs
  exact (hle1.trans (le_max_left _ _)).trans <|
    Finset.le_sup'
      (fun j : ℕ ↦
        max
          (sSup ((fun q ↦ |partialDeriv2D l 0 κ₁ lowerTriangle q|) ''
            {q : ℝ × ℝ | (j : ℝ) / n ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 ≤ ((j + 1 : ℕ) : ℝ) / n}))
          (sSup ((fun q ↦ |partialDeriv2D l 0 κ₂ upperTriangle q|) ''
            {q : ℝ × ℝ | (j : ℝ) / n ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ ((j + 1 : ℕ) : ℝ) / n})))
      (Finset.mem_range.mpr hi)

/-- Pointwise bound on the `i`-th upper sub-triangle `i/n ≤ s ≤ t ≤ (i+1)/n` in terms of
`greenSubintervalConst κ₁ κ₂ n l`. -/
theorem abs_partialDeriv2D_upperTriangle_le_greenSubintervalConst {α n l i : ℕ}
    (κ₁ κ₂ : ℝ × ℝ → ℝ) (hκ₂ : ContDiffOn ℝ α κ₂ upperTriangle) (hl : l ≤ α) (hi : i < n)
    {p : ℝ × ℝ} (hp1 : (i : ℝ) / n ≤ p.1) (hp2 : p.1 ≤ p.2)
    (hp3 : p.2 ≤ ((i + 1 : ℕ) : ℝ) / n) :
    |partialDeriv2D l 0 κ₂ upperTriangle p| ≤ greenSubintervalConst κ₁ κ₂ n l := by
  have hn : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let T : Set (ℝ × ℝ) :=
    {q : ℝ × ℝ | (i : ℝ) / n ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ ((i + 1 : ℕ) : ℝ) / n}
  have hT_sub : T ⊆ upperTriangle := by
    rintro ⟨s, t⟩ ⟨hs, hst, ht⟩
    refine ⟨(div_nonneg (Nat.cast_nonneg i) hn_pos.le).trans hs, hst, ht.trans ?_⟩
    exact (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : i + 1 ≤ n))
  have hT_closed : IsClosed T :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  have hT_compact : IsCompact T :=
    isCompact_upperTriangle.of_isClosed_subset hT_closed hT_sub
  have hcont : ContinuousOn (fun q ↦ |partialDeriv2D l 0 κ₂ upperTriangle q|) T :=
    ((continuousOn_partialDeriv2D hκ₂ uniqueDiffOn_upperTriangle (by omega : l + 0 ≤ α)).mono
      hT_sub).abs
  have hle1 : |partialDeriv2D l 0 κ₂ upperTriangle p| ≤
      sSup ((fun q ↦ |partialDeriv2D l 0 κ₂ upperTriangle q|) '' T) :=
    le_csSup (hT_compact.image_of_continuousOn hcont).bddAbove ⟨p, ⟨hp1, hp2, hp3⟩, rfl⟩
  rw [greenSubintervalConst_def]
  split_ifs
  exact (hle1.trans (le_max_right _ _)).trans <|
    Finset.le_sup'
      (fun j : ℕ ↦
        max
          (sSup ((fun q ↦ |partialDeriv2D l 0 κ₁ lowerTriangle q|) ''
            {q : ℝ × ℝ | (j : ℝ) / n ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 ≤ ((j + 1 : ℕ) : ℝ) / n}))
          (sSup ((fun q ↦ |partialDeriv2D l 0 κ₂ upperTriangle q|) ''
            {q : ℝ × ℝ | (j : ℝ) / n ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ ((j + 1 : ℕ) : ℝ) / n})))
      (Finset.mem_range.mpr hi)

/-- Subinterval constant bound `M_l ≤ C₁` for any `C^α` Green kernel with `l ≤ 2` and `l ≤ α`. -/
theorem greenSubintervalConst_le_greenConstC1 {α n l : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hl2 : l ≤ 2) (hlα : l ≤ α) :
    greenSubintervalConst κ₁ κ₂ n l ≤ greenConstC1 κ₁ κ₂ := by
  rw [greenSubintervalConst_def]
  split_ifs with hn
  · refine Finset.sup'_le _ _ fun i hi ↦ ?_
    have hi_lt : i < n := Finset.mem_range.mp hi
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    refine max_le ?_ ?_
    · refine csSup_le ⟨|partialDeriv2D l 0 κ₁ lowerTriangle ((i : ℝ) / n, (i : ℝ) / n)|,
          ((i : ℝ) / n, (i : ℝ) / n), ⟨le_rfl, le_rfl, ?_⟩, rfl⟩ ?_
      · exact div_le_div_of_nonneg_right (by exact_mod_cast (Nat.le_succ i)) hn_pos.le
      · rintro _ ⟨⟨s, t⟩, ⟨ht, hts, hs⟩, rfl⟩
        refine abs_partialDeriv2D_lowerTriangle_le_greenConstC1 κ₁ κ₂ hκ.1 hl2 (Nat.zero_le 2)
          (by omega) ⟨(div_nonneg (Nat.cast_nonneg i) hn_pos.le).trans ht, hts, hs.trans ?_⟩
        exact (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : i + 1 ≤ n))
    · refine csSup_le ⟨|partialDeriv2D l 0 κ₂ upperTriangle ((i : ℝ) / n, (i : ℝ) / n)|,
          ((i : ℝ) / n, (i : ℝ) / n), ⟨le_rfl, le_rfl, ?_⟩, rfl⟩ ?_
      · exact div_le_div_of_nonneg_right (by exact_mod_cast (Nat.le_succ i)) hn_pos.le
      · rintro _ ⟨⟨s, t⟩, ⟨hs, hst, ht⟩, rfl⟩
        refine abs_partialDeriv2D_upperTriangle_le_greenConstC1 κ₁ κ₂ hκ.2.1 hl2 (Nat.zero_le 2)
          (by omega) ⟨(div_nonneg (Nat.cast_nonneg i) hn_pos.le).trans hs, hst, ht.trans ?_⟩
        exact (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : i + 1 ≤ n))
  · exact greenConstC1_nonneg κ₁ κ₂


end Papers.arxiv_2406_12343
