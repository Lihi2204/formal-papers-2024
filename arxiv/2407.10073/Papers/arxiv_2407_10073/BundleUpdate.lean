module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Guigues, Jiaming Liang, Renato D.
   C. Monteiro, "Universal subgradient and proximal bundle methods for convex and strongly
   convex hybrid composite optimization", arXiv:2407.10073 (v4),
   https://arxiv.org/abs/2407.10073. Original paper copyright (c) 2024-2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10073.Defs

import Mathlib.Topology.Order.IntermediateValue

/-!
# Proximal Bundle Update Blackbox, Concrete Schemes, and U-PB Cycle Recurrences

Formalization of the bundle update (`BU`) blackbox, its concrete two-cuts and multiple-cuts
realizations, the inner-cycle state recurrences of the universal proximal bundle method (`U-PB`),
and the foundational inner-cycle contraction lemmas for `arXiv:2407.10073v4`:

1. **Bundle update blackbox and concrete realizations**: `IsBundleUpdate` modeling
   `BU(x^c, x, m_f, \lambda)`, the multiple-cuts model `multiCutModel` with active cut set
   `activeCutSet` (`(E2)`), and the two-cuts aggregation scheme (`(E1)`) proved via
   nonexpansiveness of `VariationalAnalysis.proximalOp` and the intermediate value theorem.
2. **U-PB inner-cycle quantities and `IsUPBCycle`**: scalar rate parameters `upbUlam`, `upbTau`,
   and `upbB`; cycle sequences `phiBar`, `yIter`, `mVal`, and `tGap` with best-point optimality
   `phiBar_eq_eval_yIter` and `yIter_mem_image_and_isMin`; and the inner cycle predicate
   `IsUPBCycle` with projection lemmas.
3. **Compact-model aggregation and geometric gap contraction**: existence of the compact model
   `fBar` along null steps, $(1/\lambda)$ quadratic growth and one-step monotonicity of `mVal` and
   `tGap`, the one-step proximal model-value contraction inequality, and geometric decay of shifted
   optimality gaps.

## Main declarations

* `IsBundleUpdate`, `multiCutModel`, `activeCutSet`, `isClosedProperConvex_multiCutModel`,
  `multiCutModel_le`, `isBundleUpdate_multiCutModel`, `exists_twoCut_bundleUpdate`.
* `upbUlam`, `upbTau`, `upbB`, `phiBar`, `yIter`, `phiBar_eq_eval_yIter`,
  `yIter_mem_image_and_isMin`, `mVal`, `tGap`, `IsUPBCycle`.
* `exists_compactModel_of_isUPBCycle`, `mVal_add_norm_sq_le_of_fBar`,
  `mVal_add_norm_sq_le_succ`, `tGap_succ_le_sub_norm_sq`, `mVal_succ_sub_upbTau_mul_ge`,
  `tGap_sub_le_upbTau_pow_mul`, `tGap_shift_sub_le_upbTau_pow_mul`.

## Source correspondence

Read against `version4-JOTA_revision.tex` (`arXiv:2407.10073v4`):

* `\label{sec:bundle}` (lines 1065–1428): `\label{def:Gamma}`, `\label{def:bar Gamma}`
  (`IsBundleUpdate`), `(E1)` (`exists_twoCut_bundleUpdate`), `(E2)` (`multiCutModel`,
  `activeCutSet`, `isBundleUpdate_multiCutModel`), `\label{eq:yj-intuition}` (`phiBar`, `yIter`,
  `mVal`, `tGap`, `phiBar_eq_eval_yIter`, `yIter_mem_image_and_isMin`, `IsUPBCycle`), `\label{defa}`
  (`upbB`).
* `\label{appendixupb}` (lines 2804–2931): `\label{def:ulam}` (`upbUlam`), `\label{deftauk}`
  (`upbTau`), `\label{lem:101}` (`exists_compactModel_of_isUPBCycle`,
  `mVal_add_norm_sq_le_of_fBar`), `\label{lem:mj}` (`mVal_succ_sub_upbTau_mul_ge`),
  `\label{lembdj}` (`tGap_sub_le_upbTau_pow_mul`, `tGap_shift_sub_le_upbTau_pow_mul`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_10073

open Filter PaperLib.Optimization Set Topology
open scoped NNReal InnerProductSpace RealInnerProductSpace

/-! ### Bundle update blackbox `BU` and concrete realizations `(E1)` and `(E2)` -/

section BundleUpdate

variable {n : ℕ}

/-- Bundle update blackbox condition `BU(xc, x, mf, lam)`: with stepsize `0 < lam`, current closed
proper convex minorant `mf ≤ f`, and proximal-bundle minimizer `x` of
`u ↦ (mf + h) u + ‖u - xc‖^2 / (2 * lam)`, the updated model `mfPlus` is closed proper convex,
minorizes `f`, and dominates `max (mfBar u) (linearization f (f' x) x u)` for some closed proper
convex minorant `mfBar ≤ f` agreeing with `mf` at `x` and sharing `x` as global minimizer of
`u ↦ (mfBar + h) u + ‖u - xc‖^2 / (2 * lam)`. -/
def IsBundleUpdate (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xc x : EuclideanSpace ℝ (Fin n)) (mf mfPlus : EuclideanSpace ℝ (Fin n) → EReal)
    (lam : ℝ) : Prop :=
  0 < lam ∧ IsClosedProperConvex mf ∧ (∀ u, mf u ≤ f u) ∧
    (∀ u, (mf + h) x + ((‖x - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal) ≤
      (mf + h) u + ((‖u - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal)) ∧
    IsClosedProperConvex mfPlus ∧ (∀ u, mfPlus u ≤ f u) ∧
    ∃ mfBar : EuclideanSpace ℝ (Fin n) → EReal,
      IsClosedProperConvex mfBar ∧ (∀ u, mfBar u ≤ f u) ∧ mfBar x = mf x ∧
      (∀ u, (mfBar + h) x + ((‖x - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal) ≤
        (mfBar + h) u + ((‖u - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal)) ∧
      ∀ u, max (mfBar u) ((linearization f (f' x) x u : ℝ) : EReal) ≤ mfPlus u

/-- Definitional unfolding of `IsBundleUpdate`. -/
theorem isBundleUpdate_def (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xc x : EuclideanSpace ℝ (Fin n)) (mf mfPlus : EuclideanSpace ℝ (Fin n) → EReal)
    (lam : ℝ) :
    IsBundleUpdate f h f' xc x mf mfPlus lam =
      (0 < lam ∧ IsClosedProperConvex mf ∧ (∀ u, mf u ≤ f u) ∧
        (∀ u, (mf + h) x + ((‖x - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal) ≤
          (mf + h) u + ((‖u - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal)) ∧
        IsClosedProperConvex mfPlus ∧ (∀ u, mfPlus u ≤ f u) ∧
        ∃ mfBar : EuclideanSpace ℝ (Fin n) → EReal,
          IsClosedProperConvex mfBar ∧ (∀ u, mfBar u ≤ f u) ∧ mfBar x = mf x ∧
          (∀ u, (mfBar + h) x + ((‖x - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal) ≤
            (mfBar + h) u + ((‖u - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal)) ∧
          ∀ u, max (mfBar u) ((linearization f (f' x) x u : ℝ) : EReal) ≤ mfPlus u) := rfl

@[simp, grind =]
theorem isBundleUpdate_iff {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xc x : EuclideanSpace ℝ (Fin n)} {mf mfPlus : EuclideanSpace ℝ (Fin n) → EReal}
    {lam : ℝ} :
    IsBundleUpdate f h f' xc x mf mfPlus lam ↔
      0 < lam ∧ IsClosedProperConvex mf ∧ (∀ u, mf u ≤ f u) ∧
        (∀ u, (mf + h) x + ((‖x - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal) ≤
          (mf + h) u + ((‖u - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal)) ∧
        IsClosedProperConvex mfPlus ∧ (∀ u, mfPlus u ≤ f u) ∧
        ∃ mfBar : EuclideanSpace ℝ (Fin n) → EReal,
          IsClosedProperConvex mfBar ∧ (∀ u, mfBar u ≤ f u) ∧ mfBar x = mf x ∧
          (∀ u, (mfBar + h) x + ((‖x - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal) ≤
            (mfBar + h) u + ((‖u - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal)) ∧
          ∀ u, max (mfBar u) ((linearization f (f' x) x u : ℝ) : EReal) ≤ mfPlus u := Iff.rfl

/-- Any updated model `mfPlus` produced by `IsBundleUpdate` dominates the new linearization
`linearization f (f' x) x` everywhere. -/
theorem IsBundleUpdate.linearization_le {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xc x : EuclideanSpace ℝ (Fin n)} {mf mfPlus : EuclideanSpace ℝ (Fin n) → EReal}
    {lam : ℝ} (hbu : IsBundleUpdate f h f' xc x mf mfPlus lam) (u : EuclideanSpace ℝ (Fin n)) :
    ((linearization f (f' x) x u : ℝ) : EReal) ≤ mfPlus u := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmax⟩ := hbu
  exact (max_le_iff.mp (hmax u)).2

private lemma isClosedProperConvex_coe_of_continuous_convexOn {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : Continuous g) (hconv : ConvexOn ℝ Set.univ g) :
    IsClosedProperConvex (fun u ↦ ((g u : ℝ) : EReal)) := by
  rw [← isClosedProperStronglyConvex_zero_iff, isClosedProperStronglyConvex_iff]
  exact ⟨TauCeti.isProper_coe g, (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous,
    TauCeti.isStrongConvexEReal_coe (strongConvexOn_zero.mpr hconv)⟩

private lemma continuous_linearization (Φ : EuclideanSpace ℝ (Fin n) → EReal)
    (g z : EuclideanSpace ℝ (Fin n)) : Continuous (linearization Φ g z) := by
  rw [linearization_def]
  exact continuous_const.add (continuous_const.inner (continuous_id.sub continuous_const))

private lemma affine_linearization (Φ : EuclideanSpace ℝ (Fin n) → EReal)
    (g z x y : EuclideanSpace ℝ (Fin n)) {a b : ℝ} (hab : a + b = 1) :
    linearization Φ g z (a • x + b • y) =
      a * linearization Φ g z x + b * linearization Φ g z y := by
  simp only [linearization_apply]
  have hsub : (a • x + b • y) - z = a • (x - z) + b • (y - z) := by
    calc (a • x + b • y) - z = (a • x + b • y) - (a + b) • z := by rw [hab, one_smul]
      _ = a • (x - z) + b • (y - z) := by module
  rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  linear_combination (Φ z).toReal * hab.symm

/-- Multiple-cuts cutting-plane model $m_f(u; B) = \max \{ \ell_f(u; b) : b \in B \}$ associated
with a nonempty finite bundle set `B`. -/
def multiCutModel (f : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Finset (EuclideanSpace ℝ (Fin n))) (hB : B.Nonempty)
    (u : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((B.sup' hB (fun b ↦ linearization f (f' b) b u) : ℝ) : EReal)

/-- Definitional unfolding of `multiCutModel`. -/
theorem multiCutModel_def (f : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Finset (EuclideanSpace ℝ (Fin n))) (hB : B.Nonempty) :
    multiCutModel f f' B hB =
      fun u ↦ ((B.sup' hB (fun b ↦ linearization f (f' b) b u) : ℝ) : EReal) := rfl

@[simp, grind =]
theorem multiCutModel_apply (f : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Finset (EuclideanSpace ℝ (Fin n))) (hB : B.Nonempty)
    (u : EuclideanSpace ℝ (Fin n)) :
    multiCutModel f f' B hB u =
      ((B.sup' hB (fun b ↦ linearization f (f' b) b u) : ℝ) : EReal) := rfl

private lemma continuous_sup'_linearization (f : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Finset (EuclideanSpace ℝ (Fin n))) (hB : B.Nonempty) :
    Continuous (fun u ↦ B.sup' hB (fun b ↦ linearization f (f' b) b u)) := by
  induction B using Finset.cons_induction with
  | empty => exact (Finset.not_nonempty_empty hB).elim
  | cons a s has ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · refine (continuous_linearization f (f' a) a).congr fun u ↦ ?_
      simp
    · have hcont : Continuous (fun u ↦ max (linearization f (f' a) a u)
          (s.sup' hs (fun b ↦ linearization f (f' b) b u))) :=
        (continuous_linearization f (f' a) a).max (ih hs)
      refine hcont.congr fun u ↦ ?_
      rw [Finset.sup'_cons hs]

private lemma convexOn_sup'_linearization (f : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Finset (EuclideanSpace ℝ (Fin n))) (hB : B.Nonempty) :
    ConvexOn ℝ Set.univ (fun u ↦ B.sup' hB (fun b ↦ linearization f (f' b) b u)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]; rw [Finset.sup'_le_iff hB]; intro z hz
  rw [affine_linearization f (f' z) z x y hab]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun c ↦ linearization f (f' c) c x) hz) ha)
    (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun c ↦ linearization f (f' c) c y) hz) hb)

/-- Every multiple-cuts model `multiCutModel f f' B hB` is closed, proper, and convex. -/
theorem isClosedProperConvex_multiCutModel (f : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Finset (EuclideanSpace ℝ (Fin n))) (hB : B.Nonempty) :
    IsClosedProperConvex (multiCutModel f f' B hB) :=
  isClosedProperConvex_coe_of_continuous_convexOn
    (continuous_sup'_linearization f f' B hB) (convexOn_sup'_linearization f f' B hB)

/-- When `IsSubgradOracleOn f h f'` holds and every bundle point `b ∈ B` lies in `dom h`, the
multiple-cuts model `multiCutModel f f' B hB` minorizes `f` globally. -/
theorem multiCutModel_le {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (horacle : IsSubgradOracleOn f h f')
    {B : Finset (EuclideanSpace ℝ (Fin n))} (hB : B.Nonempty)
    (hB_dom : (B : Set (EuclideanSpace ℝ (Fin n))) ⊆ {z | h z ≠ ⊤})
    (u : EuclideanSpace ℝ (Fin n)) :
    multiCutModel f f' B hB u ≤ f u := by
  rcases eq_or_ne (f u) ⊤ with hu | hu
  · rw [hu]; exact le_top
  · rw [multiCutModel_apply, ← EReal.coe_toReal hu (horacle.1.ne_bot u), EReal.coe_le_coe_iff,
      Finset.sup'_le_iff hB]
    exact fun b hb ↦ horacle.linearization_le_toReal hu (hB_dom hb)

/-- Active cut subset $B(x) = \{ b \in B : \ell_f(x; b) = m_f(x; B) \}$ attaining the maximum of
the multiple-cuts model at `x`. -/
def activeCutSet (f : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Finset (EuclideanSpace ℝ (Fin n))) (hB : B.Nonempty)
    (x : EuclideanSpace ℝ (Fin n)) : Finset (EuclideanSpace ℝ (Fin n)) := by
  classical
  exact B.filter (fun b ↦
    linearization f (f' b) b x = B.sup' hB (fun c ↦ linearization f (f' c) c x))

/-- Definitional unfolding of `activeCutSet`. -/
theorem activeCutSet_def (f : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Finset (EuclideanSpace ℝ (Fin n))) (hB : B.Nonempty)
    (x : EuclideanSpace ℝ (Fin n)) :
    activeCutSet f f' B hB x = (by
      classical
      exact B.filter (fun b ↦
        linearization f (f' b) b x = B.sup' hB (fun c ↦ linearization f (f' c) c x))) := rfl

@[simp, grind =]
theorem mem_activeCutSet_iff {f : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {B : Finset (EuclideanSpace ℝ (Fin n))} {hB : B.Nonempty}
    {x b : EuclideanSpace ℝ (Fin n)} :
    b ∈ activeCutSet f f' B hB x ↔
      b ∈ B ∧ linearization f (f' b) b x = B.sup' hB (fun c ↦ linearization f (f' c) c x) := by
  classical
  rw [activeCutSet_def, Finset.mem_filter]

/-- The active cut set `activeCutSet f f' B hB x` is a subset of `B`. -/
theorem activeCutSet_subset (f : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Finset (EuclideanSpace ℝ (Fin n))) (hB : B.Nonempty)
    (x : EuclideanSpace ℝ (Fin n)) :
    activeCutSet f f' B hB x ⊆ B := fun _ hb ↦ (mem_activeCutSet_iff.mp hb).1

/-- For every nonempty finite bundle `B`, the active cut set `activeCutSet f f' B hB x` is
nonempty. -/
theorem activeCutSet_nonempty (f : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Finset (EuclideanSpace ℝ (Fin n))) (hB : B.Nonempty)
    (x : EuclideanSpace ℝ (Fin n)) :
    (activeCutSet f f' B hB x).Nonempty := by
  obtain ⟨b, hb, hmax⟩ := Finset.exists_mem_eq_sup' hB (fun c ↦ linearization f (f' c) c x)
  exact ⟨b, mem_activeCutSet_iff.mpr ⟨hb, hmax.symm⟩⟩

/-- **Multiple-cuts bundle update (`(E2)`).** Whenever `activeCutSet f f' B hB x ∪ {x} ⊆ BPlus`
and `BPlus ⊆ B ∪ {x}` with `B ⊆ dom h`, updating `multiCutModel f f' B hB` to
`multiCutModel f f' BPlus hBPlus` satisfies `IsBundleUpdate`. -/
theorem isBundleUpdate_multiCutModel {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (horacle : IsSubgradOracleOn f h f')
    {xc x : EuclideanSpace ℝ (Fin n)} {lam : ℝ} (hlam : 0 < lam)
    {B BPlus : Finset (EuclideanSpace ℝ (Fin n))} (hB : B.Nonempty) (hBPlus : BPlus.Nonempty)
    (hB_dom : (B : Set (EuclideanSpace ℝ (Fin n))) ⊆ {z | h z ≠ ⊤})
    (hmin : ∀ u,
      (multiCutModel f f' B hB + h) x + ((‖x - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal) ≤
        (multiCutModel f f' B hB + h) u + ((‖u - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal))
    (hsub_low : (activeCutSet f f' B hB x : Set (EuclideanSpace ℝ (Fin n))) ∪ {x} ⊆
      (BPlus : Set (EuclideanSpace ℝ (Fin n))))
    (hsub_high : (BPlus : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (B : Set (EuclideanSpace ℝ (Fin n))) ∪ {x}) :
    IsBundleUpdate f h f' xc x (multiCutModel f f' B hB)
      (multiCutModel f f' BPlus hBPlus) lam := by
  classical
  have hx_dom : h x ≠ ⊤ := by
    obtain ⟨z₀, hz₀⟩ := horacle.2.1.exists_ne_top
    have hz₀_top : (multiCutModel f f' B hB + h) z₀ +
        ((‖z₀ - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal) ≠ ⊤ :=
      EReal.add_ne_top (EReal.add_ne_top (EReal.coe_ne_top _) hz₀) (EReal.coe_ne_top _)
    have hx_top := ne_top_of_le_ne_top hz₀_top (hmin z₀)
    intro hxt; apply hx_top
    simp only [Pi.add_apply, multiCutModel_apply, hxt, EReal.coe_add_top, EReal.top_add_coe]
  have hBPlus_dom : (BPlus : Set (EuclideanSpace ℝ (Fin n))) ⊆ {z | h z ≠ ⊤} := fun _ hb ↦
    (hsub_high hb).elim (fun h1 ↦ hB_dom h1) (fun h2 ↦ h2 ▸ hx_dom)
  let Bact := activeCutSet f f' B hB x
  have hBact : Bact.Nonempty := activeCutSet_nonempty f f' B hB x
  have hBact_sub : Bact ⊆ B := activeCutSet_subset f f' B hB x
  have hmfBar_eq_x : multiCutModel f f' Bact hBact x = multiCutModel f f' B hB x := by
    rw [multiCutModel_apply, multiCutModel_apply]; congr 1
    refine le_antisymm (Finset.sup'_le hBact _ fun b hb ↦
      Finset.le_sup' (fun c ↦ linearization f (f' c) c x) (hBact_sub hb)) ?_
    obtain ⟨b₀, hb₀⟩ := hBact
    exact (mem_activeCutSet_iff.mp hb₀).2 ▸ Finset.le_sup' (fun c ↦ linearization f (f' c) c x) hb₀
  have hlocal_eq : ∀ᶠ w in 𝓝 x, multiCutModel f f' Bact hBact w = multiCutModel f f' B hB w := by
    let Binact := B \ Bact
    rcases Binact.eq_empty_or_nonempty with hempty | hinact
    · have hB_eq : B = Bact := le_antisymm (Finset.sdiff_eq_empty_iff_subset.mp hempty) hBact_sub
      filter_upwards with w; simp only [multiCutModel_apply, hB_eq]
    · have hlt_x : Binact.sup' hinact (fun c ↦ linearization f (f' c) c x) <
          Bact.sup' hBact (fun c ↦ linearization f (f' c) c x) := by
        have hact_val : Bact.sup' hBact (fun c ↦ linearization f (f' c) c x) =
            B.sup' hB (fun c ↦ linearization f (f' c) c x) := by
          simpa only [multiCutModel_apply, EReal.coe_eq_coe_iff] using hmfBar_eq_x
        rw [hact_val, Finset.sup'_lt_iff hinact]; intro b hb
        obtain ⟨hbB, hbnot⟩ := Finset.mem_sdiff.mp hb
        exact lt_of_le_of_ne (Finset.le_sup' (fun c ↦ linearization f (f' c) c x) hbB)
          (fun heq ↦ hbnot (mem_activeCutSet_iff.mpr ⟨hbB, heq⟩))
      filter_upwards [(isOpen_lt (continuous_sup'_linearization f f' Binact hinact)
        (continuous_sup'_linearization f f' Bact hBact)).mem_nhds hlt_x] with w hw
      rw [multiCutModel_apply, multiCutModel_apply, EReal.coe_eq_coe_iff]
      refine le_antisymm (Finset.sup'_le hBact _ fun b hb ↦
        Finset.le_sup' (fun c ↦ linearization f (f' c) c w) (hBact_sub hb)) ?_
      rw [Finset.sup'_le_iff hB]; intro b hbB
      by_cases hb_act : b ∈ Bact
      · exact Finset.le_sup' (fun c ↦ linearization f (f' c) c w) hb_act
      · exact (Finset.le_sup' (fun c ↦ linearization f (f' c) c w)
          (Finset.mem_sdiff.mpr ⟨hbB, hb_act⟩)).trans hw.le
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hlocal_eq
  refine ⟨hlam, isClosedProperConvex_multiCutModel f f' B hB,
    multiCutModel_le horacle hB hB_dom, hmin,
    isClosedProperConvex_multiCutModel f f' BPlus hBPlus,
    multiCutModel_le horacle hBPlus hBPlus_dom,
    multiCutModel f f' Bact hBact, isClosedProperConvex_multiCutModel f f' Bact hBact,
    multiCutModel_le horacle hBact (fun _ hb ↦ hB_dom (hBact_sub hb)), hmfBar_eq_x, ?_, ?_⟩
  · intro u
    rcases eq_or_ne (h u) ⊤ with hu_top | hu_dom
    · simp only [Pi.add_apply, multiCutModel_apply, hu_top, EReal.coe_add_top, EReal.top_add_coe,
        le_top]
    · let t : ℝ := min (1 / 2) (δ / (2 * (‖u - x‖ + 1)))
      have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
      have ht_le_one : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
      let w : EuclideanSpace ℝ (Fin n) := (1 - t) • x + t • u
      have hdist_w : dist w x < δ := by
        rw [dist_eq_norm, show w - x = t • (u - x) by dsimp only [w]; module,
          norm_smul, Real.norm_of_nonneg ht_pos.le]
        have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (‖u - x‖ + 1))).mp
          (min_le_right (1 / 2) (δ / (2 * (‖u - x‖ + 1))))
        nlinarith [norm_nonneg (u - x)]
      have hw_dom := horacle.2.1.convex_dom hx_dom hu_dom (sub_nonneg.mpr ht_le_one) ht_pos.le
        (sub_add_cancel 1 t)
      have hmin_w := hmin w
      simp only [Pi.add_apply] at hmin_w
      rw [← hδ hdist_w, ← hmfBar_eq_x] at hmin_w
      simp only [multiCutModel_apply] at hmin_w
      rw [← EReal.coe_toReal hx_dom (horacle.2.1.ne_bot x),
        ← EReal.coe_toReal hw_dom (horacle.2.1.ne_bot w),
        ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hmin_w
      have hconv_bar := (convexOn_sup'_linearization f f' Bact hBact).2
        (Set.mem_univ x) (Set.mem_univ u) (sub_nonneg.mpr ht_le_one) ht_pos.le (sub_add_cancel 1 t)
      have hconv_h := (TauCeti.isStrongConvexEReal_iff.mp
        horacle.2.1.isStrongConvexEReal_zero).2.2 hx_dom hu_dom
        (sub_nonneg.mpr ht_le_one) ht_pos.le (sub_add_cancel 1 t)
      simp only [smul_eq_mul, zero_div, zero_mul, mul_zero, sub_zero] at hconv_bar hconv_h
      have hconv_quad : ‖w - xc‖ ^ 2 ≤ (1 - t) * ‖x - xc‖ ^ 2 + t * ‖u - xc‖ ^ 2 := by
        have htri : ‖w - xc‖ ≤ (1 - t) * ‖x - xc‖ + t * ‖u - xc‖ := by
          rw [show w - xc = (1 - t) • (x - xc) + t • (u - xc) by dsimp only [w]; module]
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht_le_one),
            Real.norm_of_nonneg ht_pos.le]
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hdiff : (1 - t) * ‖x - xc‖ ^ 2 + t * ‖u - xc‖ ^ 2 -
            ((1 - t) * ‖x - xc‖ + t * ‖u - xc‖) ^ 2 =
            t * (1 - t) * (‖x - xc‖ - ‖u - xc‖) ^ 2 := by ring
        have hnn : 0 ≤ t * (1 - t) * (‖x - xc‖ - ‖u - xc‖) ^ 2 :=
          mul_nonneg (mul_nonneg ht_pos.le (sub_nonneg.mpr ht_le_one)) (sq_nonneg _)
        linarith
      have hquad_div : ‖w - xc‖ ^ 2 / (2 * lam) ≤
          (1 - t) * (‖x - xc‖ ^ 2 / (2 * lam)) + t * (‖u - xc‖ ^ 2 / (2 * lam)) := by
        have h1 := div_le_div_of_nonneg_right hconv_quad (show (0 : ℝ) ≤ 2 * lam by positivity)
        linarith [show ((1 - t) * ‖x - xc‖ ^ 2 + t * ‖u - xc‖ ^ 2) / (2 * lam) =
          (1 - t) * (‖x - xc‖ ^ 2 / (2 * lam)) + t * (‖u - xc‖ ^ 2 / (2 * lam)) by ring]
      have hgoal_real := nonneg_of_mul_nonneg_right
        (show 0 ≤ t * (((Bact.sup' hBact (fun b ↦ linearization f (f' b) b u)) +
            (h u).toReal + ‖u - xc‖ ^ 2 / (2 * lam)) -
            ((Bact.sup' hBact (fun b ↦ linearization f (f' b) b x)) +
              (h x).toReal + ‖x - xc‖ ^ 2 / (2 * lam))) by
          dsimp only [w] at hmin_w hquad_div; linarith)
        ht_pos
      simp only [Pi.add_apply, multiCutModel_apply]
      rw [← EReal.coe_toReal hx_dom (horacle.2.1.ne_bot x),
        ← EReal.coe_toReal hu_dom (horacle.2.1.ne_bot u),
        ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      linarith
  · intro u; rw [max_le_iff]
    refine ⟨?_, ?_⟩
    · rw [multiCutModel_apply, multiCutModel_apply, EReal.coe_le_coe_iff, Finset.sup'_le_iff hBact]
      exact fun b hb ↦ Finset.le_sup' (fun c ↦ linearization f (f' c) c u)
        (hsub_low (Set.mem_union_left _ hb))
    · rw [multiCutModel_apply, EReal.coe_le_coe_iff]
      exact Finset.le_sup' (fun c ↦ linearization f (f' c) c u)
        (hsub_low (Set.mem_union_right _ (Set.mem_singleton x)))

private lemma isClosedProperConvex_max_affine_linearization
    (f : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (a : ℝ) (ga z : EuclideanSpace ℝ (Fin n)) :
    IsClosedProperConvex (fun w ↦
      ((max (a + ⟪ga, w⟫_ℝ) (linearization f (f' z) z w) : ℝ) : EReal)) := by
  refine isClosedProperConvex_coe_of_continuous_convexOn
    ((continuous_const.add (continuous_const.inner continuous_id)).max
      (continuous_linearization f (f' z) z)) ⟨convex_univ, fun p _ q _ α β hα hβ hαβ ↦ ?_⟩
  simp only [smul_eq_mul, max_le_iff]
  refine ⟨?_, ?_⟩
  · have haff1 : a + ⟪ga, α • p + β • q⟫_ℝ = α * (a + ⟪ga, p⟫_ℝ) + β * (a + ⟪ga, q⟫_ℝ) := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      linear_combination a * hαβ.symm
    rw [haff1]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hα)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hβ)
  · rw [affine_linearization f (f' z) z p q hαβ]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hα)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hβ)

/-- **Two-cuts bundle update (`(E1)`).** Given an affine minorant `u ↦ cA + ⟪gA, u⟫_ℝ ≤ f u`, a
point `xPrev ∈ dom h`, and `mf u = max (cA + ⟪gA, u⟫_ℝ) (linearization f (f' xPrev) xPrev u)` with
`x` minimizing `(mf + h) u + ‖u - xc‖^2 / (2 * lam)`, there exists `θ ∈ [0, 1]` such that the
aggregated cut `AfPlus u := θ * (cA + ⟪gA, u⟫_ℝ) + (1 - θ) * linearization f (f' xPrev) xPrev u`
agrees with `max (cA + ⟪gA, x⟫_ℝ) (linearization f (f' xPrev) xPrev x)` at `x`, satisfies the
composite optimality condition `lam⁻¹ • (xc - x) - (θ • gA + (1 - θ) • f' xPrev) ∈ ∂h(x)`,
minorizes `f`, and yields a valid `IsBundleUpdate` when paired with the new linearization at `x`. -/
theorem exists_twoCut_bundleUpdate {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (horacle : IsSubgradOracleOn f h f')
    {xc x xPrev gA : EuclideanSpace ℝ (Fin n)} {cA lam : ℝ} (hlam : 0 < lam)
    (hAf : ∀ u, ((cA + ⟪gA, u⟫_ℝ : ℝ) : EReal) ≤ f u)
    (hxPrev : h xPrev ≠ ⊤)
    (hmin : ∀ u,
      ((fun w ↦ ((max (cA + ⟪gA, w⟫_ℝ) (linearization f (f' xPrev) xPrev w) : ℝ) : EReal)) + h) x +
        ((‖x - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal) ≤
      ((fun w ↦ ((max (cA + ⟪gA, w⟫_ℝ) (linearization f (f' xPrev) xPrev w) : ℝ) : EReal)) + h) u +
        ((‖u - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal)) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      let AfPlus : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦
        θ * (cA + ⟪gA, u⟫_ℝ) + (1 - θ) * linearization f (f' xPrev) xPrev u
      AfPlus x = max (cA + ⟪gA, x⟫_ℝ) (linearization f (f' xPrev) xPrev x) ∧
      lam⁻¹ • (xc - x) - (θ • gA + (1 - θ) • f' xPrev) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) h x ∧
      (∀ u, ((AfPlus u : ℝ) : EReal) ≤ f u) ∧
      IsBundleUpdate f h f' xc x
        (fun w ↦ ((max (cA + ⟪gA, w⟫_ℝ) (linearization f (f' xPrev) xPrev w) : ℝ) : EReal))
        (fun w ↦ ((max (AfPlus w) (linearization f (f' x) x w) : ℝ) : EReal)) lam := by
  let L₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ cA + ⟪gA, u⟫_ℝ
  let L₀ : EuclideanSpace ℝ (Fin n) → ℝ := linearization f (f' xPrev) xPrev
  have hL₀_le : ∀ u, ((L₀ u : ℝ) : EReal) ≤ f u := fun u ↦ by
    rcases eq_or_ne (f u) ⊤ with hu | hu
    · rw [hu]; exact le_top
    · rw [← EReal.coe_toReal hu (horacle.1.ne_bot u), EReal.coe_le_coe_iff]
      exact horacle.linearization_le_toReal hu hxPrev
  have hx_dom : h x ≠ ⊤ := by
    have hprev_top : ((fun w ↦ ((max (L₁ w) (L₀ w) : ℝ) : EReal)) + h) xPrev +
        ((‖xPrev - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal) ≠ ⊤ :=
      EReal.add_ne_top (EReal.add_ne_top (EReal.coe_ne_top _) hxPrev) (EReal.coe_ne_top _)
    have hx_top := ne_top_of_le_ne_top hprev_top (hmin xPrev)
    intro hxt; apply hx_top
    simp only [Pi.add_apply, hxt, EReal.coe_add_top, EReal.top_add_coe]
  let Aθ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun θ u ↦ θ * L₁ u + (1 - θ) * L₀ u
  let gθ : ℝ → EuclideanSpace ℝ (Fin n) := fun θ ↦ θ • gA + (1 - θ) • f' xPrev
  have hAθ_eq : ∀ θ u, Aθ θ u = Aθ θ 0 + ⟪gθ θ, u - 0⟫_ℝ := fun θ u ↦ by
    dsimp only [Aθ, gθ, L₁, L₀]
    simp only [linearization_apply, sub_zero, inner_zero_right, add_zero, zero_sub,
      inner_neg_right, inner_sub_right, inner_add_left, real_inner_smul_left]
    ring
  let τ : ℝ≥0 := ⟨lam, hlam.le⟩
  have hτ : (0 : ℝ≥0) < τ := NNReal.coe_pos.mp hlam
  have hh := horacle.2.1
  have hh_prop : VariationalAnalysis.IsProperPotential h := ⟨hh.ne_bot, hh.exists_ne_top⟩
  let uProx : ℝ → EuclideanSpace ℝ (Fin n) := fun θ ↦
    VariationalAnalysis.proximalOp (compositeLinearModel h (Aθ θ 0) (gθ θ) 0) τ xc
  have huProx_eq : ∀ θ, uProx θ = VariationalAnalysis.proximalOp h τ (xc - lam • gθ θ) := fun θ ↦
    proximalOp_compositeLinearModel hh_prop hh.convex_epigraph hh.lowerSemicontinuous hτ
      (Aθ θ 0) (gθ θ) 0 xc
  have hcont_uProx : Continuous uProx := by
    rw [show uProx = fun θ ↦ VariationalAnalysis.proximalOp h τ (xc - lam • gθ θ) from
      funext huProx_eq]
    have hcont_gθ : Continuous gθ :=
      (continuous_id.smul continuous_const).add
        ((continuous_const.sub continuous_id).smul continuous_const)
    exact (VariationalAnalysis.lipschitzWith_one_proximalOp hh_prop hh.convex_epigraph
      hh.lowerSemicontinuous hτ).continuous.comp
      (continuous_const.sub (hcont_gθ.const_smul lam))
  have hkey : ∀ {θ : ℝ}, θ ∈ Set.Icc (0 : ℝ) 1 →
      Aθ θ (uProx θ) = max (L₁ (uProx θ)) (L₀ (uProx θ)) →
      uProx θ = x ∧ Aθ θ x = max (L₁ x) (L₀ x) := fun {θ} hθ heq_u ↦ by
    let Γ := compositeLinearModel h (Aθ θ 0) (gθ θ) 0
    have hΓ_prop := isProperPotential_compositeLinearModel hh_prop (Aθ θ 0) (gθ θ) 0
    have hΓ_conv := convex_epigraph_compositeLinearModel hh.convex_epigraph (Aθ θ 0) (gθ θ) 0
    have hΓ_lsc := lowerSemicontinuous_compositeLinearModel hh.lowerSemicontinuous
      (Aθ θ 0) (gθ θ) 0
    have hu_dom : h (uProx θ) ≠ ⊤ :=
      (compositeLinearModel_ne_top_iff h (Aθ θ 0) (gθ θ) 0 (uProx θ)).mp
        (VariationalAnalysis.apply_proximalOp_ne_top hΓ_prop hΓ_conv hΓ_lsc hτ xc)
    have hqg := toReal_proximalOp_add_norm_sq_le hΓ_prop hΓ_conv hΓ_lsc hτ xc
      ((compositeLinearModel_ne_top_iff h (Aθ θ 0) (gθ θ) 0 x).mpr hx_dom)
    change ((Γ (uProx θ)).toReal + ‖uProx θ - xc‖ ^ 2 / (2 * lam)) +
      ‖x - uProx θ‖ ^ 2 / (2 * lam) ≤ (Γ x).toReal + ‖x - xc‖ ^ 2 / (2 * lam) at hqg
    rw [toReal_compositeLinearModel (hh.ne_bot _) hu_dom,
      toReal_compositeLinearModel (hh.ne_bot x) hx_dom,
      ← hAθ_eq θ (uProx θ), ← hAθ_eq θ x, heq_u] at hqg
    have hAθ_le_max : Aθ θ x ≤ max (L₁ x) (L₀ x) := by
      have h1 := le_max_left (L₁ x) (L₀ x); have h2 := le_max_right (L₁ x) (L₀ x)
      dsimp only [Aθ]; nlinarith [hθ.1, hθ.2]
    have hmin_u := hmin (uProx θ)
    simp only [Pi.add_apply] at hmin_u
    rw [← EReal.coe_toReal hx_dom (hh.ne_bot x),
      ← EReal.coe_toReal hu_dom (hh.ne_bot (uProx θ)),
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hmin_u
    change max (L₁ x) (L₀ x) + (h x).toReal + ‖x - xc‖ ^ 2 / (2 * lam) ≤
      max (L₁ (uProx θ)) (L₀ (uProx θ)) + (h (uProx θ)).toReal +
        ‖uProx θ - xc‖ ^ 2 / (2 * lam) at hmin_u
    have hsq_nonpos : ‖x - uProx θ‖ ^ 2 ≤ 0 := by
      have hmul := mul_le_mul_of_nonneg_right (show ‖x - uProx θ‖ ^ 2 / (2 * lam) ≤ 0 by linarith)
        (by positivity : 0 ≤ 2 * lam)
      rw [div_mul_cancel₀ _ (by positivity)] at hmul; linarith
    have hu_eq_x : uProx θ = x :=
      (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x - uProx θ)]))).symm
    exact ⟨hu_eq_x, hu_eq_x ▸ heq_u⟩
  let ψ : ℝ → ℝ := fun θ ↦ L₁ (uProx θ) - L₀ (uProx θ)
  have hcont_ψ : Continuous ψ :=
    ((continuous_const.add (continuous_const.inner continuous_id)).comp hcont_uProx).sub
      ((continuous_linearization f (f' xPrev) xPrev).comp hcont_uProx)
  obtain ⟨θ, hθ_mem, hu_eq_x, hAθ_max⟩ :
      ∃ θ ∈ Set.Icc (0 : ℝ) 1, uProx θ = x ∧ Aθ θ x = max (L₁ x) (L₀ x) := by
    by_cases hψ0 : ψ 0 ≤ 0
    · obtain ⟨h1, h2⟩ := hkey ⟨le_rfl, zero_le_one⟩ (by
        simp [Aθ, max_eq_right (sub_nonpos.mp hψ0)])
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, h1, h2⟩
    · by_cases hψ1 : 0 ≤ ψ 1
      · obtain ⟨h1, h2⟩ := hkey ⟨zero_le_one, le_rfl⟩ (by
          simp [Aθ, max_eq_left (sub_nonneg.mp hψ1)])
        exact ⟨1, ⟨zero_le_one, le_rfl⟩, h1, h2⟩
      · push Not at hψ0 hψ1
        obtain ⟨θ, hθ_mem, hψθ⟩ := intermediate_value_Icc' zero_le_one hcont_ψ.continuousOn
          ⟨hψ1.le, hψ0.le⟩
        obtain ⟨h1, h2⟩ := hkey hθ_mem (by
          dsimp only [Aθ]; rw [sub_eq_zero.mp hψθ, max_self]; ring)
        exact ⟨θ, hθ_mem, h1, h2⟩
  refine ⟨θ, hθ_mem, ?_⟩
  dsimp only
  have hsub_h : lam⁻¹ • (xc - x) - gθ θ ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) h x := by
    have hmem := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
      hh_prop hh.convex_epigraph hh.lowerSemicontinuous hτ (xc - lam • gθ θ)
    rw [← huProx_eq θ, hu_eq_x] at hmem
    have hshift : (τ : ℝ)⁻¹ • ((xc - lam • gθ θ) - x) = lam⁻¹ • (xc - x) - gθ θ := by
      change lam⁻¹ • ((xc - lam • gθ θ) - x) = lam⁻¹ • (xc - x) - gθ θ
      calc lam⁻¹ • ((xc - lam • gθ θ) - x) = lam⁻¹ • (xc - x) - lam⁻¹ • lam • gθ θ := by module
        _ = lam⁻¹ • (xc - x) - gθ θ := by rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
    rwa [hshift] at hmem
  have hAfPlus_le : ∀ u, ((Aθ θ u : ℝ) : EReal) ≤ f u := fun u ↦ by
    rcases eq_or_ne (f u) ⊤ with hu | hu
    · rw [hu]; exact le_top
    · rw [← EReal.coe_toReal hu (horacle.1.ne_bot u), EReal.coe_le_coe_iff]
      have h1 : L₁ u ≤ (f u).toReal := by
        have h1' := hAf u
        rwa [← EReal.coe_toReal hu (horacle.1.ne_bot u), EReal.coe_le_coe_iff] at h1'
      have h2 := horacle.linearization_le_toReal hu hxPrev
      dsimp only [Aθ]; nlinarith [hθ_mem.1, hθ_mem.2]
  have hAθ_aff : Aθ θ = fun w ↦ Aθ θ 0 + ⟪gθ θ, w⟫_ℝ := funext fun w ↦ by
    simpa only [sub_zero] using hAθ_eq θ w
  have hlin_x_le : ∀ u, ((linearization f (f' x) x u : ℝ) : EReal) ≤ f u := fun u ↦ by
    rcases eq_or_ne (f u) ⊤ with hu | hu
    · rw [hu]; exact le_top
    · rw [← EReal.coe_toReal hu (horacle.1.ne_bot u), EReal.coe_le_coe_iff]
      exact horacle.linearization_le_toReal hu hx_dom
  have hmfPlus_le : ∀ u,
      ((max (Aθ θ u) (linearization f (f' x) x u) : ℝ) : EReal) ≤ f u := fun u ↦
    max_le (hAfPlus_le u) (hlin_x_le u)
  let mfBar : EuclideanSpace ℝ (Fin n) → EReal := fun w ↦ ((Aθ θ w : ℝ) : EReal)
  have hmfBar_cpc : IsClosedProperConvex mfBar := by
    refine isClosedProperConvex_coe_of_continuous_convexOn
      (hAθ_aff ▸ continuous_const.add (continuous_const.inner continuous_id))
      ⟨convex_univ, fun p _ q _ α β _ _ hαβ ↦ ?_⟩
    rw [hAθ_aff]; simp only [smul_eq_mul, inner_add_right, real_inner_smul_right]
    linear_combination (Aθ θ 0) * hαβ.symm
  have hmfBar_min : ∀ u,
      (mfBar + h) x + ((‖x - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal) ≤
        (mfBar + h) u + ((‖u - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal) := fun u ↦ by
    let Γ := compositeLinearModel h (Aθ θ 0) (gθ θ) 0
    have hmem_res : x ∈ TauCeti.moreauYosidaResolvent Γ τ xc := hu_eq_x ▸
      VariationalAnalysis.proximalOp_mem_moreauYosidaResolvent
        (isProperPotential_compositeLinearModel hh_prop _ _ _)
        (convex_epigraph_compositeLinearModel hh.convex_epigraph _ _ _)
        (lowerSemicontinuous_compositeLinearModel hh.lowerSemicontinuous _ _ _) hτ xc
    have hineq := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτ hmem_res u
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev xc x, norm_sub_rev xc u] at hineq
    rwa [show Γ = mfBar + h from funext fun w ↦ by
      simp only [Γ, compositeLinearModel_apply, Pi.add_apply, mfBar, hAθ_eq θ w]] at hineq
  have hmfPlus_cpc : IsClosedProperConvex
      (fun w ↦ ((max (Aθ θ w) (linearization f (f' x) x w) : ℝ) : EReal)) := by
    rw [hAθ_aff]
    exact isClosedProperConvex_max_affine_linearization f f' (Aθ θ 0) (gθ θ) x
  refine ⟨hAθ_max, hsub_h, hAfPlus_le, hlam,
    isClosedProperConvex_max_affine_linearization f f' cA gA xPrev,
    fun u ↦ max_le (hAf u) (hL₀_le u), hmin, hmfPlus_cpc,
    hmfPlus_le, mfBar, hmfBar_cpc, hAfPlus_le, congrArg (fun r : ℝ ↦ (r : EReal)) hAθ_max,
    hmfBar_min, fun u ↦ max_le_iff.mpr
      ⟨EReal.coe_le_coe_iff.mpr (le_max_left _ _), EReal.coe_le_coe_iff.mpr (le_max_right _ _)⟩⟩

end BundleUpdate

/-! ### U-PB inner-cycle parameters, state recurrences, and cycle predicate -/

section UPBCycleDefs

/-- Scaled stepsize parameter $u_\lambda = \frac{4\lambda [2 M_f^2 + (1 - \chi)\bar{\varepsilon}
L_f]}{(1 - \chi)\bar{\varepsilon}}$ governing inner-cycle contraction of U-PB. -/
def upbUlam (χ εBar Mf Lf lam : ℝ) : ℝ :=
  4 * lam * (2 * Mf ^ 2 + (1 - χ) * εBar * Lf) / ((1 - χ) * εBar)

/-- Definitional unfolding of `upbUlam`. -/
theorem upbUlam_def (χ εBar Mf Lf lam : ℝ) :
    upbUlam χ εBar Mf Lf lam =
      4 * lam * (2 * Mf ^ 2 + (1 - χ) * εBar * Lf) / ((1 - χ) * εBar) := rfl

/-- Nonnegativity of `upbUlam χ εBar Mf Lf lam` when `χ < 1`, `0 < εBar`, `0 ≤ Lf`, `0 ≤ lam`. -/
theorem upbUlam_nonneg {χ εBar Mf Lf lam : ℝ} (hχ1 : χ < 1) (hε : 0 < εBar)
    (hLf : 0 ≤ Lf) (hlam : 0 ≤ lam) : 0 ≤ upbUlam χ εBar Mf Lf lam := by
  rw [upbUlam_def]; have h1χ : 0 < 1 - χ := sub_pos.mpr hχ1; positivity

/-- Strict positivity of `upbUlam χ εBar Mf Lf lam` when `χ < 1`, `0 < εBar`, `0 < Mf`,
`0 ≤ Lf`, and `0 < lam`. -/
theorem upbUlam_pos {χ εBar Mf Lf lam : ℝ} (hχ1 : χ < 1) (hε : 0 < εBar)
    (hMf : 0 < Mf) (hLf : 0 ≤ Lf) (hlam : 0 < lam) : 0 < upbUlam χ εBar Mf Lf lam := by
  rw [upbUlam_def]; have h1χ : 0 < 1 - χ := sub_pos.mpr hχ1; positivity

/-- Inner-cycle geometric contraction factor $\tau = \frac{u_\lambda}{1 + u_\lambda}$ of U-PB. -/
def upbTau (χ εBar Mf Lf lam : ℝ) : ℝ :=
  upbUlam χ εBar Mf Lf lam / (1 + upbUlam χ εBar Mf Lf lam)

/-- Definitional unfolding of `upbTau`. -/
theorem upbTau_def (χ εBar Mf Lf lam : ℝ) :
    upbTau χ εBar Mf Lf lam =
      upbUlam χ εBar Mf Lf lam / (1 + upbUlam χ εBar Mf Lf lam) := rfl

/-- Nonnegativity of `upbTau χ εBar Mf Lf lam` when `0 ≤ upbUlam χ εBar Mf Lf lam`. -/
theorem upbTau_nonneg {χ εBar Mf Lf lam : ℝ} (hu : 0 ≤ upbUlam χ εBar Mf Lf lam) :
    0 ≤ upbTau χ εBar Mf Lf lam := by
  rw [upbTau_def]; positivity

/-- Strict upper bound `upbTau χ εBar Mf Lf lam < 1` when `0 ≤ upbUlam χ εBar Mf Lf lam`. -/
theorem upbTau_lt_one {χ εBar Mf Lf lam : ℝ} (hu : 0 ≤ upbUlam χ εBar Mf Lf lam) :
    upbTau χ εBar Mf Lf lam < 1 := by
  rw [upbTau_def, div_lt_one (by linarith)]; linarith

/-- Complement identity $1 - \tau = \frac{1}{1 + u_\lambda}$ for `upbTau`. -/
theorem one_sub_upbTau {χ εBar Mf Lf lam : ℝ} (hu : 0 ≤ upbUlam χ εBar Mf Lf lam) :
    1 - upbTau χ εBar Mf Lf lam = 1 / (1 + upbUlam χ εBar Mf Lf lam) := by
  rw [upbTau_def]; have hden : 1 + upbUlam χ εBar Mf Lf lam ≠ 0 := by linarith
  field_simp [hden]; ring

/-- Logarithmic complexity factor $B = 8 + 12 \log(1 + \frac{L_f^2 D^2 \overline{N}}{16 M_f^2})$
for U-PB with domain diameter `D` and inner-iteration cap `NBar`. -/
def upbB (Mf Lf D : ℝ) (NBar : ℕ) : ℝ :=
  8 + 12 * Real.log (1 + Lf ^ 2 * D ^ 2 * (NBar : ℝ) / (16 * Mf ^ 2))

/-- Definitional unfolding of `upbB`. -/
theorem upbB_def (Mf Lf D : ℝ) (NBar : ℕ) :
    upbB Mf Lf D NBar =
      8 + 12 * Real.log (1 + Lf ^ 2 * D ^ 2 * (NBar : ℝ) / (16 * Mf ^ 2)) := rfl

/-- Universal lower bound `8 ≤ upbB Mf Lf D NBar`. -/
theorem eight_le_upbB (Mf Lf D : ℝ) (NBar : ℕ) : 8 ≤ upbB Mf Lf D NBar := by
  rw [upbB_def]
  have hnonneg : 0 ≤ Lf ^ 2 * D ^ 2 * (NBar : ℝ) / (16 * Mf ^ 2) := by positivity
  linarith [Real.log_nonneg (show 1 ≤ 1 + Lf ^ 2 * D ^ 2 * (NBar : ℝ) / (16 * Mf ^ 2) by linarith)]

/-- Strict positivity of `upbB Mf Lf D NBar`. -/
theorem upbB_pos (Mf Lf D : ℝ) (NBar : ℕ) : 0 < upbB Mf Lf D NBar :=
  lt_of_lt_of_le (by norm_num) (eight_le_upbB Mf Lf D NBar)

variable {n : ℕ}

/-- Best penalized objective value $\bar{\phi}_k = \min_{0 \le j \le k} \{ \phi(x_j) +
\frac{\chi}{2\lambda} \|x_j - x^c\|^2 \}$ tracked along an inner cycle of U-PB. -/
def phiBar (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (xc : EuclideanSpace ℝ (Fin n)) (lam χ : ℝ)
    (xIter : ℕ → EuclideanSpace ℝ (Fin n)) : ℕ → ℝ
  | 0 => ((f + h) (xIter 0)).toReal + χ / (2 * lam) * ‖xIter 0 - xc‖ ^ 2
  | k + 1 =>
    min (phiBar f h xc lam χ xIter k)
      (((f + h) (xIter (k + 1))).toReal + χ / (2 * lam) * ‖xIter (k + 1) - xc‖ ^ 2)

/-- Definitional unfolding of `phiBar`. -/
theorem phiBar_def (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (xc : EuclideanSpace ℝ (Fin n)) (lam χ : ℝ)
    (xIter : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    phiBar f h xc lam χ xIter k = match k with
      | 0 => ((f + h) (xIter 0)).toReal + χ / (2 * lam) * ‖xIter 0 - xc‖ ^ 2
      | j + 1 =>
        min (phiBar f h xc lam χ xIter j)
          (((f + h) (xIter (j + 1))).toReal + χ / (2 * lam) * ‖xIter (j + 1) - xc‖ ^ 2) := by
  cases k <;> rfl

@[simp, grind =]
theorem phiBar_zero (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (xc : EuclideanSpace ℝ (Fin n)) (lam χ : ℝ)
    (xIter : ℕ → EuclideanSpace ℝ (Fin n)) :
    phiBar f h xc lam χ xIter 0 =
      ((f + h) (xIter 0)).toReal + χ / (2 * lam) * ‖xIter 0 - xc‖ ^ 2 := rfl

@[simp, grind =]
theorem phiBar_succ (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (xc : EuclideanSpace ℝ (Fin n)) (lam χ : ℝ)
    (xIter : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    phiBar f h xc lam χ xIter (k + 1) =
      min (phiBar f h xc lam χ xIter k)
        (((f + h) (xIter (k + 1))).toReal + χ / (2 * lam) * ‖xIter (k + 1) - xc‖ ^ 2) := rfl

/-- Best-point candidate sequence `yIter` tracked in Step 2 of an inner cycle of U-PB. -/
def yIter (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (xc : EuclideanSpace ℝ (Fin n)) (lam χ : ℝ)
    (xIter : ℕ → EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => xIter 0
  | k + 1 => by
    classical
    exact if ((f + h) (xIter (k + 1))).toReal + χ / (2 * lam) * ‖xIter (k + 1) - xc‖ ^ 2 ≤
        phiBar f h xc lam χ xIter k
      then xIter (k + 1)
      else yIter f h xc lam χ xIter k

/-- Definitional unfolding of `yIter`. -/
theorem yIter_def (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (xc : EuclideanSpace ℝ (Fin n)) (lam χ : ℝ)
    (xIter : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    yIter f h xc lam χ xIter k = match k with
      | 0 => xIter 0
      | j + 1 => (by
          classical
          exact if ((f + h) (xIter (j + 1))).toReal + χ / (2 * lam) * ‖xIter (j + 1) - xc‖ ^ 2 ≤
              phiBar f h xc lam χ xIter j
            then xIter (j + 1)
            else yIter f h xc lam χ xIter j) := by
  cases k <;> rfl

@[simp, grind =]
theorem yIter_zero (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (xc : EuclideanSpace ℝ (Fin n)) (lam χ : ℝ)
    (xIter : ℕ → EuclideanSpace ℝ (Fin n)) : yIter f h xc lam χ xIter 0 = xIter 0 := rfl

theorem yIter_succ (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (xc : EuclideanSpace ℝ (Fin n)) (lam χ : ℝ)
    (xIter : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    yIter f h xc lam χ xIter (k + 1) = (by
      classical
      exact if ((f + h) (xIter (k + 1))).toReal + χ / (2 * lam) * ‖xIter (k + 1) - xc‖ ^ 2 ≤
          phiBar f h xc lam χ xIter k
        then xIter (k + 1)
        else yIter f h xc lam χ xIter k) := rfl

/-- At every inner iteration `k`, `phiBar` equals the penalized objective evaluated at `yIter k`. -/
theorem phiBar_eq_eval_yIter (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (xc : EuclideanSpace ℝ (Fin n)) (lam χ : ℝ)
    (xIter : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    phiBar f h xc lam χ xIter k =
      ((f + h) (yIter f h xc lam χ xIter k)).toReal +
        χ / (2 * lam) * ‖yIter f h xc lam χ xIter k - xc‖ ^ 2 := by
  classical
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [phiBar_succ, yIter_succ]
    split_ifs with hle
    · exact min_eq_right hle
    · rw [min_eq_left (le_of_not_ge hle), ih]

/-- At every inner iteration `k`, `yIter k` belongs to `{xIter 0, …, xIter k}` and minimizes
`u ↦ ((f + h) u).toReal + χ / (2 * lam) * ‖u - xc‖^2` over `{xIter 0, …, xIter k}`. -/
theorem yIter_mem_image_and_isMin (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (xc : EuclideanSpace ℝ (Fin n)) (lam χ : ℝ)
    (xIter : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (∃ j ≤ k, yIter f h xc lam χ xIter k = xIter j) ∧
      ∀ j ≤ k,
        ((f + h) (yIter f h xc lam χ xIter k)).toReal +
          χ / (2 * lam) * ‖yIter f h xc lam χ xIter k - xc‖ ^ 2 ≤
        ((f + h) (xIter j)).toReal + χ / (2 * lam) * ‖xIter j - xc‖ ^ 2 := by
  classical
  induction k with
  | zero =>
    exact ⟨⟨0, le_rfl, rfl⟩, fun j hj ↦ by obtain rfl : j = 0 := Nat.le_zero.mp hj; exact le_rfl⟩
  | succ k ih =>
    constructor
    · rw [yIter_succ]
      split_ifs with hle
      · exact ⟨k + 1, le_rfl, rfl⟩
      · obtain ⟨j, hjk, hj_eq⟩ := ih.1; exact ⟨j, Nat.le_succ_of_le hjk, hj_eq⟩
    · intro j hj
      rw [← phiBar_eq_eval_yIter, phiBar_succ]
      rcases Nat.of_le_succ hj with hjk | rfl
      · exact (min_le_left _ _).trans ((phiBar_eq_eval_yIter f h xc lam χ xIter k).trans_le
          (ih.2 j hjk))
      · exact min_le_right _ _

/-- Proximal bundle model value $m_k = (f_k + h)(x_k) + \frac{1}{2\lambda}\|x_k - x^c\|^2$ at inner
iteration `k`. -/
def mVal (h : EuclideanSpace ℝ (Fin n) → EReal)
    (xc : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal)
    (xIter : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) : ℝ :=
  ((fModel k + h) (xIter k)).toReal + ‖xIter k - xc‖ ^ 2 / (2 * lam)

/-- Definitional unfolding of `mVal`. -/
theorem mVal_def (h : EuclideanSpace ℝ (Fin n) → EReal)
    (xc : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal)
    (xIter : ℕ → EuclideanSpace ℝ (Fin n)) :
    mVal h xc lam fModel xIter =
      fun k ↦ ((fModel k + h) (xIter k)).toReal + ‖xIter k - xc‖ ^ 2 / (2 * lam) := rfl

@[simp, grind =]
theorem mVal_apply (h : EuclideanSpace ℝ (Fin n) → EReal)
    (xc : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal)
    (xIter : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    mVal h xc lam fModel xIter k =
      ((fModel k + h) (xIter k)).toReal + ‖xIter k - xc‖ ^ 2 / (2 * lam) := rfl

/-- Optimality gap estimate $t_k = \bar{\phi}_k - m_k$ computed in Step 2 of an inner cycle of
U-PB. -/
def tGap (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (xc : EuclideanSpace ℝ (Fin n)) (lam χ : ℝ)
    (fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal)
    (xIter : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) : ℝ :=
  phiBar f h xc lam χ xIter k - mVal h xc lam fModel xIter k

/-- Definitional unfolding of `tGap`. -/
theorem tGap_def (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (xc : EuclideanSpace ℝ (Fin n)) (lam χ : ℝ)
    (fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal)
    (xIter : ℕ → EuclideanSpace ℝ (Fin n)) :
    tGap f h xc lam χ fModel xIter =
      fun k ↦ phiBar f h xc lam χ xIter k - mVal h xc lam fModel xIter k := rfl

@[simp, grind =]
theorem tGap_apply (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (xc : EuclideanSpace ℝ (Fin n)) (lam χ : ℝ)
    (fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal)
    (xIter : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    tGap f h xc lam χ fModel xIter k =
      phiBar f h xc lam χ xIter k - mVal h xc lam fModel xIter k := rfl

/-- Predicate modeling an inner cycle of U-PB with prox-center `xc ∈ dom h`, stepsize `0 < lam`,
damping `χ ∈ [0, 1)`, tolerance `0 < εBar`, and `m` consecutive null updates (`0 ≤ k < m`)
generating models `fModel 0, …, fModel m` and proximal iterates `xIter 0, …, xIter m`. -/
def IsUPBCycle (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xc : EuclideanSpace ℝ (Fin n)) (lam χ εBar : ℝ) (m : ℕ)
    (fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal)
    (xIter : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  h xc ≠ ⊤ ∧ 0 < lam ∧ 0 ≤ χ ∧ χ < 1 ∧ 0 < εBar ∧
    IsClosedProperConvex (fModel 0) ∧
    (∀ u, ((linearization f (f' xc) xc u : ℝ) : EReal) ≤ fModel 0 u) ∧
    (∀ u, fModel 0 u ≤ f u) ∧
    (∀ k ≤ m, ∀ u,
      (fModel k + h) (xIter k) + ((‖xIter k - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal) ≤
        (fModel k + h) u + ((‖u - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal)) ∧
    ∀ k < m,
      (1 - χ) * εBar / 2 < tGap f h xc lam χ fModel xIter k ∧
        IsBundleUpdate f h f' xc (xIter k) (fModel k) (fModel (k + 1)) lam

/-- Definitional unfolding of `IsUPBCycle`. -/
theorem isUPBCycle_def (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xc : EuclideanSpace ℝ (Fin n)) (lam χ εBar : ℝ) (m : ℕ)
    (fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal)
    (xIter : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsUPBCycle f h f' xc lam χ εBar m fModel xIter =
      (h xc ≠ ⊤ ∧ 0 < lam ∧ 0 ≤ χ ∧ χ < 1 ∧ 0 < εBar ∧
        IsClosedProperConvex (fModel 0) ∧
        (∀ u, ((linearization f (f' xc) xc u : ℝ) : EReal) ≤ fModel 0 u) ∧
        (∀ u, fModel 0 u ≤ f u) ∧
        (∀ k ≤ m, ∀ u,
          (fModel k + h) (xIter k) + ((‖xIter k - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal) ≤
            (fModel k + h) u + ((‖u - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal)) ∧
        ∀ k < m,
          (1 - χ) * εBar / 2 < tGap f h xc lam χ fModel xIter k ∧
            IsBundleUpdate f h f' xc (xIter k) (fModel k) (fModel (k + 1)) lam) := rfl

@[simp, grind =]
theorem isUPBCycle_iff {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xc : EuclideanSpace ℝ (Fin n)} {lam χ εBar : ℝ} {m : ℕ}
    {fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {xIter : ℕ → EuclideanSpace ℝ (Fin n)} :
    IsUPBCycle f h f' xc lam χ εBar m fModel xIter ↔
      h xc ≠ ⊤ ∧ 0 < lam ∧ 0 ≤ χ ∧ χ < 1 ∧ 0 < εBar ∧
        IsClosedProperConvex (fModel 0) ∧
        (∀ u, ((linearization f (f' xc) xc u : ℝ) : EReal) ≤ fModel 0 u) ∧
        (∀ u, fModel 0 u ≤ f u) ∧
        (∀ k ≤ m, ∀ u,
          (fModel k + h) (xIter k) + ((‖xIter k - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal) ≤
            (fModel k + h) u + ((‖u - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal)) ∧
        ∀ k < m,
          (1 - χ) * εBar / 2 < tGap f h xc lam χ fModel xIter k ∧
            IsBundleUpdate f h f' xc (xIter k) (fModel k) (fModel (k + 1)) lam := Iff.rfl

/-- Prox-center domain projection from `IsUPBCycle`. -/
theorem IsUPBCycle.xc_ne_top {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xc : EuclideanSpace ℝ (Fin n)} {lam χ εBar : ℝ} {m : ℕ}
    {fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {xIter : ℕ → EuclideanSpace ℝ (Fin n)}
    (hcyc : IsUPBCycle f h f' xc lam χ εBar m fModel xIter) : h xc ≠ ⊤ := hcyc.1

/-- Stepsize positivity projection from `IsUPBCycle`. -/
theorem IsUPBCycle.lam_pos {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xc : EuclideanSpace ℝ (Fin n)} {lam χ εBar : ℝ} {m : ℕ}
    {fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {xIter : ℕ → EuclideanSpace ℝ (Fin n)}
    (hcyc : IsUPBCycle f h f' xc lam χ εBar m fModel xIter) : 0 < lam := hcyc.2.1

/-- Damping nonnegativity projection from `IsUPBCycle`. -/
theorem IsUPBCycle.chi_nonneg {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xc : EuclideanSpace ℝ (Fin n)} {lam χ εBar : ℝ} {m : ℕ}
    {fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {xIter : ℕ → EuclideanSpace ℝ (Fin n)}
    (hcyc : IsUPBCycle f h f' xc lam χ εBar m fModel xIter) : 0 ≤ χ := hcyc.2.2.1

/-- Damping strict upper-bound projection from `IsUPBCycle`. -/
theorem IsUPBCycle.chi_lt_one {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xc : EuclideanSpace ℝ (Fin n)} {lam χ εBar : ℝ} {m : ℕ}
    {fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {xIter : ℕ → EuclideanSpace ℝ (Fin n)}
    (hcyc : IsUPBCycle f h f' xc lam χ εBar m fModel xIter) : χ < 1 := hcyc.2.2.2.1

/-- Tolerance positivity projection from `IsUPBCycle`. -/
theorem IsUPBCycle.epsBar_pos {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xc : EuclideanSpace ℝ (Fin n)} {lam χ εBar : ℝ} {m : ℕ}
    {fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {xIter : ℕ → EuclideanSpace ℝ (Fin n)}
    (hcyc : IsUPBCycle f h f' xc lam χ εBar m fModel xIter) : 0 < εBar := hcyc.2.2.2.2.1

/-- Initial linearization lower bound projection from `IsUPBCycle`. -/
theorem IsUPBCycle.linearization_le_zero {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xc : EuclideanSpace ℝ (Fin n)} {lam χ εBar : ℝ} {m : ℕ}
    {fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {xIter : ℕ → EuclideanSpace ℝ (Fin n)}
    (hcyc : IsUPBCycle f h f' xc lam χ εBar m fModel xIter) (u : EuclideanSpace ℝ (Fin n)) :
    ((linearization f (f' xc) xc u : ℝ) : EReal) ≤ fModel 0 u := hcyc.2.2.2.2.2.2.1 u

/-- Null-step bundle-update projection from `IsUPBCycle`. -/
theorem IsUPBCycle.null_isBundleUpdate {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xc : EuclideanSpace ℝ (Fin n)} {lam χ εBar : ℝ} {m : ℕ}
    {fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {xIter : ℕ → EuclideanSpace ℝ (Fin n)}
    (hcyc : IsUPBCycle f h f' xc lam χ εBar m fModel xIter) {k : ℕ} (hk : k < m) :
    IsBundleUpdate f h f' xc (xIter k) (fModel k) (fModel (k + 1)) lam :=
  (hcyc.2.2.2.2.2.2.2.2.2 k hk).2

/-- Prefix restriction of an `IsUPBCycle` of length `m` to any `k ≤ m`. -/
theorem IsUPBCycle.take {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xc : EuclideanSpace ℝ (Fin n)} {lam χ εBar : ℝ} {m k : ℕ}
    {fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {xIter : ℕ → EuclideanSpace ℝ (Fin n)}
    (hcyc : IsUPBCycle f h f' xc lam χ εBar m fModel xIter) (hk : k ≤ m) :
    IsUPBCycle f h f' xc lam χ εBar k fModel xIter :=
  ⟨hcyc.1, hcyc.2.1, hcyc.2.2.1, hcyc.2.2.2.1, hcyc.2.2.2.2.1, hcyc.2.2.2.2.2.1,
    hcyc.2.2.2.2.2.2.1, hcyc.2.2.2.2.2.2.2.1,
    fun j hj ↦ hcyc.2.2.2.2.2.2.2.2.1 j (hj.trans hk),
    fun j hj ↦ hcyc.2.2.2.2.2.2.2.2.2 j (lt_of_lt_of_le hj hk)⟩

/-- Along any `IsUPBCycle`, every model `fModel k` (`k ≤ m`) is closed, proper, convex, and
minorizes `f`. -/
theorem IsUPBCycle.isClosedProperConvex_and_le {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xc : EuclideanSpace ℝ (Fin n)} {lam χ εBar : ℝ} {m : ℕ}
    {fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {xIter : ℕ → EuclideanSpace ℝ (Fin n)}
    (hcyc : IsUPBCycle f h f' xc lam χ εBar m fModel xIter) {k : ℕ} (hk : k ≤ m) :
    IsClosedProperConvex (fModel k) ∧ ∀ u, fModel k u ≤ f u := by
  cases k with
  | zero => exact ⟨hcyc.2.2.2.2.2.1, hcyc.2.2.2.2.2.2.2.1⟩
  | succ j =>
    have hbu := (hcyc.2.2.2.2.2.2.2.2.2 j (Nat.lt_of_succ_le hk)).2
    exact ⟨hbu.2.2.2.2.1, hbu.2.2.2.2.2.1⟩

/-- Under `IsSubgradOracleOn f h f'`, every iterate `xIter k` (`k ≤ m`) of an `IsUPBCycle` lies in
`dom h`. -/
theorem IsUPBCycle.xIter_ne_top {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (horacle : IsSubgradOracleOn f h f')
    {xc : EuclideanSpace ℝ (Fin n)} {lam χ εBar : ℝ} {m : ℕ}
    {fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {xIter : ℕ → EuclideanSpace ℝ (Fin n)}
    (hcyc : IsUPBCycle f h f' xc lam χ εBar m fModel xIter) {k : ℕ} (hk : k ≤ m) :
    h (xIter k) ≠ ⊤ := by
  obtain ⟨hmf_cpc, hmf_le⟩ := hcyc.isClosedProperConvex_and_le hk
  have hxc_rhs : (fModel k + h) xc + ((‖xc - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal) ≠ ⊤ :=
    EReal.add_ne_top
      (EReal.add_ne_top (ne_top_of_le_ne_top (horacle.2.2.1 hcyc.1) (hmf_le xc)) hcyc.1)
      (EReal.coe_ne_top _)
  have hxk_lhs := ne_top_of_le_ne_top hxc_rhs (hcyc.2.2.2.2.2.2.2.2.1 k hk xc)
  intro htop; apply hxk_lhs
  simp only [Pi.add_apply, htop, EReal.add_top_of_ne_bot (hmf_cpc.ne_bot _), EReal.top_add_coe]

/-- Under `IsSubgradOracleOn f h f'`, every best-point candidate `yIter ... k` (`k ≤ m`) of an
`IsUPBCycle` lies in `dom h`. -/
theorem IsUPBCycle.yIter_ne_top {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (horacle : IsSubgradOracleOn f h f')
    {xc : EuclideanSpace ℝ (Fin n)} {lam χ εBar : ℝ} {m : ℕ}
    {fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {xIter : ℕ → EuclideanSpace ℝ (Fin n)}
    (hcyc : IsUPBCycle f h f' xc lam χ εBar m fModel xIter) {k : ℕ} (hk : k ≤ m) :
    h (yIter f h xc lam χ xIter k) ≠ ⊤ := by
  obtain ⟨j, hjk, hj_eq⟩ := (yIter_mem_image_and_isMin f h xc lam χ xIter k).1
  exact hj_eq ▸ hcyc.xIter_ne_top horacle (hjk.trans hk)

end UPBCycleDefs

/-! ### Compact-model aggregation and geometric gap contraction -/

section CycleContraction

variable {n : ℕ}

/-- **Compact-model aggregation along a null step.** For every null iteration `k < m` of an
`IsUPBCycle` under `IsSubgradOracleOn f h f'`, there exists a closed proper convex minorant
`fBar ≤ f` such that `fBar + h` is `(intrinsicConvexity h)`-strongly convex, `fBar (xIter k) =
fModel k (xIter k)`, `xIter k` minimizes `(fBar + h) u + ‖u - xc‖^2 / (2 * lam)`, and for every
`τ ∈ [0, 1]` and `u ∈ dom h`, the convex combination of `(fBar + h) u` and
`linearization f (f' (xIter k)) (xIter k) u + h u` minorizes
`(fModel (k + 1) + h) u ≤ (f + h) u`. -/
theorem exists_compactModel_of_isUPBCycle {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (horacle : IsSubgradOracleOn f h f')
    {xc : EuclideanSpace ℝ (Fin n)} {lam χ εBar : ℝ} {m : ℕ}
    {fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {xIter : ℕ → EuclideanSpace ℝ (Fin n)}
    (hcyc : IsUPBCycle f h f' xc lam χ εBar m fModel xIter) {k : ℕ} (hk : k < m) :
    ∃ fBar : EuclideanSpace ℝ (Fin n) → EReal,
      IsClosedProperConvex fBar ∧
      (∀ u, fBar u ≤ f u) ∧
      IsClosedProperStronglyConvex (intrinsicConvexity h) (fBar + h) ∧
      fBar (xIter k) = fModel k (xIter k) ∧
      (∀ u, (fBar + h) (xIter k) + ((‖xIter k - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal) ≤
        (fBar + h) u + ((‖u - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal)) ∧
      (∀ u, (fModel (k + 1) + h) u ≤ (f + h) u) ∧
      ∀ ⦃τ : ℝ⦄, 0 ≤ τ → τ ≤ 1 → ∀ ⦃u : EuclideanSpace ℝ (Fin n)⦄, h u ≠ ⊤ →
        τ * ((fBar + h) u).toReal +
          (1 - τ) * (linearization f (f' (xIter k)) (xIter k) u + (h u).toReal) ≤
            ((fModel (k + 1) + h) u).toReal ∧
          ((fModel (k + 1) + h) u).toReal ≤ ((f + h) u).toReal := by
  obtain ⟨hmfPlus_cpc, hmfPlus_le, fBar, hfBar_cpc, hfBar_le, hfBar_eq, hfBar_min, hmax_le⟩ :=
    (hcyc.2.2.2.2.2.2.2.2.2 k hk).2.2.2.2.2
  have hsum_sc : IsClosedProperStronglyConvex (intrinsicConvexity h) (fBar + h) := by
    simpa only [zero_add] using (isClosedProperStronglyConvex_zero_iff.mpr hfBar_cpc).add
      horacle.2.1.isClosedProperStronglyConvex_intrinsicConvexity
      ⟨xc, ne_top_of_le_ne_top (horacle.2.2.1 hcyc.1) (hfBar_le xc), hcyc.1⟩
  refine ⟨fBar, hfBar_cpc, hfBar_le, hsum_sc, hfBar_eq, hfBar_min,
    fun u ↦ add_le_add_left (hmfPlus_le u) (h u), fun τ hτ0 hτ1 u hu ↦ ?_⟩
  have hu_f : f u ≠ ⊤ := horacle.2.2.1 hu
  have hu_fBar : fBar u ≠ ⊤ := ne_top_of_le_ne_top hu_f (hfBar_le u)
  have hu_plus : fModel (k + 1) u ≠ ⊤ := ne_top_of_le_ne_top hu_f (hmfPlus_le u)
  obtain ⟨hmax1, hmax2⟩ := max_le_iff.mp (hmax_le u)
  have hbar_real := EReal.toReal_le_toReal hmax1 (hfBar_cpc.ne_bot u) hu_plus
  have hlin_real : linearization f (f' (xIter k)) (xIter k) u ≤ (fModel (k + 1) u).toReal := by
    rwa [← EReal.coe_toReal hu_plus (hmfPlus_cpc.ne_bot u), EReal.coe_le_coe_iff] at hmax2
  have hplus_real := EReal.toReal_le_toReal (hmfPlus_le u) (hmfPlus_cpc.ne_bot u) hu_f
  simp only [Pi.add_apply]
  rw [EReal.toReal_add hu_fBar (hfBar_cpc.ne_bot u) hu (horacle.2.1.ne_bot u),
    EReal.toReal_add hu_plus (hmfPlus_cpc.ne_bot u) hu (horacle.2.1.ne_bot u),
    EReal.toReal_add hu_f (horacle.1.ne_bot u) hu (horacle.2.1.ne_bot u)]
  refine ⟨?_, by linarith⟩
  have h1 := mul_le_mul_of_nonneg_left (add_le_add_left hbar_real (h u).toReal) hτ0
  have h2 := mul_le_mul_of_nonneg_left (add_le_add_left hlin_real (h u).toReal) (sub_nonneg.mpr hτ1)
  linarith

/-- **Quadratic growth of the compact model `fBar + h`.** Whenever `fBar` is closed proper convex
with `fBar ≤ f`, `fBar (xIter k) = fModel k (xIter k)`, and `xIter k` minimizes
`(fBar + h) w + ‖w - xc‖^2 / (2 * lam)`, every `u ∈ dom h` satisfies
`mVal h xc lam fModel xIter k + ‖u - xIter k‖^2 / (2 * lam) ≤ ((fBar + h) u).toReal +
‖u - xc‖^2 / (2 * lam)`. -/
theorem mVal_add_norm_sq_le_of_fBar {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (horacle : IsSubgradOracleOn f h f')
    {xc : EuclideanSpace ℝ (Fin n)} {lam : ℝ} (hlam : 0 < lam)
    {fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {xIter : ℕ → EuclideanSpace ℝ (Fin n)} {k : ℕ}
    {fBar : EuclideanSpace ℝ (Fin n) → EReal}
    (hfBar_cpc : IsClosedProperConvex fBar) (hfBar_le : ∀ w, fBar w ≤ f w)
    (hfBar_eq : fBar (xIter k) = fModel k (xIter k))
    (hfBar_min : ∀ w, (fBar + h) (xIter k) + ((‖xIter k - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal) ≤
      (fBar + h) w + ((‖w - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal))
    {u : EuclideanSpace ℝ (Fin n)} (hu : h u ≠ ⊤) :
    mVal h xc lam fModel xIter k + ‖u - xIter k‖ ^ 2 / (2 * lam) ≤
      ((fBar + h) u).toReal + ‖u - xc‖ ^ 2 / (2 * lam) := by
  have hu_fBar : fBar u ≠ ⊤ := ne_top_of_le_ne_top (horacle.2.2.1 hu) (hfBar_le u)
  have hsum_cpc := hfBar_cpc.add horacle.2.1 ⟨u, hu_fBar, hu⟩
  have hqg := le_add_norm_sq_of_forall_le hsum_cpc.ne_bot hsum_cpc.convex_epigraph hlam hfBar_min
    (EReal.add_ne_top hu_fBar hu)
  rwa [show ((fBar + h) (xIter k)).toReal + ‖xIter k - xc‖ ^ 2 / (2 * lam) =
      mVal h xc lam fModel xIter k by simp only [mVal_apply, Pi.add_apply, hfBar_eq]] at hqg

/-- Across any null step `k < m` of an `IsUPBCycle`, the model proximal value increases by at least
`‖xIter (k + 1) - xIter k‖^2 / (2 * lam)`. -/
theorem mVal_add_norm_sq_le_succ {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (horacle : IsSubgradOracleOn f h f')
    {xc : EuclideanSpace ℝ (Fin n)} {lam χ εBar : ℝ} {m : ℕ}
    {fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {xIter : ℕ → EuclideanSpace ℝ (Fin n)}
    (hcyc : IsUPBCycle f h f' xc lam χ εBar m fModel xIter) {k : ℕ} (hk : k < m) :
    mVal h xc lam fModel xIter k + ‖xIter (k + 1) - xIter k‖ ^ 2 / (2 * lam) ≤
      mVal h xc lam fModel xIter (k + 1) := by
  obtain ⟨fBar, hfBar_cpc, hfBar_le, -, hfBar_eq, hfBar_min, -, hcomb⟩ :=
    exists_compactModel_of_isUPBCycle horacle hcyc hk
  have hxk1 : h (xIter (k + 1)) ≠ ⊤ := hcyc.xIter_ne_top horacle (Nat.succ_le_of_lt hk)
  have hqg := mVal_add_norm_sq_le_of_fBar horacle hcyc.2.1 hfBar_cpc hfBar_le hfBar_eq hfBar_min
    hxk1
  have hbar_le := (hcomb zero_le_one le_rfl hxk1).1
  simp only [one_mul, sub_self, zero_mul, add_zero] at hbar_le
  rw [mVal_apply h xc lam fModel xIter (k + 1)]; linarith

/-- Across any null step `k < m` of an `IsUPBCycle`, the optimality gap `tGap` decreases by at
least `‖xIter (k + 1) - xIter k‖^2 / (2 * lam)`. -/
theorem tGap_succ_le_sub_norm_sq {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (horacle : IsSubgradOracleOn f h f')
    {xc : EuclideanSpace ℝ (Fin n)} {lam χ εBar : ℝ} {m : ℕ}
    {fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {xIter : ℕ → EuclideanSpace ℝ (Fin n)}
    (hcyc : IsUPBCycle f h f' xc lam χ εBar m fModel xIter) {k : ℕ} (hk : k < m) :
    tGap f h xc lam χ fModel xIter (k + 1) ≤
      tGap f h xc lam χ fModel xIter k - ‖xIter (k + 1) - xIter k‖ ^ 2 / (2 * lam) := by
  have hm := mVal_add_norm_sq_le_succ horacle hcyc hk
  have hphi : phiBar f h xc lam χ xIter (k + 1) ≤ phiBar f h xc lam χ xIter k := min_le_left _ _
  simp only [tGap_apply]; linarith

/-- **One-step proximal model-value recurrence.** For every null step `k < m` of an `IsUPBCycle`
under `IsSubgradOracleOn f h f'` and `IsHybridOracleOn h f' Mf Lf`, with
`τ = upbTau χ εBar Mf Lf lam`,
`(1 - τ) * (((f + h) (xIter (k + 1))).toReal + ‖xIter (k + 1) - xc‖^2 / (2 * lam)) -
(1 - τ) * ((1 - χ) * εBar / 4) ≤ mVal (k + 1) - τ * mVal k`. -/
theorem mVal_succ_sub_upbTau_mul_ge {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Mf Lf : ℝ}
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    {xc : EuclideanSpace ℝ (Fin n)} {lam χ εBar : ℝ} {m : ℕ}
    {fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {xIter : ℕ → EuclideanSpace ℝ (Fin n)}
    (hcyc : IsUPBCycle f h f' xc lam χ εBar m fModel xIter) {k : ℕ} (hk : k < m) :
    (1 - upbTau χ εBar Mf Lf lam) *
        (((f + h) (xIter (k + 1))).toReal + ‖xIter (k + 1) - xc‖ ^ 2 / (2 * lam)) -
      (1 - upbTau χ εBar Mf Lf lam) * ((1 - χ) * εBar / 4) ≤
        mVal h xc lam fModel xIter (k + 1) -
          upbTau χ εBar Mf Lf lam * mVal h xc lam fModel xIter k := by
  have hlam : 0 < lam := hcyc.2.1
  have hχ1 : χ < 1 := hcyc.2.2.2.1
  have hεBar : 0 < εBar := hcyc.2.2.2.2.1
  have h1χ : 0 < 1 - χ := sub_pos.mpr hχ1
  let ε : ℝ := (1 - χ) * εBar / 2
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hu_nonneg : 0 ≤ upbUlam χ εBar Mf Lf lam := upbUlam_nonneg hχ1 hεBar hhyb.2.1 hlam.le
  let τ : ℝ := upbTau χ εBar Mf Lf lam
  have hτ0 : 0 ≤ τ := upbTau_nonneg hu_nonneg
  have hτ1 : τ < 1 := upbTau_lt_one hu_nonneg
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ1
  obtain ⟨fBar, hfBar_cpc, hfBar_le, -, hfBar_eq, hfBar_min, -, hcomb⟩ :=
    exists_compactModel_of_isUPBCycle horacle hcyc hk
  have hxk : h (xIter k) ≠ ⊤ := hcyc.xIter_ne_top horacle hk.le
  have hxk1 : h (xIter (k + 1)) ≠ ⊤ := hcyc.xIter_ne_top horacle (Nat.succ_le_of_lt hk)
  have hqg := mVal_add_norm_sq_le_of_fBar horacle hlam hfBar_cpc hfBar_le hfBar_eq hfBar_min hxk1
  have hstep1 : (1 - τ) *
        (linearization f (f' (xIter k)) (xIter k) (xIter (k + 1)) + (h (xIter (k + 1))).toReal +
          ‖xIter (k + 1) - xc‖ ^ 2 / (2 * lam)) +
      τ * (mVal h xc lam fModel xIter k + ‖xIter (k + 1) - xIter k‖ ^ 2 / (2 * lam)) ≤
        mVal h xc lam fModel xIter (k + 1) := by
    have hc := (hcomb hτ0 hτ1.le hxk1).1
    have hmul_qg := mul_le_mul_of_nonneg_left hqg hτ0
    rw [mVal_apply h xc lam fModel xIter (k + 1)]; linarith
  have htau_ratio : (1 - τ) * (Lf / 2 + 2 * Mf ^ 2 / ε) ≤ τ / (2 * lam) := by
    have hident : τ / (2 * lam) = (1 - τ) * (2 * Lf + 2 * Mf ^ 2 / ε) := by
      dsimp only [τ, ε]; rw [one_sub_upbTau hu_nonneg, upbTau_def, upbUlam_def]
      have hden1 : 1 + 4 * lam * (2 * Mf ^ 2 + (1 - χ) * εBar * Lf) / ((1 - χ) * εBar) ≠ 0 := by
        rw [← upbUlam_def]; linarith
      field_simp [hlam.ne', h1χ.ne', hεBar.ne', hden1]; ring
    rw [hident]; exact mul_le_mul_of_nonneg_left (by linarith [hhyb.2.1]) h1τ.le
  let Δ : ℝ := ‖xIter (k + 1) - xIter k‖
  have hquad_tau : (1 - τ) * (Lf / 2 + 2 * Mf ^ 2 / ε) * Δ ^ 2 ≤ τ * (Δ ^ 2 / (2 * lam)) := by
    have hmul := mul_le_mul_of_nonneg_right htau_ratio (sq_nonneg Δ)
    linarith [show (τ / (2 * lam)) * Δ ^ 2 = τ * (Δ ^ 2 / (2 * lam)) by ring]
  have hhyb_ineq := toReal_sub_linearization_le_of_isHybridOracleOn horacle hhyb hxk1 hxk
  have hfhk1 : ((f + h) (xIter (k + 1))).toReal =
      (f (xIter (k + 1))).toReal + (h (xIter (k + 1))).toReal :=
    EReal.toReal_add (horacle.2.2.1 hxk1) (horacle.1.ne_bot _) hxk1 (horacle.2.1.ne_bot _)
  have hyoung : -(ε / 2) ≤ (2 * Mf ^ 2 / ε) * Δ ^ 2 - 2 * Mf * Δ := by
    have hexp : ((2 * Mf ^ 2 / ε) * Δ ^ 2 - 2 * Mf * Δ) + ε / 2 =
        (2 * Mf * Δ - ε) ^ 2 / (2 * ε) := by field_simp [hε.ne']; ring
    linarith [show 0 ≤ (2 * Mf * Δ - ε) ^ 2 / (2 * ε) by positivity]
  have hmul_inner := mul_le_mul_of_nonneg_left
    (show (((f + h) (xIter (k + 1))).toReal + ‖xIter (k + 1) - xc‖ ^ 2 / (2 * lam)) -
        (1 - χ) * εBar / 4 ≤
        linearization f (f' (xIter k)) (xIter k) (xIter (k + 1)) + (h (xIter (k + 1))).toReal +
          ‖xIter (k + 1) - xc‖ ^ 2 / (2 * lam) + (Lf / 2 + 2 * Mf ^ 2 / ε) * Δ ^ 2 by
      have hε_half : ε / 2 = (1 - χ) * εBar / 4 := by dsimp only [ε]; ring
      dsimp only [Δ] at hyoung ⊢; linarith) h1τ.le
  dsimp only [τ, Δ] at hstep1 hquad_tau hmul_inner; linarith

/-- **Geometric contraction of shifted optimality gaps.** For every step `k ≤ m` of an `IsUPBCycle`
under `IsSubgradOracleOn f h f'` and `IsHybridOracleOn h f' Mf Lf`,
`tGap k - (1 - χ) * εBar / 4 ≤ (upbTau χ εBar Mf Lf lam) ^ k * (tGap 0 - (1 - χ) * εBar / 4)`. -/
theorem tGap_sub_le_upbTau_pow_mul {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Mf Lf : ℝ}
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    {xc : EuclideanSpace ℝ (Fin n)} {lam χ εBar : ℝ} {m : ℕ}
    {fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {xIter : ℕ → EuclideanSpace ℝ (Fin n)}
    (hcyc : IsUPBCycle f h f' xc lam χ εBar m fModel xIter) {k : ℕ} (hk : k ≤ m) :
    tGap f h xc lam χ fModel xIter k - (1 - χ) * εBar / 4 ≤
      (upbTau χ εBar Mf Lf lam) ^ k *
        (tGap f h xc lam χ fModel xIter 0 - (1 - χ) * εBar / 4) := by
  let τ : ℝ := upbTau χ εBar Mf Lf lam
  have hu_nonneg : 0 ≤ upbUlam χ εBar Mf Lf lam :=
    upbUlam_nonneg hcyc.2.2.2.1 hcyc.2.2.2.2.1 hhyb.2.1 hcyc.2.1.le
  have hτ0 : 0 ≤ τ := upbTau_nonneg hu_nonneg
  have hτ1 : τ < 1 := upbTau_lt_one hu_nonneg
  induction k with
  | zero => simp
  | succ l ih =>
    have hl_lt : l < m := Nat.lt_of_succ_le hk
    have hm_rec := mVal_succ_sub_upbTau_mul_ge horacle hhyb hcyc hl_lt
    have hphi1 : phiBar f h xc lam χ xIter (l + 1) ≤ phiBar f h xc lam χ xIter l := min_le_left _ _
    have hphi2 : phiBar f h xc lam χ xIter (l + 1) ≤
        ((f + h) (xIter (l + 1))).toReal + ‖xIter (l + 1) - xc‖ ^ 2 / (2 * lam) := by
      refine (min_le_right _ _).trans (add_le_add_right ?_ _)
      have h1 := mul_le_mul_of_nonneg_right hcyc.2.2.2.1.le (sq_nonneg ‖xIter (l + 1) - xc‖)
      calc χ / (2 * lam) * ‖xIter (l + 1) - xc‖ ^ 2
          = (χ * ‖xIter (l + 1) - xc‖ ^ 2) / (2 * lam) := by ring
        _ ≤ (1 * ‖xIter (l + 1) - xc‖ ^ 2) / (2 * lam) :=
          div_le_div_of_nonneg_right h1 (by linarith [hcyc.2.1])
        _ = ‖xIter (l + 1) - xc‖ ^ 2 / (2 * lam) := by ring
    have hphi_comb : phiBar f h xc lam χ xIter (l + 1) - τ * phiBar f h xc lam χ xIter l ≤
        (1 - τ) * (((f + h) (xIter (l + 1))).toReal + ‖xIter (l + 1) - xc‖ ^ 2 / (2 * lam)) := by
      have h1 := mul_le_mul_of_nonneg_left hphi1 hτ0
      have h2 := mul_le_mul_of_nonneg_left hphi2 (sub_nonneg.mpr hτ1.le)
      linarith
    have hstep : tGap f h xc lam χ fModel xIter (l + 1) - (1 - χ) * εBar / 4 ≤
        τ * (tGap f h xc lam χ fModel xIter l - (1 - χ) * εBar / 4) := by
      simp only [tGap_apply]; dsimp only [τ] at hphi_comb ⊢; linarith
    calc tGap f h xc lam χ fModel xIter (l + 1) - (1 - χ) * εBar / 4
        ≤ τ * (tGap f h xc lam χ fModel xIter l - (1 - χ) * εBar / 4) := hstep
      _ ≤ τ * (τ ^ l * (tGap f h xc lam χ fModel xIter 0 - (1 - χ) * εBar / 4)) :=
        mul_le_mul_of_nonneg_left (ih hl_lt.le) hτ0
      _ = τ ^ (l + 1) * (tGap f h xc lam χ fModel xIter 0 - (1 - χ) * εBar / 4) := by
        rw [pow_succ']; ring

/-- **Shifted global-index form of `tGap_sub_le_upbTau_pow_mul`** for a cycle starting at global
iteration index `i` and evaluated at `j ≥ i` (`j - i ≤ m`). -/
theorem tGap_shift_sub_le_upbTau_pow_mul {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Mf Lf : ℝ}
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    {xc : EuclideanSpace ℝ (Fin n)} {lam χ εBar : ℝ} {i j m : ℕ} (hjm : j - i ≤ m)
    {fSeq : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hcyc : IsUPBCycle f h f' xc lam χ εBar m (fun k ↦ fSeq (i + k)) (fun k ↦ xSeq (i + k))) :
    tGap f h xc lam χ (fun k ↦ fSeq (i + k)) (fun k ↦ xSeq (i + k)) (j - i) -
        (1 - χ) * εBar / 4 ≤
      (upbTau χ εBar Mf Lf lam) ^ (j - i) *
        (tGap f h xc lam χ (fun k ↦ fSeq (i + k)) (fun k ↦ xSeq (i + k)) 0 -
          (1 - χ) * εBar / 4) :=
  tGap_sub_le_upbTau_pow_mul horacle hhyb hcyc hjm

end CycleContraction

end Papers.arxiv_2407_10073

end

end
