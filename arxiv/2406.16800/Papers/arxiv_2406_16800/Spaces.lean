module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bobrowski, Elżbieta Ratajczyk, "From
   snapping-out Brownian motions to Walsh’s spider processes on star-like graphs",
   arXiv:2406.16800, https://arxiv.org/abs/2406.16800, DOI: https://doi.org/10.4171/dm/1020.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.CosineFamily
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Topology.WedgeSum

import PaperLib.Analysis.Semigroups.Feller
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# State Spaces, Isometries, Walsh Projections, and Basic Cosine Families

Topological state spaces, Banach function spaces, isometric identifications, restriction and
Walsh projection operators, and the basic and Cartesian-product cosine families for snapping-out
Brownian motions converging to Walsh's spider processes on star-like graphs $K_{1,k}$.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2406.16800»`:

* `RayUnion`, `StarGraph`, `rayToStarGraph`, `rayToStarGraph_surjective`.
* `continuous_ennreal_iff`, `mkHalfLine`, `continuous_ereal_iff`, `mkEReal`,
  `tendsto_deriv_atTop_zero_of_contDiffOn`, `tendsto_deriv_atBot_zero_of_contDiff`.
* `FkSpace`, `GkSpace`, `F0Submodule`, `starGraphSubmodule`, `rayContinuousEquivFk`,
  `starGraphToRayContinuous`, `starGraphContinuousEquivF0`.
* `restrictEReal`, `restrictionOp`, `walshProj`, `walshProjVec`.
* `translateEReal`, `basicCosineFamily`, `basicCosineFamily_hasUniformBound`, `laplacianEReal`,
  `basicCosineFamily_generator_eq`, `productCosineFamily`, `productCosineFamily_hasUniformBound`,
  `mem_productCosineFamily_domain_iff`, `productCosineFamily_generator_apply`.

## Source correspondence

`fromsotows.tex` (`arXiv:2406.16800`):
* Section 1.1: $S_k$ (`RayUnion`), $\mathfrak{F}_k$ (`FkSpace`), $C(S_k) \cong \mathfrak{F}_k$
  (`rayContinuousEquivFk`).
* Section 1.2: $K_{1,k}$ (`StarGraph`), $\mathfrak{F}_k^0$ (`F0Submodule`), $C(K_{1,k}) \cong
  \mathfrak{F}_k^0$ (`starGraphContinuousEquivF0`).
* Section 4.3: $C([-\infty, \infty])$ (`C(EReal, ℝ)`), basic cosine family (`basicCosineFamily`)
  with generator $f \mapsto f''$ (`laplacianEReal`, `basicCosineFamily_generator_eq`).
* Section 4.4: $\mathfrak{G}_k$ (`GkSpace`), Cartesian product cosine family $C_D$
  (`productCosineFamily`), restriction $R : \mathfrak{G}_k \to \mathfrak{F}_k$ (`restrictionOp`).
* Section 5: Walsh projection $\Pi$ (`walshProj`, `walshProjVec`).

-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology BigOperators
open Filter Set MeasureTheory Semigroups TauCeti TauCeti.Semigroups

namespace Papers.arxiv_2406_16800

/-! ### 1. Compact state spaces $S_k$ and $K_{1,k}$ -/

section StateSpaces

/-- Disjoint union of $k$ closed half-lines $S_k = \bigcup_{i \in \mathrm{Fin}\,k} (\{i\} \times
[0, \infty])$, modeled canonically as `Fin k × ℝ≥0∞`. -/
abbrev RayUnion (k : ℕ) : Type := Fin k × ℝ≥0∞

/-- Infinite star-like metric graph $K_{1,k}$ obtained by gluing the origin `0` of $k$ copies of
`[0, \infty]`, modeled canonically as `TauCeti.WedgeSum`. -/
abbrev StarGraph (k : ℕ) : Type :=
  TauCeti.WedgeSum (fun _ : Fin k ↦ (0 : ℝ≥0∞))

/-- Compactness of the star-like graph `StarGraph k`. -/
scoped instance instCompactSpaceStarGraph (k : ℕ) : CompactSpace (StarGraph k) :=
  Function.Surjective.compactSpace
    WedgeSum.isQuotientMap_sumElim.continuous WedgeSum.isQuotientMap_sumElim.surjective

/-- Quotient projection `S_k → K_{1,k}` gluing all edge origins `(i, 0)` to the center. -/
def rayToStarGraph (k : ℕ) : C(RayUnion k, StarGraph k) :=
  ⟨fun p ↦ WedgeSum.incl _ p.1 p.2,
    continuous_iff_continuousAt.mpr fun p ↦
      ((WedgeSum.incl (fun _ : Fin k ↦ (0 : ℝ≥0∞)) p.1).continuous.continuousAt.comp
        continuous_snd.continuousAt).congr_of_eventuallyEq
        (Filter.eventually_of_mem
          ((continuous_fst.isOpen_preimage _ (isOpen_discrete {p.1})).mem_nhds rfl)
          fun q (hq : q.1 = p.1) ↦ by simp [hq])⟩

@[simp, grind =]
theorem rayToStarGraph_apply (k : ℕ) (i : Fin k) (x : ℝ≥0∞) :
    rayToStarGraph k (i, x) = WedgeSum.incl (fun _ : Fin k ↦ (0 : ℝ≥0∞)) i x :=
  rfl

/-- `rayToStarGraph k` is surjective whenever `1 ≤ k`. -/
theorem rayToStarGraph_surjective {k : ℕ} (hk : 1 ≤ k) :
    Function.Surjective (rayToStarGraph k) := by
  intro w
  induction w using WedgeSum.ind with
  | base => exact ⟨(⟨0, hk⟩, 0), by simp⟩
  | incl i x => exact ⟨(i, x), rfl⟩

end StateSpaces

/-! ### 2. Continuity characterizations and limit bridges on `[0, ∞]` and `[-∞, ∞]` -/

section CompactIntervals

/-- Continuity characterization on `[0, ∞]` (`ℝ≥0∞`): `f` is continuous iff its restriction to
`ℝ≥0` is continuous and converges to `f ⊤` as `x → ∞`. -/
theorem continuous_ennreal_iff {α : Type*} [TopologicalSpace α] (f : ℝ≥0∞ → α) :
    Continuous f ↔
      Continuous (fun x : ℝ≥0 ↦ f x) ∧ Tendsto (fun x : ℝ≥0 ↦ f x) atTop (𝓝 (f ⊤)) := by
  refine ⟨fun hf ↦ ⟨hf.comp ENNReal.continuous_coe,
      (hf.tendsto ⊤).comp (ENNReal.tendsto_coe_nhds_top.mpr tendsto_id)⟩,
    fun ⟨hcont, hlim⟩ ↦ continuous_iff_continuousAt.mpr fun x ↦ ?_⟩
  cases x with
  | top =>
      rw [ContinuousAt, Filter.tendsto_def]
      intro s hs
      have hmem : f ⊤ ∈ s := mem_of_mem_nhds hs
      obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp (hlim hs)
      refine Filter.mem_of_superset
        (IsOpen.mem_nhds isOpen_Ioi (ENNReal.coe_lt_top (r := a))) fun z hz ↦ ?_
      cases z with
      | top => exact hmem
      | coe y => exact ha y (ENNReal.coe_lt_coe.mp hz).le
  | coe y => exact ENNReal.isOpenEmbedding_coe.continuousAt_iff.mp hcont.continuousAt

/-- Equivalence between `atTop` limits on `ℝ≥0` and on `ℝ` via `ENNReal.ofReal`. -/
theorem tendsto_ennreal_atTop_iff_ofReal {α : Type*} [TopologicalSpace α] (f : ℝ≥0∞ → α)
    (l : α) :
    Tendsto (fun x : ℝ≥0 ↦ f x) atTop (𝓝 l) ↔
      Tendsto (fun x : ℝ ↦ f (ENNReal.ofReal x)) atTop (𝓝 l) := by
  constructor
  · intro h
    have hcoe : Tendsto Real.toNNReal atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨(b : ℝ), fun x hx ↦ NNReal.coe_le_coe.mp
        (by rw [Real.coe_toNNReal x (le_trans b.coe_nonneg hx)]; exact hx)⟩
    exact (h.comp hcoe).congr fun x ↦ rfl
  · intro h
    have hcoe : Tendsto ((↑) : ℝ≥0 → ℝ) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦
        ⟨b.toNNReal, fun x hx ↦ Real.toNNReal_le_iff_le_coe.mp hx⟩
    exact (h.comp hcoe).congr fun x ↦ by simp

/-- Construct a continuous function in `C(ℝ≥0∞, ℝ)` from a function `f : ℝ → ℝ` continuous on
`[0, ∞)` with a finite limit `l` at `+∞`. -/
def mkHalfLine (f : ℝ → ℝ) (hf : ContinuousOn f (Ici 0)) (l : ℝ)
    (hlim : Tendsto f atTop (𝓝 l)) : C(ℝ≥0∞, ℝ) where
  toFun
    | (x : ℝ≥0) => f x
    | ⊤ => l
  continuous_toFun := by
    rw [continuous_ennreal_iff]
    refine ⟨?_, ?_⟩
    · refine continuous_iff_continuousAt.mpr fun x ↦ ?_
      have hcont := hf.continuousWithinAt (x.coe_nonneg)
      have h1 : ContinuousAt (fun y : ℝ≥0 ↦ (y : ℝ)) x := NNReal.continuous_coe.continuousAt
      have h2 : Tendsto (fun y : ℝ≥0 ↦ (y : ℝ)) (𝓝 x) (𝓝[Ici (0 : ℝ)] (x : ℝ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨h1, Eventually.of_forall fun y ↦ y.coe_nonneg⟩
      exact hcont.tendsto.comp h2
    · have hcoe : Tendsto ((↑) : ℝ≥0 → ℝ) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦
          ⟨b.toNNReal, fun x hx ↦ Real.toNNReal_le_iff_le_coe.mp hx⟩
      exact hlim.comp hcoe

@[simp, grind =]
theorem mkHalfLine_coe (f : ℝ → ℝ) (hf : ContinuousOn f (Ici 0)) (l : ℝ)
    (hlim : Tendsto f atTop (𝓝 l)) (x : ℝ≥0) :
    mkHalfLine f hf l hlim (x : ℝ≥0∞) = f x :=
  rfl

@[simp, grind =]
theorem mkHalfLine_ofReal (f : ℝ → ℝ) (hf : ContinuousOn f (Ici 0)) (l : ℝ)
    (hlim : Tendsto f atTop (𝓝 l)) {x : ℝ} (hx : 0 ≤ x) :
    mkHalfLine f hf l hlim (ENNReal.ofReal x) = f x := by
  change f (x.toNNReal : ℝ) = f x
  rw [Real.coe_toNNReal x hx]

@[simp, grind =]
theorem mkHalfLine_top (f : ℝ → ℝ) (hf : ContinuousOn f (Ici 0)) (l : ℝ)
    (hlim : Tendsto f atTop (𝓝 l)) :
    mkHalfLine f hf l hlim ⊤ = l :=
  rfl

/-- Continuity characterization on `[-∞, ∞]` (`EReal`): `f` is continuous iff its restriction to
`ℝ` is continuous and converges to `f ⊥` at `-∞` and `f ⊤` at `+∞`. -/
theorem continuous_ereal_iff {α : Type*} [TopologicalSpace α] (f : EReal → α) :
    Continuous f ↔
      Continuous (fun x : ℝ ↦ f x) ∧
        Tendsto (fun x : ℝ ↦ f x) atBot (𝓝 (f ⊥)) ∧
        Tendsto (fun x : ℝ ↦ f x) atTop (𝓝 (f ⊤)) := by
  refine ⟨fun hf ↦ ⟨hf.comp continuous_coe_real_ereal,
      (hf.tendsto ⊥).comp EReal.tendsto_coe_atBot,
      (hf.tendsto ⊤).comp EReal.tendsto_coe_atTop⟩,
    fun ⟨hcont, hbot, htop⟩ ↦ continuous_iff_continuousAt.mpr fun x ↦ ?_⟩
  cases x using EReal.rec with
  | bot =>
      rw [ContinuousAt, Filter.tendsto_def]
      intro s hs
      have hmem : f ⊥ ∈ s := mem_of_mem_nhds hs
      obtain ⟨a, ha⟩ := Filter.eventually_atBot.mp (hbot hs)
      refine Filter.mem_of_superset (IsOpen.mem_nhds isOpen_Iio (EReal.bot_lt_coe a)) fun z hz ↦ ?_
      cases z using EReal.rec with
      | bot => exact hmem
      | coe y => exact ha y (EReal.coe_lt_coe_iff.mp hz).le
      | top => exact absurd hz (not_lt_of_ge (EReal.coe_lt_top a).le)
  | coe y => exact EReal.isOpenEmbedding_coe.continuousAt_iff.mp hcont.continuousAt
  | top =>
      rw [ContinuousAt, Filter.tendsto_def]
      intro s hs
      have hmem : f ⊤ ∈ s := mem_of_mem_nhds hs
      obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp (htop hs)
      refine Filter.mem_of_superset (IsOpen.mem_nhds isOpen_Ioi (EReal.coe_lt_top a)) fun z hz ↦ ?_
      cases z using EReal.rec with
      | bot => exact absurd hz (not_lt_of_ge (EReal.bot_lt_coe a).le)
      | coe y => exact ha y (EReal.coe_lt_coe_iff.mp hz).le
      | top => exact hmem

/-- Construct a continuous function in `C(EReal, ℝ)` from a continuous function `f : ℝ → ℝ`
with finite limits `lbot` at `-∞` and `ltop` at `+∞`. -/
def mkEReal (f : ℝ → ℝ) (hf : Continuous f) (lbot ltop : ℝ)
    (hbot : Tendsto f atBot (𝓝 lbot)) (htop : Tendsto f atTop (𝓝 ltop)) : C(EReal, ℝ) where
  toFun
    | ⊥ => lbot
    | (x : ℝ) => f x
    | ⊤ => ltop
  continuous_toFun := (continuous_ereal_iff _).mpr ⟨hf, hbot, htop⟩

@[simp, grind =]
theorem mkEReal_coe (f : ℝ → ℝ) (hf : Continuous f) (lbot ltop : ℝ)
    (hbot : Tendsto f atBot (𝓝 lbot)) (htop : Tendsto f atTop (𝓝 ltop)) (x : ℝ) :
    mkEReal f hf lbot ltop hbot htop (x : EReal) = f x :=
  rfl

@[simp, grind =]
theorem mkEReal_bot (f : ℝ → ℝ) (hf : Continuous f) (lbot ltop : ℝ)
    (hbot : Tendsto f atBot (𝓝 lbot)) (htop : Tendsto f atTop (𝓝 ltop)) :
    mkEReal f hf lbot ltop hbot htop ⊥ = lbot :=
  rfl

@[simp, grind =]
theorem mkEReal_top (f : ℝ → ℝ) (hf : Continuous f) (lbot ltop : ℝ)
    (hbot : Tendsto f atBot (𝓝 lbot)) (htop : Tendsto f atTop (𝓝 ltop)) :
    mkEReal f hf lbot ltop hbot htop ⊤ = ltop :=
  rfl

/-- If `f` is `C^2` on `[a, ∞)` and both `f(x)` and `f''(x)` converge to finite limits as
`x → ∞`, then `lim_{x → ∞} f'(x) = 0` and `lim_{x → ∞} f''(x) = 0`. -/
theorem tendsto_deriv_atTop_zero_of_contDiffOn {f : ℝ → ℝ} {a m l : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ici a)) (hm : Tendsto f atTop (𝓝 m))
    (hl : Tendsto (fun x ↦ deriv (deriv f) x) atTop (𝓝 l)) :
    l = 0 ∧ Tendsto (deriv f) atTop (𝓝 0) := by
  have hf1 : ContDiffOn ℝ 1 f (Ici a) := hf.of_le (by norm_num)
  have hdiff1 : ∀ x > a, DifferentiableAt ℝ f x := fun x hx ↦
    (hf1.differentiableOn (by norm_num) x hx.le).differentiableAt (Ici_mem_nhds hx)
  have hdiff2 : ∀ x > a, DifferentiableAt ℝ (deriv f) x := fun x hx ↦ by
    have hf' : ContDiffOn ℝ (1 + 1 : ℕ) f (Ici a) := by simpa using hf
    have hdw : ContDiffOn ℝ 1 (derivWithin f (Ici a)) (Ici a) :=
      ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici a)).mp hf').2.2
    have hdwa : DifferentiableWithinAt ℝ (derivWithin f (Ici a)) (Ici a) x :=
      hdw.differentiableOn (by norm_num) x hx.le
    have heq : derivWithin f (Ici a) =ᶠ[𝓝 x] deriv f := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact ((hf1.differentiableOn (by norm_num) y hy.le).differentiableAt
        (Ici_mem_nhds hy)).derivWithin (uniqueDiffOn_Ici a y hy.le)
    exact (hdwa.differentiableAt (Ici_mem_nhds hx)).congr_of_eventuallyEq heq.symm
  have hcont_f : ∀ x > a, ContinuousOn f (Icc x (x + 1)) := fun x hx ↦
    (hf1.continuousOn).mono fun y hy ↦ le_trans hx.le hy.1
  have hcont_df : ∀ x > a, ContinuousOn (deriv f) (Icc x (x + 1)) := fun x hx ↦
    continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_continuousAt.mpr fun y ↦
      (hdiff2 y.1 (lt_of_lt_of_le hx y.2.1)).continuousAt.comp continuous_subtype_val.continuousAt)
  let n0 : ℕ := Nat.floor (max a 0) + 1
  have hn0 : ∀ n ≥ n0, a < (n : ℝ) := fun n hn ↦ by
    have hle : (n0 : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hlt : max a 0 < (n0 : ℝ) := by exact_mod_cast Nat.lt_floor_add_one _
    exact (le_max_left a 0).trans_lt (hlt.trans_le hle)
  have hseq_step : ∀ k : ℕ, ∃ d ∈ Ioo ((k + n0 : ℕ) : ℝ) (((k + n0 : ℕ) : ℝ) + 2),
      deriv (deriv f) d = f (((k + n0 : ℕ) : ℝ) + 2) - 2 * f (((k + n0 : ℕ) : ℝ) + 1) +
        f ((k + n0 : ℕ) : ℝ) := by
    intro k
    set n : ℕ := k + n0
    have han : a < (n : ℝ) := hn0 n (Nat.le_add_left n0 k)
    let φ : ℝ → ℝ := fun t ↦ f (t + 1) - f t
    have hφ_cont : ContinuousOn φ (Icc (n : ℝ) ((n : ℝ) + 1)) :=
      ((hcont_f ((n : ℝ) + 1) (by linarith)).comp (continuous_id.add continuous_const).continuousOn
        (fun t ht ↦ by
          change (n : ℝ) + 1 ≤ t + 1 ∧ t + 1 ≤ (n : ℝ) + 1 + 1
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)).sub (hcont_f n han)
    have hφ_deriv : ∀ t ∈ Ioo (n : ℝ) ((n : ℝ) + 1),
        HasDerivAt φ (deriv f (t + 1) - deriv f t) t := fun t ht ↦ by
      have hd1 : HasDerivAt (fun s ↦ f (s + 1)) (deriv f (t + 1)) t := by
        simpa [Function.comp_def] using
          (hdiff1 (t + 1) (by linarith [ht.1])).hasDerivAt.comp t ((hasDerivAt_id t).add_const 1)
      exact hd1.sub (hdiff1 t (han.trans ht.1)).hasDerivAt
    obtain ⟨c, hc, hφc⟩ := exists_hasDerivAt_eq_slope φ (fun t ↦ deriv f (t + 1) - deriv f t)
      (by linarith : (n : ℝ) < (n : ℝ) + 1) hφ_cont hφ_deriv
    have hac : a < c := han.trans hc.1
    obtain ⟨d, hd, hdd⟩ := exists_hasDerivAt_eq_slope (deriv f) (deriv (deriv f))
      (by linarith : c < c + 1) (hcont_df c hac)
      (fun t ht ↦ (hdiff2 t (hac.trans ht.1)).hasDerivAt)
    refine ⟨d, ⟨hc.1.trans hd.1, hd.2.trans (by linarith [hc.2])⟩, ?_⟩
    rw [show c + 1 - c = 1 by ring, div_one] at hdd
    rw [show (n : ℝ) + 1 - n = 1 by ring, div_one] at hφc
    dsimp only [φ] at hφc
    rw [hdd, hφc, show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
    ring
  have hl0 : l = 0 := by
    choose d hd_mem hd_eq using hseq_step
    have hd_atTop : Tendsto d atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨Nat.ceil b, fun k hk ↦ ?_⟩
      have hdn : ((k + n0 : ℕ) : ℝ) < d k := (hd_mem k).1
      have hbk : b ≤ ((k + n0 : ℕ) : ℝ) :=
        ((Nat.le_ceil b).trans (Nat.cast_le.mpr hk)).trans (by exact_mod_cast Nat.le_add_right k n0)
      exact hbk.trans hdn.le
    have hdiff_lim : Tendsto (fun k : ℕ ↦
        f (((k + n0 : ℕ) : ℝ) + 2) - 2 * f (((k + n0 : ℕ) : ℝ) + 1) +
          f ((k + n0 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have hnk : Tendsto (fun k : ℕ ↦ ((k + n0 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat n0)
      have hcomb := ((hm.comp (hnk.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))).sub
        ((hm.comp (hnk.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).const_mul 2)).add
        (hm.comp hnk)
      rwa [show m - 2 * m + m = 0 by ring] at hcomb
    exact tendsto_nhds_unique ((hl.comp hd_atTop).congr fun k ↦ hd_eq k) hdiff_lim
  refine ⟨hl0, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  subst hl0
  obtain ⟨X₁, hX₁⟩ := Metric.tendsto_atTop.mp hm (ε / 4) (by positivity)
  obtain ⟨X₂, hX₂⟩ := Metric.tendsto_atTop.mp hl (ε / 2) (by positivity)
  refine ⟨max (a + 1) (max X₁ X₂), fun x hx ↦ ?_⟩
  have hax : a < x := by linarith [le_max_left (a + 1) (max X₁ X₂)]
  have hx1 : X₁ ≤ x := (le_max_left X₁ X₂).trans ((le_max_right (a + 1) _).trans hx)
  have hx2 : X₂ ≤ x := (le_max_right X₁ X₂).trans ((le_max_right (a + 1) _).trans hx)
  obtain ⟨c, hc, hfc⟩ := exists_hasDerivAt_eq_slope f (deriv f)
    (by linarith : x < x + 1) (hcont_f x hax) (fun t ht ↦ (hdiff1 t (hax.trans ht.1)).hasDerivAt)
  rw [show x + 1 - x = 1 by ring, div_one] at hfc
  obtain ⟨d, hd, hfd⟩ := exists_hasDerivAt_eq_slope (deriv f) (deriv (deriv f))
    hc.1 ((hcont_df x hax).mono (Icc_subset_Icc_right hc.2.le))
    (fun t ht ↦ (hdiff2 t (hax.trans ht.1)).hasDerivAt)
  have hcx : 0 ≤ c - x := sub_nonneg.mpr hc.1.le
  have hcx1 : c - x ≤ 1 := by linarith [hc.2]
  have hdiff_df : deriv f c - deriv f x = (c - x) * deriv (deriv f) d := by
    have hne : c - x ≠ 0 := sub_ne_zero.mpr hc.1.ne'
    rw [hfd]; field_simp
  have hnorm_f : |f (x + 1) - f x| < ε / 2 := by
    have h1 := hX₁ (x + 1) (by linarith)
    have h2 := hX₁ x hx1
    rw [Real.dist_eq] at h1 h2
    calc |f (x + 1) - f x| = |(f (x + 1) - m) - (f x - m)| := by ring_nf
      _ ≤ |f (x + 1) - m| + |f x - m| := abs_sub _ _
      _ < ε / 4 + ε / 4 := add_lt_add h1 h2
      _ = ε / 2 := by ring
  have hnorm_ddf : |deriv (deriv f) d| < ε / 2 := by
    simpa [Real.dist_eq] using hX₂ d (hx2.trans hd.1.le)
  rw [Real.dist_eq, sub_zero]
  calc |deriv f x| = |deriv f c - (c - x) * deriv (deriv f) d| := by rw [← hdiff_df]; ring_nf
    _ ≤ |deriv f c| + |(c - x) * deriv (deriv f) d| := abs_sub _ _
    _ = |f (x + 1) - f x| + (c - x) * |deriv (deriv f) d| := by
        rw [hfc, abs_mul, abs_of_nonneg hcx]
    _ ≤ |f (x + 1) - f x| + 1 * |deriv (deriv f) d| := by gcongr
    _ < ε / 2 + ε / 2 := add_lt_add hnorm_f (by linarith)
    _ = ε := by ring

/-- Dual `atBot` limit theorem for `C^2` functions on `ℝ` having finite limits for `f` and
`f''` at `-∞`. -/
theorem tendsto_deriv_atBot_zero_of_contDiff {f : ℝ → ℝ} {m l : ℝ}
    (hf : ContDiff ℝ 2 f) (hm : Tendsto f atBot (𝓝 m))
    (hl : Tendsto (fun x ↦ deriv (deriv f) x) atBot (𝓝 l)) :
    l = 0 ∧ Tendsto (deriv f) atBot (𝓝 0) := by
  let g : ℝ → ℝ := fun x ↦ f (-x)
  have hdg : ∀ x : ℝ, deriv g x = -deriv f (-x) := fun x ↦ by
    have h1 := (hf.differentiable (by norm_num)).differentiableAt (x := -x) |>.hasDerivAt
    exact (by simpa [Function.comp_def] using h1.comp x (hasDerivAt_id x).neg :
      HasDerivAt g (-deriv f (-x)) x).deriv
  have hddg : ∀ x : ℝ, deriv (deriv (fun y ↦ f (-y))) x = deriv (deriv f) (-x) := fun x ↦ by
    have hf1 : ContDiff ℝ 1 (deriv f) := ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2
    have h1 := (hf1.differentiable (by norm_num)).differentiableAt (x := -x) |>.hasDerivAt
    have h2 : HasDerivAt (fun y ↦ -deriv f (-y)) (deriv (deriv f) (-x)) x := by
      have hneg := (h1.comp x (hasDerivAt_id x).neg).fun_neg
      exact hneg.congr_deriv (by ring)
    rw [show deriv (fun y ↦ f (-y)) = fun y ↦ -deriv f (-y) from funext hdg]
    exact h2.deriv
  obtain ⟨hl0, hdg0⟩ := tendsto_deriv_atTop_zero_of_contDiffOn (a := 0)
    ((hf.comp contDiff_neg).contDiffOn (s := Ici (0 : ℝ))) (hm.comp tendsto_neg_atTop_atBot)
    (by simp_rw [show (fun x ↦ f (-x)) = f ∘ Neg.neg from rfl] at hddg ⊢
        simp_rw [hddg]; exact hl.comp tendsto_neg_atTop_atBot)
  refine ⟨hl0, ?_⟩
  have hneg : Tendsto (fun x ↦ -deriv g (-x)) atBot (𝓝 0) := by
    have hdg0' : Tendsto (deriv g) atTop (𝓝 0) := hdg0
    simpa using (hdg0'.comp tendsto_neg_atBot_atTop).neg
  exact hneg.congr fun x ↦ by simp [hdg]

end CompactIntervals

/-! ### 3. Banach spaces $\mathfrak{F}_k$, $\mathfrak{G}_k$, $\mathfrak{F}_k^0$, and isometries -/

section BanachSpaces

/-- Product Banach space $\mathfrak{F}_k = (C([0, \infty]))^k$ equipped with the sup norm. -/
abbrev FkSpace (k : ℕ) : Type := Fin k → C(ℝ≥0∞, ℝ)

/-- Product Banach space $\mathfrak{G}_k = (C([-\infty, \infty]))^k$ equipped with the sup norm. -/
abbrev GkSpace (k : ℕ) : Type := Fin k → C(EReal, ℝ)

/-- Closed subspace $\mathfrak{F}_k^0 = \{f \in \mathfrak{F}_k \mid f_i(0) = f_j(0)\}$
identifying $C(K_{1,k})$ inside $\mathfrak{F}_k$. -/
def F0Submodule (k : ℕ) : Submodule ℝ (FkSpace k) where
  carrier := {f : FkSpace k | ∀ i j : Fin k, f i 0 = f j 0}
  add_mem' hf hg i j := by simp [hf i j, hg i j]
  zero_mem' i j := rfl
  smul_mem' c f hf i j := by simp [hf i j]

@[simp, grind =]
theorem mem_F0Submodule_iff {k : ℕ} (f : FkSpace k) :
    f ∈ F0Submodule k ↔ ∀ i j : Fin k, f i 0 = f j 0 :=
  Iff.rfl

/-- `F0Submodule k` is closed in `FkSpace k`. -/
theorem isClosed_F0Submodule (k : ℕ) : IsClosed (F0Submodule k : Set (FkSpace k)) := by
  have heq : (F0Submodule k : Set (FkSpace k)) =
      ⋂ p : Fin k × Fin k, {f : FkSpace k | f p.1 0 - f p.2 0 = 0} := by
    ext f; simp [sub_eq_zero]
  rw [heq]
  refine isClosed_iInter fun p ↦ isClosed_singleton.preimage ?_
  exact ((continuous_eval_const (0 : ℝ≥0∞)).comp (continuous_apply p.1)).sub
    ((continuous_eval_const (0 : ℝ≥0∞)).comp (continuous_apply p.2))

/-- Closed subspace of `C(RayUnion k, ℝ)` consisting of functions constant across `(i, 0)`. -/
def starGraphSubmodule (k : ℕ) : Submodule ℝ C(RayUnion k, ℝ) where
  carrier := {f : C(RayUnion k, ℝ) | ∀ i j : Fin k, f (i, 0) = f (j, 0)}
  add_mem' hf hg i j := by simp [hf i j, hg i j]
  zero_mem' i j := rfl
  smul_mem' c f hf i j := by simp [hf i j]

@[simp, grind =]
theorem mem_starGraphSubmodule_iff {k : ℕ} (f : C(RayUnion k, ℝ)) :
    f ∈ starGraphSubmodule k ↔ ∀ i j : Fin k, f (i, 0) = f (j, 0) :=
  Iff.rfl

/-- `starGraphSubmodule k` is closed in `C(RayUnion k, ℝ)`. -/
theorem isClosed_starGraphSubmodule (k : ℕ) :
    IsClosed (starGraphSubmodule k : Set C(RayUnion k, ℝ)) := by
  have heq : (starGraphSubmodule k : Set C(RayUnion k, ℝ)) =
      ⋂ p : Fin k × Fin k, {f : C(RayUnion k, ℝ) | f (p.1, 0) - f (p.2, 0) = 0} := by
    ext f; simp [sub_eq_zero]
  rw [heq]
  refine isClosed_iInter fun p ↦ isClosed_singleton.preimage ?_
  exact (continuous_eval_const (p.1, 0)).sub (continuous_eval_const (p.2, 0))

/-- Canonical isometric isomorphism $C(S_k) \simeq_{\mathrm{li}} \mathfrak{F}_k$. -/
def rayContinuousEquivFk (k : ℕ) : C(RayUnion k, ℝ) ≃ₗᵢ[ℝ] FkSpace k where
  toFun f i := ⟨fun x ↦ f (i, x), f.continuous.comp (continuous_const.prodMk continuous_id)⟩
  invFun g := ⟨fun p ↦ g p.1 p.2, continuous_iff_continuousAt.mpr fun p ↦ by
    have hopen : IsOpen ({p.1} ×ˢ (Set.univ : Set ℝ≥0∞)) :=
      (isOpen_discrete _).prod isOpen_univ
    have hcont : ContinuousAt (fun q : RayUnion k ↦ g p.1 q.2) p :=
      (g p.1).continuous.continuousAt.comp continuous_snd.continuousAt
    refine hcont.congr ?_
    filter_upwards [hopen.mem_nhds ⟨rfl, trivial⟩] with q hq
    have hq1 : q.1 = p.1 := hq.1
    exact congrArg (fun i ↦ g i q.2) hq1.symm⟩
  left_inv f := by ext ⟨i, x⟩; rfl
  right_inv g := by ext i x; rfl
  map_add' f₁ f₂ := by ext i x; rfl
  map_smul' c f := by ext i x; rfl
  norm_map' f := by
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg f)]
      intro i
      rw [ContinuousMap.norm_le _ (norm_nonneg f)]
      intro x
      exact f.norm_coe_le_norm (i, x)
    · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
      rintro ⟨i, x⟩
      let g : FkSpace k := fun j ↦
        ⟨fun y ↦ f (j, y), f.continuous.comp (continuous_const.prodMk continuous_id)⟩
      exact ((g i).norm_coe_le_norm x).trans (norm_le_pi_norm g i)

@[simp, grind =]
theorem rayContinuousEquivFk_apply (k : ℕ) (f : C(RayUnion k, ℝ)) (i : Fin k) (x : ℝ≥0∞) :
    rayContinuousEquivFk k f i x = f (i, x) :=
  rfl

@[simp, grind =]
theorem rayContinuousEquivFk_symm_apply (k : ℕ) (g : FkSpace k) (i : Fin k) (x : ℝ≥0∞) :
    (rayContinuousEquivFk k).symm g (i, x) = g i x :=
  rfl

/-- `rayContinuousEquivFk` identifies `starGraphSubmodule k` with `F0Submodule k`. -/
theorem rayContinuousEquivFk_mem_F0Submodule_iff {k : ℕ} (f : C(RayUnion k, ℝ)) :
    rayContinuousEquivFk k f ∈ F0Submodule k ↔ f ∈ starGraphSubmodule k :=
  Iff.rfl

/-- Canonical linear isometric embedding $C(K_{1,k}) \hookrightarrow C(S_k)$ induced by
pullback along `rayToStarGraph k` (valid for `1 ≤ k`). -/
def starGraphToRayContinuous {k : ℕ} (hk : 1 ≤ k) :
    C(StarGraph k, ℝ) →ₗᵢ[ℝ] C(RayUnion k, ℝ) where
  toFun f := f.comp (rayToStarGraph k)
  map_add' f₁ f₂ := by ext p; rfl
  map_smul' c f := by ext p; rfl
  norm_map' f := by
    refine le_antisymm ?_ ?_
    · rw [ContinuousMap.norm_le _ (norm_nonneg f)]
      intro p
      exact f.norm_coe_le_norm (rayToStarGraph k p)
    · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
      intro w
      obtain ⟨p, rfl⟩ := rayToStarGraph_surjective hk w
      exact (f.comp (rayToStarGraph k)).norm_coe_le_norm p

@[simp, grind =]
theorem starGraphToRayContinuous_apply {k : ℕ} (hk : 1 ≤ k) (f : C(StarGraph k, ℝ))
    (i : Fin k) (x : ℝ≥0∞) :
    starGraphToRayContinuous hk f (i, x) = f (WedgeSum.incl _ i x) := by
  simp [starGraphToRayContinuous]

/-- Canonical isometric isomorphism $C(K_{1,k}) \simeq_{\mathrm{li}} \mathfrak{F}_k^0$
for `1 ≤ k`. -/
def starGraphContinuousEquivF0 {k : ℕ} (hk : 1 ≤ k) :
    C(StarGraph k, ℝ) ≃ₗᵢ[ℝ] F0Submodule k where
  toFun f := ⟨rayContinuousEquivFk k (starGraphToRayContinuous hk f), fun i j ↦ by simp⟩
  invFun g :=
    WedgeSum.lift (fun i ↦ (g : FkSpace k) i) ((g : FkSpace k) ⟨0, hk⟩ 0) fun i ↦ g.2 i ⟨0, hk⟩
  left_inv f := by
    refine WedgeSum.hom_ext ?_ fun i ↦ ContinuousMap.ext fun x ↦ ?_
    · have h0 : WedgeSum.incl (fun _ : Fin k ↦ (0 : ℝ≥0∞)) ⟨0, hk⟩ 0 = WedgeSum.base _ := by simp
      simp [starGraphToRayContinuous, h0]
    · simp [starGraphToRayContinuous]
  right_inv g := by
    refine Subtype.ext (funext fun i ↦ ContinuousMap.ext fun x ↦ ?_)
    simp [starGraphToRayContinuous]
  map_add' f₁ f₂ := Subtype.ext (funext fun i ↦ ContinuousMap.ext fun x ↦ rfl)
  map_smul' c f := Subtype.ext (funext fun i ↦ ContinuousMap.ext fun x ↦ rfl)
  norm_map' f := by
    change ‖rayContinuousEquivFk k (starGraphToRayContinuous hk f)‖ = ‖f‖
    rw [(rayContinuousEquivFk k).norm_map, (starGraphToRayContinuous hk).norm_map]

@[simp, grind =]
theorem starGraphContinuousEquivF0_apply {k : ℕ} (hk : 1 ≤ k) (f : C(StarGraph k, ℝ))
    (i : Fin k) (x : ℝ≥0∞) :
    (starGraphContinuousEquivF0 hk f : FkSpace k) i x = f (WedgeSum.incl _ i x) := by
  simp [starGraphContinuousEquivF0]

@[simp, grind =]
theorem starGraphContinuousEquivF0_symm_incl {k : ℕ} (hk : 1 ≤ k) (g : F0Submodule k)
    (i : Fin k) (x : ℝ≥0∞) :
    (starGraphContinuousEquivF0 hk).symm g (WedgeSum.incl _ i x) = (g : FkSpace k) i x := by
  change WedgeSum.lift (fun j ↦ (g : FkSpace k) j) ((g : FkSpace k) ⟨0, hk⟩ 0)
    (fun j ↦ g.2 j ⟨0, hk⟩) (WedgeSum.incl _ i x) = (g : FkSpace k) i x
  rw [WedgeSum.lift_incl]

end BanachSpaces

/-! ### 4. Restriction operators $R$ and Walsh projections $\Pi$ -/

section RestrictionAndWalsh

/-- Restriction operator `C(EReal, ℝ) →L[ℝ] C(ℝ≥0∞, ℝ)` along `ENNReal.toEReal`. -/
def restrictEReal : C(EReal, ℝ) →L[ℝ] C(ℝ≥0∞, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.comp ⟨ENNReal.toEReal, continuous_coe_ennreal_ereal⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun f ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg f)]
      intro x
      exact f.norm_coe_le_norm x.toEReal)

@[simp, grind =]
theorem restrictEReal_apply (f : C(EReal, ℝ)) (x : ℝ≥0∞) :
    restrictEReal f x = f x.toEReal :=
  rfl

/-- `‖restrictEReal‖ ≤ 1`. -/
theorem norm_restrictEReal_le : ‖restrictEReal‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Coordinatewise restriction operator $R : \mathfrak{G}_k \to \mathfrak{F}_k$. -/
def restrictionOp (k : ℕ) : GkSpace k →L[ℝ] FkSpace k :=
  ContinuousLinearMap.pi fun i ↦ restrictEReal.comp (ContinuousLinearMap.proj i)

@[simp, grind =]
theorem restrictionOp_apply (k : ℕ) (g : GkSpace k) (i : Fin k) (x : ℝ≥0∞) :
    restrictionOp k g i x = g i x.toEReal :=
  rfl

/-- `‖restrictionOp k‖ ≤ 1`. -/
theorem norm_restrictionOp_le (k : ℕ) : ‖restrictionOp k‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ ?_
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg g)]
  intro i
  rw [ContinuousMap.norm_le _ (norm_nonneg g)]
  intro x
  exact ((g i).norm_coe_le_norm x.toEReal).trans (norm_le_pi_norm g i)

/-- Walsh projection $\Pi f = \bigl(\sum_{j} \alpha_j f_j\bigr)_{i \in \mathrm{Fin}\,k}$ on
$\mathfrak{F}_k$. -/
def walshProj {k : ℕ} (α : Fin k → ℝ) : FkSpace k →L[ℝ] FkSpace k :=
  ContinuousLinearMap.pi fun _ ↦ ∑ j : Fin k, α j • ContinuousLinearMap.proj j

@[simp, grind =]
theorem walshProj_apply {k : ℕ} (α : Fin k → ℝ) (f : FkSpace k) (i : Fin k) (x : ℝ≥0∞) :
    walshProj α f i x = ∑ j : Fin k, α j * f j x := by
  simp [walshProj]

/-- Every value of `walshProj α` lies in `F0Submodule k`. -/
theorem walshProj_mem_F0Submodule {k : ℕ} (α : Fin k → ℝ) (f : FkSpace k) :
    walshProj α f ∈ F0Submodule k := fun i j ↦ by
  simp

/-- Operator-norm bound `‖walshProj α‖ ≤ ∑ j, α j` for nonnegative weights `α`. -/
theorem norm_walshProj_le {k : ℕ} {α : Fin k → ℝ} (hα : ∀ j, 0 ≤ α j) :
    ‖walshProj α‖ ≤ ∑ j : Fin k, α j := by
  have hsum_nn : 0 ≤ ∑ j : Fin k, α j := Finset.sum_nonneg fun j _ ↦ hα j
  refine ContinuousLinearMap.opNorm_le_bound _ hsum_nn fun f ↦ ?_
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hsum_nn (norm_nonneg f))]
  intro i
  rw [ContinuousMap.norm_le _ (mul_nonneg hsum_nn (norm_nonneg f))]
  intro x
  calc |walshProj α f i x|
      = |∑ j : Fin k, α j * f j x| := by rw [walshProj_apply]
    _ ≤ ∑ j : Fin k, |α j * f j x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin k, α j * ‖f‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hα j)]
        exact mul_le_mul_of_nonneg_left
          ((f j).norm_coe_le_norm x |>.trans (norm_le_pi_norm f j)) (hα j)
    _ = (∑ j : Fin k, α j) * ‖f‖ := (Finset.sum_mul _ _ _).symm

/-- `walshProj α` is idempotent whenever `∑ j, α j = 1`. -/
theorem walshProj_idempotent {k : ℕ} {α : Fin k → ℝ} (hsum : ∑ j : Fin k, α j = 1) :
    (walshProj α).comp (walshProj α) = walshProj α := by
  ext f i x
  simp only [ContinuousLinearMap.comp_apply, walshProj_apply, ← Finset.sum_mul, hsum, one_mul]

/-- Finite-dimensional Walsh projection $\Pi : \mathbb{R}^k \to \mathbb{R}^k$ sending $v \mapsto
\bigl(\sum_j \alpha_j v_j\bigr)_i$. -/
def walshProjVec {k : ℕ} (α : Fin k → ℝ) : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) :=
  ContinuousLinearMap.pi fun _ ↦ ∑ j : Fin k, α j • ContinuousLinearMap.proj j

@[simp, grind =]
theorem walshProjVec_apply {k : ℕ} (α : Fin k → ℝ) (v : Fin k → ℝ) (i : Fin k) :
    walshProjVec α v i = ∑ j : Fin k, α j * v j := by
  simp [walshProjVec]

end RestrictionAndWalsh

/-! ### 5. Basic cosine family on $C([-\infty, \infty])$, 1D Laplacian, and $C_D$ -/

section CosineFamilies

/-- Translation `x ↦ x + t` on `EReal`, fixing `⊥` and `⊤`. -/
def translateEReal (t : ℝ) : EReal → EReal
  | ⊥ => ⊥
  | (x : ℝ) => (x + t : ℝ)
  | ⊤ => ⊤

@[simp, grind =]
theorem translateEReal_coe (t x : ℝ) : translateEReal t (x : EReal) = ((x + t : ℝ) : EReal) :=
  rfl

@[simp, grind =]
theorem translateEReal_bot (t : ℝ) : translateEReal t ⊥ = ⊥ :=
  rfl

@[simp, grind =]
theorem translateEReal_top (t : ℝ) : translateEReal t ⊤ = ⊤ :=
  rfl

@[simp, grind =]
theorem translateEReal_zero (x : EReal) : translateEReal 0 x = x := by
  cases x using EReal.rec <;> simp

theorem translateEReal_add (s t : ℝ) (x : EReal) :
    translateEReal s (translateEReal t x) = translateEReal (s + t) x := by
  cases x using EReal.rec with
  | bot => rfl
  | coe y =>
      change ((y + t + s : ℝ) : EReal) = ((y + (s + t) : ℝ) : EReal)
      rw [add_assoc, add_comm t s]
  | top => rfl

/-- Continuity of `translateEReal t` on `EReal`. -/
theorem continuous_translateEReal (t : ℝ) : Continuous (translateEReal t) := by
  rw [continuous_ereal_iff]
  refine ⟨continuous_coe_real_ereal.comp (continuous_id.add continuous_const), ?_, ?_⟩
  · exact EReal.tendsto_coe_atBot.comp (tendsto_id.atBot_add tendsto_const_nhds)
  · exact EReal.tendsto_coe_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)

/-- Joint continuity of `(t, x) ↦ translateEReal t x` on `ℝ × EReal`. -/
theorem continuous_uncurry_translateEReal :
    Continuous (fun p : ℝ × EReal ↦ translateEReal p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  cases x₀ using EReal.rec with
  | bot =>
      rw [ContinuousAt, Filter.tendsto_def]
      intro s hs
      obtain ⟨a, -, ha⟩ := (EReal.nhds_bot_basis.mem_iff.mp hs)
      rw [nhds_prod_eq]
      refine Filter.mem_of_superset
        (Filter.mem_prod_iff.mpr ⟨_, Metric.ball_mem_nhds t₀ zero_lt_one, _,
          IsOpen.mem_nhds isOpen_Iio (EReal.bot_lt_coe (a - t₀ - 1)), Subset.rfl⟩) ?_
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      have ht' : |t - t₀| < 1 := by simpa [Real.dist_eq] using ht
      cases x using EReal.rec with
      | bot => exact ha (by simp)
      | coe y =>
          have hy : y < a - t₀ - 1 := EReal.coe_lt_coe_iff.mp hx
          exact ha (EReal.coe_lt_coe_iff.mpr (by linarith [(abs_lt.mp ht').2]))
      | top => exact absurd hx (not_lt_of_ge (EReal.coe_lt_top _).le)
  | coe x₀ =>
      have he : Topology.IsOpenEmbedding (Prod.map (id : ℝ → ℝ) Real.toEReal) :=
        Topology.IsOpenEmbedding.id.prodMap EReal.isOpenEmbedding_coe
      have hsub : ContinuousAt
          ((fun p : ℝ × EReal ↦ translateEReal p.1 p.2) ∘ Prod.map id Real.toEReal) (t₀, x₀) :=
        (continuous_coe_real_ereal.comp (continuous_snd.add continuous_fst)).continuousAt
      exact he.continuousAt_iff.mp hsub
  | top =>
      rw [ContinuousAt, Filter.tendsto_def]
      intro s hs
      obtain ⟨a, -, ha⟩ := (EReal.nhds_top_basis.mem_iff.mp hs)
      rw [nhds_prod_eq]
      refine Filter.mem_of_superset
        (Filter.mem_prod_iff.mpr ⟨_, Metric.ball_mem_nhds t₀ zero_lt_one, _,
          IsOpen.mem_nhds isOpen_Ioi (EReal.coe_lt_top (a - t₀ + 1)), Subset.rfl⟩) ?_
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      have ht' : |t - t₀| < 1 := by simpa [Real.dist_eq] using ht
      cases x using EReal.rec with
      | bot => exact absurd hx (not_lt_of_ge (EReal.bot_lt_coe _).le)
      | coe y =>
          have hy : a - t₀ + 1 < y := EReal.coe_lt_coe_iff.mp hx
          exact ha (EReal.coe_lt_coe_iff.mpr (by linarith [(abs_lt.mp ht').1]))
      | top => exact ha (by simp)

/-- Translation operator on `C(EReal, ℝ)` sending `f ↦ (x ↦ f (translateEReal t x))`. -/
def translateERealOp (t : ℝ) : C(EReal, ℝ) →L[ℝ] C(EReal, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.comp ⟨translateEReal t, continuous_translateEReal t⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun f ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg f)]
      intro x
      exact f.norm_coe_le_norm (translateEReal t x))

@[simp, grind =]
theorem translateERealOp_apply (t : ℝ) (f : C(EReal, ℝ)) (x : EReal) :
    translateERealOp t f x = f (translateEReal t x) :=
  rfl

private lemma continuous_translateERealOp (f : C(EReal, ℝ)) :
    Continuous (fun t : ℝ ↦ translateERealOp t f) := by
  let F : C(ℝ × EReal, ℝ) :=
    ⟨fun p ↦ f (translateEReal p.1 p.2), f.continuous.comp continuous_uncurry_translateEReal⟩
  exact F.curry.continuous

/-- The basic cosine family on `C(EReal, ℝ)`: `C(t) f (x) = (1 / 2) * (f (x + t) + f (x - t))`. -/
def basicCosineFamily : StronglyContinuousCosineFamily C(EReal, ℝ) where
  toFun t := (1 / 2 : ℝ) • (translateERealOp t + translateERealOp (-t))
  map_zero' := by
    ext f x
    simp only [ContinuousLinearMap.id_apply, smul_apply, add_apply, ContinuousMap.coe_smul,
      ContinuousMap.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, translateERealOp_apply,
      neg_zero, translateEReal_zero]
    ring
  dAlembert' t s := by
    ext f x
    simp only [two_smul, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      ContinuousMap.coe_add, ContinuousMap.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      translateERealOp_apply, translateEReal_add]
    ring_nf
  continuous_apply' f := by
    have h1 : Continuous (fun t : ℝ ↦ translateERealOp t f) := continuous_translateERealOp f
    have h2 : Continuous (fun t : ℝ ↦ translateERealOp (-t) f) :=
      (continuous_translateERealOp f).comp continuous_neg
    exact (h1.add h2).const_smul (1 / 2 : ℝ)

@[simp, grind =]
theorem basicCosineFamily_apply (t : ℝ) (f : C(EReal, ℝ)) (x : EReal) :
    basicCosineFamily t f x =
      (1 / 2 : ℝ) * (f (translateEReal t x) + f (translateEReal (-t) x)) :=
  rfl

/-- `basicCosineFamily` has uniform operator-norm bound `1`. -/
theorem basicCosineFamily_hasUniformBound : basicCosineFamily.HasUniformBound 1 := by
  rw [StronglyContinuousCosineFamily.hasUniformBound_iff]
  refine ⟨zero_le_one, fun t ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_⟩
  rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg f)]
  intro x
  rw [basicCosineFamily_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num)]
  have h1 : |f (translateEReal t x)| ≤ ‖f‖ := f.norm_coe_le_norm _
  have h2 : |f (translateEReal (-t) x)| ≤ ‖f‖ := f.norm_coe_le_norm _
  linarith [abs_add_le (f (translateEReal t x)) (f (translateEReal (-t) x))]

/-- The 1D Laplacian `f ↦ f''` on `C(EReal, ℝ)` with domain consisting of `C^2` functions on `ℝ`
such that `f''` extends continuously to `EReal`. -/
def laplacianEReal : C(EReal, ℝ) →ₗ.[ℝ] C(EReal, ℝ) where
  domain :=
    { carrier := {f : C(EReal, ℝ) | ContDiff ℝ 2 (fun x : ℝ ↦ f x) ∧
        ∃ g : C(EReal, ℝ), ∀ x : ℝ, deriv (deriv (fun y : ℝ ↦ f y)) x = g x}
      add_mem' := by
        rintro f₁ f₂ ⟨hf₁, g₁, hg₁⟩ ⟨hf₂, g₂, hg₂⟩
        refine ⟨hf₁.add hf₂, g₁ + g₂, fun x ↦ ?_⟩
        have hsum1 : deriv (fun y : ℝ ↦ (f₁ + f₂) y) =
            fun y ↦ deriv (fun z : ℝ ↦ f₁ z) y + deriv (fun z : ℝ ↦ f₂ z) y := funext fun y ↦
          deriv_add (hf₁.differentiable (by norm_num)).differentiableAt
            (hf₂.differentiable (by norm_num)).differentiableAt
        have hd1' := ((contDiff_succ_iff_deriv (n := 1)).mp hf₁).2.2.differentiable (by norm_num)
        have hd2' := ((contDiff_succ_iff_deriv (n := 1)).mp hf₂).2.2.differentiable (by norm_num)
        change deriv (deriv (fun y : ℝ ↦ (f₁ + f₂) y)) x = g₁ x + g₂ x
        rw [hsum1, deriv_fun_add (hd1' x) (hd2' x), hg₁ x, hg₂ x]
      zero_mem' := ⟨contDiff_const, 0, fun _ ↦ by simp⟩
      smul_mem' := by
        rintro c f ⟨hf, g, hg⟩
        refine ⟨hf.const_smul c, c • g, fun x ↦ ?_⟩
        have hsmul1 : deriv (fun y : ℝ ↦ (c • f) y) =
            fun y ↦ c * deriv (fun z : ℝ ↦ f z) y := funext fun y ↦
          deriv_const_mul c (hf.differentiable (by norm_num)).differentiableAt
        have hd' := ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2.differentiable (by norm_num)
        change deriv (deriv (fun y : ℝ ↦ (c • f) y)) x = c * g x
        rw [hsmul1, deriv_const_mul c (hd' x), hg x] }
  toFun :=
    { toFun := fun f ↦ f.2.2.choose
      map_add' := fun f₁ f₂ ↦ by
        ext x
        cases x using EReal.rec with
        | bot =>
            have h1 := (tendsto_deriv_atBot_zero_of_contDiff f₁.2.1
              ((f₁.1.continuous.tendsto ⊥).comp EReal.tendsto_coe_atBot)
              (((f₁.2.2.choose.continuous.tendsto ⊥).comp EReal.tendsto_coe_atBot).congr fun x ↦
                (f₁.2.2.choose_spec x).symm)).1
            have h2 := (tendsto_deriv_atBot_zero_of_contDiff f₂.2.1
              ((f₂.1.continuous.tendsto ⊥).comp EReal.tendsto_coe_atBot)
              (((f₂.2.2.choose.continuous.tendsto ⊥).comp EReal.tendsto_coe_atBot).congr fun x ↦
                (f₂.2.2.choose_spec x).symm)).1
            have h12 := (tendsto_deriv_atBot_zero_of_contDiff (f₁ + f₂).2.1
              (((f₁ + f₂).1.continuous.tendsto ⊥).comp EReal.tendsto_coe_atBot)
              ((((f₁ + f₂).2.2.choose.continuous.tendsto ⊥).comp EReal.tendsto_coe_atBot).congr
                fun x ↦ ((f₁ + f₂).2.2.choose_spec x).symm)).1
            rw [ContinuousMap.coe_add, Pi.add_apply, h1, h2, h12, add_zero]
        | coe y =>
            have hsum1 : deriv (fun z : ℝ ↦ ((f₁ : C(EReal, ℝ)) + (f₂ : C(EReal, ℝ))) z) =
                fun z ↦ deriv (fun w : ℝ ↦ (f₁ : C(EReal, ℝ)) w) z +
                  deriv (fun w : ℝ ↦ (f₂ : C(EReal, ℝ)) w) z := funext fun z ↦
              deriv_add (f₁.2.1.differentiable (by norm_num)).differentiableAt
                (f₂.2.1.differentiable (by norm_num)).differentiableAt
            have hd1' :=
              ((contDiff_succ_iff_deriv (n := 1)).mp f₁.2.1).2.2.differentiable (by norm_num)
            have hd2' :=
              ((contDiff_succ_iff_deriv (n := 1)).mp f₂.2.1).2.2.differentiable (by norm_num)
            rw [← (f₁ + f₂).2.2.choose_spec y,
              show (f₁ + f₂).1 = (f₁ : C(EReal, ℝ)) + (f₂ : C(EReal, ℝ)) from rfl, hsum1,
              deriv_fun_add (hd1' y) (hd2' y), f₁.2.2.choose_spec y, f₂.2.2.choose_spec y]
            rfl
        | top =>
            have h1 := (tendsto_deriv_atTop_zero_of_contDiffOn (f₁.2.1.contDiffOn (s := Ici 0))
              ((f₁.1.continuous.tendsto ⊤).comp EReal.tendsto_coe_atTop)
              (((f₁.2.2.choose.continuous.tendsto ⊤).comp EReal.tendsto_coe_atTop).congr fun x ↦
                (f₁.2.2.choose_spec x).symm)).1
            have h2 := (tendsto_deriv_atTop_zero_of_contDiffOn (f₂.2.1.contDiffOn (s := Ici 0))
              ((f₂.1.continuous.tendsto ⊤).comp EReal.tendsto_coe_atTop)
              (((f₂.2.2.choose.continuous.tendsto ⊤).comp EReal.tendsto_coe_atTop).congr fun x ↦
                (f₂.2.2.choose_spec x).symm)).1
            have h12 := (tendsto_deriv_atTop_zero_of_contDiffOn
              ((f₁ + f₂).2.1.contDiffOn (s := Ici 0))
              (((f₁ + f₂).1.continuous.tendsto ⊤).comp EReal.tendsto_coe_atTop)
              ((((f₁ + f₂).2.2.choose.continuous.tendsto ⊤).comp EReal.tendsto_coe_atTop).congr
                fun x ↦ ((f₁ + f₂).2.2.choose_spec x).symm)).1
            rw [ContinuousMap.coe_add, Pi.add_apply, h1, h2, h12, add_zero]
      map_smul' := fun c f ↦ by
        ext x
        cases x using EReal.rec with
        | bot =>
            have h1 := (tendsto_deriv_atBot_zero_of_contDiff f.2.1
              ((f.1.continuous.tendsto ⊥).comp EReal.tendsto_coe_atBot)
              (((f.2.2.choose.continuous.tendsto ⊥).comp EReal.tendsto_coe_atBot).congr fun x ↦
                (f.2.2.choose_spec x).symm)).1
            have h2 := (tendsto_deriv_atBot_zero_of_contDiff (c • f).2.1
              (((c • f).1.continuous.tendsto ⊥).comp EReal.tendsto_coe_atBot)
              ((((c • f).2.2.choose.continuous.tendsto ⊥).comp EReal.tendsto_coe_atBot).congr
                fun x ↦ ((c • f).2.2.choose_spec x).symm)).1
            rw [RingHom.id_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, h1, h2,
              mul_zero]
        | coe y =>
            have hsmul1 : deriv (fun z : ℝ ↦ (c • (f : C(EReal, ℝ))) z) =
                fun z ↦ c * deriv (fun w : ℝ ↦ (f : C(EReal, ℝ)) w) z := funext fun z ↦
              deriv_const_mul c (f.2.1.differentiable (by norm_num)).differentiableAt
            have hd' :=
              ((contDiff_succ_iff_deriv (n := 1)).mp f.2.1).2.2.differentiable (by norm_num)
            rw [← (c • f).2.2.choose_spec y,
              show (c • f).1 = c • (f : C(EReal, ℝ)) from rfl, hsmul1,
              deriv_const_mul c (hd' y), f.2.2.choose_spec y]
            rfl
        | top =>
            have h1 := (tendsto_deriv_atTop_zero_of_contDiffOn (f.2.1.contDiffOn (s := Ici 0))
              ((f.1.continuous.tendsto ⊤).comp EReal.tendsto_coe_atTop)
              (((f.2.2.choose.continuous.tendsto ⊤).comp EReal.tendsto_coe_atTop).congr fun x ↦
                (f.2.2.choose_spec x).symm)).1
            have h2 := (tendsto_deriv_atTop_zero_of_contDiffOn
              ((c • f).2.1.contDiffOn (s := Ici 0))
              (((c • f).1.continuous.tendsto ⊤).comp EReal.tendsto_coe_atTop)
              ((((c • f).2.2.choose.continuous.tendsto ⊤).comp EReal.tendsto_coe_atTop).congr
                fun x ↦ ((c • f).2.2.choose_spec x).symm)).1
            rw [RingHom.id_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, h1, h2,
              mul_zero] }

@[simp, grind =]
theorem mem_laplacianEReal_domain_iff (f : C(EReal, ℝ)) :
    f ∈ laplacianEReal.domain ↔
      ContDiff ℝ 2 (fun x : ℝ ↦ f x) ∧
        ∃ g : C(EReal, ℝ), ∀ x : ℝ, deriv (deriv (fun y : ℝ ↦ f y)) x = g x :=
  Iff.rfl

@[simp, grind =]
theorem laplacianEReal_apply_coe (f : laplacianEReal.domain) (x : ℝ) :
    laplacianEReal f (x : EReal) = deriv (deriv (fun y : ℝ ↦ (f : C(EReal, ℝ)) y)) x := by
  have hf := (mem_laplacianEReal_domain_iff (f : C(EReal, ℝ))).mp f.2
  exact (hf.2.choose_spec x).symm

@[simp, grind =]
theorem laplacianEReal_apply_top (f : laplacianEReal.domain) :
    laplacianEReal f ⊤ = 0 := by
  have hf := (mem_laplacianEReal_domain_iff (f : C(EReal, ℝ))).mp f.2
  have ht := ((laplacianEReal f).continuous.tendsto ⊤).comp EReal.tendsto_coe_atTop
  exact (tendsto_deriv_atTop_zero_of_contDiffOn (hf.1.contDiffOn (s := Ici 0))
    (((f : C(EReal, ℝ)).continuous.tendsto ⊤).comp EReal.tendsto_coe_atTop)
    (ht.congr fun x ↦ laplacianEReal_apply_coe f x)).1

@[simp, grind =]
theorem laplacianEReal_apply_bot (f : laplacianEReal.domain) :
    laplacianEReal f ⊥ = 0 := by
  have hf := (mem_laplacianEReal_domain_iff (f : C(EReal, ℝ))).mp f.2
  have hb := ((laplacianEReal f).continuous.tendsto ⊥).comp EReal.tendsto_coe_atBot
  exact (tendsto_deriv_atBot_zero_of_contDiff hf.1
    (((f : C(EReal, ℝ)).continuous.tendsto ⊥).comp EReal.tendsto_coe_atBot)
    (hb.congr fun x ↦ laplacianEReal_apply_coe f x)).1

private lemma tendsto_basicCosineFamily_genQuot (f : laplacianEReal.domain) :
    Tendsto (fun t : ℝ ↦ (2 / t ^ 2) • (basicCosineFamily t (f : C(EReal, ℝ)) - f))
      (𝓝[≠] (0 : ℝ)) (𝓝 (laplacianEReal f)) := by
  refine (basicCosineFamily.tendsto_genQuot_nhdsNE_iff_nhdsGT (f : C(EReal, ℝ))
    (laplacianEReal f)).mpr ?_
  have hmem := (mem_laplacianEReal_domain_iff (f : C(EReal, ℝ))).mp f.2
  set g : C(EReal, ℝ) := laplacianEReal f
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let G : C(ℝ, C(EReal, ℝ)) :=
    (⟨fun p : ℝ × EReal ↦ g (translateEReal p.1 p.2),
      g.continuous.comp continuous_uncurry_translateEReal⟩ : C(ℝ × EReal, ℝ)).curry
  obtain ⟨δ, hδ, hδ_bound⟩ :=
    Metric.continuousAt_iff.mp (G.continuous.continuousAt (x := (0 : ℝ))) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun t ht0 htdist ↦ ?_⟩
  have htp : 0 < t := ht0
  rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
  intro x
  cases x using EReal.rec with
  | bot =>
      have hbot : g ⊥ = 0 := laplacianEReal_apply_bot f
      simp only [ContinuousMap.coe_sub, ContinuousMap.coe_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, basicCosineFamily_apply, translateEReal_bot, hbot, Real.norm_eq_abs]
      ring_nf
      simpa using hε
  | top =>
      have htop : g ⊤ = 0 := laplacianEReal_apply_top f
      simp only [ContinuousMap.coe_sub, ContinuousMap.coe_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, basicCosineFamily_apply, translateEReal_top, htop, Real.norm_eq_abs]
      ring_nf
      simpa using hε
  | coe u =>
      have hf2 : ContDiff ℝ 2 (fun y : ℝ ↦ (f : C(EReal, ℝ)) y) := hmem.1
      have hf1 : ContDiff ℝ 1 (deriv (fun y : ℝ ↦ (f : C(EReal, ℝ)) y)) :=
        ((contDiff_succ_iff_deriv (n := 1)).mp hf2).2.2
      let h : ℝ → ℝ := fun s ↦
        (f : C(EReal, ℝ)) (u + s : ℝ) + (f : C(EReal, ℝ)) (u - s : ℝ) -
          2 * (f : C(EReal, ℝ)) u
      let h' : ℝ → ℝ := fun s ↦
        deriv (fun y : ℝ ↦ (f : C(EReal, ℝ)) y) (u + s) -
          deriv (fun y : ℝ ↦ (f : C(EReal, ℝ)) y) (u - s)
      let Φ : ℝ → ℝ := fun s ↦ (t - s) * h' s + h s
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt Φ ((t - s) * (g (u + s : ℝ) + g (u - s : ℝ))) s := fun s _ ↦ by
        have hd_plus : HasDerivAt (fun r : ℝ ↦ (f : C(EReal, ℝ)) (u + r : ℝ))
            (deriv (fun y : ℝ ↦ (f : C(EReal, ℝ)) y) (u + s)) s := by
          simpa [Function.comp_def] using
            (hf2.differentiable (by norm_num)).differentiableAt.hasDerivAt.comp s
              ((hasDerivAt_id s).const_add u)
        have hd_minus : HasDerivAt (fun r : ℝ ↦ (f : C(EReal, ℝ)) (u - r : ℝ))
            (-deriv (fun y : ℝ ↦ (f : C(EReal, ℝ)) y) (u - s)) s := by
          simpa [Function.comp_def] using
            (hf2.differentiable (by norm_num)).differentiableAt.hasDerivAt.comp s
              ((hasDerivAt_id s).const_sub u)
        have hdh : HasDerivAt h (h' s) s := by
          convert ((hd_plus.add hd_minus).sub_const (2 * (f : C(EReal, ℝ)) u)) using 1
        have hd'_plus : HasDerivAt (fun r : ℝ ↦ deriv (fun y : ℝ ↦ (f : C(EReal, ℝ)) y) (u + r))
            (g (u + s : ℝ)) s := by
          have hval := laplacianEReal_apply_coe f (u + s)
          change g (u + s : ℝ) = deriv (deriv (fun y : ℝ ↦ (f : C(EReal, ℝ)) y)) (u + s) at hval
          rw [hval]
          simpa [Function.comp_def] using
            (hf1.differentiable (by norm_num)).differentiableAt.hasDerivAt.comp s
              ((hasDerivAt_id s).const_add u)
        have hd'_minus : HasDerivAt (fun r : ℝ ↦ deriv (fun y : ℝ ↦ (f : C(EReal, ℝ)) y) (u - r))
            (-g (u - s : ℝ)) s := by
          have hval := laplacianEReal_apply_coe f (u - s)
          change g (u - s : ℝ) = deriv (deriv (fun y : ℝ ↦ (f : C(EReal, ℝ)) y)) (u - s) at hval
          rw [hval]
          simpa [Function.comp_def] using
            (hf1.differentiable (by norm_num)).differentiableAt.hasDerivAt.comp s
              ((hasDerivAt_id s).const_sub u)
        have hdh' : HasDerivAt h' (g (u + s : ℝ) + g (u - s : ℝ)) s := by
          convert (hd'_plus.sub hd'_minus) using 1
          ring
        have hts : HasDerivAt (fun r : ℝ ↦ t - r) (-1) s := by
          simpa using (hasDerivAt_id s).const_sub t
        convert (hts.mul hdh').add hdh using 1
        ring
      have hcont_g : Continuous (fun s : ℝ ↦ (t - s) * (g (u + s : ℝ) + g (u - s : ℝ))) :=
        (continuous_const.sub continuous_id).mul
          ((g.continuous.comp (continuous_coe_real_ereal.comp
            (continuous_const.add continuous_id))).add
            (g.continuous.comp (continuous_coe_real_ereal.comp
              (continuous_const.sub continuous_id))))
      have hint := hcont_g.intervalIntegrable (μ := volume) 0 t
      have hrem : h t = ∫ s in (0 : ℝ)..t, (t - s) * (g (u + s : ℝ) + g (u - s : ℝ)) := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
        have hΦt : Φ t = h t := by simp [Φ]
        have hΦ0 : Φ 0 = 0 := by simp [Φ, h, h']; ring
        linarith
      have hconst_int :
          ∫ s in (0 : ℝ)..t, (t - s) * (2 * g (u : EReal)) = t ^ 2 * g (u : EReal) := by
        have hd_c : ∀ s ∈ Set.uIcc (0 : ℝ) t,
            HasDerivAt (fun r : ℝ ↦ -((t - r) ^ 2) * g (u : EReal))
              ((t - s) * (2 * g (u : EReal))) s := fun s _ ↦ by
          have h1 : HasDerivAt (fun r : ℝ ↦ t - r) (-1) s := by
            simpa using (hasDerivAt_id s).const_sub t
          convert ((h1.pow 2).neg).mul_const (g (u : EReal)) using 1
          ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_c
          (Continuous.intervalIntegrable (by fun_prop) 0 t)]
        ring
      have hdiff_eq :
          ((2 / t ^ 2) • (basicCosineFamily t (f : C(EReal, ℝ)) - f) - g) (u : EReal) =
            (t ^ 2)⁻¹ * ∫ s in (0 : ℝ)..t,
              (t - s) * ((g (u + s : ℝ) - g (u : EReal)) + (g (u - s : ℝ) - g (u : EReal))) := by
        have hsub_int := intervalIntegral.integral_sub hint
          (Continuous.intervalIntegrable
            (by fun_prop : Continuous fun s ↦ (t - s) * (2 * g (u : EReal))) 0 t)
        have heq_integrand :
            (fun s : ℝ ↦ (t - s) * (g (u + s : ℝ) + g (u - s : ℝ)) -
              (t - s) * (2 * g (u : EReal))) =
            fun s ↦ (t - s) *
              ((g (u + s : ℝ) - g (u : EReal)) + (g (u - s : ℝ) - g (u : EReal))) := by
          ext s; ring
        rw [heq_integrand, ← hrem, hconst_int] at hsub_int
        have hlhs : ((2 / t ^ 2) • (basicCosineFamily t (f : C(EReal, ℝ)) - f) - g) (u : EReal) =
            (t ^ 2)⁻¹ * (h t - t ^ 2 * g (u : EReal)) := by
          simp only [ContinuousMap.coe_sub, ContinuousMap.coe_smul, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul, basicCosineFamily_apply, translateEReal_coe, h]
          rw [show (u + -t : ℝ) = u - t by ring]
          field_simp [htp.ne']
        rw [hlhs, hsub_int]
      have htd : |t| < δ := by simpa [Real.dist_eq] using htdist
      have hG_small : ∀ s ∈ Icc (0 : ℝ) t,
          |(g (u + s : ℝ) - g (u : EReal)) + (g (u - s : ℝ) - g (u : EReal))| < ε := fun s hs ↦ by
        have hsp : |s| < δ := by rw [abs_of_nonneg hs.1]; linarith [hs.2, abs_of_pos htp]
        have hsn : |-s| < δ := by rwa [abs_neg]
        have h1 : |g (u + s : ℝ) - g (u : EReal)| < ε / 2 := by
          have hb := hδ_bound (x := s) (by simpa [Real.dist_eq] using hsp)
          rw [dist_eq_norm] at hb
          have hcoe : (G s - G 0) (u : EReal) = g (u + s : ℝ) - g (u : EReal) := by simp [G]
          rw [← hcoe, ← Real.norm_eq_abs]
          exact ((G s - G 0).norm_coe_le_norm (u : EReal)).trans_lt hb
        have h2 : |g (u - s : ℝ) - g (u : EReal)| < ε / 2 := by
          have hb := hδ_bound (x := -s) (by simpa [Real.dist_eq] using hsn)
          rw [dist_eq_norm] at hb
          have hcoe : (G (-s) - G 0) (u : EReal) = g (u - s : ℝ) - g (u : EReal) := by
            simp [G, sub_eq_add_neg]
          rw [← hcoe, ← Real.norm_eq_abs]
          exact ((G (-s) - G 0).norm_coe_le_norm (u : EReal)).trans_lt hb
        exact (abs_add_le _ _).trans_lt (by linarith)
      let integrand : ℝ → ℝ := fun s ↦
        (t - s) * ((g (u + s : ℝ) - g (u : EReal)) + (g (u - s : ℝ) - g (u : EReal)))
      have hint_abs : IntervalIntegrable (fun s : ℝ ↦ |integrand s|) volume 0 t :=
        (Continuous.abs (by
          refine (continuous_const.sub continuous_id).mul ?_
          exact ((g.continuous.comp (continuous_coe_real_ereal.comp
            (continuous_const.add continuous_id))).sub continuous_const).add
            ((g.continuous.comp (continuous_coe_real_ereal.comp
              (continuous_const.sub continuous_id))).sub continuous_const))).intervalIntegrable 0 t
      have hbound_int : |∫ s in (0 : ℝ)..t, integrand s| ≤ ∫ s in (0 : ℝ)..t, (t - s) * ε := by
        refine (intervalIntegral.abs_integral_le_integral_abs htp.le).trans
          (intervalIntegral.integral_mono_on htp.le hint_abs
            (Continuous.intervalIntegrable (by fun_prop) 0 t) fun s hs ↦ ?_)
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
        exact mul_le_mul_of_nonneg_left (hG_small s hs).le (sub_nonneg.mpr hs.2)
      have heps_int : ∫ s in (0 : ℝ)..t, (t - s) * ε = (t ^ 2 / 2) * ε := by
        have hd_e : ∀ s ∈ Set.uIcc (0 : ℝ) t,
            HasDerivAt (fun r : ℝ ↦ -((t - r) ^ 2 / 2) * ε) ((t - s) * ε) s := fun s _ ↦ by
          have h1 : HasDerivAt (fun r : ℝ ↦ t - r) (-1) s := by
            simpa using (hasDerivAt_id s).const_sub t
          convert (((h1.pow 2).div_const 2).neg).mul_const ε using 1
          ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_e
          (Continuous.intervalIntegrable (by fun_prop) 0 t)]
        ring
      rw [Real.norm_eq_abs, hdiff_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg t))]
      calc (t ^ 2)⁻¹ * |∫ s in (0 : ℝ)..t, integrand s|
          ≤ (t ^ 2)⁻¹ * ((t ^ 2 / 2) * ε) :=
            mul_le_mul_of_nonneg_left (hbound_int.trans_eq heps_int)
              (inv_nonneg.mpr (sq_nonneg t))
        _ = ε / 2 := by field_simp [htp.ne']
        _ < ε := half_lt_self hε

private lemma laplacianEReal_le_basicCosineFamily_generator :
    laplacianEReal ≤ basicCosineFamily.generator := by
  refine ⟨fun f hf ↦ ?_, fun f₁ f₂ h12 ↦ ?_⟩
  · rw [basicCosineFamily.generator_domain, basicCosineFamily.mem_domain_iff]
    exact ⟨laplacianEReal ⟨f, hf⟩, tendsto_basicCosineFamily_genQuot ⟨f, hf⟩⟩
  · have h12' : ((f₁ : C(EReal, ℝ)) : C(EReal, ℝ)) = (f₂ : C(EReal, ℝ)) := h12
    have hdom : (f₁ : C(EReal, ℝ)) ∈ basicCosineFamily.domain := by
      rw [← basicCosineFamily.generator_domain]; exact h12' ▸ f₂.2
    have heq : f₂ = ⟨(f₁ : C(EReal, ℝ)), by rw [basicCosineFamily.generator_domain]; exact hdom⟩ :=
      Subtype.ext h12'.symm
    rw [heq]
    exact (basicCosineFamily.generator_apply_eq_of_tendsto hdom
      (tendsto_basicCosineFamily_genQuot f₁)).symm

private lemma integrableOn_exp_mul_g (g : C(EReal, ℝ)) (x : ℝ) :
    IntegrableOn (fun y : ℝ ↦ Real.exp y * g y) (Iic x) ∧
      IntegrableOn (fun y : ℝ ↦ Real.exp (-y) * g y) (Ioi x) := by
  refine ⟨?_, ?_⟩
  · refine ((integrableOn_exp_mul_Iic one_pos x).const_mul ‖g‖).mono'
      (Continuous.aestronglyMeasurable
        (Real.continuous_exp.mul (g.continuous.comp continuous_coe_real_ereal)))
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos y), one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm (y : EReal)) (Real.exp_pos y).le
  · refine ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) x).const_mul ‖g‖).mono'
      (Continuous.aestronglyMeasurable
        ((Real.continuous_exp.comp continuous_neg).mul
          (g.continuous.comp continuous_coe_real_ereal)))
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-y)), neg_one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm (y : EReal)) (Real.exp_pos (-y)).le

private lemma tendsto_exp_Iic_limit (g : C(EReal, ℝ)) {L : Filter ℝ}
    [L.IsCountablyGenerated] {m : ℝ} (hm : ∀ s : ℝ, Tendsto (fun x : ℝ ↦ g (x + s : ℝ)) L (𝓝 m)) :
    Tendsto (fun x : ℝ ↦ Real.exp (-x) * ∫ y in Iic x, Real.exp y * g y) L (𝓝 m) := by
  have hshift : ∀ x : ℝ, Real.exp (-x) * ∫ y in Iic x, Real.exp y * g y =
      ∫ s in Iic (0 : ℝ), Real.exp s * g (x + s : ℝ) := fun x ↦ by
    rw [← MeasureTheory.integral_const_mul]
    rw [setIntegral_congr_fun measurableSet_Iic fun y _ ↦ by
      change Real.exp (-x) * (Real.exp y * g y) = Real.exp (y - x) * g y
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring]
    simp_rw [← MeasureTheory.integral_indicator measurableSet_Iic]
    have hind : ∀ y : ℝ,
        Set.indicator (Iic x) (fun y ↦ Real.exp (y - x) * g y) y =
          Set.indicator (Iic (0 : ℝ)) (fun s ↦ Real.exp s * g (x + s : ℝ)) (y - x) := fun y ↦ by
      simp only [Set.indicator, Set.mem_Iic]
      split_ifs with h1 h2 h2
      · rw [add_sub_cancel]
      · exfalso; linarith
      · exfalso; linarith
      · rfl
    simp_rw [hind]
    exact MeasureTheory.integral_sub_right_eq_self
      (Set.indicator (Iic 0) (fun s ↦ Real.exp s * g (x + s : ℝ))) x
  simp_rw [hshift]
  rw [show m = ∫ s in Iic (0 : ℝ), Real.exp s * m by
    rw [MeasureTheory.integral_mul_const,
      show (fun s : ℝ ↦ Real.exp s) = fun s ↦ Real.exp (1 * s) from funext fun s ↦ by rw [one_mul],
      integral_exp_mul_Iic one_pos 0]; simp]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun s : ℝ ↦ Real.exp s * ‖g‖) ?_ ?_ ?_ (ae_of_all _ fun s ↦ tendsto_const_nhds.mul (hm s))
  · exact Eventually.of_forall fun x ↦ Continuous.aestronglyMeasurable
      (Real.continuous_exp.mul (g.continuous.comp
        (continuous_coe_real_ereal.comp (continuous_const.add continuous_id))))
  · refine Eventually.of_forall fun x ↦ ae_of_all _ fun s ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos s)]
    exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (Real.exp_pos s).le
  · exact ((integrableOn_exp_mul_Iic one_pos 0).congr_fun
      (fun s _ ↦ by rw [one_mul]) measurableSet_Iic).integrable.mul_const ‖g‖

private lemma tendsto_exp_Ioi_limit (g : C(EReal, ℝ)) {L : Filter ℝ}
    [L.IsCountablyGenerated] {m : ℝ} (hm : ∀ s : ℝ, Tendsto (fun x : ℝ ↦ g (x + s : ℝ)) L (𝓝 m)) :
    Tendsto (fun x : ℝ ↦ Real.exp x * ∫ y in Ioi x, Real.exp (-y) * g y) L (𝓝 m) := by
  have hshift : ∀ x : ℝ, Real.exp x * ∫ y in Ioi x, Real.exp (-y) * g y =
      ∫ s in Ioi (0 : ℝ), Real.exp (-s) * g (x + s : ℝ) := fun x ↦ by
    rw [← MeasureTheory.integral_const_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
      change Real.exp x * (Real.exp (-y) * g y) = Real.exp (-(y - x)) * g y
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring]
    simp_rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
    have hind : ∀ y : ℝ,
        Set.indicator (Ioi x) (fun y ↦ Real.exp (-(y - x)) * g y) y =
          Set.indicator (Ioi (0 : ℝ)) (fun s ↦ Real.exp (-s) * g (x + s : ℝ)) (y - x) := fun y ↦ by
      simp only [Set.indicator, Set.mem_Ioi]
      split_ifs with h1 h2 h2
      · rw [add_sub_cancel]
      · exfalso; linarith
      · exfalso; linarith
      · rfl
    simp_rw [hind]
    exact MeasureTheory.integral_sub_right_eq_self
      (Set.indicator (Ioi 0) (fun s ↦ Real.exp (-s) * g (x + s : ℝ))) x
  simp_rw [hshift]
  rw [show m = ∫ s in Ioi (0 : ℝ), Real.exp (-s) * m by
    rw [MeasureTheory.integral_mul_const,
      show (fun s : ℝ ↦ Real.exp (-s)) = fun s ↦ Real.exp ((-1 : ℝ) * s)
        from funext fun s ↦ by rw [neg_one_mul],
      integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0]; simp]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun s : ℝ ↦ Real.exp (-s) * ‖g‖) ?_ ?_ ?_ (ae_of_all _ fun s ↦ tendsto_const_nhds.mul (hm s))
  · exact Eventually.of_forall fun x ↦ Continuous.aestronglyMeasurable
      ((Real.continuous_exp.comp continuous_neg).mul (g.continuous.comp
        (continuous_coe_real_ereal.comp (continuous_const.add continuous_id))))
  · refine Eventually.of_forall fun x ↦ ae_of_all _ fun s ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-s))]
    exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (Real.exp_pos (-s)).le
  · exact ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).congr_fun
      (fun s _ ↦ by rw [neg_one_mul]) measurableSet_Ioi).integrable.mul_const ‖g‖

private lemma exists_mem_domain_one_sub_laplacianEReal_eq (g : C(EReal, ℝ)) :
    ∃ f : laplacianEReal.domain, (1 : ℝ) • (f : C(EReal, ℝ)) - laplacianEReal f = g := by
  let J₁ : ℝ → ℝ := fun x ↦ ∫ y in Iic x, Real.exp y * g y
  let J₂ : ℝ → ℝ := fun x ↦ ∫ y in Ioi x, Real.exp (-y) * g y
  let fR : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (Real.exp (-x) * J₁ x + Real.exp x * J₂ x)
  let dfR : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (-(Real.exp (-x) * J₁ x) + Real.exp x * J₂ x)
  have hJ₁_deriv : ∀ x : ℝ, HasDerivAt J₁ (Real.exp x * g x) x := fun x ↦ by
    have hsplit : ∀ u : ℝ, J₁ u = J₁ 0 + ∫ y in (0 : ℝ)..u, Real.exp y * g y := fun u ↦ by
      have h := intervalIntegral.integral_Iic_sub_Iic
        (integrableOn_exp_mul_g g 0).1 (integrableOn_exp_mul_g g u).1
      linarith
    have hint := Continuous.intervalIntegrable (μ := volume)
      (Real.continuous_exp.mul (g.continuous.comp continuous_coe_real_ereal)) 0 x
    have hcont := (Real.continuous_exp.mul
      (g.continuous.comp continuous_coe_real_ereal)).continuousAt (x := x)
    have hd := (intervalIntegral.integral_hasDerivAt_right hint
      (Continuous.stronglyMeasurableAtFilter
        (Real.continuous_exp.mul (g.continuous.comp continuous_coe_real_ereal)) _ _)
      hcont).const_add (J₁ 0)
    exact hd.congr_of_eventuallyEq (Eventually.of_forall hsplit)
  have hJ₂_deriv : ∀ x : ℝ, HasDerivAt J₂ (-(Real.exp (-x) * g x)) x := fun x ↦ by
    have hsplit : ∀ u : ℝ, J₂ u = J₂ 0 - ∫ y in (0 : ℝ)..u, Real.exp (-y) * g y := fun u ↦ by
      have h := intervalIntegral.integral_interval_add_Ioi
        (integrableOn_exp_mul_g g 0).2 (integrableOn_exp_mul_g g u).2
      linarith
    have hint := Continuous.intervalIntegrable (μ := volume)
      ((Real.continuous_exp.comp continuous_neg).mul
        (g.continuous.comp continuous_coe_real_ereal)) 0 x
    have hcont := ((Real.continuous_exp.comp continuous_neg).mul
      (g.continuous.comp continuous_coe_real_ereal)).continuousAt (x := x)
    have hd := (intervalIntegral.integral_hasDerivAt_right hint
      (Continuous.stronglyMeasurableAtFilter
        ((Real.continuous_exp.comp continuous_neg).mul
          (g.continuous.comp continuous_coe_real_ereal)) _ _) hcont).const_sub (J₂ 0)
    exact hd.congr_of_eventuallyEq (Eventually.of_forall hsplit)
  have hfR_deriv : ∀ x : ℝ, HasDerivAt fR (dfR x) x := fun x ↦ by
    have h1 := ((hasDerivAt_id x).fun_neg.exp).fun_mul (hJ₁_deriv x)
    have h2 := ((hasDerivAt_id x).exp).fun_mul (hJ₂_deriv x)
    refine ((h1.fun_add h2).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    simp only [id_eq]
    have hexp : Real.exp (-x) * (Real.exp x * g x) = g x := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have hexp2 : Real.exp x * (Real.exp (-x) * g x) = g x := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    dsimp only [dfR]
    rw [hexp, mul_neg (Real.exp x), hexp2]
    ring
  have hdfR_deriv : ∀ x : ℝ, HasDerivAt dfR (fR x - g x) x := fun x ↦ by
    have h1 := (((hasDerivAt_id x).fun_neg.exp).fun_mul (hJ₁_deriv x)).fun_neg
    have h2 := ((hasDerivAt_id x).exp).fun_mul (hJ₂_deriv x)
    refine ((h1.fun_add h2).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    simp only [id_eq]
    have hexp : Real.exp (-x) * (Real.exp x * g x) = g x := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have hexp2 : Real.exp x * (Real.exp (-x) * g x) = g x := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    dsimp only [fR]
    rw [hexp, mul_neg (Real.exp x), hexp2]
    ring
  have hfR_cont : Continuous fR := continuous_iff_continuousAt.mpr fun x ↦
    (hfR_deriv x).continuousAt
  have hlim_I₁_top := tendsto_exp_Iic_limit g (L := atTop) fun s ↦
    ((g.continuous.tendsto ⊤).comp EReal.tendsto_coe_atTop).comp
      (tendsto_id.atTop_add tendsto_const_nhds)
  have hlim_I₂_top := tendsto_exp_Ioi_limit g (L := atTop) fun s ↦
    ((g.continuous.tendsto ⊤).comp EReal.tendsto_coe_atTop).comp
      (tendsto_id.atTop_add tendsto_const_nhds)
  have hlim_I₁_bot := tendsto_exp_Iic_limit g (L := atBot) fun s ↦
    ((g.continuous.tendsto ⊥).comp EReal.tendsto_coe_atBot).comp
      (tendsto_id.atBot_add tendsto_const_nhds)
  have hlim_I₂_bot := tendsto_exp_Ioi_limit g (L := atBot) fun s ↦
    ((g.continuous.tendsto ⊥).comp EReal.tendsto_coe_atBot).comp
      (tendsto_id.atBot_add tendsto_const_nhds)
  have hfR_bot : Tendsto fR atBot (𝓝 (g ⊥)) := by
    rw [show g ⊥ = (1 / 2 : ℝ) * (g ⊥ + g ⊥) by ring]
    exact tendsto_const_nhds.mul (hlim_I₁_bot.add hlim_I₂_bot)
  have hfR_top : Tendsto fR atTop (𝓝 (g ⊤)) := by
    rw [show g ⊤ = (1 / 2 : ℝ) * (g ⊤ + g ⊤) by ring]
    exact tendsto_const_nhds.mul (hlim_I₁_top.add hlim_I₂_top)
  let f : C(EReal, ℝ) := mkEReal fR hfR_cont (g ⊥) (g ⊤) hfR_bot hfR_top
  have hf_diff1 : deriv (fun x : ℝ ↦ f x) = dfR := funext fun x ↦ (hfR_deriv x).deriv
  have hf_diff2 : ∀ x : ℝ, deriv (deriv (fun y : ℝ ↦ f y)) x = (f - g) x := fun x ↦ by
    rw [hf_diff1]
    exact (hdfR_deriv x).deriv
  have hf_cd2 : ContDiff ℝ 2 (fun x : ℝ ↦ f x) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hfR_deriv x).differentiableAt, fun h ↦ absurd h (by decide), ?_⟩
    rw [hf_diff1, show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hdfR_deriv x).differentiableAt, fun h ↦ absurd h (by decide), ?_⟩
    rw [contDiff_zero, show deriv dfR = fun x ↦ fR x - g x from funext fun x ↦ (hdfR_deriv x).deriv]
    exact hfR_cont.sub (g.continuous.comp continuous_coe_real_ereal)
  have hf_dom : f ∈ laplacianEReal.domain := ⟨hf_cd2, f - g, hf_diff2⟩
  refine ⟨⟨f, hf_dom⟩, ?_⟩
  ext x
  cases x using EReal.rec with
  | bot => simp [laplacianEReal_apply_bot ⟨f, hf_dom⟩, f]
  | coe y =>
      simp only [ContinuousMap.coe_sub, ContinuousMap.coe_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, one_mul, laplacianEReal_apply_coe ⟨f, hf_dom⟩ y, hf_diff2 y]
      ring
  | top => simp [laplacianEReal_apply_top ⟨f, hf_dom⟩, f]

/-- Identification of the infinitesimal generator of `basicCosineFamily`:
`basicCosineFamily.generator = laplacianEReal`. -/
theorem basicCosineFamily_generator_eq :
    basicCosineFamily.generator = laplacianEReal := by
  have hb := basicCosineFamily.weierstrassSemigroup_hasGrowthBound basicCosineFamily_hasUniformBound
  have hgenW := basicCosineFamily.weierstrassSemigroup_generator_eq
    basicCosineFamily_hasUniformBound
  have hle : laplacianEReal ≤
      (basicCosineFamily.weierstrassSemigroup basicCosineFamily_hasUniformBound).generator := by
    rw [hgenW]
    exact laplacianEReal_le_basicCosineFamily_generator
  have hmax := (basicCosineFamily.weierstrassSemigroup
    basicCosineFamily_hasUniformBound).generator_eq_of_le_of_surjective hb zero_lt_one hle
    exists_mem_domain_one_sub_laplacianEReal_eq
  rw [hgenW] at hmax
  exact hmax.symm

/-- Cartesian product cosine family $C_D(t)(f_i) = (C(t) f_i)$ on $\mathfrak{G}_k$. -/
def productCosineFamily (k : ℕ) : StronglyContinuousCosineFamily (GkSpace k) :=
  StronglyContinuousCosineFamily.pi fun _ : Fin k ↦ basicCosineFamily

@[simp, grind =]
theorem productCosineFamily_apply (k : ℕ) (t : ℝ) (f : GkSpace k) (i : Fin k) :
    productCosineFamily k t f i = basicCosineFamily t (f i) := by
  simp [productCosineFamily]

/-- `productCosineFamily k` has uniform operator-norm bound `1`. -/
theorem productCosineFamily_hasUniformBound (k : ℕ) :
    (productCosineFamily k).HasUniformBound 1 :=
  StronglyContinuousCosineFamily.hasUniformBound_pi _ zero_le_one
    fun _ ↦ basicCosineFamily_hasUniformBound

/-- Domain characterization for the generator of `productCosineFamily k`. -/
theorem mem_productCosineFamily_domain_iff (k : ℕ) (f : GkSpace k) :
    f ∈ (productCosineFamily k).domain ↔ ∀ i : Fin k, f i ∈ laplacianEReal.domain := by
  rw [productCosineFamily, StronglyContinuousCosineFamily.mem_pi_domain_iff]
  simp_rw [← basicCosineFamily.generator_domain, basicCosineFamily_generator_eq]

/-- Coordinate evaluation of `(productCosineFamily k).generator`. -/
theorem productCosineFamily_generator_apply (k : ℕ) (f : (productCosineFamily k).domain)
    (i : Fin k) :
    (productCosineFamily k).generator
        ⟨(f : GkSpace k), by rw [(productCosineFamily k).generator_domain]; exact f.2⟩ i =
      laplacianEReal
        ⟨(f : GkSpace k) i, (mem_productCosineFamily_domain_iff k f).mp f.2 i⟩ := by
  dsimp only [productCosineFamily]
  have hpi := StronglyContinuousCosineFamily.pi_generator_apply
    (fun _ : Fin k ↦ basicCosineFamily) f i
  rw [hpi]
  have h1 : (f : GkSpace k) i ∈ basicCosineFamily.domain :=
    (StronglyContinuousCosineFamily.mem_pi_domain_iff
      (fun _ : Fin k ↦ basicCosineFamily) (f : GkSpace k)).mp f.2 i
  have h2 : (f : GkSpace k) i ∈ laplacianEReal.domain :=
    (mem_productCosineFamily_domain_iff k f).mp f.2 i
  have hcongr : ∀ (S : C(EReal, ℝ) →ₗ.[ℝ] C(EReal, ℝ)) (h : basicCosineFamily.generator = S)
      (h1' : (f : GkSpace k) i ∈ basicCosineFamily.generator.domain)
      (h2' : (f : GkSpace k) i ∈ S.domain),
      basicCosineFamily.generator ⟨(f : GkSpace k) i, h1'⟩ = S ⟨(f : GkSpace k) i, h2'⟩ := by
    rintro S rfl h1' h2'; rfl
  exact hcongr laplacianEReal basicCosineFamily_generator_eq
    (by rw [basicCosineFamily.generator_domain]; exact h1) h2

end CosineFamilies

/-! ### 6. Non-vacuity and separation witnesses -/

section Witnesses

/-- Positive witness: constant functions belong to `F0Submodule 2`. -/
theorem exists_mem_F0Submodule_fin_two :
    ∃ f : FkSpace 2, f ∈ F0Submodule 2 :=
  ⟨0, Submodule.zero_mem _⟩

/-- Separation witness: `F0Submodule 2` is a proper subspace of `FkSpace 2`. -/
theorem exists_not_mem_F0Submodule_fin_two :
    ∃ f : FkSpace 2, f ∉ F0Submodule 2 := by
  refine ⟨fun i ↦ if i = 0 then ContinuousMap.const _ 1 else 0, fun h ↦ ?_⟩
  have h01 := h 0 1
  simp at h01

/-- Positive witness: constant functions belong to `laplacianEReal.domain`. -/
theorem exists_mem_laplacianEReal_domain :
    ∃ f : C(EReal, ℝ), f ∈ laplacianEReal.domain :=
  ⟨ContinuousMap.const _ 1, contDiff_const, 0, fun x ↦ by simp⟩

/-- Negative witness: the continuous sigmoid `x ↦ |x| / (1 + |x|)` fails differentiability at
`0`, hence lies in `C(EReal, ℝ) \ laplacianEReal.domain`. -/
theorem exists_not_mem_laplacianEReal_domain :
    ∃ f : C(EReal, ℝ), f ∉ laplacianEReal.domain := by
  let φ : ℝ → ℝ := fun x ↦ |x| / (1 + |x|)
  have hφ_cont : Continuous φ :=
    continuous_abs.div (continuous_const.add continuous_abs) fun x ↦ by positivity
  have hφ_lim : Tendsto φ atTop (𝓝 1) := by
    have hrew : ∀ᶠ x in atTop, φ x = 1 - (1 + x)⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hne : 1 + x ≠ 0 := by linarith
      simp only [φ, abs_of_pos hx]
      field_simp [hne]
      ring
    have hinv : Tendsto (fun x : ℝ ↦ 1 - (1 + x)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_mono (fun x : ℝ ↦ le_add_of_nonneg_left zero_le_one) tendsto_id))
    exact hinv.congr' (hrew.mono fun _ h ↦ h.symm)
  have hφ_bot : Tendsto φ atBot (𝓝 1) :=
    (hφ_lim.comp tendsto_neg_atBot_atTop).congr fun x ↦ by simp [φ]
  refine ⟨mkEReal φ hφ_cont 1 1 hφ_bot hφ_lim, fun ⟨hcd, _⟩ ↦ ?_⟩
  have hdiff : DifferentiableAt ℝ φ 0 := (hcd.differentiable (by norm_num)).differentiableAt
  have hright : HasDerivWithinAt φ 1 (Ici 0) 0 := by
    have hd : HasDerivAt (fun x : ℝ ↦ x / (1 + x)) 1 0 := by
      simpa using
        (hasDerivAt_id (0 : ℝ)).fun_div ((hasDerivAt_id (0 : ℝ)).const_add 1) (by norm_num)
    exact hd.hasDerivWithinAt.congr (fun x hx ↦ by simp [φ, abs_of_nonneg hx]) (by simp [φ])
  have hleft : HasDerivWithinAt φ (-1) (Iic 0) 0 := by
    have hd : HasDerivAt (fun x : ℝ ↦ (-x) / (1 + -x)) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).fun_neg.fun_div
        (((hasDerivAt_id (0 : ℝ)).fun_neg).const_add 1) (by norm_num)
    exact hd.hasDerivWithinAt.congr (fun x hx ↦ by simp [φ, abs_of_nonpos hx]) (by simp [φ])
  have eq1 : deriv φ 0 = 1 :=
    UniqueDiffWithinAt.eq_deriv (Ici 0) (uniqueDiffWithinAt_Ici 0)
      hdiff.hasDerivAt.hasDerivWithinAt hright
  have eq2 : deriv φ 0 = -1 :=
    UniqueDiffWithinAt.eq_deriv (Iic 0) (uniqueDiffWithinAt_Iic 0)
      hdiff.hasDerivAt.hasDerivWithinAt hleft
  linarith

end Witnesses

end Papers.arxiv_2406_16800
