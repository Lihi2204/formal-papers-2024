module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Om Kalthoum Wanassi, Delfim F. M. Torres,
   "Modeling Blood Alcohol Concentration Using Fractional Differential Equations Based on the
   $\psi$-Caputo Derivative", arXiv:2402.10319 (v1), https://arxiv.org/abs/2402.10319, DOI:
   https://doi.org/10.1002/mma.10002. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.PsiCaputo
public import PaperLib.Analysis.FractionalCalculus.PrabhakarKernel
public import PaperLib.Analysis.FractionalCalculus.PrabhakarOperator
public import PaperLib.Analysis.LaplaceTransform.VolterraConvolution
public import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Generalized $\psi$-Laplace Transform and $\psi$-Fractional Calculus Preliminaries

Formalizes the Section 2 preliminaries of Wanassi and Torres (`arXiv:2402.10319v1`) on top of
canonical `PaperLib` carriers (`MeasureTheory.psiRiemannLiouvilleIntegral`,
`MeasureTheory.psiCaputoDeriv`, `Real.mittagLeffler`, `Complex.mittagLeffler`,
`LaplaceTransform.realLaplaceTransform`, and `PaleyWiener.oneSidedLaplace`):

- Half-line increasing $C^1$ scale functions (`IsPsiScaleOnIci`) with concrete witnesses
  (`id`, affine $a_1 + a_2 t$, shifted power $(t + c)^p$, and constant non-witness).
- The left-sided $\psi$-Riemann–Liouville fractional derivative (`psiRiemannLiouvilleDeriv`).
- The generalized $\psi$-Laplace transform (`realPsiLaplaceTransform`, `psiLaplaceTransform`),
  $\psi$-exponential order (`IsPsiExpOrder`), and $\psi$-convolution (`psiConvolution`).
- Change-of-variables conjugation between $\psi$-Laplace / $\psi$-Caputo operators and their
  classical counterparts, Lerch uniqueness for $\mathcal{L}_\psi$, the $\psi$-convolution theorem,
  the $\psi$-Laplace transform of the $\psi$-Caputo derivative, and the $\psi$-Laplace transforms
  of one- and two-parameter Mittag-Leffler functions.

## Main declarations

- `Papers.arxiv_2402_10319.IsPsiScaleOnIci`
- `Papers.arxiv_2402_10319.psiRiemannLiouvilleDerivOrder`,
  `Papers.arxiv_2402_10319.psiRiemannLiouvilleDeriv`
- `Papers.arxiv_2402_10319.realPsiLaplaceTransform`,
  `Papers.arxiv_2402_10319.psiLaplaceTransform`,
  `Papers.arxiv_2402_10319.IsPsiExpOrder`,
  `Papers.arxiv_2402_10319.psiConvolution`
- `Papers.arxiv_2402_10319.eqOn_of_realPsiLaplaceTransform_eq`
- `Papers.arxiv_2402_10319.realPsiLaplaceTransform_psiConvolution`
- `Papers.arxiv_2402_10319.realPsiLaplaceTransform_psiCaputoDeriv`
- `Papers.arxiv_2402_10319.realPsiLaplaceTransform_mittagLefflerOne`,
  `Papers.arxiv_2402_10319.realPsiLaplaceTransform_rpow_mul_mittagLeffler`,
  `Papers.arxiv_2402_10319.psiLaplaceTransform_mittagLefflerOne`,
  `Papers.arxiv_2402_10319.psiLaplaceTransform_rpow_mul_mittagLeffler`
- `Papers.arxiv_2402_10319.psiCaputoDeriv_comp_eq_caputoDeriv`

## Source correspondence

* `Wanassi_Torres-accepted.tex` (`arXiv:2402.10319v1`):
  - Definition 1: canonical
    `MeasureTheory.psiRiemannLiouvilleIntegral`, with `psiRiemannLiouvilleIntegral_id` and
    `psiRiemannLiouvilleIntegral_log` imported from `PsiCaputo`.
  - Definition 2: `psiRiemannLiouvilleDerivOrder`,
    `psiRiemannLiouvilleDeriv`.
  - Definition 3: canonical `MeasureTheory.psiCaputoDeriv`
    and `MeasureTheory.psiCaputoDerivOrder`.
  - Definition 4: canonical `Complex.mittagLefflerOne`,
    `Complex.mittagLeffler`, `Real.mittagLefflerOne`, `Real.mittagLeffler`.
  - Definition 5 (L258–270): `realPsiLaplaceTransform`, `psiLaplaceTransform`.
  - Definition 6 (L272–282): `IsPsiExpOrder`.
  - Lemma 7: `realPsiLaplaceTransform_psiCaputoDeriv`.
  - Lemma 8:
    `realPsiLaplaceTransform_mittagLefflerOne`, `realPsiLaplaceTransform_rpow_mul_mittagLeffler`,
    `psiLaplaceTransform_mittagLefflerOne`, `psiLaplaceTransform_rpow_mul_mittagLeffler`.
  - Remark 9: `psiCaputoDeriv_comp_eq_caputoDeriv`.

## Formalization Notes

None in this module. (For complex arguments in Lemma 8, integrability of the Laplace integral
requires $\mathrm{Re}(s) > 0$, $\mathrm{Re}(\beta) > 0$, and the strip bound
$\|\lambda\| e^{\pi |\mathrm{Im}(\alpha)| / 2} < (\mathrm{Re}\,s)^{\mathrm{Re}\,\alpha}$;
for real $s > 0$ and real $\alpha, \beta > 0$, this reduces to $|\lambda / s^\alpha| < 1$.)
-/

public section

open Filter MeasureTheory PaperLib.MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2402_10319

/-! ### Increasing $C^1$ Scale Functions on Half-Lines -/

section HalfLineScale

/-- Predicate asserting that $\psi : \mathbb{R} \to \mathbb{R}$ is a $C^1$ strictly increasing
scale function on $[a, \infty)$ with strictly positive derivative and $\lim_{t \to \infty} \psi(t)
= \infty$. -/
def IsPsiScaleOnIci (a : ℝ) (ψ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 ψ (Ici a) ∧
    (∀ t ∈ Ici a, 0 < derivWithin ψ (Ici a) t) ∧
    Tendsto ψ atTop atTop

lemma isPsiScaleOnIci_def (a : ℝ) (ψ : ℝ → ℝ) :
    IsPsiScaleOnIci a ψ =
      (ContDiffOn ℝ 1 ψ (Ici a) ∧
        (∀ t ∈ Ici a, 0 < derivWithin ψ (Ici a) t) ∧
        Tendsto ψ atTop atTop) := by
  rw [IsPsiScaleOnIci]

@[simp, grind =] theorem isPsiScaleOnIci_iff {a : ℝ} {ψ : ℝ → ℝ} :
    IsPsiScaleOnIci a ψ ↔
      ContDiffOn ℝ 1 ψ (Ici a) ∧
        (∀ t ∈ Ici a, 0 < derivWithin ψ (Ici a) t) ∧
        Tendsto ψ atTop atTop := by
  rw [isPsiScaleOnIci_def]

/-- An `IsPsiScaleOnIci a ψ` function is $C^1$ on `[a, ∞)`. -/
theorem IsPsiScaleOnIci.contDiffOn {a : ℝ} {ψ : ℝ → ℝ} (hψ : IsPsiScaleOnIci a ψ) :
    ContDiffOn ℝ 1 ψ (Ici a) := (isPsiScaleOnIci_iff.mp hψ).1

/-- An `IsPsiScaleOnIci a ψ` function is continuous on `[a, ∞)`. -/
theorem IsPsiScaleOnIci.continuousOn {a : ℝ} {ψ : ℝ → ℝ} (hψ : IsPsiScaleOnIci a ψ) :
    ContinuousOn ψ (Ici a) := hψ.contDiffOn.continuousOn

/-- An `IsPsiScaleOnIci a ψ` function tends to $+\infty$ at $+\infty$. -/
theorem IsPsiScaleOnIci.tendsto_atTop {a : ℝ} {ψ : ℝ → ℝ} (hψ : IsPsiScaleOnIci a ψ) :
    Tendsto ψ atTop atTop := (isPsiScaleOnIci_iff.mp hψ).2.2

/-- Restriction of `IsPsiScaleOnIci a ψ` to any compact subinterval `[a, b]` with `a < b`. -/
theorem IsPsiScaleOnIci.isIncreasingC1On {a b : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsPsiScaleOnIci a ψ) (hab : a < b) : IsIncreasingC1On a b ψ := by
  refine ⟨hψ.contDiffOn.mono Icc_subset_Ici_self, fun t ht ↦ ?_⟩
  have hd : HasDerivWithinAt ψ (derivWithin ψ (Ici a) t) (Ici a) t :=
    ((hψ.contDiffOn.differentiableOn one_ne_zero) t (Icc_subset_Ici_self ht)).hasDerivWithinAt
  rw [(hd.mono Icc_subset_Ici_self).derivWithin (uniqueDiffOn_Icc hab t ht)]
  exact (isPsiScaleOnIci_iff.mp hψ).2.1 t (Icc_subset_Ici_self ht)

/-- On $(a, \infty)$, `deriv ψ` equals `derivWithin ψ (Ici a)` and is strictly positive. -/
theorem IsPsiScaleOnIci.deriv_eq_derivWithin {a t : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsPsiScaleOnIci a ψ) (ht : t ∈ Ioi a) :
    deriv ψ t = derivWithin ψ (Ici a) t := by
  have hd : HasDerivWithinAt ψ (derivWithin ψ (Ici a) t) (Ici a) t :=
    ((hψ.contDiffOn.differentiableOn one_ne_zero) t (Ioi_subset_Ici_self ht)).hasDerivWithinAt
  exact (hd.hasDerivAt (Ici_mem_nhds ht)).deriv

/-- At every $t > a$, `HasDerivAt ψ (deriv ψ t) t`. -/
theorem IsPsiScaleOnIci.hasDerivAt {a t : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsPsiScaleOnIci a ψ) (ht : t ∈ Ioi a) :
    HasDerivAt ψ (deriv ψ t) t := by
  rw [hψ.deriv_eq_derivWithin ht]
  have hd : HasDerivWithinAt ψ (derivWithin ψ (Ici a) t) (Ici a) t :=
    ((hψ.contDiffOn.differentiableOn one_ne_zero) t (Ioi_subset_Ici_self ht)).hasDerivWithinAt
  exact hd.hasDerivAt (Ici_mem_nhds ht)

/-- At every $t > a$, `0 < deriv ψ t`. -/
theorem IsPsiScaleOnIci.deriv_pos {a t : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsPsiScaleOnIci a ψ) (ht : t ∈ Ioi a) : 0 < deriv ψ t := by
  rw [hψ.deriv_eq_derivWithin ht]
  exact (isPsiScaleOnIci_iff.mp hψ).2.1 t (Ioi_subset_Ici_self ht)

/-- An `IsPsiScaleOnIci a ψ` scale is strictly increasing on `[a, ∞)`. -/
theorem IsPsiScaleOnIci.strictMonoOn {a : ℝ} {ψ : ℝ → ℝ} (hψ : IsPsiScaleOnIci a ψ) :
    StrictMonoOn ψ (Ici a) :=
  strictMonoOn_of_deriv_pos (convex_Ici a) hψ.continuousOn fun _ ht ↦
    hψ.deriv_pos (interior_Ici (a := a) ▸ ht)

/-- Image of `[a, ∞)` under an `IsPsiScaleOnIci a ψ` scale is `[ψ a, ∞)`. -/
theorem IsPsiScaleOnIci.image_Ici {a : ℝ} {ψ : ℝ → ℝ} (hψ : IsPsiScaleOnIci a ψ) :
    ψ '' Ici a = Ici (ψ a) := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact hψ.strictMonoOn.monotoneOn self_mem_Ici ht ht
  · intro hy
    obtain ⟨b, hb⟩ : ∃ b, a ≤ b ∧ y ≤ ψ b := by
      have h1 : ∀ᶠ t in atTop, y ≤ ψ t := hψ.tendsto_atTop.eventually (eventually_ge_atTop y)
      obtain ⟨M, hM⟩ := eventually_atTop.mp h1
      exact ⟨max a M, le_max_left _ _, hM (max a M) (le_max_right _ _)⟩
    have himg : ψ '' Icc a b = Icc (ψ a) (ψ b) :=
      (hψ.continuousOn.mono Icc_subset_Ici_self).image_Icc_of_monotoneOn hb.1
        (hψ.strictMonoOn.monotoneOn.mono Icc_subset_Ici_self)
    have hy_mem : y ∈ ψ '' Icc a b := himg ▸ ⟨hy, hb.2⟩
    rcases hy_mem with ⟨t, ht, rfl⟩
    exact ⟨t, ht.1, rfl⟩

/-- Image of `(a, ∞)` under an `IsPsiScaleOnIci a ψ` scale is `(ψ a, ∞)`. -/
theorem IsPsiScaleOnIci.image_Ioi {a : ℝ} {ψ : ℝ → ℝ} (hψ : IsPsiScaleOnIci a ψ) :
    ψ '' Ioi a = Ioi (ψ a) := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact hψ.strictMonoOn self_mem_Ici (Ioi_subset_Ici_self ht) ht
  · intro hy
    have hy' : y ∈ ψ '' Ici a := hψ.image_Ici ▸ Ioi_subset_Ici_self hy
    rcases hy' with ⟨t, ht, rfl⟩
    refine ⟨t, lt_of_le_of_ne ht ?_, rfl⟩
    intro h
    exact (mem_Ioi.mp hy).ne (h ▸ rfl)

/-- Bijection between `[a, ∞)` and `[ψ a, ∞)` induced by `ψ`. -/
theorem IsPsiScaleOnIci.bijOn_Ici {a : ℝ} {ψ : ℝ → ℝ} (hψ : IsPsiScaleOnIci a ψ) :
    BijOn ψ (Ici a) (Ici (ψ a)) :=
  hψ.image_Ici ▸ hψ.strictMonoOn.injOn.bijOn_image

/-- Shifted inverse scale $\psi_{\mathrm{shift}}^{-1}(u) = \psi^{-1}(u + \psi(a))$ mapping
$[0, \infty)$ onto $[a, \infty)$. -/
noncomputable def psiShiftInv (a : ℝ) (ψ : ℝ → ℝ) (u : ℝ) : ℝ :=
  Function.invFunOn ψ (Ici a) (u + ψ a)

lemma psiShiftInv_def (a : ℝ) (ψ : ℝ → ℝ) (u : ℝ) :
    psiShiftInv a ψ u = Function.invFunOn ψ (Ici a) (u + ψ a) := by
  rw [psiShiftInv]

/-- `psiShiftInv a ψ` maps `[0, ∞)` into `[a, ∞)`. -/
theorem IsPsiScaleOnIci.mapsTo_psiShiftInv {a : ℝ} {ψ : ℝ → ℝ} (hψ : IsPsiScaleOnIci a ψ) :
    MapsTo (psiShiftInv a ψ) (Ici 0) (Ici a) := fun u hu ↦ by
  rw [psiShiftInv_def]
  have hu' : 0 ≤ u := mem_Ici.mp hu
  exact hψ.bijOn_Ici.surjOn.mapsTo_invFunOn (mem_Ici.mpr (by linarith))

/-- `psiShiftInv a ψ` maps `(0, ∞)` into `(a, ∞)`. -/
theorem IsPsiScaleOnIci.mapsTo_psiShiftInv_Ioi {a : ℝ} {ψ : ℝ → ℝ} (hψ : IsPsiScaleOnIci a ψ) :
    MapsTo (psiShiftInv a ψ) (Ioi 0) (Ioi a) := fun u hu ↦ by
  have hu' : 0 < u := mem_Ioi.mp hu
  have hmem : psiShiftInv a ψ u ∈ Ici a := hψ.mapsTo_psiShiftInv (Ioi_subset_Ici_self hu)
  have hval : ψ (psiShiftInv a ψ u) = u + ψ a := by
    rw [psiShiftInv_def]
    exact hψ.bijOn_Ici.invOn_invFunOn.2 (mem_Ici.mpr (by linarith))
  refine lt_of_le_of_ne hmem ?_
  intro h
  rw [← h] at hval
  linarith

/-- Right inverse identity: $\psi(\psi_{\mathrm{shift}}^{-1}(u)) = u + \psi(a)$ for $u \ge 0$. -/
theorem IsPsiScaleOnIci.apply_psiShiftInv {a u : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsPsiScaleOnIci a ψ) (hu : 0 ≤ u) :
    ψ (psiShiftInv a ψ u) = u + ψ a := by
  rw [psiShiftInv_def]
  exact hψ.bijOn_Ici.invOn_invFunOn.2 (mem_Ici.mpr (by linarith))

/-- Left inverse identity: $\psi_{\mathrm{shift}}^{-1}(\psi(t) - \psi(a)) = t$ for $t \ge a$. -/
theorem IsPsiScaleOnIci.psiShiftInv_sub {a t : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsPsiScaleOnIci a ψ) (ht : a ≤ t) :
    psiShiftInv a ψ (ψ t - ψ a) = t := by
  rw [psiShiftInv_def, sub_add_cancel]
  exact hψ.bijOn_Ici.invOn_invFunOn.1 ht

/-- `psiShiftInv a ψ` is strictly increasing on `[0, ∞)`. -/
theorem IsPsiScaleOnIci.strictMonoOn_psiShiftInv {a : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsPsiScaleOnIci a ψ) : StrictMonoOn (psiShiftInv a ψ) (Ici 0) := by
  intro u hu v hv huv
  by_contra hle
  have hge : psiShiftInv a ψ v ≤ psiShiftInv a ψ u := le_of_not_gt hle
  have hmono := hψ.strictMonoOn.monotoneOn
    (hψ.mapsTo_psiShiftInv hv) (hψ.mapsTo_psiShiftInv hu) hge
  rw [hψ.apply_psiShiftInv hv, hψ.apply_psiShiftInv hu] at hmono
  linarith

/-- `psiShiftInv a ψ` is continuous on `[0, ∞)`. -/
theorem IsPsiScaleOnIci.continuousOn_psiShiftInv {a : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsPsiScaleOnIci a ψ) : ContinuousOn (psiShiftInv a ψ) (Ici 0) := by
  intro u hu
  have hu0 : 0 ≤ u := mem_Ici.mp hu
  have hu1_pos : 0 < u + 1 := by linarith
  have h_open : ContinuousOn (psiShiftInv a ψ) (Icc 0 (u + 1)) := by
    let b := psiShiftInv a ψ (u + 1)
    have ha_lt : a < b := hψ.mapsTo_psiShiftInv_Ioi hu1_pos
    have hψ_sub : IsIncreasingC1On a b ψ := hψ.isIncreasingC1On ha_lt
    have hab : a ≤ b := ha_lt.le
    have hψb : ψ b = u + 1 + ψ a := hψ.apply_psiShiftInv hu1_pos.le
    have hbij : BijOn ψ (Icc a b) (Icc (ψ a) (ψ b)) := by
      rw [← (hψ_sub.continuousOn.image_Icc_of_monotoneOn hab hψ_sub.strictMonoOn.monotoneOn)]
      exact hψ_sub.strictMonoOn.injOn.bijOn_image
    have heq : EqOn (psiShiftInv a ψ) (fun w ↦ Function.invFunOn ψ (Icc a b) (w + ψ a))
        (Icc 0 (u + 1)) := fun w hw ↦ by
      have hmem_Icc : psiShiftInv a ψ w ∈ Icc a b :=
        ⟨hψ.mapsTo_psiShiftInv hw.1, hψ.strictMonoOn_psiShiftInv.monotoneOn hw.1
          (mem_Ici.mpr hu1_pos.le) hw.2⟩
      have hψw : ψ (psiShiftInv a ψ w) = w + ψ a := hψ.apply_psiShiftInv hw.1
      have hinv := hbij.invOn_invFunOn.1 hmem_Icc
      rw [hψw] at hinv
      exact hinv.symm
    have hcont_inv : ContinuousOn (Function.invFunOn ψ (Icc a b)) (Icc (ψ a) (ψ b)) := by
      let e : Icc a b ≃o Icc (ψ a) (ψ b) :=
        { toFun := fun x ↦ ⟨ψ x.1, hbij.mapsTo x.2⟩
          invFun := fun y ↦ ⟨Function.invFunOn ψ (Icc a b) y.1, hbij.surjOn.mapsTo_invFunOn y.2⟩
          left_inv := fun x ↦ Subtype.ext (hbij.invOn_invFunOn.1 x.2)
          right_inv := fun y ↦ Subtype.ext (hbij.invOn_invFunOn.2 y.2)
          map_rel_iff' := fun {x y} ↦ hψ_sub.strictMonoOn.le_iff_le x.2 y.2 }
      exact continuousOn_iff_continuous_domRestrict.mpr
        (continuous_subtype_val.comp e.symm.continuous)
    refine (hcont_inv.comp (continuousOn_id.add continuousOn_const) fun w hw ↦ ?_).congr heq
    exact ⟨by simp only [Pi.add_apply, id_eq]; linarith [hw.1],
      by simp only [Pi.add_apply, id_eq]; linarith [hw.2, hψb]⟩
  have hmem_nhds : Icc 0 (u + 1) ∈ 𝓝[Ici 0] u := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Iio (u + 1), Iio_mem_nhds (by linarith), fun w hw ↦ ⟨hw.2, hw.1.le⟩⟩
  exact (h_open u ⟨hu0, by linarith⟩).mono_of_mem_nhdsWithin hmem_nhds

private lemma IsPsiScaleOnIci.image_sub_Ioo {a u : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsPsiScaleOnIci a ψ) (hu : 0 < u) :
    (fun τ ↦ ψ τ - ψ a) '' Ioo a (psiShiftInv a ψ u) = Ioo 0 u := by
  let t := psiShiftInv a ψ u
  have ht : a < t := hψ.mapsTo_psiShiftInv_Ioi hu
  have hψt : ψ t = u + ψ a := hψ.apply_psiShiftInv hu.le
  ext v; constructor
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨sub_pos.mpr (hψ.strictMonoOn self_mem_Ici (Ioi_subset_Ici_self hτ.1) hτ.1), ?_⟩
    have hlt : ψ τ < ψ t :=
      hψ.strictMonoOn (Ioi_subset_Ici_self hτ.1) (Ioi_subset_Ici_self ht) hτ.2
    linarith
  · intro hv
    refine ⟨psiShiftInv a ψ v, ⟨hψ.mapsTo_psiShiftInv_Ioi hv.1, ?_⟩, ?_⟩
    · exact hψ.strictMonoOn_psiShiftInv (mem_Ioi.mp hv.1).le hu.le hv.2
    · dsimp only
      rw [hψ.apply_psiShiftInv (mem_Ioi.mp hv.1).le, add_sub_cancel_right]

/-- Positive witness: the identity function is an `IsPsiScaleOnIci a id` scale for every $a$. -/
theorem isPsiScaleOnIci_id (a : ℝ) : IsPsiScaleOnIci a id :=
  isPsiScaleOnIci_iff.mpr ⟨contDiffOn_id, fun t ht ↦ by
    rw [(hasDerivWithinAt_id t (Ici a)).derivWithin (uniqueDiffOn_Ici a t ht)]
    exact zero_lt_one, tendsto_id⟩

/-- Positive witness: every affine scale $\psi(t) = a_1 + a_2 t$ with $a_2 > 0$ satisfies
`IsPsiScaleOnIci a`. -/
theorem isPsiScaleOnIci_affine (a a₁ : ℝ) {a₂ : ℝ} (ha₂ : 0 < a₂) :
    IsPsiScaleOnIci a (fun t ↦ a₁ + a₂ * t) := by
  refine isPsiScaleOnIci_iff.mpr
    ⟨contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id), fun t ht ↦ ?_, ?_⟩
  · have hd : HasDerivAt (fun x : ℝ ↦ a₁ + a₂ * x) (0 + a₂ * 1) t :=
      (hasDerivAt_const t a₁).add ((hasDerivAt_id t).const_mul a₂)
    rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici a t ht)]
    linarith
  · exact tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop ha₂)

/-- Positive witness: shifted power scale $\psi(t) = (t + c)^p$ with $c > 0$ and $p > 0$ satisfies
`IsPsiScaleOnIci 0` (covering $\psi(t) = (t + 0.5)^{0.97}$ from Table 7 of the source paper). -/
theorem isPsiScaleOnIci_shift_rpow {c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    IsPsiScaleOnIci 0 (fun t ↦ (t + c) ^ p) := by
  refine isPsiScaleOnIci_iff.mpr ⟨?_, fun t ht ↦ ?_, ?_⟩
  · refine ContDiffOn.rpow_const_of_ne (contDiffOn_id.add contDiffOn_const) fun t ht ↦ ?_
    exact (add_pos_of_nonneg_of_pos ht hc).ne'
  · have htc : 0 < t + c := add_pos_of_nonneg_of_pos ht hc
    have hd : HasDerivAt (fun x : ℝ ↦ (x + c) ^ p) (p * (t + c) ^ (p - 1)) t := by
      simpa using ((hasDerivAt_id t).add_const c).rpow_const (Or.inl htc.ne')
    rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)]
    exact mul_pos hp (Real.rpow_pos_of_pos htc _)
  · exact (tendsto_rpow_atTop hp).comp (tendsto_id.atTop_add tendsto_const_nhds)

/-- Negative witness: no constant function satisfies `IsPsiScaleOnIci a`. -/
theorem not_isPsiScaleOnIci_const (a c : ℝ) : ¬ IsPsiScaleOnIci a (fun _ ↦ c) := fun h ↦ by
  have hd : derivWithin (fun _ : ℝ ↦ c) (Ici a) a = 0 :=
    (hasDerivWithinAt_const a (Ici a) c).derivWithin (uniqueDiffOn_Ici a a self_mem_Ici)
  linarith [(isPsiScaleOnIci_iff.mp h).2.1 a self_mem_Ici]

end HalfLineScale

/-! ### $\psi$-Riemann–Liouville Fractional Derivative -/

section PsiRiemannLiouvilleDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Higher-order left-sided $\psi$-Riemann–Liouville fractional derivative
$({}^{RL} D_{a^+}^{n, \alpha, \psi} f)(t) = (\delta_\psi^n (I_{a^+}^{n - \alpha, \psi} f))(t)$. -/
noncomputable def psiRiemannLiouvilleDerivOrder (n : ℕ) (α a : ℝ) (ψ : ℝ → ℝ)
    (f : ℝ → E) (t : ℝ) : E :=
  iteratedPsiDeriv n ψ (psiRiemannLiouvilleIntegral ψ ((n : ℝ) - α) a f) t

lemma psiRiemannLiouvilleDerivOrder_def (n : ℕ) (α a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) :
    psiRiemannLiouvilleDerivOrder n α a ψ f t =
      iteratedPsiDeriv n ψ (psiRiemannLiouvilleIntegral ψ ((n : ℝ) - α) a f) t := by
  rw [psiRiemannLiouvilleDerivOrder]

/-- Left-sided $\psi$-Riemann–Liouville fractional derivative of order $\alpha$ anchored at $a$
with $n = \lfloor \alpha \rfloor_+ + 1$:
$({}^{RL} D_{a^+}^{\alpha, \psi} f)(t) = (\delta_\psi^n (I_{a^+}^{n - \alpha, \psi} f))(t)$. -/
noncomputable def psiRiemannLiouvilleDeriv (α a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) : E :=
  psiRiemannLiouvilleDerivOrder (Nat.floor α + 1) α a ψ f t

lemma psiRiemannLiouvilleDeriv_def (α a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) :
    psiRiemannLiouvilleDeriv α a ψ f t =
      psiRiemannLiouvilleDerivOrder (Nat.floor α + 1) α a ψ f t := by
  rw [psiRiemannLiouvilleDeriv]

/-- For $\alpha < 1$ and $\psi = \mathrm{id}$, `psiRiemannLiouvilleDeriv` agrees with
`MeasureTheory.riemannLiouvilleDeriv`. -/
theorem psiRiemannLiouvilleDeriv_id {α a : ℝ} (hα1 : α < 1) (f : ℝ → E) (t : ℝ) :
    psiRiemannLiouvilleDeriv α a id f t = riemannLiouvilleDeriv α a f t := by
  have hfl : Nat.floor α = 0 := Nat.floor_eq_zero.mpr hα1
  rw [psiRiemannLiouvilleDeriv_def, hfl, zero_add, psiRiemannLiouvilleDerivOrder_def,
    Nat.cast_one, iteratedPsiDeriv_one, psiDeriv_id, riemannLiouvilleDeriv_def]
  congr 1
  ext x
  exact psiRiemannLiouvilleIntegral_id (1 - α) a f x

end PsiRiemannLiouvilleDeriv

/-! ### Generalized $\psi$-Laplace Transform, $\psi$-Exponential Order, and $\psi$-Convolution -/

section PsiLaplaceDefs

/-- Real generalized $\psi$-Laplace transform anchored at $a$:
$\mathcal{L}_{\psi, a}\{f\}(s) = \int_a^\infty e^{-s (\psi(t) - \psi(a))} \psi'(t) f(t)\,dt$. -/
noncomputable def realPsiLaplaceTransform (ψ : ℝ → ℝ) (a : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in Ioi a, Real.exp (-s * (ψ t - ψ a)) * deriv ψ t * f t

lemma realPsiLaplaceTransform_def (ψ : ℝ → ℝ) (a : ℝ) (f : ℝ → ℝ) (s : ℝ) :
    realPsiLaplaceTransform ψ a f s =
      ∫ t in Ioi a, Real.exp (-s * (ψ t - ψ a)) * deriv ψ t * f t := by
  rw [realPsiLaplaceTransform]

/-- Complex generalized $\psi$-Laplace transform anchored at $a$:
$\mathcal{L}_{\psi, a}\{f\}(s) = \int_a^\infty e^{-s (\psi(t) - \psi(a))} \psi'(t) f(t)\,dt$. -/
noncomputable def psiLaplaceTransform (ψ : ℝ → ℝ) (a : ℝ) (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ t in Ioi a, Complex.exp (-s * ((ψ t - ψ a : ℝ) : ℂ)) * ((deriv ψ t : ℝ) : ℂ) * f t

lemma psiLaplaceTransform_def (ψ : ℝ → ℝ) (a : ℝ) (f : ℝ → ℂ) (s : ℂ) :
    psiLaplaceTransform ψ a f s =
      ∫ t in Ioi a, Complex.exp (-s * ((ψ t - ψ a : ℝ) : ℂ)) * ((deriv ψ t : ℝ) : ℂ) * f t := by
  rw [psiLaplaceTransform]

/-- When $a = 0$ and $\psi(0) = 0$, the real $\psi$-Laplace transform simplifies to
$\int_0^\infty e^{-s \psi(t)} \psi'(t) f(t)\,dt$. -/
theorem realPsiLaplaceTransform_zero_of_map_zero {ψ : ℝ → ℝ} (h0 : ψ 0 = 0)
    (f : ℝ → ℝ) (s : ℝ) :
    realPsiLaplaceTransform ψ 0 f s =
      ∫ t in Ioi (0 : ℝ), Real.exp (-s * ψ t) * deriv ψ t * f t := by
  simp [realPsiLaplaceTransform_def, h0]

/-- When $a = 0$ and $\psi(0) = 0$, the complex $\psi$-Laplace transform simplifies to
$\int_0^\infty e^{-s \psi(t)} \psi'(t) f(t)\,dt$. -/
theorem psiLaplaceTransform_zero_of_map_zero {ψ : ℝ → ℝ} (h0 : ψ 0 = 0)
    (f : ℝ → ℂ) (s : ℂ) :
    psiLaplaceTransform ψ 0 f s =
      ∫ t in Ioi (0 : ℝ), Complex.exp (-s * (ψ t : ℂ)) * ((deriv ψ t : ℝ) : ℂ) * f t := by
  simp [psiLaplaceTransform_def, h0]

/-- Real $\psi$-Laplace transform integrability predicate on $(a, \infty)$. -/
def PsiLaplaceIntegrable (ψ : ℝ → ℝ) (a : ℝ) (f : ℝ → ℝ) (s : ℝ) : Prop :=
  IntegrableOn (fun t ↦ Real.exp (-s * (ψ t - ψ a)) * deriv ψ t * f t) (Ioi a)

lemma psiLaplaceIntegrable_def (ψ : ℝ → ℝ) (a : ℝ) (f : ℝ → ℝ) (s : ℝ) :
    PsiLaplaceIntegrable ψ a f s =
      IntegrableOn (fun t ↦ Real.exp (-s * (ψ t - ψ a)) * deriv ψ t * f t) (Ioi a) := by
  rw [PsiLaplaceIntegrable]

@[simp, grind =] theorem psiLaplaceIntegrable_iff {ψ : ℝ → ℝ} {a : ℝ} {f : ℝ → ℝ} {s : ℝ} :
    PsiLaplaceIntegrable ψ a f s ↔
      IntegrableOn (fun t ↦ Real.exp (-s * (ψ t - ψ a)) * deriv ψ t * f t) (Ioi a) := by
  rw [psiLaplaceIntegrable_def]

/-- A function $f : \mathbb{R} \to E$ (for any normed space $E$, specializing to $\mathbb{R}$ and
$\mathbb{R}^n$ with the sup norm) is of $\psi$-exponential order $c$ if there exist $M > 0$ and
$T \ge 0$ such that $\|f(t)\| \le M e^{c \psi(t)}$ for all $t > T$. -/
def IsPsiExpOrder {E : Type*} [NormedAddCommGroup E] (ψ : ℝ → ℝ) (c : ℝ) (f : ℝ → E) : Prop :=
  ∃ M > 0, ∃ T ≥ (0 : ℝ), ∀ t > T, ‖f t‖ ≤ M * Real.exp (c * ψ t)

lemma isPsiExpOrder_def {E : Type*} [NormedAddCommGroup E] (ψ : ℝ → ℝ) (c : ℝ) (f : ℝ → E) :
    IsPsiExpOrder ψ c f = (∃ M > 0, ∃ T ≥ (0 : ℝ), ∀ t > T, ‖f t‖ ≤ M * Real.exp (c * ψ t)) := by
  rw [IsPsiExpOrder]

@[simp, grind =] theorem isPsiExpOrder_iff {E : Type*} [NormedAddCommGroup E]
    {ψ : ℝ → ℝ} {c : ℝ} {f : ℝ → E} :
    IsPsiExpOrder ψ c f ↔ ∃ M > 0, ∃ T ≥ (0 : ℝ), ∀ t > T, ‖f t‖ ≤ M * Real.exp (c * ψ t) := by
  rw [isPsiExpOrder_def]

/-- The $\psi$-convolution $(f *_\psi g)(t)$ anchored at $a$:
$\int_a^t f(\psi^{-1}(\psi(t) + \psi(a) - \psi(\tau))) g(\tau) \psi'(\tau)\,d\tau$. -/
noncomputable def psiConvolution (ψ : ℝ → ℝ) (a : ℝ) (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in Ioo a t, f (Function.invFunOn ψ (Ici a) (ψ t + ψ a - ψ τ)) * g τ * deriv ψ τ

lemma psiConvolution_def (ψ : ℝ → ℝ) (a : ℝ) (f g : ℝ → ℝ) (t : ℝ) :
    psiConvolution ψ a f g t =
      ∫ τ in Ioo a t, f (Function.invFunOn ψ (Ici a) (ψ t + ψ a - ψ τ)) * g τ * deriv ψ τ := by
  rw [psiConvolution]

/-- When the first factor has the $\psi$-composed form $H(\psi(\tau) - \psi(a))$, the
$\psi$-convolution reduces directly to
$\int_a^t H(\psi(t) - \psi(\tau)) g(\tau) \psi'(\tau)\,d\tau$. -/
theorem psiConvolution_comp_sub {ψ : ℝ → ℝ} {a t : ℝ} (hψ : IsPsiScaleOnIci a ψ)
    (H g : ℝ → ℝ) :
    psiConvolution ψ a (fun τ ↦ H (ψ τ - ψ a)) g t =
      ∫ τ in Ioo a t, H (ψ t - ψ τ) * g τ * deriv ψ τ := by
  rw [psiConvolution_def]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
  have hle : ψ a ≤ ψ t + ψ a - ψ τ := by
    have hlt : ψ τ < ψ t :=
      hψ.strictMonoOn (Ioi_subset_Ici_self hτ.1) (Ioi_subset_Ici_self (hτ.1.trans hτ.2)) hτ.2
    linarith
  have hinv : ψ (Function.invFunOn ψ (Ici a) (ψ t + ψ a - ψ τ)) = ψ t + ψ a - ψ τ :=
    hψ.bijOn_Ici.invOn_invFunOn.2 hle
  rw [hinv, show ψ t + ψ a - ψ τ - ψ a = ψ t - ψ τ by ring]

/-- Linearity of `realPsiLaplaceTransform` under scalar multiplication. -/
theorem realPsiLaplaceTransform_const_mul (ψ : ℝ → ℝ) (a c : ℝ) (f : ℝ → ℝ) (s : ℝ) :
    realPsiLaplaceTransform ψ a (fun t ↦ c * f t) s =
      c * realPsiLaplaceTransform ψ a f s := by
  rw [realPsiLaplaceTransform_def, realPsiLaplaceTransform_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring

/-- Additivity of `realPsiLaplaceTransform`. -/
theorem realPsiLaplaceTransform_add {ψ : ℝ → ℝ} {a s : ℝ} {f g : ℝ → ℝ}
    (hf : PsiLaplaceIntegrable ψ a f s) (hg : PsiLaplaceIntegrable ψ a g s) :
    realPsiLaplaceTransform ψ a (fun t ↦ f t + g t) s =
      realPsiLaplaceTransform ψ a f s + realPsiLaplaceTransform ψ a g s := by
  rw [realPsiLaplaceTransform_def, realPsiLaplaceTransform_def, realPsiLaplaceTransform_def,
    ← integral_add (psiLaplaceIntegrable_iff.mp hf) (psiLaplaceIntegrable_iff.mp hg)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring

/-- Subtractivity of `realPsiLaplaceTransform`. -/
theorem realPsiLaplaceTransform_sub {ψ : ℝ → ℝ} {a s : ℝ} {f g : ℝ → ℝ}
    (hf : PsiLaplaceIntegrable ψ a f s) (hg : PsiLaplaceIntegrable ψ a g s) :
    realPsiLaplaceTransform ψ a (fun t ↦ f t - g t) s =
      realPsiLaplaceTransform ψ a f s - realPsiLaplaceTransform ψ a g s := by
  rw [realPsiLaplaceTransform_def, realPsiLaplaceTransform_def, realPsiLaplaceTransform_def,
    ← integral_sub (psiLaplaceIntegrable_iff.mp hf) (psiLaplaceIntegrable_iff.mp hg)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring

/-- Congruence of `realPsiLaplaceTransform` for functions agreeing on $(a, \infty)$. -/
theorem realPsiLaplaceTransform_congr {ψ : ℝ → ℝ} {a : ℝ} {f g : ℝ → ℝ}
    (h : EqOn f g (Ioi a)) (s : ℝ) :
    realPsiLaplaceTransform ψ a f s = realPsiLaplaceTransform ψ a g s := by
  rw [realPsiLaplaceTransform_def, realPsiLaplaceTransform_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [h ht]

end PsiLaplaceDefs

/-! ### Change-of-Variables Bridge to Classical Laplace Transform -/

section ChangeOfVariables

private lemma IsPsiScaleOnIci.image_sub_Ioi {a : ℝ} {ψ : ℝ → ℝ} (hψ : IsPsiScaleOnIci a ψ) :
    (fun t ↦ ψ t - ψ a) '' Ioi a = Ioi 0 := by
  ext u; constructor
  · rintro ⟨t, ht, rfl⟩
    exact sub_pos.mpr (hψ.strictMonoOn self_mem_Ici (Ioi_subset_Ici_self ht) ht)
  · intro hu
    refine ⟨psiShiftInv a ψ u, hψ.mapsTo_psiShiftInv_Ioi hu, ?_⟩
    dsimp only
    rw [hψ.apply_psiShiftInv (mem_Ioi.mp hu).le, add_sub_cancel_right]

private lemma IsPsiScaleOnIci.hasDerivWithinAt_sub {a : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsPsiScaleOnIci a ψ) {s : Set ℝ} (hs : s ⊆ Ioi a) :
    ∀ t ∈ s, HasDerivWithinAt (fun τ ↦ ψ τ - ψ a) (deriv ψ t) s t := fun _ ht ↦
  ((hψ.hasDerivAt (hs ht)).sub_const (ψ a)).hasDerivWithinAt

private lemma IsPsiScaleOnIci.injOn_sub {a : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsPsiScaleOnIci a ψ) {s : Set ℝ} (hs : s ⊆ Ioi a) :
    InjOn (fun τ ↦ ψ τ - ψ a) s := fun _ ht₁ _ ht₂ h ↦
  hψ.strictMonoOn.injOn (Ioi_subset_Ici_self (hs ht₁)) (Ioi_subset_Ici_self (hs ht₂))
    (sub_left_inj.mp h)

private lemma IsPsiScaleOnIci.integral_Ioi_eq_psi_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a : ℝ} {ψ : ℝ → ℝ} (hψ : IsPsiScaleOnIci a ψ) (g : ℝ → E) :
    ∫ u in Ioi 0, g u = ∫ t in Ioi a, deriv ψ t • g (ψ t - ψ a) := by
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (hψ.hasDerivWithinAt_sub Subset.rfl) (hψ.injOn_sub Subset.rfl) g
  rw [hψ.image_sub_Ioi] at hcov
  rw [hcov]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [abs_of_pos (hψ.deriv_pos ht)]

/-- Change-of-variables integrability equivalence between `PsiLaplaceIntegrable` and classical
real Laplace integrability via $u = \psi(t) - \psi(a)$. -/
theorem psiLaplaceIntegrable_iff_realLaplace {ψ : ℝ → ℝ} {a s : ℝ} {f : ℝ → ℝ}
    (hψ : IsPsiScaleOnIci a ψ) :
    PsiLaplaceIntegrable ψ a f s ↔
      IntegrableOn (fun u ↦ Real.exp (-s * u) * (f ∘ psiShiftInv a ψ) u) (Ioi 0) := by
  have hcov := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (hψ.hasDerivWithinAt_sub Subset.rfl) (hψ.injOn_sub Subset.rfl)
    (fun u ↦ Real.exp (-s * u) * (f ∘ psiShiftInv a ψ) u)
  rw [hψ.image_sub_Ioi] at hcov
  rw [psiLaplaceIntegrable_iff, hcov]
  refine integrableOn_congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  dsimp only [Function.comp_apply]
  rw [abs_of_pos (hψ.deriv_pos ht), smul_eq_mul, hψ.psiShiftInv_sub (mem_Ioi.mp ht).le]
  ring

/-- Change-of-variables formula:
$\mathcal{L}_{\psi, a}\{f\}(s) = \mathcal{L}_{\mathbb{R}}\{f \circ \psi_{\mathrm{shift}}^{-1}\}(s)$
for an `IsPsiScaleOnIci a ψ` scale. -/
theorem realPsiLaplaceTransform_eq_realLaplaceTransform {ψ : ℝ → ℝ} {a s : ℝ} {f : ℝ → ℝ}
    (hψ : IsPsiScaleOnIci a ψ) :
    realPsiLaplaceTransform ψ a f s =
      LaplaceTransform.realLaplaceTransform (f ∘ psiShiftInv a ψ) s := by
  rw [LaplaceTransform.realLaplaceTransform_def, hψ.integral_Ioi_eq_psi_sub,
    realPsiLaplaceTransform_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  dsimp only [Function.comp_apply]
  rw [smul_eq_mul, hψ.psiShiftInv_sub (mem_Ioi.mp ht).le]
  ring

/-- Complex change-of-variables formula:
$\mathcal{L}_{\psi, a}\{f\}(s) = \mathcal{L}\{f \circ \psi_{\mathrm{shift}}^{-1}\}(s)$. -/
theorem psiLaplaceTransform_eq_oneSidedLaplace {ψ : ℝ → ℝ} {a : ℝ} {f : ℝ → ℂ} {s : ℂ}
    (hψ : IsPsiScaleOnIci a ψ) :
    psiLaplaceTransform ψ a f s =
      PaleyWiener.oneSidedLaplace (f ∘ psiShiftInv a ψ) s := by
  rw [PaleyWiener.oneSidedLaplace_def, hψ.integral_Ioi_eq_psi_sub, psiLaplaceTransform_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Complex.real_smul, hψ.psiShiftInv_sub (mem_Ioi.mp ht).le]
  ring

/-- A function continuous on $[a, \infty)$ of $\psi$-exponential order $c$ is $\psi$-Laplace
integrable for every $s > c$. -/
theorem psiLaplaceIntegrable_of_isPsiExpOrder {ψ : ℝ → ℝ} {a c s : ℝ} {f : ℝ → ℝ}
    (hψ : IsPsiScaleOnIci a ψ) (hf_cont : ContinuousOn f (Ici a))
    (hf_exp : IsPsiExpOrder ψ c f) (hs : c < s) :
    PsiLaplaceIntegrable ψ a f s := by
  rw [psiLaplaceIntegrable_iff_realLaplace hψ]
  obtain ⟨M, _, T, _, hT⟩ := isPsiExpOrder_iff.mp hf_exp
  let u₀ := max (ψ (max a T) - ψ a) 0
  have hfBar_cont : ContinuousOn (f ∘ psiShiftInv a ψ) (Ici 0) :=
    hf_cont.comp hψ.continuousOn_psiShiftInv hψ.mapsTo_psiShiftInv
  have hcont_cc : ContinuousOn (fun u ↦ |f (psiShiftInv a ψ u)| * Real.exp (-(c * u))) (Icc 0 u₀) :=
    (continuous_abs.comp_continuousOn (hfBar_cont.mono Icc_subset_Ici_self)).mul
      (Continuous.continuousOn (by fun_prop))
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_cc
  let C := max K (M * Real.exp (c * ψ a))
  refine LaplaceTransform.integrableOn_exp_neg_mul_of_bdd_Ioi
    ((hfBar_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    (C := C) (σ := c) (fun u hu ↦ ?_) hs
  have hu0 : 0 ≤ u := (mem_Ioi.mp hu).le
  by_cases hle : u ≤ u₀
  · have hbd := hK u ⟨hu0, hle⟩
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (Real.exp_pos _)] at hbd
    have hmul : |f (psiShiftInv a ψ u)| * Real.exp (-(c * u)) * Real.exp (c * u) ≤
        C * Real.exp (c * u) :=
      mul_le_mul_of_nonneg_right (hbd.trans (le_max_left _ _)) (Real.exp_pos _).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  · have hu_gt : u₀ < u := lt_of_not_ge hle
    have ht_gt : T < psiShiftInv a ψ u := by
      have h1 : ψ (max a T) < u + ψ a := by
        have : ψ (max a T) - ψ a ≤ u₀ := le_max_left _ _
        linarith
      have h2 : ψ (max a T) < ψ (psiShiftInv a ψ u) := by
        rwa [hψ.apply_psiShiftInv hu0]
      by_contra hnot
      have hle' : psiShiftInv a ψ u ≤ max a T := le_trans (le_of_not_gt hnot) (le_max_right a T)
      have hmono := hψ.strictMonoOn.monotoneOn
        (hψ.mapsTo_psiShiftInv hu0) (le_max_left a T) hle'
      linarith
    have hbound := hT (psiShiftInv a ψ u) ht_gt
    rw [Real.norm_eq_abs, hψ.apply_psiShiftInv hu0, mul_add, Real.exp_add] at hbound
    calc |f (psiShiftInv a ψ u)|
        ≤ M * (Real.exp (c * u) * Real.exp (c * ψ a)) := hbound
      _ = (M * Real.exp (c * ψ a)) * Real.exp (c * u) := by ring
      _ ≤ C * Real.exp (c * u) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- **Lerch uniqueness theorem for the $\psi$-Laplace transform**: if $f, g$ are continuous on
$[a, \infty)$, $\psi$-Laplace integrable at $s_0$, and have identical $\psi$-Laplace transforms
for all $s \ge s_0$, then $f(t) = g(t)$ for all $t \ge a$. -/
theorem eqOn_of_realPsiLaplaceTransform_eq {ψ : ℝ → ℝ} {a s₀ : ℝ} {f g : ℝ → ℝ}
    (hψ : IsPsiScaleOnIci a ψ)
    (hf_cont : ContinuousOn f (Ici a)) (hg_cont : ContinuousOn g (Ici a))
    (hf_int : PsiLaplaceIntegrable ψ a f s₀) (hg_int : PsiLaplaceIntegrable ψ a g s₀)
    (heq : ∀ s ≥ s₀, realPsiLaplaceTransform ψ a f s = realPsiLaplaceTransform ψ a g s) :
    EqOn f g (Ici a) := by
  have hfBar_cont : ContinuousOn (f ∘ psiShiftInv a ψ) (Ici 0) :=
    hf_cont.comp hψ.continuousOn_psiShiftInv hψ.mapsTo_psiShiftInv
  have hgBar_cont : ContinuousOn (g ∘ psiShiftInv a ψ) (Ici 0) :=
    hg_cont.comp hψ.continuousOn_psiShiftInv hψ.mapsTo_psiShiftInv
  have hfBar_int :
      IntegrableOn (fun u ↦ Real.exp (-(s₀ * u)) * (f ∘ psiShiftInv a ψ) u) (Ioi 0) := by
    simpa only [neg_mul] using (psiLaplaceIntegrable_iff_realLaplace hψ).mp hf_int
  have hgBar_int :
      IntegrableOn (fun u ↦ Real.exp (-(s₀ * u)) * (g ∘ psiShiftInv a ψ) u) (Ioi 0) := by
    simpa only [neg_mul] using (psiLaplaceIntegrable_iff_realLaplace hψ).mp hg_int
  have heq' : ∀ s ≥ s₀,
      (∫ u in Ioi 0, Real.exp (-(s * u)) * (f ∘ psiShiftInv a ψ) u) =
        ∫ u in Ioi 0, Real.exp (-(s * u)) * (g ∘ psiShiftInv a ψ) u := fun s hs ↦ by
    have h1 := heq s hs
    rw [realPsiLaplaceTransform_eq_realLaplaceTransform hψ,
      realPsiLaplaceTransform_eq_realLaplaceTransform hψ,
      LaplaceTransform.realLaplaceTransform_def, LaplaceTransform.realLaplaceTransform_def] at h1
    simpa only [neg_mul] using h1
  have hIoi := eq_of_laplace_eq_of_continuousOn
    (hfBar_cont.mono Ioi_subset_Ici_self) (hgBar_cont.mono Ioi_subset_Ici_self)
    hfBar_int hgBar_int heq'
  have hIoi_fg : EqOn f g (Ioi a) := fun t ht ↦ by
    have hu : ψ t - ψ a ∈ Ioi (0 : ℝ) :=
      sub_pos.mpr (hψ.strictMonoOn self_mem_Ici (Ioi_subset_Ici_self ht) ht)
    have h := hIoi hu
    dsimp only [Function.comp_apply] at h
    rwa [hψ.psiShiftInv_sub (mem_Ioi.mp ht).le] at h
  intro t ht
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hlt
  · have hlim_f : Tendsto f (𝓝[Ioi a] a) (𝓝 (f a)) :=
      (hf_cont a self_mem_Ici).mono_left (nhdsWithin_mono a Ioi_subset_Ici_self)
    have hlim_g : Tendsto g (𝓝[Ioi a] a) (𝓝 (g a)) :=
      (hg_cont a self_mem_Ici).mono_left (nhdsWithin_mono a Ioi_subset_Ici_self)
    have hlim_g' : Tendsto f (𝓝[Ioi a] a) (𝓝 (g a)) :=
      hlim_g.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ (hIoi_fg hx).symm)
    have : (𝓝[Ioi a] a).NeBot := nhdsWithin_Ioi_neBot le_rfl
    exact tendsto_nhds_unique hlim_f hlim_g'
  · exact hIoi_fg hlt

/-- Change-of-variables formula on `(0, u)` via `τ ↦ ψ τ - ψ a`. -/
private lemma integral_Ioo_zero_eq_psi_shift {ψ : ℝ → ℝ} {a u : ℝ}
    (hψ : IsPsiScaleOnIci a ψ) (hu : 0 < u) (G : ℝ → ℝ) :
    ∫ v in Ioo (0 : ℝ) u, G v =
      ∫ τ in Ioo a (psiShiftInv a ψ u), deriv ψ τ * G (ψ τ - ψ a) := by
  let t := psiShiftInv a ψ u
  let φ : ℝ → ℝ := fun τ ↦ ψ τ - ψ a
  have hφ_deriv : ∀ τ ∈ Ioo a t, HasDerivWithinAt φ (deriv ψ τ) (Ioo a t) τ := fun τ hτ ↦
    ((hψ.hasDerivAt hτ.1).sub_const (ψ a)).hasDerivWithinAt
  have hφ_inj : InjOn φ (Ioo a t) := fun τ₁ hτ₁ τ₂ hτ₂ h ↦
    hψ.strictMonoOn.injOn (Ioi_subset_Ici_self hτ₁.1) (Ioi_subset_Ici_self hτ₂.1)
      (sub_left_inj.mp h)
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_deriv hφ_inj G
  rw [hψ.image_sub_Ioo hu] at hcov
  rw [hcov]
  exact setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
    rw [abs_of_pos (hψ.deriv_pos hτ.1), smul_eq_mul]

/-- **$\psi$-Convolution theorem**: for an `IsPsiScaleOnIci a ψ` scale, the $\psi$-Laplace
transform maps $\psi$-convolution to the product of $\psi$-Laplace transforms. -/
theorem realPsiLaplaceTransform_psiConvolution {ψ : ℝ → ℝ} {a s : ℝ} {f g : ℝ → ℝ}
    (hψ : IsPsiScaleOnIci a ψ)
    (hf_meas : AEStronglyMeasurable (f ∘ psiShiftInv a ψ) (volume.restrict (Ioi 0)))
    (hg_meas : AEStronglyMeasurable (g ∘ psiShiftInv a ψ) (volume.restrict (Ioi 0)))
    (hf : PsiLaplaceIntegrable ψ a f s) (hg : PsiLaplaceIntegrable ψ a g s) :
    PsiLaplaceIntegrable ψ a (psiConvolution ψ a f g) s ∧
      realPsiLaplaceTransform ψ a (psiConvolution ψ a f g) s =
        realPsiLaplaceTransform ψ a f s * realPsiLaplaceTransform ψ a g s := by
  let fBar := f ∘ psiShiftInv a ψ
  let gBar := g ∘ psiShiftInv a ψ
  have hf' : IntegrableOn (fun u ↦ Real.exp (-s * u) * fBar u) (Ioi 0) :=
    (psiLaplaceIntegrable_iff_realLaplace hψ).mp hf
  have hg' : IntegrableOn (fun u ↦ Real.exp (-s * u) * gBar u) (Ioi 0) :=
    (psiLaplaceIntegrable_iff_realLaplace hψ).mp hg
  obtain ⟨hconv_int, hconv_eq⟩ :=
    LaplaceTransform.realLaplaceTransform_posConvolution hf_meas hg_meas hf' hg'
  have hbridge : EqOn (psiConvolution ψ a f g ∘ psiShiftInv a ψ)
      (MeasureTheory.posConvolution fBar gBar (ContinuousLinearMap.mul ℝ ℝ) volume) (Ioi 0) := by
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    let t := psiShiftInv a ψ u
    have hψt : ψ t = u + ψ a := hψ.apply_psiShiftInv hu0.le
    dsimp only [Function.comp_apply]
    rw [psiConvolution_def, posConvolution_mul_eq_intervalIntegral_swap_of_nonneg fBar gBar hu0.le,
      intervalIntegral.integral_of_le hu0.le, integral_Ioc_eq_integral_Ioo,
      integral_Ioo_zero_eq_psi_shift hψ hu0]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    dsimp only [fBar, gBar, Function.comp_apply]
    rw [hψ.psiShiftInv_sub hτ.1.le, show ψ (psiShiftInv a ψ u) = u + ψ a from hψt,
      show psiShiftInv a ψ (u - (ψ τ - ψ a)) =
        Function.invFunOn ψ (Ici a) (u + ψ a + ψ a - ψ τ) by
        rw [psiShiftInv_def]; congr 1; ring]
    ring
  refine ⟨?_, ?_⟩
  · rw [psiLaplaceIntegrable_iff_realLaplace hψ]
    exact hconv_int.congr_fun (fun u hu ↦ by rw [hbridge hu]) measurableSet_Ioi
  · rw [realPsiLaplaceTransform_eq_realLaplaceTransform hψ,
      realPsiLaplaceTransform_eq_realLaplaceTransform hψ,
      realPsiLaplaceTransform_eq_realLaplaceTransform hψ,
      LaplaceTransform.realLaplaceTransform_congr hbridge s, hconv_eq]

end ChangeOfVariables

/-! ### Conjugation Relations and Generalized Laplace Transform Lemmas -/

section ConjugationAndLemmas

private lemma eqOn_iteratedPsiDeriv_of_isOpen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} {ψ : ℝ → ℝ} {f g : ℝ → E} (h : EqOn f g s) (hs : IsOpen s) :
    ∀ n : ℕ, EqOn (iteratedPsiDeriv n ψ f) (iteratedPsiDeriv n ψ g) s
  | 0 => h
  | n + 1 => fun t ht ↦ by
      rw [iteratedPsiDeriv_succ, iteratedPsiDeriv_succ, psiDeriv_def, psiDeriv_def,
        ((eqOn_iteratedPsiDeriv_of_isOpen h hs n).eventuallyEq_of_mem (hs.mem_nhds ht)).deriv_eq]

private lemma iteratedPsiDeriv_comp_eq_iteratedDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} {ψ : ℝ → ℝ} (hψ : IsIncreasingC1On a b ψ) (hab : a < b) :
    ∀ m : ℕ, ∀ G : ℝ → E, ContDiffOn ℝ m G (Ioo (ψ a) (ψ b)) →
      EqOn (iteratedPsiDeriv m ψ (G ∘ ψ)) ((iteratedDeriv m G) ∘ ψ) (Ioo a b)
  | 0, _, _ => fun _ _ ↦ rfl
  | m + 1, G, hG => by
      have hmaps : MapsTo ψ (Ioo a b) (Ioo (ψ a) (ψ b)) := fun τ hτ ↦
        ⟨hψ.strictMonoOn ⟨le_rfl, hab.le⟩ (Ioo_subset_Icc_self hτ) hτ.1,
          hψ.strictMonoOn (Ioo_subset_Icc_self hτ) ⟨hab.le, le_rfl⟩ hτ.2⟩
      have hG' : ContDiffOn ℝ ((m : ℕ∞ω) + 1) G (Ioo (ψ a) (ψ b)) := by
        simpa only [Nat.cast_add, Nat.cast_one] using hG
      have hG_s := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp hG'
      have hst : EqOn (psiDeriv ψ (G ∘ ψ)) ((deriv G) ∘ ψ) (Ioo a b) := fun r hr ↦ by
        have hdG := (hG_s.1.differentiableAt (isOpen_Ioo.mem_nhds (hmaps hr))).hasDerivAt
        have hdψ : HasDerivAt ψ (deriv ψ r) r := by
          have hdw := ((hψ.contDiffOn.differentiableOn one_ne_zero) r
            (Ioo_subset_Icc_self hr)).hasDerivWithinAt
          rw [hψ.deriv_eq_derivWithin hr]
          exact hdw.hasDerivAt (Icc_mem_nhds hr.1 hr.2)
        rw [psiDeriv_def, (hdG.scomp r hdψ).deriv, smul_smul,
          inv_mul_cancel₀ (hψ.deriv_pos hr).ne', one_smul]
        rfl
      intro r hr
      rw [iteratedPsiDeriv_succ', eqOn_iteratedPsiDeriv_of_isOpen hst isOpen_Ioo m hr,
        iteratedPsiDeriv_comp_eq_iteratedDeriv hψ hab m (deriv G) hG_s.2.2 hr,
        Function.comp_apply, Function.comp_apply, iteratedDeriv_succ']

/-- **Conjugation relation for $\psi$-Caputo derivatives (Remark `\ref{rm9}`)**: for any
$\alpha > 0$, $H : \mathbb{R} \to E$ of class $C^{\lceil\alpha\rceil}$ on $(\psi(a), \psi(b))$,
and $t \in (a, b)$,
$({}^C D_{a^+}^{\alpha, \psi} (H \circ \psi))(t) = ({}^C D_{\psi(a)^+}^\alpha H)(\psi(t))$. -/
theorem psiCaputoDeriv_comp_eq_caputoDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α a b t : ℝ} {ψ : ℝ → ℝ} {H : ℝ → E}
    (hψ : IsIncreasingC1On a b ψ) (hH : ContDiffOn ℝ (Nat.ceil α) H (Ioo (ψ a) (ψ b)))
    (ht : t ∈ Ioo a b) :
    psiCaputoDeriv α a ψ (H ∘ ψ) t =
      psiCaputoDeriv α (ψ a) id H (ψ t) := by
  have hab : a < b := ht.1.trans ht.2
  have htop := iteratedPsiDeriv_comp_eq_iteratedDeriv hψ hab (Nat.ceil α) H hH
  rw [psiCaputoDeriv_def, psiCaputoDeriv_def]
  split_ifs
  · rw [iteratedPsiDeriv_id]; exact htop ht
  · rw [psiCaputoDerivOrder_def, psiCaputoDerivOrder_id, caputoDerivOrder_def]
    rw [psiRiemannLiouvilleIntegral_congr (htop.mono (Ioo_subset_Ioo_right ht.2.le)),
      psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral hψ (Ioo_subset_Icc_self ht)]
    refine riemannLiouvilleIntegral_congr fun u hu ↦ ?_
    dsimp only [Function.comp_apply]
    have hbij : BijOn ψ (Icc a b) (Icc (ψ a) (ψ b)) := by
      rw [← (hψ.continuousOn.image_Icc_of_monotoneOn hab.le hψ.strictMonoOn.monotoneOn)]
      exact hψ.strictMonoOn.injOn.bijOn_image
    have hu_mem : u ∈ Icc (ψ a) (ψ b) :=
      ⟨hu.1.le, hu.2.le.trans (hψ.strictMonoOn.monotoneOn (Ioo_subset_Icc_self ht)
        ⟨hab.le, le_rfl⟩ ht.2.le)⟩
    rw [hbij.invOn_invFunOn.2 hu_mem]

/-- **Laplace transform of the $\psi$-Riemann–Liouville fractional integral**: for $\gamma > 0$
and $s > 0$, $\mathcal{L}_{\psi, a}\{I_{a^+}^{\gamma, \psi} f\}(s) =
s^{-\gamma} \mathcal{L}_{\psi, a}\{f\}(s)$. -/
theorem realPsiLaplaceTransform_psiRiemannLiouvilleIntegral {ψ : ℝ → ℝ} {a γ s : ℝ} {f : ℝ → ℝ}
    (hψ : IsPsiScaleOnIci a ψ) (hγ : 0 < γ) (hs : 0 < s)
    (hf : PsiLaplaceIntegrable ψ a f s) :
    realPsiLaplaceTransform ψ a (psiRiemannLiouvilleIntegral ψ γ a f) s =
      s ^ (-γ) * realPsiLaplaceTransform ψ a f s := by
  let fBar := f ∘ psiShiftInv a ψ
  have hf' : IntegrableOn (fun u ↦ Real.exp (-s * u) * fBar u) (Ioi 0) :=
    (psiLaplaceIntegrable_iff_realLaplace hψ).mp hf
  have hbridge : EqOn (psiRiemannLiouvilleIntegral ψ γ a f ∘ psiShiftInv a ψ)
      (prabhakarIntegral 1 γ 0 0 0 fBar) (Ioi 0) := fun u hu ↦ by
    have hu0 : 0 < u := mem_Ioi.mp hu
    let t := psiShiftInv a ψ u
    have hψt : ψ t = u + ψ a := hψ.apply_psiShiftInv hu0.le
    dsimp only [Function.comp_apply]
    rw [prabhakarIntegral_zero_gamma, riemannLiouvilleIntegral_def, psiRiemannLiouvilleIntegral_def,
      integral_Ioo_zero_eq_psi_shift hψ hu0]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    dsimp only [fBar, Function.comp_apply]
    rw [smul_eq_mul, smul_eq_mul, hψ.psiShiftInv_sub hτ.1.le,
      show u - (ψ τ - ψ a) = ψ t - ψ τ by linarith]
    ring
  rw [realPsiLaplaceTransform_eq_realLaplaceTransform hψ,
    realPsiLaplaceTransform_eq_realLaplaceTransform hψ,
    LaplaceTransform.realLaplaceTransform_congr hbridge s]
  have hprab := @LaplaceTransform.realLaplaceTransform_prabhakarIntegral 1 γ 0 0 s fBar
    zero_lt_one hγ hs (by rw [abs_zero]; exact Real.rpow_pos_of_pos hs 1) hf'
  simpa using hprab

/-- **Laplace transform of the first $\psi$-derivative**: if $f$ is continuous on $[a, \infty)$,
$C^1$ on $(a, \infty)$, and $\delta_\psi f$ is $\psi$-Laplace integrable at $s > 0$, then $f$ is
$\psi$-Laplace integrable at $s$ and
$\mathcal{L}_{\psi, a}\{\delta_\psi f\}(s) = s \mathcal{L}_{\psi, a}\{f\}(s) - f(a)$. -/
theorem realPsiLaplaceTransform_psiDeriv {ψ : ℝ → ℝ} {a s : ℝ} {f : ℝ → ℝ}
    (hψ : IsPsiScaleOnIci a ψ) (hs : 0 < s)
    (hf_cont : ContinuousOn f (Ici a)) (hf_cd : ContDiffOn ℝ 1 f (Ioi a))
    (hdf : PsiLaplaceIntegrable ψ a (psiDeriv ψ f) s) :
    PsiLaplaceIntegrable ψ a f s ∧
      realPsiLaplaceTransform ψ a (psiDeriv ψ f) s =
        s * realPsiLaplaceTransform ψ a f s - f a := by
  let fBar := f ∘ psiShiftInv a ψ
  let gBar := psiDeriv ψ f ∘ psiShiftInv a ψ
  have hg_int : IntegrableOn (fun u ↦ Real.exp (-s * u) * gBar u) (Ioi 0) :=
    (psiLaplaceIntegrable_iff_realLaplace hψ).mp hdf
  have hg_cont : ContinuousOn gBar (Ioi 0) := by
    have hψ_dcont : ContinuousOn (deriv ψ) (Ioi a) :=
      ((hψ.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Ici a) le_rfl).mono
        Ioi_subset_Ici_self).congr fun t ht ↦ hψ.deriv_eq_derivWithin ht
    have hf_dcont : ContinuousOn (deriv f) (Ioi a) :=
      (hf_cd.continuousOn_derivWithin isOpen_Ioi.uniqueDiffOn le_rfl).congr fun t ht ↦ by
        have hd := ((hf_cd.differentiableOn one_ne_zero) t ht).hasDerivWithinAt
        exact (hd.hasDerivAt (isOpen_Ioi.mem_nhds ht)).deriv
    have hpd_cont : ContinuousOn (psiDeriv ψ f) (Ioi a) := by
      refine ContinuousOn.congr (f := fun t ↦ (deriv ψ t)⁻¹ * deriv f t) ?_ (fun t _ ↦ rfl)
      exact (hψ_dcont.inv₀ fun t ht ↦ (hψ.deriv_pos ht).ne').mul hf_dcont
    exact hpd_cont.comp (hψ.continuousOn_psiShiftInv.mono Ioi_subset_Ici_self)
      hψ.mapsTo_psiShiftInv_Ioi
  have hg_int_seg : ∀ u ≥ (0 : ℝ), IntervalIntegrable gBar volume 0 u := fun u hu ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu]
    have hbd : IntegrableOn (fun v ↦ Real.exp (-s * v) * gBar v) (Ioc 0 u) :=
      hg_int.mono_set Ioc_subset_Ioi_self
    refine (hbd.norm.const_mul (Real.exp (s * u))).mono'
      ((hg_cont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |gBar v| = Real.exp (s * v) * (Real.exp (-s * v) * |gBar v|) := by
            rw [← mul_assoc, ← Real.exp_add, show s * v + -s * v = 0 by ring, Real.exp_zero,
              one_mul]
      _ ≤ Real.exp (s * u) * (Real.exp (-s * v) * |gBar v|) :=
            mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv.2 hs.le)) (by positivity)
  have hftc : ∀ u > (0 : ℝ), fBar u = f a + ∫ v in (0 : ℝ)..u, gBar v := fun u hu ↦ by
    let t := psiShiftInv a ψ u
    have ht : a < t := hψ.mapsTo_psiShiftInv_Ioi hu
    have hev : (fun ε ↦ ∫ v in ε..u, gBar v) =ᶠ[𝓝[>] (0 : ℝ)] fun ε ↦ fBar u - fBar ε := by
      filter_upwards [Ioo_mem_nhdsGT hu] with ε hε
      let tε := psiShiftInv a ψ ε
      have htε : a < tε := hψ.mapsTo_psiShiftInv_Ioi hε.1
      have htε_lt : tε < t := by
        by_contra hle
        push Not at hle
        have hψle : ψ t ≤ ψ tε :=
          hψ.strictMonoOn.monotoneOn (Ioi_subset_Ici_self ht) (Ioi_subset_Ici_self htε) hle
        rw [hψ.apply_psiShiftInv hu.le, hψ.apply_psiShiftInv hε.1.le] at hψle
        linarith [hε.2]
      have hsub_Ioi : Ioo tε t ⊆ Ioi a := fun τ hτ ↦ htε.trans hτ.1
      have hIcc_Ioi : Icc tε t ⊆ Ioi a := fun τ hτ ↦ lt_of_lt_of_le htε hτ.1
      have himg : (fun τ ↦ ψ τ - ψ a) '' Ioo tε t = Ioo ε u := by
        ext v; constructor
        · rintro ⟨τ, hτ, rfl⟩
          have h1 : ψ tε < ψ τ :=
            hψ.strictMonoOn (Ioi_subset_Ici_self htε) (Ioi_subset_Ici_self (hsub_Ioi hτ)) hτ.1
          have h2 : ψ τ < ψ t :=
            hψ.strictMonoOn (Ioi_subset_Ici_self (hsub_Ioi hτ)) (Ioi_subset_Ici_self ht) hτ.2
          rw [hψ.apply_psiShiftInv hε.1.le] at h1
          rw [hψ.apply_psiShiftInv hu.le] at h2
          exact ⟨by linarith, by linarith⟩
        · intro hv
          let τ := psiShiftInv a ψ v
          have hv0 : 0 < v := hε.1.trans hv.1
          have hτ : a < τ := hψ.mapsTo_psiShiftInv_Ioi hv0
          have hψτ : ψ τ = v + ψ a := hψ.apply_psiShiftInv hv0.le
          have htε_τ : tε < τ := by
            by_contra hle
            push Not at hle
            have hψle : ψ τ ≤ ψ tε :=
              hψ.strictMonoOn.monotoneOn (Ioi_subset_Ici_self hτ) (Ioi_subset_Ici_self htε) hle
            rw [hψτ, hψ.apply_psiShiftInv hε.1.le] at hψle
            linarith [hv.1]
          have hτ_t : τ < t := by
            by_contra hle
            push Not at hle
            have hψle : ψ t ≤ ψ τ :=
              hψ.strictMonoOn.monotoneOn (Ioi_subset_Ici_self ht) (Ioi_subset_Ici_self hτ) hle
            rw [hψτ, hψ.apply_psiShiftInv hu.le] at hψle
            linarith [hv.2]
          exact ⟨τ, ⟨htε_τ, hτ_t⟩, by linarith⟩
      have hcov : ∫ v in ε..u, gBar v = ∫ τ in tε..t, deriv f τ := by
        rw [intervalIntegral.integral_of_le hε.2.le, intervalIntegral.integral_of_le htε_lt.le,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← himg,
          integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
            (hψ.hasDerivWithinAt_sub hsub_Ioi) (hψ.injOn_sub hsub_Ioi)]
        refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
        have hτa : a < τ := hsub_Ioi hτ
        dsimp only [gBar, Function.comp_apply]
        rw [abs_of_pos (hψ.deriv_pos hτa), smul_eq_mul, hψ.psiShiftInv_sub hτa.le,
          psiDeriv_def, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (hψ.deriv_pos hτa).ne', one_mul]
      rw [hcov, intervalIntegral.integral_deriv_of_contDiffOn_Icc (hf_cd.mono hIcc_Ioi) htε_lt.le]
      rfl
    have hlim_lhs : Tendsto (fun ε ↦ ∫ v in ε..u, gBar v) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ v in (0 : ℝ)..u, gBar v)) := by
      have hg_uIcc : IntegrableOn gBar (uIcc 0 u) volume := by
        rw [uIcc_of_le hu.le]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hu.le).mp (hg_int_seg u hu.le)
      have hprim : ContinuousOn (fun ε ↦ ∫ v in (0 : ℝ)..ε, gBar v) (uIcc 0 u) :=
        intervalIntegral.continuousOn_primitive_interval hg_uIcc
      have hprim0 : Tendsto (fun ε ↦ ∫ v in (0 : ℝ)..ε, gBar v) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h1 : Tendsto (fun ε ↦ ∫ v in (0 : ℝ)..ε, gBar v) (𝓝[Ioo 0 u] (0 : ℝ))
            (𝓝 (∫ v in (0 : ℝ)..(0 : ℝ), gBar v)) :=
          (hprim 0 left_mem_uIcc).mono_left
            (nhdsWithin_mono 0 (by rw [uIcc_of_le hu.le]; exact Ioo_subset_Icc_self))
        rw [intervalIntegral.integral_same] at h1
        exact h1.mono_left (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsGT hu))
      have heq_sub : (fun ε ↦ ∫ v in ε..u, gBar v) =ᶠ[𝓝[>] (0 : ℝ)]
          fun ε ↦ (∫ v in (0 : ℝ)..u, gBar v) - ∫ v in (0 : ℝ)..ε, gBar v := by
        filter_upwards [Ioo_mem_nhdsGT hu] with ε hε
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hg_int_seg ε hε.1.le)
          ((hg_int_seg u hu.le).mono_set
            (by rw [uIcc_of_le hu.le, uIcc_of_le hε.2.le]; exact Icc_subset_Icc_left hε.1.le))
        linarith
      have hsub := (tendsto_const_nhds (x := ∫ v in (0 : ℝ)..u, gBar v)).sub hprim0
      rw [sub_zero] at hsub
      exact hsub.congr' heq_sub.symm
    have hlim_rhs : Tendsto (fun ε ↦ fBar u - fBar ε) (𝓝[>] (0 : ℝ)) (𝓝 (fBar u - f a)) := by
      have hfBar_cont : ContinuousOn fBar (Ici 0) :=
        hf_cont.comp hψ.continuousOn_psiShiftInv hψ.mapsTo_psiShiftInv
      have hfBar0 : fBar 0 = f a := by
        dsimp only [fBar, Function.comp_apply]
        have h0 : psiShiftInv a ψ 0 = a := by
          simpa only [sub_self] using hψ.psiShiftInv_sub (le_refl a)
        rw [h0]
      have hfBar_lim : Tendsto fBar (𝓝[>] (0 : ℝ)) (𝓝 (f a)) := by
        rw [← hfBar0]
        exact (hfBar_cont 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      exact tendsto_const_nhds.sub hfBar_lim
    have heq := tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' hev.symm)
    linarith
  obtain ⟨hfBar_int, hlap⟩ := LaplaceTransform.realLaplaceTransform_add_intervalIntegral
    (hg_cont.aestronglyMeasurable measurableSet_Ioi) hg_int_seg hg_int hs hftc
  refine ⟨(psiLaplaceIntegrable_iff_realLaplace hψ).mpr hfBar_int, ?_⟩
  rw [realPsiLaplaceTransform_eq_realLaplaceTransform hψ,
    realPsiLaplaceTransform_eq_realLaplaceTransform hψ]
  change LaplaceTransform.realLaplaceTransform gBar s =
    s * LaplaceTransform.realLaplaceTransform fBar s - f a
  rw [hlap]
  field_simp [hs.ne']
  ring

/-- **Laplace transform of iterated $\psi$-derivatives**: for $n \in \mathbb{N}$ and $s > 0$,
$\mathcal{L}_{\psi, a}\{f_\psi^{[n]}\}(s) =
s^n \mathcal{L}_{\psi, a}\{f\}(s) - \sum_{k=0}^{n-1} s^{n - 1 - k} f_\psi^{[k]}(a)$. -/
theorem realPsiLaplaceTransform_iteratedPsiDeriv {ψ : ℝ → ℝ} {a s : ℝ} {f : ℝ → ℝ}
    (hψ : IsPsiScaleOnIci a ψ) (hs : 0 < s) :
    ∀ n : ℕ,
      (∀ k < n, ContinuousOn (iteratedPsiDeriv k ψ f) (Ici a)) →
      (∀ k < n, ContDiffOn ℝ 1 (iteratedPsiDeriv k ψ f) (Ioi a)) →
      PsiLaplaceIntegrable ψ a (iteratedPsiDeriv n ψ f) s →
      PsiLaplaceIntegrable ψ a f s ∧
        realPsiLaplaceTransform ψ a (iteratedPsiDeriv n ψ f) s =
          s ^ n * realPsiLaplaceTransform ψ a f s -
            ∑ k ∈ Finset.range n, s ^ (n - 1 - k) * iteratedPsiDeriv k ψ f a
  | 0, _, _, h0 => ⟨by simpa only [iteratedPsiDeriv_zero] using h0, by simp⟩
  | n + 1, hcont, hcd, hn1 => by
    have hstep := realPsiLaplaceTransform_psiDeriv hψ hs (hcont n (Nat.lt_succ_self n))
      (hcd n (Nat.lt_succ_self n)) (by simpa only [iteratedPsiDeriv_succ] using hn1)
    have hih := realPsiLaplaceTransform_iteratedPsiDeriv hψ hs n
      (fun k hk ↦ hcont k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hcd k (Nat.lt_succ_of_lt hk)) hstep.1
    refine ⟨hih.1, ?_⟩
    rw [iteratedPsiDeriv_succ, hstep.2, hih.2, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    rw [mul_sub, ← mul_assoc, ← pow_succ', Finset.mul_sum]
    have hsum : ∑ x ∈ Finset.range n, s * (s ^ (n - 1 - x) * iteratedPsiDeriv x ψ f a) =
        ∑ x ∈ Finset.range n, s ^ (n - x) * iteratedPsiDeriv x ψ f a := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx_lt : x < n := Finset.mem_range.mp hx
      rw [← mul_assoc, ← pow_succ', show n - 1 - x + 1 = n - x by omega]
    rw [hsum]
    ring

/-- **Lemma 7**: for any $\alpha > 0$ with
$n = \lceil\alpha\rceil$, if $f_\psi^{[k]}$ is continuous on $[a, \infty)$ and $C^1$ on
$(a, \infty)$ for $k < n$, and $f_\psi^{[n]}$ is $\psi$-Laplace integrable at $s > 0$, then
$$\mathcal{L}_{\psi, a}\{{}^C D_{a^+}^{\alpha, \psi} f\}(s) =
s^\alpha \left(\mathcal{L}_{\psi, a}\{f\}(s) -
\sum_{k=0}^{n-1} s^{-(k : \mathbb{R}) - 1} f_\psi^{[k]}(a)\right).$$ -/
theorem realPsiLaplaceTransform_psiCaputoDeriv {ψ : ℝ → ℝ} {a α s : ℝ} {f : ℝ → ℝ}
    (hψ : IsPsiScaleOnIci a ψ) (hs : 0 < s)
    (hcont : ∀ k < Nat.ceil α, ContinuousOn (iteratedPsiDeriv k ψ f) (Ici a))
    (hcd : ∀ k < Nat.ceil α, ContDiffOn ℝ 1 (iteratedPsiDeriv k ψ f) (Ioi a))
    (hint : PsiLaplaceIntegrable ψ a (iteratedPsiDeriv (Nat.ceil α) ψ f) s) :
    realPsiLaplaceTransform ψ a (psiCaputoDeriv α a ψ f) s =
      s ^ α * (realPsiLaplaceTransform ψ a f s -
        ∑ k ∈ Finset.range (Nat.ceil α), s ^ (-(k : ℝ) - 1) * iteratedPsiDeriv k ψ f a) := by
  set n := Nat.ceil α
  have hiter := (realPsiLaplaceTransform_iteratedPsiDeriv hψ hs n hcont hcd hint).2
  have hsum_eq :
      s ^ α * (realPsiLaplaceTransform ψ a f s -
        ∑ k ∈ Finset.range n, s ^ (-(k : ℝ) - 1) * iteratedPsiDeriv k ψ f a) =
      s ^ (α - (n : ℝ)) * (s ^ n * realPsiLaplaceTransform ψ a f s -
        ∑ k ∈ Finset.range n, s ^ (n - 1 - k) * iteratedPsiDeriv k ψ f a) := by
    rw [mul_sub, mul_sub, ← mul_assoc, ← Real.rpow_natCast s n, ← Real.rpow_add hs,
      show α - (n : ℝ) + (n : ℝ) = α by ring, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    rw [← mul_assoc, ← mul_assoc, ← Real.rpow_natCast s (n - 1 - k), ← Real.rpow_add hs,
      ← Real.rpow_add hs]
    congr 2
    have hk1 : k + 1 ≤ n := hk_lt
    have hsub : n - 1 - k + k + 1 = n := by omega
    have hcast : ((n - 1 - k : ℕ) : ℝ) + (k : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hsub
    linarith
  rw [hsum_eq, ← hiter]
  have hcongr : EqOn (psiCaputoDeriv α a ψ f)
      (if α = (n : ℝ) then iteratedPsiDeriv n ψ f
       else psiRiemannLiouvilleIntegral ψ ((n : ℝ) - α) a (iteratedPsiDeriv n ψ f)) (Ioi a) := by
    intro t _
    rw [psiCaputoDeriv_def]
    split_ifs <;> rfl
  rw [realPsiLaplaceTransform_congr hcongr s]
  by_cases hnat : α = (n : ℝ)
  · simp [hnat]
  · simp only [hnat, ↓reduceIte]
    have hpos : 0 < (n : ℝ) - α := by
      have hle : α ≤ (n : ℝ) := Nat.le_ceil α
      exact sub_pos.mpr (lt_of_le_of_ne hle hnat)
    rw [realPsiLaplaceTransform_psiRiemannLiouvilleIntegral hψ hpos hs hint,
      show -((n : ℝ) - α) = α - (n : ℝ) by ring]

/-- **Lemma 8, equation `\eqref{GL-M2}` (real form)**: for $\alpha, \beta, s > 0$ and
$|\lambda| < s^\alpha$,
$$\mathcal{L}_{\psi, a}\{(\psi(t)-\psi(a))^{\beta-1}
  E_{\alpha,\beta}(\lambda(\psi(t)-\psi(a))^\alpha)\}(s)
= s^{\alpha - \beta} / (s^\alpha - \lambda).$$ -/
theorem realPsiLaplaceTransform_rpow_mul_mittagLeffler {ψ : ℝ → ℝ} {a α β lam s : ℝ}
    (hψ : IsPsiScaleOnIci a ψ) (hα : 0 < α) (hβ : 0 < β) (hs : 0 < s) (hlam : |lam| < s ^ α) :
    realPsiLaplaceTransform ψ a
        (fun t ↦ (ψ t - ψ a) ^ (β - 1) * Real.mittagLeffler α β (lam * (ψ t - ψ a) ^ α)) s =
      s ^ (α - β) / (s ^ α - lam) := by
  rw [realPsiLaplaceTransform_eq_realLaplaceTransform hψ]
  have hcongr : EqOn
      ((fun t ↦ (ψ t - ψ a) ^ (β - 1) * Real.mittagLeffler α β (lam * (ψ t - ψ a) ^ α)) ∘
        psiShiftInv a ψ)
      (fun u ↦ u ^ (β - 1) * Real.mittagLeffler α β (lam * u ^ α)) (Ioi 0) := fun u hu ↦ by
    dsimp only [Function.comp_apply]
    rw [hψ.apply_psiShiftInv (mem_Ioi.mp hu).le, add_sub_cancel_right]
  rw [LaplaceTransform.realLaplaceTransform_congr hcongr s]
  exact LaplaceTransform.realLaplaceTransform_rpow_mul_mittagLeffler hα hβ hs hlam

/-- Integrability counterpart of Lemma 8 (`\eqref{GL-M2}`). -/
theorem psiLaplaceIntegrable_rpow_mul_mittagLeffler {ψ : ℝ → ℝ} {a α β lam s : ℝ}
    (hψ : IsPsiScaleOnIci a ψ) (hα : 0 < α) (hβ : 0 < β) (hs : 0 < s) (hlam : |lam| < s ^ α) :
    PsiLaplaceIntegrable ψ a
      (fun t ↦ (ψ t - ψ a) ^ (β - 1) * Real.mittagLeffler α β (lam * (ψ t - ψ a) ^ α)) s := by
  rw [psiLaplaceIntegrable_iff_realLaplace hψ]
  refine (Real.integrableOn_exp_neg_mul_rpow_mul_mittagLeffler hα hβ hs hlam).congr_fun
    (fun u hu ↦ ?_) measurableSet_Ioi
  dsimp only [Function.comp_apply]
  rw [hψ.apply_psiShiftInv (mem_Ioi.mp hu).le, add_sub_cancel_right]

/-- **Lemma 8, equation `\eqref{GL-M1}` (real form)**: for $\alpha, s > 0$ and
$|\lambda| < s^\alpha$,
$\mathcal{L}_{\psi, a}\{E_\alpha(\lambda (\psi(t)-\psi(a))^\alpha)\}(s)
= s^{\alpha - 1} / (s^\alpha - \lambda)$. -/
theorem realPsiLaplaceTransform_mittagLefflerOne {ψ : ℝ → ℝ} {a α lam s : ℝ}
    (hψ : IsPsiScaleOnIci a ψ) (hα : 0 < α) (hs : 0 < s) (hlam : |lam| < s ^ α) :
    realPsiLaplaceTransform ψ a
        (fun t ↦ Real.mittagLefflerOne α (lam * (ψ t - ψ a) ^ α)) s =
      s ^ (α - 1) / (s ^ α - lam) := by
  simpa only [sub_self, Real.rpow_zero, one_mul, Real.mittagLefflerOne_def] using
    realPsiLaplaceTransform_rpow_mul_mittagLeffler (lam := lam) hψ hα zero_lt_one hs hlam

/-- Integrability counterpart of Lemma 8 (`\eqref{GL-M1}`). -/
theorem psiLaplaceIntegrable_mittagLefflerOne {ψ : ℝ → ℝ} {a α lam s : ℝ}
    (hψ : IsPsiScaleOnIci a ψ) (hα : 0 < α) (hs : 0 < s) (hlam : |lam| < s ^ α) :
    PsiLaplaceIntegrable ψ a
      (fun t ↦ Real.mittagLefflerOne α (lam * (ψ t - ψ a) ^ α)) s := by
  simpa only [sub_self, Real.rpow_zero, one_mul, Real.mittagLefflerOne_def] using
    psiLaplaceIntegrable_rpow_mul_mittagLeffler (lam := lam) hψ hα zero_lt_one hs hlam

/-- **Lemma 8, equation `\eqref{GL-M2}` (complex form)**: for $\mathrm{Re}(\alpha) > 0$,
$\mathrm{Re}(\beta) > 0$, $\mathrm{Re}(s) > 0$, and the exact complex strip bound
$\|\lambda\| e^{\pi |\mathrm{Im}(\alpha)| / 2} < (\mathrm{Re}\,s)^{\mathrm{Re}\,\alpha}$,
$$\mathcal{L}_{\psi, a}\{(\psi(t)-\psi(a))^{\beta-1}
  E_{\alpha,\beta}(\lambda(\psi(t)-\psi(a))^\alpha)\}(s)
= s^{\alpha - \beta} / (s^\alpha - \lambda).$$ -/
theorem psiLaplaceTransform_rpow_mul_mittagLeffler {ψ : ℝ → ℝ} {a : ℝ} {α β lam s : ℂ}
    (hψ : IsPsiScaleOnIci a ψ) (hα : 0 < α.re) (hβ : 0 < β.re) (hs : 0 < s.re)
    (hdom : ‖lam‖ * Real.exp (Real.pi * |α.im| / 2) < s.re ^ α.re) :
    psiLaplaceTransform ψ a
        (fun t ↦ ((ψ t - ψ a : ℝ) : ℂ) ^ (β - 1) *
          Complex.mittagLeffler α β (lam * ((ψ t - ψ a : ℝ) : ℂ) ^ α)) s =
      s ^ (α - β) / (s ^ α - lam) := by
  rw [psiLaplaceTransform_eq_oneSidedLaplace hψ]
  have hcongr : EqOn
      ((fun t ↦ ((ψ t - ψ a : ℝ) : ℂ) ^ (β - 1) *
        Complex.mittagLeffler α β (lam * ((ψ t - ψ a : ℝ) : ℂ) ^ α)) ∘ psiShiftInv a ψ)
      (Complex.prabhakarKernel α β lam 1) (Ioi 0) := fun u hu ↦ by
    dsimp only [Function.comp_apply]
    rw [hψ.apply_psiShiftInv (mem_Ioi.mp hu).le, add_sub_cancel_right,
      Complex.prabhakarKernel_def, Complex.prabhakar_one_gamma]
  have hlap_congr :
      PaleyWiener.oneSidedLaplace
        ((fun t ↦ ((ψ t - ψ a : ℝ) : ℂ) ^ (β - 1) *
          Complex.mittagLeffler α β (lam * ((ψ t - ψ a : ℝ) : ℂ) ^ α)) ∘ psiShiftInv a ψ) s =
      PaleyWiener.oneSidedLaplace (Complex.prabhakarKernel α β lam 1) s := by
    rw [PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by rw [hcongr hu]
  rw [hlap_congr, PaleyWiener.oneSidedLaplace_prabhakarKernel hα hβ hs hdom]
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hsα_ne : s ^ α ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hs_ne)
  have hsub_ne : s ^ α - lam ≠ 0 := by
    intro h
    have harg : |s.arg| ≤ Real.pi / 2 :=
      (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs)).le
    have hnorm_eq : ‖s ^ α‖ = ‖s‖ ^ α.re * Real.exp (-s.arg * α.im) := by
      rw [Complex.cpow_def_of_ne_zero hs_ne, Complex.norm_exp, Complex.mul_re,
        Complex.log_re, Complex.log_im, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg,
        ← Real.rpow_def_of_pos (norm_pos_iff.mpr hs_ne), neg_mul]
    have hnorm_sα : s.re ^ α.re ≤ ‖s ^ α‖ * Real.exp (Real.pi * |α.im| / 2) := by
      rw [hnorm_eq]
      have h1 : s.re ^ α.re ≤ ‖s‖ ^ α.re :=
        Real.rpow_le_rpow hs.le (Complex.re_le_norm s) hα.le
      have h2 : 1 ≤ Real.exp (-s.arg * α.im) * Real.exp (Real.pi * |α.im| / 2) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have hmul : s.arg * α.im ≤ Real.pi * |α.im| / 2 := by
          calc s.arg * α.im ≤ |s.arg * α.im| := le_abs_self _
            _ = |s.arg| * |α.im| := abs_mul _ _
            _ ≤ (Real.pi / 2) * |α.im| := mul_le_mul_of_nonneg_right harg (abs_nonneg _)
            _ = Real.pi * |α.im| / 2 := by ring
        linarith
      calc s.re ^ α.re ≤ ‖s‖ ^ α.re * 1 := by simpa using h1
        _ ≤ ‖s‖ ^ α.re * (Real.exp (-s.arg * α.im) * Real.exp (Real.pi * |α.im| / 2)) :=
            mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (norm_nonneg _) _)
        _ = ‖s‖ ^ α.re * Real.exp (-s.arg * α.im) * Real.exp (Real.pi * |α.im| / 2) := by ring
    have heq : lam = s ^ α := (sub_eq_zero.mp h).symm
    rw [heq] at hdom
    linarith
  rw [Complex.cpow_neg_one, Complex.cpow_sub _ _ hs_ne, Complex.cpow_neg, Complex.cpow_neg]
  field_simp [hsα_ne, hsub_ne]

/-- **Lemma 8, equation `\eqref{GL-M1}` (complex form)**: for $\mathrm{Re}(\alpha) > 0$,
$\mathrm{Re}(s) > 0$, and $\|\lambda\| e^{\pi |\mathrm{Im}(\alpha)| / 2} <
(\mathrm{Re}\,s)^{\mathrm{Re}\,\alpha}$,
$\mathcal{L}_{\psi, a}\{E_\alpha(\lambda (\psi(t)-\psi(a))^\alpha)\}(s)
= s^{\alpha - 1} / (s^\alpha - \lambda)$. -/
theorem psiLaplaceTransform_mittagLefflerOne {ψ : ℝ → ℝ} {a : ℝ} {α lam s : ℂ}
    (hψ : IsPsiScaleOnIci a ψ) (hα : 0 < α.re) (hs : 0 < s.re)
    (hdom : ‖lam‖ * Real.exp (Real.pi * |α.im| / 2) < s.re ^ α.re) :
    psiLaplaceTransform ψ a
        (fun t ↦ Complex.mittagLefflerOne α (lam * ((ψ t - ψ a : ℝ) : ℂ) ^ α)) s =
      s ^ (α - 1) / (s ^ α - lam) := by
  simpa only [sub_self, Complex.cpow_zero, one_mul, Complex.mittagLefflerOne_def] using
    psiLaplaceTransform_rpow_mul_mittagLeffler (β := 1) (lam := lam) hψ hα (by simp) hs hdom

end ConjugationAndLemmas

end Papers.arxiv_2402_10319
