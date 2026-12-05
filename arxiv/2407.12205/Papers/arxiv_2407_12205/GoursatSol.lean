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
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2407_12205.Defs
public import Papers.arxiv_2407_12205.Goursat
public import Papers.arxiv_2407_12205.GoursatRegularity
public import Papers.arxiv_2407_12205.GoursatVolterra

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Well-Posedness of the Matrix Goursat Problem (`Lemma 1` / `\label{Asol}`)

Formalizes the entrywise Goursat system predicate `IsGoursatSol` (`(2.1)`) and proves existence and
uniqueness (`lemma1_asol`, `Lemma 1` / `\label{Asol}`) by reducing any `C²` Goursat solution to
the characteristic Volterra integral equation (`goursatKernel_unique_volterra`).

## Main declarations

* `Papers.«arxiv-2407.12205».IsGoursatSol`: entrywise Goursat PDE, boundary, and diagonal system.
* `Papers.«arxiv-2407.12205».lemma1_asol`: existence and uniqueness for `(2.1)` (`Lemma 1`).

## Source correspondence

* `main.tex` (`arXiv:2407.12205v1`):
  - Section 2, Lemma 1 (`\label{Asol}`, `(2.1)`, lines 728–744): `IsGoursatSol`, `lemma1_asol`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_12205

open Filter Matrix MeasureTheory Set Topology
open scoped ContDiff Interval

/-! ### 1. Goursat System `(2.1)` and Lemma 1 (`\label{Asol}`) -/

section GoursatSystem

/-- Entrywise formulation of the Goursat problem `(2.1)` (`\label{Asol}`) on `omegaClosed ℓ`. -/
def IsGoursatSol {N : ℕ} (ℓ : ℝ) (P Q : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (K : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  IsC2MatrixOnSet (omegaClosed ℓ) K ∧
  (∀ p ∈ omegaOpen ℓ, ∀ i j : Fin N,
    deriv (fun s ↦ deriv (fun t ↦ K t p.2 i j) s) p.1 -
      deriv (fun s ↦ deriv (fun t ↦ K p.1 t i j) s) p.2 =
    (Q p.1 * K p.1 p.2 - K p.1 p.2 * P p.2) i j) ∧
  (∀ x ∈ Ioo 0 ℓ, ∀ i j : Fin N,
    HasDerivWithinAt (fun y ↦ K x y i j) 0 (Icc 0 x) 0) ∧
  (∀ x ∈ Ioo 0 ℓ, ∀ i j : Fin N,
    HasDerivWithinAt (fun t ↦ K t t i j) (((1 / 2 : ℝ) • (Q x - P x)) i j) (Icc 0 ℓ) x) ∧
  K 0 0 = 0

theorem isGoursatSol_def {N : ℕ} (ℓ : ℝ) (P Q : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (K : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ) :
    IsGoursatSol ℓ P Q K =
      (IsC2MatrixOnSet (omegaClosed ℓ) K ∧
      (∀ p ∈ omegaOpen ℓ, ∀ i j : Fin N,
        deriv (fun s ↦ deriv (fun t ↦ K t p.2 i j) s) p.1 -
          deriv (fun s ↦ deriv (fun t ↦ K p.1 t i j) s) p.2 =
        (Q p.1 * K p.1 p.2 - K p.1 p.2 * P p.2) i j) ∧
      (∀ x ∈ Ioo 0 ℓ, ∀ i j : Fin N,
        HasDerivWithinAt (fun y ↦ K x y i j) 0 (Icc 0 x) 0) ∧
      (∀ x ∈ Ioo 0 ℓ, ∀ i j : Fin N,
        HasDerivWithinAt (fun t ↦ K t t i j)
          (((1 / 2 : ℝ) • (Q x - P x)) i j) (Icc 0 ℓ) x) ∧
      K 0 0 = 0) := by rfl

theorem isGoursatSol_iff {N : ℕ} {ℓ : ℝ} {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {K : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ} :
    IsGoursatSol ℓ P Q K ↔
      IsC2MatrixOnSet (omegaClosed ℓ) K ∧
      (∀ p ∈ omegaOpen ℓ, ∀ i j : Fin N,
        deriv (fun s ↦ deriv (fun t ↦ K t p.2 i j) s) p.1 -
          deriv (fun s ↦ deriv (fun t ↦ K p.1 t i j) s) p.2 =
        (Q p.1 * K p.1 p.2 - K p.1 p.2 * P p.2) i j) ∧
      (∀ x ∈ Ioo 0 ℓ, ∀ i j : Fin N,
        HasDerivWithinAt (fun y ↦ K x y i j) 0 (Icc 0 x) 0) ∧
      (∀ x ∈ Ioo 0 ℓ, ∀ i j : Fin N,
        HasDerivWithinAt (fun t ↦ K t t i j)
          (((1 / 2 : ℝ) • (Q x - P x)) i j) (Icc 0 ℓ) x) ∧
      K 0 0 = 0 := by rfl

private lemma deriv_deriv_fst_at {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    deriv (fun s ↦ deriv (fun t ↦ f (t, p.2)) s) p.1 =
      fderiv ℝ (fderiv ℝ f) p (1, 0) (1, 0) := by
  have hev : ∀ᶠ s in 𝓝 p.1, ContDiffAt ℝ 2 f (s, p.2) :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto (hf.eventually (by simp))
  have hd1 : ∀ᶠ s in 𝓝 p.1, deriv (fun t ↦ f (t, p.2)) s = fderiv ℝ f (s, p.2) (1, 0) := by
    filter_upwards [hev] with s hs
    exact ((hs.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt s
      (HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s p.2))).deriv
  rw [Filter.EventuallyEq.deriv_eq hd1]
  have hdf := ((hf.fderiv_right le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hc := (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp p hdf
  exact (hc.comp_hasDerivAt p.1 (HasDerivAt.prodMk (hasDerivAt_id p.1)
    (hasDerivAt_const p.1 p.2))).deriv

private lemma deriv_deriv_snd_at {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    deriv (fun s ↦ deriv (fun t ↦ f (p.1, t)) s) p.2 =
      fderiv ℝ (fderiv ℝ f) p (0, 1) (0, 1) := by
  have hev : ∀ᶠ s in 𝓝 p.2, ContDiffAt ℝ 2 f (p.1, s) :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto (hf.eventually (by simp))
  have hd1 : ∀ᶠ s in 𝓝 p.2, deriv (fun t ↦ f (p.1, t)) s = fderiv ℝ f (p.1, s) (0, 1) := by
    filter_upwards [hev] with s hs
    exact ((hs.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt s
      (HasDerivAt.prodMk (hasDerivAt_const s p.1) (hasDerivAt_id s))).deriv
  rw [Filter.EventuallyEq.deriv_eq hd1]
  have hdf := ((hf.fderiv_right le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hc := (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp p hdf
  exact (hc.comp_hasDerivAt p.2 (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1)
    (hasDerivAt_id p.2))).deriv

private lemma continuousOn_sum_fin {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] {N : ℕ} {s : Set α}
    (f : Fin N → α → β) (hf : ∀ k : Fin N, ContinuousOn (f k) s) :
    ContinuousOn (fun a ↦ ∑ k : Fin N, f k a) s := by
  refine Finset.induction_on (Finset.univ : Finset (Fin N)) continuousOn_const ?_
  intro k t hkt ih
  exact ((hf k).add ih).congr fun a _ ↦ by simp [Finset.sum_insert hkt]

private lemma continuousOn_char_fst {F : ℝ × ℝ → ℂ} {ℓ a b y : ℝ}
    (hF : ContinuousOn F (charDomain ℓ))
    (hmem : ∀ r ∈ Icc a b, (r, y) ∈ charDomain ℓ) :
    ContinuousOn (fun r ↦ F (r, y)) (Icc a b) :=
  hF.comp (continuous_id.prodMk continuous_const).continuousOn hmem

private lemma continuousOn_char_snd {F : ℝ × ℝ → ℂ} {ℓ a b x : ℝ}
    (hF : ContinuousOn F (charDomain ℓ))
    (hmem : ∀ τ ∈ Icc a b, (x, τ) ∈ charDomain ℓ) :
    ContinuousOn (fun τ ↦ F (x, τ)) (Icc a b) :=
  hF.comp (continuous_const.prodMk continuous_id).continuousOn hmem

private lemma goursatSol_char_integrate {ℓ : ℝ} (hℓ : 0 < ℓ)
    {g gxi geta : ℝ × ℝ → ℂ} {G : ℝ → ℝ → ℂ} {b : ℝ → ℂ}
    (hg_cd : ContDiffOn ℝ 2 g (charDomain ℓ))
    (hgxi_cd : ContDiffOn ℝ 1 gxi (charDomain ℓ))
    (hgeta_cd : ContDiffOn ℝ 1 geta (charDomain ℓ))
    (hgxi_def : ∀ q, gxi q = fderivWithin ℝ g (charDomain ℓ) q (1, 0))
    (hgeta_def : ∀ q, geta q = fderivWithin ℝ g (charDomain ℓ) q (0, 1))
    (hG_cont : ContinuousOn (Function.uncurry G) (charDomain ℓ))
    (hb_cont : ContinuousOn b (Icc 0 ℓ))
    (hg0 : g (0, 0) = 0)
    (hgxi_base : ∀ r ∈ Icc 0 ℓ, gxi (r, 0) = (1 / 2 : ℝ) • b r)
    (hdiag : ∀ η ∈ Icc 0 (ℓ / 2), geta (η, η) = gxi (η, η))
    (hDgeta_all : ∀ q ∈ charDomain ℓ, fderivWithin ℝ geta (charDomain ℓ) q (1, 0) = G q.1 q.2)
    (hDgxi_all : ∀ q ∈ charDomain ℓ, fderivWithin ℝ gxi (charDomain ℓ) q (0, 1) = G q.1 q.2) :
    ∀ q ∈ charDomain ℓ,
      g q = (1 / 2 : ℝ) • (∫ r in 0..q.1, b r) + (1 / 2 : ℝ) • (∫ r in 0..q.2, b r) +
        (2 : ℝ) • (∫ r in 0..q.2, ∫ τ in 0..r, G r τ) +
        (∫ r in q.2..q.1, ∫ τ in 0..q.2, G r τ) := by
  have hG_ext : Continuous (fun q : ℝ × ℝ ↦ G (retractChar ℓ q).1 (retractChar ℓ q).2) :=
    hG_cont.comp_continuous (continuous_retractChar ℓ) (retractChar_mem hℓ.le)
  intro q hq
  have hq' := mem_charDomain_iff.mp hq
  have hg_base : ∀ ξ ∈ Icc 0 ℓ, g (ξ, 0) = (1 / 2 : ℝ) • ∫ r in 0..ξ, b r := by
    intro ξ hξ
    have hderiv : ∀ r ∈ Icc 0 ξ,
        HasDerivWithinAt (fun t ↦ g (t, 0)) ((1 / 2 : ℝ) • b r) (Icc 0 ξ) r := fun r hr ↦ by
      have hrℓ : r ∈ Icc 0 ℓ := ⟨hr.1, hr.2.trans hξ.2⟩
      have hmem : (r, 0) ∈ charDomain ℓ :=
        mem_charDomain_iff.mpr ⟨le_rfl, hrℓ.1, by simpa using hrℓ.2⟩
      have hDg := (hg_cd.differentiableOn (by norm_num) (r, 0) hmem).hasFDerivWithinAt
      have hmaps : MapsTo (fun t ↦ (t, (0 : ℝ))) (Icc 0 ξ) (charDomain ℓ) := fun t ht ↦
        mem_charDomain_iff.mpr ⟨le_rfl, ht.1, by linarith [ht.2, hξ.2]⟩
      have h1 := hDg.comp_hasDerivWithinAt r
        (HasDerivAt.prodMk (hasDerivAt_id r) (hasDerivAt_const r 0)).hasDerivWithinAt hmaps
      have heq_der := hgxi_base r hrℓ
      rw [hgxi_def] at heq_der
      exact h1.congr_deriv (by simpa using heq_der)
    have hcont : ContinuousOn (fun r ↦ (1 / 2 : ℝ) • b r) (uIcc 0 ξ) := by
      rw [uIcc_of_le hξ.1]
      exact (hb_cont.const_smul (1 / 2 : ℝ)).mono (Icc_subset_Icc_right hξ.2)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hξ.1
      (continuousOn_char_fst hg_cd.continuousOn fun t ht ↦
        mem_charDomain_iff.mpr ⟨le_rfl, ht.1, by linarith [ht.2, hξ.2]⟩)
      (fun r hr ↦ (hderiv r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2))
      hcont.intervalIntegrable
    rw [intervalIntegral.integral_smul] at hint
    rw [hint, hg0, sub_zero]
  have hgxi_diag : ∀ η ∈ Icc 0 (ℓ / 2),
      gxi (η, η) = (1 / 2 : ℝ) • b η + ∫ τ in 0..η, G η τ := by
    intro η hη
    have hcont : ContinuousOn (fun τ ↦ G η τ) (uIcc 0 η) := by
      rw [uIcc_of_le hη.1]
      exact continuousOn_char_snd hG_cont fun τ hτ ↦
        mem_charDomain_iff.mpr ⟨hτ.1, hτ.2, by linarith [hτ.2, hη.2]⟩
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hη.1
      (continuousOn_char_snd hgxi_cd.continuousOn fun τ hτ ↦
        mem_charDomain_iff.mpr ⟨hτ.1, hτ.2, by linarith [hτ.2, hη.2]⟩)
      (fun τ hτ ↦ by
        have hmem : (η, τ) ∈ charDomain ℓ :=
          mem_charDomain_iff.mpr ⟨hτ.1.le, hτ.2.le, by linarith [hτ.2, hη.2]⟩
        have hD := (hgxi_cd.differentiableOn one_ne_zero (η, τ) hmem).hasFDerivWithinAt
        have hmaps : MapsTo (fun s ↦ (η, s)) (Icc 0 η) (charDomain ℓ) := fun s hs ↦
          mem_charDomain_iff.mpr ⟨hs.1, hs.2, by linarith [hs.2, hη.2]⟩
        have hd := hD.comp_hasDerivWithinAt τ
          (HasDerivAt.prodMk (hasDerivAt_const τ η) (hasDerivAt_id τ)).hasDerivWithinAt hmaps
        have hde := hDgxi_all (η, τ) hmem
        dsimp only at hde
        exact (hd.hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)).congr_deriv (by simpa using hde))
      hcont.intervalIntegrable
    have hg0' := hgxi_base η ⟨hη.1, by linarith [hη.2]⟩
    linear_combination -hint + hg0'
  have hgeta_val : ∀ q₀ ∈ charDomain ℓ, geta q₀ =
      (1 / 2 : ℝ) • b q₀.2 + (∫ τ in 0..q₀.2, G q₀.2 τ) +
        ∫ r in q₀.2..q₀.1, G r q₀.2 := by
    intro q₀ hq₀
    have hq₀' := mem_charDomain_iff.mp hq₀
    have hcont : ContinuousOn (fun r ↦ G r q₀.2) (uIcc q₀.2 q₀.1) := by
      rw [uIcc_of_le hq₀'.2.1]
      exact continuousOn_char_fst hG_cont fun r hr ↦
        mem_charDomain_iff.mpr ⟨hq₀'.1, hr.1, by linarith [hr.2, hq₀'.2.2]⟩
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hq₀'.2.1
      (continuousOn_char_fst hgeta_cd.continuousOn fun r hr ↦
        mem_charDomain_iff.mpr ⟨hq₀'.1, hr.1, by linarith [hr.2, hq₀'.2.2]⟩)
      (fun r hr ↦ by
        have hmem : (r, q₀.2) ∈ charDomain ℓ :=
          mem_charDomain_iff.mpr ⟨hq₀'.1, hr.1.le, by linarith [hr.2, hq₀'.2.2]⟩
        have hD := (hgeta_cd.differentiableOn one_ne_zero (r, q₀.2) hmem).hasFDerivWithinAt
        have hmaps : MapsTo (fun s ↦ (s, q₀.2)) (Icc q₀.2 q₀.1) (charDomain ℓ) := fun s hs ↦
          mem_charDomain_iff.mpr ⟨hq₀'.1, hs.1, by linarith [hs.2, hq₀'.2.2]⟩
        have hd := hD.comp_hasDerivWithinAt r
          (HasDerivAt.prodMk (hasDerivAt_id r) (hasDerivAt_const r q₀.2)).hasDerivWithinAt hmaps
        have hde := hDgeta_all (r, q₀.2) hmem
        dsimp only at hde
        exact (hd.hasDerivAt (Icc_mem_nhds hr.1 hr.2)).congr_deriv (by simpa using hde))
      hcont.intervalIntegrable
    have hq2_half : q₀.2 ∈ Icc 0 (ℓ / 2) := ⟨hq₀'.1, by linarith [hq₀'.2.1, hq₀'.2.2]⟩
    have hdiag0 := (hdiag q₀.2 hq2_half).trans (hgxi_diag q₀.2 hq2_half)
    linear_combination -hint + hdiag0
  have hg_int : g q - g (q.1, 0) = ∫ τ in 0..q.2, geta (q.1, τ) := by
    have hcont : ContinuousOn (fun τ ↦ geta (q.1, τ)) (uIcc 0 q.2) := by
      rw [uIcc_of_le hq'.1]
      exact continuousOn_char_snd hgeta_cd.continuousOn fun τ hτ ↦
        mem_charDomain_iff.mpr ⟨hτ.1, hτ.2.trans hq'.2.1, by linarith [hτ.2, hq'.2.2]⟩
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hq'.1
      (continuousOn_char_snd hg_cd.continuousOn fun τ hτ ↦
        mem_charDomain_iff.mpr ⟨hτ.1, hτ.2.trans hq'.2.1, by linarith [hτ.2, hq'.2.2]⟩)
      (fun τ hτ ↦ ?_) hcont.intervalIntegrable).symm
    have hmem : (q.1, τ) ∈ charDomain ℓ :=
      mem_charDomain_iff.mpr ⟨hτ.1.le, hτ.2.le.trans hq'.2.1, by linarith [hτ.2, hq'.2.2]⟩
    have hD := (hg_cd.differentiableOn (by norm_num) (q.1, τ) hmem).hasFDerivWithinAt
    have hmaps : MapsTo (fun s ↦ (q.1, s)) (Icc 0 q.2) (charDomain ℓ) := fun s hs ↦
      mem_charDomain_iff.mpr ⟨hs.1, hs.2.trans hq'.2.1, by linarith [hs.2, hq'.2.2]⟩
    have hd := hD.comp_hasDerivWithinAt τ
      (HasDerivAt.prodMk (hasDerivAt_const τ q.1) (hasDerivAt_id τ)).hasDerivWithinAt hmaps
    have hde : fderivWithin ℝ g (charDomain ℓ) (q.1, τ) (0, 1) = geta (q.1, τ) :=
      (hgeta_def (q.1, τ)).symm
    exact (hd.hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)).congr_deriv (by simpa using hde)
  let Gext : ℝ → ℝ → ℂ := fun r τ ↦ G (retractChar ℓ (r, τ)).1 (retractChar ℓ (r, τ)).2
  have hGext_cont : Continuous (Function.uncurry Gext) := hG_ext
  have hi1 : IntervalIntegrable (fun τ ↦ (1 / 2 : ℝ) • b τ) volume 0 q.2 := by
    have hc : ContinuousOn (fun τ ↦ (1 / 2 : ℝ) • b τ) (uIcc 0 q.2) := by
      rw [uIcc_of_le hq'.1]
      exact (hb_cont.const_smul (1 / 2 : ℝ)).mono
        (fun τ hτ ↦ ⟨hτ.1, hτ.2.trans (hq'.2.1.trans (by linarith [hq'.1, hq'.2.2]))⟩)
    exact hc.intervalIntegrable
  have hi2 : IntervalIntegrable (fun τ ↦ ∫ s in 0..τ, Gext τ s) volume 0 q.2 :=
    (continuous_parametric_intervalIntegral hGext_cont continuous_const
      continuous_id).intervalIntegrable 0 q.2
  have hi3 : IntervalIntegrable (fun τ ↦ ∫ r in τ..q.1, Gext r τ) volume 0 q.2 := by
    have hsw : Continuous (Function.uncurry fun τ r ↦ Gext r τ) := hGext_cont.comp continuous_swap
    exact (continuous_parametric_intervalIntegral hsw continuous_id
      continuous_const).intervalIntegrable 0 q.2
  have hcongr : ∫ τ in 0..q.2, geta (q.1, τ) =
      (1 / 2 : ℝ) • (∫ r in 0..q.2, b r) + termJ1 Gext q.2 + termJ2 Gext q.1 q.2 := by
    have hsum : ∫ τ in 0..q.2, geta (q.1, τ) =
        ∫ τ in 0..q.2, (((1 / 2 : ℝ) • b τ + ∫ s in 0..τ, Gext τ s) +
          ∫ r in τ..q.1, Gext r τ) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hq'.1] at hτ
      have hmem : (q.1, τ) ∈ charDomain ℓ :=
        mem_charDomain_iff.mpr ⟨hτ.1, hτ.2.trans hq'.2.1, by linarith [hτ.2, hq'.2.2]⟩
      rw [hgeta_val (q.1, τ) hmem]
      dsimp only
      have hJ1 : ∫ s in 0..τ, G τ s = ∫ s in 0..τ, Gext τ s :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hτ.1] at hs
          have hm : (τ, s) ∈ charDomain ℓ :=
            mem_charDomain_iff.mpr ⟨hs.1, hs.2, by linarith [hs.2, hτ.2, hq'.2.1, hq'.2.2]⟩
          simp [Gext, retractChar_of_mem hm]
      have hJ2 : ∫ r in τ..q.1, G r τ = ∫ r in τ..q.1, Gext r τ :=
        intervalIntegral.integral_congr fun r hr ↦ by
          rw [uIcc_of_le (hτ.2.trans hq'.2.1)] at hr
          have hm : (r, τ) ∈ charDomain ℓ :=
            mem_charDomain_iff.mpr ⟨hτ.1, hr.1, by linarith [hr.2, hτ.2, hq'.2.2]⟩
          simp [Gext, retractChar_of_mem hm]
      rw [hJ1, hJ2]
    rw [hsum, intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_smul, termJ1_def,
      termJ2_def]
  have hfub := termJ1_add_termJ2_eq hGext_cont q.1 hq'.1
  have hg1 := hg_base q.1 ⟨hq'.1.trans hq'.2.1, by linarith [hq'.1, hq'.2.2]⟩
  have heq_term1 : termJ1 Gext q.2 = ∫ r in 0..q.2, ∫ τ in 0..r, G r τ := by
    rw [termJ1_def]
    refine intervalIntegral.integral_congr fun r hr ↦ intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hq'.1] at hr; rw [uIcc_of_le hr.1] at hτ
    have hm : (r, τ) ∈ charDomain ℓ :=
      mem_charDomain_iff.mpr ⟨hτ.1, hτ.2, by linarith [hr.2, hτ.2, hq'.2.1, hq'.2.2]⟩
    simp [Gext, retractChar_of_mem hm]
  have heq_term2 : ∫ r in q.2..q.1, ∫ τ in 0..q.2, Gext r τ =
      ∫ r in q.2..q.1, ∫ τ in 0..q.2, G r τ := by
    refine intervalIntegral.integral_congr fun r hr ↦ intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hq'.2.1] at hr; rw [uIcc_of_le hq'.1] at hτ
    have hm : (r, τ) ∈ charDomain ℓ :=
      mem_charDomain_iff.mpr ⟨hτ.1, hτ.2.trans hr.1, by linarith [hr.2, hτ.2, hq'.2.2]⟩
    simp [Gext, retractChar_of_mem hm]
  rw [heq_term1, heq_term2] at hfub
  rw [heq_term1] at hcongr
  linear_combination hg_int + hg1 + hcongr + hfub

private lemma goursatSol_volterra_entry {N : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC1MatrixOn ℓ P) (hQ : IsC1MatrixOn ℓ Q)
    {K : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ} (hK : IsGoursatSol ℓ P Q K) (i j : Fin N) :
    ∀ q ∈ charDomain ℓ,
      let B : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ := fun ξ η ↦ K (ξ + η) (ξ - η)
      K (q.1 + q.2) (q.1 - q.2) i j =
        (1 / 2 : ℝ) • (∫ r in 0..q.1, (Q r i j - P r i j)) +
        (1 / 2 : ℝ) • (∫ r in 0..q.2, (Q r i j - P r i j)) +
        (2 : ℝ) • (∫ r in 0..q.2, ∫ τ in 0..r, (Q (r + τ) * B r τ - B r τ * P (r - τ)) i j) +
        (∫ r in q.2..q.1, ∫ τ in 0..q.2, (Q (r + τ) * B r τ - B r τ * P (r - τ)) i j) := by
  let f : ℝ × ℝ → ℂ := fun p ↦ K p.1 p.2 i j
  have hf_cd : ContDiffOn ℝ 2 f (omegaClosed ℓ) := (isC2MatrixOnSet_iff.mp hK.1) i j
  have hfrom_eq : fromChar = fun q : ℝ × ℝ ↦ (q.1 + q.2, q.1 - q.2) := by
    funext ⟨a, b⟩
    exact fromChar_apply a b
  have hfrom_cd : ContDiff ℝ 2 fromChar := by
    rw [hfrom_eq]
    exact (contDiff_fst.add contDiff_snd).prodMk (contDiff_fst.sub contDiff_snd)
  have hfrom_maps : MapsTo fromChar (charDomain ℓ) (omegaClosed ℓ) :=
    fun _ hq ↦ fromChar_mem_omegaClosed_iff.mpr hq
  let g : ℝ × ℝ → ℂ := fun q ↦ f (fromChar q)
  have hg_cd : ContDiffOn ℝ 2 g (charDomain ℓ) := hf_cd.comp hfrom_cd.contDiffOn hfrom_maps
  have huΩ := uniqueDiffOn_omegaClosed hℓ
  have huC := uniqueDiffOn_charDomain hℓ
  have h2 : (2 : ℕ∞ω) = 1 + 1 := by norm_num
  have hDf_cd : ContDiffOn ℝ 1 (fderivWithin ℝ f (omegaClosed ℓ)) (omegaClosed ℓ) :=
    ((contDiffOn_succ_iff_fderivWithin huΩ).mp (h2 ▸ hf_cd)).2.2
  have hDg_cd : ContDiffOn ℝ 1 (fderivWithin ℝ g (charDomain ℓ)) (charDomain ℓ) :=
    ((contDiffOn_succ_iff_fderivWithin huC).mp (h2 ▸ hg_cd)).2.2
  let fx : ℝ × ℝ → ℂ := fun p ↦ fderivWithin ℝ f (omegaClosed ℓ) p (1, 0)
  let fy : ℝ × ℝ → ℂ := fun p ↦ fderivWithin ℝ f (omegaClosed ℓ) p (0, 1)
  let gxi : ℝ × ℝ → ℂ := fun q ↦ fderivWithin ℝ g (charDomain ℓ) q (1, 0)
  let geta : ℝ × ℝ → ℂ := fun q ↦ fderivWithin ℝ g (charDomain ℓ) q (0, 1)
  have hgxi_cd : ContDiffOn ℝ 1 gxi (charDomain ℓ) := hDg_cd.clm_apply contDiffOn_const
  have hgeta_cd : ContDiffOn ℝ 1 geta (charDomain ℓ) := hDg_cd.clm_apply contDiffOn_const
  let fromL : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hfromL : ∀ q : ℝ × ℝ, HasFDerivAt fromChar fromL q := fun q ↦ by
    rw [hfrom_eq]
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.prodMk
      (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hDg_chain : ∀ q ∈ charDomain ℓ, ∀ v : ℝ × ℝ,
      fderivWithin ℝ g (charDomain ℓ) q v =
        fderivWithin ℝ f (omegaClosed ℓ) (fromChar q) (v.1 + v.2, v.1 - v.2) := by
    intro q hq v
    have hDf := (hf_cd.differentiableOn (by norm_num) (fromChar q)
      (hfrom_maps hq)).hasFDerivWithinAt
    have hcomp := hDf.comp q (hfromL q).hasFDerivWithinAt hfrom_maps
    have hg_eq : g = f ∘ fromChar := rfl
    rw [hg_eq, hcomp.fderivWithin (huC q hq)]
    rfl
  have hgxi_eq : ∀ q ∈ charDomain ℓ, gxi q = fx (fromChar q) + fy (fromChar q) := fun q hq ↦ by
    dsimp only [gxi, fx, fy]
    rw [hDg_chain q hq (1, 0)]
    have h11 : ((1 : ℝ) + 0, (1 : ℝ) - 0) = (1, 0) + (0, 1) := by ext <;> simp
    rw [h11, map_add]
  have hgeta_eq : ∀ q ∈ charDomain ℓ, geta q = fx (fromChar q) - fy (fromChar q) := fun q hq ↦ by
    dsimp only [geta, fx, fy]
    rw [hDg_chain q hq (0, 1)]
    have h11 : ((0 : ℝ) + 1, (0 : ℝ) - 1) = (1, 0) - (0, 1) := by ext <;> simp
    rw [h11, map_sub]
  let G : ℝ → ℝ → ℂ := fun r τ ↦
    (Q (r + τ) * K (r + τ) (r - τ) - K (r + τ) (r - τ) * P (r - τ)) i j
  have hG_cont : ContinuousOn (Function.uncurry G) (charDomain ℓ) := by
    have heq : Function.uncurry G = fun q : ℝ × ℝ ↦
        (∑ k : Fin N, Q (q.1 + q.2) i k * K (q.1 + q.2) (q.1 - q.2) k j) -
        (∑ k : Fin N, K (q.1 + q.2) (q.1 - q.2) i k * P (q.1 - q.2) k j) := by
      funext q
      dsimp only [Function.uncurry, G]
      simp only [Matrix.sub_apply, Matrix.mul_apply]
    have hQ_c : ∀ k : Fin N, ContinuousOn (fun q : ℝ × ℝ ↦ Q (q.1 + q.2) i k) (charDomain ℓ) :=
      fun k ↦ ((isC0MatrixOn_def ℓ Q).mp hQ.isC0MatrixOn i k).comp
        (continuous_fst.add continuous_snd).continuousOn fun q hq ↦ by
          have hq' := mem_charDomain_iff.mp hq
          exact ⟨by linarith [hq'.1, hq'.2.1], hq'.2.2⟩
    have hP_c : ∀ k : Fin N, ContinuousOn (fun q : ℝ × ℝ ↦ P (q.1 - q.2) k j) (charDomain ℓ) :=
      fun k ↦ ((isC0MatrixOn_def ℓ P).mp hP.isC0MatrixOn k j).comp
        (continuous_fst.sub continuous_snd).continuousOn fun q hq ↦ by
          have hq' := mem_charDomain_iff.mp hq
          exact ⟨by linarith [hq'.2.1], by linarith [hq'.1, hq'.2.2]⟩
    have hB_c : ∀ a b : Fin N,
        ContinuousOn (fun q : ℝ × ℝ ↦ K (q.1 + q.2) (q.1 - q.2) a b) (charDomain ℓ) := fun a b ↦
      (((isC2MatrixOnSet_iff.mp hK.1) a b).continuousOn.comp
        continuous_fromChar.continuousOn hfrom_maps).congr fun ⟨ξ, η⟩ _ ↦ by simp [fromChar_apply]
    rw [heq]
    exact (continuousOn_sum_fin _ fun k ↦ (hQ_c k).mul (hB_c k j)).sub
      (continuousOn_sum_fin _ fun k ↦ (hB_c i k).mul (hP_c k))
  have hgxi_base : ∀ r ∈ Icc 0 ℓ, gxi (r, 0) = ((1 / 2 : ℝ) • (Q r - P r)) i j := by
    have hIoo : ∀ r ∈ Ioo 0 ℓ, gxi (r, 0) = ((1 / 2 : ℝ) • (Q r - P r)) i j := fun r hr ↦ by
      have hrI := Ioo_subset_Icc_self hr
      have hmem : (r, 0) ∈ charDomain ℓ :=
        mem_charDomain_iff.mpr ⟨le_rfl, hrI.1, by simpa using hrI.2⟩
      have hDg := (hg_cd.differentiableOn (by norm_num) (r, 0) hmem).hasFDerivWithinAt
      have hmaps : MapsTo (fun t : ℝ ↦ (t, (0 : ℝ))) (Icc 0 ℓ) (charDomain ℓ) := fun t ht ↦
        mem_charDomain_iff.mpr ⟨le_rfl, ht.1, by simpa using ht.2⟩
      have hdx := hDg.comp_hasDerivWithinAt r
        (HasDerivAt.prodMk (hasDerivAt_id r) (hasDerivAt_const r 0)).hasDerivWithinAt hmaps
      have hdx' : HasDerivWithinAt (fun t ↦ K t t i j) (gxi (r, 0)) (Icc 0 ℓ) r :=
        hdx.congr (fun t _ ↦ by simp [g, f, fromChar_apply]) (by simp [g, f, fromChar_apply])
      exact (hdx'.hasDerivAt (Icc_mem_nhds hr.1 hr.2)).unique
        ((hK.2.2.2.1 r hr i j).hasDerivAt (Icc_mem_nhds hr.1 hr.2))
    have hc1 : ContinuousOn (fun r ↦ gxi (r, 0)) (Icc 0 ℓ) :=
      hgxi_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun r hr ↦ mem_charDomain_iff.mpr ⟨le_rfl, hr.1, by simpa using hr.2⟩
    have hc2 : ContinuousOn (fun r ↦ ((1 / 2 : ℝ) • (Q r - P r)) i j) (Icc 0 ℓ) := by
      have hc := (((isC1MatrixOn_def ℓ Q).mp hQ i j).sub
        ((isC1MatrixOn_def ℓ P).mp hP i j)).continuousOn.const_smul (1 / 2 : ℝ)
      exact hc.congr fun r _ ↦ by simp [Matrix.smul_apply, Matrix.sub_apply]
    exact EqOn.of_subset_closure hIoo hc1 hc2 Ioo_subset_Icc_self (by rw [closure_Ioo hℓ.ne])
  have hdiag : ∀ η ∈ Icc 0 (ℓ / 2), geta (η, η) = gxi (η, η) := by
    have hIoo : ∀ η ∈ Ioo 0 (ℓ / 2), geta (η, η) = gxi (η, η) := fun η hη ↦ by
      have hmem : (η, η) ∈ charDomain ℓ :=
        mem_charDomain_iff.mpr ⟨hη.1.le, le_rfl, by linarith [hη.2]⟩
      have h2η : 2 * η ∈ Ioo 0 ℓ := ⟨by linarith [hη.1], by linarith [hη.2]⟩
      have hDf := (hf_cd.differentiableOn (by norm_num) (2 * η, 0)
        (mem_omegaClosed_iff.mpr ⟨le_rfl, h2η.1.le, h2η.2.le⟩)).hasFDerivWithinAt
      have hmaps : MapsTo (fun y : ℝ ↦ (2 * η, y)) (Icc 0 (2 * η)) (omegaClosed ℓ) :=
        fun y hy ↦ mem_omegaClosed_iff.mpr ⟨hy.1, hy.2, h2η.2.le⟩
      have hdy := hDf.comp_hasDerivWithinAt 0
        (HasDerivAt.prodMk (hasDerivAt_const 0 (2 * η)) (hasDerivAt_id 0)).hasDerivWithinAt hmaps
      have hdy' : HasDerivWithinAt (fun y ↦ K (2 * η) y i j) (fy (2 * η, 0)) (Icc 0 (2 * η)) 0 :=
        hdy.congr (fun _ _ ↦ rfl) rfl
      have hfy0 : fy (2 * η, 0) = 0 :=
        (hdy'.derivWithin (uniqueDiffOn_Icc h2η.1 0 ⟨le_rfl, h2η.1.le⟩)).symm.trans
          ((hK.2.2.1 (2 * η) h2η i j).derivWithin (uniqueDiffOn_Icc h2η.1 0 ⟨le_rfl, h2η.1.le⟩))
      rw [hgeta_eq _ hmem, hgxi_eq _ hmem]
      have hfr : fromChar (η, η) = (2 * η, 0) := by ext <;> simp [fromChar_apply]; ring
      rw [hfr, hfy0, sub_zero, add_zero]
    have hc1 : ContinuousOn (fun η ↦ geta (η, η)) (Icc 0 (ℓ / 2)) :=
      hgeta_cd.continuousOn.comp (continuous_id.prodMk continuous_id).continuousOn
        fun η hη ↦ mem_charDomain_iff.mpr ⟨hη.1, le_rfl, by linarith [hη.2]⟩
    have hc2 : ContinuousOn (fun η ↦ gxi (η, η)) (Icc 0 (ℓ / 2)) :=
      hgxi_cd.continuousOn.comp (continuous_id.prodMk continuous_id).continuousOn
        fun η hη ↦ mem_charDomain_iff.mpr ⟨hη.1, le_rfl, by linarith [hη.2]⟩
    exact EqOn.of_subset_closure hIoo hc1 hc2 Ioo_subset_Icc_self
      (by rw [closure_Ioo (half_pos hℓ).ne])
  have hmixed_open : ∀ q ∈ charDomainOpen ℓ,
      fderivWithin ℝ geta (charDomain ℓ) q (1, 0) = G q.1 q.2 ∧
      fderivWithin ℝ gxi (charDomain ℓ) q (0, 1) = G q.1 q.2 := by
    intro q hq
    have hp : fromChar q ∈ omegaOpen ℓ := fromChar_mem_omegaOpen_iff.mpr hq
    have hnhΩ : omegaClosed ℓ ∈ 𝓝 (fromChar q) :=
      mem_of_superset ((isOpen_omegaOpen ℓ).mem_nhds hp) (omegaOpen_subset_omegaClosed ℓ)
    have hf_at : ContDiffAt ℝ 2 f (fromChar q) := hf_cd.contDiffAt hnhΩ
    let D2f := fderiv ℝ (fderiv ℝ f) (fromChar q)
    have hsymm := (hf_at.isSymmSndFDerivAt (by simp)).eq
    have hD2 : D2f (1, 1) (1, -1) = G q.1 q.2 := by
      have h1 : (1, 1) = ((1, 0) : ℝ × ℝ) + (0, 1) := by ext <;> simp
      have h2' : (1, -1) = ((1, 0) : ℝ × ℝ) - (0, 1) := by ext <;> simp
      rw [h1, h2', map_add]
      change D2f (1, 0) ((1, 0) - (0, 1)) + D2f (0, 1) ((1, 0) - (0, 1)) = G q.1 q.2
      rw [map_sub, map_sub, hsymm (1, 0) (0, 1)]
      have hcalc : (D2f (1, 0) (1, 0) - D2f (0, 1) (1, 0)) +
            (D2f (0, 1) (1, 0) - D2f (0, 1) (0, 1)) =
          D2f (1, 0) (1, 0) - D2f (0, 1) (0, 1) := by ring
      rw [hcalc, ← deriv_deriv_fst_at hf_at, ← deriv_deriv_snd_at hf_at]
      dsimp only [f]
      simpa only [hfrom_eq] using hK.2.1 (fromChar q) hp i j
    have hD2' : D2f (1, -1) (1, 1) = G q.1 q.2 :=
      (hsymm (1, -1) (1, 1)).trans hD2
    have hder_eval : ∀ (v : ℝ × ℝ) (hfun : ℝ × ℝ → ℂ),
        (∀ q' ∈ charDomainOpen ℓ, hfun q' = fderiv ℝ f (fromChar q') v) →
        HasFDerivWithinAt hfun
          (((ContinuousLinearMap.apply ℝ ℂ v).comp D2f).comp fromL) (charDomain ℓ) q := by
      intro v hfun hfeq
      have hF : HasFDerivAt (fun q' ↦ fderiv ℝ f (fromChar q') v)
          (((ContinuousLinearMap.apply ℝ ℂ v).comp D2f).comp fromL) q := by
        simpa [Function.comp_def] using
          (((ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp (fromChar q)
            ((hf_at.fderiv_right le_rfl).differentiableAt one_ne_zero).hasFDerivAt).comp q
            (hfromL q))
      have hev : hfun =ᶠ[𝓝 q] (fun q' ↦ fderiv ℝ f (fromChar q') v) := by
        filter_upwards [(isOpen_charDomainOpen ℓ).mem_nhds hq] with q' hq'
        exact hfeq q' hq'
      exact (hF.congr_of_eventuallyEq hev).hasFDerivWithinAt
    have hev_eta : ∀ q' ∈ charDomainOpen ℓ, geta q' = fderiv ℝ f (fromChar q') (1, -1) := by
      intro q' hq'
      have hnh' : omegaClosed ℓ ∈ 𝓝 (fromChar q') := mem_of_superset
        ((isOpen_omegaOpen ℓ).mem_nhds (fromChar_mem_omegaOpen_iff.mpr hq'))
        (omegaOpen_subset_omegaClosed ℓ)
      have hfeq : fderivWithin ℝ f (omegaClosed ℓ) (fromChar q') = fderiv ℝ f (fromChar q') :=
        fderivWithin_of_mem_nhds hnh'
      rw [hgeta_eq q' (charDomainOpen_subset_charDomain ℓ hq')]
      dsimp only [fx, fy]
      rw [hfeq, show ((1, -1) : ℝ × ℝ) = (1, 0) - (0, 1) by ext <;> simp, map_sub]
    have hev_xi : ∀ q' ∈ charDomainOpen ℓ, gxi q' = fderiv ℝ f (fromChar q') (1, 1) := by
      intro q' hq'
      have hnh' : omegaClosed ℓ ∈ 𝓝 (fromChar q') := mem_of_superset
        ((isOpen_omegaOpen ℓ).mem_nhds (fromChar_mem_omegaOpen_iff.mpr hq'))
        (omegaOpen_subset_omegaClosed ℓ)
      have hfeq : fderivWithin ℝ f (omegaClosed ℓ) (fromChar q') = fderiv ℝ f (fromChar q') :=
        fderivWithin_of_mem_nhds hnh'
      rw [hgxi_eq q' (charDomainOpen_subset_charDomain ℓ hq')]
      dsimp only [fx, fy]
      rw [hfeq, show ((1, 1) : ℝ × ℝ) = (1, 0) + (0, 1) by ext <;> simp, map_add]
    have hD_eta := (hder_eval (1, -1) geta hev_eta).fderivWithin
      (huC q (charDomainOpen_subset_charDomain ℓ hq))
    have hD_xi := (hder_eval (1, 1) gxi hev_xi).fderivWithin
      (huC q (charDomainOpen_subset_charDomain ℓ hq))
    refine ⟨?_, ?_⟩
    · rw [hD_eta]
      simpa [fromL] using hD2
    · rw [hD_xi]
      simpa [fromL] using hD2'
  have hDgeta_all :
      ∀ q ∈ charDomain ℓ, fderivWithin ℝ geta (charDomain ℓ) q (1, 0) = G q.1 q.2 :=
    EqOn.of_subset_closure (fun q hq ↦ (hmixed_open q hq).1)
      ((hgeta_cd.continuousOn_fderivWithin huC le_rfl).clm_apply continuousOn_const)
      hG_cont (charDomainOpen_subset_charDomain ℓ) (closure_charDomainOpen hℓ ▸ subset_rfl)
  have hDgxi_all :
      ∀ q ∈ charDomain ℓ, fderivWithin ℝ gxi (charDomain ℓ) q (0, 1) = G q.1 q.2 :=
    EqOn.of_subset_closure (fun q hq ↦ (hmixed_open q hq).2)
      ((hgxi_cd.continuousOn_fderivWithin huC le_rfl).clm_apply continuousOn_const)
      hG_cont (charDomainOpen_subset_charDomain ℓ) (closure_charDomainOpen hℓ ▸ subset_rfl)
  have hb_cont : ContinuousOn (fun r ↦ Q r i j - P r i j) (Icc 0 ℓ) :=
    (((isC1MatrixOn_def ℓ Q).mp hQ i j).sub
      ((isC1MatrixOn_def ℓ P).mp hP i j)).continuousOn
  have hgxi_base' : ∀ r ∈ Icc 0 ℓ, gxi (r, 0) = (1 / 2 : ℝ) • (Q r i j - P r i j) := fun r hr ↦ by
    simpa only [Matrix.smul_apply, Matrix.sub_apply] using hgxi_base r hr
  have hg0 : g (0, 0) = 0 := by simp [g, f, fromChar_apply, hK.2.2.2.2]
  have hmain := goursatSol_char_integrate hℓ hg_cd hgxi_cd hgeta_cd (fun _ ↦ rfl) (fun _ ↦ rfl)
    hG_cont hb_cont hg0 hgxi_base' hdiag hDgeta_all hDgxi_all
  intro q hq B
  have hmain' := hmain q hq
  dsimp only [g, f, G] at hmain'
  rwa [hfrom_eq] at hmain'

section Lemma1Unique
open scoped Matrix.Norms.Operator

private lemma lemma1_asol_unique {N : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC1MatrixOn ℓ P) (hQ : IsC1MatrixOn ℓ Q)
    (K : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ) (hK : IsGoursatSol ℓ P Q K) :
    ∀ p ∈ omegaClosed ℓ, K p.1 p.2 = goursatKernel ℓ P Q p.1 p.2 := by
  have hK_cont : ContinuousOn (Function.uncurry K) (omegaClosed ℓ) :=
    (isC2MatrixOnSet_iff_contDiffOn.mp hK.1).continuousOn
  have hB_cont : ContinuousOn (fun q : ℝ × ℝ ↦ K (q.1 + q.2) (q.1 - q.2)) (charDomain ℓ) :=
    (hK_cont.comp continuous_fromChar.continuousOn fun _ hq ↦
      fromChar_mem_omegaClosed_iff.mpr hq).congr fun ⟨ξ, η⟩ _ ↦ by simp [fromChar_apply]
  have hP₀ : ContinuousOn P (Icc 0 ℓ) := isC0MatrixOn_iff_continuousOn.mp hP.isC0MatrixOn
  have hQ₀ : ContinuousOn Q (Icc 0 ℓ) := isC0MatrixOn_iff_continuousOn.mp hQ.isC0MatrixOn
  refine goursatKernel_unique_volterra hℓ.le hP.isC0MatrixOn hQ.isC0MatrixOn hK_cont
    fun q hq ↦ ?_
  have hq' := mem_charDomain_iff.mp hq
  let B : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ := fun ξ η ↦ K (ξ + η) (ξ - η)
  have hF_c : ContinuousOn (fun p : ℝ × ℝ ↦ Q (p.1 + p.2) * B p.1 p.2 - B p.1 p.2 * P (p.1 - p.2))
      (charDomain ℓ) := by
    have hQ1 : ContinuousOn (fun p : ℝ × ℝ ↦ Q (p.1 + p.2)) (charDomain ℓ) :=
      hQ₀.comp (continuous_fst.add continuous_snd).continuousOn fun p hp ↦ by
        have hp' := mem_charDomain_iff.mp hp
        exact ⟨by linarith [hp'.1, hp'.2.1], hp'.2.2⟩
    have hP1 : ContinuousOn (fun p : ℝ × ℝ ↦ P (p.1 - p.2)) (charDomain ℓ) :=
      hP₀.comp (continuous_fst.sub continuous_snd).continuousOn fun p hp ↦ by
        have hp' := mem_charDomain_iff.mp hp
        exact ⟨by linarith [hp'.2.1], by linarith [hp'.1, hp'.2.2]⟩
    exact (hQ1.mul hB_cont).sub (hB_cont.mul hP1)
  let Fext : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ := fun r τ ↦
    let p := retractChar ℓ (r, τ)
    Q (p.1 + p.2) * B p.1 p.2 - B p.1 p.2 * P (p.1 - p.2)
  have hFext : Continuous (Function.uncurry Fext) :=
    hF_c.comp_continuous (continuous_retractChar ℓ) (retractChar_mem hℓ.le)
  have hc1_ext : Continuous (fun r ↦ ∫ τ in 0..r, Fext r τ) :=
    continuous_matrix_parametric_intervalIntegral (G := Fext) hFext continuous_const continuous_id
  have hc2_ext : Continuous (fun r ↦ ∫ τ in 0..q.2, Fext r τ) :=
    continuous_matrix_parametric_intervalIntegral (G := Fext) hFext
      continuous_const continuous_const
  have hFext_in : ∀ r : ℝ, Continuous (fun τ ↦ Fext r τ) := fun r ↦
    hFext.comp (continuous_const.prodMk continuous_id)
  have hQP_int : ∀ z ∈ Icc 0 ℓ, ∀ i j : Fin N,
      (∫ r in 0..z, (Q r - P r)) i j = ∫ r in 0..z, (Q r i j - P r i j) := fun z hz i j ↦
    intervalIntegral_matrix_apply
      ((hQ₀.sub hP₀).mono (uIcc_of_le hz.1 ▸ Icc_subset_Icc_right hz.2)) i j
  have hq1 : q.1 ∈ Icc 0 ℓ := ⟨hq'.1.trans hq'.2.1, by linarith [hq'.1, hq'.2.2]⟩
  have hq2 : q.2 ∈ Icc 0 ℓ := ⟨hq'.1, hq'.2.1.trans (by linarith [hq'.1, hq'.2.2])⟩
  have hJ1_eq : ∫ r in 0..q.2, ∫ τ in 0..r, (Q (r + τ) * B r τ - B r τ * P (r - τ)) =
      ∫ r in 0..q.2, ∫ τ in 0..r, Fext r τ := by
    refine intervalIntegral.integral_congr fun r hr ↦ intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hq'.1] at hr; rw [uIcc_of_le hr.1] at hτ
    have hm : (r, τ) ∈ charDomain ℓ :=
      mem_charDomain_iff.mpr ⟨hτ.1, hτ.2, by linarith [hτ.2, hr.2, hq'.2.1, hq'.2.2]⟩
    simp [Fext, retractChar_of_mem hm]
  have hJ2_eq : ∫ r in q.2..q.1, ∫ τ in 0..q.2, (Q (r + τ) * B r τ - B r τ * P (r - τ)) =
      ∫ r in q.2..q.1, ∫ τ in 0..q.2, Fext r τ := by
    refine intervalIntegral.integral_congr fun r hr ↦ intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hq'.2.1] at hr; rw [uIcc_of_le hq'.1] at hτ
    have hm : (r, τ) ∈ charDomain ℓ :=
      mem_charDomain_iff.mpr ⟨hτ.1, hτ.2.trans hr.1, by linarith [hr.2, hτ.2, hq'.2.2]⟩
    simp [Fext, retractChar_of_mem hm]
  ext i j
  have hent := goursatSol_volterra_entry hℓ hP hQ hK i j q hq
  dsimp only at hent ⊢
  have hJ1 : (∫ r in 0..q.2, ∫ τ in 0..r, (Q (r + τ) * B r τ - B r τ * P (r - τ))) i j =
      ∫ r in 0..q.2, ∫ τ in 0..r, (Q (r + τ) * B r τ - B r τ * P (r - τ)) i j := by
    rw [hJ1_eq, intervalIntegral_matrix_apply hc1_ext.continuousOn i j]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hq'.1] at hr
    rw [intervalIntegral_matrix_apply (hFext_in r).continuousOn i j]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hr.1] at hτ
    have hm : (r, τ) ∈ charDomain ℓ :=
      mem_charDomain_iff.mpr ⟨hτ.1, hτ.2, by linarith [hτ.2, hr.2, hq'.2.1, hq'.2.2]⟩
    simp [Fext, retractChar_of_mem hm]
  have hJ2 : (∫ r in q.2..q.1, ∫ τ in 0..q.2, (Q (r + τ) * B r τ - B r τ * P (r - τ))) i j =
      ∫ r in q.2..q.1, ∫ τ in 0..q.2, (Q (r + τ) * B r τ - B r τ * P (r - τ)) i j := by
    rw [hJ2_eq, intervalIntegral_matrix_apply hc2_ext.continuousOn i j]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hq'.2.1] at hr
    rw [intervalIntegral_matrix_apply (hFext_in r).continuousOn i j]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hq'.1] at hτ
    have hm : (r, τ) ∈ charDomain ℓ :=
      mem_charDomain_iff.mpr ⟨hτ.1, hτ.2.trans hr.1, by linarith [hr.2, hτ.2, hq'.2.2]⟩
    simp [Fext, retractChar_of_mem hm]
  simp only [Matrix.add_apply, Matrix.smul_apply]
  rw [hQP_int q.1 hq1 i j, hQP_int q.2 hq2 i j, hJ1, hJ2]
  exact hent

end Lemma1Unique

/-- **Lemma 1** (`\label{Asol}`, `(2.1)`): for `P, Q ∈ C¹([0, ℓ])^{N × N}`, `goursatKernel ℓ P Q`
satisfies `IsGoursatSol ℓ P Q`, and any `K` satisfying `IsGoursatSol ℓ P Q K` equals
`goursatKernel ℓ P Q` on `omegaClosed ℓ`. -/
theorem lemma1_asol {N : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC1MatrixOn ℓ P) (hQ : IsC1MatrixOn ℓ Q) :
    IsGoursatSol ℓ P Q (goursatKernel ℓ P Q) ∧
    ∀ K : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ, IsGoursatSol ℓ P Q K →
      ∀ p ∈ omegaClosed ℓ, K p.1 p.2 = goursatKernel ℓ P Q p.1 p.2 :=
  ⟨⟨goursatKernel_isC2 hℓ hP hQ, goursatKernel_pde_entrywise hℓ hP hQ,
    fun x hx ↦ goursatKernel_boundary_y_zero_entrywise hP.isC0MatrixOn hQ.isC0MatrixOn x
      (Ioo_subset_Icc_self hx),
    fun x hx ↦ goursatKernel_diag_hasDerivWithinAt_entrywise hℓ.le hP.isC0MatrixOn hQ.isC0MatrixOn
      x (Ioo_subset_Icc_self hx),
    goursatKernel_zero_zero hℓ.le hP.isC0MatrixOn hQ.isC0MatrixOn⟩,
    lemma1_asol_unique hℓ hP hQ⟩

end GoursatSystem

end Papers.arxiv_2407_12205
