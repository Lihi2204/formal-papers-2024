module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maisha Islam Sejunti, Dane Taylor, Naoki
   Masuda, "A Parrondo paradox in susceptible-infectious-susceptible dynamics over periodic
   temporal networks", arXiv:2406.16787 (v3), https://arxiv.org/abs/2406.16787, DOI:
   https://doi.org/10.1016/j.mbs.2024.109336. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16787.EigenvaluePerturbation

import PaperLib.LinearAlgebra.Matrix.Metzler
import PaperLib.LinearAlgebra.Matrix.PerronSensitivity
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive

/-!
# Perturbation Theory for the Largest Floquet Exponent

Taylor expansions of the periodic switching monodromy matrix $\mathcal{T}(\beta)$, right-sided
($\beta \to 0^+$) first-order asymptotics of the Perron multiplier
$\lambda_{\max}(\mathcal{T}(\beta))$ and largest Floquet exponent $\lambda_{\mathrm{F}}(\beta)$,
epidemic-threshold corollary $\beta_{\mathrm{F}}^* \approx \mu /
\lambda_{\max}(\overline{\mathbf{A}})$, and counterexamples refuting the two-sided
$|\beta| \ll 1$ claims in `manuscript_final.tex` (`arXiv:2406.16787v3`).

## Main declarations

* `monodromySwitch_zero`, `hasDerivAt_monodromySwitch_zero_apply`,
  `monodromySwitch_firstOrder_apply`, `monodromySwitch_firstOrder`: unperturbed identity and
  first-order Taylor expansion of $\mathcal{T}(\beta)$ around $\beta = 0$.
* `perronRoot_monodromySwitch_zero`, `hasDerivWithinAt_perronRoot_monodromySwitch_zero`,
  `perronRoot_monodromySwitch_firstOrder`, `largestFloquetExponent_zero`,
  `hasDerivWithinAt_largestFloquetExponent_zero`, `largestFloquetExponent_firstOrder`:
  repaired right-sided ($\beta \to 0^+$) first-order expansions of $\lambda_{\max}(\mathcal{T})$
  and $\lambda_{\mathrm{F}}$ via `dslope` desingularization and smooth simple-eigenvalue
  branches.
* `not_isSimpleEigenvalue_monodromySwitch_zero`, `twoSided_floquetPerturbation_counterexample`:
  counterexamples to the two-sided $|\beta| \ll 1$ claims and to applying simple-eigenvalue
  perturbation at $\mathcal{T}(0) = e^{-\mu T} \mathbf{I}$.
* `firstOrderFloquetThreshold_eq_staticThreshold`,
  `staticThreshold_timeAvgAdj_gt_of_perronRoot_lt`,
  `exists_isParrondoParadox_of_perronRoot_timeAvgAdj_lt`: first-order threshold approximation
  and small-$\mu$ Parrondo paradox criterion.

## Source correspondence

* `manuscript_final.tex`, Section `\label{sec:perturbation}`:
  * `\label{eq:description4.1}` (Eqs. `\label{eq:description4.3}`):
    `monodromySwitch_zero`, `hasDerivAt_monodromySwitch_zero_apply`,
    `monodromySwitch_firstOrder_apply`, `monodromySwitch_firstOrder`.
  * `\label{eq:description4.7}` (Eqs. `\label{eq:description4.10}`):
    `perronRoot_monodromySwitch_zero`, `hasDerivWithinAt_perronRoot_monodromySwitch_zero`,
    `perronRoot_monodromySwitch_firstOrder`.
  * `\label{eq:lambda_F-expand}` (Eqs. `\label{eq:lambda_F(0)}`):
    `largestFloquetExponent_zero`, `hasDerivWithinAt_largestFloquetExponent_zero`,
    `largestFloquetExponent_firstOrder`.
  * `\label{eq:lambda_F-corollary}` and random-ensemble criterion:
    `firstOrderFloquetThreshold_eq_staticThreshold`,
    `staticThreshold_timeAvgAdj_gt_of_perronRoot_lt`,
    `exists_isParrondoParadox_of_perronRoot_timeAvgAdj_lt`.

## Formalization notes

In `manuscript_final.tex` (`arXiv:2406.16787v3`), Section `\label{sec:perturbation}`, the
first-order expansions of $\lambda_{\max}(\mathcal{T}(\beta))$ and $\lambda_{\mathrm{F}}(\beta)$
are stated for two-sided $|\beta| \ll 1$ and deduced by applying simple-eigenvalue perturbation at
$\mathcal{T}(0) = e^{-\mu T} \mathbf{I}$. When $N \ge 2$, $\mathcal{T}(0)$ has eigenvalue
$e^{-\mu T}$ of multiplicity $N \ge 2$, and $\beta \mapsto \lambda_{\max}(\mathcal{T}(\beta))$
and $\beta \mapsto \lambda_{\mathrm{F}}(\beta)$ fail the stated first-order asymptotics for
$\beta < 0$ even for strictly positive symmetric irreducible $\overline{\mathbf{A}}$. Both
statements hold cleanly as right-sided ($\beta \to 0^+$) asymptotics when each stage matrix is
entrywise nonnegative and $\overline{\mathbf{A}}$ is irreducible.
-/

public section

open Filter
open scoped Matrix Topology

namespace Papers.arxiv_2406_16787

/-! ### 1. Private monodromy and spectral helpers -/

section PrivateHelpers

section MonodromyHelpers

private lemma analyticAt_listProd {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {α : Type*}
    (l : List α) (f : α → ℝ → A) (x : ℝ) (hf : ∀ a ∈ l, AnalyticAt ℝ (f a) x) :
    AnalyticAt ℝ (fun β ↦ (l.map fun a ↦ f a β).prod) x := by
  induction l with
  | nil => simpa using analyticAt_const
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (hf a (by simp)).mul (ih fun b hb ↦ hf b (by simp [hb]))

private lemma hasDerivAt_listProd_eq_one {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {α : Type*} (l : List α) (f : α → ℝ → A) (f' : α → A)
    (hf0 : ∀ a ∈ l, f a 0 = 1) (hf' : ∀ a ∈ l, HasDerivAt (f a) (f' a) 0) :
    HasDerivAt (fun β ↦ (l.map fun a ↦ f a β).prod) (l.map f').sum 0 := by
  induction l with
  | nil => simpa using hasDerivAt_const (0 : ℝ) (1 : A)
  | cons a l ih =>
    have h1 : f a 0 = 1 := hf0 a (by simp)
    have h2 : (l.map fun b ↦ f b 0).prod = 1 := List.prod_eq_one fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩; exact hf0 b (List.mem_cons_of_mem a hb)
    simpa [List.map_cons, List.prod_cons, List.sum_cons, h1, h2, Pi.mul_def] using
      (hf' a (by simp)).mul (ih (fun b hb ↦ hf0 b (by simp [hb]))
        (fun b hb ↦ hf' b (by simp [hb])))

private lemma isEntrywiseNonneg_listProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : List (Matrix ι ι ℝ)) (hl : ∀ M ∈ l, M.IsEntrywiseNonneg) :
    l.prod.IsEntrywiseNonneg := by
  induction l with
  | nil => simpa using Matrix.isEntrywiseNonneg_one
  | cons M l ih =>
    rw [List.prod_cons]; exact (hl M (by simp)).mul (ih fun N hN ↦ hl N (by simp [hN]))

private noncomputable def monodromyUnit {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (A : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ) (beta : ℝ) : ((ι → ℝ) →L[ℝ] (ι → ℝ)) :=
  ((List.ofFn fun l : Fin k ↦ NormedSpace.exp ((beta * tau l) • endCLM (A l))).reverse).prod

private lemma monodromyUnit_eq_map {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (A : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ) (beta : ℝ) :
    monodromyUnit A tau beta = ((List.finRange k).reverse.map fun l ↦
      NormedSpace.exp ((beta * tau l) • endCLM (A l))).prod := by
  rw [monodromyUnit, List.ofFn_eq_map, ← List.map_reverse]

private lemma endCLM_monodromyProd {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (A : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ) (beta : ℝ) :
    endCLM (((List.ofFn fun l : Fin k ↦ NormedSpace.exp ((beta * tau l) • A l)).reverse).prod) =
      monodromyUnit A tau beta := by
  rw [monodromyUnit_eq_map, List.ofFn_eq_map, ← List.map_reverse,
    map_list_prod (endCLM (ι := ι)), List.map_map]
  congr 1; refine List.map_congr_left fun l _ ↦ ?_
  simp only [Function.comp_def, endCLM_map_exp, map_smul]

private lemma monodromyUnit_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (A : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ) : monodromyUnit A tau 0 = 1 := by
  rw [monodromyUnit_eq_map]
  refine List.prod_eq_one fun x hx ↦ ?_
  rcases List.mem_map.mp hx with ⟨l, _, rfl⟩; simp

private lemma analyticAt_monodromyUnit {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (A : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ) (x : ℝ) :
    AnalyticAt ℝ (monodromyUnit A tau) x := by
  rw [show monodromyUnit A tau = fun β ↦ ((List.finRange k).reverse.map fun l ↦
      NormedSpace.exp ((β * tau l) • endCLM (A l))).prod from funext (monodromyUnit_eq_map A tau)]
  refine analyticAt_listProd _ _ x fun l _ ↦ ?_
  exact (NormedSpace.exp_analytic (𝕂 := ℝ) ((x * tau l) • endCLM (A l))).comp
    (f := fun β : ℝ ↦ (β * tau l) • endCLM (A l))
    ((analyticAt_id.mul analyticAt_const).smul analyticAt_const)

private lemma hasDerivAt_monodromyUnit_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (A : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ) :
    HasDerivAt (monodromyUnit A tau) (endCLM (∑ l : Fin k, tau l • A l)) 0 := by
  have heq : monodromyUnit A tau = fun β ↦ ((List.finRange k).reverse.map fun l ↦
      NormedSpace.exp ((β * tau l) • endCLM (A l))).prod := funext (monodromyUnit_eq_map A tau)
  have hsum : ((List.finRange k).reverse.map fun l ↦ tau l • endCLM (A l)).sum =
      endCLM (∑ l : Fin k, tau l • A l) := by
    rw [List.map_reverse, List.sum_reverse, ← List.ofFn_eq_map, List.sum_ofFn, map_sum]
    simp only [map_smul]
  rw [heq, ← hsum]
  refine hasDerivAt_listProd_eq_one _ _ (fun l ↦ tau l • endCLM (A l))
    (fun l _ ↦ by simp) (fun l _ ↦ ?_)
  rw [show (fun β : ℝ ↦ NormedSpace.exp ((β * tau l) • endCLM (A l))) =
      fun β ↦ NormedSpace.exp (β • (tau l • endCLM (A l))) from funext fun β ↦ by rw [smul_smul]]
  simpa using hasDerivAt_exp_smul_const (tau l • endCLM (A l)) (0 : ℝ)

end MonodromyHelpers

section SpectralHelpers

private lemma isIrreducible_smul_of_pos {ι : Type*} {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    {c : ℝ} (hc : 0 < c) : (c • A).IsIrreducible := by
  refine ⟨fun i j ↦ mul_nonneg hc.le (hA.nonneg i j), fun i j ↦ ?_⟩
  obtain ⟨p, hp⟩ := hA.connected i j
  have hmap : ∀ {a b : ι} (q : @Quiver.Path ι (Matrix.toQuiver A) a b),
      ∃ q' : @Quiver.Path ι (Matrix.toQuiver (c • A)) a b,
        @Quiver.Path.length ι (Matrix.toQuiver (c • A)) a b q' =
          @Quiver.Path.length ι (Matrix.toQuiver A) a b q := by
    intro a b q; induction q with
    | nil => exact ⟨@Quiver.Path.nil ι (Matrix.toQuiver (c • A)) a, rfl⟩
    | @cons b d q e ih =>
      obtain ⟨q', hq'⟩ := ih
      exact ⟨@Quiver.Path.cons ι (Matrix.toQuiver (c • A)) a b d q'
        (PLift.up (mul_pos hc e.down)), by
          change @Quiver.Path.length ι (Matrix.toQuiver (c • A)) a b q' + 1 =
            @Quiver.Path.length ι (Matrix.toQuiver A) a b q + 1; rw [hq']⟩
  obtain ⟨p', hp'⟩ := hmap p; exact ⟨p', by rw [hp']; exact hp⟩

private lemma perronRoot_smul_of_isIrreducible {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) {c : ℝ} (hc : 0 < c) :
    Matrix.perronRoot (c • A) = c * Matrix.perronRoot A := by
  refine Matrix.perronRoot_eq_of_isIrreducible_mulVec (isIrreducible_smul_of_pos hA hc)
    (mul_nonneg hc.le (Matrix.perronRoot_nonneg A)) (Matrix.perronVec_pos hA) ?_
  rw [Matrix.smul_mulVec, Matrix.mulVec_perronVec hA, smul_smul]

private lemma spectralBound_smul_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) {c : ℝ} (hc : 0 < c) :
    Matrix.spectralBound (c • M) = c * Matrix.spectralBound M := by
  have hmap : (c • M).map Complex.ofReal = (c : ℂ) • M.map Complex.ofReal := by ext i j; simp
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hspec : spectrum ℂ ((c • M).map Complex.ofReal) =
      (fun z : ℂ ↦ (c : ℂ) * z) '' spectrum ℂ (M.map Complex.ofReal) := by
    ext μ; simp only [Set.mem_image, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]; constructor
    · rintro ⟨v, hv0, hv⟩; refine ⟨μ / (c : ℂ), ⟨v, hv0, ?_⟩, mul_div_cancel₀ μ hc0⟩
      rw [hmap, Matrix.smul_mulVec] at hv
      rw [← one_smul ℂ (M.map Complex.ofReal *ᵥ v), ← inv_mul_cancel₀ hc0, mul_smul, hv,
        smul_smul, div_eq_inv_mul]
    · rintro ⟨z, ⟨v, hv0, hv⟩, rfl⟩
      exact ⟨v, hv0, by rw [hmap, Matrix.smul_mulVec, hv, smul_smul]⟩
  obtain ⟨z, hz, hre⟩ := Matrix.exists_mem_spectrum_re_eq_spectralBound M
  obtain ⟨w, hw, hwre⟩ := Matrix.exists_mem_spectrum_re_eq_spectralBound (c • M)
  obtain ⟨z', hz', rfl⟩ := hspec ▸ hw
  have hmem : (c : ℂ) * z ∈ spectrum ℂ ((c • M).map Complex.ofReal) := hspec ▸ ⟨z, hz, rfl⟩
  refine le_antisymm ?_ ?_
  · rw [← hwre]
    simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using
      mul_le_mul_of_nonneg_left (Matrix.re_le_spectralBound hz') hc.le
  · simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hre] using
      Matrix.re_le_spectralBound hmem

private lemma perronRoot_of_charpoly_eq_prod_linear {M : Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (hchar : M.charpoly = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b))
    (ha : 0 ≤ a) (hab : a ≤ b) : Matrix.perronRoot M = b := by
  have hmap : (M.map Complex.ofReal).charpoly =
      (Polynomial.X - Polynomial.C (a : ℂ)) * (Polynomial.X - Polynomial.C (b : ℂ)) := by
    rw [Matrix.charpoly_map_ofReal, hchar]
    simp [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hb_mem : (b : ℂ) ∈ spectrum ℂ (M.map Complex.ofReal) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hmap]; simp [Polynomial.IsRoot]
  have hb0 : 0 ≤ b := ha.trans hab
  have hrad : spectralRadius ℂ (M.map Complex.ofReal) = ENNReal.ofReal b := by
    rw [spectralRadius_eq_of_unital]; refine le_antisymm (iSup₂_le fun z hz ↦ ?_) ?_
    · rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff hb0, coe_nnNorm]
      have hz' : z = (a : ℂ) ∨ z = (b : ℂ) := by
        simpa [Matrix.mem_spectrum_iff_isRoot_charpoly, hmap, Polynomial.IsRoot,
          sub_eq_zero] using hz
      rcases hz' with rfl | rfl
      · simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha] using hab
      · simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb0]
    · simpa [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hb0] using
        le_iSup₂ (f := fun (z : ℂ) (_ : z ∈ spectrum ℂ (M.map Complex.ofReal)) ↦ (‖z‖₊ : ENNReal))
          (b : ℂ) hb_mem
  rw [Matrix.perronRoot_def, hrad, ENNReal.toReal_ofReal hb0]

private lemma not_isBigO_of_nonpos_eq {f g : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (heq : ∀ β ≤ (0 : ℝ), f β = g β)
    (hg : (fun β : ℝ ↦ g β - c * β) =O[𝓝 (0 : ℝ)] (fun β ↦ β ^ 2)) :
    ¬ f =O[𝓝 (0 : ℝ)] (fun β ↦ β ^ 2) := by
  intro hbig
  have hlin : (fun β : ℝ ↦ c * β) =O[𝓝[≤] (0 : ℝ)] (fun β ↦ β ^ 2) := by
    have hev : f =ᶠ[𝓝[≤] (0 : ℝ)] g := by
      filter_upwards [self_mem_nhdsWithin] with β hβ; exact heq β hβ
    have hle := nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Iic (0 : ℝ))
    exact (((hbig.mono hle).congr' hev EventuallyEq.rfl).sub (hg.mono hle)).congr'
      (Eventually.of_forall fun β ↦ by ring) EventuallyEq.rfl
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hlin
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hC)
  let ε : ℝ := min (r / 2) (|c| / (2 * (|C| + 1)))
  have hε : 0 < ε := lt_min (half_pos hr) (div_pos (abs_pos.mpr hc) (by positivity))
  have hb := hball (by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hε]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)) (neg_nonpos.mpr hε.le)
  simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hε, neg_sq,
    abs_of_nonneg (sq_nonneg ε)] at hb
  have hpos : 0 < |C| + 1 := by positivity
  have h2 : |C| * ε ≤ |c| / 2 := calc |C| * ε ≤ (|C| + 1) * ε := by nlinarith
    _ ≤ (|C| + 1) * (|c| / (2 * (|C| + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hpos.le
    _ = |c| / 2 := by field_simp
  nlinarith [abs_pos.mpr hc, sq_nonneg ε, le_abs_self C]

end SpectralHelpers

end PrivateHelpers

/-! ### 2. First-order expansion of the switching monodromy matrix $\mathcal{T}(\beta)$ -/

section Lemma1

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- **Unperturbed monodromy matrix**: at zero infection rate `β = 0`,
`monodromySwitch A tau 0 mu = exp (-μ T • 1)`. -/
theorem monodromySwitch_zero (A : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ) (mu : ℝ) :
    monodromySwitch A tau 0 mu =
      NormedSpace.exp (-(mu * switchingPeriod tau) • (1 : Matrix ι ι ℝ)) := by
  rw [monodromySwitch_def, Matrix.exp_smul_one, List.prod_eq_one fun x hx ↦ by
    rw [List.mem_reverse, List.mem_ofFn] at hx; rcases hx with ⟨l, rfl⟩; simp]

private lemma endCLM_monodromySwitch (A : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ) (beta mu : ℝ) :
    endCLM (monodromySwitch A tau beta mu) =
      Real.exp (-(mu * switchingPeriod tau)) • monodromyUnit A tau beta := by
  rw [monodromySwitch_def, map_smul, endCLM_monodromyProd]

private lemma hasDerivAt_endCLM_monodromySwitch_zero (A : Fin k → Matrix ι ι ℝ)
    {tau : Fin k → ℝ} (hT : switchingPeriod tau ≠ 0) (mu : ℝ) :
    HasDerivAt (fun β : ℝ ↦ endCLM (monodromySwitch A tau β mu))
      (endCLM ((switchingPeriod tau * Real.exp (-(mu * switchingPeriod tau))) •
        timeAvgAdj A tau)) 0 := by
  rw [show (fun β ↦ endCLM (monodromySwitch A tau β mu)) =
      fun β ↦ Real.exp (-(mu * switchingPeriod tau)) • monodromyUnit A tau β from
    funext fun β ↦ endCLM_monodromySwitch A tau β mu]
  refine ((hasDerivAt_monodromyUnit_zero A tau).const_smul
    (Real.exp (-(mu * switchingPeriod tau)))).congr_deriv ?_
  rw [show ∑ l : Fin k, tau l • A l = switchingPeriod tau • timeAvgAdj A tau by
    rw [timeAvgAdj_def, smul_smul, mul_inv_cancel₀ hT, one_smul], map_smul, map_smul, smul_smul,
    mul_comm]

private lemma contDiffAt_endCLM_monodromySwitch (A : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ)
    (mu : ℝ) : ContDiffAt ℝ 2 (fun β : ℝ ↦ endCLM (monodromySwitch A tau β mu)) 0 := by
  rw [show (fun β ↦ endCLM (monodromySwitch A tau β mu)) =
      fun β ↦ Real.exp (-(mu * switchingPeriod tau)) • monodromyUnit A tau β from
    funext fun β ↦ endCLM_monodromySwitch A tau β mu]
  exact ((analyticAt_const : AnalyticAt ℝ (fun _ : ℝ ↦
    Real.exp (-(mu * switchingPeriod tau))) 0).smul (analyticAt_monodromyUnit A tau 0)).contDiffAt

/-- **Entrywise derivative of the monodromy matrix at `β = 0`**: for `switchingPeriod tau ≠ 0`,
each entry of `monodromySwitch A tau β mu` has derivative
`T * exp (-μ T) * timeAvgAdj A tau i j` at `β = 0`. -/
theorem hasDerivAt_monodromySwitch_zero_apply (A : Fin k → Matrix ι ι ℝ) {tau : Fin k → ℝ}
    (hT : switchingPeriod tau ≠ 0) (mu : ℝ) (i j : ι) :
    HasDerivAt (fun β : ℝ ↦ monodromySwitch A tau β mu i j)
      ((switchingPeriod tau * Real.exp (-(mu * switchingPeriod tau))) * timeAvgAdj A tau i j)
      0 := by
  let evalIJ : ((ι → ℝ) →L[ℝ] (ι → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) i).comp
      (ContinuousLinearMap.apply ℝ (ι → ℝ) (Pi.single j 1))
  simpa [Function.comp_def, evalIJ, endCLM_apply_single] using
    evalIJ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_endCLM_monodromySwitch_zero A hT mu)

private lemma monodromySwitch_linApprox_eq (A : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ)
    (mu β : ℝ) :
    (1 + (β * switchingPeriod tau) • timeAvgAdj A tau) *
        NormedSpace.exp (-(mu * switchingPeriod tau) • (1 : Matrix ι ι ℝ)) =
      monodromySwitch A tau 0 mu +
        β • ((switchingPeriod tau * Real.exp (-(mu * switchingPeriod tau))) •
          timeAvgAdj A tau) := by
  ext i j
  rw [monodromySwitch_zero, Matrix.exp_smul_one, Matrix.add_mul, Matrix.one_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one]
  simp [smul_eq_mul]; ring

/-- **Entrywise first-order Taylor expansion of $\mathcal{T}(\beta)$**: for
`switchingPeriod tau ≠ 0`, every entry satisfies
`monodromySwitch A tau β mu i j = ((1 + β T timeAvgAdj) * exp (-μ T • 1)) i j + O(β ^ 2)` as
`β → 0`. -/
theorem monodromySwitch_firstOrder_apply (A : Fin k → Matrix ι ι ℝ) {tau : Fin k → ℝ}
    (hT : switchingPeriod tau ≠ 0) (mu : ℝ) (i j : ι) :
    (fun β : ℝ ↦ monodromySwitch A tau β mu i j -
      ((1 + (β * switchingPeriod tau) • timeAvgAdj A tau) *
        NormedSpace.exp (-(mu * switchingPeriod tau) • (1 : Matrix ι ι ℝ))) i j) =O[𝓝 (0 : ℝ)]
      (fun β ↦ β ^ 2) := by
  let evalIJ : ((ι → ℝ) →L[ℝ] (ι → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) i).comp
      (ContinuousLinearMap.apply ℝ (ι → ℝ) (Pi.single j 1))
  have hcd : ContDiffAt ℝ 2 (fun β : ℝ ↦ monodromySwitch A tau β mu i j) 0 := by
    simpa [Function.comp_def, evalIJ, endCLM_apply_single] using
      evalIJ.contDiff.contDiffAt.comp (0 : ℝ) (contDiffAt_endCLM_monodromySwitch A tau mu)
  refine (contDiffAt_two_sub_linear_isBigO_real hcd
    (hasDerivAt_monodromySwitch_zero_apply A hT mu i j)).congr'
    (Eventually.of_forall fun β ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [monodromySwitch_linApprox_eq]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

section
open scoped Matrix.Norms.Operator

/-- **First-order approximation of the monodromy matrix $\mathcal{T}(\beta)$**: for
`switchingPeriod tau ≠ 0`, in the induced `L^∞` matrix operator norm,
`monodromySwitch A tau β mu = (1 + (β * T) • timeAvgAdj A tau) * exp (-μ T • 1) + O(β ^ 2)` as
`β → 0`. -/
theorem monodromySwitch_firstOrder (A : Fin k → Matrix ι ι ℝ) {tau : Fin k → ℝ}
    (hT : switchingPeriod tau ≠ 0) (mu : ℝ) :
    (fun β : ℝ ↦ monodromySwitch A tau β mu -
      (1 + (β * switchingPeriod tau) • timeAvgAdj A tau) *
        NormedSpace.exp (-(mu * switchingPeriod tau) • (1 : Matrix ι ι ℝ))) =O[𝓝 (0 : ℝ)]
      (fun β ↦ β ^ 2) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (contDiffAt_two_sub_linear_isBigO
    (contDiffAt_endCLM_monodromySwitch A tau mu) (hasDerivAt_endCLM_monodromySwitch_zero A hT mu))
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hC] with β hβ
  rw [monodromySwitch_linApprox_eq, ← opNorm_endCLM]
  simpa [map_sub, map_add, map_smul] using hβ

end

end Lemma1

/-! ### 3. Right-sided ($\beta \to 0^+$) asymptotics for $\lambda_{\max}$ and
$\lambda_{\mathrm{F}}$ -/

section Lemmas2And3

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

private lemma exists_right_perronBranch_monodromy [Nonempty ι] {A : Fin k → Matrix ι ι ℝ}
    (hA : ∀ l, (A l).IsEntrywiseNonneg) {tau : Fin k → ℝ} (htau : ∀ l, 0 ≤ tau l)
    (hT : 0 < switchingPeriod tau) (hIrr : (timeAvgAdj A tau).IsIrreducible) :
    ∃ δ > (0 : ℝ), ∃ lam : ℝ → ℝ,
      lam 0 = switchingPeriod tau * Matrix.perronRoot (timeAvgAdj A tau) ∧
      ContDiffAt ℝ 2 lam 0 ∧
      ∀ (mu : ℝ) (β : ℝ), β ∈ Set.Ico 0 δ →
        Matrix.perronRoot (monodromySwitch A tau β mu) =
          Real.exp (-(mu * switchingPeriod tau)) * (1 + β * lam β) := by
  let T := switchingPeriod tau
  let Abar := timeAvgAdj A tau
  have hIrr_T : (T • Abar).IsIrreducible := isIrreducible_smul_of_pos hIrr hT
  let lam₀ := Matrix.perronRoot (T • Abar)
  have hlam₀_eq : lam₀ = T * Matrix.perronRoot Abar := perronRoot_smul_of_isIrreducible hIrr hT
  let v₀ := Matrix.perronVec (T • Abar)
  let u₀ := Matrix.perronVec (T • Abar)ᵀ
  obtain ⟨hker, huv⟩ := simpleEigenvalue_span_and_dot_ne_zero hIrr_T.perronFrobenius_real.2.2.1
    (Matrix.vecMul_perronVec_transpose hIrr_T) (Matrix.perronVec_ne_zero hIrr_T.transpose)
    (Matrix.mulVec_perronVec hIrr_T) (Matrix.perronVec_ne_zero hIrr_T)
  let B_end : ℝ → ((ι → ℝ) →L[ℝ] (ι → ℝ)) := dslope (monodromyUnit A tau) 0
  let B : ℝ → Matrix ι ι ℝ := fun β ↦ (endCLM (ι := ι)).symm (B_end β)
  have hB0 : B 0 = T • Abar := by
    have hd : B_end 0 = endCLM (∑ l : Fin k, tau l • A l) := by
      dsimp only [B_end]
      rw [dslope_same]; exact (hasDerivAt_monodromyUnit_zero A tau).deriv
    have hsum : ∑ l : Fin k, tau l • A l = T • Abar := by
      dsimp only [T, Abar]
      rw [timeAvgAdj_def, smul_smul, mul_inv_cancel₀ hT.ne', one_smul]
    simp only [B, hd, hsum, AlgEquiv.symm_apply_apply]
  have h_an : AnalyticAt ℝ B_end 0 := (analyticAt_monodromyUnit A tau 0).dslope 0
  have hfun_B : (fun β ↦ endCLM (B β)) = B_end := funext fun β ↦ AlgEquiv.apply_symm_apply _ _
  let B' := (endCLM (ι := ι)).symm (deriv B_end 0)
  have hB_deriv : HasDerivAt (fun β ↦ endCLM (B β)) (endCLM B') 0 := by
    rw [hfun_B, AlgEquiv.apply_symm_apply]
    exact ((h_an.contDiffAt (n := 2)).differentiableAt (by simp)).hasDerivAt
  obtain ⟨δ₁, hδ₁, lam, vec, hlam0, hvec0, hbr, hlam_smooth, hvec_smooth, _⟩ :=
    exists_smooth_eigBranch_of_simple B B' u₀ v₀ lam₀ (by rw [hfun_B]; exact h_an.contDiffAt)
      hB_deriv (by rw [hB0]; exact Matrix.vecMul_perronVec_transpose hIrr_T)
      (by rw [hB0]; exact Matrix.mulVec_perronVec hIrr_T) huv (by rw [hB0]; exact hker)
  obtain ⟨δ₂, hδ₂, hpos_ball⟩ := Metric.eventually_nhds_iff.mp (eventually_all.mpr fun i ↦
    ((continuous_apply i).continuousAt.comp hvec_smooth.continuousAt).eventually
      (lt_mem_nhds (by simpa [hvec0] using Matrix.perronVec_pos hIrr_T i)))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, lam, hlam0.trans hlam₀_eq, hlam_smooth, fun mu β hβ ↦ ?_⟩
  obtain ⟨heig, _⟩ := hbr β ⟨by linarith [hβ.1, hδ₁], lt_of_lt_of_le hβ.2 (min_le_left _ _)⟩
  have hpos := hpos_ball (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hβ.1]
    exact lt_of_lt_of_le hβ.2 (min_le_right _ _))
  have hP_eq : ((List.ofFn fun l : Fin k ↦ NormedSpace.exp ((β * tau l) • A l)).reverse).prod =
      1 + β • B β := by
    apply (endCLM (ι := ι)).injective
    rw [map_add, map_one, map_smul, AlgEquiv.apply_symm_apply, endCLM_monodromyProd]
    have hsl := sub_smul_dslope (monodromyUnit A tau) 0 β
    rw [sub_zero, monodromyUnit_zero] at hsl; rw [hsl, add_sub_cancel]
  have hT_nn : ∀ i j, 0 ≤ monodromySwitch A tau β mu i j := fun i j ↦ by
    rw [monodromySwitch_def]
    refine mul_nonneg (Real.exp_pos _).le (isEntrywiseNonneg_listProd _ (fun M hM ↦ ?_) i j)
    rw [List.mem_reverse, List.mem_ofFn] at hM; rcases hM with ⟨l, rfl⟩
    exact ((hA l).smul (mul_nonneg hβ.1 (htau l))).exp
  have hTeig : monodromySwitch A tau β mu *ᵥ vec β =
      (Real.exp (-(mu * T)) * (1 + β * lam β)) • vec β := by
    rw [monodromySwitch_def, Matrix.smul_mulVec, hP_eq, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, heig]
    ext i; simp [T]; ring
  have hval_nn : 0 ≤ Real.exp (-(mu * T)) * (1 + β * lam β) := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hmul : 0 ≤ (monodromySwitch A tau β mu *ᵥ vec β) i₀ :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hT_nn i₀ j) (hpos j).le
    rw [hTeig, Pi.smul_apply, smul_eq_mul] at hmul
    exact nonneg_of_mul_nonneg_left hmul (hpos i₀)
  rw [Matrix.perronRoot_def, Matrix.spectralRadius_eq_of_mulVec_eq_smul hT_nn hpos hTeig,
    ENNReal.toReal_ofReal hval_nn]

/-- **Unperturbed monodromy Perron root**: for `[Nonempty ι]`,
`perronRoot (monodromySwitch A tau 0 mu) = exp (-μ T)`. -/
theorem perronRoot_monodromySwitch_zero [Nonempty ι] (A : Fin k → Matrix ι ι ℝ)
    (tau : Fin k → ℝ) (mu : ℝ) :
    Matrix.perronRoot (monodromySwitch A tau 0 mu) = Real.exp (-(mu * switchingPeriod tau)) := by
  rw [monodromySwitch_zero, Matrix.exp_smul_one, Matrix.perronRoot_def,
    Matrix.spectralRadius_eq_of_mulVec_eq_smul
      (A := Real.exp (-(mu * switchingPeriod tau)) • (1 : Matrix ι ι ℝ))
      (fun i j ↦ mul_nonneg (Real.exp_pos _).le (Matrix.isEntrywiseNonneg_one i j))
      (fun _ ↦ zero_lt_one) (by rw [Matrix.smul_mulVec, Matrix.one_mulVec]),
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- **Right-sided first-order approximation of $\lambda_{\max}(\mathcal{T}(\beta))$**: under
nonnegative `A l`, nonnegative `tau l`, `0 < T`, and irreducible `timeAvgAdj A tau`, as `β → 0⁺`,
`perronRoot (monodromySwitch A tau β mu)` equals
`exp (-μ T) + β * perronRoot (timeAvgAdj A tau) * T * exp (-μ T) + O(β ^ 2)`. -/
theorem perronRoot_monodromySwitch_firstOrder [Nonempty ι] {A : Fin k → Matrix ι ι ℝ}
    (hA : ∀ l, (A l).IsEntrywiseNonneg) {tau : Fin k → ℝ} (htau : ∀ l, 0 ≤ tau l)
    (hT : 0 < switchingPeriod tau) (hIrr : (timeAvgAdj A tau).IsIrreducible) (mu : ℝ) :
    (fun β : ℝ ↦ Matrix.perronRoot (monodromySwitch A tau β mu) -
      (Real.exp (-(mu * switchingPeriod tau)) +
        β * Matrix.perronRoot (timeAvgAdj A tau) * switchingPeriod tau *
          Real.exp (-(mu * switchingPeriod tau)))) =O[𝓝[≥] (0 : ℝ)] (fun β ↦ β ^ 2) := by
  obtain ⟨δ, hδ, lam, hlam0, hlam_smooth, hbr⟩ :=
    exists_right_perronBranch_monodromy hA htau hT hIrr
  let g : ℝ → ℝ := fun β ↦ Real.exp (-(mu * switchingPeriod tau)) * (1 + β * lam β)
  have hg_smooth : ContDiffAt ℝ 2 g 0 :=
    contDiffAt_const.mul (contDiffAt_const.add (contDiffAt_id.mul hlam_smooth))
  have hg_deriv : HasDerivAt g
      (Matrix.perronRoot (timeAvgAdj A tau) * switchingPeriod tau *
        Real.exp (-(mu * switchingPeriod tau))) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).mul
      (hlam_smooth.differentiableAt (by simp)).hasDerivAt).const_add 1
    simpa [g, hlam0, mul_comm, mul_left_comm, mul_assoc] using
      h1.const_mul (Real.exp (-(mu * switchingPeriod tau)))
  refine ((contDiffAt_two_sub_linear_isBigO_real hg_smooth hg_deriv).mono
    (nhdsWithin_le_nhds (s := Set.Ici (0 : ℝ)))).congr' ?_ EventuallyEq.rfl
  filter_upwards [Ico_mem_nhdsGE hδ] with β hβ
  rw [hbr mu β hβ]; simp only [g, zero_mul, add_zero, mul_one]; ring

/-- **Right-sided derivative of the monodromy Perron root at `β = 0⁺`**: for nonnegative `A l`,
nonnegative `tau l`, `0 < switchingPeriod tau`, and irreducible `timeAvgAdj A tau`,
`β ↦ perronRoot (monodromySwitch A tau β mu)` has right derivative
`perronRoot (timeAvgAdj A tau) * T * exp (-μ T)` at `β = 0`. -/
theorem hasDerivWithinAt_perronRoot_monodromySwitch_zero [Nonempty ι]
    {A : Fin k → Matrix ι ι ℝ} (hA : ∀ l, (A l).IsEntrywiseNonneg)
    {tau : Fin k → ℝ} (htau : ∀ l, 0 ≤ tau l) (hT : 0 < switchingPeriod tau)
    (hIrr : (timeAvgAdj A tau).IsIrreducible) (mu : ℝ) :
    HasDerivWithinAt (fun β : ℝ ↦ Matrix.perronRoot (monodromySwitch A tau β mu))
      (Matrix.perronRoot (timeAvgAdj A tau) * switchingPeriod tau *
        Real.exp (-(mu * switchingPeriod tau))) (Set.Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_isLittleO]
  have hsq : (fun β : ℝ ↦ β ^ 2) =o[𝓝[≥] (0 : ℝ)] (fun β ↦ β - 0) := by
    simpa [sub_zero] using (Asymptotics.isLittleO_pow_id (by norm_num : 1 < 2)).mono
      (nhdsWithin_le_nhds (s := Set.Ici (0 : ℝ)))
  refine ((perronRoot_monodromySwitch_firstOrder hA htau hT hIrr mu).trans_isLittleO hsq).congr'
    (Eventually.of_forall fun β ↦ ?_) EventuallyEq.rfl
  rw [perronRoot_monodromySwitch_zero]; simp only [sub_zero, smul_eq_mul]; ring

/-- **Unperturbed largest Floquet exponent**: for `[Nonempty ι]` and `switchingPeriod tau ≠ 0`,
`largestFloquetExponent A tau 0 mu = -mu`. -/
theorem largestFloquetExponent_zero [Nonempty ι] (A : Fin k → Matrix ι ι ℝ) {tau : Fin k → ℝ}
    (hT : switchingPeriod tau ≠ 0) (mu : ℝ) :
    largestFloquetExponent A tau 0 mu = -mu := by
  rw [largestFloquetExponent_def, perronRoot_monodromySwitch_zero, Real.log_exp,
    neg_div, mul_div_cancel_right₀ _ hT]

/-- **Right-sided derivative of the largest Floquet exponent at `β = 0⁺`**: under nonnegative
`A l`, nonnegative `tau l`, `0 < T`, and irreducible `timeAvgAdj A tau`,
`β ↦ largestFloquetExponent A tau β mu` has right derivative `perronRoot (timeAvgAdj A tau)` at
`0`. -/
theorem hasDerivWithinAt_largestFloquetExponent_zero [Nonempty ι]
    {A : Fin k → Matrix ι ι ℝ} (hA : ∀ l, (A l).IsEntrywiseNonneg)
    {tau : Fin k → ℝ} (htau : ∀ l, 0 ≤ tau l) (hT : 0 < switchingPeriod tau)
    (hIrr : (timeAvgAdj A tau).IsIrreducible) (mu : ℝ) :
    HasDerivWithinAt (fun β : ℝ ↦ largestFloquetExponent A tau β mu)
      (Matrix.perronRoot (timeAvgAdj A tau)) (Set.Ici 0) 0 := by
  have hr0 : Matrix.perronRoot (monodromySwitch A tau 0 mu) ≠ 0 := by
    rw [perronRoot_monodromySwitch_zero]; exact (Real.exp_pos _).ne'
  have hlog :=
    ((hasDerivWithinAt_perronRoot_monodromySwitch_zero hA htau hT hIrr mu).log hr0).div_const
      (switchingPeriod tau)
  rw [perronRoot_monodromySwitch_zero, mul_div_cancel_right₀ _ (Real.exp_pos _).ne',
    mul_div_cancel_right₀ _ hT.ne'] at hlog
  simpa only [largestFloquetExponent_def] using hlog

/-- **Right-sided first-order approximation of $\lambda_{\mathrm{F}}(\beta)$**: under nonnegative
`A l`, nonnegative `tau l`, `0 < T`, and irreducible `timeAvgAdj A tau`, as `β → 0⁺`,
`largestFloquetExponent A tau β mu = -mu + β * perronRoot (timeAvgAdj A tau) + O(β ^ 2)`. -/
theorem largestFloquetExponent_firstOrder [Nonempty ι] {A : Fin k → Matrix ι ι ℝ}
    (hA : ∀ l, (A l).IsEntrywiseNonneg) {tau : Fin k → ℝ} (htau : ∀ l, 0 ≤ tau l)
    (hT : 0 < switchingPeriod tau) (hIrr : (timeAvgAdj A tau).IsIrreducible) (mu : ℝ) :
    (fun β : ℝ ↦ largestFloquetExponent A tau β mu -
      (-mu + β * Matrix.perronRoot (timeAvgAdj A tau))) =O[𝓝[≥] (0 : ℝ)] (fun β ↦ β ^ 2) := by
  obtain ⟨δ, hδ, lam, hlam0, hlam_smooth, hbr⟩ :=
    exists_right_perronBranch_monodromy hA htau hT hIrr
  let g : ℝ → ℝ := fun β ↦ Real.exp (-(mu * switchingPeriod tau)) * (1 + β * lam β)
  let h : ℝ → ℝ := fun β ↦ Real.log (g β) / switchingPeriod tau
  have hg0 : g 0 ≠ 0 := by simp [g, (Real.exp_pos _).ne']
  have hh_smooth : ContDiffAt ℝ 2 h 0 := ((Real.contDiffAt_log.mpr hg0).comp 0
    (contDiffAt_const.mul (contDiffAt_const.add (contDiffAt_id.mul hlam_smooth)))).div_const _
  have hh_deriv : HasDerivAt h (Matrix.perronRoot (timeAvgAdj A tau)) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).mul
      (hlam_smooth.differentiableAt (by simp)).hasDerivAt).const_add 1
    refine (((h1.const_mul (Real.exp (-(mu * switchingPeriod tau)))).log hg0).div_const
      (switchingPeriod tau)).congr_deriv ?_
    simp only [Pi.mul_apply, id_eq, zero_mul, add_zero, one_mul, mul_one, hlam0]
    have := (Real.exp_pos (-(mu * switchingPeriod tau))).ne'; have := hT.ne'; field_simp
  have hh0 : h 0 = -mu := by simp [h, g, Real.log_exp, neg_div, mul_div_cancel_right₀ _ hT.ne']
  refine ((contDiffAt_two_sub_linear_isBigO_real hh_smooth hh_deriv).mono
    (nhdsWithin_le_nhds (s := Set.Ici (0 : ℝ)))).congr' ?_ EventuallyEq.rfl
  filter_upwards [Ico_mem_nhdsGE hδ] with β hβ
  rw [largestFloquetExponent_def, hbr mu β hβ, hh0]

end Lemmas2And3

/-! ### 4. Non-simplicity at $\beta = 0$ and two-sided $|\beta| \ll 1$ counterexamples -/

section Counterexamples

/-- **Non-simplicity of $\mathcal{T}(0)$**: when `1 < Fintype.card ι`, `monodromySwitch A tau 0 mu`
is a scalar matrix whose eigenvalue `exp (-μ T)` has algebraic multiplicity `Fintype.card ι ≥ 2`,
so simple-eigenvalue perturbation theory does not apply at `β = 0`. -/
theorem not_isSimpleEigenvalue_monodromySwitch_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 1 < Fintype.card ι) {k : ℕ} (A : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ) (mu : ℝ) :
    ¬ (monodromySwitch A tau 0 mu).IsSimpleEigenvalue
      (Real.exp (-(mu * switchingPeriod tau)) : ℂ) := by
  let c := Real.exp (-(mu * switchingPeriod tau))
  have hmat : monodromySwitch A tau 0 mu = Matrix.diagonal (fun _ : ι ↦ c) := by
    rw [monodromySwitch_zero, Matrix.exp_smul_one]
    ext i j; by_cases hij : i = j <;> simp [c, hij]
  rw [Matrix.isSimpleEigenvalue_iff, Matrix.rootMultiplicity_charpoly_ofReal, hmat,
    Matrix.charpoly_diagonal, Finset.prod_const, Finset.card_univ,
    Polynomial.rootMultiplicity_X_sub_C_pow]
  omega

/-- **Counterexample to two-sided Floquet perturbation on a positive symmetric irreducible
network**: for the constant `2 × 2` all-ones network `A 0 = A 1 = [[1, 1], [1, 1]]` with
`tau = ![5, 2]` and `mu = 1 / 2` (which satisfies symmetry, strict positivity, and irreducibility),
for all `β ≤ 0` we have `perronRoot (monodromySwitch A tau β mu) = exp (-7 / 2)` and
`largestFloquetExponent A tau β mu = -1 / 2`, refuting both two-sided `O(β ^ 2)` claims over
`𝓝 (0 : ℝ)`. -/
theorem twoSided_floquetPerturbation_counterexample :
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of (fun _ _ ↦ 1)
    let tau : Fin 2 → ℝ := ![5, 2]
    let mu : ℝ := 1 / 2
    (∀ l, (A l).IsSymm) ∧ (∀ l i j, 0 < A l i j) ∧ (∀ l, 0 < tau l) ∧
    (timeAvgAdj A tau).IsIrreducible ∧ Matrix.perronRoot (timeAvgAdj A tau) = 2 ∧
    (∀ β ≤ (0 : ℝ), Matrix.perronRoot (monodromySwitch A tau β mu) = Real.exp (-7 / 2) ∧
      largestFloquetExponent A tau β mu = -1 / 2) ∧
    ¬ ((fun β : ℝ ↦ Matrix.perronRoot (monodromySwitch A tau β mu) -
        (Real.exp (-(mu * switchingPeriod tau)) +
          β * Matrix.perronRoot (timeAvgAdj A tau) * switchingPeriod tau *
            Real.exp (-(mu * switchingPeriod tau)))) =O[𝓝 (0 : ℝ)] (fun β ↦ β ^ 2)) ∧
    ¬ ((fun β : ℝ ↦ largestFloquetExponent A tau β mu -
        (-mu + β * Matrix.perronRoot (timeAvgAdj A tau))) =O[𝓝 (0 : ℝ)] (fun β ↦ β ^ 2)) := by
  intro A tau mu
  have hT : switchingPeriod tau = 7 := by simp [switchingPeriod_def, tau]; norm_num
  have hAbar : timeAvgAdj A tau = Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
    ext i j; simp [timeAvgAdj_apply, switchingPeriod_def, tau, A]; norm_num
  have hIrr : (timeAvgAdj A tau).IsIrreducible := by
    rw [hAbar, Matrix.isIrreducible_iff_exists_pow_pos (fun _ _ ↦ by simp)]
    exact fun _ _ ↦ ⟨1, Nat.one_pos, by simp⟩
  have hρ : Matrix.perronRoot (timeAvgAdj A tau) = 2 :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hIrr (by norm_num) (fun _ ↦ zero_lt_one)
      (by rw [hAbar]; ext i; simp [Matrix.mulVec, dotProduct])
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun _ _ ↦ 1)
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, -1]]
  let Pinv : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • Matrix.of ![![(1 : ℝ), 1], ![1, -1]]
  have hPP : P * Pinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Pinv, Matrix.mul_apply] <;> norm_num
  have hPinvP : Pinv * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Pinv, Matrix.mul_apply] <;> norm_num
  have hP_unit : IsUnit P := ⟨⟨P, Pinv, hPP, hPinvP⟩, rfl⟩
  have hP_inv_eq : P⁻¹ = Pinv := Matrix.inv_eq_right_inv hPP
  have hBranch (β : ℝ) (hβ : β ≤ 0) :
      Matrix.perronRoot (monodromySwitch A tau β mu) = Real.exp (-7 / 2) ∧
        largestFloquetExponent A tau β mu = -1 / 2 := by
    have hprod : ((List.ofFn fun l : Fin 2 ↦
        NormedSpace.exp ((β * tau l) • A l)).reverse).prod = NormedSpace.exp ((7 * β) • J) := by
      simp only [List.ofFn_succ, List.ofFn_zero, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.prod_cons, List.prod_nil, mul_one]
      rw [← Matrix.exp_add_of_commute _ _ (by ext i j; simp [A, Matrix.mul_apply]; ring)]
      congr 1; ext i j; simp [A, J, tau]; ring
    have hconj : (7 * β) • J = P * Matrix.diagonal ![14 * β, 0] * P⁻¹ := by
      rw [hP_inv_eq]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [J, P, Pinv, Matrix.mul_apply, Matrix.vecMul, dotProduct] <;> ring
    have hexp_J : NormedSpace.exp ((7 * β) • J) =
        P * Matrix.diagonal ![Real.exp (14 * β), 1] * P⁻¹ := by
      have hv : NormedSpace.exp ![(14 : ℝ) * β, 0] = ![Real.exp (14 * β), 1] := by
        ext i; fin_cases i <;> simp [Pi.coe_exp, Real.exp_eq_exp_ℝ]
      rw [hconj, Matrix.exp_conj P _ hP_unit, Matrix.exp_diagonal, hv]
    have hM_eq : monodromySwitch A tau β mu =
        P * Matrix.diagonal ![Real.exp (-7 / 2) * Real.exp (14 * β), Real.exp (-7 / 2)] * P⁻¹ := by
      rw [monodromySwitch_def, hT, hprod, hexp_J, ← Matrix.smul_mul, ← Matrix.mul_smul,
        ← Matrix.diagonal_smul, show -(mu * 7) = (-7 / 2 : ℝ) by norm_num [mu]]
      congr 2; ext i; fin_cases i <;> simp
    have hchar : (monodromySwitch A tau β mu).charpoly =
        (Polynomial.X - Polynomial.C (Real.exp (-7 / 2) * Real.exp (14 * β))) *
          (Polynomial.X - Polynomial.C (Real.exp (-7 / 2))) := by
      rw [hM_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hP_inv_eq, hPinvP, Matrix.one_mul,
        Matrix.charpoly_diagonal, Fin.prod_univ_two]; rfl
    have hab : Real.exp (-7 / 2) * Real.exp (14 * β) ≤ Real.exp (-7 / 2) := by
      simpa using mul_le_of_le_one_right (Real.exp_pos _).le
        (Real.exp_le_one_iff.mpr (by linarith))
    have hpr := perronRoot_of_charpoly_eq_prod_linear hchar (by positivity) hab
    exact ⟨hpr, by rw [largestFloquetExponent_def, hpr, hT, Real.log_exp]; norm_num⟩
  refine ⟨fun _ ↦ by ext i j; simp [A], fun _ _ _ ↦ by simp [A],
      fun l ↦ by fin_cases l <;> norm_num [tau], hIrr, hρ, hBranch, ?_, ?_⟩
  · refine not_isBigO_of_nonpos_eq (g := fun β ↦ -(14 * Real.exp (-7 / 2)) * β)
      (c := -(14 * Real.exp (-7 / 2)))
      (neg_ne_zero.mpr (mul_ne_zero (by norm_num) (Real.exp_pos _).ne'))
      (fun β hβ ↦ ?_) (by simp only [sub_self]; exact Asymptotics.isBigO_zero _ _)
    rw [(hBranch β hβ).1, hρ, hT, show -(mu * 7) = (-7 / 2 : ℝ) by norm_num [mu]]; ring
  · refine not_isBigO_of_nonpos_eq (g := fun β ↦ (-2 : ℝ) * β) (c := (-2 : ℝ)) (by norm_num)
      (fun β hβ ↦ ?_) (by simp only [sub_self]; exact Asymptotics.isBigO_zero _ _)
    rw [(hBranch β hβ).2, hρ]; simp only [mu]; ring

end Counterexamples

/-! ### 5. First-order threshold corollary and Parrondo paradox criterion -/

section Corollary1

variable {ι : Type*} [Fintype ι] {k : ℕ}

/-- **First-order epidemic threshold**: when `0 < Matrix.perronRoot (timeAvgAdj A tau)`, the zero
crossing of the first-order Floquet approximation `-mu + beta * perronRoot (timeAvgAdj A tau)`
equals `staticThreshold (timeAvgAdj A tau) mu`. -/
theorem firstOrderFloquetThreshold_eq_staticThreshold (A : Fin k → Matrix ι ι ℝ)
    (tau : Fin k → ℝ) (mu beta : ℝ) (hpos : 0 < Matrix.perronRoot (timeAvgAdj A tau)) :
    -mu + beta * Matrix.perronRoot (timeAvgAdj A tau) = 0 ↔
      beta = staticThreshold (timeAvgAdj A tau) mu := by
  rw [staticThreshold_def, neg_add_eq_zero, eq_comm, eq_div_iff hpos.ne']

/-- **Threshold ordering from Perron-root reduction**: if `0 < mu` and
`0 < perronRoot (timeAvgAdj A tau) < perronRoot (A l)` for every stage `l`, then the first-order
threshold `staticThreshold (timeAvgAdj A tau) mu` strictly exceeds every static threshold
`staticThreshold (A l) mu`. -/
theorem staticThreshold_timeAvgAdj_gt_of_perronRoot_lt (A : Fin k → Matrix ι ι ℝ)
    (tau : Fin k → ℝ) {mu : ℝ} (hmu : 0 < mu)
    (hpos : 0 < Matrix.perronRoot (timeAvgAdj A tau))
    (hlt : ∀ l : Fin k, Matrix.perronRoot (timeAvgAdj A tau) < Matrix.perronRoot (A l)) :
    ∀ l : Fin k, staticThreshold (A l) mu < staticThreshold (timeAvgAdj A tau) mu := fun l ↦ by
  rw [staticThreshold_def, staticThreshold_def]; exact div_lt_div_of_pos_left hmu hpos (hlt l)

/-- **Small-$\mu$ Parrondo paradox criterion from time-averaged Perron reduction**: if
`[Nonempty ι]`, `[NeZero k]`, every `A l` is entrywise nonnegative, every `tau l ≥ 0`,
`0 < switchingPeriod tau`, `timeAvgAdj A tau` is irreducible, and
`perronRoot (timeAvgAdj A tau) < perronRoot (A l)` for every stage `l`, then for all sufficiently
small `μ > 0` the periodic switching network exhibits Parrondo's paradox. -/
theorem exists_isParrondoParadox_of_perronRoot_timeAvgAdj_lt [DecidableEq ι] [Nonempty ι]
    [NeZero k] {A : Fin k → Matrix ι ι ℝ} (hA : ∀ l, (A l).IsEntrywiseNonneg)
    {tau : Fin k → ℝ} (htau : ∀ l, 0 ≤ tau l) (hT : 0 < switchingPeriod tau)
    (hIrr : (timeAvgAdj A tau).IsIrreducible)
    (hlt : ∀ l : Fin k, Matrix.perronRoot (timeAvgAdj A tau) < Matrix.perronRoot (A l)) :
    ∃ μ₀ > (0 : ℝ), ∀ μ ∈ Set.Ioo (0 : ℝ) μ₀, IsParrondoParadox A tau μ := by
  let ρ_bar := Matrix.perronRoot (timeAvgAdj A tau)
  let ρ_min := Finset.univ.inf' Finset.univ_nonempty (fun l : Fin k ↦ Matrix.perronRoot (A l))
  have hρ_bar_pos : 0 < ρ_bar := Matrix.perronRoot_pos_of_isIrreducible hIrr
  have hρ_lt : ρ_bar < ρ_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun l _ ↦ hlt l
  let α : ℝ := (ρ_bar + ρ_min) / 2
  have hα_gt : ρ_bar < α := by dsimp [α]; linarith
  have hα_lt : α < ρ_min := by dsimp [α]; linarith
  have hα_pos : 0 < α := lt_trans hρ_bar_pos hα_gt
  obtain ⟨C, hC⟩ :=
    Asymptotics.isBigO_iff.mp (largestFloquetExponent_firstOrder hA htau hT hIrr 0)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hC)
  let δ₀ : ℝ := min r (min (ρ_bar / (|C| + 1)) ((α - ρ_bar) / (|C| + 1)))
  have hδ₀_pos : 0 < δ₀ := lt_min hr
    (lt_min (div_pos hρ_bar_pos (by positivity)) (div_pos (sub_pos.mpr hα_gt) (by positivity)))
  refine ⟨α * δ₀, mul_pos hα_pos hδ₀_pos, fun μ hμ ↦ ?_⟩
  let β : ℝ := μ / α
  have hβ_pos : 0 < β := div_pos hμ.1 hα_pos
  have hβ_lt : β < δ₀ := (div_lt_iff₀ hα_pos).mpr (by simpa [mul_comm] using hμ.2)
  have hμα : μ = β * α := by dsimp [β]; field_simp
  rw [isParrondoParadox_iff]; refine ⟨β, hβ_pos, ?_⟩; rw [isParrondoAt_iff]; constructor
  · intro l
    rw [staticLinMatrix_def, sub_eq_add_neg, ← neg_smul, Matrix.spectralBound_add_smul_one,
      spectralBound_smul_of_pos _ hβ_pos, (Matrix.spectralBound_eq_perronRoot_of_nonneg (hA l)).1]
    have hl_ge : ρ_min ≤ Matrix.perronRoot (A l) :=
      Finset.inf'_le (fun m : Fin k ↦ Matrix.perronRoot (A m)) (Finset.mem_univ l)
    rw [hμα]; nlinarith [hβ_pos, hα_lt, hl_ge]
  · have hbound := hball (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hβ_pos]
      exact lt_of_lt_of_le hβ_lt (min_le_left _ _)) hβ_pos.le
    simp only [neg_zero, zero_add, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg β)] at hbound
    have hmul_div (x : ℝ) (hx : β < x / (|C| + 1)) : |C| * β < x := by
      have hpos : 0 < |C| + 1 := by positivity
      calc |C| * β < (|C| + 1) * β := by nlinarith
        _ < (|C| + 1) * (x / (|C| + 1)) := mul_lt_mul_of_pos_left hx hpos
        _ = x := mul_div_cancel₀ _ hpos.ne'
    have h1 : |C| * β < ρ_bar :=
      hmul_div ρ_bar (lt_of_lt_of_le hβ_lt ((min_le_right _ _).trans (min_le_left _ _)))
    have hfl0_pos : 0 < largestFloquetExponent A tau β 0 := by
      nlinarith [neg_le_abs (largestFloquetExponent A tau β 0 - β * ρ_bar), hbound,
        le_abs_self C, sq_nonneg β, hβ_pos]
    have hfl0_le : largestFloquetExponent A tau β 0 ≤ β * ρ_bar + |C| * β ^ 2 := by
      nlinarith [(le_abs_self _).trans hbound, le_abs_self C, sq_nonneg β]
    have hC_lt : |C| * β < α - ρ_bar :=
      hmul_div (α - ρ_bar) (lt_of_lt_of_le hβ_lt ((min_le_right _ _).trans (min_le_right _ _)))
    have hM0_nn : (monodromySwitch A tau β 0).IsEntrywiseNonneg := by
      rw [monodromySwitch_def, zero_mul, neg_zero, Real.exp_zero, one_smul]
      refine isEntrywiseNonneg_listProd _ fun M hM ↦ ?_
      rw [List.mem_reverse, List.mem_ofFn] at hM; rcases hM with ⟨l, rfl⟩
      exact ((hA l).smul (mul_nonneg hβ_pos.le (htau l))).exp
    have hpr0_ne : Matrix.perronRoot (monodromySwitch A tau β 0) ≠ 0 := fun h0 ↦ by
      rw [largestFloquetExponent_def, h0, Real.log_zero, zero_div] at hfl0_pos
      exact lt_irrefl _ hfl0_pos
    have hexp_pos : 0 < Real.exp (-(μ * switchingPeriod tau)) := Real.exp_pos _
    have hpr_eq : Matrix.perronRoot (monodromySwitch A tau β μ) =
        Real.exp (-(μ * switchingPeriod tau)) *
          Matrix.perronRoot (monodromySwitch A tau β 0) := by
      have hMμ : monodromySwitch A tau β μ =
          Real.exp (-(μ * switchingPeriod tau)) • monodromySwitch A tau β 0 := by
        rw [monodromySwitch_def, monodromySwitch_def, zero_mul, neg_zero, Real.exp_zero, one_smul]
      rw [hMμ, ← (Matrix.spectralBound_eq_perronRoot_of_nonneg (hM0_nn.smul hexp_pos.le)).1,
        spectralBound_smul_of_pos _ hexp_pos,
        (Matrix.spectralBound_eq_perronRoot_of_nonneg hM0_nn).1]
    have hfl_eq : largestFloquetExponent A tau β μ = -μ + largestFloquetExponent A tau β 0 := by
      rw [largestFloquetExponent_def, largestFloquetExponent_def, hpr_eq,
        Real.log_mul hexp_pos.ne' hpr0_ne, Real.log_exp, add_div, neg_div,
        mul_div_cancel_right₀ _ hT.ne']
    rw [hfl_eq, hμα]; nlinarith [hβ_pos, hfl0_le, hC_lt]

end Corollary1

end Papers.arxiv_2406_16787
