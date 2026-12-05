module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William W. Hager, "Second-order sufficient
   optimality conditions in the calculus of variations", arXiv:2412.17166,
   https://arxiv.org/abs/2412.17166, DOI: https://doi.org/10.1007/s10957-025-02639-y. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ParametricLinear
public import PaperLib.Analysis.ODE.Riccati
public import PaperLib.Analysis.ODE.Sturm

import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval

/-!
# Linear Jacobi–Euler Equation, Global Initial-Value Propagator, and Conjugate Points

This module develops the linear second-order Jacobi–Euler differential equation
`(P(x) u'(x))' = Q(x) u(x)`, its global phase-space initial-value propagator on `[0, 1]`, and the
Gelfand–Fomin conjugate-point boundary-value theory underlying William W. Hager, *Second-order
sufficient optimality conditions in the calculus of variations* (`arXiv:2412.17166`):

1. **Jacobi–Euler equation and Sturm–Liouville / Riccati bridges**: `IsJacobiSolOn`,
   linear closure and compact-interval restriction on `[a, b]`, equivalence with
   `ODE.IsSturmLiouvilleSolOn P (-Q)` (`isJacobiSolOn_Icc_iff_sturmLiouville`),
   bootstrap to `C²` regularity and the expanded second-order equation `P u'' + P' u' = Q u` when
   `P` is `C¹` and strictly positive (`contDiffOn_two_of_isJacobiSolOn`,
   `isJacobiSolOn_Icc_iff_contDiffOn_two`), the logarithmic quasi-derivative bridge
   `w = -P u' / u` to `ODE.IsRiccatiSolOn` (`isRiccatiSolOn_neg_momentum_div`), and
   the integration-by-parts Green identity and Dirichlet zero-energy identity on `[0, a]`
   (`integral_jacobi_ibp`, `integral_jacobi_energy_eq_zero`).
2. **Global initial-value problem on `[0, 1]`**: `jacobiGenerator` and
   `jacobiIVPSol`, constructed via `TauCeti.dysonSeriesLeft` and
   `TauCeti.extendIcc` on `ℝ × ℝ`, unconditional linearity in the initial data `(u₀, u₁)`,
   existence and `C²` regularity on `[0, 1]`, and Cauchy uniqueness on every subinterval
   `[0, a] ⊆ [0, 1]` (`eqOn_jacobiIVPSol_of_isJacobiSolOn`,
   `existsUnique_jacobiIVP_Icc`).
3. **Conjugate points and harmonic-oscillator benchmarks**: `IsConjugateToZero`,
   equivalence between local `[0, a]` and global `[0, 1]` boundary-value witnesses
   (`isConjugateToZero_iff_global`), characterization by the normalized initial-value
   solution `jacobiIVPSol P Q 0 1 a = 0`
   (`isConjugateToZero_iff_jacobiIVPSol_eq_zero`), and the closed-form constant
   oscillator trajectory `sin(ω x) / ω` with positive and negative conjugacy benchmarks
   (`jacobiIVPSol_const_oscillator`,
   `isConjugateToZero_const_oscillator_pi`,
   `not_isConjugateToZero_const_oscillator_of_lt_pi`).

## Main declarations

* `Papers.«arxiv-2412.17166».IsJacobiSolOn`, `Papers.«arxiv-2412.17166».isJacobiSolOn_def`,
  `Papers.«arxiv-2412.17166».isJacobiSolOn_iff`, `Papers.«arxiv-2412.17166».isJacobiSolOn_zero`,
  `Papers.«arxiv-2412.17166».IsJacobiSolOn.congr`,
  `Papers.«arxiv-2412.17166».IsJacobiSolOn.const_mul`,
  `Papers.«arxiv-2412.17166».IsJacobiSolOn.neg`, `Papers.«arxiv-2412.17166».IsJacobiSolOn.add`,
  `Papers.«arxiv-2412.17166».IsJacobiSolOn.sub`, `Papers.«arxiv-2412.17166».IsJacobiSolOn.mono_Icc`.
* `Papers.«arxiv-2412.17166».isJacobiSolOn_of_sturmLiouville`,
  `Papers.«arxiv-2412.17166».isJacobiSolOn_Icc_iff_sturmLiouville`,
  `Papers.«arxiv-2412.17166».contDiffOn_two_of_isJacobiSolOn`,
  `Papers.«arxiv-2412.17166».isJacobiSolOn_Icc_iff_contDiffOn_two`,
  `Papers.«arxiv-2412.17166».isRiccatiSolOn_neg_momentum_div`,
  `Papers.«arxiv-2412.17166».contDiffOn_one_neg_momentum_div`,
  `Papers.«arxiv-2412.17166».integral_jacobi_ibp`,
  `Papers.«arxiv-2412.17166».integral_jacobi_energy_eq_zero`.
* `Papers.«arxiv-2412.17166».jacobiGenerator`, `Papers.«arxiv-2412.17166».jacobiIVPSol`,
  `Papers.«arxiv-2412.17166».jacobiIVPSol_zero_right`,
  `Papers.«arxiv-2412.17166».jacobiIVPSol_zero_data`,
  `Papers.«arxiv-2412.17166».jacobiIVPSol_add`, `Papers.«arxiv-2412.17166».jacobiIVPSol_const_mul`,
  `Papers.«arxiv-2412.17166».jacobiIVPSol_linear_comb`,
  `Papers.«arxiv-2412.17166».isJacobiSolOn_jacobiIVPSol`,
  `Papers.«arxiv-2412.17166».derivWithin_jacobiIVPSol_zero`,
  `Papers.«arxiv-2412.17166».contDiffOn_two_jacobiIVPSol`,
  `Papers.«arxiv-2412.17166».eqOn_jacobiIVPSol_of_isJacobiSolOn`,
  `Papers.«arxiv-2412.17166».existsUnique_jacobiIVP_Icc`.
* `Papers.«arxiv-2412.17166».IsConjugateToZero`, `Papers.«arxiv-2412.17166».isConjugateToZero_def`,
  `Papers.«arxiv-2412.17166».isConjugateToZero_iff`,
  `Papers.«arxiv-2412.17166».not_isConjugateToZero_iff`,
  `Papers.«arxiv-2412.17166».isConjugateToZero_iff_global`,
  `Papers.«arxiv-2412.17166».isConjugateToZero_iff_jacobiIVPSol_eq_zero`,
  `Papers.«arxiv-2412.17166».jacobiIVPSol_const_oscillator`,
  `Papers.«arxiv-2412.17166».isConjugateToZero_const_oscillator_pi`,
  `Papers.«arxiv-2412.17166».not_isConjugateToZero_const_oscillator_of_lt_pi`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.17166`):
- `\label{EE}` (`lines 240–245`): `Papers.«arxiv-2412.17166».IsJacobiSolOn`,
  `Papers.«arxiv-2412.17166».isJacobiSolOn_Icc_iff_sturmLiouville`,
  `Papers.«arxiv-2412.17166».isJacobiSolOn_Icc_iff_contDiffOn_two`.
- `\label{BVP}` (`lines 248–253`, `\label{maintheorem}` condition `(C4)` `lines 321–323`):
  `Papers.«arxiv-2412.17166».IsConjugateToZero`,
  `Papers.«arxiv-2412.17166».not_isConjugateToZero_iff`,
  `Papers.«arxiv-2412.17166».isConjugateToZero_iff_global`,
  `Papers.«arxiv-2412.17166».isConjugateToZero_iff_jacobiIVPSol_eq_zero`.
- `\label{IVP}` (`lines 258–264`): `Papers.«arxiv-2412.17166».jacobiIVPSol`,
  `Papers.«arxiv-2412.17166».isJacobiSolOn_jacobiIVPSol`,
  `Papers.«arxiv-2412.17166».derivWithin_jacobiIVPSol_zero`,
  `Papers.«arxiv-2412.17166».eqOn_jacobiIVPSol_of_isJacobiSolOn`,
  `Papers.«arxiv-2412.17166».existsUnique_jacobiIVP_Icc`.
- `\label{maintheorem}` proof ingredients (`lines 340–363`, `\label{u'/u}`, `lines 410–427`,
  `lines 440–442`): `Papers.«arxiv-2412.17166».contDiffOn_two_of_isJacobiSolOn`,
  `Papers.«arxiv-2412.17166».contDiffOn_two_jacobiIVPSol`,
  `Papers.«arxiv-2412.17166».isRiccatiSolOn_neg_momentum_div`,
  `Papers.«arxiv-2412.17166».contDiffOn_one_neg_momentum_div`,
  `Papers.«arxiv-2412.17166».integral_jacobi_ibp`,
  `Papers.«arxiv-2412.17166».integral_jacobi_energy_eq_zero`,
  `Papers.«arxiv-2412.17166».jacobiIVPSol_linear_comb`.

## Formalization notes

None.
-/

public section

noncomputable section

open Set Filter intervalIntegral
open scoped Topology

namespace Papers.arxiv_2412_17166

/-! ### 1. Jacobi–Euler Linear Differential Equation and Sturm–Liouville / Riccati Bridges -/

section JacobiDefs

/-- Quasi-derivative solution predicate for the linear Jacobi–Euler differential equation
`(P(x) u'(x))' = Q(x) u(x)` on `S : Set ℝ`: `u` is `C¹` on `S`, and the momentum `t ↦ P t * u'(t)`
(with `u'` taken within `S`) has derivative `Q x * u x` within `S` at every `x ∈ S`. -/
def IsJacobiSolOn (P Q u : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ContDiffOn ℝ 1 u S ∧
    ∀ x ∈ S, HasDerivWithinAt (fun t ↦ P t * derivWithin u S t) (Q x * u x) S x

/-- Definitional unfolding of `Arxiv241217166.IsJacobiSolOn`. -/
theorem isJacobiSolOn_def (P Q u : ℝ → ℝ) (S : Set ℝ) :
    IsJacobiSolOn P Q u S =
      (ContDiffOn ℝ 1 u S ∧
        ∀ x ∈ S, HasDerivWithinAt (fun t ↦ P t * derivWithin u S t) (Q x * u x) S x) := by
  rfl

/-- Characterization of `Arxiv241217166.IsJacobiSolOn` by `C¹` regularity of `u` and the
within-`S` derivative law for `P * derivWithin u S`. -/
@[grind =]
theorem isJacobiSolOn_iff {P Q u : ℝ → ℝ} {S : Set ℝ} :
    IsJacobiSolOn P Q u S ↔
      ContDiffOn ℝ 1 u S ∧
        ∀ x ∈ S, HasDerivWithinAt (fun t ↦ P t * derivWithin u S t) (Q x * u x) S x := by
  rfl

/-- Every Jacobi–Euler solution on `S` is continuously differentiable (`C¹`) on `S`. -/
theorem IsJacobiSolOn.contDiffOn_one {P Q u : ℝ → ℝ} {S : Set ℝ}
    (h : IsJacobiSolOn P Q u S) : ContDiffOn ℝ 1 u S :=
  h.1

/-- Every Jacobi–Euler solution on `S` is continuous on `S`. -/
theorem IsJacobiSolOn.continuousOn {P Q u : ℝ → ℝ} {S : Set ℝ}
    (h : IsJacobiSolOn P Q u S) : ContinuousOn u S :=
  h.contDiffOn_one.continuousOn

/-- Pointwise within-`S` momentum derivative `(P u')'(x) = Q(x) u(x)` for a Jacobi–Euler solution
on `S`. -/
theorem IsJacobiSolOn.hasDerivWithinAt_momentum {P Q u : ℝ → ℝ} {S : Set ℝ}
    (h : IsJacobiSolOn P Q u S) {x : ℝ} (hx : x ∈ S) :
    HasDerivWithinAt (fun t ↦ P t * derivWithin u S t) (Q x * u x) S x :=
  h.2 x hx

/-- The identically zero function solves the Jacobi–Euler equation `(P u')' = Q u` on `S`. -/
theorem isJacobiSolOn_zero (P Q : ℝ → ℝ) (S : Set ℝ) :
    IsJacobiSolOn P Q 0 S := by
  refine ⟨contDiffOn_const, fun x _ ↦ ?_⟩
  simpa only [Pi.zero_apply, derivWithin_zero, mul_zero] using hasDerivWithinAt_const x S (0 : ℝ)

/-- Congruence of `Arxiv241217166.IsJacobiSolOn` under pointwise equality of `P`, `Q`, and `u` on
`S`. -/
theorem IsJacobiSolOn.congr {P P' Q Q' u u' : ℝ → ℝ} {S : Set ℝ}
    (hu : IsJacobiSolOn P Q u S) (hP : EqOn P P' S) (hQ : EqOn Q Q' S) (hu' : EqOn u u' S) :
    IsJacobiSolOn P' Q' u' S := by
  refine ⟨hu.contDiffOn_one.congr hu'.symm, fun x hx ↦ ?_⟩
  have hmom : EqOn (fun t ↦ P' t * derivWithin u' S t) (fun t ↦ P t * derivWithin u S t) S :=
    fun t ht ↦ by dsimp only; rw [hP ht, derivWithin_congr hu'.symm (hu' ht).symm]
  refine ((hu.hasDerivWithinAt_momentum hx).congr hmom (hmom hx)).congr_deriv ?_
  rw [hQ hx, hu' hx]

private lemma hasDerivWithinAt_of_contDiffOn_one {f : ℝ → ℝ} {S : Set ℝ}
    (hf : ContDiffOn ℝ 1 f S) {x : ℝ} (hx : x ∈ S) :
    HasDerivWithinAt f (derivWithin f S x) S x :=
  (hf.differentiableOn one_ne_zero x hx).hasDerivWithinAt

/-- Scalar multiplication of a Jacobi–Euler solution on `[a, b]` (`a < b`) by `c : ℝ`. -/
theorem IsJacobiSolOn.const_mul {P Q u : ℝ → ℝ} {a b : ℝ}
    (hu : IsJacobiSolOn P Q u (Icc a b)) (hab : a < b) (c : ℝ) :
    IsJacobiSolOn P Q (fun x ↦ c * u x) (Icc a b) := by
  refine ⟨contDiffOn_const.mul hu.contDiffOn_one, fun x hx ↦ ?_⟩
  have hmom : EqOn (fun t ↦ P t * derivWithin (fun s ↦ c * u s) (Icc a b) t)
      (fun t ↦ c * (P t * derivWithin u (Icc a b) t)) (Icc a b) := fun t ht ↦ by
    dsimp only
    have hd := ((hasDerivWithinAt_of_contDiffOn_one hu.contDiffOn_one ht).const_mul c).derivWithin
      (uniqueDiffOn_Icc hab t ht)
    rw [hd]; ring
  exact (((hu.hasDerivWithinAt_momentum hx).const_mul c).congr hmom (hmom hx)).congr_deriv (by ring)

/-- Negation of a Jacobi–Euler solution on `[a, b]` (`a < b`). -/
theorem IsJacobiSolOn.neg {P Q u : ℝ → ℝ} {a b : ℝ}
    (hu : IsJacobiSolOn P Q u (Icc a b)) (hab : a < b) :
    IsJacobiSolOn P Q (fun x ↦ -u x) (Icc a b) := by
  simpa only [neg_one_mul] using hu.const_mul hab (-1)

/-- Pointwise sum of two Jacobi–Euler solutions on `[a, b]` (`a < b`). -/
theorem IsJacobiSolOn.add {P Q u v : ℝ → ℝ} {a b : ℝ}
    (hu : IsJacobiSolOn P Q u (Icc a b)) (hv : IsJacobiSolOn P Q v (Icc a b)) (hab : a < b) :
    IsJacobiSolOn P Q (fun x ↦ u x + v x) (Icc a b) := by
  refine ⟨hu.contDiffOn_one.add hv.contDiffOn_one, fun x hx ↦ ?_⟩
  have hmom : EqOn (fun t ↦ P t * derivWithin (fun s ↦ u s + v s) (Icc a b) t)
      (fun t ↦ P t * derivWithin u (Icc a b) t + P t * derivWithin v (Icc a b) t) (Icc a b) :=
    fun t ht ↦ by
      dsimp only
      have hd : derivWithin (fun s ↦ u s + v s) (Icc a b) t =
          derivWithin u (Icc a b) t + derivWithin v (Icc a b) t :=
        ((hasDerivWithinAt_of_contDiffOn_one hu.contDiffOn_one ht).add
          (hasDerivWithinAt_of_contDiffOn_one hv.contDiffOn_one ht)).derivWithin
          (uniqueDiffOn_Icc hab t ht)
      rw [hd]; ring
  exact (((hu.hasDerivWithinAt_momentum hx).add (hv.hasDerivWithinAt_momentum hx)).congr
    hmom (hmom hx)).congr_deriv (by ring)

/-- Pointwise difference of two Jacobi–Euler solutions on `[a, b]` (`a < b`). -/
theorem IsJacobiSolOn.sub {P Q u v : ℝ → ℝ} {a b : ℝ}
    (hu : IsJacobiSolOn P Q u (Icc a b)) (hv : IsJacobiSolOn P Q v (Icc a b)) (hab : a < b) :
    IsJacobiSolOn P Q (fun x ↦ u x - v x) (Icc a b) := by
  simpa only [sub_eq_add_neg] using hu.add (hv.neg hab) hab

/-- Restricting a `C¹` function from `[c, d]` to a nondegenerate subinterval `[a, b] ⊆ [c, d]`
(`a < b`) preserves `derivWithin` at every point of `[a, b]`. -/
theorem derivWithin_Icc_eqOn_of_contDiffOn {u : ℝ → ℝ} {a b c d : ℝ}
    (hu : ContDiffOn ℝ 1 u (Icc c d)) (hab : a < b) (hsub : Icc a b ⊆ Icc c d) :
    EqOn (derivWithin u (Icc c d)) (derivWithin u (Icc a b)) (Icc a b) := fun t ht ↦
  (((hasDerivWithinAt_of_contDiffOn_one hu (hsub ht)).mono hsub).derivWithin
    (uniqueDiffOn_Icc hab t ht)).symm

/-- Restricting a Jacobi–Euler solution from `[c, d]` to a nondegenerate subinterval
`[a, b] ⊆ [c, d]` (`a < b`). -/
theorem IsJacobiSolOn.mono_Icc {P Q u : ℝ → ℝ} {a b c d : ℝ}
    (hu : IsJacobiSolOn P Q u (Icc c d)) (hab : a < b) (hsub : Icc a b ⊆ Icc c d) :
    IsJacobiSolOn P Q u (Icc a b) := by
  refine ⟨hu.contDiffOn_one.mono hsub, fun x hx ↦ ?_⟩
  have hderiv := derivWithin_Icc_eqOn_of_contDiffOn hu.contDiffOn_one hab hsub
  have hmom : EqOn (fun t ↦ P t * derivWithin u (Icc a b) t)
      (fun t ↦ P t * derivWithin u (Icc c d) t) (Icc a b) :=
    fun t ht ↦ congrArg (P t * ·) (hderiv ht).symm
  exact ((hu.hasDerivWithinAt_momentum (hsub hx)).mono hsub).congr hmom (hmom hx)

end JacobiDefs

section BridgesAndRegularity

/-- Reconstructing a Jacobi–Euler solution on `[a, b]` (`a < b`) from a Sturm–Liouville
quasi-derivative pair `(u, u₁)` for `(P, -Q)` when `P` is continuous on `[a, b]`, identifying the
quasi-derivative `u₁` with `P * derivWithin u (Icc a b)` on `[a, b]`. -/
theorem isJacobiSolOn_of_sturmLiouville {P Q u u₁ : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hP_cont : ContinuousOn P (Icc a b))
    (hsl : ODE.IsSturmLiouvilleSolOn P (-Q) u u₁ (Icc a b)) :
    IsJacobiSolOn P Q u (Icc a b) ∧
      EqOn u₁ (fun t ↦ P t * derivWithin u (Icc a b) t) (Icc a b) := by
  have hu₁_eq : EqOn u₁ (fun t ↦ P t * derivWithin u (Icc a b) t) (Icc a b) := fun t ht ↦ by
    dsimp only
    have hdu := (hsl.hasDerivWithinAt_left ht).derivWithin (uniqueDiffOn_Icc hab t ht)
    rw [hdu, mul_div_cancel₀ _ (hsl.ne_zero_weight ht)]
  let J : ℕ → ℝ → ℝ
    | 0 => u
    | _ => fun t ↦ u₁ t / P t
  have hu_c1 : ContDiffOn ℝ 1 u (Icc a b) := by
    refine TauCeti.contDiffOn_Icc_of_continuous_jet (n := 1) (J := J) (eqOn_refl u _) ?_ ?_
    · intro j hj
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
      · exact hsl.continuousOn_left
      · exact hsl.continuousOn_right.div hP_cont fun t ht ↦ hsl.ne_zero_weight ht
    · intro j hj x hx
      obtain rfl : j = 0 := by omega
      exact (hsl.hasDerivWithinAt_left (Ioo_subset_Icc_self hx)).hasDerivAt
        (Icc_mem_nhds hx.1 hx.2)
  refine ⟨⟨hu_c1, fun x hx ↦ ?_⟩, hu₁_eq⟩
  have hmom := (hsl.hasDerivWithinAt_right hx).congr hu₁_eq.symm (hu₁_eq hx).symm
  exact hmom.congr_deriv (by simp only [Pi.neg_apply, neg_mul, neg_neg])

/-- **Sturm–Liouville quasi-derivative equivalence.** On a nondegenerate compact interval `[a, b]`
(`a < b`) where `P` is continuous and strictly positive, `u` solves `(P u')' = Q u` in the sense of
`IsJacobiSolOn` if and only if `(u, P * derivWithin u (Icc a b))` solves the Sturm–Liouville
system `ODE.IsSturmLiouvilleSolOn P (-Q)`. -/
theorem isJacobiSolOn_Icc_iff_sturmLiouville {P Q u : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hP_cont : ContinuousOn P (Icc a b)) (hP_pos : ∀ x ∈ Icc a b, 0 < P x) :
    IsJacobiSolOn P Q u (Icc a b) ↔
      ODE.IsSturmLiouvilleSolOn P (-Q) u (fun t ↦ P t * derivWithin u (Icc a b) t) (Icc a b) := by
  constructor
  · intro hu
    rw [ODE.isSturmLiouvilleSolOn_iff]
    intro t ht
    refine ⟨hP_pos t ht, ?_, ?_⟩
    · refine (hasDerivWithinAt_of_contDiffOn_one hu.contDiffOn_one ht).congr_deriv ?_
      rw [mul_div_cancel_left₀ _ (hP_pos t ht).ne']
    · exact (hu.hasDerivWithinAt_momentum ht).congr_deriv
        (by simp only [Pi.neg_apply, neg_mul, neg_neg])
  · exact fun hsl ↦ (isJacobiSolOn_of_sturmLiouville hab hP_cont hsl).1

private lemma jacobi_second_order_jet {P Q u : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hP_c1 : ContDiffOn ℝ 1 P (Icc a b)) (hQ_cont : ContinuousOn Q (Icc a b))
    (hP_pos : ∀ x ∈ Icc a b, 0 < P x) (hu : IsJacobiSolOn P Q u (Icc a b)) :
    ContDiffOn ℝ 2 u (Icc a b) ∧
      ∀ x ∈ Icc a b,
        P x * iteratedDerivWithin 2 u (Icc a b) x +
          derivWithin P (Icc a b) x * derivWithin u (Icc a b) x = Q x * u x := by
  have hP_ne : ∀ t ∈ Icc a b, P t ≠ 0 := fun t ht ↦ (hP_pos t ht).ne'
  set m : ℝ → ℝ := fun t ↦ P t * derivWithin u (Icc a b) t
  have hm_cont : ContinuousOn m (Icc a b) :=
    fun t ht ↦ (hu.hasDerivWithinAt_momentum ht).continuousWithinAt
  have hP_cont : ContinuousOn P (Icc a b) := hP_c1.continuousOn
  have hP'_cont : ContinuousOn (derivWithin P (Icc a b)) (Icc a b) :=
    hP_c1.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  let J : ℕ → ℝ → ℝ
    | 0 => u
    | 1 => fun t ↦ m t / P t
    | _ => fun t ↦ (Q t * u t - derivWithin P (Icc a b) t * (m t / P t)) / P t
  have hJ1_cont : ContinuousOn (J 1) (Icc a b) := hm_cont.div hP_cont hP_ne
  have hJ2_cont : ContinuousOn (J 2) (Icc a b) :=
    ((hQ_cont.mul hu.continuousOn).sub (hP'_cont.mul hJ1_cont)).div hP_cont hP_ne
  have hc : ∀ j ≤ 2, ContinuousOn (J j) (Icc a b) := by
    intro j hj
    match j with
    | 0 => exact hu.continuousOn
    | 1 => exact hJ1_cont
    | 2 => exact hJ2_cont
  have hd : ∀ j < 2, ∀ x ∈ Ioo a b, HasDerivAt (J j) (J (j + 1) x) x := by
    intro j hj x hx
    have hx_icc : x ∈ Icc a b := Ioo_subset_Icc_self hx
    have hnhds : Icc a b ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hPx : P x ≠ 0 := hP_ne x hx_icc
    match j with
    | 0 =>
      have hdu := (hasDerivWithinAt_of_contDiffOn_one hu.contDiffOn_one hx_icc).hasDerivAt hnhds
      exact hdu.congr_deriv (by simp only [J, m]; rw [mul_div_cancel_left₀ _ hPx])
    | 1 =>
      have hdm := (hu.hasDerivWithinAt_momentum hx_icc).hasDerivAt hnhds
      have hdP := (hasDerivWithinAt_of_contDiffOn_one hP_c1 hx_icc).hasDerivAt hnhds
      refine (hdm.div hdP hPx).congr_deriv ?_
      simp only [J, m]
      field_simp [hPx]
  have hu_c2 : ContDiffOn ℝ 2 u (Icc a b) :=
    TauCeti.contDiffOn_Icc_of_continuous_jet (n := 2) (eqOn_refl u _) hc hd
  have hiter2 := TauCeti.eqOn_iteratedDerivWithin_Icc_of_continuous_jet hab
    (n := 2) (eqOn_refl u _) hc hd le_rfl
  refine ⟨hu_c2, fun x hx ↦ ?_⟩
  have hPx : P x ≠ 0 := hP_ne x hx
  have hm_div : m x / P x = derivWithin u (Icc a b) x :=
    mul_div_cancel_left₀ _ hPx
  have hx2 : iteratedDerivWithin 2 u (Icc a b) x =
      (Q x * u x - derivWithin P (Icc a b) x * derivWithin u (Icc a b) x) / P x := by
    simpa only [J, hm_div] using hiter2 hx
  rw [hx2, mul_div_cancel₀ _ hPx, sub_add_cancel]

/-- **Automatic `C²` regularity of Jacobi–Euler solutions.** On `[a, b]` (`a < b`), if `P` is `C¹`
and strictly positive and `Q` is continuous, every `IsJacobiSolOn P Q u (Icc a b)` solution is
twice continuously differentiable (`C²`) on `[a, b]`. -/
theorem contDiffOn_two_of_isJacobiSolOn {P Q u : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hP_c1 : ContDiffOn ℝ 1 P (Icc a b)) (hQ_cont : ContinuousOn Q (Icc a b))
    (hP_pos : ∀ x ∈ Icc a b, 0 < P x) (hu : IsJacobiSolOn P Q u (Icc a b)) :
    ContDiffOn ℝ 2 u (Icc a b) :=
  (jacobi_second_order_jet hab hP_c1 hQ_cont hP_pos hu).1

/-- **Expanded second-order characterization of Jacobi–Euler solutions.** On `[a, b]` (`a < b`)
with `P` of class `C¹` and strictly positive and `Q` continuous, `IsJacobiSolOn P Q u (Icc a b)`
holds if and only if `u` is `C²` on `[a, b]` and satisfies
`P x * u''(x) + P'(x) * u'(x) = Q x * u x` within `[a, b]` at every `x ∈ [a, b]`. -/
theorem isJacobiSolOn_Icc_iff_contDiffOn_two {P Q u : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hP_c1 : ContDiffOn ℝ 1 P (Icc a b)) (hQ_cont : ContinuousOn Q (Icc a b))
    (hP_pos : ∀ x ∈ Icc a b, 0 < P x) :
    IsJacobiSolOn P Q u (Icc a b) ↔
      ContDiffOn ℝ 2 u (Icc a b) ∧
        ∀ x ∈ Icc a b,
          P x * iteratedDerivWithin 2 u (Icc a b) x +
            derivWithin P (Icc a b) x * derivWithin u (Icc a b) x = Q x * u x := by
  constructor
  · exact jacobi_second_order_jet hab hP_c1 hQ_cont hP_pos
  · rintro ⟨hu_c2, heq⟩
    have hu_c1 : ContDiffOn ℝ 1 u (Icc a b) := hu_c2.of_le (by norm_num)
    have hu'_cont : ContinuousOn (derivWithin u (Icc a b)) (Icc a b) :=
      hu_c1.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
    have hu''_cont : ContinuousOn (iteratedDerivWithin 2 u (Icc a b)) (Icc a b) :=
      hu_c2.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc hab)
    have hdu'_ioo : ∀ x ∈ Ioo a b,
        HasDerivAt (derivWithin u (Icc a b)) (iteratedDerivWithin 2 u (Icc a b) x) x := by
      intro x hx
      simpa only [iteratedDerivWithin_one] using
        hu_c2.hasDerivAt_iteratedDerivWithin (k := 1) (by norm_num) (Icc_mem_nhds hx.1 hx.2)
    refine ⟨hu_c1, fun x hx ↦ ?_⟩
    have hdP := hasDerivWithinAt_of_contDiffOn_one hP_c1 hx
    have hdu' := TauCeti.hasDerivWithinAt_Icc_of_continuousOn hu'_cont hu''_cont hdu'_ioo hx
    refine (hdP.mul hdu').congr_deriv ?_
    linarith [heq x hx]

/-- **Logarithmic quasi-derivative Riccati reduction.** For any nonvanishing Jacobi–Euler solution
`u` on `[a, b]` (`a < b`) with `P` continuous and strictly positive on `[a, b]`, the quotient
`w(x) = -(P x * derivWithin u (Icc a b) x) / u x` solves the Riccati differential equation
`w'(x) = -Q(x) + (P(x))⁻¹ * w(x) ^ 2` within `[a, b]`. -/
theorem isRiccatiSolOn_neg_momentum_div {P Q u : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hP_cont : ContinuousOn P (Icc a b)) (hP_pos : ∀ x ∈ Icc a b, 0 < P x)
    (hu : IsJacobiSolOn P Q u (Icc a b)) (hu_ne : ∀ x ∈ Icc a b, u x ≠ 0) :
    ODE.IsRiccatiSolOn (-Q) 0 (fun x ↦ (P x)⁻¹)
      (fun x ↦ -(P x * derivWithin u (Icc a b) x) / u x) (Icc a b) := by
  have hsl := (isJacobiSolOn_Icc_iff_sturmLiouville hab hP_cont hP_pos).1 hu
  exact ODE.isRiccatiSolOn_neg_div_of_quasiDeriv
    (fun t ht ↦ hsl.ne_zero_weight ht) hu_ne
    (fun t ht ↦ hsl.hasDerivWithinAt_left ht)
    (fun t ht ↦ hsl.hasDerivWithinAt_right ht)

/-- **`C¹` regularity of the Riccati quotient `w = -P u' / u`.** When `P` is `C¹` and strictly
positive and `Q` is continuous on `[a, b]` (`a < b`), any nonvanishing Jacobi–Euler solution `u` on
`[a, b]` produces a `C¹` Riccati profile `x ↦ -(P x * derivWithin u (Icc a b) x) / u x` on
`[a, b]`. -/
theorem contDiffOn_one_neg_momentum_div {P Q u : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hP_c1 : ContDiffOn ℝ 1 P (Icc a b)) (hQ_cont : ContinuousOn Q (Icc a b))
    (hP_pos : ∀ x ∈ Icc a b, 0 < P x) (hu : IsJacobiSolOn P Q u (Icc a b))
    (hu_ne : ∀ x ∈ Icc a b, u x ≠ 0) :
    ContDiffOn ℝ 1 (fun x ↦ -(P x * derivWithin u (Icc a b) x) / u x) (Icc a b) := by
  have hu_c2 := contDiffOn_two_of_isJacobiSolOn hab hP_c1 hQ_cont hP_pos hu
  have hu'_c1 : ContDiffOn ℝ 1 (derivWithin u (Icc a b)) (Icc a b) :=
    hu_c2.derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
  exact (hP_c1.mul hu'_c1).neg.div hu.contDiffOn_one hu_ne

/-- **Integration-by-parts Green identity for the Jacobi–Euler operator on `[0, a]`.** For `0 < a`,
`P` and `Q` continuous on `[0, a]`, `u` solving `(P u')' = Q u` on `[0, a]`, and `v` of class `C¹`
on `[0, a]`, the bilinear Dirichlet–Jacobi integrand integrates to the boundary momentum pairing
`P a * u'(a) * v a - P 0 * u'(0) * v 0`. -/
theorem integral_jacobi_ibp {P Q u v : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hu : IsJacobiSolOn P Q u (Icc 0 a))
    (hP : ContinuousOn P (Icc 0 a)) (hQ : ContinuousOn Q (Icc 0 a))
    (hv : ContDiffOn ℝ 1 v (Icc 0 a)) :
    ∫ x in (0 : ℝ)..a,
      (P x * derivWithin u (Icc 0 a) x * derivWithin v (Icc 0 a) x + Q x * u x * v x) =
      P a * derivWithin u (Icc 0 a) a * v a - P 0 * derivWithin u (Icc 0 a) 0 * v 0 := by
  let F : ℝ → ℝ := fun x ↦ P x * derivWithin u (Icc 0 a) x * v x
  let f : ℝ → ℝ := fun x ↦
    P x * derivWithin u (Icc 0 a) x * derivWithin v (Icc 0 a) x + Q x * u x * v x
  have hu'_cont : ContinuousOn (derivWithin u (Icc 0 a)) (Icc 0 a) :=
    hu.contDiffOn_one.continuousOn_derivWithin (uniqueDiffOn_Icc ha) le_rfl
  have hv'_cont : ContinuousOn (derivWithin v (Icc 0 a)) (Icc 0 a) :=
    hv.continuousOn_derivWithin (uniqueDiffOn_Icc ha) le_rfl
  have hf_cont : ContinuousOn f (Icc 0 a) :=
    ((hP.mul hu'_cont).mul hv'_cont).add ((hQ.mul hu.continuousOn).mul hv.continuousOn)
  have hF_cont : ContinuousOn F (Icc 0 a) := (hP.mul hu'_cont).mul hv.continuousOn
  have hF_deriv : ∀ x ∈ Ioo 0 a, HasDerivAt F (f x) x := by
    intro x hx
    have hx_icc : x ∈ Icc 0 a := Ioo_subset_Icc_self hx
    have hnhds : Icc 0 a ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hm := (hu.hasDerivWithinAt_momentum hx_icc).hasDerivAt hnhds
    have hdv := (hasDerivWithinAt_of_contDiffOn_one hv hx_icc).hasDerivAt hnhds
    exact (hm.mul hdv).congr_deriv (by simp only [f]; ring)
  have hint : IntervalIntegrable f MeasureTheory.volume 0 a :=
    (hf_cont.mono (by rw [uIcc_of_le ha.le])).intervalIntegrable
  exact integral_eq_sub_of_hasDerivAt_of_le ha.le hF_cont hF_deriv hint

/-- **Zero quadratic energy of Dirichlet Jacobi–Euler solutions on `[0, a]`.** If `0 < a`, `P` and
`Q` are continuous on `[0, a]`, and `u` solves `(P u')' = Q u` on `[0, a]` with `u 0 = 0` and
`u a = 0`, then `∫ x in 0..a, (P x * u'(x) ^ 2 + Q x * u(x) ^ 2) = 0`. -/
theorem integral_jacobi_energy_eq_zero {P Q u : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hu : IsJacobiSolOn P Q u (Icc 0 a))
    (hP : ContinuousOn P (Icc 0 a)) (hQ : ContinuousOn Q (Icc 0 a))
    (hu₀ : u 0 = 0) (hua : u a = 0) :
    ∫ x in (0 : ℝ)..a, (P x * derivWithin u (Icc 0 a) x ^ 2 + Q x * u x ^ 2) = 0 := by
  have hibp := integral_jacobi_ibp ha hu hP hQ hu.contDiffOn_one
  rw [hu₀, hua, mul_zero, mul_zero, sub_self] at hibp
  refine Eq.trans (intervalIntegral.integral_congr fun x _ ↦ ?_) hibp
  ring

end BridgesAndRegularity

/-! ### 2. Global Phase-Space Initial-Value Problem on `[0, 1]` -/

section InitialValueProblem

/-- First-order phase-space linear generator `(ℝ × ℝ) →L[ℝ] (ℝ × ℝ)` for the Jacobi–Euler equation
`(P u')' = Q u`, sending `(z₁, z₂)` to `((P x)⁻¹ * z₂, Q x * z₁)`. -/
def jacobiGenerator (P Q : ℝ → ℝ) (x : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (P x)⁻¹ • (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) +
    Q x • (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- Definitional unfolding of `Arxiv241217166.jacobiGenerator`. -/
theorem jacobiGenerator_def (P Q : ℝ → ℝ) (x : ℝ) :
    jacobiGenerator P Q x =
      (P x)⁻¹ • (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) +
        Q x • (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) := by
  rfl

/-- Pointwise evaluation of `Arxiv241217166.jacobiGenerator` on a phase-space pair `z : ℝ × ℝ`. -/
@[simp, grind =]
theorem jacobiGenerator_apply (P Q : ℝ → ℝ) (x : ℝ) (z : ℝ × ℝ) :
    jacobiGenerator P Q x z = ((P x)⁻¹ * z.2, Q x * z.1) := by
  ext <;> simp [jacobiGenerator]

/-- Solution of the initial-value problem `(P u')' = Q u` on `[0, 1]` with initial conditions
`u(0) = u₀` and `u'(0) = u₁`, defined globally on `ℝ` as the first component of the left Dyson
propagator of `TauCeti.extendIcc 0 1 zero_le_one (jacobiGenerator P Q)` applied to
`(u₀, P 0 * u₁)`. -/
def jacobiIVPSol (P Q : ℝ → ℝ) (u₀ u₁ : ℝ) (x : ℝ) : ℝ :=
  (TauCeti.dysonSeriesLeft (TauCeti.extendIcc 0 1 zero_le_one (jacobiGenerator P Q)) x
    (u₀, P 0 * u₁)).1

/-- Definitional unfolding of `Arxiv241217166.jacobiIVPSol`. -/
theorem jacobiIVPSol_def (P Q : ℝ → ℝ) (u₀ u₁ : ℝ) (x : ℝ) :
    jacobiIVPSol P Q u₀ u₁ x =
      (TauCeti.dysonSeriesLeft (TauCeti.extendIcc 0 1 zero_le_one (jacobiGenerator P Q)) x
        (u₀, P 0 * u₁)).1 := by
  rfl

/-- At `x = 0`, `Arxiv241217166.jacobiIVPSol P Q u₀ u₁ 0` evaluates unconditionally to `u₀`. -/
@[simp, grind =]
theorem jacobiIVPSol_zero_right (P Q : ℝ → ℝ) (u₀ u₁ : ℝ) :
    jacobiIVPSol P Q u₀ u₁ 0 = u₀ := by
  simp [jacobiIVPSol_def]

/-- For zero initial data `(0, 0)`, `Arxiv241217166.jacobiIVPSol P Q 0 0` vanishes everywhere. -/
@[simp, grind =]
theorem jacobiIVPSol_zero_data (P Q : ℝ → ℝ) (x : ℝ) :
    jacobiIVPSol P Q 0 0 x = 0 := by
  have hz : ((0 : ℝ), P 0 * (0 : ℝ)) = 0 := by ext <;> simp
  rw [jacobiIVPSol_def, hz, map_zero, Prod.fst_zero]

/-- Additivity of `Arxiv241217166.jacobiIVPSol` with respect to the initial data `(u₀, u₁)`. -/
theorem jacobiIVPSol_add (P Q : ℝ → ℝ) (u₀ u₁ v₀ v₁ x : ℝ) :
    jacobiIVPSol P Q (u₀ + v₀) (u₁ + v₁) x =
      jacobiIVPSol P Q u₀ u₁ x + jacobiIVPSol P Q v₀ v₁ x := by
  have hinit : (u₀ + v₀, P 0 * (u₁ + v₁)) = (u₀, P 0 * u₁) + (v₀, P 0 * v₁) := by
    ext <;> simp [mul_add]
  rw [jacobiIVPSol_def, jacobiIVPSol_def, jacobiIVPSol_def, hinit, map_add, Prod.fst_add]

/-- Homogeneity of `Arxiv241217166.jacobiIVPSol` under scalar multiplication of `(u₀, u₁)`. -/
theorem jacobiIVPSol_const_mul (P Q : ℝ → ℝ) (c u₀ u₁ x : ℝ) :
    jacobiIVPSol P Q (c * u₀) (c * u₁) x = c * jacobiIVPSol P Q u₀ u₁ x := by
  have hinit : (c * u₀, P 0 * (c * u₁)) = c • (u₀, P 0 * u₁) := by
    ext <;> simp [mul_left_comm]
  rw [jacobiIVPSol_def, jacobiIVPSol_def, hinit, map_smul, Prod.smul_fst, smul_eq_mul]

/-- Superposition of `Arxiv241217166.jacobiIVPSol` under arbitrary linear combinations of initial
conditions. -/
theorem jacobiIVPSol_linear_comb (P Q : ℝ → ℝ) (c₁ c₂ u₀ u₁ v₀ v₁ x : ℝ) :
    jacobiIVPSol P Q (c₁ * u₀ + c₂ * v₀) (c₁ * u₁ + c₂ * v₁) x =
      c₁ * jacobiIVPSol P Q u₀ u₁ x + c₂ * jacobiIVPSol P Q v₀ v₁ x := by
  rw [jacobiIVPSol_add, jacobiIVPSol_const_mul, jacobiIVPSol_const_mul]

private lemma isSturmLiouvilleSolOn_jacobiIVPSol_pair {P Q : ℝ → ℝ}
    (hP_cont : ContinuousOn P (Icc 0 1)) (hQ_cont : ContinuousOn Q (Icc 0 1))
    (hP_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < P x) (u₀ u₁ : ℝ) :
    ODE.IsSturmLiouvilleSolOn P (-Q) (jacobiIVPSol P Q u₀ u₁)
      (fun x ↦
        (TauCeti.dysonSeriesLeft (TauCeti.extendIcc 0 1 zero_le_one (jacobiGenerator P Q)) x
          (u₀, P 0 * u₁)).2)
      (Icc 0 1) := by
  have hM_cont : ContinuousOn (jacobiGenerator P Q) (Icc 0 1) :=
    ((hP_cont.inv₀ fun x hx ↦ (hP_pos x hx).ne').smul continuousOn_const).add
      (hQ_cont.smul continuousOn_const)
  have hM_ext : Continuous (TauCeti.extendIcc 0 1 zero_le_one (jacobiGenerator P Q)) :=
    TauCeti.continuous_extendIcc_of_continuousOn zero_le_one hM_cont
  set Z : ℝ → ℝ × ℝ := fun x ↦
    TauCeti.dysonSeriesLeft (TauCeti.extendIcc 0 1 zero_le_one (jacobiGenerator P Q)) x
      (u₀, P 0 * u₁)
  rw [ODE.isSturmLiouvilleSolOn_iff]
  intro t ht
  have hdZ : HasDerivWithinAt Z (((P t)⁻¹ * (Z t).2, Q t * (Z t).1)) (Icc 0 1) t := by
    have hd := (TauCeti.hasDerivAt_dysonSeriesLeft_apply hM_ext (u₀, P 0 * u₁) t).hasDerivWithinAt
      (s := Icc 0 1)
    rw [TauCeti.extendIcc_of_mem zero_le_one _ ht, jacobiGenerator_apply] at hd
    exact hd
  have hd1 : HasDerivWithinAt (jacobiIVPSol P Q u₀ u₁) ((Z t).2 / P t) (Icc 0 1) t := by
    have h := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hdZ).congr_deriv
      (div_eq_inv_mul (Z t).2 (P t)).symm
    exact h.congr (fun x _ ↦ jacobiIVPSol_def P Q u₀ u₁ x) (jacobiIVPSol_def P Q u₀ u₁ t)
  have hd2 : HasDerivWithinAt (fun x ↦ (Z x).2) (-((-Q) t * jacobiIVPSol P Q u₀ u₁ t))
      (Icc 0 1) t := by
    have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hdZ
    refine (h.congr (fun _ _ ↦ rfl) rfl).congr_deriv ?_
    simp only [ContinuousLinearMap.coe_snd', Pi.neg_apply, neg_mul, neg_neg]
    rw [← jacobiIVPSol_def P Q u₀ u₁ t]
  exact ⟨hP_pos t ht, hd1, hd2⟩

/-- **Global existence on `[0, 1]` for the Jacobi–Euler initial-value problem.** When `P` and `Q`
are continuous on `[0, 1]` and `P` is strictly positive on `[0, 1]`, `jacobiIVPSol P Q u₀ u₁` solves
`IsJacobiSolOn P Q · (Icc 0 1)` for every choice of `(u₀, u₁)`. -/
theorem isJacobiSolOn_jacobiIVPSol {P Q : ℝ → ℝ}
    (hP_cont : ContinuousOn P (Icc 0 1)) (hQ_cont : ContinuousOn Q (Icc 0 1))
    (hP_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < P x) (u₀ u₁ : ℝ) :
    IsJacobiSolOn P Q (jacobiIVPSol P Q u₀ u₁) (Icc 0 1) :=
  (isJacobiSolOn_of_sturmLiouville zero_lt_one hP_cont
    (isSturmLiouvilleSolOn_jacobiIVPSol_pair hP_cont hQ_cont hP_pos u₀ u₁)).1

/-- **Initial derivative condition at `0` for `jacobiIVPSol`.** When `P` and `Q` are continuous on
`[0, 1]` and `P` is strictly positive on `[0, 1]`, the within-`[0, 1]` derivative
`derivWithin (jacobiIVPSol P Q u₀ u₁) (Icc 0 1) 0` equals `u₁`. -/
theorem derivWithin_jacobiIVPSol_zero {P Q : ℝ → ℝ}
    (hP_cont : ContinuousOn P (Icc 0 1)) (hQ_cont : ContinuousOn Q (Icc 0 1))
    (hP_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < P x) (u₀ u₁ : ℝ) :
    derivWithin (jacobiIVPSol P Q u₀ u₁) (Icc 0 1) 0 = u₁ := by
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have heq := (isJacobiSolOn_of_sturmLiouville zero_lt_one hP_cont
    (isSturmLiouvilleSolOn_jacobiIVPSol_pair hP_cont hQ_cont hP_pos u₀ u₁)).2 h0_mem
  simp only [TauCeti.dysonSeriesLeft_zero, one_apply_eq_self] at heq
  exact mul_left_cancel₀ (hP_pos 0 h0_mem).ne' heq.symm

/-- **`C²` regularity of `jacobiIVPSol` on `[0, 1]`.** When `P` is `C¹` and strictly positive on
`[0, 1]` and `Q` is continuous on `[0, 1]`, `jacobiIVPSol P Q u₀ u₁` is `C²` on `[0, 1]`. -/
theorem contDiffOn_two_jacobiIVPSol {P Q : ℝ → ℝ}
    (hP_c1 : ContDiffOn ℝ 1 P (Icc 0 1)) (hQ_cont : ContinuousOn Q (Icc 0 1))
    (hP_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < P x) (u₀ u₁ : ℝ) :
    ContDiffOn ℝ 2 (jacobiIVPSol P Q u₀ u₁) (Icc 0 1) :=
  contDiffOn_two_of_isJacobiSolOn zero_lt_one hP_c1 hQ_cont hP_pos
    (isJacobiSolOn_jacobiIVPSol hP_c1.continuousOn hQ_cont hP_pos u₀ u₁)

/-- **Cauchy uniqueness on `[0, a]` (`a ∈ (0, 1]`) for the Jacobi–Euler initial-value problem.**
Any solution `u` of `IsJacobiSolOn P Q u (Icc 0 a)` with `u 0 = u₀` and
`derivWithin u (Icc 0 a) 0 = u₁` agrees with `jacobiIVPSol P Q u₀ u₁` across `[0, a]`. -/
theorem eqOn_jacobiIVPSol_of_isJacobiSolOn {P Q u : ℝ → ℝ} {a u₀ u₁ : ℝ}
    (hP_cont : ContinuousOn P (Icc 0 1)) (hQ_cont : ContinuousOn Q (Icc 0 1))
    (hP_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < P x) (ha : a ∈ Ioc (0 : ℝ) 1)
    (hu : IsJacobiSolOn P Q u (Icc 0 a)) (hu₀ : u 0 = u₀)
    (hu₁ : derivWithin u (Icc 0 a) 0 = u₁) :
    EqOn u (jacobiIVPSol P Q u₀ u₁) (Icc 0 a) := by
  have hsub : Icc 0 a ⊆ Icc 0 1 := Icc_subset_Icc_right ha.2
  have h0_mem : (0 : ℝ) ∈ Icc 0 a := left_mem_Icc.2 ha.1.le
  set v : ℝ → ℝ := jacobiIVPSol P Q u₀ u₁
  have hv_01 : IsJacobiSolOn P Q v (Icc 0 1) :=
    isJacobiSolOn_jacobiIVPSol hP_cont hQ_cont hP_pos u₀ u₁
  have hv_0a : IsJacobiSolOn P Q v (Icc 0 a) := hv_01.mono_Icc ha.1 hsub
  have hv₁ : derivWithin v (Icc 0 a) 0 = u₁ := by
    rw [← derivWithin_Icc_eqOn_of_contDiffOn hv_01.contDiffOn_one ha.1 hsub h0_mem]
    exact derivWithin_jacobiIVPSol_zero hP_cont hQ_cont hP_pos u₀ u₁
  have hP_0a : ContinuousOn P (Icc 0 a) := hP_cont.mono hsub
  have hP_pos_0a : ∀ x ∈ Icc 0 a, 0 < P x := fun x hx ↦ hP_pos x (hsub hx)
  have hsl_u := (isJacobiSolOn_Icc_iff_sturmLiouville ha.1 hP_0a hP_pos_0a).1 hu
  have hsl_v := (isJacobiSolOn_Icc_iff_sturmLiouville ha.1 hP_0a hP_pos_0a).1 hv_0a
  have huniq := ODE.eq_on_Icc_of_isSturmLiouvilleSolOn hP_0a (hQ_cont.mono hsub).neg hsl_u hsl_v
    h0_mem (by simp [v, hu₀]) (by rw [hu₁, hv₁])
  exact fun x hx ↦ (huniq x hx).1

/-- **Existence and uniqueness on `[0, 1]` for the Jacobi–Euler initial-value problem.** Under
continuous `P, Q` and strictly positive `P` on `[0, 1]`, for every `(u₀, u₁) ∈ ℝ × ℝ` there exists
a solution `u` on `[0, 1]` with `u 0 = u₀` and `derivWithin u (Icc 0 1) 0 = u₁`, unique up to
`EqOn` on `[0, 1]`. -/
theorem existsUnique_jacobiIVP_Icc {P Q : ℝ → ℝ}
    (hP_cont : ContinuousOn P (Icc 0 1)) (hQ_cont : ContinuousOn Q (Icc 0 1))
    (hP_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < P x) (u₀ u₁ : ℝ) :
    ∃ u : ℝ → ℝ,
      (IsJacobiSolOn P Q u (Icc 0 1) ∧ u 0 = u₀ ∧ derivWithin u (Icc 0 1) 0 = u₁) ∧
      ∀ v : ℝ → ℝ,
        IsJacobiSolOn P Q v (Icc 0 1) → v 0 = u₀ → derivWithin v (Icc 0 1) 0 = u₁ →
          EqOn v u (Icc 0 1) :=
  ⟨jacobiIVPSol P Q u₀ u₁,
    ⟨isJacobiSolOn_jacobiIVPSol hP_cont hQ_cont hP_pos u₀ u₁,
      jacobiIVPSol_zero_right P Q u₀ u₁,
      derivWithin_jacobiIVPSol_zero hP_cont hQ_cont hP_pos u₀ u₁⟩,
    fun _ hv hv₀ hv₁ ↦
      eqOn_jacobiIVPSol_of_isJacobiSolOn hP_cont hQ_cont hP_pos (right_mem_Ioc.2 zero_lt_one)
        hv hv₀ hv₁⟩

end InitialValueProblem

/-! ### 3. Conjugate Points and Constant-Coefficient Oscillator Benchmarks -/

section ConjugatePoints

/-- A point `a` is **conjugate to `0`** on `(0, 1]` for the Jacobi–Euler equation `(P u')' = Q u`
if `a ∈ (0, 1]` and there exists a solution `u` on `[0, a]` vanishing at `0` and `a` that is not
identically zero on `[0, a]`. -/
def IsConjugateToZero (P Q : ℝ → ℝ) (a : ℝ) : Prop :=
  a ∈ Ioc (0 : ℝ) 1 ∧
    ∃ u : ℝ → ℝ, IsJacobiSolOn P Q u (Icc 0 a) ∧ u 0 = 0 ∧ u a = 0 ∧ ¬ EqOn u 0 (Icc 0 a)

/-- Definitional unfolding of `Arxiv241217166.IsConjugateToZero`. -/
theorem isConjugateToZero_def (P Q : ℝ → ℝ) (a : ℝ) :
    IsConjugateToZero P Q a =
      (a ∈ Ioc (0 : ℝ) 1 ∧
        ∃ u : ℝ → ℝ, IsJacobiSolOn P Q u (Icc 0 a) ∧ u 0 = 0 ∧ u a = 0 ∧ ¬ EqOn u 0 (Icc 0 a)) := by
  rfl

/-- Characterization of `Arxiv241217166.IsConjugateToZero` by existence of a nontrivial Dirichlet
Jacobi–Euler eigenmode on `[0, a]`. -/
@[grind =]
theorem isConjugateToZero_iff {P Q : ℝ → ℝ} {a : ℝ} :
    IsConjugateToZero P Q a ↔
      a ∈ Ioc (0 : ℝ) 1 ∧
        ∃ u : ℝ → ℝ, IsJacobiSolOn P Q u (Icc 0 a) ∧ u 0 = 0 ∧ u a = 0 ∧ ¬ EqOn u 0 (Icc 0 a) := by
  rfl

/-- For `a ∈ (0, 1]`, non-conjugacy `¬ IsConjugateToZero P Q a` holds if and only if every
Jacobi–Euler solution on `[0, a]` vanishing at `0` and `a` vanishes identically on `[0, a]`. -/
theorem not_isConjugateToZero_iff {P Q : ℝ → ℝ} {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) :
    ¬ IsConjugateToZero P Q a ↔
      ∀ u : ℝ → ℝ, IsJacobiSolOn P Q u (Icc 0 a) → u 0 = 0 → u a = 0 → EqOn u 0 (Icc 0 a) := by
  rw [isConjugateToZero_iff]
  push Not
  exact ⟨fun h u hu hu0 hua ↦ h ha u hu hu0 hua, fun h _ u hu hu0 hua ↦ h u hu hu0 hua⟩

/-- **Equivalence of local `[0, a]` and global `[0, 1]` conjugate-point witnesses.** Under
continuous `P, Q` and strictly positive `P` on `[0, 1]`, `a` is conjugate to `0` if and only if
`a ∈ (0, 1]` and some global Jacobi–Euler solution on `[0, 1]` vanishes at `0` and `a` without
vanishing identically on `[0, a]`. -/
theorem isConjugateToZero_iff_global {P Q : ℝ → ℝ} {a : ℝ}
    (hP_cont : ContinuousOn P (Icc 0 1)) (hQ_cont : ContinuousOn Q (Icc 0 1))
    (hP_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < P x) :
    IsConjugateToZero P Q a ↔
      a ∈ Ioc (0 : ℝ) 1 ∧
        ∃ u : ℝ → ℝ, IsJacobiSolOn P Q u (Icc 0 1) ∧ u 0 = 0 ∧ u a = 0 ∧ ¬ EqOn u 0 (Icc 0 a) := by
  constructor
  · rintro ⟨ha, u, hu, hu0, hua, hune⟩
    let u₁ : ℝ := derivWithin u (Icc 0 a) 0
    let U : ℝ → ℝ := jacobiIVPSol P Q 0 u₁
    have hEq : EqOn u U (Icc 0 a) :=
      eqOn_jacobiIVPSol_of_isJacobiSolOn hP_cont hQ_cont hP_pos ha hu hu0 rfl
    have ha_mem : a ∈ Icc 0 a := right_mem_Icc.2 ha.1.le
    refine ⟨ha, U, isJacobiSolOn_jacobiIVPSol hP_cont hQ_cont hP_pos 0 u₁,
      jacobiIVPSol_zero_right P Q 0 u₁, ?_, ?_⟩
    · rw [← hEq ha_mem, hua]
    · exact fun hU0 ↦ hune (hEq.trans hU0)
  · rintro ⟨ha, u, hu, hu0, hua, hune⟩
    exact ⟨ha, u, hu.mono_Icc ha.1 (Icc_subset_Icc_right ha.2), hu0, hua, hune⟩

/-- **Shooting characterization of conjugate points.** Under continuous `P, Q` and strictly positive
`P` on `[0, 1]`, a point `a` is conjugate to `0` if and only if `a ∈ (0, 1]` and the normalized
initial-value solution `jacobiIVPSol P Q 0 1` vanishes at `a`. -/
theorem isConjugateToZero_iff_jacobiIVPSol_eq_zero {P Q : ℝ → ℝ} {a : ℝ}
    (hP_cont : ContinuousOn P (Icc 0 1)) (hQ_cont : ContinuousOn Q (Icc 0 1))
    (hP_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < P x) :
    IsConjugateToZero P Q a ↔ a ∈ Ioc (0 : ℝ) 1 ∧ jacobiIVPSol P Q 0 1 a = 0 := by
  constructor
  · rintro ⟨ha, u, hu, hu0, hua, hune⟩
    set c : ℝ := derivWithin u (Icc 0 a) 0
    have hEq : EqOn u (jacobiIVPSol P Q 0 c) (Icc 0 a) :=
      eqOn_jacobiIVPSol_of_isJacobiSolOn hP_cont hQ_cont hP_pos ha hu hu0 rfl
    have hscale : ∀ x, jacobiIVPSol P Q 0 c x = c * jacobiIVPSol P Q 0 1 x := fun x ↦ by
      simpa only [mul_zero, mul_one] using jacobiIVPSol_const_mul P Q c 0 1 x
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hune
      intro x hx
      rw [hEq hx, hscale x, hc0, zero_mul, Pi.zero_apply]
    have ha_mem : a ∈ Icc 0 a := right_mem_Icc.2 ha.1.le
    have hmul_zero : c * jacobiIVPSol P Q 0 1 a = 0 := by
      rw [← hscale a, ← hEq ha_mem, hua]
    exact ⟨ha, (mul_eq_zero.1 hmul_zero).resolve_left hc_ne⟩
  · rintro ⟨ha, hzero⟩
    let u : ℝ → ℝ := jacobiIVPSol P Q 0 1
    have hu_01 : IsJacobiSolOn P Q u (Icc 0 1) :=
      isJacobiSolOn_jacobiIVPSol hP_cont hQ_cont hP_pos 0 1
    have hsub : Icc 0 a ⊆ Icc 0 1 := Icc_subset_Icc_right ha.2
    have h0_mem : (0 : ℝ) ∈ Icc 0 a := left_mem_Icc.2 ha.1.le
    refine ⟨ha, u, hu_01.mono_Icc ha.1 hsub, jacobiIVPSol_zero_right P Q 0 1, hzero, ?_⟩
    intro hEq0
    have hd_zero : derivWithin u (Icc 0 a) 0 = 0 :=
      ((hasDerivWithinAt_const (0 : ℝ) (Icc 0 a) (0 : ℝ)).congr hEq0 (hEq0 h0_mem)).derivWithin
        (uniqueDiffOn_Icc ha.1 0 h0_mem)
    have hd_one : derivWithin u (Icc 0 a) 0 = 1 := by
      rw [← derivWithin_Icc_eqOn_of_contDiffOn hu_01.contDiffOn_one ha.1 hsub h0_mem]
      exact derivWithin_jacobiIVPSol_zero hP_cont hQ_cont hP_pos 0 1
    exact one_ne_zero (hd_one.symm.trans hd_zero)

/-- **Closed-form harmonic oscillator IVP trajectory on `[0, 1]`.** For constant coefficients
`P = 1` and `Q = -(ω ^ 2)` with `ω ≠ 0`, `jacobiIVPSol (fun _ ↦ 1) (fun _ ↦ -(ω ^ 2)) 0 1` agrees
on `[0, 1]` with `x ↦ Real.sin (ω * x) / ω`. -/
theorem jacobiIVPSol_const_oscillator {ω : ℝ} (hω : ω ≠ 0) :
    EqOn (jacobiIVPSol (fun _ ↦ 1) (fun _ ↦ -(ω ^ 2)) 0 1)
      (fun x ↦ Real.sin (ω * x) / ω) (Icc 0 1) := by
  let u : ℝ → ℝ := fun x ↦ Real.sin (ω * x) / ω
  have hlin : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ ω * t) ω x := fun x ↦ by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul ω
  have hdu : ∀ x : ℝ, HasDerivAt u (Real.cos (ω * x)) x := fun x ↦ by
    refine ((Real.hasDerivAt_sin (ω * x)).comp x (hlin x) |>.div_const ω).congr_deriv ?_
    exact mul_div_cancel_right₀ _ hω
  have hdu_within : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin u (Icc 0 1) t = Real.cos (ω * t) :=
    fun t ht ↦ (hdu t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  have hu_c1 : ContDiffOn ℝ 1 u (Icc 0 1) := by
    have hcont : ContDiff ℝ 1 u :=
      ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const ω)
    exact hcont.contDiffOn
  have hu_sol : IsJacobiSolOn (fun _ ↦ 1) (fun _ ↦ -(ω ^ 2)) u (Icc 0 1) := by
    refine ⟨hu_c1, fun x hx ↦ ?_⟩
    have hdcos : HasDerivWithinAt (fun t ↦ Real.cos (ω * t)) (-(ω ^ 2) * u x) (Icc 0 1) x := by
      refine ((Real.hasDerivAt_cos (ω * x)).comp x (hlin x)).hasDerivWithinAt.congr_deriv ?_
      simp only [u]; field_simp [hω]
    have hmom : EqOn (fun t ↦ (1 : ℝ) * derivWithin u (Icc 0 1) t)
        (fun t ↦ Real.cos (ω * t)) (Icc 0 1) := fun t ht ↦ by
      dsimp only
      rw [one_mul, hdu_within t ht]
    exact hdcos.congr hmom (hmom hx)
  have hu0 : u 0 = 0 := by simp [u]
  have hu1 : derivWithin u (Icc 0 1) 0 = 1 := by
    rw [hdu_within 0 (left_mem_Icc.2 zero_le_one), mul_zero, Real.cos_zero]
  exact (eqOn_jacobiIVPSol_of_isJacobiSolOn continuousOn_const continuousOn_const
    (fun _ _ ↦ zero_lt_one) (right_mem_Ioc.2 zero_lt_one) hu_sol hu0 hu1).symm

/-- Positive benchmark for `IsConjugateToZero`: for the harmonic oscillator `P = 1`, `Q = -π²`, the
right endpoint `a = 1` is conjugate to `0`. -/
theorem isConjugateToZero_const_oscillator_pi :
    IsConjugateToZero (fun _ ↦ 1) (fun _ ↦ -(Real.pi ^ 2)) 1 := by
  rw [isConjugateToZero_iff_jacobiIVPSol_eq_zero continuousOn_const continuousOn_const
    (fun _ _ ↦ zero_lt_one)]
  refine ⟨right_mem_Ioc.2 zero_lt_one, ?_⟩
  have hval := jacobiIVPSol_const_oscillator Real.pi_ne_zero (right_mem_Icc.2 zero_le_one)
  dsimp only at hval
  rw [hval, mul_one, Real.sin_pi, zero_div]

/-- Negative benchmark for `IsConjugateToZero`: for `0 < ω < π`, the harmonic oscillator `P = 1`,
`Q = -ω²` has no points `a ∈ (0, 1]` conjugate to `0`. -/
theorem not_isConjugateToZero_const_oscillator_of_lt_pi {ω : ℝ} (hω_pos : 0 < ω)
    (hω_lt : ω < Real.pi) {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) :
    ¬ IsConjugateToZero (fun _ ↦ 1) (fun _ ↦ -(ω ^ 2)) a := by
  rw [isConjugateToZero_iff_jacobiIVPSol_eq_zero continuousOn_const continuousOn_const
    (fun _ _ ↦ zero_lt_one)]
  rintro ⟨_, hzero⟩
  have hval := jacobiIVPSol_const_oscillator hω_pos.ne' (Ioc_subset_Icc_self ha)
  dsimp only at hval
  rw [hval] at hzero
  have hsin_pos : 0 < Real.sin (ω * a) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hω_pos ha.1)
      ((mul_le_of_le_one_right hω_pos.le ha.2).trans_lt hω_lt)
  exact (div_pos hsin_pos hω_pos).ne' hzero

end ConjugatePoints

end Papers.arxiv_2412_17166
