module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Arjun Vijaywargiya, Guosheng Fu,
Stanley Osher, and Wuchen Li, "Efficient Computation of Mean field Control based
Barycenters from Reaction-Diffusion Systems", arXiv:2404.01586 (v1),
https://arxiv.org/abs/2404.01586v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_01586.BarycenterCriticalSufficiency

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Critical-Point Necessity and Full PDE Characterization for MFC Barycenters

Formalizes the necessity direction and full equivalence of Proposition 2.1 (`arXiv:2404.01586v1`,
Section 2.4): on any nondegenerate spacetime box `[0, T] × boxDomain a b` (`0 < T`, `a < b`), a
positive `C¹` configuration `(ρ, m, s, ϱ, φ)` with `C²` spatial slices `φ i t` is a first-order
critical point of `mfcLagrangianBox` if and only if it solves `IsMFCBarycenterSolutionBox`. All
declarations depend only on standard Lean axioms.

## Main declarations

* `isLagrangianCriticalPointBox_iff_isMFCBarycenterSolutionBox`: full equivalence between
  variational criticality `IsLagrangianCriticalPointBox` and the coupled MFC barycenter PDE
  system `IsMFCBarycenterSolutionBox`.

## Source correspondence

* `arXiv:2404.01586v1`, Section 2.4, Proposition 2.1 (`\label{prop21}`, necessity and
  equivalence): `isLagrangianCriticalPointBox_iff_isMFCBarycenterSolutionBox`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01586

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

private theorem cont_uncurry_dt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F → ℝ} (hg : ContDiff ℝ 1 (Function.uncurry g)) :
    Continuous (Function.uncurry fun t x ↦ deriv (fun s ↦ g s x) t) := by
  have heq : (Function.uncurry fun t x ↦ deriv (fun s ↦ g s x) t) =
      fun p : ℝ × F ↦ fderiv ℝ (Function.uncurry g) p (1, 0) := by
    ext ⟨t, x⟩
    exact (((hg.differentiable one_ne_zero (t, x)).hasFDerivAt).comp_hasDerivAt t
      (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x))).deriv
  exact heq ▸ (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuousOn_deriv_of_contDiffOn {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) : ContinuousOn (deriv f) U :=
  (hf.derivWithin hU.uniqueDiffOn (m := 0) (by norm_num)).continuousOn.congr
    fun _ hx ↦ (derivWithin_of_isOpen hU hx).symm

/-- **Critical-Point Characterization**: on a nondegenerate
spacetime box `[0, T] × boxDomain a b` (`0 < T`, `a < b`), a `C¹` positive-density tuple
`(ρ, m, s, ϱ, φ)` with `C²` spatial slices `φ i t` is a first-order critical point of
`mfcLagrangianBox` if and only if it satisfies the MFC barycenter PDE system
`IsMFCBarycenterSolutionBox`. -/
theorem isLagrangianCriticalPointBox_iff_isMFCBarycenterSolutionBox {d N : ℕ} {T : ℝ}
    {a b : Fin d → ℝ} (hT : 0 < T) (hab : ∀ j, a j < b j)
    {V₁ : Fin N → ℝ → ℝ} {V₂ : Fin N → ℝ → ℝ → ℝ} {F : Fin N → ℝ → ℝ}
    (hV₁ : ∀ i, ContDiffOn ℝ 1 (V₁ i) (Set.Ioi 0))
    (hV₂ : ∀ i, ContDiffOn ℝ 1 (Function.uncurry (V₂ i)) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hF : ∀ i, ContDiffOn ℝ 1 (F i) (Set.Ioi 0))
    {ρ₀ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hρ₀ : ∀ i, ContinuousOn (ρ₀ i) (boxDomain a b))
    {ρ m s ϱ φ}
    (hρ : ∀ i, ContDiff ℝ 1 (Function.uncurry (ρ i)))
    (hm : ∀ i, ContDiff ℝ 1 (Function.uncurry (m i)))
    (hs : ∀ i, Continuous (Function.uncurry (s i)))
    (hϱ : ContinuousOn ϱ (boxDomain a b)) (hφ : ∀ i, ContDiff ℝ 1 (Function.uncurry (φ i)))
    (hφ2 : ∀ i, ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (φ i t))
    (hρ_pos : ∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b, 0 < ρ i t x)
    (hV₁p : ∀ i, ∀ r > 0, 0 < V₁ i r) (hV₂p : ∀ i, ∀ r₁ > 0, ∀ r₂ > 0, 0 < V₂ i r₁ r₂) :
    IsLagrangianCriticalPointBox T a b V₁ V₂ F ρ₀ ρ m s ϱ φ ↔
      IsMFCBarycenterSolutionBox T a b V₁ V₂ F ρ₀ ρ m s ϱ φ := by
  refine ⟨fun hcrit ↦ ?_,
    isLagrangianCriticalPointBox_of_isMFCBarycenterSolutionBox hT.le (fun j ↦ (hab j).le)
      hV₁ hV₂ hF hρ₀ hρ hm hs hϱ hφ hρ_pos hV₁p hV₂p⟩
  let K := Set.Icc 0 T ×ˢ boxDomain a b
  have hvar {δρ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
      {δm : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
      {δs : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {δϱ : EuclideanSpace ℝ (Fin d) → ℝ}
      {δφ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
      (hδρ : ∀ i, ContDiff ℝ 1 (Function.uncurry (δρ i)))
      (hδm : ∀ i, ContDiff ℝ 1 (Function.uncurry (δm i)))
      (hδs : ∀ i, ContDiff ℝ 1 (Function.uncurry (δs i)))
      (hδϱ : ContDiff ℝ 1 δϱ) (hδφ : ∀ i, ContDiff ℝ 1 (Function.uncurry (δφ i))) :=
    (hasDerivAt_mfcLagrangianBox_variation hV₁ hV₂ hF hρ₀ hρ hm hs hϱ hφ hρ_pos
      (fun i t ht x hx ↦ hV₁p i _ (hρ_pos i t ht x hx))
      (fun i t ht x hx ↦ hV₂p i _ (hρ_pos i t ht x hx) _ (hρ_pos (cycNext i) t ht x hx))
      (fun i ↦ (hδρ i).continuous) (fun i ↦ (hδm i).continuous) (fun i ↦ (hδs i).continuous)
      hδϱ.continuous.continuousOn hδφ).unique
      ((isLagrangianCriticalPointBox_iff.mp hcrit) δρ δm δs δϱ δφ hδρ hδm hδs hδϱ hδφ)
  have hm_const (i₀ : Fin N) : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b,
      (V₁ i₀ (ρ i₀ t x))⁻¹ • m i₀ t x = euclidGrad (φ i₀ t) x := by
    intro t ht x hx; ext j₀; rw [← sub_eq_zero]
    have hg : ContinuousOn (Function.uncurry fun t x ↦
        ((V₁ i₀ (ρ i₀ t x))⁻¹ • m i₀ t x - euclidGrad (φ i₀ t) x) j₀) K := by
      have hv₁c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ V₁ i₀ (ρ i₀ p.1 p.2)) K :=
        (hV₁ i₀).continuousOn.comp (hρ i₀).continuous.continuousOn
          fun p (hp : p ∈ K) ↦ hρ_pos i₀ p.1 hp.1 p.2 hp.2
      exact (EuclideanSpace.proj j₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.continuousOn.comp
        (((hv₁c.inv₀ fun p (hp : p ∈ K) ↦
          (hV₁p i₀ _ (hρ_pos i₀ p.1 hp.1 p.2 hp.2)).ne').smul
          (hm i₀).continuous.continuousOn).sub (cont_uncurry_grad (hφ i₀)).continuousOn)
        fun _ _ ↦ Set.mem_univ _
    refine eq_zero_of_spacetimeBoxIntegral_bump_eq_zero hT hab hg (fun ψ hψ _ _ ↦ ?_) t ht x hx
    let δm : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun i t x ↦ if i = i₀ then ψ t x • EuclideanSpace.single j₀ 1 else 0
    have hδm : ∀ i, ContDiff ℝ 1 (Function.uncurry (δm i)) := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi
        have heq : Function.uncurry (δm i) =
            fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ψ p.1 p.2 • EuclideanSpace.single j₀ 1 := by
          ext ⟨t, x⟩ j; simp [δm]
        rw [heq]; exact hψ.smul contDiff_const
      · have heq : Function.uncurry (δm i) = 0 := by ext ⟨t, x⟩ j; simp [δm, hi]
        rw [heq]; exact contDiff_const
    have hd := hvar (δρ := fun _ _ _ ↦ 0) (δm := δm) (δs := fun _ _ _ ↦ 0)
      (δϱ := fun _ ↦ 0) (δφ := fun _ _ _ ↦ 0) (fun _ ↦ contDiff_const) hδm
      (fun _ ↦ contDiff_const) contDiff_const (fun _ ↦ contDiff_const)
    have hzero_op (i : Fin N) (t' : ℝ) (x' : EuclideanSpace ℝ (Fin d)) :
        mfcDualOp (fun _ _ _ ↦ (0 : ℝ)) i t' x' = (0, 0, 0) := by simp [mfcDualOp_apply]
    simp only [hzero_op, zero_mul, mul_zero, inner_zero_right, sub_zero, add_zero,
      spacetimeBoxIntegral_def, sliceBoxPairing_def, integral_zero, Finset.sum_const_zero] at hd
    rw [Finset.sum_eq_single i₀
      (fun i _ hi ↦ by
        refine setIntegral_eq_zero_of_forall_eq_zero fun t' _ ↦
          setIntegral_eq_zero_of_forall_eq_zero fun x' _ ↦ ?_
        simp [δm, hi])
      (fun hmem ↦ False.elim (hmem (Finset.mem_univ i₀)))] at hd
    rw [spacetimeBoxIntegral_def]
    refine (setIntegral_congr_fun measurableSet_Icc fun t' _ ↦
      setIntegral_congr_fun (measurableSet_boxDomain a b) fun x' _ ↦ ?_).trans hd
    simp [δm, real_inner_smul_right, EuclideanSpace.inner_single_right, mul_comm]
  have hs_const (i₀ : Fin N) : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b,
      s i₀ t x / V₂ i₀ (ρ i₀ t x) (ρ (cycNext i₀) t x) = cycDiff (fun j ↦ φ j t x) i₀ := by
    intro t ht x hx; rw [← sub_eq_zero]
    have hg : ContinuousOn (Function.uncurry fun t x ↦
        s i₀ t x / V₂ i₀ (ρ i₀ t x) (ρ (cycNext i₀) t x) - cycDiff (fun j ↦ φ j t x) i₀) K := by
      have hv₂c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          V₂ i₀ (ρ i₀ p.1 p.2) (ρ (cycNext i₀) p.1 p.2)) K :=
        (hV₂ i₀).continuousOn.comp
          ((hρ i₀).continuous.prodMk (hρ (cycNext i₀)).continuous).continuousOn
          fun p (hp : p ∈ K) ↦ ⟨hρ_pos i₀ p.1 hp.1 p.2 hp.2, hρ_pos (cycNext i₀) p.1 hp.1 p.2 hp.2⟩
      have hcd : Continuous (Function.uncurry fun t x ↦ cycDiff (fun j ↦ φ j t x) i₀) :=
        (show (Function.uncurry fun t x ↦ cycDiff (fun j ↦ φ j t x) i₀) =
          fun p ↦ φ i₀ p.1 p.2 - φ (cycNext i₀) p.1 p.2 from by ext ⟨t, x⟩; simp) ▸
            (hφ i₀).continuous.sub (hφ (cycNext i₀)).continuous
      exact ((hs i₀).continuousOn.div hv₂c fun p (hp : p ∈ K) ↦
        (hV₂p i₀ _ (hρ_pos i₀ p.1 hp.1 p.2 hp.2) _
          (hρ_pos (cycNext i₀) p.1 hp.1 p.2 hp.2)).ne').sub hcd.continuousOn
    refine eq_zero_of_spacetimeBoxIntegral_bump_eq_zero hT hab hg (fun ψ hψ _ _ ↦ ?_) t ht x hx
    let δs : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun i t x ↦ if i = i₀ then ψ t x else 0
    have hδs : ∀ i, ContDiff ℝ 1 (Function.uncurry (δs i)) := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi
        have heq : Function.uncurry (δs i) = Function.uncurry ψ := by ext ⟨t, x⟩; simp [δs]
        rw [heq]; exact hψ
      · have heq : Function.uncurry (δs i) = 0 := by ext ⟨t, x⟩; simp [δs, hi]
        rw [heq]; exact contDiff_const
    have hd := hvar (δρ := fun _ _ _ ↦ 0) (δm := fun _ _ _ ↦ 0) (δs := δs)
      (δϱ := fun _ ↦ 0) (δφ := fun _ _ _ ↦ 0) (fun _ ↦ contDiff_const) (fun _ ↦ contDiff_const)
      hδs contDiff_const (fun _ ↦ contDiff_const)
    have hzero_op (i : Fin N) (t' : ℝ) (x' : EuclideanSpace ℝ (Fin d)) :
        mfcDualOp (fun _ _ _ ↦ (0 : ℝ)) i t' x' = (0, 0, 0) := by simp [mfcDualOp_apply]
    simp only [hzero_op, zero_mul, mul_zero, inner_zero_right, zero_add, sub_zero, add_zero,
      spacetimeBoxIntegral_def, sliceBoxPairing_def, integral_zero, Finset.sum_const_zero] at hd
    rw [Finset.sum_eq_single i₀
      (fun i _ hi ↦ by
        refine setIntegral_eq_zero_of_forall_eq_zero fun t' _ ↦
          setIntegral_eq_zero_of_forall_eq_zero fun x' _ ↦ ?_
        simp [δs, hi])
      (fun hmem ↦ False.elim (hmem (Finset.mem_univ i₀)))] at hd
    rw [spacetimeBoxIntegral_def]
    refine (setIntegral_congr_fun measurableSet_Icc fun t' _ ↦
      setIntegral_congr_fun (measurableSet_boxDomain a b) fun x' _ ↦ ?_).trans hd
    simp [δs]
  have hterm_φ : ∀ x ∈ boxDomain a b, ∑ i : Fin N, φ i T x = 0 := by
    have hg : ContinuousOn (fun x ↦ ∑ i : Fin N, φ i T x) (boxDomain a b) :=
      continuousOn_finsetSum Finset.univ fun i _ ↦
        ((hφ i).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    refine eq_zero_of_sliceBoxPairing_bump_eq_zero hab hg fun χ hχ _ ↦ ?_
    have hd := hvar (δρ := fun _ _ _ ↦ 0) (δm := fun _ _ _ ↦ 0) (δs := fun _ _ _ ↦ 0)
      (δϱ := χ) (δφ := fun _ _ _ ↦ 0) (fun _ ↦ contDiff_const) (fun _ ↦ contDiff_const)
      (fun _ ↦ contDiff_const) hχ (fun _ ↦ contDiff_const)
    have hzero_op (i : Fin N) (t' : ℝ) (x' : EuclideanSpace ℝ (Fin d)) :
        mfcDualOp (fun _ _ _ ↦ (0 : ℝ)) i t' x' = (0, 0, 0) := by simp [mfcDualOp_apply]
    simp only [hzero_op, mul_zero, inner_zero_right, zero_add, sub_zero, add_zero,
      spacetimeBoxIntegral_def, sliceBoxPairing_def, integral_zero, Finset.sum_const_zero] at hd
    rw [sliceBoxPairing_comm, sliceBoxPairing_def]; exact hd
  have hhjb (i₀ : Fin N) : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b,
      deriv (fun τ ↦ φ i₀ τ x) t +
        (1 / 2) * ‖euclidGrad (φ i₀ t) x‖ ^ 2 * deriv (V₁ i₀) (ρ i₀ t x) +
        (1 / 2) * (cycDiff (fun j ↦ φ j t x) i₀) ^ 2 *
          deriv (fun r ↦ V₂ i₀ r (ρ (cycNext i₀) t x)) (ρ i₀ t x) +
        (1 / 2) * (cycDiff (fun j ↦ φ j t x) (cycPrev i₀)) ^ 2 *
          deriv (fun r ↦ V₂ (cycPrev i₀) (ρ (cycPrev i₀) t x) r) (ρ i₀ t x) +
        deriv (F i₀) (ρ i₀ t x) = 0 := by
    have hg : ContinuousOn (Function.uncurry fun t x ↦
        deriv (fun τ ↦ φ i₀ τ x) t +
          (1 / 2) * ‖euclidGrad (φ i₀ t) x‖ ^ 2 * deriv (V₁ i₀) (ρ i₀ t x) +
          (1 / 2) * (cycDiff (fun j ↦ φ j t x) i₀) ^ 2 *
            deriv (fun r ↦ V₂ i₀ r (ρ (cycNext i₀) t x)) (ρ i₀ t x) +
          (1 / 2) * (cycDiff (fun j ↦ φ j t x) (cycPrev i₀)) ^ 2 *
            deriv (fun r ↦ V₂ (cycPrev i₀) (ρ (cycPrev i₀) t x) r) (ρ i₀ t x) +
          deriv (F i₀) (ρ i₀ t x)) K := by
      have hd₁ : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          deriv (fun r ↦ V₂ i₀ r (ρ (cycNext i₀) p.1 p.2)) (ρ i₀ p.1 p.2)) K :=
        continuousOn_V2_partial_fst (hV₂ i₀) (hρ i₀).continuous.continuousOn
          (hρ (cycNext i₀)).continuous.continuousOn (fun p hp ↦ hρ_pos i₀ p.1 hp.1 p.2 hp.2)
          (fun p hp ↦ hρ_pos (cycNext i₀) p.1 hp.1 p.2 hp.2)
      have hd₂ : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          deriv (fun r ↦ V₂ (cycPrev i₀) (ρ (cycPrev i₀) p.1 p.2) r) (ρ i₀ p.1 p.2)) K :=
        continuousOn_V2_partial_snd (hV₂ (cycPrev i₀))
          (hρ (cycPrev i₀)).continuous.continuousOn (hρ i₀).continuous.continuousOn
          (fun p hp ↦ hρ_pos (cycPrev i₀) p.1 hp.1 p.2 hp.2)
          (fun p hp ↦ hρ_pos i₀ p.1 hp.1 p.2 hp.2)
      have hcd_fn (k : Fin N) : Continuous (Function.uncurry fun t x ↦
          cycDiff (fun j ↦ φ j t x) k) :=
        (show (Function.uncurry fun t x ↦ cycDiff (fun j ↦ φ j t x) k) =
          fun p ↦ φ k p.1 p.2 - φ (cycNext k) p.1 p.2 from by ext ⟨t, x⟩; simp) ▸
            (hφ k).continuous.sub (hφ (cycNext k)).continuous
      have hdV₁ : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          deriv (V₁ i₀) (ρ i₀ p.1 p.2)) K :=
        (continuousOn_deriv_of_contDiffOn isOpen_Ioi (hV₁ i₀)).comp
          (hρ i₀).continuous.continuousOn fun p (hp : p ∈ K) ↦ hρ_pos i₀ p.1 hp.1 p.2 hp.2
      have hdF : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          deriv (F i₀) (ρ i₀ p.1 p.2)) K :=
        (continuousOn_deriv_of_contDiffOn isOpen_Ioi (hF i₀)).comp
          (hρ i₀).continuous.continuousOn fun p (hp : p ∈ K) ↦ hρ_pos i₀ p.1 hp.1 p.2 hp.2
      exact (((((cont_uncurry_dt (hφ i₀)).continuousOn.add
        ((continuousOn_const.mul ((cont_uncurry_grad (hφ i₀)).norm.pow 2).continuousOn).mul
          hdV₁)).add
        ((continuousOn_const.mul ((hcd_fn i₀).pow 2).continuousOn).mul hd₁)).add
        ((continuousOn_const.mul ((hcd_fn (cycPrev i₀)).pow 2).continuousOn).mul hd₂)).add hdF)
    refine eq_zero_of_spacetimeBoxIntegral_bump_eq_zero hT hab hg (fun ψ hψ _ _ ↦ ?_)
    let δρ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun i t x ↦ if i = i₀ then ψ t x else 0
    have hδρ : ∀ i, ContDiff ℝ 1 (Function.uncurry (δρ i)) := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi
        have heq : Function.uncurry (δρ i) = Function.uncurry ψ := by ext ⟨t, x⟩; simp [δρ]
        rw [heq]; exact hψ
      · have heq : Function.uncurry (δρ i) = 0 := by ext ⟨t, x⟩; simp [δρ, hi]
        rw [heq]; exact contDiff_const
    have hd := hvar (δρ := δρ) (δm := fun _ _ _ ↦ 0) (δs := fun _ _ _ ↦ 0)
      (δϱ := fun _ ↦ 0) (δφ := fun _ _ _ ↦ 0) hδρ (fun _ ↦ contDiff_const)
      (fun _ ↦ contDiff_const) contDiff_const (fun _ ↦ contDiff_const)
    have hzero_op (i : Fin N) (t' : ℝ) (x' : EuclideanSpace ℝ (Fin d)) :
        mfcDualOp (fun _ _ _ ↦ (0 : ℝ)) i t' x' = (0, 0, 0) := by simp [mfcDualOp_apply]
    simp only [hzero_op, zero_mul, mul_zero, inner_zero_right, zero_add, sub_zero, add_zero,
      spacetimeBoxIntegral_def, sliceBoxPairing_def, integral_zero, Finset.sum_const_zero] at hd
    have hd_neg := congrArg Neg.neg hd
    rw [neg_zero] at hd_neg
    have heq_int : spacetimeBoxIntegral T a b (fun t x ↦
        (deriv (fun τ ↦ φ i₀ τ x) t +
          (1 / 2) * ‖euclidGrad (φ i₀ t) x‖ ^ 2 * deriv (V₁ i₀) (ρ i₀ t x) +
          (1 / 2) * (cycDiff (fun j ↦ φ j t x) i₀) ^ 2 *
            deriv (fun r ↦ V₂ i₀ r (ρ (cycNext i₀) t x)) (ρ i₀ t x) +
          (1 / 2) * (cycDiff (fun j ↦ φ j t x) (cycPrev i₀)) ^ 2 *
            deriv (fun r ↦ V₂ (cycPrev i₀) (ρ (cycPrev i₀) t x) r) (ρ i₀ t x) +
          deriv (F i₀) (ρ i₀ t x)) * ψ t x) = 0 := by
      have hd_single :
          (∑ i : Fin N, ∫ t in Set.Icc 0 T, ∫ x in boxDomain a b,
            -(‖m i t x‖ ^ 2 / (2 * (V₁ i (ρ i t x)) ^ 2)) * deriv (V₁ i) (ρ i t x) * δρ i t x -
              (s i t x) ^ 2 / (2 * (V₂ i (ρ i t x) (ρ (cycNext i) t x)) ^ 2) *
                (deriv (fun r ↦ V₂ i r (ρ (cycNext i) t x)) (ρ i t x) * δρ i t x +
                  deriv (fun r ↦ V₂ i (ρ i t x) r) (ρ (cycNext i) t x) * δρ (cycNext i) t x) -
              deriv (fun τ ↦ φ i τ x) t * δρ i t x) -
            (∑ i : Fin N, ∫ t in Set.Icc 0 T, ∫ x in boxDomain a b,
              deriv (F i) (ρ i t x) * δρ i t x) =
          ∫ t in Set.Icc 0 T, ∫ x in boxDomain a b,
            -((deriv (fun τ ↦ φ i₀ τ x) t +
              (1 / 2) * ‖euclidGrad (φ i₀ t) x‖ ^ 2 * deriv (V₁ i₀) (ρ i₀ t x) +
              (1 / 2) * (cycDiff (fun j ↦ φ j t x) i₀) ^ 2 *
                deriv (fun r ↦ V₂ i₀ r (ρ (cycNext i₀) t x)) (ρ i₀ t x) +
              (1 / 2) * (cycDiff (fun j ↦ φ j t x) (cycPrev i₀)) ^ 2 *
                deriv (fun r ↦ V₂ (cycPrev i₀) (ρ (cycPrev i₀) t x) r) (ρ i₀ t x) +
              deriv (F i₀) (ρ i₀ t x)) * ψ t x) := by
        have hc_part1 (i : Fin N) : ContinuousOn (Function.uncurry fun t x ↦
            -(‖m i t x‖ ^ 2 / (2 * (V₁ i (ρ i t x)) ^ 2)) * deriv (V₁ i) (ρ i t x) * δρ i t x -
              (s i t x) ^ 2 / (2 * (V₂ i (ρ i t x) (ρ (cycNext i) t x)) ^ 2) *
                (deriv (fun r ↦ V₂ i r (ρ (cycNext i) t x)) (ρ i t x) * δρ i t x +
                  deriv (fun r ↦ V₂ i (ρ i t x) r) (ρ (cycNext i) t x) * δρ (cycNext i) t x) -
              deriv (fun τ ↦ φ i τ x) t * δρ i t x) K := by
          have hv₁c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ V₁ i (ρ i p.1 p.2)) K :=
            (hV₁ i).continuousOn.comp (hρ i).continuous.continuousOn
              fun p (hp : p ∈ K) ↦ hρ_pos i p.1 hp.1 p.2 hp.2
          have hv₂c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
              V₂ i (ρ i p.1 p.2) (ρ (cycNext i) p.1 p.2)) K :=
            (hV₂ i).continuousOn.comp
              ((hρ i).continuous.prodMk (hρ (cycNext i)).continuous).continuousOn
              fun p (hp : p ∈ K) ↦
                ⟨hρ_pos i p.1 hp.1 p.2 hp.2, hρ_pos (cycNext i) p.1 hp.1 p.2 hp.2⟩
          have hd₁ : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
              deriv (fun r ↦ V₂ i r (ρ (cycNext i) p.1 p.2)) (ρ i p.1 p.2)) K :=
            continuousOn_V2_partial_fst (hV₂ i) (hρ i).continuous.continuousOn
              (hρ (cycNext i)).continuous.continuousOn (fun p hp ↦ hρ_pos i p.1 hp.1 p.2 hp.2)
              (fun p hp ↦ hρ_pos (cycNext i) p.1 hp.1 p.2 hp.2)
          have hd₂ : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
              deriv (fun r ↦ V₂ i (ρ i p.1 p.2) r) (ρ (cycNext i) p.1 p.2)) K :=
            continuousOn_V2_partial_snd (hV₂ i) (hρ i).continuous.continuousOn
              (hρ (cycNext i)).continuous.continuousOn (fun p hp ↦ hρ_pos i p.1 hp.1 p.2 hp.2)
              (fun p hp ↦ hρ_pos (cycNext i) p.1 hp.1 p.2 hp.2)
          have hdV₁ : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
              deriv (V₁ i) (ρ i p.1 p.2)) K :=
            (continuousOn_deriv_of_contDiffOn isOpen_Ioi (hV₁ i)).comp
              (hρ i).continuous.continuousOn fun p (hp : p ∈ K) ↦ hρ_pos i p.1 hp.1 p.2 hp.2
          have hc_m : ContinuousOn (Function.uncurry fun t x ↦
              -(‖m i t x‖ ^ 2 / (2 * (V₁ i (ρ i t x)) ^ 2)) *
                deriv (V₁ i) (ρ i t x) * δρ i t x) K :=
            (((((hm i).continuous.norm.pow 2).continuousOn.div
              (continuousOn_const.mul (hv₁c.pow 2)) fun p (hp : p ∈ K) ↦
                (mul_pos zero_lt_two
                  (sq_pos_of_pos (hV₁p i _ (hρ_pos i p.1 hp.1 p.2 hp.2)))).ne').neg).mul
              hdV₁).mul (hδρ i).continuous.continuousOn
          have hc_s : ContinuousOn (Function.uncurry fun t x ↦
              (s i t x) ^ 2 / (2 * (V₂ i (ρ i t x) (ρ (cycNext i) t x)) ^ 2) *
                (deriv (fun r ↦ V₂ i r (ρ (cycNext i) t x)) (ρ i t x) * δρ i t x +
                  deriv (fun r ↦ V₂ i (ρ i t x) r) (ρ (cycNext i) t x) *
                    δρ (cycNext i) t x)) K :=
            (((hs i).pow 2).continuousOn.div (continuousOn_const.mul (hv₂c.pow 2))
              fun p (hp : p ∈ K) ↦ (mul_pos zero_lt_two (sq_pos_of_pos
                (hV₂p i _ (hρ_pos i p.1 hp.1 p.2 hp.2) _
                  (hρ_pos (cycNext i) p.1 hp.1 p.2 hp.2)))).ne').mul
              ((hd₁.mul (hδρ i).continuous.continuousOn).add
                (hd₂.mul (hδρ (cycNext i)).continuous.continuousOn))
          have hc_dt : ContinuousOn (Function.uncurry fun t x ↦
              deriv (fun τ ↦ φ i τ x) t * δρ i t x) K :=
            ((cont_uncurry_dt (hφ i)).mul (hδρ i).continuous).continuousOn
          exact (hc_m.sub hc_s).sub hc_dt
        have hc_part2 (i : Fin N) : ContinuousOn
            (Function.uncurry fun t x ↦ deriv (F i) (ρ i t x) * δρ i t x) K :=
          ((continuousOn_deriv_of_contDiffOn isOpen_Ioi (hF i)).comp
            (hρ i).continuous.continuousOn fun p (hp : p ∈ K) ↦ hρ_pos i p.1 hp.1 p.2 hp.2).mul
            (hδρ i).continuous.continuousOn
        rw [← integral_finsetSum Finset.univ fun i _ ↦ intOn_time_stBox (hc_part1 i),
          ← integral_finsetSum Finset.univ fun i _ ↦ intOn_time_stBox (hc_part2 i),
          ← integral_sub (integrable_finsetSum Finset.univ fun i _ ↦ intOn_time_stBox (hc_part1 i))
            (integrable_finsetSum Finset.univ fun i _ ↦ intOn_time_stBox (hc_part2 i))]
        refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
        rw [← integral_finsetSum Finset.univ fun i _ ↦ intOn_slice (hc_part1 i) ht,
          ← integral_finsetSum Finset.univ fun i _ ↦ intOn_slice (hc_part2 i) ht,
          ← integral_sub (integrable_finsetSum Finset.univ fun i _ ↦ intOn_slice (hc_part1 i) ht)
            (integrable_finsetSum Finset.univ fun i _ ↦ intOn_slice (hc_part2 i) ht)]
        refine setIntegral_congr_fun (measurableSet_boxDomain a b) fun x hx ↦ ?_
        have hsplit :
            (∑ i : Fin N,
              (-(‖m i t x‖ ^ 2 / (2 * (V₁ i (ρ i t x)) ^ 2)) * deriv (V₁ i) (ρ i t x) * δρ i t x -
                (s i t x) ^ 2 / (2 * (V₂ i (ρ i t x) (ρ (cycNext i) t x)) ^ 2) *
                  (deriv (fun r ↦ V₂ i r (ρ (cycNext i) t x)) (ρ i t x) * δρ i t x +
                    deriv (fun r ↦ V₂ i (ρ i t x) r) (ρ (cycNext i) t x) *
                      δρ (cycNext i) t x) -
                deriv (fun τ ↦ φ i τ x) t * δρ i t x)) -
              ∑ i : Fin N, deriv (F i) (ρ i t x) * δρ i t x =
            (∑ i : Fin N,
              (-(‖m i t x‖ ^ 2 / (2 * (V₁ i (ρ i t x)) ^ 2)) * deriv (V₁ i) (ρ i t x) -
                (s i t x) ^ 2 / (2 * (V₂ i (ρ i t x) (ρ (cycNext i) t x)) ^ 2) *
                  deriv (fun r ↦ V₂ i r (ρ (cycNext i) t x)) (ρ i t x) -
                deriv (fun τ ↦ φ i τ x) t - deriv (F i) (ρ i t x)) * δρ i t x) +
              ∑ i : Fin N, -(s i t x) ^ 2 / (2 * (V₂ i (ρ i t x) (ρ (cycNext i) t x)) ^ 2) *
                deriv (fun r ↦ V₂ i (ρ i t x) r) (ρ (cycNext i) t x) * δρ (cycNext i) t x := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        have hshift :
            (∑ i : Fin N, -(s i t x) ^ 2 / (2 * (V₂ i (ρ i t x) (ρ (cycNext i) t x)) ^ 2) *
              deriv (fun r ↦ V₂ i (ρ i t x) r) (ρ (cycNext i) t x) * δρ (cycNext i) t x) =
            ∑ i : Fin N, -(s (cycPrev i) t x) ^ 2 /
              (2 * (V₂ (cycPrev i) (ρ (cycPrev i) t x) (ρ i t x)) ^ 2) *
                deriv (fun r ↦ V₂ (cycPrev i) (ρ (cycPrev i) t x) r) (ρ i t x) * δρ i t x := by
          refine (Equiv.sum_comp (cycNextEquiv N).symm _).symm.trans ?_
          simp only [cycNextEquiv_symm_apply, cycNext_cycPrev]
        rw [hsplit, hshift]
        rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [δρ, hi])
            (fun hm ↦ False.elim (hm (Finset.mem_univ i₀))),
          Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [δρ, hi])
            (fun hm ↦ False.elim (hm (Finset.mem_univ i₀)))]
        have hv1_pos : 0 < V₁ i₀ (ρ i₀ t x) := hV₁p i₀ _ (hρ_pos i₀ t ht x hx)
        have hm_eq : m i₀ t x = V₁ i₀ (ρ i₀ t x) • euclidGrad (φ i₀ t) x := by
          have hv1_ne : V₁ i₀ (ρ i₀ t x) ≠ 0 := hv1_pos.ne'
          simpa [smul_smul, mul_inv_cancel₀ hv1_ne] using
            congrArg (fun v ↦ V₁ i₀ (ρ i₀ t x) • v) (hm_const i₀ t ht x hx)
        have hnorm_m : ‖m i₀ t x‖ ^ 2 / (2 * (V₁ i₀ (ρ i₀ t x)) ^ 2) =
            (1 / 2) * ‖euclidGrad (φ i₀ t) x‖ ^ 2 := by
          rw [hm_eq, norm_smul, Real.norm_of_nonneg hv1_pos.le, mul_pow]
          have hv1_ne : V₁ i₀ (ρ i₀ t x) ≠ 0 := hv1_pos.ne'
          field_simp
        have hs1_sq : (s i₀ t x) ^ 2 / (2 * (V₂ i₀ (ρ i₀ t x) (ρ (cycNext i₀) t x)) ^ 2) =
            (1 / 2) * (cycDiff (fun j ↦ φ j t x) i₀) ^ 2 := by
          have hv2_ne : V₂ i₀ (ρ i₀ t x) (ρ (cycNext i₀) t x) ≠ 0 :=
            (hV₂p i₀ _ (hρ_pos i₀ t ht x hx) _ (hρ_pos (cycNext i₀) t ht x hx)).ne'
          have hse := (div_eq_iff hv2_ne).mp (hs_const i₀ t ht x hx)
          rw [hse]; field_simp
        have hs2_sq : (s (cycPrev i₀) t x) ^ 2 /
              (2 * (V₂ (cycPrev i₀) (ρ (cycPrev i₀) t x) (ρ i₀ t x)) ^ 2) =
            (1 / 2) * (cycDiff (fun j ↦ φ j t x) (cycPrev i₀)) ^ 2 := by
          have hv2_ne : V₂ (cycPrev i₀) (ρ (cycPrev i₀) t x) (ρ i₀ t x) ≠ 0 :=
            (hV₂p (cycPrev i₀) _ (hρ_pos (cycPrev i₀) t ht x hx) _ (hρ_pos i₀ t ht x hx)).ne'
          have hs_p := hs_const (cycPrev i₀) t ht x hx
          rw [cycNext_cycPrev] at hs_p
          have hse := (div_eq_iff hv2_ne).mp hs_p
          rw [hse]; field_simp
        have hneg_s : -(s (cycPrev i₀) t x) ^ 2 /
              (2 * (V₂ (cycPrev i₀) (ρ (cycPrev i₀) t x) (ρ i₀ t x)) ^ 2) =
            -((1 / 2) * (cycDiff (fun j ↦ φ j t x) (cycPrev i₀)) ^ 2) := by
          rw [neg_div, hs2_sq]
        simp only [δρ, ↓reduceIte]
        rw [hnorm_m, hs1_sq, hneg_s]; ring
      rw [hd_single] at hd_neg
      simp_rw [integral_neg] at hd_neg
      rw [neg_neg] at hd_neg
      rw [spacetimeBoxIntegral_def]
      exact hd_neg
    exact heq_int
  have hweak (i₀ : Fin N) (ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
      (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) :
      sliceBoxPairing a b (fun x ↦ ϱ x - ρ i₀ T x) (ψ T) -
        sliceBoxPairing a b (fun x ↦ ρ₀ i₀ x - ρ i₀ 0 x) (ψ 0) +
        spacetimeBoxIntegral T a b (fun t x ↦
          (deriv (fun τ ↦ ρ i₀ τ x) t - (s i₀ t x - s (cycPrev i₀) t x)) * ψ t x -
            ⟪m i₀ t x, euclidGrad (ψ t) x⟫_ℝ) = 0 := by
    let δφ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun i t x ↦ if i = i₀ then ψ t x else 0
    have hδφ : ∀ i, ContDiff ℝ 1 (Function.uncurry (δφ i)) := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi
        have heq : Function.uncurry (δφ i) = Function.uncurry ψ := by ext ⟨t, x⟩; simp [δφ]
        rw [heq]; exact hψ
      · have heq : Function.uncurry (δφ i) = 0 := by ext ⟨t, x⟩; simp [δφ, hi]
        rw [heq]; exact contDiff_const
    have hd := hvar (δρ := fun _ _ _ ↦ 0) (δm := fun _ _ _ ↦ 0) (δs := fun _ _ _ ↦ 0)
      (δϱ := fun _ ↦ 0) (δφ := δφ) (fun _ ↦ contDiff_const) (fun _ ↦ contDiff_const)
      (fun _ ↦ contDiff_const) contDiff_const hδφ
    simp only [mul_zero, inner_zero_right, sub_zero, add_zero] at hd
    have hd0 : (∑ i : Fin N, spacetimeBoxIntegral T a b (fun t x ↦ 0)) = 0 := by
      simp [spacetimeBoxIntegral_def]
    have hslice0 : sliceBoxPairing a b (fun _ ↦ 0) (fun x ↦ ∑ i : Fin N, φ i T x) = 0 := by
      simp [sliceBoxPairing_def]
    rw [hd0, hslice0, sub_zero, zero_sub, add_zero] at hd
    have hcj (i : Fin N) : Continuous (Function.uncurry fun t x ↦
        s i t x * cycDiff (fun j ↦ δφ j t x) i) := by
      have heq : (Function.uncurry fun t x ↦ s i t x * cycDiff (fun j ↦ δφ j t x) i) =
          fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
            s i p.1 p.2 * (δφ i p.1 p.2 - δφ (cycNext i) p.1 p.2) := by ext ⟨t, x⟩; simp
      exact heq ▸ (hs i).mul ((hδφ i).continuous.sub (hδφ (cycNext i)).continuous)
    have hcomb (i : Fin N) :
        spacetimeBoxIntegral T a b (fun t x ↦
          ρ i t x * (mfcDualOp δφ i t x).1 + ⟪m i t x, (mfcDualOp δφ i t x).2.1⟫_ℝ +
            s i t x * (mfcDualOp δφ i t x).2.2) =
        spacetimeBoxIntegral T a b (fun t x ↦
          ρ i t x * deriv (fun τ ↦ δφ i τ x) t + ⟪m i t x, euclidGrad (δφ i t) x⟫_ℝ) +
          spacetimeBoxIntegral T a b (fun t x ↦ s i t x * cycDiff (fun j ↦ δφ j t x) i) := by
      simp_rw [mfcDualOp_apply]
      exact spacetimeBoxIntegral_add (intOn_stBox (((hρ i).continuous.mul
        (cont_uncurry_dt (hδφ i))).add (Continuous.inner (𝕜 := ℝ) (hm i).continuous
          (cont_uncurry_grad (hδφ i)))).continuousOn) (intOn_stBox (hcj i).continuousOn)
    have hreac :
        (∑ i : Fin N, spacetimeBoxIntegral T a b
          (fun t x ↦ s i t x * cycDiff (fun j ↦ δφ j t x) i)) =
        -∑ i : Fin N, spacetimeBoxIntegral T a b
          (fun t x ↦ (s (cycPrev i) t x - s i t x) * δφ i t x) := by
      have hci (i : Fin N) : Continuous (Function.uncurry fun t x ↦
          (s (cycPrev i) t x - s i t x) * δφ i t x) :=
        ((hs (cycPrev i)).sub (hs i)).mul (hδφ i).continuous
      simp only [spacetimeBoxIntegral_def]
      rw [← integral_finsetSum Finset.univ fun i _ ↦
          intOn_time_stBox (T := T) (a := a) (b := b) (hcj i).continuousOn,
        ← integral_finsetSum Finset.univ fun i _ ↦
          intOn_time_stBox (T := T) (a := a) (b := b) (hci i).continuousOn, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
      rw [← integral_finsetSum Finset.univ fun i _ ↦ intOn_slice (hcj i).continuousOn ht,
        ← integral_finsetSum Finset.univ fun i _ ↦ intOn_slice (hci i).continuousOn ht,
        ← integral_neg]
      exact setIntegral_congr_fun (measurableSet_boxDomain a b) fun x _ ↦ by
        have h := sum_sub_cycPrev_mul_eq_neg_sum_mul_cycDiff (fun j ↦ s j t x) (fun j ↦ δφ j t x)
        linarith
    have hsum1 :
        (∑ i : Fin N, spacetimeBoxIntegral T a b (fun t x ↦
          ρ i t x * deriv (fun τ ↦ δφ i τ x) t + ⟪m i t x, euclidGrad (δφ i t) x⟫_ℝ)) =
        spacetimeBoxIntegral T a b (fun t x ↦
          ρ i₀ t x * deriv (fun τ ↦ ψ τ x) t + ⟪m i₀ t x, euclidGrad (ψ t) x⟫_ℝ) := by
      refine Finset.sum_eq_single i₀ (fun i _ hi ↦ ?_)
          (fun hm ↦ False.elim (hm (Finset.mem_univ i₀))) |>.trans ?_
      · have h0 : (fun t x ↦
            ρ i t x * deriv (fun τ ↦ δφ i τ x) t + ⟪m i t x, euclidGrad (δφ i t) x⟫_ℝ) =
            fun _ _ ↦ 0 := by
          ext t x
          have hfn : δφ i = fun _ _ ↦ 0 := by ext t' x'; simp [δφ, hi]
          simp [hfn]
        rw [h0]; simp [spacetimeBoxIntegral_def]
      · have hfn : δφ i₀ = ψ := by ext t' x'; simp [δφ]
        rw [hfn]
    have hsum2 :
        (∑ i : Fin N, spacetimeBoxIntegral T a b
          (fun t x ↦ (s (cycPrev i) t x - s i t x) * δφ i t x)) =
        spacetimeBoxIntegral T a b (fun t x ↦ (s (cycPrev i₀) t x - s i₀ t x) * ψ t x) := by
      refine Finset.sum_eq_single i₀ (fun i _ hi ↦ ?_)
          (fun hm ↦ False.elim (hm (Finset.mem_univ i₀))) |>.trans ?_
      · simp [δφ, hi, spacetimeBoxIntegral_def]
      · simp [δφ]
    have hT_eq : (fun x ↦ ∑ i : Fin N, δφ i T x) = ψ T := by ext x; simp [δφ]
    have h0_eq : (∑ i : Fin N, sliceBoxPairing a b (ρ₀ i) (δφ i 0)) =
        sliceBoxPairing a b (ρ₀ i₀) (ψ 0) :=
      Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [δφ, hi, sliceBoxPairing_def])
        (fun hm ↦ False.elim (hm (Finset.mem_univ i₀))) |>.trans (by simp [δφ])
    rw [Finset.sum_congr rfl fun i _ ↦ hcomb i, Finset.sum_add_distrib, hsum1, hreac, hsum2,
      hT_eq, h0_eq] at hd
    have hibp := spacetimeBoxIntegral_time_ibp (a := a) (b := b) hT.le (hρ i₀) hψ
    have hadd_t := spacetimeBoxIntegral_add
      (intOn_stBox (T := T) (a := a) (b := b)
        (f := Function.uncurry fun t x ↦ ρ i₀ t x * deriv (fun τ ↦ ψ τ x) t)
        ((hρ i₀).continuous.mul (cont_uncurry_dt hψ)).continuousOn)
      (intOn_stBox (T := T) (a := a) (b := b)
        (f := Function.uncurry fun t x ↦ ⟪m i₀ t x, euclidGrad (ψ t) x⟫_ℝ)
        (Continuous.inner (𝕜 := ℝ) (hm i₀).continuous (cont_uncurry_grad hψ)).continuousOn)
    have hcomb_b :
        spacetimeBoxIntegral T a b (fun t x ↦
          (deriv (fun τ ↦ ρ i₀ τ x) t - (s i₀ t x - s (cycPrev i₀) t x)) * ψ t x -
            ⟪m i₀ t x, euclidGrad (ψ t) x⟫_ℝ) =
        spacetimeBoxIntegral T a b (fun t x ↦ deriv (fun τ ↦ ρ i₀ τ x) t * ψ t x) -
          spacetimeBoxIntegral T a b (fun t x ↦ (s i₀ t x - s (cycPrev i₀) t x) * ψ t x) -
          spacetimeBoxIntegral T a b (fun t x ↦ ⟪m i₀ t x, euclidGrad (ψ t) x⟫_ℝ) := by
      have hi_dt := intOn_stBox (T := T) (a := a) (b := b)
        ((cont_uncurry_dt (hρ i₀)).mul hψ.continuous).continuousOn
      have hi_s := intOn_stBox (T := T) (a := a) (b := b)
        (((hs i₀).sub (hs (cycPrev i₀))).mul hψ.continuous).continuousOn
      have hi_g := intOn_stBox (T := T) (a := a) (b := b)
        (f := Function.uncurry fun t x ↦ ⟪m i₀ t x, euclidGrad (ψ t) x⟫_ℝ)
        (Continuous.inner (𝕜 := ℝ) (hm i₀).continuous (cont_uncurry_grad hψ)).continuousOn
      have hpt : (fun t x ↦
          (deriv (fun τ ↦ ρ i₀ τ x) t - (s i₀ t x - s (cycPrev i₀) t x)) * ψ t x -
            ⟪m i₀ t x, euclidGrad (ψ t) x⟫_ℝ) =
          fun t x ↦ (deriv (fun τ ↦ ρ i₀ τ x) t * ψ t x -
            (s i₀ t x - s (cycPrev i₀) t x) * ψ t x) -
            ⟪m i₀ t x, euclidGrad (ψ t) x⟫_ℝ := by ext t x; ring
      rw [hpt, spacetimeBoxIntegral_sub (hi_dt.sub hi_s) hi_g, spacetimeBoxIntegral_sub hi_dt hi_s]
    have hslT : sliceBoxPairing a b (fun x ↦ ϱ x - ρ i₀ T x) (ψ T) =
        sliceBoxPairing a b ϱ (ψ T) - sliceBoxPairing a b (ρ i₀ T) (ψ T) :=
      sliceBoxPairing_sub_left
        ((hϱ.mul (hψ.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
          |>.integrableOn_compact (isCompact_boxDomain a b))
        ((((hρ i₀).continuous.comp (continuous_const.prodMk continuous_id)).mul
          (hψ.continuous.comp (continuous_const.prodMk continuous_id))).continuousOn
          |>.integrableOn_compact (isCompact_boxDomain a b))
    have hsl0 : sliceBoxPairing a b (fun x ↦ ρ₀ i₀ x - ρ i₀ 0 x) (ψ 0) =
        sliceBoxPairing a b (ρ₀ i₀) (ψ 0) - sliceBoxPairing a b (ρ i₀ 0) (ψ 0) :=
      sliceBoxPairing_sub_left
        (((hρ₀ i₀).mul (hψ.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
          |>.integrableOn_compact (isCompact_boxDomain a b))
        ((((hρ i₀).continuous.comp (continuous_const.prodMk continuous_id)).mul
          (hψ.continuous.comp (continuous_const.prodMk continuous_id))).continuousOn
          |>.integrableOn_compact (isCompact_boxDomain a b))
    have hsn : spacetimeBoxIntegral T a b (fun t x ↦ (s (cycPrev i₀) t x - s i₀ t x) * ψ t x) =
        -spacetimeBoxIntegral T a b (fun t x ↦ (s i₀ t x - s (cycPrev i₀) t x) * ψ t x) := by
      rw [← spacetimeBoxIntegral_neg]
      congr 1; ext t x; ring
    rw [hslT, hsl0, hcomb_b, hibp]; rw [hadd_t, hsn] at hd; linarith
  have hcont_bulk (i₀ : Fin N) :
      ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b,
        deriv (fun τ ↦ ρ i₀ τ x) t + euclidDiv (m i₀ t) x -
          (s i₀ t x - s (cycPrev i₀) t x) = 0 := by
    have hg : ContinuousOn (Function.uncurry fun t x ↦
        deriv (fun τ ↦ ρ i₀ τ x) t + euclidDiv (m i₀ t) x -
          (s i₀ t x - s (cycPrev i₀) t x)) K :=
      (((cont_uncurry_dt (hρ i₀)).add (cont_uncurry_div (hm i₀))).sub
        ((hs i₀).sub (hs (cycPrev i₀)))).continuousOn
    refine eq_zero_of_spacetimeBoxIntegral_bump_eq_zero hT hab hg (fun ψ hψ ht0 hx0 ↦ ?_)
    have hw := hweak i₀ ψ hψ
    have h0_eq : ψ 0 = 0 := funext fun x ↦ ht0 0 (fun h ↦ lt_irrefl 0 h.1) x
    have hT_eq : ψ T = 0 := funext fun x ↦ ht0 T (fun h ↦ lt_irrefl T h.2) x
    rw [h0_eq, hT_eq] at hw
    simp only [sliceBoxPairing_def, Pi.zero_apply, mul_zero, integral_zero,
      sub_zero, zero_add] at hw
    have hibp_x : spacetimeBoxIntegral T a b (fun t x ↦ ⟪m i₀ t x, euclidGrad (ψ t) x⟫_ℝ) =
        -spacetimeBoxIntegral T a b (fun t x ↦ euclidDiv (m i₀ t) x * ψ t x) := by
      rw [← spacetimeBoxIntegral_neg, spacetimeBoxIntegral_def, spacetimeBoxIntegral_def]
      refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
      have hψt : ContDiff ℝ 1 (ψ t) := hψ.comp ((contDiff_const :
        ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin d) ↦ t)).prodMk contDiff_id)
      have hmt : ContDiff ℝ 1 (m i₀ t) := (hm i₀).comp ((contDiff_const :
        ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin d) ↦ t)).prodMk contDiff_id)
      have hzero : ∫ x in boxDomain a b, euclidDiv (fun y ↦ ψ t y • m i₀ t y) x = 0 :=
        integral_euclidDiv_eq_zero_of_contDiff_of_neumann (fun j ↦ (hab j).le) (hψt.smul hmt)
          (isHomogeneousNeumannBox_iff.mpr fun j x _ hface ↦ by
            have hx_not : x ∉ openBoxDomain a b := fun hmem ↦ by
              rcases hface with h1 | h2
              · exact (mem_openBoxDomain_iff.mp hmem j).1.ne h1.symm
              · exact (mem_openBoxDomain_iff.mp hmem j).2.ne h2
            simp [hx0 t x hx_not])
      have hpt : euclidDiv (fun y ↦ ψ t y • m i₀ t y) =
          fun x ↦ ψ t x * euclidDiv (m i₀ t) x + ⟪m i₀ t x, euclidGrad (ψ t) x⟫_ℝ :=
        funext fun x ↦ euclidDiv_smul (hψt.differentiable one_ne_zero x)
          (hmt.differentiable one_ne_zero x)
      have hi1 : IntegrableOn (fun x ↦ ψ t x * euclidDiv (m i₀ t) x) (boxDomain a b) :=
        (hψt.continuous.mul (continuous_euclidDiv hmt)).continuousOn.integrableOn_compact
          (isCompact_boxDomain a b)
      have hi2 : IntegrableOn (fun x ↦ ⟪m i₀ t x, euclidGrad (ψ t) x⟫_ℝ) (boxDomain a b) :=
        (Continuous.inner (𝕜 := ℝ) hmt.continuous
          (continuous_euclidGrad hψt)).continuousOn.integrableOn_compact (isCompact_boxDomain a b)
      rw [hpt, integral_add hi1 hi2] at hzero
      have heq : (∫ x in boxDomain a b, ⟪m i₀ t x, euclidGrad (ψ t) x⟫_ℝ) =
          ∫ x in boxDomain a b, -(euclidDiv (m i₀ t) x * ψ t x) := by
        rw [integral_neg]; simp_rw [mul_comm (euclidDiv (m i₀ t) _)]; linarith
      exact heq
    have hi_a := intOn_stBox (T := T) (a := a) (b := b)
      (((cont_uncurry_dt (hρ i₀)).sub ((hs i₀).sub (hs (cycPrev i₀)))).mul
        hψ.continuous).continuousOn
    have hi_b := intOn_stBox (T := T) (a := a) (b := b)
      ((cont_uncurry_div (hm i₀)).mul hψ.continuous).continuousOn
    rw [spacetimeBoxIntegral_sub hi_a
      (intOn_stBox (T := T) (a := a) (b := b)
        (f := Function.uncurry fun t x ↦ ⟪m i₀ t x, euclidGrad (ψ t) x⟫_ℝ)
        (Continuous.inner (𝕜 := ℝ) (hm i₀).continuous (cont_uncurry_grad hψ)).continuousOn),
      hibp_x, sub_neg_eq_add, ← spacetimeBoxIntegral_add hi_a hi_b] at hw
    rw [show (fun t x ↦ (deriv (fun τ ↦ ρ i₀ τ x) t + euclidDiv (m i₀ t) x -
        (s i₀ t x - s (cycPrev i₀) t x)) * ψ t x) =
      fun t x ↦ (deriv (fun τ ↦ ρ i₀ τ x) t - (s i₀ t x - s (cycPrev i₀) t x)) * ψ t x +
        euclidDiv (m i₀ t) x * ψ t x by ext t x; ring]
    exact hw
  have hbc_all (i₀ : Fin N) : ∀ t ∈ Set.Icc 0 T, IsHomogeneousNeumannBox a b (m i₀ t) := by
    intro t ht
    rw [isHomogeneousNeumannBox_iff]
    intro j₀ x hx hface
    have hfx : ∀ c : ℝ, (c = a j₀ ∨ c = b j₀) →
        ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b, x j₀ = c → m i₀ t x j₀ = 0 := fun c hc ↦
      face_eq_zero_of_div_bump hT hab j₀ c hc (hm i₀) fun ψ hψ ht0 ↦ by
        have hw := hweak i₀ ψ hψ
        have h0_eq : ψ 0 = 0 := funext fun x ↦ ht0 0 (fun h ↦ lt_irrefl 0 h.1) x
        have hT_eq : ψ T = 0 := funext fun x ↦ ht0 T (fun h ↦ lt_irrefl T h.2) x
        rw [h0_eq, hT_eq] at hw
        simp only [sliceBoxPairing_def, Pi.zero_apply, mul_zero, integral_zero,
          sub_zero, zero_add] at hw
        have heq_neg :
            (∫ t in Set.Icc 0 T, ∫ x in boxDomain a b, euclidDiv (fun y ↦ ψ t y • m i₀ t y) x) =
            -spacetimeBoxIntegral T a b (fun t x ↦
              (deriv (fun τ ↦ ρ i₀ τ x) t - (s i₀ t x - s (cycPrev i₀) t x)) * ψ t x -
                ⟪m i₀ t x, euclidGrad (ψ t) x⟫_ℝ) := by
          rw [← spacetimeBoxIntegral_neg, spacetimeBoxIntegral_def]
          refine setIntegral_congr_fun measurableSet_Icc fun t' ht' ↦
            setIntegral_congr_fun (measurableSet_boxDomain a b) fun x' hx' ↦ ?_
          have hψt : ContDiff ℝ 1 (ψ t') := hψ.comp ((contDiff_const :
            ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin d) ↦ t')).prodMk contDiff_id)
          have hmt : ContDiff ℝ 1 (m i₀ t') := (hm i₀).comp ((contDiff_const :
            ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin d) ↦ t')).prodMk contDiff_id)
          rw [euclidDiv_smul (hψt.differentiable one_ne_zero x')
            (hmt.differentiable one_ne_zero x')]
          have hbulk := hcont_bulk i₀ t' ht' x' hx'
          have hsub : deriv (fun τ ↦ ρ i₀ τ x') t' - (s i₀ t' x' - s (cycPrev i₀) t' x') =
              -euclidDiv (m i₀ t') x' := by linarith
          rw [hsub]; ring
        rw [heq_neg, hw, neg_zero]
    rcases hface with h1 | h2
    · exact hfx (a j₀) (Or.inl rfl) t ht x hx h1
    · exact hfx (b j₀) (Or.inr rfl) t ht x hx h2
  have hend_all (i₀ : Fin N) : ∀ x ∈ boxDomain a b, ρ i₀ 0 x = ρ₀ i₀ x ∧ ρ i₀ T x = ϱ x := by
    have hpair_zero (ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
        (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) :
        sliceBoxPairing a b (fun x ↦ ϱ x - ρ i₀ T x) (ψ T) -
          sliceBoxPairing a b (fun x ↦ ρ₀ i₀ x - ρ i₀ 0 x) (ψ 0) = 0 := by
      have hw := hweak i₀ ψ hψ
      have hbulk0 : spacetimeBoxIntegral T a b (fun t x ↦
          (deriv (fun τ ↦ ρ i₀ τ x) t - (s i₀ t x - s (cycPrev i₀) t x)) * ψ t x -
            ⟪m i₀ t x, euclidGrad (ψ t) x⟫_ℝ) = 0 := by
        have hibp_x : spacetimeBoxIntegral T a b (fun t x ↦ ⟪m i₀ t x, euclidGrad (ψ t) x⟫_ℝ) =
            -spacetimeBoxIntegral T a b (fun t x ↦ euclidDiv (m i₀ t) x * ψ t x) := by
          rw [← spacetimeBoxIntegral_neg, spacetimeBoxIntegral_def, spacetimeBoxIntegral_def]
          refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
          have hψt : ContDiff ℝ 1 (ψ t) := hψ.comp ((contDiff_const :
            ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin d) ↦ t)).prodMk contDiff_id)
          have hmt : ContDiff ℝ 1 (m i₀ t) := (hm i₀).comp ((contDiff_const :
            ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin d) ↦ t)).prodMk contDiff_id)
          have hmul := integral_mul_euclidDiv_eq_neg_integral_inner_euclidGrad
            (fun j ↦ (hab j).le) hψt hmt (hbc_all i₀ t ht)
          rw [integral_neg]; simp_rw [mul_comm (euclidDiv (m i₀ t) _)]; linarith
        have hi_a := intOn_stBox (T := T) (a := a) (b := b)
          (((cont_uncurry_dt (hρ i₀)).sub ((hs i₀).sub (hs (cycPrev i₀)))).mul
            hψ.continuous).continuousOn
        have hi_b := intOn_stBox (T := T) (a := a) (b := b)
          ((cont_uncurry_div (hm i₀)).mul hψ.continuous).continuousOn
        rw [spacetimeBoxIntegral_sub hi_a
          (intOn_stBox (T := T) (a := a) (b := b)
            (f := Function.uncurry fun t x ↦ ⟪m i₀ t x, euclidGrad (ψ t) x⟫_ℝ)
            (Continuous.inner (𝕜 := ℝ) (hm i₀).continuous
              (cont_uncurry_grad hψ)).continuousOn),
          hibp_x, sub_neg_eq_add, ← spacetimeBoxIntegral_add hi_a hi_b, spacetimeBoxIntegral_def]
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
          setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        have hbulk := hcont_bulk i₀ t ht x hx
        rw [show (deriv (fun τ ↦ ρ i₀ τ x) t - (s i₀ t x - s (cycPrev i₀) t x)) * ψ t x +
            euclidDiv (m i₀ t) x * ψ t x =
          (deriv (fun τ ↦ ρ i₀ τ x) t + euclidDiv (m i₀ t) x -
            (s i₀ t x - s (cycPrev i₀) t x)) * ψ t x by ring, hbulk, zero_mul]
      rw [hbulk0, add_zero] at hw; exact hw
    have h0_eq : ∀ x ∈ boxDomain a b, ρ₀ i₀ x - ρ i₀ 0 x = 0 := by
      refine eq_zero_of_sliceBoxPairing_bump_eq_zero hab
        ((hρ₀ i₀).sub
          ((hρ i₀).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
        fun χ hχ _ ↦ ?_
      let ψ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := ((T - t) / T) * χ x
      have hψ : ContDiff ℝ 1 (Function.uncurry ψ) :=
        (((contDiff_const.sub contDiff_fst).div_const T)).mul (hχ.comp contDiff_snd)
      have hp := hpair_zero ψ hψ
      have hT0 : ψ T = 0 := by ext x; simp [ψ]
      have h00 : ψ 0 = χ := by ext x; simp [ψ, hT.ne']
      rw [hT0, h00] at hp
      simp only [sliceBoxPairing_def, Pi.zero_apply, mul_zero, integral_zero, zero_sub,
        neg_eq_zero] at hp
      rw [sliceBoxPairing_def]; exact hp
    have hT_eq : ∀ x ∈ boxDomain a b, ϱ x - ρ i₀ T x = 0 := by
      refine eq_zero_of_sliceBoxPairing_bump_eq_zero hab
        (hϱ.sub ((hρ i₀).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
        fun χ hχ _ ↦ ?_
      let ψ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := (t / T) * χ x
      have hψ : ContDiff ℝ 1 (Function.uncurry ψ) :=
        (contDiff_fst.div_const T).mul (hχ.comp contDiff_snd)
      have hp := hpair_zero ψ hψ
      have h00 : ψ 0 = 0 := by ext x; simp [ψ]
      have hT0 : ψ T = χ := by ext x; simp [ψ, hT.ne']
      rw [h00, hT0] at hp
      simp only [sliceBoxPairing_def, Pi.zero_apply, mul_zero, integral_zero, sub_zero] at hp
      rw [sliceBoxPairing_def]; exact hp
    exact fun x hx ↦ ⟨(sub_eq_zero.mp (h0_eq x hx)).symm, (sub_eq_zero.mp (hT_eq x hx)).symm⟩
  have hdiv_V₁ (i₀ : Fin N) (t : ℝ) (ht : t ∈ Set.Icc 0 T) (x : EuclideanSpace ℝ (Fin d))
      (hx : x ∈ boxDomain a b) :
      euclidDiv (fun y ↦ V₁ i₀ (ρ i₀ t y) • euclidGrad (φ i₀ t) y) x = euclidDiv (m i₀ t) x := by
    let g₁ (y : EuclideanSpace ℝ (Fin d)) := V₁ i₀ (ρ i₀ t y) • euclidGrad (φ i₀ t) y
    let U₀ : Set (EuclideanSpace ℝ (Fin d)) := {y | 0 < ρ i₀ t y}
    have hU₀_open : IsOpen U₀ := isOpen_Ioi.preimage
      ((hρ i₀).continuous.comp (continuous_const.prodMk continuous_id))
    have hg₁_cd (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ U₀) : ContDiffAt ℝ 1 g₁ y := by
      have hρt : ContDiff ℝ 1 (ρ i₀ t) :=
        (hρ i₀).comp ((contDiff_const :
          ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin d) ↦ t)).prodMk contDiff_id)
      have hv1 : ContDiffAt ℝ 1 (fun z ↦ V₁ i₀ (ρ i₀ t z)) y :=
        ((hV₁ i₀).contDiffAt (isOpen_Ioi.mem_nhds hy)).comp y (hρt.contDiffAt)
      exact hv1.smul (contDiff_euclidGrad (hφ2 i₀ t ht)).contDiffAt
    have hg₁_cont : ContinuousOn (euclidDiv g₁) (boxDomain a b) := by
      refine ContinuousOn.mono (s := U₀) ?_ fun y hy ↦ hρ_pos i₀ t ht y hy
      rw [show euclidDiv g₁ = fun y ↦ ∑ j : Fin d,
          fderiv ℝ (fun z ↦ g₁ z j) y (EuclideanSpace.single j 1) from funext (euclidDiv_def g₁)]
      refine continuousOn_finsetSum Finset.univ fun j _ y hy ↦ ?_
      let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
      exact ((pj.contDiff.contDiffAt.comp y (hg₁_cd y hy)).continuousAt_fderiv
        one_ne_zero).clm_apply continuousAt_const |>.continuousWithinAt
    have hm_cont : ContinuousOn (euclidDiv (m i₀ t)) (boxDomain a b) :=
      (continuous_euclidDiv ((hm i₀).comp ((contDiff_const :
        ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin d) ↦ t)).prodMk contDiff_id))).continuousOn
    have heq_open : ∀ y ∈ openBoxDomain a b, euclidDiv g₁ y = euclidDiv (m i₀ t) y := by
      intro y hy
      have hev : g₁ =ᶠ[𝓝 y] m i₀ t :=
        Filter.eventually_of_mem ((isOpen_openBoxDomain a b).mem_nhds hy) fun z hz ↦ by
          have hz_box := openBoxDomain_subset_boxDomain a b hz
          have hv1_ne : V₁ i₀ (ρ i₀ t z) ≠ 0 := (hV₁p i₀ _ (hρ_pos i₀ t ht z hz_box)).ne'
          simpa [g₁, smul_smul, mul_inv_cancel₀ hv1_ne] using
            (congrArg (fun v ↦ V₁ i₀ (ρ i₀ t z) • v) (hm_const i₀ t ht z hz_box)).symm
      rw [euclidDiv_def, euclidDiv_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1))
        (Filter.EventuallyEq.fderiv_eq (hev.mono fun z hz ↦ by simp [hz]))
    have hcl : x ∈ closure (openBoxDomain a b) := (closure_openBoxDomain hab).symm ▸ hx
    have hne_bot : (𝓝[openBoxDomain a b] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    exact tendsto_nhds_unique
      ((hg₁_cont.continuousWithinAt hx).mono_left
        (nhdsWithin_mono _ (openBoxDomain_subset_boxDomain a b)))
      (((hm_cont.continuousWithinAt hx).mono_left
        (nhdsWithin_mono _ (openBoxDomain_subset_boxDomain a b))).congr'
        (eventually_mem_nhdsWithin.mono fun y hy ↦ (heq_open y hy).symm))
  refine isMFCBarycenterSolutionBox_iff.mpr
    ⟨fun i t ht x hx ↦ ⟨hm_const i t ht x hx, hs_const i t ht x hx⟩,
    fun i t ht x hx ↦ ⟨?_, hhjb i t ht x hx⟩, fun x hx ↦ ⟨fun i ↦ hend_all i x hx, hterm_φ x hx⟩,
    hbc_all⟩
  have hbulk := hcont_bulk i t ht x hx
  have hv2a_ne : V₂ i (ρ i t x) (ρ (cycNext i) t x) ≠ 0 :=
    (hV₂p i _ (hρ_pos i t ht x hx) _ (hρ_pos (cycNext i) t ht x hx)).ne'
  have hv2b_ne : V₂ (cycPrev i) (ρ (cycPrev i) t x) (ρ i t x) ≠ 0 :=
    (hV₂p (cycPrev i) _ (hρ_pos (cycPrev i) t ht x hx) _ (hρ_pos i t ht x hx)).ne'
  have hs1 := (div_eq_iff hv2a_ne).mp (hs_const i t ht x hx)
  have hs2 := hs_const (cycPrev i) t ht x hx
  rw [cycNext_cycPrev] at hs2
  have hs2' := (div_eq_iff hv2b_ne).mp hs2
  rw [hdiv_V₁ i t ht x hx]
  rw [hs1, hs2'] at hbulk
  linarith

end Papers.arxiv_2404_01586
end
end
