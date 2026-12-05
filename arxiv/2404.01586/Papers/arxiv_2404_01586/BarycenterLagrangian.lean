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

public import Papers.arxiv_2404_01586.BarycenterConstrained
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Unconstrained Saddle-Point Lagrangian, IBP Equivalence, and Sobolev Integrability

Formalizes the spacetime adjoint operator, primal PDE-multiplier functional, weak saddle-point
Lagrangian, exact integration-by-parts equivalence on Euclidean boxes and closed smooth Riemannian
manifolds, and Sobolev `L^2`/`L^\infty`/`H^1` bulk and trace integrability from
`arXiv:2404.01586v1`, Section 2.3. All declarations depend only on standard Lean axioms.

## Main declarations

* `mfcDualOp`, `mfcPrimalMultiplierBox`, `mfcLagrangianBox`,
  `mfcPrimalMultiplierBox_eq_mfcLagrangianBox`: spacetime adjoint operator and exact IBP
  equivalence on rectangular boxes with homogeneous Neumann boundary conditions.
* `mfcPrimalMultiplierManifold`, `mfcLagrangianManifold`,
  `mfcPrimalMultiplierManifold_eq_mfcLagrangianManifold`: closed-manifold primal multiplier and
  weak saddle-point Lagrangian equivalence with no boundary condition (`\partial M = \emptyset`).
* `openSpacetimeBoxDomain`, `integrable_mfcLagrangian_terms_of_sobolev`: open spacetime cylinder
  and `L^2`/`L^\infty`/`H^1` integrability of all Lagrangian bulk and pairing terms.
* `cont_uncurry_div`, `cont_uncurry_grad`, `contDiff_euclidGrad`: joint spacetime continuity and
  higher regularity helpers for Euclidean divergence and gradient.

## Source correspondence

* `arXiv:2404.01586v1`, Section 2.3 (`\label{uncon0}`–`\label{spaces}`): `mfcDualOp`,
  `mfcPrimalMultiplierBox`, `mfcLagrangianBox`, `mfcPrimalMultiplierBox_eq_mfcLagrangianBox`,
  `mfcPrimalMultiplierManifold`, `mfcLagrangianManifold`,
  `mfcPrimalMultiplierManifold_eq_mfcLagrangianManifold`, `openSpacetimeBoxDomain`,
  `integrable_mfcLagrangian_terms_of_sobolev`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01586

open Bundle MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix Topology

/-- Spacetime adjoint operator `D φ_i = (∂_t φ_i, ∇ φ_i, φ_i - φ_{i+1})` acting on Lagrange
multipliers `φ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ`. -/
def mfcDualOp {d N : ℕ} (φ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin N) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ × EuclideanSpace ℝ (Fin d) × ℝ :=
  (deriv (fun τ ↦ φ i τ x) t, euclidGrad (φ i t) x, cycDiff (fun j ↦ φ j t x) i)

theorem mfcDualOp_def {d N : ℕ} (φ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin N) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    mfcDualOp φ i t x =
      (deriv (fun τ ↦ φ i τ x) t, euclidGrad (φ i t) x, cycDiff (fun j ↦ φ j t x) i) := by rfl

@[simp, grind =]
theorem mfcDualOp_apply {d N : ℕ} (φ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin N) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    mfcDualOp φ i t x =
      (deriv (fun τ ↦ φ i τ x) t, euclidGrad (φ i t) x, cycDiff (fun j ↦ φ j t x) i) := by rfl

/-- Primal PDE-multiplier functional adding the strong continuity-equation residuals paired with
Lagrange multipliers `φ_i` to `mfcActionBox`. -/
def mfcPrimalMultiplierBox {d N : ℕ} (T : ℝ) (a b : Fin d → ℝ)
    (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin N → ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ)
    (ρ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  mfcActionBox T a b V₁ V₂ F ρ m s +
    ∑ i : Fin N, spacetimeBoxIntegral T a b fun t x ↦
      (deriv (fun τ ↦ ρ i τ x) t + euclidDiv (m i t) x + s (cycPrev i) t x - s i t x) * φ i t x

theorem mfcPrimalMultiplierBox_def {d N : ℕ} (T : ℝ) (a b : Fin d → ℝ) (V₁ V₂ F ρ m s φ) :
    mfcPrimalMultiplierBox (d := d) (N := N) T a b V₁ V₂ F ρ m s φ =
      mfcActionBox T a b V₁ V₂ F ρ m s +
        ∑ i : Fin N, spacetimeBoxIntegral T a b fun t x ↦
          (deriv (fun τ ↦ ρ i τ x) t + euclidDiv (m i t) x + s (cycPrev i) t x - s i t x) *
            φ i t x := by rfl

/-- Unconstrained weak saddle-point Lagrangian `L(u, ϱ, φ)` on `[0, T] × boxDomain a b` obtained
by integrating spacetime derivatives onto `mfcDualOp φ` and substituting endpoint data. -/
def mfcLagrangianBox {d N : ℕ} (T : ℝ) (a b : Fin d → ℝ)
    (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin N → ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ)
    (ρ₀ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (ϱ : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  mfcActionBox T a b V₁ V₂ F ρ m s -
    (∑ i : Fin N, spacetimeBoxIntegral T a b fun t x ↦
      ρ i t x * (mfcDualOp φ i t x).1 + ⟪m i t x, (mfcDualOp φ i t x).2.1⟫_ℝ +
        s i t x * (mfcDualOp φ i t x).2.2) +
    sliceBoxPairing a b ϱ (fun x ↦ ∑ i : Fin N, φ i T x) -
    ∑ i : Fin N, sliceBoxPairing a b (ρ₀ i) (φ i 0)

theorem mfcLagrangianBox_def {d N : ℕ} (T : ℝ) (a b : Fin d → ℝ) (V₁ V₂ F ρ₀ ρ m s ϱ φ) :
    mfcLagrangianBox (d := d) (N := N) T a b V₁ V₂ F ρ₀ ρ m s ϱ φ =
      mfcActionBox T a b V₁ V₂ F ρ m s -
        (∑ i : Fin N, spacetimeBoxIntegral T a b fun t x ↦
          ρ i t x * (mfcDualOp φ i t x).1 + ⟪m i t x, (mfcDualOp φ i t x).2.1⟫_ℝ +
            s i t x * (mfcDualOp φ i t x).2.2) +
        sliceBoxPairing a b ϱ (fun x ↦ ∑ i : Fin N, φ i T x) -
        ∑ i : Fin N, sliceBoxPairing a b (ρ₀ i) (φ i 0) := by rfl

private theorem cont_uncurry_dt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F → ℝ} (hg : ContDiff ℝ 1 (Function.uncurry g)) :
    Continuous (Function.uncurry fun t x ↦ deriv (fun s ↦ g s x) t) := by
  have heq : (Function.uncurry fun t x ↦ deriv (fun s ↦ g s x) t) =
      fun p : ℝ × F ↦ fderiv ℝ (Function.uncurry g) p (1, 0) := by
    ext ⟨t, x⟩
    exact (((hg.differentiable one_ne_zero (t, x)).hasFDerivAt).comp_hasDerivAt t
      (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x))).deriv
  exact heq ▸ (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Joint spacetime continuity of the spatial divergence `(t, x) ↦ euclidDiv (m t) x` for a
`C¹` spacetime vector field `m`. -/
theorem cont_uncurry_div {d : ℕ}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiff ℝ 1 (Function.uncurry m)) :
    Continuous (Function.uncurry fun t x ↦ euclidDiv (m t) x) := by
  have heq : (Function.uncurry fun t x ↦ euclidDiv (m t) x) =
      fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin d,
        fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ m q.1 q.2 j) p
          (0, EuclideanSpace.single j 1) := by
    ext ⟨t, x⟩; simp only [Function.uncurry_apply_pair, euclidDiv_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
    exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1))
      ((((pj.contDiff.comp hm).differentiable one_ne_zero (t, x)).hasFDerivAt).comp x
        ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))).fderiv
  rw [heq]; refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
  exact (((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp hm)
    |>.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Joint spacetime continuity of the spatial gradient `(t, x) ↦ euclidGrad (φ t) x` for a
`C¹` spacetime scalar field `φ`. -/
theorem cont_uncurry_grad {d : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) :
    Continuous (Function.uncurry fun t x ↦ euclidGrad (φ t) x) := by
  have heq : (Function.uncurry fun t x ↦ euclidGrad (φ t) x) =
      fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        WithLp.toLp 2 fun j ↦ fderiv ℝ (Function.uncurry φ) p (0, EuclideanSpace.single j 1) := by
    ext ⟨t, x⟩ j; simp only [Function.uncurry_apply_pair, euclidGrad_apply]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1))
      ((((hφ.differentiable one_ne_zero (t, x)).hasFDerivAt).comp x
        ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))).fderiv)
  exact heq ▸ (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)

/-- Spatial `C¹` regularity of `euclidGrad f` for a `C²` scalar function `f` on `ℝ^d`. -/
theorem contDiff_euclidGrad {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (euclidGrad f) := by
  let eL := (EuclideanSpace.equiv (Fin d) ℝ).symm
  have heq : euclidGrad f =
      fun x ↦ eL fun j ↦ fderiv ℝ f x (EuclideanSpace.single j 1) := by
    ext x j; rw [euclidGrad_apply]; rfl
  rw [heq]
  exact eL.contDiff.comp (contDiff_pi.mpr fun j ↦
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)

/-- **Exact Box IBP Equivalence**: under homogeneous Neumann boundary conditions and initial and
terminal density matching `ρ_i(0) = ρ₀_i`, `ρ_i(T) = ϱ` on `boxDomain a b`, the strong multiplier
functional `mfcPrimalMultiplierBox` equals the weak saddle-point `mfcLagrangianBox`. -/
theorem mfcPrimalMultiplierBox_eq_mfcLagrangianBox {d N : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {a b : Fin d → ℝ} (hab : ∀ j, a j ≤ b j) (V₁ V₂ F ρ₀ ρ m s ϱ φ)
    (hρ : ∀ i, ContDiff ℝ 1 (Function.uncurry (ρ i)))
    (hm : ∀ i, ContDiff ℝ 1 (Function.uncurry (m i)))
    (hs : ∀ i, Continuous (Function.uncurry (s i))) (hϱ : ContinuousOn ϱ (boxDomain a b))
    (hφ : ∀ i, ContDiff ℝ 1 (Function.uncurry (φ i)))
    (hbc : ∀ i, ∀ t ∈ Set.Icc 0 T, IsHomogeneousNeumannBox a b (m i t))
    (hend : ∀ i, ∀ x ∈ boxDomain a b, ρ i 0 x = ρ₀ i x ∧ ρ i T x = ϱ x) :
    mfcPrimalMultiplierBox (d := d) (N := N) T a b V₁ V₂ F ρ m s φ =
      mfcLagrangianBox T a b V₁ V₂ F ρ₀ ρ m s ϱ φ := by
  have hcj (i : Fin N) : Continuous (Function.uncurry fun t x ↦
      s i t x * cycDiff (fun j ↦ φ j t x) i) := by
    have heq : (Function.uncurry fun t x ↦ s i t x * cycDiff (fun j ↦ φ j t x) i) =
        fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          s i p.1 p.2 * (φ i p.1 p.2 - φ (cycNext i) p.1 p.2) := by ext ⟨t, x⟩; simp
    exact heq ▸ (hs i).mul ((hφ i).continuous.sub (hφ (cycNext i)).continuous)
  have hsplit (i : Fin N) : spacetimeBoxIntegral T a b
      (fun t x ↦ (deriv (fun τ ↦ ρ i τ x) t + euclidDiv (m i t) x +
          s (cycPrev i) t x - s i t x) * φ i t x) =
      sliceBoxPairing a b ϱ (φ i T) - sliceBoxPairing a b (ρ₀ i) (φ i 0) -
        spacetimeBoxIntegral T a b (fun t x ↦
          ρ i t x * deriv (fun τ ↦ φ i τ x) t + ⟪m i t x, euclidGrad (φ i t) x⟫_ℝ) +
        spacetimeBoxIntegral T a b (fun t x ↦ (s (cycPrev i) t x - s i t x) * φ i t x) := by
    have hi₁ := intOn_stBox (T := T) (a := a) (b := b)
      (((cont_uncurry_dt (hρ i)).add (cont_uncurry_div (hm i))).mul (hφ i).continuous).continuousOn
    have hi₂ := intOn_stBox (T := T) (a := a) (b := b)
      (((hs (cycPrev i)).sub (hs i)).mul (hφ i).continuous).continuousOn
    have hi_dt := intOn_stBox (T := T) (a := a) (b := b)
      ((hρ i).continuous.mul (cont_uncurry_dt (hφ i))).continuousOn
    have hi_gr := intOn_stBox (T := T) (a := a) (b := b)
      (Continuous.inner (𝕜 := ℝ) (hm i).continuous (cont_uncurry_grad (hφ i))).continuousOn
    have hpt : (fun t x ↦ (deriv (fun τ ↦ ρ i τ x) t + euclidDiv (m i t) x +
        s (cycPrev i) t x - s i t x) * φ i t x) =
        fun t x ↦ (deriv (fun τ ↦ ρ i τ x) t + euclidDiv (m i t) x) * φ i t x +
          (s (cycPrev i) t x - s i t x) * φ i t x := by ext t x; ring
    rw [hpt, spacetimeBoxIntegral_add hi₁ hi₂,
      spacetimeBoxIntegral_ibp hT hab (hρ i) (hm i) (hφ i) (hbc i),
      spacetimeBoxIntegral_add hi_dt hi_gr]
    have hT_eq : sliceBoxPairing a b (ρ i T) (φ i T) = sliceBoxPairing a b ϱ (φ i T) := by
      simp only [sliceBoxPairing_def]
      exact setIntegral_congr_fun (measurableSet_boxDomain a b) fun x hx ↦ by rw [(hend i x hx).2]
    have h0_eq : sliceBoxPairing a b (ρ i 0) (φ i 0) = sliceBoxPairing a b (ρ₀ i) (φ i 0) := by
      simp only [sliceBoxPairing_def]
      exact setIntegral_congr_fun (measurableSet_boxDomain a b) fun x hx ↦ by rw [(hend i x hx).1]
    rw [hT_eq, h0_eq]; ring
  have hreac : (∑ i : Fin N, spacetimeBoxIntegral T a b
      (fun t x ↦ (s (cycPrev i) t x - s i t x) * φ i t x)) =
      -∑ i : Fin N, spacetimeBoxIntegral T a b
        (fun t x ↦ s i t x * cycDiff (fun j ↦ φ j t x) i) := by
    have hci (i : Fin N) : Continuous (Function.uncurry fun t x ↦
        (s (cycPrev i) t x - s i t x) * φ i t x) :=
      ((hs (cycPrev i)).sub (hs i)).mul (hφ i).continuous
    simp only [spacetimeBoxIntegral_def]
    rw [← integral_finsetSum Finset.univ fun i _ ↦
        intOn_time_stBox (T := T) (a := a) (b := b) (hci i).continuousOn,
      ← integral_finsetSum Finset.univ fun i _ ↦
        intOn_time_stBox (T := T) (a := a) (b := b) (hcj i).continuousOn, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    rw [← integral_finsetSum Finset.univ fun i _ ↦ intOn_slice (hci i).continuousOn ht,
      ← integral_finsetSum Finset.univ fun i _ ↦ intOn_slice (hcj i).continuousOn ht,
      ← integral_neg]
    exact setIntegral_congr_fun (measurableSet_boxDomain a b) fun x _ ↦
      sum_sub_cycPrev_mul_eq_neg_sum_mul_cycDiff (fun j ↦ s j t x) (fun j ↦ φ j t x)
  have hT_sum : (∑ i : Fin N, sliceBoxPairing a b ϱ (φ i T)) =
      sliceBoxPairing a b ϱ (fun x ↦ ∑ i : Fin N, φ i T x) := by
    simp only [sliceBoxPairing_def, Finset.mul_sum]
    exact (integral_finsetSum Finset.univ fun i _ ↦ (hϱ.mul ((hφ i).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn).integrableOn_compact
      (isCompact_boxDomain a b)).symm
  have hcomb (i : Fin N) : spacetimeBoxIntegral T a b
      (fun t x ↦ ρ i t x * deriv (fun τ ↦ φ i τ x) t + ⟪m i t x, euclidGrad (φ i t) x⟫_ℝ) +
      spacetimeBoxIntegral T a b (fun t x ↦ s i t x * cycDiff (fun j ↦ φ j t x) i) =
      spacetimeBoxIntegral T a b (fun t x ↦
        ρ i t x * (mfcDualOp φ i t x).1 + ⟪m i t x, (mfcDualOp φ i t x).2.1⟫_ℝ +
          s i t x * (mfcDualOp φ i t x).2.2) := by
    have hi₁ : IntegrableOn (Function.uncurry fun t x ↦
        ρ i t x * deriv (fun τ ↦ φ i τ x) t + ⟪m i t x, euclidGrad (φ i t) x⟫_ℝ)
        (Set.Icc 0 T ×ˢ boxDomain a b) := intOn_stBox (((hρ i).continuous.mul
          (cont_uncurry_dt (hφ i))).add (Continuous.inner (𝕜 := ℝ) (hm i).continuous
            (cont_uncurry_grad (hφ i)))).continuousOn
    exact (spacetimeBoxIntegral_add hi₁ (intOn_stBox (hcj i).continuousOn)).symm
  rw [mfcPrimalMultiplierBox_def, mfcLagrangianBox_def]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, hreac, hT_sum, ← hcomb,
    Finset.sum_add_distrib]; ring

section ClosedManifoldLagrangian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Primal PDE-multiplier functional on a closed smooth Riemannian manifold `M`. -/
def mfcPrimalMultiplierManifold {N : ℕ} (T : ℝ)
    (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin N → ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ)
    (ρ : Fin N → ℝ → M → ℝ) (m : Fin N → ℝ → (x : M) → TangentSpace I x)
    (s : Fin N → ℝ → M → ℝ) (φ : Fin N → ℝ → M → ℝ) : ℝ :=
  ((∑ i : Fin N, ∫ t in Set.Icc 0 T, ∫ x,
      (‖m i t x‖ ^ 2 / (2 * V₁ i (ρ i t x)) +
        (s i t x) ^ 2 / (2 * V₂ i (ρ i t x) (ρ (cycNext i) t x)))
      ∂TauCeti.riemannianVolume I M) -
    ∫ t in Set.Icc 0 T, ∑ i : Fin N, ∫ x, F i (ρ i t x) ∂TauCeti.riemannianVolume I M) +
  ∑ i : Fin N, ∫ t in Set.Icc 0 T, ∫ x,
    (deriv (fun τ ↦ ρ i τ x) t + TauCeti.Manifold.divergence I (m i t) x +
      s (cycPrev i) t x - s i t x) * φ i t x ∂TauCeti.riemannianVolume I M

/-- Weak saddle-point Lagrangian on a closed smooth boundaryless Riemannian manifold `M`. -/
def mfcLagrangianManifold {N : ℕ} (T : ℝ)
    (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin N → ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ)
    (ρ₀ : Fin N → M → ℝ) (ρ : Fin N → ℝ → M → ℝ) (m : Fin N → ℝ → (x : M) → TangentSpace I x)
    (s : Fin N → ℝ → M → ℝ) (ϱ : M → ℝ) (φ : Fin N → ℝ → M → ℝ) : ℝ :=
  ((∑ i : Fin N, ∫ t in Set.Icc 0 T, ∫ x,
      (‖m i t x‖ ^ 2 / (2 * V₁ i (ρ i t x)) +
        (s i t x) ^ 2 / (2 * V₂ i (ρ i t x) (ρ (cycNext i) t x)))
      ∂TauCeti.riemannianVolume I M) -
    ∫ t in Set.Icc 0 T, ∑ i : Fin N, ∫ x, F i (ρ i t x) ∂TauCeti.riemannianVolume I M) -
  (∑ i : Fin N, ∫ t in Set.Icc 0 T, ∫ x,
    (ρ i t x * deriv (fun τ ↦ φ i τ x) t +
      ⟪m i t x, TauCeti.Manifold.mgradient I (φ i t) x⟫_ℝ +
      s i t x * cycDiff (fun j ↦ φ j t x) i) ∂TauCeti.riemannianVolume I M) +
  (∫ x, ϱ x * (∑ i : Fin N, φ i T x) ∂TauCeti.riemannianVolume I M) -
  ∑ i : Fin N, ∫ x, ρ₀ i x * φ i 0 x ∂TauCeti.riemannianVolume I M

/-- **Exact Closed-Manifold IBP Equivalence**: on a compact smooth boundaryless Riemannian
manifold (`∂M = ∅`), `mfcPrimalMultiplierManifold` equals `mfcLagrangianManifold` with no
boundary condition once `ρ_i(0) = ρ₀_i` and `ρ_i(T) = ϱ`. -/
theorem mfcPrimalMultiplierManifold_eq_mfcLagrangianManifold {N : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin N → ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ)
    {ρ₀ : Fin N → M → ℝ} {ρ : Fin N → ℝ → M → ℝ} {m : Fin N → ℝ → (x : M) → TangentSpace I x}
    {s : Fin N → ℝ → M → ℝ} {ϱ : M → ℝ} {φ : Fin N → ℝ → M → ℝ}
    (hρ : ∀ i, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (Function.uncurry (ρ i)))
    (hm : ∀ i, ContMDiff (𝓘(ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, m i p.1 p.2⟩ : TangentBundle I M)))
    (hs : ∀ i, Continuous (Function.uncurry (s i))) (hϱ : Continuous ϱ)
    (hφ : ∀ i, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (Function.uncurry (φ i)))
    (hend : ∀ i x, ρ i 0 x = ρ₀ i x ∧ ρ i T x = ϱ x) :
    mfcPrimalMultiplierManifold (I := I) T V₁ V₂ F ρ m s φ =
      mfcLagrangianManifold (I := I) T V₁ V₂ F ρ₀ ρ m s ϱ φ := by
  let ν : Measure M := TauCeti.riemannianVolume I M
  have hint_st {g : ℝ → M → ℝ} (hg : Continuous (Function.uncurry g)) :
      Integrable (Function.uncurry g) ((volume.restrict (Set.Icc 0 T)).prod ν) := by
    have h : IntegrableOn (Function.uncurry g) (Set.Icc 0 T ×ˢ (Set.univ : Set M))
        (volume.prod ν) := hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
    rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h
  have hint_t {g : ℝ → M → ℝ} (hg : Continuous (Function.uncurry g)) :
      IntegrableOn (fun t ↦ ∫ x, g t x ∂ν) (Set.Icc 0 T) := (hint_st hg).integral_prod_left
  have hint_x {g : ℝ → M → ℝ} (hg : Continuous (Function.uncurry g)) (t : ℝ) :
      Integrable (g t) ν :=
    (hg.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hc_dt (g : ℝ → M → ℝ) (hg : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (Function.uncurry g)) :
      Continuous (Function.uncurry fun t x ↦ deriv (fun τ ↦ g τ x) t) :=
    (hg.comp (contMDiff_snd.prodMk contMDiff_fst)).continuous_deriv_prodMk.comp continuous_swap
  have hc_gr (i : Fin N) : Continuous (Function.uncurry fun t x ↦
      ⟪m i t x, TauCeti.Manifold.mgradient I (φ i t) x⟫_ℝ) :=
    (contMDiffOn_univ.mp ((hφ i).contMDiffOn.contMDiffOn_mvfderiv_snd_apply isOpen_univ
      ((hm i).of_le zero_le_one).contMDiffOn (m := 0) (by norm_num))).continuous.congr
      fun ⟨t, x⟩ ↦ (TauCeti.Manifold.inner_mgradient_right (m i t x)).symm
  have hci (i : Fin N) : Continuous (Function.uncurry fun t x ↦
      (s (cycPrev i) t x - s i t x) * φ i t x) :=
    ((hs (cycPrev i)).sub (hs i)).mul (hφ i).continuous
  have hcj (i : Fin N) : Continuous (Function.uncurry fun t x ↦
      s i t x * cycDiff (fun j ↦ φ j t x) i) := by
    have heq : (Function.uncurry fun t x ↦ s i t x * cycDiff (fun j ↦ φ j t x) i) =
        fun p : ℝ × M ↦ s i p.1 p.2 * (φ i p.1 p.2 - φ (cycNext i) p.1 p.2) := by ext ⟨t, x⟩; simp
    exact heq ▸ (hs i).mul ((hφ i).continuous.sub (hφ (cycNext i)).continuous)
  have hsplit (i : Fin N) :
      (∫ t in Set.Icc 0 T, ∫ x, (deriv (fun τ ↦ ρ i τ x) t +
          TauCeti.Manifold.divergence I (m i t) x + s (cycPrev i) t x - s i t x) * φ i t x ∂ν) =
        (∫ x, ϱ x * φ i T x ∂ν) - (∫ x, ρ₀ i x * φ i 0 x ∂ν) -
          (∫ t in Set.Icc 0 T, ∫ x, (ρ i t x * deriv (fun τ ↦ φ i τ x) t +
            ⟪m i t x, TauCeti.Manifold.mgradient I (φ i t) x⟫_ℝ) ∂ν) +
          ∫ t in Set.Icc 0 T, ∫ x, (s (cycPrev i) t x - s i t x) * φ i t x ∂ν := by
    have hdiv_c (t : ℝ) : Continuous (TauCeti.Manifold.divergence I (m i t)) :=
      (TauCeti.Manifold.contMDiff_divergence (n := 0) (m := 2) (k := 1) (by norm_num) (by norm_num)
        (by rw [zero_add]; exact (hm i).comp (contMDiff_const.prodMk contMDiff_id))).continuous
    have hinner (t : ℝ) :
        (∫ x, (deriv (fun τ ↦ ρ i τ x) t + TauCeti.Manifold.divergence I (m i t) x +
            s (cycPrev i) t x - s i t x) * φ i t x ∂ν) =
          (∫ x, (deriv (fun τ ↦ ρ i τ x) t + TauCeti.Manifold.divergence I (m i t) x) *
              φ i t x ∂ν) + ∫ x, (s (cycPrev i) t x - s i t x) * φ i t x ∂ν := by
      have h1 : Integrable (fun x ↦ (deriv (fun τ ↦ ρ i τ x) t +
          TauCeti.Manifold.divergence I (m i t) x) * φ i t x) ν :=
        ((((hc_dt (ρ i) (hρ i)).comp ((continuous_const : Continuous fun _ : M ↦ t).prodMk
          continuous_id)).add (hdiv_c t)).mul ((hφ i).continuous.comp
          ((continuous_const : Continuous fun _ : M ↦ t).prodMk continuous_id)))
          |>.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hpt : (fun x ↦ (deriv (fun τ ↦ ρ i τ x) t +
          TauCeti.Manifold.divergence I (m i t) x + s (cycPrev i) t x - s i t x) * φ i t x) =
          fun x ↦ (deriv (fun τ ↦ ρ i τ x) t + TauCeti.Manifold.divergence I (m i t) x) *
            φ i t x + (s (cycPrev i) t x - s i t x) * φ i t x := by ext x; ring
      rw [hpt, integral_add h1 (hint_x (hci i) t)]
    simp_rw [hinner]
    have hi_pde : IntegrableOn (fun t ↦ ∫ x, (deriv (fun τ ↦ ρ i τ x) t +
        TauCeti.Manifold.divergence I (m i t) x) * φ i t x ∂ν) (Set.Icc 0 T) := by
      have heq : (fun t ↦ ∫ x, (deriv (fun τ ↦ ρ i τ x) t +
          TauCeti.Manifold.divergence I (m i t) x) * φ i t x ∂ν) =
          fun t ↦ (∫ x, deriv (fun τ ↦ ρ i τ x) t * φ i t x ∂ν) -
            ∫ x, ⟪m i t x, TauCeti.Manifold.mgradient I (φ i t) x⟫_ℝ ∂ν := by
        ext t
        have hφ_t : ContMDiff I 𝓘(ℝ) 1 (φ i t) := (hφ i).comp (contMDiff_const.prodMk contMDiff_id)
        have hm_t : ContMDiff I I.tangent 1 (T% (m i t)) :=
          (hm i).comp (contMDiff_const.prodMk contMDiff_id)
        have ht₁ := hint_x (g := fun t x ↦ deriv (fun τ ↦ ρ i τ x) t * φ i t x)
          ((hc_dt (ρ i) (hρ i)).mul (hφ i).continuous) t
        have ht₂ : Integrable (fun x ↦ φ i t x * TauCeti.Manifold.divergence I (m i t) x) ν :=
          (hφ_t.continuous.mul (hdiv_c t)).integrable_of_hasCompactSupport (.of_compactSpace _)
        have hpt : (fun x ↦ (deriv (fun τ ↦ ρ i τ x) t +
            TauCeti.Manifold.divergence I (m i t) x) * φ i t x) =
            fun x ↦ deriv (fun τ ↦ ρ i τ x) t * φ i t x +
              φ i t x * TauCeti.Manifold.divergence I (m i t) x := by ext x; ring
        rw [hpt, integral_add ht₁ ht₂,
          manifold_integral_mul_divergence_eq_neg_integral_inner_mgradient hφ_t hm_t,
          sub_eq_add_neg]
      exact heq ▸ (hint_t (g := fun t x ↦ deriv (fun τ ↦ ρ i τ x) t * φ i t x)
        ((hc_dt (ρ i) (hρ i)).mul (hφ i).continuous)).sub (hint_t (hc_gr i))
    rw [integral_add hi_pde (hint_t (hci i)), spacetimeManifold_ibp hT (hρ i) (hm i) (hφ i)]
    have hcomb := integral_integral_add
      (hint_st (g := fun t x ↦ ρ i t x * deriv (fun τ ↦ φ i τ x) t)
        ((hρ i).continuous.mul (hc_dt (φ i) (hφ i)))) (hint_st (hc_gr i))
    dsimp only [Function.uncurry] at hcomb
    have hT_eq : (∫ x, ρ i T x * φ i T x ∂ν) = ∫ x, ϱ x * φ i T x ∂ν := by simp_rw [(hend i _).2]
    have h0_eq : (∫ x, ρ i 0 x * φ i 0 x ∂ν) = ∫ x, ρ₀ i x * φ i 0 x ∂ν := by simp_rw [(hend i _).1]
    linarith
  have hreac : (∑ i : Fin N, ∫ t in Set.Icc 0 T, ∫ x,
      (s (cycPrev i) t x - s i t x) * φ i t x ∂ν) =
      -∑ i : Fin N, ∫ t in Set.Icc 0 T, ∫ x, s i t x * cycDiff (fun j ↦ φ j t x) i ∂ν := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_t (hci i),
      ← integral_finsetSum Finset.univ fun i _ ↦ hint_t (hcj i), ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_x (hci i) t,
      ← integral_finsetSum Finset.univ fun i _ ↦ hint_x (hcj i) t, ← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      sum_sub_cycPrev_mul_eq_neg_sum_mul_cycDiff (fun j ↦ s j t x) (fun j ↦ φ j t x))
  have hT_sum : (∑ i : Fin N, ∫ x, ϱ x * φ i T x ∂ν) =
      ∫ x, ϱ x * (∑ i : Fin N, φ i T x) ∂ν := by
    simp_rw [Finset.mul_sum]
    exact (integral_finsetSum Finset.univ fun i _ ↦ (hϱ.mul ((hφ i).continuous.comp
      ((continuous_const : Continuous fun _ : M ↦ T).prodMk continuous_id)))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)).symm
  have hcomb2 (i : Fin N) :
      (∫ t in Set.Icc 0 T, ∫ x, (ρ i t x * deriv (fun τ ↦ φ i τ x) t +
          ⟪m i t x, TauCeti.Manifold.mgradient I (φ i t) x⟫_ℝ) ∂ν) +
        (∫ t in Set.Icc 0 T, ∫ x, s i t x * cycDiff (fun j ↦ φ j t x) i ∂ν) =
      ∫ t in Set.Icc 0 T, ∫ x, (ρ i t x * deriv (fun τ ↦ φ i τ x) t +
        ⟪m i t x, TauCeti.Manifold.mgradient I (φ i t) x⟫_ℝ +
        s i t x * cycDiff (fun j ↦ φ j t x) i) ∂ν := by
    have h := (integral_integral_add (hint_st (g := fun t x ↦
      ρ i t x * deriv (fun τ ↦ φ i τ x) t + ⟪m i t x, TauCeti.Manifold.mgradient I (φ i t) x⟫_ℝ)
      (((hρ i).continuous.mul (hc_dt (φ i) (hφ i))).add (hc_gr i))) (hint_st (hcj i))).symm
    dsimp only [Function.uncurry] at h; exact h
  dsimp only [mfcPrimalMultiplierManifold, mfcLagrangianManifold]
  rw [Finset.sum_congr rfl fun i _ ↦ hsplit i, Finset.sum_congr rfl fun i _ ↦ (hcomb2 i).symm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hreac, hT_sum]; ring

end ClosedManifoldLagrangian

/-- Open Euclidean spacetime cylinder `(0, T) × openBoxDomain a b` in the `L^2` product space
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))`, carrying the Sobolev space `TauCeti.W1p`. -/
def openSpacetimeBoxDomain {d : ℕ} (T : ℝ) (a b : Fin d → ℝ) :
    Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) where
  carrier := {p | p.ofLp.1 ∈ Set.Ioo 0 T ∧ p.ofLp.2 ∈ openBoxDomain a b}
  is_open' := (isOpen_Ioo.prod (isOpen_openBoxDomain a b)).preimage
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin d))).continuous

theorem openSpacetimeBoxDomain_def {d : ℕ} (T : ℝ) (a b : Fin d → ℝ) :
    (openSpacetimeBoxDomain T a b : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) =
      {p | p.ofLp.1 ∈ Set.Ioo 0 T ∧ p.ofLp.2 ∈ openBoxDomain a b} := by rfl

@[simp, grind =]
theorem mem_openSpacetimeBoxDomain_iff {d : ℕ} {T : ℝ} {a b : Fin d → ℝ}
    {p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))} :
    p ∈ openSpacetimeBoxDomain T a b ↔
      p.ofLp.1 ∈ Set.Ioo 0 T ∧ p.ofLp.2 ∈ openBoxDomain a b := by rfl

private theorem aestronglyMeasurable_comp_ae_of_continuousOn {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {s : Set Y} (hs : MeasurableSet s) {g : Y → ℝ} (hg : ContinuousOn g s)
    {f : X → Y} (hf : AEMeasurable f μ) (hae : ∀ᵐ x ∂μ, f x ∈ s) :
    AEStronglyMeasurable (fun x ↦ g (f x)) μ := by
  classical
  exact ((hg.measurable_piecewise continuousOn_const hs).comp_aemeasurable
    hf).aestronglyMeasurable.congr (hae.mono fun _ hx ↦ Set.piecewise_eq_of_mem s g 0 hx)

/-- **Sobolev Function-Space Integrability**: when `m_i ∈ L^2`, `s_i ∈ L^2`, `ρ_i` and `ϱ`
satisfy `IsUniformlyPosBounded`, and `φ_i` belongs to `H^1 = TauCeti.W1p volume Ω_t 2` on
`openSpacetimeBoxDomain T a b`, every bulk kinetic, potential, and weak primal-dual pairing term of
the Lagrangian is integrable on `openSpacetimeBoxDomain T a b`, and `ϱ` is integrable on
`openBoxDomain a b`. -/
theorem integrable_mfcLagrangian_terms_of_sobolev {d N : ℕ} {T : ℝ} (_hT : 0 ≤ T)
    {a b : Fin d → ℝ} (_hab : ∀ j, a j ≤ b j)
    {V₁ : Fin N → ℝ → ℝ} {V₂ : Fin N → ℝ → ℝ → ℝ} {F : Fin N → ℝ → ℝ}
    (hV₁c : ∀ i, ContinuousOn (V₁ i) (Set.Ioi 0)) (hV₁p : ∀ i, ∀ r > 0, 0 < V₁ i r)
    (hV₂c : ∀ i, ContinuousOn (Function.uncurry (V₂ i)) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hV₂p : ∀ i, ∀ r₁ > 0, ∀ r₂ > 0, 0 < V₂ i r₁ r₂)
    (hFc : ∀ i, ContinuousOn (F i) (Set.Ioi 0))
    {ρ : Fin N → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) → ℝ}
    {m : Fin N → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
    {s : Fin N → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) → ℝ}
    {ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (U : Fin N → TauCeti.W1p volume (openSpacetimeBoxDomain T a b) 2)
    (hm : ∀ i, MemLp (m i) 2 (volume.restrict (openSpacetimeBoxDomain T a b : Set _)))
    (hs : ∀ i, MemLp (s i) 2 (volume.restrict (openSpacetimeBoxDomain T a b : Set _)))
    (hρ : ∀ i, IsUniformlyPosBounded (volume.restrict (openSpacetimeBoxDomain T a b : Set _)) (ρ i))
    (hϱ : IsUniformlyPosBounded (volume.restrict (openBoxDomain a b)) ϱ) :
    (∀ i, Integrable (fun p ↦ ‖m i p‖ ^ 2 / (2 * V₁ i (ρ i p)))
      (volume.restrict (openSpacetimeBoxDomain T a b : Set _))) ∧
    (∀ i, Integrable (fun p ↦ (s i p) ^ 2 / (2 * V₂ i (ρ i p) (ρ (cycNext i) p)))
      (volume.restrict (openSpacetimeBoxDomain T a b : Set _))) ∧
    (∀ i, Integrable (fun p ↦ F i (ρ i p))
      (volume.restrict (openSpacetimeBoxDomain T a b : Set _))) ∧
    (∀ i, Integrable (fun p ↦
        ρ i p * (TauCeti.W1p.gradient (U i) p).ofLp.1 +
          ⟪m i p, (TauCeti.W1p.gradient (U i) p).ofLp.2⟫_ℝ +
          s i p * cycDiff (fun j ↦ TauCeti.W1p.value (U j) p) i)
      (volume.restrict (openSpacetimeBoxDomain T a b : Set _))) ∧
    Integrable ϱ (volume.restrict (openBoxDomain a b)) := by
  let Ωt : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) := openSpacetimeBoxDomain T a b
  let μ : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) := volume.restrict Ωt
  let eL := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin d))
  have hΩt_sub : Ωt ⊆ eL.symm '' (Set.Icc 0 T ×ˢ boxDomain a b) := fun p hp ↦
    ⟨p.ofLp, ⟨Set.Ioo_subset_Icc_self hp.1, openBoxDomain_subset_boxDomain a b hp.2⟩,
      WithLp.toLp_ofLp 2 p⟩
  have : IsFiniteMeasure μ := ⟨by
    dsimp [μ]; rw [Measure.restrict_apply_univ]
    exact (measure_mono hΩt_sub).trans_lt
      ((isCompact_Icc.prod (isCompact_boxDomain a b)).image eL.symm.continuous).measure_lt_top⟩
  have : IsFiniteMeasure (volume.restrict (openBoxDomain a b)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (openBoxDomain_subset_boxDomain a b)).trans_lt
      (isCompact_boxDomain a b).measure_lt_top⟩
  have hρ_box (i : Fin N) : ∃ ε M : ℝ, 0 < ε ∧ ∀ᵐ p ∂μ, ρ i p ∈ Set.Icc ε M := by
    rcases isUniformlyPosBounded_iff.mp (hρ i) with ⟨hlp, ε, hε, hae_low⟩
    refine ⟨ε, max ε ‖hlp.toLp (ρ i)‖, hε,
      (hae_low.and (hlp.coeFn_toLp.and
        (MeasureTheory.Lp.ae_norm_le_norm_top (hlp.toLp (ρ i))))).mono ?_⟩
    rintro p ⟨hlow, heq, htop⟩; rw [heq, Real.norm_eq_abs] at htop
    exact ⟨hlow, (le_abs_self _).trans (htop.trans (le_max_right _ _))⟩
  have hcomp_bdd {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y]
      [BorelSpace Y] {K : Set Y} (hKc : IsCompact K) (hKm : MeasurableSet K) {g : Y → ℝ}
      (hg : ContinuousOn g K) {f : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) → Y}
      (hf : AEMeasurable f μ) (hae : ∀ᵐ p ∂μ, f p ∈ K)
      {w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) → ℝ} (hw : Integrable w μ)
      (hwn : ∀ p, 0 ≤ w p) : Integrable (fun p ↦ w p * g (f p)) μ := by
    rcases hKc.exists_bound_of_continuousOn hg with ⟨C, hC⟩
    refine Integrable.mono' (hw.const_mul (max C 0))
      (hw.aestronglyMeasurable.mul (aestronglyMeasurable_comp_ae_of_continuousOn hKm hg hf hae))
      (hae.mono fun p hp ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (hwn p), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC (f p) hp).trans (le_max_left _ _)) (hwn p)
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_,
    (isUniformlyPosBounded_iff.mp hϱ).1.integrable le_top⟩
  · rcases hρ_box i with ⟨ε, M, hε, haeI⟩
    have hc : ContinuousOn (fun r ↦ (2 * V₁ i r)⁻¹) (Set.Icc ε M) :=
      (continuousOn_const.mul ((hV₁c i).mono fun _ (hr : _ ∈ Set.Icc ε M) ↦
        hε.trans_le hr.1)).inv₀ fun r hr ↦ (mul_pos zero_lt_two (hV₁p i r (hε.trans_le hr.1))).ne'
    simp_rw [div_eq_mul_inv]
    exact hcomp_bdd isCompact_Icc measurableSet_Icc hc
      (isUniformlyPosBounded_iff.mp (hρ i)).1.aemeasurable haeI
      ((hm i).integrable_norm_pow (by norm_num)) fun _ ↦ sq_nonneg _
  · rcases hρ_box i with ⟨ε₁, M₁, hε₁, hae₁⟩
    rcases hρ_box (cycNext i) with ⟨ε₂, M₂, hε₂, hae₂⟩
    let Rect : Set (ℝ × ℝ) := Set.Icc ε₁ M₁ ×ˢ Set.Icc ε₂ M₂
    have hc : ContinuousOn (fun q : ℝ × ℝ ↦ (2 * V₂ i q.1 q.2)⁻¹) Rect :=
      (continuousOn_const.mul ((hV₂c i).mono fun _ (hq : _ ∈ Rect) ↦
        ⟨hε₁.trans_le hq.1.1, hε₂.trans_le hq.2.1⟩)).inv₀ fun q hq ↦
        (mul_pos zero_lt_two
          (hV₂p i q.1 (hε₁.trans_le hq.1.1) q.2 (hε₂.trans_le hq.2.1))).ne'
    have hs_sq : Integrable (fun p ↦ (s i p) ^ 2) μ := by
      simpa [Real.norm_eq_abs, sq_abs] using (hs i).integrable_norm_pow (by norm_num)
    simp_rw [div_eq_mul_inv]
    exact hcomp_bdd (isCompact_Icc.prod isCompact_Icc) (measurableSet_Icc.prod measurableSet_Icc)
      hc ((isUniformlyPosBounded_iff.mp (hρ i)).1.aemeasurable.prodMk
        (isUniformlyPosBounded_iff.mp (hρ (cycNext i))).1.aemeasurable)
      ((hae₁.and hae₂).mono fun _ (hp : _ ∈ Rect) ↦ hp) hs_sq fun _ ↦ sq_nonneg _
  · rcases hρ_box i with ⟨ε, M, hε, haeI⟩
    have hc : ContinuousOn (F i) (Set.Icc ε M) :=
      (hFc i).mono fun _ (hr : _ ∈ Set.Icc ε M) ↦ hε.trans_le hr.1
    simpa [one_mul] using hcomp_bdd isCompact_Icc measurableSet_Icc hc
      (isUniformlyPosBounded_iff.mp (hρ i)).1.aemeasurable haeI (integrable_const 1)
      fun _ ↦ zero_le_one
  · have hρ_l2 : MemLp (ρ i) 2 μ := (isUniformlyPosBounded_iff.mp (hρ i)).1.mono_exponent le_top
    have hg_lp : MemLp (TauCeti.W1p.gradient (U i)) 2 μ := Lp.memLp _
    let fstL : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).comp eL.toContinuousLinearMap
    let sndL : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))).comp eL.toContinuousLinearMap
    have hg1 : MemLp (fun p ↦ (TauCeti.W1p.gradient (U i) p).ofLp.1) 2 μ := fstL.comp_memLp' hg_lp
    have hg2 : MemLp (fun p ↦ (TauCeti.W1p.gradient (U i) p).ofLp.2) 2 μ := sndL.comp_memLp' hg_lp
    have ht1 : Integrable (fun p ↦ ρ i p * (TauCeti.W1p.gradient (U i) p).ofLp.1) μ :=
      hρ_l2.integrable_mul hg1
    have ht2 : Integrable (fun p ↦ ⟪m i p, (TauCeti.W1p.gradient (U i) p).ofLp.2⟫_ℝ) μ :=
      ((hm i).norm.integrable_mul hg2.norm).mono'
        ((hm i).aestronglyMeasurable.inner hg2.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun _ ↦ norm_inner_le_norm _ _)
    have hval (j : Fin N) : MemLp (TauCeti.W1p.value (U j)) 2 μ := Lp.memLp _
    have ht3 : Integrable (fun p ↦
        s i p * cycDiff (fun j ↦ TauCeti.W1p.value (U j) p) i) μ := by
      simp_rw [cycDiff_apply]; exact (hs i).integrable_mul ((hval i).sub (hval (cycNext i)))
    exact (ht1.add ht2).add ht3

end Papers.arxiv_2404_01586
end
end
