module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyi Wei, Yangshuai Wang, Kai Jiang, Lei
   Zhang, "Amplitude Expansion Phase Field Crystal (APFC) Modeling based Efficient Dislocation
   Simulations using Fourier Pseudospectral Method", arXiv:2410.22720 (v1),
   https://arxiv.org/abs/2410.22720, DOI: https://doi.org/10.1007/s10915-026-03376-8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2410_22720.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Algebra.Affine
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Mixed Finite Element Splitting and Linearized Block System for the APFC Model

Conforming piecewise-affine finite element spaces, mixed second-order operator splitting,
real-imaginary `2M`-component PDE decomposition, diagonal Newton-linearized `4 × 4` semi-implicit
block operators, and squared-amplitude gradient adaptivity indicators for the Amplitude Expansion
Phase Field Crystal (APFC) model in Appendix C of `arXiv:2410.22720v1`.

## Main declarations

- `Papers.arxiv_2410_22720.piecewiseAffineSpace`, `sum_smul_mem_piecewiseAffineSpace`,
  `affineMap_mem_piecewiseAffineSpace`: conforming $\mathbb{P}_1$ finite element subspace
  $\mathcal{V}_h^1$ over a domain $\Omega$ and element family $\mathcal{T}_h$.
- `Papers.arxiv_2410_22720.mixedApfcRhs`, `MixedApfcSolutionOn`,
  `IsApfcSolutionOn.mixedApfcSolutionOn`, `isApfcSolutionOn_iff_exists_mixedApfcSolutionOn`:
  mixed second-order APFC evolution system and exact equivalence with `IsApfcSolutionOn` under
  $C^4$ spatial regularity on open domains.
- `Papers.arxiv_2410_22720.femTransportOp`, `apfcSigmaOp_re`, `apfcSigmaOp_im`,
  `RealMixedApfcSolutionOn`, `mixedApfcSolutionOn_iff_realMixedApfcSolutionOn`: real-imaginary
  `4`-equation splitting of `apfcSigmaOp` and exact equivalence between the complex and real-valued
  mixed APFC systems.
- `Papers.arxiv_2410_22720.femStiffnessCoeff`, `femG1`, `femG2`, `femH1`, `femH2`,
  `femBlockOp`, `femRhsVec`, `hasDerivAt_femCubic_re`, `hasDerivAt_femCubic_im`,
  `femBlockOp_eq_femRhsVec_iff`, `femBlockOp_steady_iff`: semi-implicit `4 × 4` block operator,
  exact diagonal Newton-Raphson linearization of the coupled cubic potential, and steady-state
  consistency.
- `Papers.arxiv_2410_22720.fderiv_amplitudeSqField_apply`,
  `fderiv_amplitudeSqField_eq_zero_of_const_norm`: Fréchet derivative formula for $\nabla(A^2)$
  and vanishing on constant-modulus crystalline phases.

## Source correspondence

- `sec:sub:fem` (`template.tex`, lines 1104-1175; `eqn:slip_two_eqns`, `eqn:coffeq`,
  `eqn:linearization`): `piecewiseAffineSpace`, `mixedApfcRhs`, `MixedApfcSolutionOn`,
  `isApfcSolutionOn_iff_exists_mixedApfcSolutionOn`, `apfcSigmaOp_re`, `apfcSigmaOp_im`,
  `RealMixedApfcSolutionOn`, `mixedApfcSolutionOn_iff_realMixedApfcSolutionOn`, `femG1`, `femG2`,
  `femH1`, `femH2`, `femBlockOp`, `femRhsVec`, `hasDerivAt_femCubic_re`,
  `femBlockOp_eq_femRhsVec_iff`, `femBlockOp_steady_iff`, `fderiv_amplitudeSqField_apply`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_22720

open scoped InnerProductSpace Laplacian

/-! ### Conforming Piecewise-Affine $\mathbb{P}_1$ Finite Element Space -/

/-- Conforming $\mathbb{P}_1$ finite element subspace
`{v : ℝ^d → ℝ | ContinuousOn v Ω ∧ ∀ S ∈ Th, ∃ l : ℝ^d →ᵃ[ℝ] ℝ, Set.EqOn v l S}`. -/
def piecewiseAffineSpace {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (Th : Set (Set (EuclideanSpace ℝ (Fin d)))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) where
  carrier := {v | ContinuousOn v Ω ∧
    ∀ S ∈ Th, ∃ l : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ, Set.EqOn v l S}
  zero_mem' := ⟨continuousOn_const, fun _ _ ↦ ⟨AffineMap.const ℝ _ 0, fun _ _ ↦ rfl⟩⟩
  add_mem' {v w} hv hw := ⟨hv.1.add hw.1, fun S hS ↦ by
    obtain ⟨l₁, hl₁⟩ := hv.2 S hS
    obtain ⟨l₂, hl₂⟩ := hw.2 S hS
    exact ⟨l₁ + l₂, fun x hx ↦ by simp [hl₁ hx, hl₂ hx]⟩⟩
  smul_mem' c {v} hv := ⟨hv.1.const_smul c, fun S hS ↦ by
    obtain ⟨l, hl⟩ := hv.2 S hS
    exact ⟨c • l, fun x hx ↦ by simp [hl hx]⟩⟩

@[simp]
theorem mem_piecewiseAffineSpace_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Th : Set (Set (EuclideanSpace ℝ (Fin d)))} {v : EuclideanSpace ℝ (Fin d) → ℝ} :
    v ∈ piecewiseAffineSpace Ω Th ↔
      ContinuousOn v Ω ∧ ∀ S ∈ Th, ∃ l : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ, Set.EqOn v l S := by rfl

/-- Every finite basis expansion `∑ i ∈ s, Y_i • e_i` of $\mathbb{P}_1$ basis functions `e_i`
belongs to `piecewiseAffineSpace Ω Th`. -/
theorem sum_smul_mem_piecewiseAffineSpace {d : ℕ} {ι : Type*} (s : Finset ι)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Th : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (Y : ι → ℝ) {e : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (he : ∀ i ∈ s, e i ∈ piecewiseAffineSpace Ω Th) :
    (∑ i ∈ s, Y i • e i) ∈ piecewiseAffineSpace Ω Th :=
  Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ (Y i) (he i hi)

/-- Every global real-valued affine map belongs to `piecewiseAffineSpace Ω Th`. -/
theorem affineMap_mem_piecewiseAffineSpace {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (Th : Set (Set (EuclideanSpace ℝ (Fin d)))) (l : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) :
    (l : EuclideanSpace ℝ (Fin d) → ℝ) ∈ piecewiseAffineSpace Ω Th :=
  ⟨l.continuous_of_finiteDimensional.continuousOn, fun _ _ ↦ ⟨l, fun _ _ ↦ rfl⟩⟩

/-! ### Mixed Second-Order Operator Splitting -/

/-- Evolution right-hand side of the mixed second-order APFC system:
`-‖k_j‖² (Bₓ ς_j ρ_j + B₀ η_j + 3v (A² - ‖η_j‖²) η_j + δf^s / δη_j*)`. -/
noncomputable def mixedApfcRhs (p : PfcCoefficients) {d M : ℕ} (S : CrystalSymmetry d M)
    (η ρ : Fin M → EuclideanSpace ℝ (Fin d) → ℂ) (j : Fin M)
    (r : EuclideanSpace ℝ (Fin d)) : ℂ :=
  -((‖S.wavevec j‖ ^ 2 : ℝ) : ℂ) *
    ((p.bX : ℂ) * apfcSigmaOp (S.wavevec j) (ρ j) r + (p.bZero : ℂ) * η j r +
      (3 * p.coeffV * (amplitudeSq (fun l ↦ η l r) - ‖η j r‖ ^ 2) : ℂ) * η j r +
      S.symVarDeriv p j (fun l ↦ η l r))

theorem mixedApfcRhs_def (p : PfcCoefficients) {d M : ℕ} (S : CrystalSymmetry d M)
    (η ρ : Fin M → EuclideanSpace ℝ (Fin d) → ℂ) (j : Fin M) :
    mixedApfcRhs p S η ρ j = fun r ↦ -((‖S.wavevec j‖ ^ 2 : ℝ) : ℂ) *
      ((p.bX : ℂ) * apfcSigmaOp (S.wavevec j) (ρ j) r + (p.bZero : ℂ) * η j r +
        (3 * p.coeffV * (amplitudeSq (fun l ↦ η l r) - ‖η j r‖ ^ 2) : ℂ) * η j r +
        S.symVarDeriv p j (fun l ↦ η l r)) := by rfl

@[simp]
theorem mixedApfcRhs_apply (p : PfcCoefficients) {d M : ℕ} (S : CrystalSymmetry d M)
    (η ρ : Fin M → EuclideanSpace ℝ (Fin d) → ℂ) (j : Fin M) (r : EuclideanSpace ℝ (Fin d)) :
    mixedApfcRhs p S η ρ j r = -((‖S.wavevec j‖ ^ 2 : ℝ) : ℂ) *
      ((p.bX : ℂ) * apfcSigmaOp (S.wavevec j) (ρ j) r + (p.bZero : ℂ) * η j r +
        (3 * p.coeffV * (amplitudeSq (fun l ↦ η l r) - ‖η j r‖ ^ 2) : ℂ) * η j r +
        S.symVarDeriv p j (fun l ↦ η l r)) := by rfl

/-- Classical solution predicate for the coupled second-order mixed APFC evolution system on
spatial domain `U ⊆ ℝ^d` and time set `I ⊆ ℝ`. -/
def MixedApfcSolutionOn (p : PfcCoefficients) {d M : ℕ} (S : CrystalSymmetry d M)
    (U : Set (EuclideanSpace ℝ (Fin d))) (I : Set ℝ)
    (η ρ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ → ℂ) : Prop :=
  ∀ j : Fin M, (∀ t ∈ I, ContDiffOn ℝ 2 (fun r ↦ η j r t) U) ∧
    (∀ t ∈ I, ContDiffOn ℝ 2 (fun r ↦ ρ j r t) U) ∧
    (∀ r ∈ U, ∀ t ∈ I, ρ j r t = apfcSigmaOp (S.wavevec j) (fun x ↦ η j x t) r) ∧
    (∀ r ∈ U, ∀ t ∈ I, HasDerivWithinAt (fun s ↦ η j r s)
      (mixedApfcRhs p S (fun l x ↦ η l x t) (fun l x ↦ ρ l x t) j r) I t)

theorem mixedApfcSolutionOn_def (p : PfcCoefficients) {d M : ℕ} (S : CrystalSymmetry d M)
    (U : Set (EuclideanSpace ℝ (Fin d))) (I : Set ℝ)
    (η ρ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ → ℂ) :
    MixedApfcSolutionOn p S U I η ρ =
      (∀ j : Fin M, (∀ t ∈ I, ContDiffOn ℝ 2 (fun r ↦ η j r t) U) ∧
        (∀ t ∈ I, ContDiffOn ℝ 2 (fun r ↦ ρ j r t) U) ∧
        (∀ r ∈ U, ∀ t ∈ I, ρ j r t = apfcSigmaOp (S.wavevec j) (fun x ↦ η j x t) r) ∧
        (∀ r ∈ U, ∀ t ∈ I, HasDerivWithinAt (fun s ↦ η j r s)
          (mixedApfcRhs p S (fun l x ↦ η l x t) (fun l x ↦ ρ l x t) j r) I t)) := by rfl

@[simp]
theorem mixedApfcSolutionOn_iff (p : PfcCoefficients) {d M : ℕ} (S : CrystalSymmetry d M)
    (U : Set (EuclideanSpace ℝ (Fin d))) (I : Set ℝ)
    (η ρ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ → ℂ) :
    MixedApfcSolutionOn p S U I η ρ ↔
      ∀ j : Fin M, (∀ t ∈ I, ContDiffOn ℝ 2 (fun r ↦ η j r t) U) ∧
        (∀ t ∈ I, ContDiffOn ℝ 2 (fun r ↦ ρ j r t) U) ∧
        (∀ r ∈ U, ∀ t ∈ I, ρ j r t = apfcSigmaOp (S.wavevec j) (fun x ↦ η j x t) r) ∧
        (∀ r ∈ U, ∀ t ∈ I, HasDerivWithinAt (fun s ↦ η j r s)
          (mixedApfcRhs p S (fun l x ↦ η l x t) (fun l x ↦ ρ l x t) j r) I t) := by rfl

private lemma contDiffOn_two_apfcSigmaOp {d : ℕ} (kj : EuclideanSpace ℝ (Fin d))
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu : ContDiffOn ℝ 4 u U) :
    ContDiffOn ℝ 2 (apfcSigmaOp kj u) U := by
  have hf1 : ContDiffOn ℝ 3 (fderiv ℝ u) U := hu.fderiv_of_isOpen hU (by norm_num)
  have hf2 : ContDiffOn ℝ 2 (fderiv ℝ (fderiv ℝ u)) U := hf1.fderiv_of_isOpen hU (by norm_num)
  have hlap : ContDiffOn ℝ 2 (Δ u) U := by
    rw [show Δ u = TauCeti.traceL ∘ fderiv ℝ (fderiv ℝ u) from
      funext (TauCeti.laplacian_eq_traceL u)]
    exact TauCeti.traceL.contDiff.comp_contDiffOn hf2
  rw [apfcSigmaOp_def]
  exact hlap.add (contDiffOn_const.mul
    (((ContinuousLinearMap.apply ℝ ℂ kj).contDiff).comp_contDiffOn (hf1.of_le (by norm_num))))

private lemma apfcSigmaOp_congr_open {d : ℕ} (kj : EuclideanSpace ℝ (Fin d))
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {u v : EuclideanSpace ℝ (Fin d) → ℂ} (huv : ∀ x ∈ U, u x = v x)
    {r : EuclideanSpace ℝ (Fin d)} (hr : r ∈ U) :
    apfcSigmaOp kj u r = apfcSigmaOp kj v r := by
  have hev : u =ᶠ[nhds r] v := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hr, huv⟩
  rw [apfcSigmaOp_apply, apfcSigmaOp_apply,
    (InnerProductSpace.laplacian_congr_nhds hev).self_of_nhds, hev.fderiv_eq]

/-- Every classical solution `η` of `IsApfcSolutionOn` on an open domain `U` yields a solution
`(η, ς_j η_j)` of the mixed second-order system `MixedApfcSolutionOn`. -/
theorem IsApfcSolutionOn.mixedApfcSolutionOn {p : PfcCoefficients} {d M : ℕ}
    {S : CrystalSymmetry d M} {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {I : Set ℝ}
    {η : Fin M → EuclideanSpace ℝ (Fin d) → ℝ → ℂ} (hsol : IsApfcSolutionOn p S U I η) :
    MixedApfcSolutionOn p S U I η
      (fun j r t ↦ apfcSigmaOp (S.wavevec j) (fun x ↦ η j x t) r) := by
  rw [isApfcSolutionOn_iff] at hsol; rw [mixedApfcSolutionOn_iff]
  intro j
  obtain ⟨hreg, hdt⟩ := hsol j
  refine ⟨fun t ht ↦ (hreg t ht).of_le (by norm_num),
    fun t ht ↦ contDiffOn_two_apfcSigmaOp (S.wavevec j) hU (hreg t ht),
    fun _ _ _ _ ↦ rfl, fun r hr t ht ↦ ?_⟩
  have hrhs : mixedApfcRhs p S (fun l x ↦ η l x t)
      (fun l x ↦ apfcSigmaOp (S.wavevec l) (fun y ↦ η l y t) x) j r =
      apfcRhs p S (fun l x ↦ η l x t) j r := by
    rw [mixedApfcRhs_apply, apfcRhs_apply, apfcVarDeriv_apply]; ring
  rw [hrhs]; exact hdt r hr t ht

/-- On an open spatial domain `U` and under `C^4` spatial regularity of `η`, `IsApfcSolutionOn` is
equivalent to the existence of an auxiliary field `ρ` satisfying `MixedApfcSolutionOn`. -/
theorem isApfcSolutionOn_iff_exists_mixedApfcSolutionOn {p : PfcCoefficients} {d M : ℕ}
    {S : CrystalSymmetry d M} {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {I : Set ℝ}
    {η : Fin M → EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    (hC4 : ∀ j : Fin M, ∀ t ∈ I, ContDiffOn ℝ 4 (fun r ↦ η j r t) U) :
    IsApfcSolutionOn p S U I η ↔
      ∃ ρ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ → ℂ, MixedApfcSolutionOn p S U I η ρ := by
  refine ⟨fun h ↦ ⟨_, h.mixedApfcSolutionOn hU⟩, ?_⟩
  rintro ⟨ρ, hmix⟩
  rw [mixedApfcSolutionOn_iff] at hmix; rw [isApfcSolutionOn_iff]
  intro j
  obtain ⟨_, _, hρeq, hdt⟩ := hmix j
  refine ⟨hC4 j, fun r hr t ht ↦ ?_⟩
  have hsig := apfcSigmaOp_congr_open (S.wavevec j) hU (fun x hx ↦ hρeq x hx t ht) hr
  have hrhs : mixedApfcRhs p S (fun l x ↦ η l x t) (fun l x ↦ ρ l x t) j r =
      apfcRhs p S (fun l x ↦ η l x t) j r := by
    rw [mixedApfcRhs_apply, hsig, apfcRhs_apply, apfcVarDeriv_apply]; ring
  rw [← hrhs]; exact hdt r hr t ht

/-! ### Real-Imaginary `2M`-Component Mixed System -/

/-- Directional advection operator `𝒜_k v(r) = 2 Df(r)(k)` along wavevector `k ∈ ℝ^d`. -/
noncomputable def femTransportOp {d : ℕ} (kj : EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d) → ℝ) (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * fderiv ℝ v r kj

theorem femTransportOp_def {d : ℕ} (kj : EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d) → ℝ) : femTransportOp kj v = fun r ↦ 2 * fderiv ℝ v r kj := by rfl

@[simp]
theorem femTransportOp_apply {d : ℕ} (kj : EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d) → ℝ) (r : EuclideanSpace ℝ (Fin d)) :
    femTransportOp kj v r = 2 * fderiv ℝ v r kj := by rfl

/-- Real part of `apfcSigmaOp kj u r`: `Δ(Re u)(r) - 2 k_j · ∇(Im u)(r)`. -/
theorem apfcSigmaOp_re {d : ℕ} (kj : EuclideanSpace ℝ (Fin d))
    {u : EuclideanSpace ℝ (Fin d) → ℂ} {r : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ 2 u r) :
    (apfcSigmaOp kj u r).re =
      Δ (fun x ↦ (u x).re) r - femTransportOp kj (fun x ↦ (u x).im) r := by
  have hd : DifferentiableAt ℝ u r := hu.differentiableAt (by norm_num)
  have hlap : (Δ u r).re = Δ (Complex.reCLM ∘ u) r :=
    (hu.laplacian_CLM_comp_left (l := Complex.reCLM)).symm
  have hfd : (fderiv ℝ u r kj).im = fderiv ℝ (Complex.imCLM ∘ u) r kj := by
    rw [(Complex.imCLM.hasFDerivAt.comp r hd.hasFDerivAt).fderiv]; rfl
  have hre : (Δ u r + 2 * Complex.I * fderiv ℝ u r kj).re =
      (Δ u r).re - 2 * (fderiv ℝ u r kj).im := by
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.I_re, Complex.I_im]
    ring
  rw [apfcSigmaOp_apply, femTransportOp_apply, hre, hlap, hfd]; rfl

/-- Imaginary part of `apfcSigmaOp kj u r`: `Δ(Im u)(r) + 2 k_j · ∇(Re u)(r)`. -/
theorem apfcSigmaOp_im {d : ℕ} (kj : EuclideanSpace ℝ (Fin d))
    {u : EuclideanSpace ℝ (Fin d) → ℂ} {r : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ 2 u r) :
    (apfcSigmaOp kj u r).im =
      Δ (fun x ↦ (u x).im) r + femTransportOp kj (fun x ↦ (u x).re) r := by
  have hd : DifferentiableAt ℝ u r := hu.differentiableAt (by norm_num)
  have hlap : (Δ u r).im = Δ (Complex.imCLM ∘ u) r :=
    (hu.laplacian_CLM_comp_left (l := Complex.imCLM)).symm
  have hfd : (fderiv ℝ u r kj).re = fderiv ℝ (Complex.reCLM ∘ u) r kj := by
    rw [(Complex.reCLM.hasFDerivAt.comp r hd.hasFDerivAt).fderiv]; rfl
  have him : (Δ u r + 2 * Complex.I * fderiv ℝ u r kj).im =
      (Δ u r).im + 2 * (fderiv ℝ u r kj).re := by simp
  rw [apfcSigmaOp_apply, femTransportOp_apply, him, hlap, hfd]; rfl

private lemma norm_sq_re_add_I_im (a b : ℝ) :
    ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, show (a : ℂ) + Complex.I * (b : ℂ) = ⟨a, b⟩ by
    apply Complex.ext <;> simp, Complex.normSq_mk]
  ring

/-- Real-valued `4`-equation per mode (`2M`-component) mixed APFC system for
`η_j = αRe_j + i αIm_j` and `ρ_j = ζRe_j + i ζIm_j`. -/
def RealMixedApfcSolutionOn (p : PfcCoefficients) {d M : ℕ} (S : CrystalSymmetry d M)
    (U : Set (EuclideanSpace ℝ (Fin d))) (I : Set ℝ)
    (αRe αIm ζRe ζIm : Fin M → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  ∀ j : Fin M, (∀ t ∈ I, ContDiffOn ℝ 2 (fun r ↦ αRe j r t) U) ∧
    (∀ t ∈ I, ContDiffOn ℝ 2 (fun r ↦ αIm j r t) U) ∧
    (∀ t ∈ I, ContDiffOn ℝ 2 (fun r ↦ ζRe j r t) U) ∧
    (∀ t ∈ I, ContDiffOn ℝ 2 (fun r ↦ ζIm j r t) U) ∧
    (∀ r ∈ U, ∀ t ∈ I, ζRe j r t =
      Δ (fun x ↦ αRe j x t) r - femTransportOp (S.wavevec j) (fun x ↦ αIm j x t) r) ∧
    (∀ r ∈ U, ∀ t ∈ I, ζIm j r t =
      Δ (fun x ↦ αIm j x t) r + femTransportOp (S.wavevec j) (fun x ↦ αRe j x t) r) ∧
    (∀ r ∈ U, ∀ t ∈ I, let z : Fin M → ℂ := fun l ↦ (αRe l r t : ℂ) + Complex.I * (αIm l r t : ℂ)
      HasDerivWithinAt (fun s ↦ αRe j r s) (-‖S.wavevec j‖ ^ 2 * (p.bZero * αRe j r t +
        p.bX * (Δ (fun x ↦ ζRe j x t) r - femTransportOp (S.wavevec j) (fun x ↦ ζIm j x t) r) +
        3 * p.coeffV * (amplitudeSq z - (αRe j r t ^ 2 + αIm j r t ^ 2)) * αRe j r t +
        (S.symVarDeriv p j z).re)) I t) ∧
    (∀ r ∈ U, ∀ t ∈ I, let z : Fin M → ℂ := fun l ↦ (αRe l r t : ℂ) + Complex.I * (αIm l r t : ℂ)
      HasDerivWithinAt (fun s ↦ αIm j r s) (-‖S.wavevec j‖ ^ 2 * (p.bZero * αIm j r t +
        p.bX * (Δ (fun x ↦ ζIm j x t) r + femTransportOp (S.wavevec j) (fun x ↦ ζRe j x t) r) +
        3 * p.coeffV * (amplitudeSq z - (αRe j r t ^ 2 + αIm j r t ^ 2)) * αIm j r t +
        (S.symVarDeriv p j z).im)) I t)

theorem realMixedApfcSolutionOn_def (p : PfcCoefficients) {d M : ℕ} (S : CrystalSymmetry d M)
    (U : Set (EuclideanSpace ℝ (Fin d))) (I : Set ℝ)
    (αRe αIm ζRe ζIm : Fin M → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    RealMixedApfcSolutionOn p S U I αRe αIm ζRe ζIm =
      ∀ j : Fin M, (∀ t ∈ I, ContDiffOn ℝ 2 (fun r ↦ αRe j r t) U) ∧
        (∀ t ∈ I, ContDiffOn ℝ 2 (fun r ↦ αIm j r t) U) ∧
        (∀ t ∈ I, ContDiffOn ℝ 2 (fun r ↦ ζRe j r t) U) ∧
        (∀ t ∈ I, ContDiffOn ℝ 2 (fun r ↦ ζIm j r t) U) ∧
        (∀ r ∈ U, ∀ t ∈ I, ζRe j r t =
          Δ (fun x ↦ αRe j x t) r - femTransportOp (S.wavevec j) (fun x ↦ αIm j x t) r) ∧
        (∀ r ∈ U, ∀ t ∈ I, ζIm j r t =
          Δ (fun x ↦ αIm j x t) r + femTransportOp (S.wavevec j) (fun x ↦ αRe j x t) r) ∧
        (∀ r ∈ U, ∀ t ∈ I,
          let z : Fin M → ℂ := fun l ↦ (αRe l r t : ℂ) + Complex.I * (αIm l r t : ℂ)
          HasDerivWithinAt (fun s ↦ αRe j r s) (-‖S.wavevec j‖ ^ 2 * (p.bZero * αRe j r t +
            p.bX * (Δ (fun x ↦ ζRe j x t) r - femTransportOp (S.wavevec j) (fun x ↦ ζIm j x t) r) +
            3 * p.coeffV * (amplitudeSq z - (αRe j r t ^ 2 + αIm j r t ^ 2)) * αRe j r t +
            (S.symVarDeriv p j z).re)) I t) ∧
        (∀ r ∈ U, ∀ t ∈ I,
          let z : Fin M → ℂ := fun l ↦ (αRe l r t : ℂ) + Complex.I * (αIm l r t : ℂ)
          HasDerivWithinAt (fun s ↦ αIm j r s) (-‖S.wavevec j‖ ^ 2 * (p.bZero * αIm j r t +
            p.bX * (Δ (fun x ↦ ζIm j x t) r + femTransportOp (S.wavevec j) (fun x ↦ ζRe j x t) r) +
            3 * p.coeffV * (amplitudeSq z - (αRe j r t ^ 2 + αIm j r t ^ 2)) * αIm j r t +
            (S.symVarDeriv p j z).im)) I t) := by rfl

@[simp]
theorem realMixedApfcSolutionOn_iff (p : PfcCoefficients) {d M : ℕ} (S : CrystalSymmetry d M)
    (U : Set (EuclideanSpace ℝ (Fin d))) (I : Set ℝ)
    (αRe αIm ζRe ζIm : Fin M → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    RealMixedApfcSolutionOn p S U I αRe αIm ζRe ζIm ↔
      ∀ j : Fin M, (∀ t ∈ I, ContDiffOn ℝ 2 (fun r ↦ αRe j r t) U) ∧
        (∀ t ∈ I, ContDiffOn ℝ 2 (fun r ↦ αIm j r t) U) ∧
        (∀ t ∈ I, ContDiffOn ℝ 2 (fun r ↦ ζRe j r t) U) ∧
        (∀ t ∈ I, ContDiffOn ℝ 2 (fun r ↦ ζIm j r t) U) ∧
        (∀ r ∈ U, ∀ t ∈ I, ζRe j r t =
          Δ (fun x ↦ αRe j x t) r - femTransportOp (S.wavevec j) (fun x ↦ αIm j x t) r) ∧
        (∀ r ∈ U, ∀ t ∈ I, ζIm j r t =
          Δ (fun x ↦ αIm j x t) r + femTransportOp (S.wavevec j) (fun x ↦ αRe j x t) r) ∧
        (∀ r ∈ U, ∀ t ∈ I,
          let z : Fin M → ℂ := fun l ↦ (αRe l r t : ℂ) + Complex.I * (αIm l r t : ℂ)
          HasDerivWithinAt (fun s ↦ αRe j r s) (-‖S.wavevec j‖ ^ 2 * (p.bZero * αRe j r t +
            p.bX * (Δ (fun x ↦ ζRe j x t) r - femTransportOp (S.wavevec j) (fun x ↦ ζIm j x t) r) +
            3 * p.coeffV * (amplitudeSq z - (αRe j r t ^ 2 + αIm j r t ^ 2)) * αRe j r t +
            (S.symVarDeriv p j z).re)) I t) ∧
        (∀ r ∈ U, ∀ t ∈ I,
          let z : Fin M → ℂ := fun l ↦ (αRe l r t : ℂ) + Complex.I * (αIm l r t : ℂ)
          HasDerivWithinAt (fun s ↦ αIm j r s) (-‖S.wavevec j‖ ^ 2 * (p.bZero * αIm j r t +
            p.bX * (Δ (fun x ↦ ζIm j x t) r + femTransportOp (S.wavevec j) (fun x ↦ ζRe j x t) r) +
            3 * p.coeffV * (amplitudeSq z - (αRe j r t ^ 2 + αIm j r t ^ 2)) * αIm j r t +
            (S.symVarDeriv p j z).im)) I t) := by rfl

private lemma contDiffOn_complex_iff {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (a b : EuclideanSpace ℝ (Fin d) → ℝ) :
    ContDiffOn ℝ 2 (fun r ↦ (a r : ℂ) + Complex.I * (b r : ℂ)) U ↔
      ContDiffOn ℝ 2 a U ∧ ContDiffOn ℝ 2 b U := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦
    (Complex.ofRealCLM.contDiff.comp_contDiffOn ha).add
      (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hb))⟩
  have hre : a = Complex.reCLM ∘ fun r ↦ (a r : ℂ) + Complex.I * (b r : ℂ) := by ext r; simp
  have him : b = Complex.imCLM ∘ fun r ↦ (a r : ℂ) + Complex.I * (b r : ℂ) := by ext r; simp
  exact ⟨hre ▸ Complex.reCLM.contDiff.comp_contDiffOn h,
    him ▸ Complex.imCLM.contDiff.comp_contDiffOn h⟩

private lemma hasDerivWithinAt_complex_iff {I : Set ℝ} {t : ℝ} (a b : ℝ → ℝ) (da db : ℝ) :
    HasDerivWithinAt (fun s ↦ (a s : ℂ) + Complex.I * (b s : ℂ))
        ((da : ℂ) + Complex.I * (db : ℂ)) I t ↔
      HasDerivWithinAt a da I t ∧ HasDerivWithinAt b db I t := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ ?_⟩
  · have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t h
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t h
    rw [show (Complex.reCLM ∘ fun s ↦ (a s : ℂ) + Complex.I * (b s : ℂ)) = a by ext s; simp] at hre
    rw [show (Complex.imCLM ∘ fun s ↦ (a s : ℂ) + Complex.I * (b s : ℂ)) = b by ext s; simp] at him
    exact ⟨hre.congr_deriv (by simp), him.congr_deriv (by simp)⟩
  · have haC : HasDerivWithinAt (fun s ↦ (a s : ℂ)) (da : ℂ) I t :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t ha).congr_deriv (by simp)
    have hbC : HasDerivWithinAt (fun s ↦ (b s : ℂ)) (db : ℂ) I t :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t hb).congr_deriv (by simp)
    exact haC.add (hbC.const_mul Complex.I)

private lemma mixedApfcRhs_re_im_eq (p : PfcCoefficients) {d M : ℕ} (S : CrystalSymmetry d M)
    (αRe αIm ζRe ζIm : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (j : Fin M) {r : EuclideanSpace ℝ (Fin d)}
    (hcdρ : ContDiffAt ℝ 2 (fun x ↦ (ζRe j x : ℂ) + Complex.I * (ζIm j x : ℂ)) r) :
    let η : Fin M → EuclideanSpace ℝ (Fin d) → ℂ :=
      fun l x ↦ (αRe l x : ℂ) + Complex.I * (αIm l x : ℂ)
    let ρ : Fin M → EuclideanSpace ℝ (Fin d) → ℂ :=
      fun l x ↦ (ζRe l x : ℂ) + Complex.I * (ζIm l x : ℂ)
    let z : Fin M → ℂ := fun l ↦ η l r
    (mixedApfcRhs p S η ρ j r).re = -‖S.wavevec j‖ ^ 2 * (p.bZero * αRe j r +
      p.bX * (Δ (ζRe j) r - femTransportOp (S.wavevec j) (ζIm j) r) +
      3 * p.coeffV * (amplitudeSq z - (αRe j r ^ 2 + αIm j r ^ 2)) * αRe j r +
      (S.symVarDeriv p j z).re) ∧
    (mixedApfcRhs p S η ρ j r).im = -‖S.wavevec j‖ ^ 2 * (p.bZero * αIm j r +
      p.bX * (Δ (ζIm j) r + femTransportOp (S.wavevec j) (ζRe j) r) +
      3 * p.coeffV * (amplitudeSq z - (αRe j r ^ 2 + αIm j r ^ 2)) * αIm j r +
      (S.symVarDeriv p j z).im) := by
  intro η ρ z
  have hzRe : (fun x ↦ (ρ j x).re) = ζRe j := by ext x; simp [ρ]
  have hzIm : (fun x ↦ (ρ j x).im) = ζIm j := by ext x; simp [ρ]
  have hsig_re : (apfcSigmaOp (S.wavevec j) (ρ j) r).re =
      Δ (ζRe j) r - femTransportOp (S.wavevec j) (ζIm j) r := by
    rw [apfcSigmaOp_re (S.wavevec j) hcdρ, hzRe, hzIm]
  have hsig_im : (apfcSigmaOp (S.wavevec j) (ρ j) r).im =
      Δ (ζIm j) r + femTransportOp (S.wavevec j) (ζRe j) r := by
    rw [apfcSigmaOp_im (S.wavevec j) hcdρ, hzIm, hzRe]
  have hnorm : ‖η j r‖ ^ 2 = αRe j r ^ 2 + αIm j r ^ 2 := norm_sq_re_add_I_im _ _
  have hηRe : (η j r).re = αRe j r := by simp [η]
  have hηIm : (η j r).im = αIm j r := by simp [η]
  have hrhs_eq : mixedApfcRhs p S η ρ j r = -((‖S.wavevec j‖ ^ 2 : ℝ) : ℂ) *
      ((p.bX : ℂ) * apfcSigmaOp (S.wavevec j) (ρ j) r + (p.bZero : ℂ) * η j r +
        ((3 * p.coeffV * (amplitudeSq z - (αRe j r ^ 2 + αIm j r ^ 2)) : ℝ) : ℂ) * η j r +
        S.symVarDeriv p j z) := by rw [mixedApfcRhs_apply, ← hnorm]; push_cast; rfl
  rw [hrhs_eq]
  constructor <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, hsig_re, hsig_im, hηRe, hηIm] <;>
    ring

/-- Exact equivalence between the complex mixed system `MixedApfcSolutionOn` and the real-valued
`2M`-component system `RealMixedApfcSolutionOn` on any open spatial domain `U ⊆ ℝ^d`. -/
theorem mixedApfcSolutionOn_iff_realMixedApfcSolutionOn {p : PfcCoefficients} {d M : ℕ}
    {S : CrystalSymmetry d M} {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {I : Set ℝ}
    (αRe αIm ζRe ζIm : Fin M → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    let η : Fin M → EuclideanSpace ℝ (Fin d) → ℝ → ℂ :=
      fun j r t ↦ (αRe j r t : ℂ) + Complex.I * (αIm j r t : ℂ)
    let ρ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ → ℂ :=
      fun j r t ↦ (ζRe j r t : ℂ) + Complex.I * (ζIm j r t : ℂ)
    MixedApfcSolutionOn p S U I η ρ ↔ RealMixedApfcSolutionOn p S U I αRe αIm ζRe ζIm := by
  intro η ρ
  rw [mixedApfcSolutionOn_iff, realMixedApfcSolutionOn_iff]
  refine forall_congr' fun j ↦ ⟨fun ⟨hη, hρ, hρeq, hdt⟩ ↦ ?_,
    fun ⟨haRe, haIm, hzRe, hzIm, heqRe, heqIm, hdtRe, hdtIm⟩ ↦ ?_⟩
  · have ha := fun t ht ↦ (contDiffOn_complex_iff _ _).mp (hη t ht)
    have hz := fun t ht ↦ (contDiffOn_complex_iff _ _).mp (hρ t ht)
    have hηRe_fn : ∀ t, (fun x ↦ (η j x t).re) = fun x ↦ αRe j x t := fun _ ↦ by ext x; simp [η]
    have hηIm_fn : ∀ t, (fun x ↦ (η j x t).im) = fun x ↦ αIm j x t := fun _ ↦ by ext x; simp [η]
    refine ⟨fun t ht ↦ (ha t ht).1, fun t ht ↦ (ha t ht).2,
      fun t ht ↦ (hz t ht).1, fun t ht ↦ (hz t ht).2,
      fun r hr t ht ↦ ?_, fun r hr t ht ↦ ?_, fun r hr t ht ↦ ?_, fun r hr t ht ↦ ?_⟩
    · rw [show ζRe j r t = (apfcSigmaOp (S.wavevec j) (fun x ↦ η j x t) r).re by
          simpa [ρ] using congrArg Complex.re (hρeq r hr t ht),
        apfcSigmaOp_re (S.wavevec j) ((hη t ht).contDiffAt (hU.mem_nhds hr)), hηRe_fn, hηIm_fn]
    · rw [show ζIm j r t = (apfcSigmaOp (S.wavevec j) (fun x ↦ η j x t) r).im by
          simpa [ρ] using congrArg Complex.im (hρeq r hr t ht),
        apfcSigmaOp_im (S.wavevec j) ((hη t ht).contDiffAt (hU.mem_nhds hr)), hηIm_fn, hηRe_fn]
    · have hre_rhs := (mixedApfcRhs_re_im_eq p S (fun l x ↦ αRe l x t) (fun l x ↦ αIm l x t)
        (fun l x ↦ ζRe l x t) (fun l x ↦ ζIm l x t) j ((hρ t ht).contDiffAt (hU.mem_nhds hr))).1
      have hsplit := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (hdt r hr t ht)
      rw [show (Complex.reCLM ∘ fun s ↦ η j r s) = fun s ↦ αRe j r s by ext s; simp [η]] at hsplit
      exact hsplit.congr_deriv (Complex.reCLM_apply _ ▸ hre_rhs)
    · have him_rhs := (mixedApfcRhs_re_im_eq p S (fun l x ↦ αRe l x t) (fun l x ↦ αIm l x t)
        (fun l x ↦ ζRe l x t) (fun l x ↦ ζIm l x t) j ((hρ t ht).contDiffAt (hU.mem_nhds hr))).2
      have hsplit := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t (hdt r hr t ht)
      rw [show (Complex.imCLM ∘ fun s ↦ η j r s) = fun s ↦ αIm j r s by ext s; simp [η]] at hsplit
      exact hsplit.congr_deriv (Complex.imCLM_apply _ ▸ him_rhs)
  · have hη : ∀ t ∈ I, ContDiffOn ℝ 2 (fun r ↦ η j r t) U :=
      fun t ht ↦ (contDiffOn_complex_iff _ _).mpr ⟨haRe t ht, haIm t ht⟩
    have hρ : ∀ t ∈ I, ContDiffOn ℝ 2 (fun r ↦ ρ j r t) U :=
      fun t ht ↦ (contDiffOn_complex_iff _ _).mpr ⟨hzRe t ht, hzIm t ht⟩
    have hηRe_fn : ∀ t, (fun x ↦ (η j x t).re) = fun x ↦ αRe j x t := fun _ ↦ by ext x; simp [η]
    have hηIm_fn : ∀ t, (fun x ↦ (η j x t).im) = fun x ↦ αIm j x t := fun _ ↦ by ext x; simp [η]
    refine ⟨hη, hρ, fun r hr t ht ↦ ?_, fun r hr t ht ↦ ?_⟩
    · have hcd : ContDiffAt ℝ 2 (fun x ↦ η j x t) r := (hη t ht).contDiffAt (hU.mem_nhds hr)
      apply Complex.ext
      · rw [apfcSigmaOp_re (S.wavevec j) hcd, hηRe_fn t, hηIm_fn t]; simp [ρ, heqRe r hr t ht]
      · rw [apfcSigmaOp_im (S.wavevec j) hcd, hηIm_fn t, hηRe_fn t]; simp [ρ, heqIm r hr t ht]
    · obtain ⟨hre_rhs, him_rhs⟩ := mixedApfcRhs_re_im_eq p S (fun l x ↦ αRe l x t)
        (fun l x ↦ αIm l x t) (fun l x ↦ ζRe l x t) (fun l x ↦ ζIm l x t) j
        ((hρ t ht).contDiffAt (hU.mem_nhds hr))
      refine ((hasDerivWithinAt_complex_iff (fun s ↦ αRe j r s) (fun s ↦ αIm j r s) _ _).mpr
        ⟨hdtRe r hr t ht, hdtIm r hr t ht⟩).congr_deriv ?_
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]
        exact hre_rhs.symm
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, one_mul, mul_zero, zero_add]
        exact him_rhs.symm

/-! ### Semi-Implicit Newton-Linearized `4 × 4` Block Operator -/

/-- Elastic stiffness coefficient `𝒦 = ‖k_j‖² Bₓ` in the mixed finite element block operator. -/
noncomputable def femStiffnessCoeff (p : PfcCoefficients) {d : ℕ}
    (kj : EuclideanSpace ℝ (Fin d)) : ℝ := ‖kj‖ ^ 2 * p.bX

theorem femStiffnessCoeff_def (p : PfcCoefficients) {d : ℕ} (kj : EuclideanSpace ℝ (Fin d)) :
    femStiffnessCoeff p kj = ‖kj‖ ^ 2 * p.bX := by rfl

@[simp]
theorem femStiffnessCoeff_apply (p : PfcCoefficients) {d : ℕ} (kj : EuclideanSpace ℝ (Fin d)) :
    femStiffnessCoeff p kj = ‖kj‖ ^ 2 * p.bX := by rfl

/-- Diagonal linearization coefficient
`G₁ = 1 / Δt + ‖k_j‖² B₀ + 3v ‖k_j‖² (A² + αRe² - αIm²)` for the real amplitude component. -/
noncomputable def femG1 (p : PfcCoefficients) (dt : ℝ) {d : ℕ} (kj : EuclideanSpace ℝ (Fin d))
    (A2 αRe αIm : ℝ) : ℝ :=
  1 / dt + ‖kj‖ ^ 2 * p.bZero + 3 * p.coeffV * ‖kj‖ ^ 2 * (A2 + αRe ^ 2 - αIm ^ 2)

theorem femG1_def (p : PfcCoefficients) (dt : ℝ) {d : ℕ} (kj : EuclideanSpace ℝ (Fin d))
    (A2 αRe αIm : ℝ) : femG1 p dt kj A2 αRe αIm =
      1 / dt + ‖kj‖ ^ 2 * p.bZero + 3 * p.coeffV * ‖kj‖ ^ 2 * (A2 + αRe ^ 2 - αIm ^ 2) := by rfl

@[simp]
theorem femG1_apply (p : PfcCoefficients) (dt : ℝ) {d : ℕ} (kj : EuclideanSpace ℝ (Fin d))
    (A2 αRe αIm : ℝ) : femG1 p dt kj A2 αRe αIm =
      1 / dt + ‖kj‖ ^ 2 * p.bZero + 3 * p.coeffV * ‖kj‖ ^ 2 * (A2 + αRe ^ 2 - αIm ^ 2) := by rfl

/-- Diagonal linearization coefficient
`G₂ = 1 / Δt + ‖k_j‖² B₀ + 3v ‖k_j‖² (A² + αIm² - αRe²)` for the imaginary amplitude component. -/
noncomputable def femG2 (p : PfcCoefficients) (dt : ℝ) {d : ℕ} (kj : EuclideanSpace ℝ (Fin d))
    (A2 αRe αIm : ℝ) : ℝ :=
  1 / dt + ‖kj‖ ^ 2 * p.bZero + 3 * p.coeffV * ‖kj‖ ^ 2 * (A2 + αIm ^ 2 - αRe ^ 2)

theorem femG2_def (p : PfcCoefficients) (dt : ℝ) {d : ℕ} (kj : EuclideanSpace ℝ (Fin d))
    (A2 αRe αIm : ℝ) : femG2 p dt kj A2 αRe αIm =
      1 / dt + ‖kj‖ ^ 2 * p.bZero + 3 * p.coeffV * ‖kj‖ ^ 2 * (A2 + αIm ^ 2 - αRe ^ 2) := by rfl

@[simp]
theorem femG2_apply (p : PfcCoefficients) (dt : ℝ) {d : ℕ} (kj : EuclideanSpace ℝ (Fin d))
    (A2 αRe αIm : ℝ) : femG2 p dt kj A2 αRe αIm =
      1 / dt + ‖kj‖ ^ 2 * p.bZero + 3 * p.coeffV * ‖kj‖ ^ 2 * (A2 + αIm ^ 2 - αRe ^ 2) := by rfl

/-- Explicit right-hand side load `H₁ = (1 / Δt + 6 ‖k_j‖² v αRe²) αRe - ‖k_j‖² Re(δf^s / δη_j*)`
for the real amplitude component. -/
noncomputable def femH1 (p : PfcCoefficients) (dt : ℝ) {d : ℕ} (kj : EuclideanSpace ℝ (Fin d))
    (αRe symRe : ℝ) : ℝ :=
  (1 / dt + 6 * ‖kj‖ ^ 2 * p.coeffV * αRe ^ 2) * αRe - ‖kj‖ ^ 2 * symRe

theorem femH1_def (p : PfcCoefficients) (dt : ℝ) {d : ℕ} (kj : EuclideanSpace ℝ (Fin d))
    (αRe symRe : ℝ) : femH1 p dt kj αRe symRe =
      (1 / dt + 6 * ‖kj‖ ^ 2 * p.coeffV * αRe ^ 2) * αRe - ‖kj‖ ^ 2 * symRe := by rfl

@[simp]
theorem femH1_apply (p : PfcCoefficients) (dt : ℝ) {d : ℕ} (kj : EuclideanSpace ℝ (Fin d))
    (αRe symRe : ℝ) : femH1 p dt kj αRe symRe =
      (1 / dt + 6 * ‖kj‖ ^ 2 * p.coeffV * αRe ^ 2) * αRe - ‖kj‖ ^ 2 * symRe := by rfl

/-- Explicit right-hand side load `H₂ = (1 / Δt + 6 ‖k_j‖² v αIm²) αIm - ‖k_j‖² Im(δf^s / δη_j*)`
for the imaginary amplitude component. -/
noncomputable def femH2 (p : PfcCoefficients) (dt : ℝ) {d : ℕ} (kj : EuclideanSpace ℝ (Fin d))
    (αIm symIm : ℝ) : ℝ :=
  (1 / dt + 6 * ‖kj‖ ^ 2 * p.coeffV * αIm ^ 2) * αIm - ‖kj‖ ^ 2 * symIm

theorem femH2_def (p : PfcCoefficients) (dt : ℝ) {d : ℕ} (kj : EuclideanSpace ℝ (Fin d))
    (αIm symIm : ℝ) : femH2 p dt kj αIm symIm =
      (1 / dt + 6 * ‖kj‖ ^ 2 * p.coeffV * αIm ^ 2) * αIm - ‖kj‖ ^ 2 * symIm := by rfl

@[simp]
theorem femH2_apply (p : PfcCoefficients) (dt : ℝ) {d : ℕ} (kj : EuclideanSpace ℝ (Fin d))
    (αIm symIm : ℝ) : femH2 p dt kj αIm symIm =
      (1 / dt + 6 * ‖kj‖ ^ 2 * p.coeffV * αIm ^ 2) * αIm - ‖kj‖ ^ 2 * symIm := by rfl

/-- `4 × 4` spatial differential block operator `L · x` acting on `x = (αRe, αIm, ζRe, ζIm)`. -/
noncomputable def femBlockOp (p : PfcCoefficients) (dt : ℝ) {d : ℕ}
    (kj : EuclideanSpace ℝ (Fin d)) (A2 αReOld αImOld : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin 4 → EuclideanSpace ℝ (Fin d) → ℝ) (r : EuclideanSpace ℝ (Fin d)) : Fin 4 → ℝ
  | 0 => -Δ (x 0) r + femTransportOp kj (x 1) r + x 2 r
  | 1 => -femTransportOp kj (x 0) r - Δ (x 1) r + x 3 r
  | 2 => femG1 p dt kj (A2 r) (αReOld r) (αImOld r) * x 0 r +
      femStiffnessCoeff p kj * Δ (x 2) r - femStiffnessCoeff p kj * femTransportOp kj (x 3) r
  | 3 => femG2 p dt kj (A2 r) (αReOld r) (αImOld r) * x 1 r +
      femStiffnessCoeff p kj * femTransportOp kj (x 2) r + femStiffnessCoeff p kj * Δ (x 3) r

theorem femBlockOp_def (p : PfcCoefficients) (dt : ℝ) {d : ℕ}
    (kj : EuclideanSpace ℝ (Fin d)) (A2 αReOld αImOld : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin 4 → EuclideanSpace ℝ (Fin d) → ℝ) (r : EuclideanSpace ℝ (Fin d)) (i : Fin 4) :
    femBlockOp p dt kj A2 αReOld αImOld x r i = match i with
      | 0 => -Δ (x 0) r + femTransportOp kj (x 1) r + x 2 r
      | 1 => -femTransportOp kj (x 0) r - Δ (x 1) r + x 3 r
      | 2 => femG1 p dt kj (A2 r) (αReOld r) (αImOld r) * x 0 r +
          femStiffnessCoeff p kj * Δ (x 2) r - femStiffnessCoeff p kj * femTransportOp kj (x 3) r
      | 3 => femG2 p dt kj (A2 r) (αReOld r) (αImOld r) * x 1 r +
          femStiffnessCoeff p kj * femTransportOp kj (x 2) r +
          femStiffnessCoeff p kj * Δ (x 3) r := by
  fin_cases i <;> rfl

/-- Explicit `4`-component right-hand side vector `R = (0, 0, H₁, H₂)` of the linearized mixed
block system. -/
noncomputable def femRhsVec (p : PfcCoefficients) (dt : ℝ) {d : ℕ}
    (kj : EuclideanSpace ℝ (Fin d)) (αReOld αImOld symRe symIm : EuclideanSpace ℝ (Fin d) → ℝ)
    (r : EuclideanSpace ℝ (Fin d)) : Fin 4 → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => femH1 p dt kj (αReOld r) (symRe r)
  | 3 => femH2 p dt kj (αImOld r) (symIm r)

theorem femRhsVec_def (p : PfcCoefficients) (dt : ℝ) {d : ℕ}
    (kj : EuclideanSpace ℝ (Fin d)) (αReOld αImOld symRe symIm : EuclideanSpace ℝ (Fin d) → ℝ)
    (r : EuclideanSpace ℝ (Fin d)) (i : Fin 4) :
    femRhsVec p dt kj αReOld αImOld symRe symIm r i = match i with
      | 0 => 0
      | 1 => 0
      | 2 => femH1 p dt kj (αReOld r) (symRe r)
      | 3 => femH2 p dt kj (αImOld r) (symIm r) := by
  fin_cases i <;> rfl

private lemma amplitudeSq_update_re_im {M : ℕ} (z : Fin M → ℂ) (j : Fin M) (u w : ℝ) :
    amplitudeSq (Function.update z j ((u : ℂ) + Complex.I * (w : ℂ))) =
      2 * (u ^ 2 + w ^ 2) + 2 * ∑ l ∈ Finset.univ.erase j, ‖z l‖ ^ 2 := by
  classical
  rw [amplitudeSq_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self,
    norm_sq_re_add_I_im, mul_add]
  congr 2
  exact Finset.sum_congr rfl fun l hl ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]

private lemma hasDerivAt_cubic_lin (c b s₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * (s ^ 3 + b * s)) (c * (3 * s₀ ^ 2 + b)) s₀ := by
  have hd3 : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * s₀ ^ 2) s₀ := by simpa using hasDerivAt_pow 3 s₀
  have hd1 : HasDerivAt (fun s : ℝ ↦ b * s) b s₀ := by simpa using (hasDerivAt_id s₀).const_mul b
  exact (hd3.add hd1).const_mul c

/-- Accounting for the dependence of `A² = 2 ∑_l ‖η_l‖²` on the real component `u`, the derivative
of `u ↦ 3v ‖k_j‖² (A²(u) - (u² + w²)) u` at `u₀` equals `3v ‖k_j‖² (A²(u₀) + u₀² - w²)`, and its
first-order Newton-Raphson linearization equals
`3v ‖k_j‖² (A²(u₀) + u₀² - w²) u - 6 ‖k_j‖² v u₀³`. -/
theorem hasDerivAt_femCubic_re (p : PfcCoefficients) {d M : ℕ}
    (kj : EuclideanSpace ℝ (Fin d)) (z : Fin M → ℂ) (j : Fin M) (u₀ w : ℝ) :
    let f : ℝ → ℝ := fun u ↦ 3 * p.coeffV * ‖kj‖ ^ 2 *
      (amplitudeSq (Function.update z j ((u : ℂ) + Complex.I * (w : ℂ))) - (u ^ 2 + w ^ 2)) * u
    let A2₀ : ℝ := amplitudeSq (Function.update z j ((u₀ : ℂ) + Complex.I * (w : ℂ)))
    HasDerivAt f (3 * p.coeffV * ‖kj‖ ^ 2 * (A2₀ + u₀ ^ 2 - w ^ 2)) u₀ ∧
      ∀ u : ℝ, f u₀ + (3 * p.coeffV * ‖kj‖ ^ 2 * (A2₀ + u₀ ^ 2 - w ^ 2)) * (u - u₀) =
        3 * p.coeffV * ‖kj‖ ^ 2 * (A2₀ + u₀ ^ 2 - w ^ 2) * u -
          6 * ‖kj‖ ^ 2 * p.coeffV * u₀ ^ 2 * u₀ := by
  intro f A2₀
  let R : ℝ := 2 * ∑ l ∈ Finset.univ.erase j, ‖z l‖ ^ 2
  have hf_eq : f = fun u ↦ 3 * p.coeffV * ‖kj‖ ^ 2 * (u ^ 3 + (w ^ 2 + R) * u) := by
    ext u; dsimp [f, R]; rw [amplitudeSq_update_re_im]; ring
  have hA2₀ : A2₀ = 2 * (u₀ ^ 2 + w ^ 2) + R := amplitudeSq_update_re_im z j u₀ w
  refine ⟨?_, fun u ↦ by rw [congrFun hf_eq u₀, hA2₀]; ring⟩
  rw [hf_eq]
  exact (hasDerivAt_cubic_lin (3 * p.coeffV * ‖kj‖ ^ 2) (w ^ 2 + R) u₀).congr_deriv
    (by rw [hA2₀]; ring)

/-- Exact diagonal Newton-Raphson derivative and Taylor linearization of the cubic APFC term with
respect to the imaginary amplitude component `w`. -/
theorem hasDerivAt_femCubic_im (p : PfcCoefficients) {d M : ℕ}
    (kj : EuclideanSpace ℝ (Fin d)) (z : Fin M → ℂ) (j : Fin M) (u w₀ : ℝ) :
    let g : ℝ → ℝ := fun w ↦ 3 * p.coeffV * ‖kj‖ ^ 2 *
      (amplitudeSq (Function.update z j ((u : ℂ) + Complex.I * (w : ℂ))) - (u ^ 2 + w ^ 2)) * w
    let A2₀ : ℝ := amplitudeSq (Function.update z j ((u : ℂ) + Complex.I * (w₀ : ℂ)))
    HasDerivAt g (3 * p.coeffV * ‖kj‖ ^ 2 * (A2₀ + w₀ ^ 2 - u ^ 2)) w₀ ∧
      ∀ w : ℝ, g w₀ + (3 * p.coeffV * ‖kj‖ ^ 2 * (A2₀ + w₀ ^ 2 - u ^ 2)) * (w - w₀) =
        3 * p.coeffV * ‖kj‖ ^ 2 * (A2₀ + w₀ ^ 2 - u ^ 2) * w -
          6 * ‖kj‖ ^ 2 * p.coeffV * w₀ ^ 2 * w₀ := by
  intro g A2₀
  let R : ℝ := 2 * ∑ l ∈ Finset.univ.erase j, ‖z l‖ ^ 2
  have hg_eq : g = fun w ↦ 3 * p.coeffV * ‖kj‖ ^ 2 * (w ^ 3 + (u ^ 2 + R) * w) := by
    ext w; dsimp [g, R]; rw [amplitudeSq_update_re_im]; ring
  have hA2₀ : A2₀ = 2 * (u ^ 2 + w₀ ^ 2) + R := amplitudeSq_update_re_im z j u w₀
  refine ⟨?_, fun w ↦ by rw [congrFun hg_eq w₀, hA2₀]; ring⟩
  rw [hg_eq]
  exact (hasDerivAt_cubic_lin (3 * p.coeffV * ‖kj‖ ^ 2) (u ^ 2 + R) w₀).congr_deriv
    (by rw [hA2₀]; ring)

/-- For `dt ≠ 0`, `femBlockOp p dt kj A2 αReOld αImOld x r = femRhsVec ... r` holds if and only if
`(x 2, x 3)` satisfy the auxiliary relations for `ς_j` and `(x 0 - αReOld) / dt`,
`(x 1 - αImOld) / dt` satisfy the Newton-linearized backward-Euler update equations. -/
theorem femBlockOp_eq_femRhsVec_iff (p : PfcCoefficients) {dt : ℝ} (hdt : dt ≠ 0) {d : ℕ}
    (kj : EuclideanSpace ℝ (Fin d))
    (A2 αReOld αImOld symRe symIm : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin 4 → EuclideanSpace ℝ (Fin d) → ℝ) (r : EuclideanSpace ℝ (Fin d)) :
    femBlockOp p dt kj A2 αReOld αImOld x r =
        femRhsVec p dt kj αReOld αImOld symRe symIm r ↔
      x 2 r = Δ (x 0) r - femTransportOp kj (x 1) r ∧
      x 3 r = Δ (x 1) r + femTransportOp kj (x 0) r ∧
      (x 0 r - αReOld r) / dt = -‖kj‖ ^ 2 *
        (p.bZero * x 0 r + p.bX * (Δ (x 2) r - femTransportOp kj (x 3) r) +
          (3 * p.coeffV * (A2 r + αReOld r ^ 2 - αImOld r ^ 2) * x 0 r -
            6 * p.coeffV * αReOld r ^ 3) + symRe r) ∧
      (x 1 r - αImOld r) / dt = -‖kj‖ ^ 2 *
        (p.bZero * x 1 r + p.bX * (Δ (x 3) r + femTransportOp kj (x 2) r) +
          (3 * p.coeffV * (A2 r + αImOld r ^ 2 - αReOld r ^ 2) * x 1 r -
            6 * p.coeffV * αImOld r ^ 3) + symIm r) := by
  have hfin : (femBlockOp p dt kj A2 αReOld αImOld x r =
      femRhsVec p dt kj αReOld αImOld symRe symIm r) ↔
      femBlockOp p dt kj A2 αReOld αImOld x r 0 =
        femRhsVec p dt kj αReOld αImOld symRe symIm r 0 ∧
      femBlockOp p dt kj A2 αReOld αImOld x r 1 =
        femRhsVec p dt kj αReOld αImOld symRe symIm r 1 ∧
      femBlockOp p dt kj A2 αReOld αImOld x r 2 =
        femRhsVec p dt kj αReOld αImOld symRe symIm r 2 ∧
      femBlockOp p dt kj A2 αReOld αImOld x r 3 =
        femRhsVec p dt kj αReOld αImOld symRe symIm r 3 := by
    refine ⟨fun h ↦ by simp [h], fun ⟨h0, h1, h2, h3⟩ ↦ funext fun i ↦ ?_⟩
    fin_cases i <;> assumption
  rw [hfin]
  simp only [femBlockOp, femRhsVec, femG1_apply, femG2_apply, femH1_apply, femH2_apply,
    femStiffnessCoeff_apply, div_eq_iff hdt]
  have hinv : (1 / dt) * dt = 1 := one_div_mul_cancel hdt
  refine ⟨fun ⟨h0, h1, h2, h3⟩ ↦ ⟨by linarith, by linarith,
      by linear_combination dt * h2 - (x 0 r - αReOld r) * hinv,
      by linear_combination dt * h3 - (x 1 r - αImOld r) * hinv⟩,
    fun ⟨h0, h1, h2, h3⟩ ↦ ⟨by linarith, by linarith,
      mul_right_cancel₀ hdt (by linear_combination h2 + (x 0 r - αReOld r) * hinv),
      mul_right_cancel₀ hdt (by linear_combination h3 + (x 1 r - αImOld r) * hinv)⟩⟩

/-- At any fixed point `α^{(n+1)} = α^{(n)}` (`dt ≠ 0`), the `1 / dt` terms cancel identically and
`(A² + αRe² - αIm²) αRe - 2 αRe³ = (A² - (αRe² + αIm²)) αRe`, recovering the exact steady-state
real mixed APFC equations. -/
theorem femBlockOp_steady_iff (p : PfcCoefficients) {dt : ℝ} (hdt : dt ≠ 0) {d : ℕ}
    (kj : EuclideanSpace ℝ (Fin d)) (A2 symRe symIm : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin 4 → EuclideanSpace ℝ (Fin d) → ℝ) (r : EuclideanSpace ℝ (Fin d)) :
    femBlockOp p dt kj A2 (x 0) (x 1) x r = femRhsVec p dt kj (x 0) (x 1) symRe symIm r ↔
      x 2 r = Δ (x 0) r - femTransportOp kj (x 1) r ∧
      x 3 r = Δ (x 1) r + femTransportOp kj (x 0) r ∧
      ‖kj‖ ^ 2 * (p.bZero * x 0 r + p.bX * (Δ (x 2) r - femTransportOp kj (x 3) r) +
        3 * p.coeffV * (A2 r - (x 0 r ^ 2 + x 1 r ^ 2)) * x 0 r + symRe r) = 0 ∧
      ‖kj‖ ^ 2 * (p.bZero * x 1 r + p.bX * (Δ (x 3) r + femTransportOp kj (x 2) r) +
        3 * p.coeffV * (A2 r - (x 0 r ^ 2 + x 1 r ^ 2)) * x 1 r + symIm r) = 0 := by
  rw [femBlockOp_eq_femRhsVec_iff p hdt]
  simp only [sub_self, zero_div]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor <;> rintro ⟨h2, h3⟩ <;> exact ⟨by linear_combination h2, by linear_combination h3⟩

/-! ### Spatial Mesh-Adaptivity Indicator $\nabla(A^2)$ -/

/-- Exact Fréchet derivative of the order-parameter field `A²(r) = amplitudeSqField η r`:
`D(A²)(r)(ξ) = 4 ∑ j, Re(D(η_j)(r)(ξ) · conj(η_j(r)))`. -/
theorem fderiv_amplitudeSqField_apply {d M : ℕ} {η : Fin M → EuclideanSpace ℝ (Fin d) → ℂ}
    {r : EuclideanSpace ℝ (Fin d)} (hη : ∀ j : Fin M, DifferentiableAt ℝ (η j) r)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (amplitudeSqField η) r ξ =
      4 * ∑ j : Fin M, (fderiv ℝ (η j) r ξ * starRingEnd ℂ (η j r)).re := by
  have hterm : ∀ j : Fin M, HasFDerivAt (fun x ↦ ‖η j x‖ ^ 2)
      ((2 : ℝ) • ((Complex.reCLM.comp (fderiv ℝ (η j) r)).smulRight (η j r).re +
        (Complex.imCLM.comp (fderiv ℝ (η j) r)).smulRight (η j r).im)) r := fun j ↦ by
    have hre : HasFDerivAt (fun x ↦ (η j x).re) (Complex.reCLM.comp (fderiv ℝ (η j) r)) r :=
      Complex.reCLM.hasFDerivAt.comp r (hη j).hasFDerivAt
    have him : HasFDerivAt (fun x ↦ (η j x).im) (Complex.imCLM.comp (fderiv ℝ (η j) r)) r :=
      Complex.imCLM.hasFDerivAt.comp r (hη j).hasFDerivAt
    rw [show (fun x ↦ ‖η j x‖ ^ 2) = fun x ↦ (η j x).re * (η j x).re + (η j x).im * (η j x).im by
      ext x; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]]
    refine ((hre.mul hre).add (him.mul him)).congr_fderiv ?_
    ext v
    simp only [smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
    ring
  have hsum : HasFDerivAt (amplitudeSqField η) ((2 : ℝ) • ∑ j : Fin M,
      (2 : ℝ) • ((Complex.reCLM.comp (fderiv ℝ (η j) r)).smulRight (η j r).re +
        (Complex.imCLM.comp (fderiv ℝ (η j) r)).smulRight (η j r).im)) r := by
    rw [show amplitudeSqField η = fun r ↦ (2 : ℝ) * ∑ j : Fin M, ‖η j r‖ ^ 2 by
      ext x; rw [amplitudeSqField_apply, amplitudeSq_apply]]
    exact (HasFDerivAt.fun_sum fun j _ ↦ hterm j).const_mul 2
  rw [hsum.fderiv]
  simp only [smul_apply, sum_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- On any phase with spatially constant mode moduli `‖η_j(x)‖ = φ_j`, the adaptivity indicator
`∇(A²)` vanishes identically. -/
theorem fderiv_amplitudeSqField_eq_zero_of_const_norm {d M : ℕ}
    {η : Fin M → EuclideanSpace ℝ (Fin d) → ℂ} {φ : Fin M → ℝ}
    (hnorm : ∀ j : Fin M, ∀ x : EuclideanSpace ℝ (Fin d), ‖η j x‖ = φ j)
    (r : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (amplitudeSqField η) r = 0 := by
  rw [show amplitudeSqField η = fun _ ↦ 2 * ∑ j : Fin M, φ j ^ 2 by
    ext x; simp [amplitudeSqField_apply, amplitudeSq_apply, hnorm]]
  exact fderiv_const_apply (2 * ∑ j : Fin M, φ j ^ 2)

end Papers.arxiv_2410_22720
