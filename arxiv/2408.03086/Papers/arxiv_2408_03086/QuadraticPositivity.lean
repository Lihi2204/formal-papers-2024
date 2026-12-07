/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz-Jürgen Schmidt, "A generalization of
   the Choi isomorphism with application to open quantum systems", arXiv:2408.03086,
   https://arxiv.org/abs/2408.03086v3, DOI: https://doi.org/10.1515/zna-2026-0002. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2408_03086.SecondOrderGKS

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Matrix.Mul

/-!
# Unitarity of Schrödinger Evolution and Second-Order GKS Positivity

Formalization of the unitarity of local-in-time Schrödinger evolutions and the quadratic positivity
analysis of the truncated second-order GKS matrix $Q(t) = g_0 + t g_1 + t^2 g_2$ in Subsection
6.3 of `GCI_8.tex` (arXiv:2408.03086) under standard
Lean axioms.

Because the rank-one coherent contribution $c_\alpha c_\beta$ cancels identically in the Schur
complement / completed-square coordinate $z = \sqrt{N} w_0 + \mathrm{i} t \sum_\alpha c_\alpha
w_\alpha$, the quadratic form $\langle w \mid Q(t) \mid w \rangle$ is bounded below by
$\tfrac{1}{4}|z|^2 + t^2 \langle w_s \mid D \mid w_s \rangle - C |t|^3 \|w_s\|^2$. Consequently:
- Every pure-environment open-system evolution satisfies
  $Q(t) + C |t|^3 \mathbbm{1} \ge 0$ near $t = 0$ (`quadratic_gks_asymptotic_posSemidef`),
  matching $g(t) \ge 0$ up to the $O(t^3)$ remainder neglected in $Q(t)$.
- When the dissipative Gram matrix $D$ is strictly positive definite, $Q(t)$ is positive
  semidefinite near $t = 0$ and strictly positive definite for all sufficiently small $t \neq 0$
  (`quadratic_gks_posSemidef_of_dissipative`, `quadratic_gks_posDef_of_dissipative`).

## Main declarations

- **Schrödinger unitarity and Hamiltonian invariance**: `isUnitaryOp_of_schrodinger`,
  `isSelfAdjoint_totalHamiltonian`, `exists_totalHamiltonian_eq_of_isSelfAdjoint`.
- **Quadratic-form identity and asymptotic lower bound**: `quadratic_gks_quadForm_eq`,
  `quadratic_gks_quadForm_lowerBound`, `quadratic_gks_asymptotic_posSemidef`.
- **Strict-dissipation positivity and full open-system theorem**:
  `quadratic_gks_posSemidef_of_dissipative`, `quadratic_gks_posDef_of_dissipative`,
  `gksMatrix_openSystemEvolutionOp_asymptotic_posSemidef`.

## Source correspondence

Cites `GCI_8.tex`: Subsection 6.3,
 (`isUnitaryOp_of_schrodinger`), –
(`isSelfAdjoint_totalHamiltonian`, `exists_totalHamiltonian_eq_of_isSelfAdjoint`),
and the second-order positivity analysis following  and
(`quadratic_gks_quadForm_eq`, `quadratic_gks_quadForm_lowerBound`,
`quadratic_gks_asymptotic_posSemidef`, `quadratic_gks_posSemidef_of_dissipative`,
`quadratic_gks_posDef_of_dissipative`, `gksMatrix_openSystemEvolutionOp_asymptotic_posSemidef`).

## Formalization notes

- In Subsection 6.3, the paper infers positive semidefiniteness of the truncated quadratic
  approximation $g_0 + t g_1 + t^2 g_2$ unconditionally around $t = 0$; `quadratic_gks_quadForm_eq`
  and `quadratic_gks_asymptotic_posSemidef` isolate the exact $O(|t|^3)$ margin and strict
  $D > 0$ sufficient condition, while `PauliUnitaryCounterexamples` disproves
  unconditional positive semidefiniteness when $D = 0$ and $(g_2)_{00} < 0$.
-/

public section

noncomputable section

open scoped Asymptotics ComplexConjugate ComplexOrder InnerProductSpace Matrix Topology
  TensorProduct

namespace Papers.arxiv_2408_03086

/-! ### 1. Schrödinger unitarity and Hamiltonian reductions -/

section UnitarityAndHamiltonian

/-- Local unitarity from the Schrödinger equation: if $U(0) = 1$, $K(s)$ is self-adjoint near
$s = 0$, and $U'(s) = -\mathrm{i} K(s) U(s)$ near $s = 0$, then $U(t)$ is unitary on a
neighborhood of $t = 0$. -/
theorem isUnitaryOp_of_schrodinger {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    [FiniteDimensional ℂ M] {U K : ℝ → M →ₗ[ℂ] M} (hU0 : U 0 = 1)
    (hKsa : ∀ᶠ s in 𝓝 (0 : ℝ), IsSelfAdjoint (K s))
    (hU : ∀ᶠ s in 𝓝 (0 : ℝ), HasOpDerivAt U (-(Complex.I • (K s ∘ₗ U s))) s) :
    ∀ᶠ t in 𝓝 (0 : ℝ), IsUnitaryOp (U t) := by
  rcases Metric.eventually_nhds_iff.mp (hKsa.and hU) with ⟨δ, hδ, hball⟩
  let S : Set ℝ := Set.Ioo (-δ) δ
  have hS_nhds : S ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hδ
  let F : ℝ → (M →L[ℂ] M) := fun s ↦ LinearMap.toContinuousLinearMap (star (U s) ∘ₗ U s)
  have hF_deriv : ∀ s ∈ S, HasDerivAt F 0 s := by
    intro s hs
    have hdist : dist s 0 < δ := by rw [Real.dist_0_eq_abs, abs_lt]; exact hs
    obtain ⟨hKs, hUs⟩ := hball hdist
    have hstar_val : star (-(Complex.I • (K s ∘ₗ U s))) = Complex.I • (star (U s) ∘ₗ K s) := by
      change star (-(Complex.I • (K s * U s))) = Complex.I • (star (U s) * K s)
      rw [star_neg, star_smul, star_mul, hKs.star_eq, Complex.star_def, Complex.conj_I,
        neg_smul, neg_neg]
    have hstarU : HasOpDerivAt (fun u ↦ star (U u)) (Complex.I • (star (U s) ∘ₗ K s)) s :=
      hstar_val ▸ hUs.starOp
    have hprod := hstarU.comp hUs
    have hzero : (Complex.I • (star (U s) ∘ₗ K s)) ∘ₗ U s +
        star (U s) ∘ₗ (-(Complex.I • (K s ∘ₗ U s))) = 0 := by
      refine LinearMap.ext fun v ↦ ?_
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.neg_apply, map_neg, map_smul, LinearMap.zero_apply]
      module
    have h0 : HasOpDerivAt (fun u ↦ star (U u) ∘ₗ U u) 0 s := hzero ▸ hprod
    simpa only [map_zero] using (hasOpDerivAt_iff_toContinuousLinearMap _ _ s).mp h0
  have hF_diff : DifferentiableOn ℝ F S :=
    fun s hs ↦ (hF_deriv s hs).differentiableAt.differentiableWithinAt
  have hF_eq : S.EqOn (deriv F) 0 := fun s hs ↦ (hF_deriv s hs).deriv
  have h0S : (0 : ℝ) ∈ S := ⟨by linarith, hδ⟩
  filter_upwards [hS_nhds] with t ht
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hF_diff hF_eq ht h0S
  have hleft : star (U t) ∘ₗ U t = 1 := by
    have hclm : F t = F 0 := hconst
    have hlm := congrArg ContinuousLinearMap.toLinearMap hclm
    change star (U t) ∘ₗ U t = star (U 0) ∘ₗ U 0 at hlm
    rw [hU0, star_one, Module.End.one_eq_id, LinearMap.comp_id] at hlm
    exact hlm
  let e := stdOrthonormalBasis ℂ M
  have hmat_left : opToMatrix e (star (U t)) * opToMatrix e (U t) = 1 := by
    rw [← map_mul]
    change opToMatrix e (star (U t) ∘ₗ U t) = 1
    rw [hleft, map_one]
  have hmat_right : opToMatrix e (U t) * opToMatrix e (star (U t)) = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq _ _ ℂ rfl).mp hmat_left
  have hright : U t ∘ₗ star (U t) = 1 := by
    refine (opToMatrix e).injective ?_
    change opToMatrix e (U t * star (U t)) = opToMatrix e 1
    rw [map_mul, map_one, hmat_right]
  exact (isUnitaryOp_iff _).mpr ⟨hleft, hright⟩

/-- Self-adjointness of `totalHamiltonian F eE h hE v` from self-adjointness of `F (some α)`,
`envHamiltonian eE hE`, and the conjugation symmetry of `v`. -/
theorem isSelfAdjoint_totalHamiltonian {H H_E ι₀ ιE : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [NormedAddCommGroup H_E]
    [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E] [Fintype ι₀] [Fintype ιE]
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsHSOrthonormalBasis F)
    (hFsa : ∀ α : ι₀, IsSelfAdjoint (F (some α))) (eE : OrthonormalBasis ιE ℂ H_E)
    (h : ι₀ → ℝ) {hE : ιE × ιE → ℂ} (hHEsa : IsSelfAdjoint (envHamiltonian eE hE))
    {v : ι₀ → ιE × ιE → ℂ} (hv : ∀ (α : ι₀) (p : ιE × ιE), v α p = star (v α p.swap)) :
    IsSelfAdjoint (totalHamiltonian F eE h hE v) := by
  have hS : IsSelfAdjoint (systemHamiltonian F h) := by
    rw [IsSelfAdjoint, systemHamiltonian_def, star_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, (hFsa α).star_eq]
  have hInt : IsSelfAdjoint (interactionHamiltonian F eE v) :=
    (isSelfAdjoint_interactionHamiltonian_iff hF hFsa eE v).mpr hv
  have star_tmap (A : H →ₗ[ℂ] H) (B : H_E →ₗ[ℂ] H_E) :
      star (TensorProduct.map A B) = TensorProduct.map (star A) (star B) := by
    rw [← tensorOpEquiv_tmul, ← map_star, TensorProduct.star_tmul, tensorOpEquiv_tmul]
  have h1 : IsSelfAdjoint (TensorProduct.map (systemHamiltonian F h) (1 : H_E →ₗ[ℂ] H_E)) := by
    rw [IsSelfAdjoint, star_tmap, hS.star_eq, star_one]
  have h2 : IsSelfAdjoint (TensorProduct.map (1 : H →ₗ[ℂ] H) (envHamiltonian eE hE)) := by
    rw [IsSelfAdjoint, star_tmap, star_one, hHEsa.star_eq]
  rw [totalHamiltonian_def]
  rw [IsSelfAdjoint, star_add, star_add, h1.star_eq, h2.star_eq, hInt.star_eq]

/-- Subtracting a real scalar multiple of the identity leaves `reducedFirstDerivOp` unchanged. -/
theorem reducedFirstDerivOp_sub_smul_one {H H_E : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [NormedAddCommGroup H_E]
    [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E]
    (K₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)) (c : ℂ) (ρE : H_E →ₗ[ℂ] H_E) :
    reducedFirstDerivOp (K₀ - c • (1 : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E))) ρE =
      reducedFirstDerivOp K₀ ρE := by
  refine LinearMap.ext fun ρ₀ ↦ ?_
  have hcomm : opCommutator (K₀ - c • (1 : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)))
      (TensorProduct.map ρ₀ ρE) = opCommutator K₀ (TensorProduct.map ρ₀ ρE) := by
    ext x
    simp [opCommutator_def]
  simp only [reducedFirstDerivOp_apply, hcomm]

/-- Subtracting a real scalar multiple of the identity from $K_0$ leaves `reducedSecondDerivOp`
unchanged. -/
theorem reducedSecondDerivOp_sub_smul_one {H H_E : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [NormedAddCommGroup H_E]
    [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E]
    (K₀ K'₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)) (c : ℂ) (ρE : H_E →ₗ[ℂ] H_E) :
    reducedSecondDerivOp (K₀ - c • (1 : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E))) K'₀ ρE =
      reducedSecondDerivOp K₀ K'₀ ρE := by
  refine LinearMap.ext fun ρ₀ ↦ ?_
  have hcomm (X : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)) :
      opCommutator (K₀ - c • (1 : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E))) X = opCommutator K₀ X := by
    ext x
    simp [opCommutator_def]
  simp only [reducedSecondDerivOp_apply, hcomm]

/-- Any self-adjoint bipartite Hamiltonian $K_0$ (even with nonzero trace) equals a scalar shift
$K̃_0 + \lambda \mathbbm{1}$ with $K̃_0 = \mathrm{totalHamiltonian}\,F\,e_E\,h\,h_E\,v$, matching
$K_0$ identically in `reducedFirstDerivOp`, `reducedSecondDerivOp`, `gksFirstOrder`, and
`gksSecondOrder`. -/
theorem exists_totalHamiltonian_eq_of_isSelfAdjoint {H H_E ι₀ ιE : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [NormedAddCommGroup H_E]
    [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E] [Fintype ι₀] [Fintype ιE]
    [Nontrivial H_E] {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F)
    (hFsa : ∀ α : ι₀, IsSelfAdjoint (F (some α))) (eE : OrthonormalBasis ιE ℂ H_E)
    {K₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)} (hK₀ : IsSelfAdjoint K₀) :
    ∃ (h : ι₀ → ℝ) (hE : ιE × ιE → ℂ) (v : ι₀ → ιE × ιE → ℂ),
      envHamiltonian eE hE ∈ tracelessHermitianSubspace H_E ∧
      (∀ (α : ι₀) (p : ιE × ιE), v α p = star (v α p.swap)) ∧
      IsSelfAdjoint (totalHamiltonian F eE h hE v) ∧
      (∀ ρE, gksFirstOrder F K₀ ρE = gksFirstOrder F (totalHamiltonian F eE h hE v) ρE) ∧
      (∀ K'₀ ρE, gksSecondOrder F K₀ K'₀ ρE =
        gksSecondOrder F (totalHamiltonian F eE h hE v) K'₀ ρE) := by
  have : Nontrivial H := hF.nontrivial
  let d : ℕ := Module.finrank ℂ (H ⊗[ℂ] H_E)
  have hdpos : 0 < d := by
    dsimp [d]
    rw [Module.finrank_tensorProduct]
    exact mul_pos Module.finrank_pos Module.finrank_pos
  have hdne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdpos.ne'
  let lam : ℂ := K₀.trace ℂ (H ⊗[ℂ] H_E) / (d : ℂ)
  have htr_im : (K₀.trace ℂ (H ⊗[ℂ] H_E)).im = 0 := by
    have hconj : star (K₀.trace ℂ (H ⊗[ℂ] H_E)) = K₀.trace ℂ (H ⊗[ℂ] H_E) := by
      rw [← hsInner_one_right, hsInner_def, Module.End.one_eq_id, LinearMap.comp_id, hK₀.star_eq]
    rw [← Complex.conj_eq_iff_im, ← Complex.star_def, hconj]
  have hlam_star : star lam = lam := by
    have hlam_im : lam.im = 0 := by
      simp [lam, Complex.div_im, htr_im]
    rw [Complex.star_def, Complex.conj_eq_iff_im, hlam_im]
  let K0' : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E) :=
    K₀ - lam • (1 : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E))
  have hK0'_mem : K0' ∈ tracelessHermitianSubspace (H ⊗[ℂ] H_E) := by
    rw [mem_tracelessHermitianSubspace_iff]
    refine ⟨?_, ?_⟩
    · rw [IsSelfAdjoint, star_sub, star_smul, star_one, hK₀.star_eq, hlam_star]
    · simp only [K0', map_sub, map_smul, Module.End.one_eq_id, LinearMap.trace_id, smul_eq_mul,
        lam]
      rw [div_mul_cancel₀ _ hdne, sub_self]
  obtain ⟨h, hE, v, hhE, hv, _, hK0'_eq⟩ :=
    exists_totalHamiltonian_eq hF.1 hF.2 hFsa eE hK0'_mem
  have htotal_sa : IsSelfAdjoint (totalHamiltonian F eE h hE v) := by
    rw [← hK0'_eq]
    exact ((mem_tracelessHermitianSubspace_iff _).mp hK0'_mem).1
  refine ⟨h, hE, v, hhE, hv, htotal_sa, fun ρE ↦ ?_, fun K'₀ ρE ↦ ?_⟩
  · rw [gksFirstOrder_def, gksFirstOrder_def, ← hK0'_eq]
    exact congrArg (gksMatrix F) (reducedFirstDerivOp_sub_smul_one K₀ lam ρE).symm
  · rw [gksSecondOrder_def, gksSecondOrder_def, ← hK0'_eq]
    exact congrArg (fun M ↦ (2⁻¹ : ℂ) • M)
      (congrArg (gksMatrix F) (reducedSecondDerivOp_sub_smul_one K₀ K'₀ lam ρE).symm)

end UnitarityAndHamiltonian

/-! ### 2. Quadratic-form identity, lower bound, and strict-dissipation positivity -/

section QuadraticPositivity

private lemma re_dotProduct_mulVec_of_isHermitian {α : Type*} [Fintype α]
    {M : Matrix α α ℂ} (hM : M.IsHermitian) (w : α → ℂ) :
    (star w ⬝ᵥ (M *ᵥ w)).im = 0 ∧ (0 ≤ star w ⬝ᵥ (M *ᵥ w) ↔ 0 ≤ (star w ⬝ᵥ (M *ᵥ w)).re) := by
  have hconj : star (star w ⬝ᵥ (M *ᵥ w)) = star w ⬝ᵥ (M *ᵥ w) := by
    calc star (star w ⬝ᵥ (M *ᵥ w))
        = ∑ a, (∑ b, star (w b) * star (M a b)) * w a := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul, star_star]
      _ = ∑ b, star (w b) * ∑ a, M b a * w a := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
            have hba := congrArg (fun N : Matrix α α ℂ ↦ N b a) hM.eq
            simp only [Matrix.conjTranspose_apply] at hba
            rw [hba, mul_assoc]
      _ = star w ⬝ᵥ (M *ᵥ w) := rfl
  have him : (star w ⬝ᵥ (M *ᵥ w)).im = 0 := by
    rw [← Complex.conj_eq_iff_im, ← Complex.star_def, hconj]
  refine ⟨him, ?_⟩
  rw [Complex.nonneg_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, him.symm⟩⟩

/-- Exact completed-square identity for the quadratic GKS matrix
$Q(t) = g_0 + t g_1 + t^2 g_2$: setting
$S = \sum_\alpha (h^\alpha + v^{\alpha,(i_0,i_0)}) w_{\mathrm{some}\,\alpha}$ and
$R = \sum_\beta (g_2)_{0,\mathrm{some}\,\beta} w_{\mathrm{some}\,\beta}$, the real quadratic form
$\mathrm{Re}\langle w \mid Q(t) \mid w \rangle$ decomposes identically as
$|\sqrt{N} w_0 + \mathrm{i} t S|^2 + t^2 \mathrm{Re}\langle w_s \mid D \mid w_s \rangle +
t^2 (g_2)_{00}^{\mathrm{re}} |w_0|^2 + 2 t^2 \mathrm{Re}(\overline{w_0} R)$. -/
theorem quadratic_gks_quadForm_eq {H H_E ι₀ ιE : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [NormedAddCommGroup H_E]
    [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E] [Fintype ι₀] [Fintype ιE] [DecidableEq ιE]
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F)
    (hFsa : ∀ α : ι₀, IsSelfAdjoint (F (some α))) (eE : OrthonormalBasis ιE ℂ H_E)
    (h : ι₀ → ℝ) (hE : ιE × ιE → ℂ) {v : ι₀ → ιE × ιE → ℂ}
    (hv : ∀ (α : ι₀) (p : ιE × ιE), v α p = star (v α p.swap))
    (hKsa : IsSelfAdjoint (totalHamiltonian F eE h hE v))
    {K'₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)} (hK'sa : IsSelfAdjoint K'₀) (i₀ : ιE)
    (t : ℝ) (w : Option ι₀ → ℂ) :
    let g₀ := gksZeroOrder F
    let g₁ := gksFirstOrder F (totalHamiltonian F eE h hE v) (matrixUnitOp eE i₀ i₀)
    let g₂ := gksSecondOrder F (totalHamiltonian F eE h hE v) K'₀ (matrixUnitOp eE i₀ i₀)
    let Q := g₀ + (t : ℂ) • g₁ + ((t ^ 2 : ℝ) : ℂ) • g₂
    let c : ι₀ → ℂ := fun α ↦ (h α : ℂ) + v α (i₀, i₀)
    let ws : ι₀ → ℂ := fun α ↦ w (some α)
    let S : ℂ := ∑ α : ι₀, c α * ws α
    let R : ℂ := ∑ β : ι₀, g₂ none (some β) * ws β
    let z : ℂ := (Real.sqrt (Module.finrank ℂ H) : ℂ) * w none + Complex.I * (t : ℂ) * S
    (star w ⬝ᵥ (Q *ᵥ w)).re =
      ‖z‖ ^ 2 + t ^ 2 * (star ws ⬝ᵥ (dissipativeGramMatrix v i₀ *ᵥ ws)).re +
        t ^ 2 * (g₂ none none).re * ‖w none‖ ^ 2 +
        2 * t ^ 2 * (star (w none) * R).re := by
  intro g₀ g₁ g₂ Q c ws S R z
  have hN : 0 < Module.finrank ℂ H := by have := hF.nontrivial; exact Module.finrank_pos
  have hsN_sq : (Real.sqrt (Module.finrank ℂ H) : ℂ) *
      (Real.sqrt (Module.finrank ℂ H) : ℂ) = (Module.finrank ℂ H : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hc_star (α : ι₀) : star (c α) = c α := by
    dsimp [c]
    rw [map_add, Complex.conj_ofReal]
    congr 1
    rw [Complex.conj_eq_iff_im]
    exact im_interaction_diag_eq_zero hv α i₀
  have hρE_sa : IsSelfAdjoint (matrixUnitOp eE i₀ i₀) :=
    (isDensityOp_matrixUnitOp_diag eE i₀).1.isSelfAdjoint
  have hg2_herm : g₂.IsHermitian := isHermitian_gksSecondOrder hF.1 hKsa hK'sa hρE_sa
  have hg2_row (α : ι₀) : g₂ (some α) none = star (g₂ none (some α)) := by
    have h0 := congrArg (fun M : Matrix (Option ι₀) (Option ι₀) ℂ ↦ M none (some α)) hg2_herm.eq
    simpa [Matrix.conjTranspose_apply] using congrArg star h0
  have hg2_none_im : (g₂ none none).im = 0 := by
    have h0 := congrArg (fun M : Matrix (Option ι₀) (Option ι₀) ℂ ↦ M none none) hg2_herm.eq
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at h0
    exact Complex.conj_eq_iff_im.mp h0
  have hg0_qf : star w ⬝ᵥ (g₀ *ᵥ w) = (Module.finrank ℂ H : ℂ) * (star (w none) * w none) := by
    rw [dotProduct, Fintype.sum_option]
    have h0 : (g₀ *ᵥ w) none = (Module.finrank ℂ H : ℂ) * w none := by
      simp [g₀, Matrix.mulVec, dotProduct, gksZeroOrder_apply hF]
    have hs (α : ι₀) : (g₀ *ᵥ w) (some α) = 0 := by
      simp [g₀, Matrix.mulVec, dotProduct, gksZeroOrder_apply hF]
    simp [Pi.star_apply, h0, hs]
    ring
  have hg1_qf : star w ⬝ᵥ (g₁ *ᵥ w) =
      Complex.I * (Real.sqrt (Module.finrank ℂ H) : ℂ) *
        (star (w none) * S - star S * w none) := by
    rw [dotProduct, Fintype.sum_option]
    have h0 : (g₁ *ᵥ w) none =
        Complex.I * (Real.sqrt (Module.finrank ℂ H) : ℂ) * S := by
      simp only [g₁, Matrix.mulVec, dotProduct, gksFirstOrder_totalHamiltonian_apply hF hFsa,
        Fintype.sum_option, zero_mul, zero_add]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      dsimp [c, ws]; ring
    have hs (α : ι₀) : (g₁ *ᵥ w) (some α) =
        -(Complex.I * (Real.sqrt (Module.finrank ℂ H) : ℂ) * c α) * w none := by
      simp [g₁, Matrix.mulVec, dotProduct, gksFirstOrder_totalHamiltonian_apply hF hFsa,
        Fintype.sum_option, c]
    simp_rw [Pi.star_apply, h0, hs]
    have hsum : (∑ α : ι₀, star (w (some α)) *
        (-(Complex.I * (Real.sqrt (Module.finrank ℂ H) : ℂ) * c α) * w none)) =
        -(Complex.I * (Real.sqrt (Module.finrank ℂ H) : ℂ) * star S * w none) := by
      have hterm (α : ι₀) : star (w (some α)) *
          (-(Complex.I * (Real.sqrt (Module.finrank ℂ H) : ℂ) * c α) * w none) =
          -(Complex.I * (Real.sqrt (Module.finrank ℂ H) : ℂ) * star (c α * ws α) * w none) := by
        rw [star_mul, hc_star α]
        dsimp [ws]; ring
      simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← star_sum]
      rfl
    rw [hsum]
    ring
  have hg2_qf : star w ⬝ᵥ (g₂ *ᵥ w) =
      g₂ none none * (star (w none) * w none) + (star (w none) * R + star R * w none) +
        (star S * S + star ws ⬝ᵥ (dissipativeGramMatrix v i₀ *ᵥ ws)) := by
    rw [dotProduct, Fintype.sum_option]
    have h0 : (g₂ *ᵥ w) none = g₂ none none * w none + R := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_option]
    have hs (α : ι₀) : (g₂ *ᵥ w) (some α) =
        g₂ (some α) none * w none + c α * S + (dissipativeGramMatrix v i₀ *ᵥ ws) α := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_option]
      have hsub : ∑ β : ι₀, g₂ (some α) (some β) * w (some β) =
          c α * S + (dissipativeGramMatrix v i₀ *ᵥ ws) α := by
        calc ∑ β : ι₀, g₂ (some α) (some β) * w (some β)
            = ∑ β : ι₀, (c α * c β + dissipativeGramMatrix v i₀ α β) * ws β := by
                refine Finset.sum_congr rfl fun β _ ↦ ?_
                dsimp [g₂]
                rw [gksSecondOrder_totalHamiltonian_some hF hFsa eE h hE hv K'₀ i₀]
          _ = ∑ β : ι₀, (c α * (c β * ws β) + dissipativeGramMatrix v i₀ α β * ws β) :=
                Finset.sum_congr rfl fun β _ ↦ by ring
          _ = c α * S + (dissipativeGramMatrix v i₀ *ᵥ ws) α := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
      rw [hsub, add_assoc]
    simp_rw [Pi.star_apply, h0, hs, mul_add, Finset.sum_add_distrib]
    have hR' : (∑ α : ι₀, star (ws α) * (g₂ (some α) none * w none)) = star R * w none := by
      have hterm (α : ι₀) : star (ws α) * (g₂ (some α) none * w none) =
          star (g₂ none (some α) * ws α) * w none := by
        rw [hg2_row α, star_mul]; ring
      simp_rw [hterm, ← Finset.sum_mul, ← star_sum]
      rfl
    have hS' : (∑ α : ι₀, star (ws α) * (c α * S)) = star S * S := by
      have hterm (α : ι₀) : star (ws α) * (c α * S) = star (c α * ws α) * S := by
        rw [star_mul, hc_star α]; ring
      simp_rw [hterm, ← Finset.sum_mul, ← star_sum]
      rfl
    have hD_dot : (∑ α : ι₀, star (w (some α)) * (dissipativeGramMatrix v i₀ *ᵥ ws) α) =
        star ws ⬝ᵥ (dissipativeGramMatrix v i₀ *ᵥ ws) := rfl
    dsimp only [ws] at hR' hS'
    rw [hR', hS', hD_dot]
    ring
  have hQ_complex : star w ⬝ᵥ (Q *ᵥ w) =
      star z * z + ((t ^ 2 : ℝ) : ℂ) * (star ws ⬝ᵥ (dissipativeGramMatrix v i₀ *ᵥ ws)) +
        ((t ^ 2 : ℝ) : ℂ) * g₂ none none * (star (w none) * w none) +
        ((t ^ 2 : ℝ) : ℂ) * (star (w none) * R + star R * w none) := by
    have hexpand : star w ⬝ᵥ (Q *ᵥ w) =
        star w ⬝ᵥ (g₀ *ᵥ w) + (t : ℂ) * (star w ⬝ᵥ (g₁ *ᵥ w)) +
          ((t ^ 2 : ℝ) : ℂ) * (star w ⬝ᵥ (g₂ *ᵥ w)) := by
      dsimp only [Q]
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
    rw [hexpand, hg0_qf, hg1_qf, hg2_qf]
    have hstar_z : star z = (Real.sqrt (Module.finrank ℂ H) : ℂ) * star (w none) -
        Complex.I * (t : ℂ) * star S := by
      dsimp [z]
      rw [map_add, map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_ofReal]
      ring
    rw [hstar_z, show ((t ^ 2 : ℝ) : ℂ) = (t : ℂ) * (t : ℂ) by push_cast; ring]
    calc (Module.finrank ℂ H : ℂ) * (star (w none) * w none) +
          (t : ℂ) * (Complex.I * (Real.sqrt (Module.finrank ℂ H) : ℂ) *
            (star (w none) * S - star S * w none)) +
          (t : ℂ) * (t : ℂ) * (g₂ none none * (star (w none) * w none) +
            (star (w none) * R + star R * w none) +
            (star S * S + star ws ⬝ᵥ (dissipativeGramMatrix v i₀ *ᵥ ws)))
        = ((Real.sqrt (Module.finrank ℂ H) : ℂ) * (Real.sqrt (Module.finrank ℂ H) : ℂ)) *
            (star (w none) * w none) +
          (t : ℂ) * (Complex.I * (Real.sqrt (Module.finrank ℂ H) : ℂ) *
            (star (w none) * S - star S * w none)) +
          (t : ℂ) * (t : ℂ) * (g₂ none none * (star (w none) * w none) +
            (star (w none) * R + star R * w none) +
            (star S * S + star ws ⬝ᵥ (dissipativeGramMatrix v i₀ *ᵥ ws))) := by
            rw [hsN_sq]
      _ = _ := by
          dsimp [z]
          ring_nf
          rw [Complex.I_sq]
          ring
  have hre_z : (star z * z).re = ‖z‖ ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hre_g2w0 : (((t ^ 2 : ℝ) : ℂ) * g₂ none none * (star (w none) * w none)).re =
      t ^ 2 * (g₂ none none).re * ‖w none‖ ^ 2 := by
    have hg2_real : g₂ none none = ((g₂ none none).re : ℂ) := by
      have hc := Complex.re_add_im (g₂ none none)
      rw [hg2_none_im, Complex.ofReal_zero, zero_mul, add_zero] at hc
      exact hc.symm
    have hw0_real : star (w none) * w none = ((‖w none‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    conv_lhs => rw [hg2_real, hw0_real]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hre_R : (star (w none) * R + star R * w none).re = 2 * (star (w none) * R).re := by
    rw [Complex.add_re, show star R * w none = star (star (w none) * R) by rw [star_mul, star_star],
      Complex.star_def, Complex.conj_re]
    ring
  rw [hQ_complex, Complex.add_re, Complex.add_re, Complex.add_re, hre_z,
    Complex.re_ofReal_mul, hre_g2w0, Complex.re_ofReal_mul, hre_R]
  ring

/-- Uniform quadratic-form lower bound for $Q(t) = g_0 + t g_1 + t^2 g_2$ near $t = 0$: there exist
$C \ge 0$ and $\delta > 0$ such that for all $|t| < \delta$ and all vectors $w$,
$\tfrac{1}{4}|\sqrt{N} w_0 + \mathrm{i} t S|^2 + t^2 \mathrm{Re}\langle w_s \mid D \mid w_s \rangle
- C |t|^3 \sum_\alpha \|w_{\mathrm{some}\,\alpha}\|^2 \le
\mathrm{Re}\langle w \mid Q(t) \mid w \rangle$. -/
theorem quadratic_gks_quadForm_lowerBound {H H_E ι₀ ιE : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [NormedAddCommGroup H_E]
    [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E] [Fintype ι₀] [Fintype ιE] [DecidableEq ιE]
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F)
    (hFsa : ∀ α : ι₀, IsSelfAdjoint (F (some α))) (eE : OrthonormalBasis ιE ℂ H_E)
    (h : ι₀ → ℝ) (hE : ιE × ιE → ℂ) {v : ι₀ → ιE × ιE → ℂ}
    (hv : ∀ (α : ι₀) (p : ιE × ιE), v α p = star (v α p.swap))
    (hKsa : IsSelfAdjoint (totalHamiltonian F eE h hE v))
    {K'₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)} (hK'sa : IsSelfAdjoint K'₀) (i₀ : ιE) :
    ∃ (C : ℝ) (δ : ℝ), 0 ≤ C ∧ 0 < δ ∧
      ∀ (t : ℝ), |t| < δ → ∀ (w : Option ι₀ → ℂ),
        let g₀ := gksZeroOrder F
        let g₁ := gksFirstOrder F (totalHamiltonian F eE h hE v) (matrixUnitOp eE i₀ i₀)
        let g₂ := gksSecondOrder F (totalHamiltonian F eE h hE v) K'₀ (matrixUnitOp eE i₀ i₀)
        let Q := g₀ + (t : ℂ) • g₁ + ((t ^ 2 : ℝ) : ℂ) • g₂
        let c : ι₀ → ℂ := fun α ↦ (h α : ℂ) + v α (i₀, i₀)
        let ws : ι₀ → ℂ := fun α ↦ w (some α)
        let S : ℂ := ∑ α : ι₀, c α * ws α
        let z : ℂ := (Real.sqrt (Module.finrank ℂ H) : ℂ) * w none + Complex.I * (t : ℂ) * S
        (1 / 4 : ℝ) * ‖z‖ ^ 2 + t ^ 2 * (star ws ⬝ᵥ (dissipativeGramMatrix v i₀ *ᵥ ws)).re -
          C * |t| ^ 3 * ∑ α : ι₀, ‖ws α‖ ^ 2 ≤ (star w ⬝ᵥ (Q *ᵥ w)).re := by
  let N : ℝ := (Module.finrank ℂ H : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr (by have := hF.nontrivial; exact Module.finrank_pos)
  let sN : ℝ := Real.sqrt N
  have hsN : 0 < sN := Real.sqrt_pos.mpr hN
  have hsN_sq : sN ^ 2 = N := Real.sq_sqrt hN.le
  let g₂ := gksSecondOrder F (totalHamiltonian F eE h hE v) K'₀ (matrixUnitOp eE i₀ i₀)
  let c : ι₀ → ℂ := fun α ↦ (h α : ℂ) + v α (i₀, i₀)
  let A_c : ℝ := ∑ α : ι₀, ‖c α‖ ^ 2
  let A_r : ℝ := ∑ β : ι₀, ‖g₂ none (some β)‖ ^ 2
  let M₀ : ℝ := |(g₂ none none).re|
  have hAc : 0 ≤ A_c := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hAr : 0 ≤ A_r := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hM₀ : 0 ≤ M₀ := abs_nonneg _
  let C : ℝ := 4 * A_r / N + 2 * M₀ * A_c / N + (A_c + A_r) / sN
  let δ : ℝ := min 1 (sN / Real.sqrt (4 * (M₀ + 1)))
  have hden : 0 < 4 * (M₀ + 1) := by positivity
  have hδ : 0 < δ := lt_min one_pos (div_pos hsN (Real.sqrt_pos.mpr hden))
  refine ⟨C, δ, by positivity, hδ, fun t ht w ↦ ?_⟩
  intro g₀ g₁ g₂' Q c' ws S z
  have hq := quadratic_gks_quadForm_eq hF hFsa eE h hE hv hKsa hK'sa i₀ t w
  dsimp only at hq
  rw [hq]
  let R : ℂ := ∑ β : ι₀, g₂ none (some β) * ws β
  let W : ℝ := ∑ α : ι₀, ‖ws α‖ ^ 2
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_sq : ‖S‖ ^ 2 ≤ A_c * W := by
    calc ‖S‖ ^ 2 ≤ (∑ α : ι₀, ‖c α‖ * ‖ws α‖) ^ 2 := by
            have hnorm : ‖S‖ ≤ ∑ α : ι₀, ‖c α‖ * ‖ws α‖ := by
              simpa only [norm_mul] using norm_sum_le (Finset.univ : Finset ι₀) fun α ↦ c α * ws α
            exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ A_c * W := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun α ↦ ‖c α‖) (fun α ↦ ‖ws α‖)
  have hR_sq : ‖R‖ ^ 2 ≤ A_r * W := by
    calc ‖R‖ ^ 2 ≤ (∑ β : ι₀, ‖g₂ none (some β)‖ * ‖ws β‖) ^ 2 := by
            have hnorm : ‖R‖ ≤ ∑ β : ι₀, ‖g₂ none (some β)‖ * ‖ws β‖ := by
              simpa only [norm_mul] using
                norm_sum_le (Finset.univ : Finset ι₀) fun β ↦ g₂ none (some β) * ws β
            exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ A_r * W := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun β ↦ ‖g₂ none (some β)‖) (fun β ↦ ‖ws β‖)
  have ht1 : |t| ≤ 1 := (ht.trans_le (min_le_left _ _)).le
  have ht2_bound : t ^ 2 ≤ N / (4 * (M₀ + 1)) := by
    have ht_le : |t| ≤ sN / Real.sqrt (4 * (M₀ + 1)) := (ht.trans_le (min_le_right _ _)).le
    have hsq := pow_le_pow_left₀ (abs_nonneg t) ht_le 2
    rw [sq_abs, div_pow, hsN_sq, Real.sq_sqrt hden.le] at hsq
    exact hsq
  have ht4_le_t3 : t ^ 4 ≤ |t| ^ 3 := by
    calc t ^ 4 = |t| * |t| ^ 3 := by
          rw [show t ^ 4 = |t| ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
          ring
      _ ≤ 1 * |t| ^ 3 := mul_le_mul_of_nonneg_right ht1 (by positivity)
      _ = |t| ^ 3 := one_mul _
  have hw0_eq : w none = (z - Complex.I * (t : ℂ) * S) / (sN : ℂ) := by
    dsimp [z, sN, N]
    have hsN_c : (Real.sqrt (Module.finrank ℂ H) : ℂ) ≠ 0 := by exact_mod_cast hsN.ne'
    field_simp [hsN_c]
    ring
  have hw0_sq_bound : ‖w none‖ ^ 2 ≤ (2 * ‖z‖ ^ 2 + 2 * t ^ 2 * ‖S‖ ^ 2) / N := by
    have hnorm : ‖w none‖ ≤ (‖z‖ + |t| * ‖S‖) / sN := by
      rw [hw0_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hsN.le]
      refine div_le_div_of_nonneg_right ?_ hsN.le
      calc ‖z - Complex.I * (t : ℂ) * S‖
          ≤ ‖z‖ + ‖Complex.I * (t : ℂ) * S‖ := norm_sub_le _ _
        _ = ‖z‖ + |t| * ‖S‖ := by
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [div_pow, hsN_sq] at hsq
    have h2 : (‖z‖ + |t| * ‖S‖) ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * t ^ 2 * ‖S‖ ^ 2 := by
      have hnonneg : 0 ≤ (‖z‖ - |t| * ‖S‖) ^ 2 := sq_nonneg _
      have hsqt : |t| ^ 2 = t ^ 2 := sq_abs t
      nlinarith
    exact hsq.trans (div_le_div_of_nonneg_right h2 hN.le)
  have hterm_g200 : -(t ^ 2 * (g₂ none none).re * ‖w none‖ ^ 2) ≤
      (1 / 2 : ℝ) * ‖z‖ ^ 2 + (2 * M₀ * A_c / N) * |t| ^ 3 * W := by
    have h1 : -(t ^ 2 * (g₂ none none).re * ‖w none‖ ^ 2) ≤ t ^ 2 * M₀ * ‖w none‖ ^ 2 := by
      have hle : -(g₂ none none).re ≤ M₀ := neg_le_abs (g₂ none none).re
      have ht2w : 0 ≤ t ^ 2 * ‖w none‖ ^ 2 := mul_nonneg (sq_nonneg t) (sq_nonneg _)
      calc -(t ^ 2 * (g₂ none none).re * ‖w none‖ ^ 2)
          = (-(g₂ none none).re) * (t ^ 2 * ‖w none‖ ^ 2) := by ring
        _ ≤ M₀ * (t ^ 2 * ‖w none‖ ^ 2) := mul_le_mul_of_nonneg_right hle ht2w
        _ = t ^ 2 * M₀ * ‖w none‖ ^ 2 := by ring
    have h2 : t ^ 2 * M₀ * ‖w none‖ ^ 2 ≤
        (2 * t ^ 2 * M₀ / N) * ‖z‖ ^ 2 + (2 * M₀ / N) * t ^ 4 * ‖S‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hw0_sq_bound (mul_nonneg (sq_nonneg t) hM₀)
      calc t ^ 2 * M₀ * ‖w none‖ ^ 2
          ≤ t ^ 2 * M₀ * ((2 * ‖z‖ ^ 2 + 2 * t ^ 2 * ‖S‖ ^ 2) / N) := hm
        _ = (2 * t ^ 2 * M₀ / N) * ‖z‖ ^ 2 + (2 * M₀ / N) * t ^ 4 * ‖S‖ ^ 2 := by ring
    have h3 : 2 * t ^ 2 * M₀ / N ≤ 1 / 2 := by
      have hm : t ^ 2 * (4 * (M₀ + 1)) ≤ N := (le_div_iff₀ hden).mp ht2_bound
      have hm2 : 4 * t ^ 2 * M₀ ≤ N := by nlinarith [sq_nonneg t]
      rw [div_le_iff₀ hN]
      linarith
    have h4 : (2 * t ^ 2 * M₀ / N) * ‖z‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    have h5 : (2 * M₀ / N) * t ^ 4 * ‖S‖ ^ 2 ≤ (2 * M₀ * A_c / N) * |t| ^ 3 * W := by
      calc (2 * M₀ / N) * t ^ 4 * ‖S‖ ^ 2
          ≤ (2 * M₀ / N) * t ^ 4 * (A_c * W) :=
            mul_le_mul_of_nonneg_left hS_sq (by positivity)
        _ ≤ (2 * M₀ / N) * |t| ^ 3 * (A_c * W) := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hAc hW)
            exact mul_le_mul_of_nonneg_left ht4_le_t3 (by positivity)
        _ = (2 * M₀ * A_c / N) * |t| ^ 3 * W := by ring
    linarith
  have hterm_R : -(2 * t ^ 2 * (star (w none) * R).re) ≤
      (1 / 4 : ℝ) * ‖z‖ ^ 2 + ((4 * A_r / N) + (A_c + A_r) / sN) * |t| ^ 3 * W := by
    have hdecomp : star (w none) * R =
        (star z * R) / (sN : ℂ) + (Complex.I * (t : ℂ) * star S * R) / (sN : ℂ) := by
      rw [hw0_eq, Complex.star_def, map_div₀, map_sub, map_mul, map_mul, Complex.conj_ofReal,
        Complex.conj_I, Complex.conj_ofReal, ← Complex.star_def]
      ring
    have hre_split : (star (w none) * R).re =
        (star z * R).re / sN + (Complex.I * (t : ℂ) * star S * R).re / sN := by
      rw [hdecomp, Complex.add_re, Complex.div_ofReal_re, Complex.div_ofReal_re]
    have hp1 : -(2 * t ^ 2 * ((star z * R).re / sN)) ≤
        (1 / 4 : ℝ) * ‖z‖ ^ 2 + (4 * A_r / N) * |t| ^ 3 * W := by
      have habs : -(2 * t ^ 2 * ((star z * R).re / sN)) ≤ 2 * t ^ 2 * (‖z‖ * ‖R‖ / sN) := by
        have hre : -((star z * R).re) ≤ ‖z‖ * ‖R‖ := by
          have hle := Complex.abs_re_le_norm (star z * R)
          have hnorm : ‖star z * R‖ = ‖z‖ * ‖R‖ := by rw [norm_mul, norm_star]
          linarith [neg_le.mp (neg_le_abs (star z * R).re)]
        have hdiv := div_le_div_of_nonneg_right hre hsN.le
        have ht2 : 0 ≤ 2 * t ^ 2 := by positivity
        have hm := mul_le_mul_of_nonneg_left hdiv ht2
        have heq : -(2 * t ^ 2 * ((star z * R).re / sN)) = 2 * t ^ 2 * (-(star z * R).re / sN) := by
          ring
        linarith
      have hamgm : 2 * t ^ 2 * (‖z‖ * ‖R‖ / sN) ≤
          (1 / 4 : ℝ) * ‖z‖ ^ 2 + 4 * t ^ 4 * ‖R‖ ^ 2 / N := by
        have hsq : 0 ≤ (‖z‖ / 2 - 2 * t ^ 2 * ‖R‖ / sN) ^ 2 := sq_nonneg _
        have hN_sub : (‖z‖ / 2 - 2 * t ^ 2 * ‖R‖ / sN) ^ 2 =
            (1 / 4 : ℝ) * ‖z‖ ^ 2 - 2 * t ^ 2 * (‖z‖ * ‖R‖ / sN) +
              4 * t ^ 4 * ‖R‖ ^ 2 / (sN ^ 2) := by ring
        rw [hsN_sq] at hN_sub
        linarith
      have hR4 : 4 * t ^ 4 * ‖R‖ ^ 2 / N ≤ (4 * A_r / N) * |t| ^ 3 * W := by
        calc 4 * t ^ 4 * ‖R‖ ^ 2 / N
            ≤ 4 * t ^ 4 * (A_r * W) / N := by gcongr
          _ ≤ 4 * |t| ^ 3 * (A_r * W) / N := by gcongr
          _ = (4 * A_r / N) * |t| ^ 3 * W := by ring
      linarith
    have hp2 : -(2 * t ^ 2 * ((Complex.I * (t : ℂ) * star S * R).re / sN)) ≤
        ((A_c + A_r) / sN) * |t| ^ 3 * W := by
      have hre : -((Complex.I * (t : ℂ) * star S * R).re) ≤ |t| * (‖S‖ * ‖R‖) := by
        have hle := Complex.abs_re_le_norm (Complex.I * (t : ℂ) * star S * R)
        have hnorm : ‖Complex.I * (t : ℂ) * star S * R‖ = |t| * (‖S‖ * ‖R‖) := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, norm_star, mul_assoc]
        linarith [neg_le.mp (neg_le_abs (Complex.I * (t : ℂ) * star S * R).re)]
      have h1 : -(2 * t ^ 2 * ((Complex.I * (t : ℂ) * star S * R).re / sN)) ≤
          |t| ^ 3 * (2 * ‖S‖ * ‖R‖ / sN) := by
        have hdiv := div_le_div_of_nonneg_right hre hsN.le
        have ht2 : 0 ≤ 2 * t ^ 2 := by positivity
        have hm := mul_le_mul_of_nonneg_left hdiv ht2
        have heq : -(2 * t ^ 2 * ((Complex.I * (t : ℂ) * star S * R).re / sN)) =
            2 * t ^ 2 * (-(Complex.I * (t : ℂ) * star S * R).re / sN) := by ring
        have ht3 : 2 * t ^ 2 * (|t| * (‖S‖ * ‖R‖) / sN) = |t| ^ 3 * (2 * ‖S‖ * ‖R‖ / sN) := by
          rw [← sq_abs t]; ring
        linarith
      have ham : 2 * ‖S‖ * ‖R‖ ≤ ‖S‖ ^ 2 + ‖R‖ ^ 2 := by
        have := sq_nonneg (‖S‖ - ‖R‖)
        linarith
      have h2 : |t| ^ 3 * (2 * ‖S‖ * ‖R‖ / sN) ≤ ((A_c + A_r) / sN) * |t| ^ 3 * W := by
        calc |t| ^ 3 * (2 * ‖S‖ * ‖R‖ / sN)
            ≤ |t| ^ 3 * ((‖S‖ ^ 2 + ‖R‖ ^ 2) / sN) := by gcongr
          _ ≤ |t| ^ 3 * ((A_c * W + A_r * W) / sN) := by gcongr
          _ = ((A_c + A_r) / sN) * |t| ^ 3 * W := by ring
      linarith
    rw [hre_split]
    linarith
  have hC_sum : (2 * M₀ * A_c / N) * |t| ^ 3 * W +
      ((4 * A_r / N) + (A_c + A_r) / sN) * |t| ^ 3 * W = C * |t| ^ 3 * W := by
    dsimp [C]; ring
  linarith [hterm_g200, hterm_R, hC_sum]

/-- Asymptotic $O(|t|^3)$ positive semidefiniteness of the quadratic GKS matrix
$Q(t) = g_0 + t g_1 + t^2 g_2$: there exists $C \ge 0$ such that
$Q(t) + C |t|^3 \mathbbm{1} \ge 0$ in a neighborhood of $t = 0$. -/
theorem quadratic_gks_asymptotic_posSemidef {H H_E ι₀ ιE : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [NormedAddCommGroup H_E]
    [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E] [Fintype ι₀] [DecidableEq ι₀]
    [Fintype ιE] {F : Option ι₀ → H →ₗ[ℂ] H}
    (hF : IsAdaptedHSOrthonormalBasis F) (hFsa : ∀ α : ι₀, IsSelfAdjoint (F (some α)))
    (eE : OrthonormalBasis ιE ℂ H_E) (h : ι₀ → ℝ) (hE : ιE × ιE → ℂ) {v : ι₀ → ιE × ιE → ℂ}
    (hv : ∀ (α : ι₀) (p : ιE × ιE), v α p = star (v α p.swap))
    (hKsa : IsSelfAdjoint (totalHamiltonian F eE h hE v))
    {K'₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)} (hK'sa : IsSelfAdjoint K'₀) (i₀ : ιE) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      (gksZeroOrder F +
        (t : ℂ) • gksFirstOrder F (totalHamiltonian F eE h hE v) (matrixUnitOp eE i₀ i₀) +
        ((t ^ 2 : ℝ) : ℂ) • gksSecondOrder F (totalHamiltonian F eE h hE v) K'₀
          (matrixUnitOp eE i₀ i₀) +
        ((C * |t| ^ 3 : ℝ) : ℂ) • (1 : Matrix (Option ι₀) (Option ι₀) ℂ)).PosSemidef := by
  classical
  obtain ⟨C, δ, hC, hδ, hbound⟩ :=
    quadratic_gks_quadForm_lowerBound hF hFsa eE h hE hv hKsa hK'sa i₀
  refine ⟨C, hC, Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun {t : ℝ} ht ↦ ?_⟩⟩
  rw [Real.dist_0_eq_abs] at ht
  let g₀ := gksZeroOrder F
  let g₁ := gksFirstOrder F (totalHamiltonian F eE h hE v) (matrixUnitOp eE i₀ i₀)
  let g₂ := gksSecondOrder F (totalHamiltonian F eE h hE v) K'₀ (matrixUnitOp eE i₀ i₀)
  let Q := g₀ + (t : ℂ) • g₁ + ((t ^ 2 : ℝ) : ℂ) • g₂
  let M := Q + ((C * |t| ^ 3 : ℝ) : ℂ) • (1 : Matrix (Option ι₀) (Option ι₀) ℂ)
  have hρE_sa : IsSelfAdjoint (matrixUnitOp eE i₀ i₀) :=
    (isDensityOp_matrixUnitOp_diag eE i₀).1.isSelfAdjoint
  have hg₀_h : g₀.IsHermitian := isHermitian_gksZeroOrder hF
  have hg₁_h : g₁.IsHermitian := isHermitian_gksFirstOrder hF.1 hKsa hρE_sa
  have hg₂_h : g₂.IsHermitian := isHermitian_gksSecondOrder hF.1 hKsa hK'sa hρE_sa
  have hM_h : M.IsHermitian := by
    refine ((hg₀_h.add (hg₁_h.smul (Complex.conj_ofReal t))).add
      (hg₂_h.smul (Complex.conj_ofReal (t ^ 2)))).add
      (Matrix.isHermitian_one.smul (Complex.conj_ofReal (C * |t| ^ 3)))
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hM_h, fun w ↦ ?_⟩
  rw [(re_dotProduct_mulVec_of_isHermitian hM_h w).2]
  have hre_M : (star w ⬝ᵥ (M *ᵥ w)).re =
      (star w ⬝ᵥ (Q *ᵥ w)).re + C * |t| ^ 3 * ∑ a : Option ι₀, ‖w a‖ ^ 2 := by
    have hone : star w ⬝ᵥ (((1 : Matrix (Option ι₀) (Option ι₀) ℂ) *ᵥ w)) =
        ∑ a : Option ι₀, ((‖w a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.one_mulVec, dotProduct]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    dsimp [M]
    simp only [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
      Complex.real_smul, hone, Complex.add_re, Complex.re_ofReal_mul,
      Complex.re_sum, Complex.ofReal_re]
  have hD_nn : 0 ≤ (star (fun α ↦ w (some α)) ⬝ᵥ
      (dissipativeGramMatrix v i₀ *ᵥ fun α ↦ w (some α))).re := by
    have hD_psd := posSemidef_dissipativeGramMatrix v i₀
    simpa only [RCLike.re_to_complex] using hD_psd.re_dotProduct_nonneg (fun α ↦ w (some α))
  have hsum_split : ∑ a : Option ι₀, ‖w a‖ ^ 2 = ‖w none‖ ^ 2 + ∑ α : ι₀, ‖w (some α)‖ ^ 2 :=
    Fintype.sum_option _
  have hlow := hbound t ht w
  dsimp only at hlow
  have hnonneg : 0 ≤ (1 / 4 : ℝ) * ‖(Real.sqrt (Module.finrank ℂ H) : ℂ) * w none +
      Complex.I * (t : ℂ) * ∑ α : ι₀, ((h α : ℂ) + v α (i₀, i₀)) * w (some α)‖ ^ 2 +
      t ^ 2 * (star (fun α ↦ w (some α)) ⬝ᵥ
        (dissipativeGramMatrix v i₀ *ᵥ fun α ↦ w (some α))).re +
      C * |t| ^ 3 * ‖w none‖ ^ 2 := by positivity
  rw [hre_M, hsum_split]
  linarith

private lemma quadratic_gks_strict_dissipative_bound {H H_E ι₀ ιE : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [NormedAddCommGroup H_E]
    [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E] [Fintype ι₀] [Fintype ιE] [DecidableEq ιE]
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F)
    (hFsa : ∀ α : ι₀, IsSelfAdjoint (F (some α))) (eE : OrthonormalBasis ιE ℂ H_E)
    (h : ι₀ → ℝ) (hE : ιE × ιE → ℂ) {v : ι₀ → ιE × ιE → ℂ}
    (hv : ∀ (α : ι₀) (p : ιE × ιE), v α p = star (v α p.swap))
    (hKsa : IsSelfAdjoint (totalHamiltonian F eE h hE v))
    {K'₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)} (hK'sa : IsSelfAdjoint K'₀) (i₀ : ιE)
    (hD : (dissipativeGramMatrix v i₀).PosDef) :
    ∃ (μ : ℝ) (δ : ℝ), 0 < μ ∧ 0 < δ ∧
      ∀ (t : ℝ), |t| < δ → ∀ (w : Option ι₀ → ℂ),
        let Q := gksZeroOrder F +
          (t : ℂ) • gksFirstOrder F (totalHamiltonian F eE h hE v) (matrixUnitOp eE i₀ i₀) +
          ((t ^ 2 : ℝ) : ℂ) • gksSecondOrder F (totalHamiltonian F eE h hE v) K'₀
            (matrixUnitOp eE i₀ i₀)
        let z : ℂ := (Real.sqrt (Module.finrank ℂ H) : ℂ) * w none +
          Complex.I * (t : ℂ) * ∑ α : ι₀, ((h α : ℂ) + v α (i₀, i₀)) * w (some α)
        (1 / 4 : ℝ) * ‖z‖ ^ 2 + (t ^ 2 * μ / 2) * ∑ α : ι₀, ‖w (some α)‖ ^ 2 ≤
          (star w ⬝ᵥ (Q *ᵥ w)).re := by
  classical
  obtain ⟨C, δ₁, hC, hδ₁, hbound⟩ :=
    quadratic_gks_quadForm_lowerBound hF hFsa eE h hE hv hKsa hK'sa i₀
  by_cases hne : Nonempty ι₀
  · let μ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun α : ι₀ ↦ hD.1.eigenvalues α)
    have hμ : 0 < μ := by
      obtain ⟨α₀, _, hα₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun α : ι₀ ↦ hD.1.eigenvalues α)
      change 0 < Finset.univ.inf' Finset.univ_nonempty (fun α : ι₀ ↦ hD.1.eigenvalues α)
      rw [hα₀]
      exact hD.eigenvalues_pos α₀
    have hD_gap : (dissipativeGramMatrix v i₀ - (μ : ℂ) • 1).PosSemidef := by
      let V : Matrix ι₀ ι₀ ℂ := (hD.1.eigenvectorUnitary : Matrix ι₀ ι₀ ℂ)
      let diagGap : Matrix ι₀ ι₀ ℂ :=
        Matrix.diagonal fun α ↦ ((hD.1.eigenvalues α - μ : ℝ) : ℂ)
      have hdiag_psd : diagGap.PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro α
        rw [Complex.nonneg_iff]
        refine ⟨sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ α)),
          (Complex.ofReal_im _).symm⟩
      have hspec : dissipativeGramMatrix v i₀ =
          V * (Matrix.diagonal (fun α ↦ (hD.1.eigenvalues α : ℂ)) * star V) := by
        have hs := hD.1.spectral_theorem
        rw [Unitary.conjStarAlgAut_apply] at hs
        change dissipativeGramMatrix v i₀ =
          V * Matrix.diagonal (fun α ↦ (hD.1.eigenvalues α : ℂ)) * star V at hs
        rw [Matrix.mul_assoc] at hs
        exact hs
      have hVunit : V * star V = 1 :=
        Matrix.mem_unitaryGroup_iff.mp hD.1.eigenvectorUnitary.2
      have hsub : dissipativeGramMatrix v i₀ - (μ : ℂ) • 1 = V * diagGap * star V := by
        have hmu : (μ : ℂ) • (1 : Matrix ι₀ ι₀ ℂ) = V * (((μ : ℂ) • 1) * star V) := by
          rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hVunit]
        rw [hspec, hmu, ← Matrix.mul_sub, Matrix.mul_assoc, ← Matrix.sub_mul]
        congr 2
        ext α β
        by_cases hab : α = β <;> simp [diagGap, hab]
      rw [hsub]
      exact hdiag_psd.mul_mul_conjTranspose_same V
    let δ : ℝ := min δ₁ (μ / (2 * (C + 1)))
    have hδ : 0 < δ := lt_min hδ₁ (div_pos hμ (by positivity))
    refine ⟨μ, δ, hμ, hδ, fun t ht w ↦ ?_⟩
    have ht1 : |t| < δ₁ := ht.trans_le (min_le_left _ _)
    have ht2 : |t| ≤ μ / (2 * (C + 1)) := (ht.trans_le (min_le_right _ _)).le
    have hlow := hbound t ht1 w
    dsimp only at hlow
    let ws : ι₀ → ℂ := fun α ↦ w (some α)
    have hD_quad : μ * ∑ α : ι₀, ‖ws α‖ ^ 2 ≤
        (star ws ⬝ᵥ (dissipativeGramMatrix v i₀ *ᵥ ws)).re := by
      have hsub_nn : 0 ≤ (star ws ⬝ᵥ ((dissipativeGramMatrix v i₀ - (μ : ℂ) • 1) *ᵥ ws)).re := by
        simpa only [RCLike.re_to_complex] using hD_gap.re_dotProduct_nonneg ws
      have hone : star ws ⬝ᵥ ((1 : Matrix ι₀ ι₀ ℂ) *ᵥ ws) = ∑ α : ι₀, ((‖ws α‖ ^ 2 : ℝ) : ℂ) := by
        rw [Matrix.one_mulVec, dotProduct]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        hone, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum] at hsub_nn
      simp only [Complex.ofReal_re] at hsub_nn
      linarith
    have hgap : μ / 2 ≤ μ - C * |t| := by
      have h1 : C * |t| ≤ C * (μ / (2 * (C + 1))) := mul_le_mul_of_nonneg_left ht2 hC
      have h2 : C * (μ / (2 * (C + 1))) ≤ (C + 1) * (μ / (2 * (C + 1))) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_pos hμ (by positivity)).le
      have h3 : (C + 1) * (μ / (2 * (C + 1))) = μ / 2 := by
        have hd : C + 1 ≠ 0 := by positivity
        field_simp [hd]
      linarith
    have ht3 : |t| ^ 3 = t ^ 2 * |t| := by rw [← sq_abs t]; ring
    have hstep : t ^ 2 * (star ws ⬝ᵥ (dissipativeGramMatrix v i₀ *ᵥ ws)).re -
        C * |t| ^ 3 * ∑ α : ι₀, ‖ws α‖ ^ 2 ≥ (t ^ 2 * μ / 2) * ∑ α : ι₀, ‖ws α‖ ^ 2 := by
      have hW : 0 ≤ ∑ α : ι₀, ‖ws α‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hm1 := mul_le_mul_of_nonneg_left hD_quad (sq_nonneg t)
      have hm2 := mul_le_mul_of_nonneg_right hgap (mul_nonneg (sq_nonneg t) hW)
      rw [ht3]
      nlinarith
    linarith
  · rw [not_nonempty_iff] at hne
    refine ⟨1, δ₁, one_pos, hδ₁, fun t ht w ↦ ?_⟩
    have hlow := hbound t ht w
    dsimp only at hlow
    have hs0 : ∀ f : ι₀ → ℝ, ∑ α : ι₀, f α = 0 := fun f ↦ Finset.sum_eq_zero fun α ↦ hne.elim α
    have hcs0 : ∀ f : ι₀ → ℂ, ∑ α : ι₀, f α = 0 := fun f ↦ Finset.sum_eq_zero fun α ↦ hne.elim α
    have hD0 : (star (fun α ↦ w (some α)) ⬝ᵥ
        (dissipativeGramMatrix v i₀ *ᵥ fun α ↦ w (some α))).re = 0 := by
      simp [dotProduct]
    simpa [hs0, hcs0, hD0] using hlow

/-- When `dissipativeGramMatrix v i₀` is strictly positive definite, the quadratic GKS matrix
$Q(t) = g_0 + t g_1 + t^2 g_2$ is positive semidefinite on a neighborhood of $t = 0$. -/
theorem quadratic_gks_posSemidef_of_dissipative {H H_E ι₀ ιE : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [NormedAddCommGroup H_E]
    [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E] [Fintype ι₀] [Fintype ιE] [DecidableEq ιE]
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F)
    (hFsa : ∀ α : ι₀, IsSelfAdjoint (F (some α))) (eE : OrthonormalBasis ιE ℂ H_E)
    (h : ι₀ → ℝ) (hE : ιE × ιE → ℂ) {v : ι₀ → ιE × ιE → ℂ}
    (hv : ∀ (α : ι₀) (p : ιE × ιE), v α p = star (v α p.swap))
    (hKsa : IsSelfAdjoint (totalHamiltonian F eE h hE v))
    {K'₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)} (hK'sa : IsSelfAdjoint K'₀) (i₀ : ιE)
    (hD : (dissipativeGramMatrix v i₀).PosDef) :
    ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      (gksZeroOrder F +
        (t : ℂ) • gksFirstOrder F (totalHamiltonian F eE h hE v) (matrixUnitOp eE i₀ i₀) +
        ((t ^ 2 : ℝ) : ℂ) • gksSecondOrder F (totalHamiltonian F eE h hE v) K'₀
          (matrixUnitOp eE i₀ i₀)).PosSemidef := by
  obtain ⟨μ, δ, hμ, hδ, hbound⟩ :=
    quadratic_gks_strict_dissipative_bound hF hFsa eE h hE hv hKsa hK'sa i₀ hD
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun {t : ℝ} ht ↦ ?_⟩
  rw [Real.dist_0_eq_abs] at ht
  let g₀ := gksZeroOrder F
  let g₁ := gksFirstOrder F (totalHamiltonian F eE h hE v) (matrixUnitOp eE i₀ i₀)
  let g₂ := gksSecondOrder F (totalHamiltonian F eE h hE v) K'₀ (matrixUnitOp eE i₀ i₀)
  let Q := g₀ + (t : ℂ) • g₁ + ((t ^ 2 : ℝ) : ℂ) • g₂
  have hρE_sa : IsSelfAdjoint (matrixUnitOp eE i₀ i₀) :=
    (isDensityOp_matrixUnitOp_diag eE i₀).1.isSelfAdjoint
  have hQ_h : Q.IsHermitian :=
    ((isHermitian_gksZeroOrder hF).add
      ((isHermitian_gksFirstOrder hF.1 hKsa hρE_sa).smul (Complex.conj_ofReal t))).add
      ((isHermitian_gksSecondOrder hF.1 hKsa hK'sa hρE_sa).smul (Complex.conj_ofReal (t ^ 2)))
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hQ_h, fun w ↦ ?_⟩
  rw [(re_dotProduct_mulVec_of_isHermitian hQ_h w).2]
  have hlow := hbound t ht w
  dsimp only at hlow
  have hnonneg : 0 ≤ (1 / 4 : ℝ) * ‖(Real.sqrt (Module.finrank ℂ H) : ℂ) * w none +
      Complex.I * (t : ℂ) * ∑ α : ι₀, ((h α : ℂ) + v α (i₀, i₀)) * w (some α)‖ ^ 2 +
      (t ^ 2 * μ / 2) * ∑ α : ι₀, ‖w (some α)‖ ^ 2 := by positivity
  linarith

/-- When `dissipativeGramMatrix v i₀` is strictly positive definite, the quadratic GKS matrix
$Q(t) = g_0 + t g_1 + t^2 g_2$ is strictly positive definite for all sufficiently small nonzero
$t \neq 0$. -/
theorem quadratic_gks_posDef_of_dissipative {H H_E ι₀ ιE : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [NormedAddCommGroup H_E]
    [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E] [Fintype ι₀] [Fintype ιE] [DecidableEq ιE]
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F)
    (hFsa : ∀ α : ι₀, IsSelfAdjoint (F (some α))) (eE : OrthonormalBasis ιE ℂ H_E)
    (h : ι₀ → ℝ) (hE : ιE × ιE → ℂ) {v : ι₀ → ιE × ιE → ℂ}
    (hv : ∀ (α : ι₀) (p : ιE × ιE), v α p = star (v α p.swap))
    (hKsa : IsSelfAdjoint (totalHamiltonian F eE h hE v))
    {K'₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)} (hK'sa : IsSelfAdjoint K'₀) (i₀ : ιE)
    (hD : (dissipativeGramMatrix v i₀).PosDef) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (t : ℝ), |t| < δ → t ≠ 0 →
      (gksZeroOrder F +
        (t : ℂ) • gksFirstOrder F (totalHamiltonian F eE h hE v) (matrixUnitOp eE i₀ i₀) +
        ((t ^ 2 : ℝ) : ℂ) • gksSecondOrder F (totalHamiltonian F eE h hE v) K'₀
          (matrixUnitOp eE i₀ i₀)).PosDef := by
  obtain ⟨μ, δ, hμ, hδ, hbound⟩ :=
    quadratic_gks_strict_dissipative_bound hF hFsa eE h hE hv hKsa hK'sa i₀ hD
  refine ⟨δ, hδ, fun t ht ht0 ↦ ?_⟩
  let g₀ := gksZeroOrder F
  let g₁ := gksFirstOrder F (totalHamiltonian F eE h hE v) (matrixUnitOp eE i₀ i₀)
  let g₂ := gksSecondOrder F (totalHamiltonian F eE h hE v) K'₀ (matrixUnitOp eE i₀ i₀)
  let Q := g₀ + (t : ℂ) • g₁ + ((t ^ 2 : ℝ) : ℂ) • g₂
  have hρE_sa : IsSelfAdjoint (matrixUnitOp eE i₀ i₀) :=
    (isDensityOp_matrixUnitOp_diag eE i₀).1.isSelfAdjoint
  have hQ_h : Q.IsHermitian :=
    ((isHermitian_gksZeroOrder hF).add
      ((isHermitian_gksFirstOrder hF.1 hKsa hρE_sa).smul (Complex.conj_ofReal t))).add
      ((isHermitian_gksSecondOrder hF.1 hKsa hK'sa hρE_sa).smul (Complex.conj_ofReal (t ^ 2)))
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hQ_h, fun w hw ↦ ?_⟩
  have hlow := hbound t ht w
  dsimp only at hlow
  let S : ℂ := ∑ α : ι₀, ((h α : ℂ) + v α (i₀, i₀)) * w (some α)
  let z : ℂ := (Real.sqrt (Module.finrank ℂ H) : ℂ) * w none + Complex.I * (t : ℂ) * S
  have hz_nn : 0 ≤ (1 / 4 : ℝ) * ‖z‖ ^ 2 := by positivity
  have hw_nn : 0 ≤ (t ^ 2 * μ / 2) * ∑ α : ι₀, ‖w (some α)‖ ^ 2 := by positivity
  have hpos_sum : 0 < (1 / 4 : ℝ) * ‖z‖ ^ 2 + (t ^ 2 * μ / 2) * ∑ α : ι₀, ‖w (some α)‖ ^ 2 := by
    refine lt_of_le_of_ne (add_nonneg hz_nn hw_nn) ?_
    intro heq
    have hz0 : (1 / 4 : ℝ) * ‖z‖ ^ 2 = 0 := by linarith
    have hws0 : (t ^ 2 * μ / 2) * ∑ α : ι₀, ‖w (some α)‖ ^ 2 = 0 := by linarith
    have hc_pos : 0 < t ^ 2 * μ / 2 := div_pos (mul_pos (sq_pos_iff.mpr ht0) hμ) two_pos
    have hsum0 : ∑ α : ι₀, ‖w (some α)‖ ^ 2 = 0 := (mul_eq_zero.mp hws0).resolve_left hc_pos.ne'
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hsum0
    have hsome0 : ∀ α : ι₀, w (some α) = 0 := fun α ↦
      norm_eq_zero.mp (sq_eq_zero_iff.mp (hsum0 α (Finset.mem_univ α)))
    have hS0 : S = 0 := Finset.sum_eq_zero fun α _ ↦ by simp [hsome0 α]
    have hz_norm0 : ‖z‖ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz0).resolve_left (by norm_num))
    have hz_val0 : z = 0 := norm_eq_zero.mp hz_norm0
    dsimp [z] at hz_val0
    rw [hS0, mul_zero, add_zero] at hz_val0
    have hN : 0 < Module.finrank ℂ H := by have := hF.nontrivial; exact Module.finrank_pos
    have hsN_ne : (Real.sqrt (Module.finrank ℂ H) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
    have hnone0 : w none = 0 := (mul_eq_zero.mp hz_val0).resolve_left hsN_ne
    exact hw (funext fun a ↦ by cases a with | none => exact hnone0 | some α => exact hsome0 α)
  have hre_pos : 0 < (star w ⬝ᵥ (Q *ᵥ w)).re := lt_of_lt_of_le hpos_sum hlow
  rw [← Complex.re_add_im (star w ⬝ᵥ (Q *ᵥ w)), (re_dotProduct_mulVec_of_isHermitian hQ_h w).1,
    Complex.ofReal_zero, zero_mul, add_zero, Complex.pos_iff]
  exact ⟨hre_pos, rfl⟩

/-- Complete pure-environment open-system positivity theorem: given a Schrödinger evolution
$U'(s) = -\mathrm{i} K(s) U(s)$ near $s = 0$ with $U(0) = 1$, $K(s)$ self-adjoint near $0$, and
$K'(0) = K'_0$, the reduced dynamics is locally CPTP, admits a second-order Peano Taylor expansion
$g(t) = g_0 + t g_1 + t^2 g_2 + o(t^2)$ with positive semidefinite $g(t)$ for all $t$, and the
quadratic truncation satisfies $g_0 + t g_1 + t^2 g_2 + C |t|^3 \mathbbm{1} \ge 0$ near $t = 0$.
-/
theorem gksMatrix_openSystemEvolutionOp_asymptotic_posSemidef {H H_E ι₀ ιE : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E]
    [DecidableEq ι₀] [Fintype ιE] {F : Option ι₀ → H →ₗ[ℂ] H}
    (hF : IsAdaptedHSOrthonormalBasis F) (hFsa : ∀ α : ι₀, IsSelfAdjoint (F (some α)))
    (eE : OrthonormalBasis ιE ℂ H_E) (i₀ : ιE)
    {U K : ℝ → (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)} {K'₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)}
    (hU0 : U 0 = 1) (hKsa : ∀ᶠ s in 𝓝 (0 : ℝ), IsSelfAdjoint (K s))
    (hU : ∀ᶠ s in 𝓝 (0 : ℝ), HasOpDerivAt U (-(Complex.I • (K s ∘ₗ U s))) s)
    (hK' : HasOpDerivAt K K'₀ 0) :
    let ρE := matrixUnitOp eE i₀ i₀
    let g₀ := gksZeroOrder F
    let g₁ := gksFirstOrder F (K 0) ρE
    let g₂ := gksSecondOrder F (K 0) K'₀ ρE
    (∀ᶠ t in 𝓝 (0 : ℝ), IsUnitaryOp (U t) ∧
      IsCompletelyPositive (openSystemEvolutionOp (U t) ρE) ∧
      IsTracePreservingOp (openSystemEvolutionOp (U t) ρE)) ∧
    (∀ t : ℝ, (gksMatrix F (openSystemEvolutionOp (U t) ρE)).PosSemidef) ∧
    (∀ a b : Option ι₀, (fun t : ℝ ↦ gksMatrix F (openSystemEvolutionOp (U t) ρE) a b -
        (g₀ a b + (t : ℂ) * g₁ a b + ((t ^ 2 : ℝ) : ℂ) * g₂ a b)) =o[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ t ^ 2)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      (g₀ + (t : ℂ) • g₁ + ((t ^ 2 : ℝ) : ℂ) • g₂ +
        ((C * |t| ^ 3 : ℝ) : ℂ) • (1 : Matrix (Option ι₀) (Option ι₀) ℂ)).PosSemidef) := by
  classical
  intro ρE g₀ g₁ g₂
  have : Finite (Option ι₀) := hF.1.1.linearIndependent.finite
  have : Finite ι₀ := Finite.of_injective some (Option.some_injective ι₀)
  let : Fintype ι₀ := Fintype.ofFinite ι₀
  have : Nontrivial H_E := ⟨⟨eE i₀, 0, eE.orthonormal.ne_zero i₀⟩⟩
  have hρE_dens : IsDensityOp ρE := isDensityOp_matrixUnitOp_diag eE i₀
  have hK0_sa : IsSelfAdjoint (K 0) := hKsa.self_of_nhds
  have hK'0_sa : IsSelfAdjoint K'₀ := hK'.isSelfAdjoint hKsa
  have hunit := isUnitaryOp_of_schrodinger hU0 hKsa hU
  have hcptp : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnitaryOp (U t) ∧
      IsCompletelyPositive (openSystemEvolutionOp (U t) ρE) ∧
      IsTracePreservingOp (openSystemEvolutionOp (U t) ρE) := by
    filter_upwards [hunit] with t ht
    exact ⟨ht, isCompletelyPositive_openSystemEvolutionOp (U t) hρE_dens.1,
      isTracePreservingOp_openSystemEvolutionOp ht hρE_dens.2⟩
  have hpsd_all : ∀ t : ℝ, (gksMatrix F (openSystemEvolutionOp (U t) ρE)).PosSemidef := fun t ↦
    (isCompletelyPositive_iff_posSemidef_gksMatrix hF.1 _).mp
      (isCompletelyPositive_openSystemEvolutionOp (U t) hρE_dens.1)
  have htaylor := gksMatrix_openSystemEvolutionOp_taylor_secondOrder F hU0 hKsa hU hK' hρE_dens.2
  obtain ⟨h, hE, v, _, hv, htotal_sa, hg1_eq, hg2_eq⟩ :=
    exists_totalHamiltonian_eq_of_isSelfAdjoint hF hFsa eE hK0_sa
  have hpos := quadratic_gks_asymptotic_posSemidef hF hFsa eE h hE hv htotal_sa hK'0_sa i₀
  refine ⟨hcptp, hpsd_all, htaylor, ?_⟩
  dsimp only [g₀, g₁, g₂]
  rw [hg1_eq ρE, hg2_eq K'₀ ρE]
  exact hpos

end QuadraticPositivity

end Papers.arxiv_2408_03086
