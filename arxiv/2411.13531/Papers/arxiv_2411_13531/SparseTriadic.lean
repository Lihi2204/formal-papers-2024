module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter Frame and Aaron Towne, "Nonlinear space-time model reduction in the frequency domain",
arXiv:2411.13531 (2025-10-30), https://arxiv.org/abs/2411.13531. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2411_13531.HyperReduction

import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Bilinear Polarization, Orszag Dealiasing, and Sparse Triadic SSOP

Formalization of Section 3.2.2 (`\S 3.2.2`) and Appendix D (Algorithm 4) of Frame and Towne
(arXiv:2411.13531, 2025-10-30):

1. **Symmetric bilinear polarization & Orszag $2/3$-rule dealiasing (§3.2.2)**:
   `Papers.arxiv_2411_13531.bilinearPolarize`, `Papers.arxiv_2411_13531.bilinearPolarizeMap`
   with symmetry and uniqueness, exact
   `ZMod Nω` bilinear DFT convolution (`Papers.arxiv_2411_13531.nlFreqFromSpod_bilinear_exact`),
   signed SPOD indices
   (`Papers.arxiv_2411_13531.signedSpodIdx`),
   `Papers.arxiv_2411_13531.orszag_two_thirds_dealiasing`, and tightness witness
   `Papers.arxiv_2411_13531.aliasing_zmod6_witness`.
2. **Sparse triadic interactions, `IndepFun` proxy, & Algorithm 4 (§3.2.2, Appendix D)**:
   `Papers.arxiv_2411_13531.triadicVecN`, `Papers.arxiv_2411_13531.triadicVecM`,
   `Papers.arxiv_2411_13531.wNormSq_mulVec_of_isWOrthonormal`,
   `Papers.arxiv_2411_13531.triadicInclusionSet`,
   `Papers.arxiv_2411_13531.triadic_proxy_eq_expectation`,
   `Papers.arxiv_2411_13531.triadic_proxy_eq_expectation_of_indepFun`, repaired
   `Papers.arxiv_2411_13531.triadicNonlinearSSOP` with
   full-trajectory recovery
   (`Papers.arxiv_2411_13531.triadicNonlinearSSOP_eq_exact_of_subspace_trunc`),
   `Papers.arxiv_2411_13531.alg4TriadicTerm`, and fixed-point equivalence
   `Papers.arxiv_2411_13531.isFixedPoint_triadicNonlinearSSOP_iff`.
3. **Nontrivial `Fin 2` witnesses & source discrepancy verifications**:
   `Papers.arxiv_2411_13531.coupledQuadrBilinearFin2`,
   `Papers.arxiv_2411_13531.sparseTriadic_witness_fin_two`,
   `Papers.arxiv_2411_13531.triadic_bilinear_scaling_line523_discrepancy`, and
   `Papers.arxiv_2411_13531.triadicNonlinearSSOP_line547_discrepancy`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.13531`, 2025-10-30):
- Section `\label{sec:nonlinear:bil}` (lines 509–556):
  - Bilinear convolution & Orszag dealiasing
    (`Papers.arxiv_2411_13531.nlFreqFromSpod_bilinear_exact`,
    `Papers.arxiv_2411_13531.signedSpodIdx`,
    `Papers.arxiv_2411_13531.orszag_two_thirds_dealiasing`,
    `Papers.arxiv_2411_13531.aliasing_zmod6_witness`).
  - `\eqref{eq:nonlinear:nklmndef}`–`\eqref{eq:nonlinear:bilinear:system}`
    (`Papers.arxiv_2411_13531.triadicVecN`,
    `Papers.arxiv_2411_13531.triadicVecM`,
    `Papers.arxiv_2411_13531.wNormSq_mulVec_of_isWOrthonormal`,
    `Papers.arxiv_2411_13531.triadicInclusionSet`,
    `Papers.arxiv_2411_13531.triadic_proxy_eq_expectation_of_indepFun`,
    `Papers.arxiv_2411_13531.triadicNonlinearSSOP`,
    `Papers.arxiv_2411_13531.triadicNonlinearSSOP_eq_nonlinearSpatialSSOP_of_univ`,
    `Papers.arxiv_2411_13531.triadicNonlinearSSOP_eq_exact_of_subspace_trunc`).
  - Symmetric polarization (lines 552–555): `Papers.arxiv_2411_13531.bilinearPolarize`,
    `Papers.arxiv_2411_13531.bilinearPolarizeMap`,
    `Papers.arxiv_2411_13531.bilinearPolarize_unique_of_symm`.
- Appendix `\label{app:algorithms}` (lines 1100–1113, 1179–1204): Algorithm 4
  (`Papers.arxiv_2411_13531.alg4TriadicTerm`,
  `Papers.arxiv_2411_13531.triadicNonlinearSSOP_eq_alg2_add_alg4`,
  `Papers.arxiv_2411_13531.isFixedPoint_triadicNonlinearSSOP_iff`).

## Formalization Notes

- **Inverse DFT scaling in bilinear DFT convolution (Section 3.2.2, lines 515, 519, 523)**:
  `\eqref{eq:nonlinear:bilinear_intermediate3}` (line 523) writes prefactor $1$ (whereas evaluating
  unscaled line 519 under `\eqref{eq:SPOD:DFT}` would yield $N_\omega$), while normalized inverse
  DFTs give exact prefactor $N_\omega^{-1}$
  (`Papers.arxiv_2411_13531.nlFreqFromSpod_bilinear_exact`,
  `Papers.arxiv_2411_13531.triadic_bilinear_scaling_line523_discrepancy`).
- **Sparse triadic ROM equation and Algorithm 4 (Section 3.2.2, line 547; Appendix D, lines
  1188–1189)**: `\eqref{eq:nonlinear:bilinear:system}` omits $\mathbf{W}$ in
  $\mathbf{\Phi}^* \mathbf{W} \boldsymbol{q}_0$, omits $N_\omega^{-1}$ on forcing and direct
  triadic sums, omits the outer $\sum_l$, uses $+$ instead of $-$, omits $N_\omega^{-2}$ on the
  transient triadic sum, and writes $a_{lm} a_{in}$ instead of $a_{pm} a_{l-p,n}$; Algorithm 4
  omits $N_\omega^{-1}$ on $\boldsymbol{w}_k$ and $N_\omega^{-2}$ on
  $\boldsymbol{w}^{\mathbf{\Phi}}$
  (`Papers.arxiv_2411_13531.triadicNonlinearSSOP_line547_discrepancy`).
-/

@[expose] public section

open MeasureTheory NormedSpace PaperLib ProbabilityTheory
open scoped BigOperators ComplexOrder Matrix MatrixOrder ZMod

namespace Papers.arxiv_2411_13531

/-! ### 1. Bilinear Polarization, Orszag Dealiasing, and Sparse Triadic Interactions (§3.2.2) -/

section SparseTriadicInteractions

section Polarization

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Symmetric polarization $b(q_1, q_2) = \frac{1}{2}(n(q_1 + q_2) - n(q_1) - n(q_2))$. -/
noncomputable def bilinearPolarize (n : E → E) (q₁ q₂ : E) : E :=
  (2 : ℂ)⁻¹ • (n (q₁ + q₂) - n q₁ - n q₂)

/-- Definitional formula for `Papers.arxiv_2411_13531.bilinearPolarize`. -/
theorem bilinearPolarize_def (n : E → E) (q₁ q₂ : E) :
    bilinearPolarize n q₁ q₂ = (2 : ℂ)⁻¹ • (n (q₁ + q₂) - n q₁ - n q₂) := rfl

@[simp, grind =]
theorem bilinearPolarize_apply (n : E → E) (q₁ q₂ : E) :
    bilinearPolarize n q₁ q₂ = (2 : ℂ)⁻¹ • (n (q₁ + q₂) - n q₁ - n q₂) := rfl

/-- Symmetry of `Papers.arxiv_2411_13531.bilinearPolarize` for every map `n : E → E`. -/
theorem bilinearPolarize_symm (n : E → E) (q₁ q₂ : E) :
    bilinearPolarize n q₁ q₂ = bilinearPolarize n q₂ q₁ := by
  simp only [bilinearPolarize_apply, add_comm q₁ q₂]; congr 1; abel

/-- If `n` is quadratic (`∀ q, n q = b₀ q q`), then `Papers.arxiv_2411_13531.bilinearPolarize n`
equals the
symmetrization $\frac{1}{2}(b_0(q_1, q_2) + b_0(q_2, q_1))$. -/
theorem bilinearPolarize_eq_symm_of_quadratic {n : E → E} (b₀ : E →ₗ[ℂ] E →ₗ[ℂ] E)
    (hn : ∀ q, n q = b₀ q q) (q₁ q₂ : E) :
    bilinearPolarize n q₁ q₂ = (2 : ℂ)⁻¹ • (b₀ q₁ q₂ + b₀ q₂ q₁) := by
  rw [bilinearPolarize_apply, hn (q₁ + q₂), hn q₁, hn q₂]
  have hexp : b₀ (q₁ + q₂) (q₁ + q₂) - b₀ q₁ q₁ - b₀ q₂ q₂ = b₀ q₁ q₂ + b₀ q₂ q₁ := by
    simp only [map_add, LinearMap.add_apply]; abel
  rw [hexp]

/-- Diagonal recovery: if `n q = b₀ q q`, then
`Papers.arxiv_2411_13531.bilinearPolarize n q q = n q`. -/
theorem bilinearPolarize_self_of_quadratic {n : E → E} (b₀ : E →ₗ[ℂ] E →ₗ[ℂ] E)
    (hn : ∀ q, n q = b₀ q q) (q : E) : bilinearPolarize n q q = n q := by
  rw [bilinearPolarize_eq_symm_of_quadratic b₀ hn q q, ← two_smul ℂ (b₀ q q), smul_smul,
    inv_mul_cancel₀ (by norm_num), one_smul, hn q]

/-- **Uniqueness of symmetric bilinear form**: any symmetric `ℂ`-bilinear map `b` satisfying
`∀ q, b q q = n q` coincides identically with `Papers.arxiv_2411_13531.bilinearPolarize n`. -/
theorem bilinearPolarize_unique_of_symm {n : E → E} (b : E →ₗ[ℂ] E →ₗ[ℂ] E)
    (hsym : ∀ q₁ q₂, b q₁ q₂ = b q₂ q₁) (hdiag : ∀ q, b q q = n q) (q₁ q₂ : E) :
    b q₁ q₂ = bilinearPolarize n q₁ q₂ := by
  rw [bilinearPolarize_eq_symm_of_quadratic b (fun q ↦ (hdiag q).symm) q₁ q₂, hsym q₂ q₁,
    ← two_smul ℂ (b q₁ q₂), smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

/-- Bundled symmetric `ℂ`-bilinear map `Papers.arxiv_2411_13531.bilinearPolarize n` induced by
`n q = b₀ q q`. -/
noncomputable def bilinearPolarizeMap (n : E → E) (b₀ : E →ₗ[ℂ] E →ₗ[ℂ] E)
    (hn : ∀ q, n q = b₀ q q) : E →ₗ[ℂ] E →ₗ[ℂ] E where
  toFun q₁ :=
    { toFun := fun q₂ ↦ bilinearPolarize n q₁ q₂
      map_add' := fun x y ↦ by
        simp only [bilinearPolarize_eq_symm_of_quadratic b₀ hn, map_add, LinearMap.add_apply,
          smul_add]
        abel
      map_smul' := fun c x ↦ by
        simp only [bilinearPolarize_eq_symm_of_quadratic b₀ hn, map_smul, LinearMap.smul_apply,
          RingHom.id_apply, smul_add, smul_comm (2 : ℂ)⁻¹ c] }
  map_add' x y := by
    ext z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      bilinearPolarize_eq_symm_of_quadratic b₀ hn, map_add, smul_add]
    abel
  map_smul' c x := by
    ext z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      bilinearPolarize_eq_symm_of_quadratic b₀ hn, map_smul, smul_add, smul_comm (2 : ℂ)⁻¹ c]

@[simp, grind =]
theorem bilinearPolarizeMap_apply (n : E → E) (b₀ : E →ₗ[ℂ] E →ₗ[ℂ] E) (hn : ∀ q, n q = b₀ q q)
    (q₁ q₂ : E) : bilinearPolarizeMap n b₀ hn q₁ q₂ = bilinearPolarize n q₁ q₂ := rfl

end Polarization

private lemma sum_stdAddChar_sub_eq_ite {Nω : ℕ} [NeZero Nω] (k l i : ZMod Nω) :
    ∑ j : ZMod Nω, ZMod.stdAddChar (-(j * k)) * ZMod.stdAddChar (j * l) *
        ZMod.stdAddChar (j * i) =
      if i = k - l then (Nω : ℂ) else 0 := by
  have hrew : (fun j : ZMod Nω ↦ ZMod.stdAddChar (-(j * k)) * ZMod.stdAddChar (j * l) *
        ZMod.stdAddChar (j * i)) =
      fun j : ZMod Nω ↦ ZMod.stdAddChar ((l + i - k) * j) := by
    funext j; rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 1; ring
  rw [hrew]
  by_cases hik : i = k - l
  · subst hik; simp [sub_self]
  · have hne : l + i - k ≠ 0 := fun h0 ↦ hik (by linear_combination h0)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hik]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar Nω hne)

/-- **Exact `ZMod Nω` bilinear DFT convolution theorem**: for `n q = b q q`, applying
`Papers.arxiv_2411_13531.nlFreqFromSpod` to `spodDecoder` yields an exact
$N_\omega^{-1}$-normalized triadic sum
over modular pairs $l + i = k$ in `ZMod Nω`. -/
theorem nlFreqFromSpod_bilinear_exact {Nω Nx : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (Ψ : ∀ k : ZMod Nω, Matrix (Fin Nx) (Fin (r k)) ℂ) {Δt T : ℝ} (hΔt : 0 < Δt)
    (hT : T = (Nω : ℝ) * Δt) (b : (Fin Nx → ℂ) →ₗ[ℂ] (Fin Nx → ℂ) →ₗ[ℂ] (Fin Nx → ℂ))
    (a : ∀ k : ZMod Nω, Fin (r k) → ℂ) (k : ZMod Nω) :
    nlFreqFromSpod r Ψ Δt T (fun q ↦ b q q) a k =
      (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, ∑ m : Fin (r l), ∑ n : Fin (r (k - l)),
        (a l m * a (k - l) n) • b ((Ψ l).col m) ((Ψ (k - l)).col n) := by
  rw [nlFreqFromSpod_def]
  have hdec (j : ZMod Nω) : spodDecoder r Ψ Δt T a j =
      (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, ZMod.stdAddChar (j * l) • (Ψ l *ᵥ a l) := by
    rw [spodDecoder_eq_invDFT r Ψ hΔt hT a j, ZMod.invDFT_apply]
    simp_rw [mul_comm _ j]
  have hb_smul (c : ℂ) (x y : Fin Nx → ℂ) : b (c • x) y = c • b x y := by
    rw [map_smul, LinearMap.smul_apply]
  have hb (j : ZMod Nω) : b (spodDecoder r Ψ Δt T a j) (spodDecoder r Ψ Δt T a j) =
      ∑ l : ZMod Nω, ∑ i : ZMod Nω,
        (((Nω : ℂ)⁻¹ * (Nω : ℂ)⁻¹) * (ZMod.stdAddChar (j * l) * ZMod.stdAddChar (j * i))) •
          b (Ψ l *ᵥ a l) (Ψ i *ᵥ a i) := by
    rw [hdec j, hb_smul, map_smul, smul_smul]
    have hsumL : b (∑ l : ZMod Nω, ZMod.stdAddChar (j * l) • (Ψ l *ᵥ a l))
        (∑ i : ZMod Nω, ZMod.stdAddChar (j * i) • (Ψ i *ᵥ a i)) =
        ∑ l : ZMod Nω, b (ZMod.stdAddChar (j * l) • (Ψ l *ᵥ a l))
          (∑ i : ZMod Nω, ZMod.stdAddChar (j * i) • (Ψ i *ᵥ a i)) := by
      conv_lhs => arg 1; rw [map_sum]
      rw [LinearMap.sum_apply]
    rw [hsumL, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hb_smul, map_smul, smul_smul, smul_smul]; congr 1; ring
  have hcol (l : ZMod Nω) : Ψ l *ᵥ a l = ∑ m : Fin (r l), a l m • (Ψ l).col m := by
    ext idx
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm,
      Matrix.col_apply]
  calc nlFreqFromSpod r Ψ Δt T (fun q ↦ b q q) a k
      = ∑ j : ZMod Nω, ZMod.stdAddChar (-(j * k)) •
          ∑ l : ZMod Nω, ∑ i : ZMod Nω,
            (((Nω : ℂ)⁻¹ * (Nω : ℂ)⁻¹) *
              (ZMod.stdAddChar (j * l) * ZMod.stdAddChar (j * i))) •
              b (Ψ l *ᵥ a l) (Ψ i *ᵥ a i) := by
          rw [nlFreqFromSpod_def, ZMod.dft_apply]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hb j]
    _ = ∑ l : ZMod Nω, ∑ j : ZMod Nω, ∑ i : ZMod Nω,
          (ZMod.stdAddChar (-(j * k)) * (((Nω : ℂ)⁻¹ * (Nω : ℂ)⁻¹) *
            (ZMod.stdAddChar (j * l) * ZMod.stdAddChar (j * i)))) •
            b (Ψ l *ᵥ a l) (Ψ i *ᵥ a i) := by
          simp_rw [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
    _ = ∑ l : ZMod Nω, ∑ i : ZMod Nω,
          (((Nω : ℂ)⁻¹ * (Nω : ℂ)⁻¹) * ∑ j : ZMod Nω,
            ZMod.stdAddChar (-(j * k)) * ZMod.stdAddChar (j * l) * ZMod.stdAddChar (j * i)) •
            b (Ψ l *ᵥ a l) (Ψ i *ᵥ a i) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_smul]
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ l : ZMod Nω, (Nω : ℂ)⁻¹ • b (Ψ l *ᵥ a l) (Ψ (k - l) *ᵥ a (k - l)) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp_rw [sum_stdAddChar_sub_eq_ite]
          rw [Finset.sum_eq_single (k - l) (fun i _ hi ↦ by simp [hi]) (by simp)]
          simp [mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne Nω) : (Nω : ℂ) ≠ 0)]
    _ = (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, ∑ m : Fin (r l), ∑ n : Fin (r (k - l)),
          (a l m * a (k - l) n) • b ((Ψ l).col m) ((Ψ (k - l)).col n) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          congr 1
          rw [hcol l, hcol (k - l)]
          have hsumM : b (∑ m : Fin (r l), a l m • (Ψ l).col m)
              (∑ n : Fin (r (k - l)), a (k - l) n • (Ψ (k - l)).col n) =
              ∑ m : Fin (r l), b (a l m • (Ψ l).col m)
                (∑ n : Fin (r (k - l)), a (k - l) n • (Ψ (k - l)).col n) := by
            conv_lhs => arg 1; rw [map_sum]
            rw [LinearMap.sum_apply]
          rw [hsumM]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [hb_smul, map_smul, smul_smul]

/-- Signed integer frequency index corresponding to `Papers.arxiv_2411_13531.spodFreq` on
`ZMod Nω`. -/
noncomputable def signedSpodIdx (Nω : ℕ) (k : ZMod Nω) : ℤ :=
  (k.val : ℤ) - if (Nω : ℝ) / 2 ≤ (k.val : ℝ) then (Nω : ℤ) else 0

/-- Definitional formula for `Papers.arxiv_2411_13531.signedSpodIdx`. -/
theorem signedSpodIdx_def (Nω : ℕ) (k : ZMod Nω) :
    signedSpodIdx Nω k = (k.val : ℤ) - if (Nω : ℝ) / 2 ≤ (k.val : ℝ) then (Nω : ℤ) else 0 := rfl

/-- Exact identification `spodFreq Nω T k = 2 * Real.pi * signedSpodIdx Nω k / T`. -/
theorem spodFreq_eq_signedSpodIdx (Nω : ℕ) (T : ℝ) (k : ZMod Nω) :
    spodFreq Nω T k = 2 * Real.pi * (signedSpodIdx Nω k : ℝ) / T := by
  rw [spodFreq_def, signedSpodIdx_def]; split_ifs <;> simp

/-- Casting `Papers.arxiv_2411_13531.signedSpodIdx Nω k` back to `ZMod Nω` recovers `k`. -/
theorem signedSpodIdx_cast_zmod {Nω : ℕ} [NeZero Nω] (k : ZMod Nω) :
    (signedSpodIdx Nω k : ZMod Nω) = k := by
  rw [signedSpodIdx_def]; split_ifs <;> simp

/-- Bound $2 |s(k)| \le N_\omega$ for `signedSpodIdx` when `[NeZero Nω]`. -/
theorem abs_signedSpodIdx_le {Nω : ℕ} [NeZero Nω] (k : ZMod Nω) :
    2 * |signedSpodIdx Nω k| ≤ Nω := by
  have hk : k.val < Nω := ZMod.val_lt k
  rw [signedSpodIdx_def]
  split_ifs with h
  · have hle : (Nω : ℤ) ≤ 2 * (k.val : ℤ) := by
      exact_mod_cast (by linarith : (Nω : ℝ) ≤ 2 * k.val)
    rw [abs_of_nonpos (by omega)]; omega
  · have hlt : 2 * (k.val : ℤ) < (Nω : ℤ) := by
      exact_mod_cast (by linarith : 2 * (k.val : ℝ) < Nω)
    rw [abs_of_nonneg (by omega)]; omega

/-- When `T ≠ 0`, `spodFreq Nω T l + spodFreq Nω T i = spodFreq Nω T k` iff
`signedSpodIdx Nω l + signedSpodIdx Nω i = signedSpodIdx Nω k`. -/
theorem spodFreq_add_eq_iff_signedSpodIdx (Nω : ℕ) {T : ℝ} (hT : T ≠ 0) (l i k : ZMod Nω) :
    spodFreq Nω T l + spodFreq Nω T i = spodFreq Nω T k ↔
      signedSpodIdx Nω l + signedSpodIdx Nω i = signedSpodIdx Nω k := by
  simp only [spodFreq_eq_signedSpodIdx]
  have hpi : (2 : ℝ) * Real.pi / T ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hT
  have hrew : ∀ x : ℤ, 2 * Real.pi * (x : ℝ) / T = (2 * Real.pi / T) * (x : ℝ) := fun x ↦ by ring
  simp_rw [hrew, ← mul_add, mul_right_inj' hpi]
  exact_mod_cast Iff.rfl

/-- **Orszag $2/3$-rule dealiasing theorem**: if `3 * K < Nω`, `T ≠ 0`, and all three signed
indices have magnitude `≤ K`, then `l + i = k` in `ZMod Nω` iff $\omega_l + \omega_i = \omega_k$. -/
theorem orszag_two_thirds_dealiasing {Nω : ℕ} [NeZero Nω] {K : ℕ} (hK : 3 * K < Nω) {T : ℝ}
    (hT : T ≠ 0) {l i k : ZMod Nω} (hl : |signedSpodIdx Nω l| ≤ K)
    (hi : |signedSpodIdx Nω i| ≤ K) (hk : |signedSpodIdx Nω k| ≤ K) :
    l + i = k ↔ spodFreq Nω T l + spodFreq Nω T i = spodFreq Nω T k := by
  rw [spodFreq_add_eq_iff_signedSpodIdx Nω hT]
  constructor
  · intro hmod
    have hcast : ((signedSpodIdx Nω l + signedSpodIdx Nω i - signedSpodIdx Nω k : ℤ) : ZMod Nω) =
        0 := by
      push_cast; simp_rw [signedSpodIdx_cast_zmod]; rw [hmod, sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hcast
    have habs : |signedSpodIdx Nω l + signedSpodIdx Nω i - signedSpodIdx Nω k| < (Nω : ℤ) := by
      have h1 : |signedSpodIdx Nω l + signedSpodIdx Nω i - signedSpodIdx Nω k| ≤
          |signedSpodIdx Nω l| + |signedSpodIdx Nω i| + |signedSpodIdx Nω k| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have hN : (3 * K : ℤ) < (Nω : ℤ) := by exact_mod_cast hK
      linarith
    exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hcast habs)
  · intro heq
    have hcast := congrArg (Int.cast (R := ZMod Nω)) heq
    push_cast at hcast; simpa only [signedSpodIdx_cast_zmod] using hcast

/-- Aliasing witness showing tightness of `3 * K < Nω`: on `Nω = 6, K = 2`, indices `2, 2, 4`
satisfy `|signedSpodIdx 6 ·| ≤ 2` and `2 + 2 = 4` in `ZMod 6`, yet `ω_2 + ω_2 ≠ ω_4`. -/
theorem aliasing_zmod6_witness :
    |signedSpodIdx 6 (2 : ZMod 6)| ≤ 2 ∧ |signedSpodIdx 6 (4 : ZMod 6)| ≤ 2 ∧
      (2 : ZMod 6) + (2 : ZMod 6) = (4 : ZMod 6) ∧
      spodFreq 6 6 (2 : ZMod 6) + spodFreq 6 6 (2 : ZMod 6) ≠ spodFreq 6 6 (4 : ZMod 6) := by
  have hs2 : signedSpodIdx 6 (2 : ZMod 6) = 2 := by
    rw [signedSpodIdx_def, show (2 : ZMod 6).val = 2 by decide]; norm_num
  have hs4 : signedSpodIdx 6 (4 : ZMod 6) = -2 := by
    rw [signedSpodIdx_def, show (4 : ZMod 6).val = 4 by decide]; norm_num
  refine ⟨by rw [hs2]; norm_num, by rw [hs4]; norm_num, rfl, ?_⟩
  intro h
  rw [spodFreq_add_eq_iff_signedSpodIdx 6 (by norm_num : (6 : ℝ) ≠ 0), hs2, hs4] at h
  norm_num at h

/-- Triadic SPOD-projected vector $\boldsymbol{n}_{klmn} =
\Psi_k^* W \hat{Q}_k G_k^+ b(\psi_{lm}, \psi_{k-l,n}) \in \mathbb{C}^{r_k}$. -/
noncomputable def triadicVecN {Nω Nx Nd : ℕ} (r : ZMod Nω → ℕ)
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (k l : ZMod Nω)
    (Ψk : Matrix (Fin Nx) (Fin (r k)) ℂ) (Qhatk Gk : Matrix (Fin Nx) (Fin Nd) ℂ)
    (b : (Fin Nx → ℂ) → (Fin Nx → ℂ) → (Fin Nx → ℂ))
    (Ψl : Matrix (Fin Nx) (Fin (r l)) ℂ) (Ψi : Matrix (Fin Nx) (Fin (r (k - l))) ℂ)
    (m : Fin (r l)) (n : Fin (r (k - l))) : Fin (r k) → ℂ :=
  (Ψkᴴ * W * Qhatk * Matrix.wPinv W Gk) *ᵥ b (Ψl.col m) (Ψi.col n)

/-- Definitional formula for `Papers.arxiv_2411_13531.triadicVecN`. -/
theorem triadicVecN_def {Nω Nx Nd : ℕ} (r : ZMod Nω → ℕ) (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (k l : ZMod Nω) (Ψk : Matrix (Fin Nx) (Fin (r k)) ℂ) (Qhatk Gk : Matrix (Fin Nx) (Fin Nd) ℂ)
    (b : (Fin Nx → ℂ) → (Fin Nx → ℂ) → (Fin Nx → ℂ))
    (Ψl : Matrix (Fin Nx) (Fin (r l)) ℂ) (Ψi : Matrix (Fin Nx) (Fin (r (k - l))) ℂ)
    (m : Fin (r l)) (n : Fin (r (k - l))) :
    triadicVecN r W k l Ψk Qhatk Gk b Ψl Ψi m n =
      (Ψkᴴ * W * Qhatk * Matrix.wPinv W Gk) *ᵥ b (Ψl.col m) (Ψi.col n) := rfl

/-- Triadic intermediary-basis vector $\boldsymbol{m}_{klmn} =
\Phi^* W \hat{Q}_k G_k^+ b(\psi_{lm}, \psi_{k-l,n}) \in \mathbb{C}^{p_1}$. -/
noncomputable def triadicVecM {Nω Nx Nd p1 : ℕ} (r : ZMod Nω → ℕ)
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (Φ : Matrix (Fin Nx) (Fin p1) ℂ) (k l : ZMod Nω)
    (Qhatk Gk : Matrix (Fin Nx) (Fin Nd) ℂ)
    (b : (Fin Nx → ℂ) → (Fin Nx → ℂ) → (Fin Nx → ℂ))
    (Ψl : Matrix (Fin Nx) (Fin (r l)) ℂ) (Ψi : Matrix (Fin Nx) (Fin (r (k - l))) ℂ)
    (m : Fin (r l)) (n : Fin (r (k - l))) : Fin p1 → ℂ :=
  (Φᴴ * W * Qhatk * Matrix.wPinv W Gk) *ᵥ b (Ψl.col m) (Ψi.col n)

/-- Definitional formula for `Papers.arxiv_2411_13531.triadicVecM`. -/
theorem triadicVecM_def {Nω Nx Nd p1 : ℕ} (r : ZMod Nω → ℕ) (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Φ : Matrix (Fin Nx) (Fin p1) ℂ) (k l : ZMod Nω) (Qhatk Gk : Matrix (Fin Nx) (Fin Nd) ℂ)
    (b : (Fin Nx → ℂ) → (Fin Nx → ℂ) → (Fin Nx → ℂ))
    (Ψl : Matrix (Fin Nx) (Fin (r l)) ℂ) (Ψi : Matrix (Fin Nx) (Fin (r (k - l))) ℂ)
    (m : Fin (r l)) (n : Fin (r (k - l))) :
    triadicVecM r W Φ k l Qhatk Gk b Ψl Ψi m n =
      (Φᴴ * W * Qhatk * Matrix.wPinv W Gk) *ᵥ b (Ψl.col m) (Ψi.col n) := rfl

/-- Exactness of `Papers.arxiv_2411_13531.triadicVecN` when $i\omega_k I - A$ and $G_k^* W G_k$
are invertible and
$b(\psi_{lm}, \psi_{k-l,n}) \in \mathrm{col}(G_k)$. -/
theorem triadicVecN_eq_exact_of_mem_col {Nω Nx Nd : ℕ} (r : ZMod Nω → ℕ)
    (W A : Matrix (Fin Nx) (Fin Nx) ℂ) (ω : ZMod Nω → ℝ)
    (Ψ : ∀ k' : ZMod Nω, Matrix (Fin Nx) (Fin (r k')) ℂ)
    (Qhat : ZMod Nω → Matrix (Fin Nx) (Fin Nd) ℂ)
    (b : (Fin Nx → ℂ) → (Fin Nx → ℂ) → (Fin Nx → ℂ)) (k l : ZMod Nω)
    (m : Fin (r l)) (n : Fin (r (k - l)))
    (hRes : IsUnit ((Complex.I * ω k) • 1 - A))
    (hG : IsUnit ((resolventResidualData A ω Qhat k)ᴴ * W * resolventResidualData A ω Qhat k))
    (hmem : b ((Ψ l).col m) ((Ψ (k - l)).col n) ∈
      LinearMap.range (resolventResidualData A ω Qhat k).mulVecLin) :
    triadicVecN r W k l (Ψ k) (Qhat k) (resolventResidualData A ω Qhat k) b (Ψ l) (Ψ (k - l))
        m n =
      ((Ψ k)ᴴ * W * resolventOp A ω k) *ᵥ b ((Ψ l).col m) ((Ψ (k - l)).col n) := by
  have hassoc : (Ψ k)ᴴ * W * Qhat k * Matrix.wPinv W (resolventResidualData A ω Qhat k) =
      ((Ψ k)ᴴ * W) * (Qhat k * Matrix.wPinv W (resolventResidualData A ω Qhat k)) := by
    simp only [Matrix.mul_assoc]
  rw [triadicVecN_def, hassoc, ← Matrix.mulVec_mulVec,
    resolvent_subspace_approx_mulVec_of_mem_range W A ω Qhat k hRes hG hmem,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Exactness of `Papers.arxiv_2411_13531.triadicVecM` when $i\omega_k I - A$ and $G_k^* W G_k$
are invertible and
$b(\psi_{lm}, \psi_{k-l,n}) \in \mathrm{col}(G_k)$. -/
theorem triadicVecM_eq_exact_of_mem_col {Nω Nx Nd p1 : ℕ} (r : ZMod Nω → ℕ)
    (W A : Matrix (Fin Nx) (Fin Nx) ℂ) (Φ : Matrix (Fin Nx) (Fin p1) ℂ) (ω : ZMod Nω → ℝ)
    (Ψ : ∀ k' : ZMod Nω, Matrix (Fin Nx) (Fin (r k')) ℂ)
    (Qhat : ZMod Nω → Matrix (Fin Nx) (Fin Nd) ℂ)
    (b : (Fin Nx → ℂ) → (Fin Nx → ℂ) → (Fin Nx → ℂ)) (k l : ZMod Nω)
    (m : Fin (r l)) (n : Fin (r (k - l)))
    (hRes : IsUnit ((Complex.I * ω k) • 1 - A))
    (hG : IsUnit ((resolventResidualData A ω Qhat k)ᴴ * W * resolventResidualData A ω Qhat k))
    (hmem : b ((Ψ l).col m) ((Ψ (k - l)).col n) ∈
      LinearMap.range (resolventResidualData A ω Qhat k).mulVecLin) :
    triadicVecM r W Φ k l (Qhat k) (resolventResidualData A ω Qhat k) b (Ψ l) (Ψ (k - l)) m n =
      (Φᴴ * W * resolventOp A ω k) *ᵥ b ((Ψ l).col m) ((Ψ (k - l)).col n) := by
  have hassoc : Φᴴ * W * Qhat k * Matrix.wPinv W (resolventResidualData A ω Qhat k) =
      (Φᴴ * W) * (Qhat k * Matrix.wPinv W (resolventResidualData A ω Qhat k)) := by
    simp only [Matrix.mul_assoc]
  rw [triadicVecM_def, hassoc, ← Matrix.mulVec_mulVec,
    resolvent_subspace_approx_mulVec_of_mem_range W A ω Qhat k hRes hG hmem,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- For a $W$-orthonormal frame `Ψk`, the spatial energy norm $\| \Psi_k v \|_W^2$ equals the
coordinate squared norm `Matrix.wNormSq 1 v`. -/
theorem wNormSq_mulVec_of_isWOrthonormal {Nx rk : ℕ} {W : Matrix (Fin Nx) (Fin Nx) ℂ}
    {Ψk : Matrix (Fin Nx) (Fin rk) ℂ} (hΨ : Matrix.IsWOrthonormal W Ψk) (v : Fin rk → ℂ) :
    Matrix.wNormSq W (Ψk *ᵥ v) = Matrix.wNormSq (1 : Matrix (Fin rk) (Fin rk) ℂ) v := by
  rw [hΨ.wNormSq_mulVec, Matrix.wNormSq_one]

/-- Sparse triadic inclusion set:
$\mathcal{N}_k = \{(l, m, n) : \|\boldsymbol{n}_{klmn}\|_2^2 \lambda_{lm} \lambda_{k-l,n} >
\varepsilon\}$. -/
noncomputable def triadicInclusionSet {Nω : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (nklmn : ∀ k l : ZMod Nω, Fin (r l) → Fin (r (k - l)) → (Fin (r k) → ℂ))
    (lam : ∀ l : ZMod Nω, Fin (r l) → ℝ) (ε : ℝ) (k : ZMod Nω) :
    Finset ((l : ZMod Nω) × Fin (r l) × Fin (r (k - l))) := by
  classical
  exact Finset.univ.filter fun t ↦
    ε < Matrix.wNormSq (1 : Matrix (Fin (r k)) (Fin (r k)) ℂ) (nklmn k t.1 t.2.1 t.2.2) *
      lam t.1 t.2.1 * lam (k - t.1) t.2.2

/-- Membership characterization for `Papers.arxiv_2411_13531.triadicInclusionSet`. -/
@[simp]
theorem mem_triadicInclusionSet_iff {Nω : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (nklmn : ∀ k l : ZMod Nω, Fin (r l) → Fin (r (k - l)) → (Fin (r k) → ℂ))
    (lam : ∀ l : ZMod Nω, Fin (r l) → ℝ) (ε : ℝ) (k : ZMod Nω)
    (t : (l : ZMod Nω) × Fin (r l) × Fin (r (k - l))) :
    t ∈ triadicInclusionSet r nklmn lam ε k ↔
      ε < Matrix.wNormSq (1 : Matrix (Fin (r k)) (Fin (r k)) ℂ) (nklmn k t.1 t.2.1 t.2.2) *
        lam t.1 t.2.1 * lam (k - t.1) t.2.2 := by
  classical
  simp [triadicInclusionSet]

/-- Antitonicity of `Papers.arxiv_2411_13531.triadicInclusionSet` in the threshold `ε`: larger
thresholds retain
fewer triadic interactions. -/
theorem triadicInclusionSet_mono {Nω : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (nklmn : ∀ k l : ZMod Nω, Fin (r l) → Fin (r (k - l)) → (Fin (r k) → ℂ))
    (lam : ∀ l : ZMod Nω, Fin (r l) → ℝ) {ε₁ ε₂ : ℝ} (hε : ε₂ ≤ ε₁) (k : ZMod Nω) :
    triadicInclusionSet r nklmn lam ε₁ k ⊆ triadicInclusionSet r nklmn lam ε₂ k := by
  intro t ht
  rw [mem_triadicInclusionSet_iff] at ht ⊢
  exact lt_of_le_of_lt hε ht

/-- Any negative threshold `ε < 0` with nonnegative SPOD energies retains all triadic
interactions. -/
theorem triadicInclusionSet_eq_univ_of_neg {Nω : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (nklmn : ∀ k l : ZMod Nω, Fin (r l) → Fin (r (k - l)) → (Fin (r k) → ℂ))
    (lam : ∀ l : ZMod Nω, Fin (r l) → ℝ) (hlam : ∀ l m, 0 ≤ lam l m) {ε : ℝ} (hε : ε < 0)
    (k : ZMod Nω) : triadicInclusionSet r nklmn lam ε k = Finset.univ := by
  ext t
  rw [mem_triadicInclusionSet_iff]
  have hnonneg : 0 ≤ Matrix.wNormSq (1 : Matrix (Fin (r k)) (Fin (r k)) ℂ)
      (nklmn k t.1 t.2.1 t.2.2) * lam t.1 t.2.1 * lam (k - t.1) t.2.2 :=
    mul_nonneg (mul_nonneg (Matrix.wNormSq_nonneg Matrix.PosSemidef.one _) (hlam _ _)) (hlam _ _)
  exact ⟨fun _ ↦ Finset.mem_univ t, fun _ ↦ lt_of_lt_of_le hε hnonneg⟩

/-- Proxy-expectation equivalence: when $\mathbb{E}[|a_1|^2] = \lambda_1$,
$\mathbb{E}[|a_2|^2] = \lambda_2$, and $\mathbb{E}[|a_1 a_2|^2] = \mathbb{E}[|a_1|^2]
\mathbb{E}[|a_2|^2]$, we have $\mathbb{E}[\|(a_1 a_2) n\|_2^2] = \|n\|_2^2 \lambda_1 \lambda_2$. -/
theorem triadic_proxy_eq_expectation {rk : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (nvec : Fin rk → ℂ) (a₁ a₂ : Ω → ℂ) {lam₁ lam₂ : ℝ}
    (hlam₁ : ∫ ω, ‖a₁ ω‖ ^ 2 ∂μ = lam₁) (hlam₂ : ∫ ω, ‖a₂ ω‖ ^ 2 ∂μ = lam₂)
    (hfact : ∫ ω, ‖a₁ ω * a₂ ω‖ ^ 2 ∂μ = (∫ ω, ‖a₁ ω‖ ^ 2 ∂μ) * (∫ ω, ‖a₂ ω‖ ^ 2 ∂μ)) :
    ∫ ω, Matrix.wNormSq (1 : Matrix (Fin rk) (Fin rk) ℂ) ((a₁ ω * a₂ ω) • nvec) ∂μ =
      Matrix.wNormSq (1 : Matrix (Fin rk) (Fin rk) ℂ) nvec * lam₁ * lam₂ := by
  simp_rw [Matrix.wNormSq_smul]
  rw [integral_mul_const, hfact, hlam₁, hlam₂]
  ring

/-- Independent random coefficients factorize in `L²` expectation (`ProbabilityTheory.IndepFun`),
making the triadic energy proxy equal to $\mathbb{E}[\|(a_1 a_2) n\|_2^2]$. -/
theorem triadic_proxy_eq_expectation_of_indepFun {rk : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (nvec : Fin rk → ℂ) {a₁ a₂ : Ω → ℂ} (hind : a₁ ⟂ᵢ[μ] a₂)
    (ha₁ : AEStronglyMeasurable a₁ μ) (ha₂ : AEStronglyMeasurable a₂ μ) {lam₁ lam₂ : ℝ}
    (hlam₁ : ∫ ω, ‖a₁ ω‖ ^ 2 ∂μ = lam₁) (hlam₂ : ∫ ω, ‖a₂ ω‖ ^ 2 ∂μ = lam₂) :
    ∫ ω, Matrix.wNormSq (1 : Matrix (Fin rk) (Fin rk) ℂ) ((a₁ ω * a₂ ω) • nvec) ∂μ =
      Matrix.wNormSq (1 : Matrix (Fin rk) (Fin rk) ℂ) nvec * lam₁ * lam₂ := by
  refine triadic_proxy_eq_expectation μ nvec a₁ a₂ hlam₁ hlam₂ ?_
  have hindSq : (fun ω ↦ ‖a₁ ω‖ ^ 2) ⟂ᵢ[μ] (fun ω ↦ ‖a₂ ω‖ ^ 2) :=
    hind.comp (continuous_norm.pow 2).measurable (continuous_norm.pow 2).measurable
  have hm₁ : AEStronglyMeasurable (fun ω ↦ ‖a₁ ω‖ ^ 2) μ :=
    (continuous_norm.pow 2).comp_aestronglyMeasurable ha₁
  have hm₂ : AEStronglyMeasurable (fun ω ↦ ‖a₂ ω‖ ^ 2) μ :=
    (continuous_norm.pow 2).comp_aestronglyMeasurable ha₂
  simp_rw [norm_mul, mul_pow]
  exact hindSq.integral_fun_mul_eq_mul_integral hm₁ hm₂

/-- Repaired sparse triadic nonlinear SSOP right-hand side (with $\Phi^* W q_0$, $N_\omega^{-1}$
scaling on forcing and direct triadic sums, outer sum over $l \in \mathbb{Z}/N_\omega\mathbb{Z}$,
minus sign, $N_\omega^{-2}$ scaling, and indices $a_{pm} a_{l-p,n}$ on the transient triadic sum):
$$E_k \hat{f}_k + \frac{1}{N_\omega}\sum_{(l,m,n)\in\mathcal{N}_k} n_{klmn} a_{lm} a_{k-l,n}
+ H_k \Bigl(\Phi^* W q_0 - \frac{1}{N_\omega}\sum_l J_l \hat{f}_l -
\frac{1}{N_\omega^2}\sum_l \sum_{(p,m,n)\in\mathcal{N}_l} m_{lpmn} a_{pm} a_{l-p,n}\Bigr).$$ -/
noncomputable def triadicNonlinearSSOP {Nω Nx Nf p1 : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (Φ : Matrix (Fin Nx) (Fin p1) ℂ)
    (J : ZMod Nω → Matrix (Fin p1) (Fin Nf) ℂ)
    (Nk : ∀ k : ZMod Nω, Finset ((l : ZMod Nω) × Fin (r l) × Fin (r (k - l))))
    (nklmn : ∀ k l : ZMod Nω, Fin (r l) → Fin (r (k - l)) → (Fin (r k) → ℂ))
    (mklmn : ∀ k l : ZMod Nω, Fin (r l) → Fin (r (k - l)) → (Fin p1 → ℂ))
    (q₀ : Fin Nx → ℂ) (fhat : ZMod Nω → Fin Nf → ℂ) (a : ∀ k : ZMod Nω, Fin (r k) → ℂ)
    (k : ZMod Nω) (Ek : Matrix (Fin (r k)) (Fin Nf) ℂ) (Hk : Matrix (Fin (r k)) (Fin p1) ℂ) :
    Fin (r k) → ℂ :=
  Ek *ᵥ fhat k +
    (Nω : ℂ)⁻¹ • ∑ t ∈ Nk k, (a t.1 t.2.1 * a (k - t.1) t.2.2) • nklmn k t.1 t.2.1 t.2.2 +
    Hk *ᵥ (Φᴴ *ᵥ (W *ᵥ q₀) - (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, J l *ᵥ fhat l -
      ((Nω : ℂ)⁻¹ * (Nω : ℂ)⁻¹) • ∑ l : ZMod Nω, ∑ t ∈ Nk l,
        (a t.1 t.2.1 * a (l - t.1) t.2.2) • mklmn l t.1 t.2.1 t.2.2)

/-- Definitional formula for `Papers.arxiv_2411_13531.triadicNonlinearSSOP`. -/
theorem triadicNonlinearSSOP_def {Nω Nx Nf p1 : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (Φ : Matrix (Fin Nx) (Fin p1) ℂ)
    (J : ZMod Nω → Matrix (Fin p1) (Fin Nf) ℂ)
    (Nk : ∀ k : ZMod Nω, Finset ((l : ZMod Nω) × Fin (r l) × Fin (r (k - l))))
    (nklmn : ∀ k l : ZMod Nω, Fin (r l) → Fin (r (k - l)) → (Fin (r k) → ℂ))
    (mklmn : ∀ k l : ZMod Nω, Fin (r l) → Fin (r (k - l)) → (Fin p1 → ℂ))
    (q₀ : Fin Nx → ℂ) (fhat : ZMod Nω → Fin Nf → ℂ) (a : ∀ k : ZMod Nω, Fin (r k) → ℂ)
    (k : ZMod Nω) (Ek : Matrix (Fin (r k)) (Fin Nf) ℂ) (Hk : Matrix (Fin (r k)) (Fin p1) ℂ) :
    triadicNonlinearSSOP r W Φ J Nk nklmn mklmn q₀ fhat a k Ek Hk =
      Ek *ᵥ fhat k +
        (Nω : ℂ)⁻¹ • ∑ t ∈ Nk k, (a t.1 t.2.1 * a (k - t.1) t.2.2) • nklmn k t.1 t.2.1 t.2.2 +
        Hk *ᵥ (Φᴴ *ᵥ (W *ᵥ q₀) - (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, J l *ᵥ fhat l -
          ((Nω : ℂ)⁻¹ * (Nω : ℂ)⁻¹) • ∑ l : ZMod Nω, ∑ t ∈ Nk l,
            (a t.1 t.2.1 * a (l - t.1) t.2.2) • mklmn l t.1 t.2.1 t.2.2) := rfl

@[simp, grind =]
theorem triadicNonlinearSSOP_apply {Nω Nx Nf p1 : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (Φ : Matrix (Fin Nx) (Fin p1) ℂ)
    (J : ZMod Nω → Matrix (Fin p1) (Fin Nf) ℂ)
    (Nk : ∀ k : ZMod Nω, Finset ((l : ZMod Nω) × Fin (r l) × Fin (r (k - l))))
    (nklmn : ∀ k l : ZMod Nω, Fin (r l) → Fin (r (k - l)) → (Fin (r k) → ℂ))
    (mklmn : ∀ k l : ZMod Nω, Fin (r l) → Fin (r (k - l)) → (Fin p1 → ℂ))
    (q₀ : Fin Nx → ℂ) (fhat : ZMod Nω → Fin Nf → ℂ) (a : ∀ k : ZMod Nω, Fin (r k) → ℂ)
    (k : ZMod Nω) (Ek : Matrix (Fin (r k)) (Fin Nf) ℂ) (Hk : Matrix (Fin (r k)) (Fin p1) ℂ) :
    triadicNonlinearSSOP r W Φ J Nk nklmn mklmn q₀ fhat a k Ek Hk =
      Ek *ᵥ fhat k +
        (Nω : ℂ)⁻¹ • ∑ t ∈ Nk k, (a t.1 t.2.1 * a (k - t.1) t.2.2) • nklmn k t.1 t.2.1 t.2.2 +
        Hk *ᵥ (Φᴴ *ᵥ (W *ᵥ q₀) - (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, J l *ᵥ fhat l -
          ((Nω : ℂ)⁻¹ * (Nω : ℂ)⁻¹) • ∑ l : ZMod Nω, ∑ t ∈ Nk l,
            (a t.1 t.2.1 * a (l - t.1) t.2.2) • mklmn l t.1 t.2.1 t.2.2) := rfl

/-- When `a = 0`, `Papers.arxiv_2411_13531.triadicNonlinearSSOP` reduces identically to
`Papers.arxiv_2411_13531.linearSSOP`. -/
theorem triadicNonlinearSSOP_zero_nonlinearity {Nω Nx Nf p1 : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (Φ : Matrix (Fin Nx) (Fin p1) ℂ)
    (J : ZMod Nω → Matrix (Fin p1) (Fin Nf) ℂ)
    (Nk : ∀ k : ZMod Nω, Finset ((l : ZMod Nω) × Fin (r l) × Fin (r (k - l))))
    (nklmn : ∀ k l : ZMod Nω, Fin (r l) → Fin (r (k - l)) → (Fin (r k) → ℂ))
    (mklmn : ∀ k l : ZMod Nω, Fin (r l) → Fin (r (k - l)) → (Fin p1 → ℂ))
    (q₀ : Fin Nx → ℂ) (fhat : ZMod Nω → Fin Nf → ℂ)
    (k : ZMod Nω) (Ek : Matrix (Fin (r k)) (Fin Nf) ℂ) (Hk : Matrix (Fin (r k)) (Fin p1) ℂ) :
    triadicNonlinearSSOP r W Φ J Nk nklmn mklmn q₀ fhat 0 k Ek Hk =
      linearSSOP W Φ Ek Hk J q₀ fhat k := by
  simp [triadicNonlinearSSOP_apply, linearSSOP_apply]

private lemma sum_triadic_univ_eq {Nω Nx Ny : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (M : Matrix (Fin Ny) (Fin Nx) ℂ) (v : ∀ l : ZMod Nω, Fin (r l) → ℂ) (k : ZMod Nω)
    (Ψ : ∀ k' : ZMod Nω, Matrix (Fin Nx) (Fin (r k')) ℂ)
    (b : (Fin Nx → ℂ) →ₗ[ℂ] (Fin Nx → ℂ) →ₗ[ℂ] (Fin Nx → ℂ)) :
    (M *ᵥ ((Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, ∑ m : Fin (r l), ∑ n : Fin (r (k - l)),
        (v l m * v (k - l) n) • b ((Ψ l).col m) ((Ψ (k - l)).col n))) =
      (Nω : ℂ)⁻¹ • ∑ t : (l : ZMod Nω) × Fin (r l) × Fin (r (k - l)),
        (v t.1 t.2.1 * v (k - t.1) t.2.2) •
          (M *ᵥ b ((Ψ t.1).col t.2.1) ((Ψ (k - t.1)).col t.2.2)) := by
  rw [Matrix.mulVec_smul, Matrix.mulVec_sum, Fintype.sum_sigma]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mulVec_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Matrix.mulVec_smul]

/-- **Exact consistency of `Papers.arxiv_2411_13531.triadicNonlinearSSOP` with
`Papers.arxiv_2411_13531.nonlinearSpatialSSOP`**:
when every triadic interaction is retained (`∀ l, Nk l = Finset.univ`), `iω_l I - A` and
`G_l^* W G_l` are invertible, and every interaction vector $b(\psi_{lm}, \psi_{i-l,n})$ lies in
$\mathrm{col}(G_i)$, `Papers.arxiv_2411_13531.triadicNonlinearSSOP` agrees identically with
`Papers.arxiv_2411_13531.nonlinearSpatialSSOP`. -/
theorem triadicNonlinearSSOP_eq_nonlinearSpatialSSOP_of_univ {Nω Nx Nf Nd p1 : ℕ} [NeZero Nω]
    (r : ZMod Nω → ℕ) (W A : Matrix (Fin Nx) (Fin Nx) ℂ) (Φ : Matrix (Fin Nx) (Fin p1) ℂ)
    (Ψ : ∀ k : ZMod Nω, Matrix (Fin Nx) (Fin (r k)) ℂ)
    (Qhat : ZMod Nω → Matrix (Fin Nx) (Fin Nd) ℂ) {Δt T : ℝ} (hΔt : 0 < Δt)
    (hT : T = (Nω : ℝ) * Δt) (b : (Fin Nx → ℂ) →ₗ[ℂ] (Fin Nx → ℂ) →ₗ[ℂ] (Fin Nx → ℂ))
    (Ek : ∀ k : ZMod Nω, Matrix (Fin (r k)) (Fin Nf) ℂ)
    (Hk : ∀ k : ZMod Nω, Matrix (Fin (r k)) (Fin p1) ℂ)
    (J : ZMod Nω → Matrix (Fin p1) (Fin Nf) ℂ)
    (Nk : ∀ k : ZMod Nω, Finset ((l : ZMod Nω) × Fin (r l) × Fin (r (k - l))))
    (hNk : ∀ l : ZMod Nω, Nk l = Finset.univ) (q₀ : Fin Nx → ℂ) (fhat : ZMod Nω → Fin Nf → ℂ)
    (a : ∀ k : ZMod Nω, Fin (r k) → ℂ)
    (hRes : ∀ l : ZMod Nω, IsUnit ((Complex.I * spodFreq Nω T l) • 1 - A))
    (hG : ∀ l : ZMod Nω,
      IsUnit ((resolventResidualData A (spodFreq Nω T) Qhat l)ᴴ * W *
        resolventResidualData A (spodFreq Nω T) Qhat l))
    (hcolb : ∀ i l : ZMod Nω, ∀ m : Fin (r l), ∀ n : Fin (r (i - l)),
      b ((Ψ l).col m) ((Ψ (i - l)).col n) ∈
        LinearMap.range (resolventResidualData A (spodFreq Nω T) Qhat i).mulVecLin)
    (k : ZMod Nω) :
    let G : ZMod Nω → Matrix (Fin Nx) (Fin Nd) ℂ := resolventResidualData A (spodFreq Nω T) Qhat
    let R : ZMod Nω → Matrix (Fin Nx) (Fin Nx) ℂ := resolventOp A (spodFreq Nω T)
    let bf : (Fin Nx → ℂ) → (Fin Nx → ℂ) → (Fin Nx → ℂ) := fun x y ↦ b x y
    let nklmn := fun i l m n ↦ triadicVecN r W i l (Ψ i) (Qhat i) (G i) bf (Ψ l) (Ψ (i - l)) m n
    let mklmn := fun i l m n ↦ triadicVecM r W Φ i l (Qhat i) (G i) bf (Ψ l) (Ψ (i - l)) m n
    let nhat := nlFreqFromSpod r Ψ Δt T (fun q ↦ b q q) a
    triadicNonlinearSSOP r W Φ J Nk nklmn mklmn q₀ fhat a k (Ek k) (Hk k) =
      nonlinearSpatialSSOP W Φ (Ψ k) R (Ek k) (Hk k) J q₀ fhat nhat k := by
  intro G R bf nklmn mklmn nhat
  have hn_eq (i : ZMod Nω) : nhat i = (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, ∑ m : Fin (r l),
      ∑ n : Fin (r (i - l)), (a l m * a (i - l) n) • b ((Ψ l).col m) ((Ψ (i - l)).col n) :=
    nlFreqFromSpod_bilinear_exact r Ψ hΔt hT b a i
  have hdir :
      (Nω : ℂ)⁻¹ • ∑ t ∈ Nk k, (a t.1 t.2.1 * a (k - t.1) t.2.2) • nklmn k t.1 t.2.1 t.2.2 =
        ((Ψ k)ᴴ * W * R k) *ᵥ nhat k := by
    rw [hNk k, hn_eq k, sum_triadic_univ_eq r ((Ψ k)ᴴ * W * R k) a k Ψ b]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    congr 1
    exact triadicVecN_eq_exact_of_mem_col r W A (spodFreq Nω T) Ψ Qhat bf k t.1 t.2.1 t.2.2
      (hRes k) (hG k) (hcolb k t.1 t.2.1 t.2.2)
  have htr :
      ((Nω : ℂ)⁻¹ * (Nω : ℂ)⁻¹) • ∑ l : ZMod Nω, ∑ t ∈ Nk l,
          (a t.1 t.2.1 * a (l - t.1) t.2.2) • mklmn l t.1 t.2.1 t.2.2 =
        (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, (Φᴴ * W * R l) *ᵥ nhat l := by
    rw [← smul_smul (Nω : ℂ)⁻¹ (Nω : ℂ)⁻¹, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hNk l, hn_eq l, sum_triadic_univ_eq r (Φᴴ * W * R l) a l Ψ b]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    congr 1
    exact triadicVecM_eq_exact_of_mem_col r W A Φ (spodFreq Nω T) Ψ Qhat bf l t.1 t.2.1 t.2.2
      (hRes l) (hG l) (hcolb l t.1 t.2.1 t.2.2)
  rw [triadicNonlinearSSOP_apply, nonlinearSpatialSSOP_apply, hdir, htr]

/-- **Full-trajectory sparse triadic consistency (truncated SPOD rank `r k ≤ Nx`)**: when every
triadic pair is retained (`∀ l, Nk l = Finset.univ`) and an exact quadratic ODE trajectory `q` lies
in the truncated SPOD subspace, `Papers.arxiv_2411_13531.triadicNonlinearSSOP` recovers
`spodEncoder` identically. -/
theorem triadicNonlinearSSOP_eq_exact_of_subspace_trunc {Nω Nx Nf : ℕ} [NeZero Nω]
    (r : ZMod Nω → ℕ) (W A : Matrix (Fin Nx) (Fin Nx) ℂ) (B : Matrix (Fin Nx) (Fin Nf) ℂ)
    (b : (Fin Nx → ℂ) →ₗ[ℂ] (Fin Nx → ℂ) →ₗ[ℂ] (Fin Nx → ℂ))
    (Φ : Matrix (Fin Nx) (Fin Nx) ℂ) (hΦ : Matrix.IsWOrthonormal W Φ)
    (Ψ : ∀ k : ZMod Nω, Matrix (Fin Nx) (Fin (r k)) ℂ) (Ψfull : Matrix (Fin Nx) (Fin Nx) ℂ)
    (hΨfull : Matrix.IsWOrthonormal W Ψfull) (Qhat : ZMod Nω → Matrix (Fin Nx) (Fin Nx) ℂ)
    (Nk : ∀ k : ZMod Nω, Finset ((l : ZMod Nω) × Fin (r l) × Fin (r (k - l))))
    (hNk : ∀ l : ZMod Nω, Nk l = Finset.univ) (Δt T : ℝ) (hΔt : 0 < Δt) (hT : T = (Nω : ℝ) * Δt)
    (q₀ : Fin Nx → ℂ) (fhat : ZMod Nω → Fin Nf → ℂ) (f : ℝ → Fin Nf → ℂ)
    (hf : ∀ t : ℝ,
      f t = (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, Complex.exp (Complex.I * spodFreq Nω T l * t) • fhat l)
    (q : ℝ → Fin Nx → ℂ) (hq : IsNonlinearODESol A B (fun v ↦ b v v) q₀ f q)
    (nhat : ZMod Nω → Fin Nx → ℂ)
    (hn : ∀ t : ℝ, b (q t) (q t) =
      (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, Complex.exp (Complex.I * spodFreq Nω T l * t) • nhat l)
    (hRes : ∀ l : ZMod Nω, IsUnit ((Complex.I * spodFreq Nω T l) • 1 - A))
    (hGeom : ∀ k' : ZMod Nω,
      IsUnit (1 - NormedSpace.exp ((Δt : ℂ) • (A - (Complex.I * spodFreq Nω T k') • 1))))
    (hG : ∀ l : ZMod Nω,
      IsUnit ((resolventResidualData A (spodFreq Nω T) Qhat l)ᴴ * W *
        resolventResidualData A (spodFreq Nω T) Qhat l))
    (hcolB : ∀ l : ZMod Nω, ∀ j : Fin Nf,
      B.col j ∈ LinearMap.range (resolventResidualData A (spodFreq Nω T) Qhat l).mulVecLin)
    (hcolb : ∀ i l : ZMod Nω, ∀ m : Fin (r l), ∀ n : Fin (r (i - l)),
      b ((Ψ l).col m) ((Ψ (i - l)).col n) ∈
        LinearMap.range (resolventResidualData A (spodFreq Nω T) Qhat i).mulVecLin)
    (hExactQ : ∀ j : ZMod Nω,
      spodDecoder r Ψ Δt T (spodEncoder r W Ψ (fun m ↦ q (timeGrid Δt m))) j = q (timeGrid Δt j))
    (k : ZMod Nω) (hr : r k ≤ Nx)
    (hΨk : ∀ i (m : Fin (r k)), Ψ k i m = Ψfull i (Fin.castLE hr m)) :
    let G : ZMod Nω → Matrix (Fin Nx) (Fin Nx) ℂ := resolventResidualData A (spodFreq Nω T) Qhat
    let qGrid : ZMod Nω → Fin Nx → ℂ := fun j ↦ q (timeGrid Δt j)
    let aExact := spodEncoder r W Ψ qGrid
    let bf : (Fin Nx → ℂ) → (Fin Nx → ℂ) → (Fin Nx → ℂ) := fun x y ↦ b x y
    let Ek := ssopE W (Ψ k) (Qhat k) (G k) B
    let Hk := ssopH W A Ψfull Φ (r k) Δt T (spodFreq Nω T k)
    let J := fun l : ZMod Nω ↦ ssopJ W Φ (Qhat l) (G l) B
    let nklmn := fun i l m n ↦ triadicVecN r W i l (Ψ i) (Qhat i) (G i) bf (Ψ l) (Ψ (i - l)) m n
    let mklmn := fun i l m n ↦ triadicVecM r W Φ i l (Qhat i) (G i) bf (Ψ l) (Ψ (i - l)) m n
    triadicNonlinearSSOP r W Φ J Nk nklmn mklmn q₀ fhat aExact k Ek Hk = aExact k := by
  intro G qGrid aExact bf Ek Hk J nklmn mklmn
  have htri := triadicNonlinearSSOP_eq_nonlinearSpatialSSOP_of_univ r W A Φ Ψ Qhat hΔt hT b
    (fun l ↦ ssopE W (Ψ l) (Qhat l) (G l) B)
    (fun l ↦ ssopH W A Ψfull Φ (r l) Δt T (spodFreq Nω T l))
    J Nk hNk q₀ fhat aExact hRes hG hcolb k
  dsimp only at htri
  have hn_eq : nlFreqFromSpod r Ψ Δt T (fun v ↦ b v v) aExact =
      nlFreqFromGrid (fun v ↦ b v v) (𝓕 qGrid) := by
    ext l idx
    rw [nlFreqFromSpod_def, nlFreqFromGrid_def]
    have hfun : (fun j : ZMod Nω ↦ b (spodDecoder r Ψ Δt T aExact j)
          (spodDecoder r Ψ Δt T aExact j)) =
        fun j : ZMod Nω ↦ b (𝓕⁻ (𝓕 qGrid) j) (𝓕⁻ (𝓕 qGrid) j) := by
      funext j; rw [hExactQ j, ZMod.dft.symm_apply_apply qGrid]
    rw [hfun]
  rw [htri, hn_eq]
  exact nonlinearSpatialSSOP_eq_exact_of_subspace_trunc r W A B (fun v ↦ b v v) Φ hΦ Ψ Ψfull
    hΨfull Qhat Δt T hΔt hT q₀ fhat f hf q hq nhat hn hRes hGeom hG hcolB k hr hΨk

/-- Repaired online quadratic triadic nonlinear term `w_k(a)` (restoring $N_\omega^{-1}$ on `w_k`
and $N_\omega^{-2}$ on `w^{\Phi}`):
$$\frac{1}{N_\omega}\sum_{(l,m,n)\in\mathcal{N}_k} n_{klmn} a_{lm} a_{k-l,n} -
H_k \Bigl(\frac{1}{N_\omega^2}\sum_l \sum_{(p,m,n)\in\mathcal{N}_l}
m_{lpmn} a_{pm} a_{l-p,n}\Bigr).$$ -/
noncomputable def alg4TriadicTerm {Nω p1 : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (Nk : ∀ k : ZMod Nω, Finset ((l : ZMod Nω) × Fin (r l) × Fin (r (k - l))))
    (nklmn : ∀ k l : ZMod Nω, Fin (r l) → Fin (r (k - l)) → (Fin (r k) → ℂ))
    (mklmn : ∀ k l : ZMod Nω, Fin (r l) → Fin (r (k - l)) → (Fin p1 → ℂ))
    (H : ∀ k : ZMod Nω, Matrix (Fin (r k)) (Fin p1) ℂ)
    (a : ∀ k : ZMod Nω, Fin (r k) → ℂ) (k : ZMod Nω) : Fin (r k) → ℂ :=
  (Nω : ℂ)⁻¹ • ∑ t ∈ Nk k, (a t.1 t.2.1 * a (k - t.1) t.2.2) • nklmn k t.1 t.2.1 t.2.2 -
    H k *ᵥ (((Nω : ℂ)⁻¹ * (Nω : ℂ)⁻¹) • ∑ l : ZMod Nω, ∑ t ∈ Nk l,
      (a t.1 t.2.1 * a (l - t.1) t.2.2) • mklmn l t.1 t.2.1 t.2.2)

/-- Definitional formula for `Papers.arxiv_2411_13531.alg4TriadicTerm`. -/
theorem alg4TriadicTerm_def {Nω p1 : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (Nk : ∀ k : ZMod Nω, Finset ((l : ZMod Nω) × Fin (r l) × Fin (r (k - l))))
    (nklmn : ∀ k l : ZMod Nω, Fin (r l) → Fin (r (k - l)) → (Fin (r k) → ℂ))
    (mklmn : ∀ k l : ZMod Nω, Fin (r l) → Fin (r (k - l)) → (Fin p1 → ℂ))
    (H : ∀ k : ZMod Nω, Matrix (Fin (r k)) (Fin p1) ℂ)
    (a : ∀ k : ZMod Nω, Fin (r k) → ℂ) (k : ZMod Nω) :
    alg4TriadicTerm r Nk nklmn mklmn H a k =
      (Nω : ℂ)⁻¹ • ∑ t ∈ Nk k, (a t.1 t.2.1 * a (k - t.1) t.2.2) • nklmn k t.1 t.2.1 t.2.2 -
        H k *ᵥ (((Nω : ℂ)⁻¹ * (Nω : ℂ)⁻¹) • ∑ l : ZMod Nω, ∑ t ∈ Nk l,
          (a t.1 t.2.1 * a (l - t.1) t.2.2) • mklmn l t.1 t.2.1 t.2.2) := rfl

/-- **Online constant + quadratic triadic decomposition**: summing
`Papers.arxiv_2411_13531.alg2ConstTerm` (on `fGrid = 𝓕⁻ fhat`) and
`Papers.arxiv_2411_13531.alg4TriadicTerm` equals `Papers.arxiv_2411_13531.triadicNonlinearSSOP`.
-/
theorem triadicNonlinearSSOP_eq_alg2_add_alg4 {Nω Nx Nf p1 : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (Φ : Matrix (Fin Nx) (Fin p1) ℂ)
    (E : ∀ k : ZMod Nω, Matrix (Fin (r k)) (Fin Nf) ℂ)
    (H : ∀ k : ZMod Nω, Matrix (Fin (r k)) (Fin p1) ℂ)
    (J : ZMod Nω → Matrix (Fin p1) (Fin Nf) ℂ)
    (Nk : ∀ k : ZMod Nω, Finset ((l : ZMod Nω) × Fin (r l) × Fin (r (k - l))))
    (nklmn : ∀ k l : ZMod Nω, Fin (r l) → Fin (r (k - l)) → (Fin (r k) → ℂ))
    (mklmn : ∀ k l : ZMod Nω, Fin (r l) → Fin (r (k - l)) → (Fin p1 → ℂ))
    (q₀ : Fin Nx → ℂ) (fhat : ZMod Nω → Fin Nf → ℂ) (a : ∀ k : ZMod Nω, Fin (r k) → ℂ)
    (k : ZMod Nω) :
    triadicNonlinearSSOP r W Φ J Nk nklmn mklmn q₀ fhat a k (E k) (H k) =
      alg2ConstTerm r W Φ E H J q₀ (𝓕⁻ fhat) k + alg4TriadicTerm r Nk nklmn mklmn H a k := by
  have hdft : 𝓕 (𝓕⁻ fhat) = fhat := ZMod.dft.apply_symm_apply fhat
  rw [triadicNonlinearSSOP_apply, alg2ConstTerm_def, alg4TriadicTerm_def, hdft, Matrix.mulVec_sub]
  abel

/-- Equivalence between solving the sparse triadic nonlinear SSOP system and
`Papers.arxiv_2411_13531.IsFixedPoint`
on `c = alg2ConstTerm ... (𝓕⁻ fhat)` and `w a = alg4TriadicTerm ... a`. -/
theorem isFixedPoint_triadicNonlinearSSOP_iff {Nω Nx Nf p1 : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (Φ : Matrix (Fin Nx) (Fin p1) ℂ)
    (E : ∀ k : ZMod Nω, Matrix (Fin (r k)) (Fin Nf) ℂ)
    (H : ∀ k : ZMod Nω, Matrix (Fin (r k)) (Fin p1) ℂ)
    (J : ZMod Nω → Matrix (Fin p1) (Fin Nf) ℂ)
    (Nk : ∀ k : ZMod Nω, Finset ((l : ZMod Nω) × Fin (r l) × Fin (r (k - l))))
    (nklmn : ∀ k l : ZMod Nω, Fin (r l) → Fin (r (k - l)) → (Fin (r k) → ℂ))
    (mklmn : ∀ k l : ZMod Nω, Fin (r l) → Fin (r (k - l)) → (Fin p1 → ℂ))
    (q₀ : Fin Nx → ℂ) (fhat : ZMod Nω → Fin Nf → ℂ) (a : ∀ k : ZMod Nω, Fin (r k) → ℂ) :
    (∀ k : ZMod Nω, a k = triadicNonlinearSSOP r W Φ J Nk nklmn mklmn q₀ fhat a k (E k) (H k)) ↔
      IsFixedPoint (alg2ConstTerm r W Φ E H J q₀ (𝓕⁻ fhat))
        (alg4TriadicTerm r Nk nklmn mklmn H) a := by
  rw [isFixedPoint_iff, funext_iff]
  refine forall_congr' fun k ↦ ?_
  rw [Pi.add_apply, triadicNonlinearSSOP_eq_alg2_add_alg4]

end SparseTriadicInteractions

/-! ### 2. Nontrivial `Fin 2` Sparse Triadic Witness and Source Discrepancy Verifications -/

section Witnesses

/-- Coupled non-symmetric `ℂ`-bilinear map
$b(x, y) = (\tfrac{1}{2} x_0 y_1,\; x_0 y_0 + \tfrac{1}{4} x_1 y_1)$ on `Fin 2 → ℂ`. -/
noncomputable def coupledQuadrBilinearFin2 :
    (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun x :=
    { toFun := fun y ↦ ![(1 / 2 : ℂ) * x 0 * y 1, x 0 * y 0 + (1 / 4 : ℂ) * x 1 * y 1]
      map_add' := fun y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c y ↦ by ext i; fin_cases i <;> simp <;> ring }
  map_add' x₁ x₂ := by ext y i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext y i; fin_cases i <;> simp <;> ring

@[simp, grind =]
theorem coupledQuadrBilinearFin2_apply (x y : Fin 2 → ℂ) :
    coupledQuadrBilinearFin2 x y =
      ![(1 / 2 : ℂ) * x 0 * y 1, x 0 * y 0 + (1 / 4 : ℂ) * x 1 * y 1] := rfl

private lemma complex_diag_one_four_posDef : (Matrix.diagonal ![(1 : ℂ), 4]).PosDef := by
  rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num

private lemma isWOrthonormal_diag_one_half :
    Matrix.IsWOrthonormal (Matrix.diagonal ![(1 : ℂ), 4]) (Matrix.diagonal ![(1 : ℂ), 1 / 2]) := by
  rw [Matrix.isWOrthonormal_iff]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num

private lemma isWOrthonormal_psi_fin_two :
    Matrix.IsWOrthonormal (Matrix.diagonal ![(1 : ℂ), 4])
      (Matrix.of ![![(3 / 5 : ℂ), -4 / 5], ![2 / 5, 3 / 10]]) := by
  rw [Matrix.isWOrthonormal_iff]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, map_div₀, map_ofNat] <;> norm_num

private lemma isUnit_resolvent_dampedCoupled_fin_two (l : ZMod 2) :
    IsUnit ((Complex.I * spodFreq 2 2 l) • 1 - SpectralPod.dampedCoupledTwoMatrix) := by
  let L : Matrix (Fin 2) (Fin 2) ℂ :=
    (Complex.I * spodFreq 2 2 l) • 1 - SpectralPod.dampedCoupledTwoMatrix
  change IsUnit L
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
  have h10 : L 1 0 = 0 := by simp [L]
  have h00 : L 0 0 = Complex.I * spodFreq 2 2 l + 1 := by simp [L, sub_neg_eq_add]
  have h11 : L 1 1 = Complex.I * spodFreq 2 2 l + 2 := by simp [L, sub_neg_eq_add]
  rw [h10, h00, h11, mul_zero, sub_zero]
  exact mul_ne_zero (fun h0 ↦ by have hre := congrArg Complex.re h0; simp at hre)
    (fun h0 ↦ by have hre := congrArg Complex.re h0; simp at hre)

private lemma isUnit_one_sub_exp_dampedCoupled_fin_two (k : ZMod 2) :
    IsUnit (1 - NormedSpace.exp ((1 : ℂ) •
      (SpectralPod.dampedCoupledTwoMatrix - (Complex.I * spodFreq 2 2 k) • 1))) := by
  set M : Matrix (Fin 2) (Fin 2) ℂ :=
    (1 : ℂ) • (SpectralPod.dampedCoupledTwoMatrix - (Complex.I * spodFreq 2 2 k) • 1)
  have hM_tri : M.IsUpperTriangular := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [M]
  have hexp10 : (NormedSpace.exp M) 1 0 = 0 :=
    (Matrix.BlockTriangular.exp hM_tri) (by decide : (0 : Fin 2) < 1)
  have hexp00 : (NormedSpace.exp M) 0 0 = Complex.exp (-1 - Complex.I * spodFreq 2 2 k) := by
    rw [Matrix.IsUpperTriangular.exp_apply_diag hM_tri 0, Complex.exp_eq_exp_ℂ]; simp [M]
  have hexp11 : (NormedSpace.exp M) 1 1 = Complex.exp (-2 - Complex.I * spodFreq 2 2 k) := by
    rw [Matrix.IsUpperTriangular.exp_apply_diag hM_tri 1, Complex.exp_eq_exp_ℂ]; simp [M]
  have hdiag_ne (c : ℝ) (hc : c < 0) :
      1 - Complex.exp ((c : ℂ) - Complex.I * spodFreq 2 2 k) ≠ 0 := by
    rw [sub_ne_zero]; intro heq; have hnorm := congrArg norm heq.symm
    rw [Complex.norm_exp, show ((c : ℂ) - Complex.I * spodFreq 2 2 k).re = c by simp,
      norm_one] at hnorm
    exact hc.ne ((Real.exp_eq_one_iff c).mp hnorm)
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply, Fin.isValue, ↓reduceIte, zero_ne_one, zero_sub,
    one_ne_zero, hexp10, hexp00, hexp11, mul_zero, sub_zero]
  exact mul_ne_zero (by simpa using hdiag_ne (-1) (by norm_num))
    (by simpa using hdiag_ne (-2) (by norm_num))

private lemma isUnit_gram_and_full_range_of_unit {Nx : ℕ} {W : Matrix (Fin Nx) (Fin Nx) ℂ}
    (hW : W.PosDef) {G : Matrix (Fin Nx) (Fin Nx) ℂ} (hG : IsUnit G) :
    IsUnit (Gᴴ * W * G) ∧ ∀ v : Fin Nx → ℂ, v ∈ LinearMap.range G.mulVecLin := by
  obtain ⟨u, hu⟩ := hG
  have hinvL : (↑u⁻¹ : Matrix (Fin Nx) (Fin Nx) ℂ) * G = 1 := by
    rw [← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hinvR : G * (↑u⁻¹ : Matrix (Fin Nx) (Fin Nx) ℂ) = 1 := by
    rw [← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hinj : Function.Injective G.mulVec := fun x y hxy ↦ by
    simpa only [Matrix.mulVec_mulVec, hinvL, Matrix.one_mulVec] using
      congrArg ((↑u⁻¹ : Matrix (Fin Nx) (Fin Nx) ℂ) *ᵥ ·) hxy
  refine ⟨Matrix.isUnit_conjTranspose_mul_mul_of_injective hW hinj,
    fun v ↦ ⟨(↑u⁻¹ : Matrix _ _ ℂ) *ᵥ v, ?_⟩⟩
  change G *ᵥ ((↑u⁻¹ : Matrix (Fin Nx) (Fin Nx) ℂ) *ᵥ v) = v
  rw [Matrix.mulVec_mulVec, hinvR, Matrix.one_mulVec]

private lemma ssopH_neg_one_k1_fin_two :
    ssopH (Matrix.diagonal ![(1 : ℂ), 4]) (-1) (Matrix.diagonal ![(1 : ℂ), 1 / 2])
        (Matrix.diagonal ![(1 : ℂ), 1 / 2]) 2 1 2 (spodFreq 2 2 1) =
      (1 - Complex.exp (-1)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 4]
  let A : Matrix (Fin 2) (Fin 2) ℂ := -1
  let Φ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 1 / 2]
  have hsp1 : spodFreq 2 2 (1 : ZMod 2) = -Real.pi := by
    rw [spodFreq_def, show (1 : ZMod 2).val = 1 by decide]; norm_num; ring
  have hgal : ssopGalerkinA W A Φ = -1 := by
    rw [ssopGalerkinA_def]
    calc Φᴴ * W * A * Φ = -(Φᴴ * W * Φ) := by simp [A]
      _ = -1 := by rw [Matrix.isWOrthonormal_iff.mp isWOrthonormal_diag_one_half]
  have hA1 : ((1 : ℝ) : ℂ) • (ssopGalerkinA W A Φ -
      (Complex.I * spodFreq 2 2 (1 : ZMod 2)) • 1) =
      Matrix.diagonal (fun _ ↦ (-1 + Complex.I * Real.pi : ℂ)) := by
    rw [hgal, hsp1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg, mul_neg]
  have hA2 : ((2 : ℝ) : ℂ) • ssopGalerkinA W A Φ = Matrix.diagonal (fun _ ↦ (-2 : ℂ)) := by
    rw [hgal]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hexp_fn (c : ℂ) : NormedSpace.exp (fun _ : Fin 2 ↦ c) = fun _ ↦ Complex.exp c := by
    ext _; rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  have hexp_pi : Complex.exp (-1 + Complex.I * Real.pi) = -Complex.exp (-1) := by
    rw [Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I, mul_neg, mul_one]
  have hne : 1 + Complex.exp (-1) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    rw [Complex.add_re, Complex.one_re, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num,
      Complex.exp_ofReal_re, Complex.zero_re] at hre
    linarith [Real.exp_pos (-1 : ℝ)]
  have h1 : ((1 : Matrix (Fin 2) (Fin 2) ℂ) -
      Matrix.diagonal (fun _ ↦ -Complex.exp (-1)))⁻¹ = ((1 + Complex.exp (-1))⁻¹) • 1 :=
    Matrix.inv_eq_right_inv (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, sub_neg_eq_add, mul_inv_cancel₀ hne])
  have halg : (1 + Complex.exp (-1))⁻¹ * (1 - Complex.exp (-2)) = 1 - Complex.exp (-1) := by
    have hexp2 : Complex.exp (-2) = Complex.exp (-1) * Complex.exp (-1) := by
      rw [← Complex.exp_add]; ring_nf
    rw [hexp2]; field_simp [hne]; ring
  have hΦ : Φᴴ * W * Φ = 1 := Matrix.isWOrthonormal_iff.mp isWOrthonormal_diag_one_half
  change ssopH W A Φ Φ 2 1 2 (spodFreq 2 2 1) = _
  rw [ssopH_def, hA1, hA2, Matrix.exp_diagonal, Matrix.exp_diagonal,
    hexp_fn (-1 + Complex.I * Real.pi), hexp_fn (-2), ssopTruncP_self, Matrix.one_mul]
  simp_rw [hexp_pi]
  rw [h1]
  calc ((1 + Complex.exp (-1))⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) *
        (1 - Matrix.diagonal fun _ ↦ Complex.exp (-2)) * Φᴴ * W * Φ)
      = (1 + Complex.exp (-1))⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) *
          (1 - Matrix.diagonal fun _ ↦ Complex.exp (-2)) * (Φᴴ * W * Φ) := by
        simp only [Matrix.mul_assoc]
    _ = (1 + Complex.exp (-1))⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) *
          (1 - Matrix.diagonal fun _ ↦ Complex.exp (-2)) := by rw [hΦ, Matrix.mul_one]
    _ = (1 - Complex.exp (-1)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, halg]

/-- **Nontrivial joint `Fin 2` sparse triadic witness**: on
$W = \mathrm{diag}(1, 4)$, non-diagonal $A = \mathrm{dampedCoupledTwoMatrix}$, non-diagonal
$W$-orthonormal SPOD basis $\Psi_{\mathrm{full}}$, full-rank snapshots $\hat{Q}_k$, and the
non-symmetric bilinear form `Papers.arxiv_2411_13531.coupledQuadrBilinearFin2`:
(1) `Papers.arxiv_2411_13531.triadicNonlinearSSOP` recovers `spodEncoder` of an exact quadratic
ODE trajectory and
satisfies `Papers.arxiv_2411_13531.IsFixedPoint` with `Papers.arxiv_2411_13531.alg2ConstTerm` +
`Papers.arxiv_2411_13531.alg4TriadicTerm`;
(2) `Papers.arxiv_2411_13531.triadicInclusionSet` exhibits strict nontrivial filtering;
(3) an explicit product `PMF` probability space on `Bool × Bool` satisfies
`Papers.arxiv_2411_13531.triadic_proxy_eq_expectation_of_indepFun` with non-zero independent
random amplitudes. -/
theorem sparseTriadic_witness_fin_two :
    let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 4]
    let A : Matrix (Fin 2) (Fin 2) ℂ := SpectralPod.dampedCoupledTwoMatrix
    let Φ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 1 / 2]
    let Ψfull : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(3 / 5 : ℂ), -4 / 5], ![2 / 5, 3 / 10]]
    let Ψ : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ Ψfull
    let Qhat : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ Matrix.of ![![(1 : ℂ), 1], ![0, 1]]
    let G : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ := resolventResidualData A (spodFreq 2 2) Qhat
    let q₀ : Fin 2 → ℂ := ![1, 2]
    let q : ℝ → Fin 2 → ℂ := fun _ ↦ q₀
    let qGrid : ZMod 2 → Fin 2 → ℂ := fun j ↦ q (timeGrid 1 j)
    let aExact := spodEncoder (fun _ ↦ 2) W Ψ qGrid
    let fhat : ZMod 2 → Fin 2 → ℂ := fun l ↦ if l = 0 then ![-4, 4] else 0
    let f : ℝ → Fin 2 → ℂ := fun t ↦
      (2 : ℂ)⁻¹ • ∑ l : ZMod 2, Complex.exp (Complex.I * spodFreq 2 2 l * t) • fhat l
    let E : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ ssopE W (Ψ k) (Qhat k) (G k) 1
    let H : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ ssopH W A Ψfull Φ 2 1 2 (spodFreq 2 2 k)
    let J : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ := fun l ↦ ssopJ W Φ (Qhat l) (G l) 1
    let bf : (Fin 2 → ℂ) → (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun x y ↦ coupledQuadrBilinearFin2 x y
    let nklmn := fun i l m n ↦
      triadicVecN (fun _ ↦ 2) W i l (Ψ i) (Qhat i) (G i) bf (Ψ l) (Ψ (i - l)) m n
    let mklmn := fun i l m n ↦
      triadicVecM (fun _ ↦ 2) W Φ i l (Qhat i) (G i) bf (Ψ l) (Ψ (i - l)) m n
    let NkAll : ∀ _ : ZMod 2, Finset ((_ : ZMod 2) × Fin 2 × Fin 2) := fun _ ↦ Finset.univ
    IsNonlinearODESol A 1 (fun v ↦ coupledQuadrBilinearFin2 v v) q₀ f q ∧
      coupledQuadrBilinearFin2 ![1, 0] ![0, 1] ≠ coupledQuadrBilinearFin2 ![0, 1] ![1, 0] ∧
      (∀ k : ZMod 2, triadicNonlinearSSOP (fun _ ↦ 2) W Φ J NkAll nklmn mklmn
        q₀ fhat aExact k (E k) (H k) = aExact k) ∧
      IsFixedPoint (alg2ConstTerm (fun _ ↦ 2) W Φ E H J q₀ (𝓕⁻ fhat))
        (alg4TriadicTerm (fun _ ↦ 2) NkAll nklmn mklmn H) aExact ∧
      (let lam : ∀ _ : ZMod 2, Fin 2 → ℝ := fun l m ↦ if l = 0 ∧ m = 0 then 2 else 0
       let nTest : ZMod 2 → ZMod 2 → Fin 2 → Fin 2 → (Fin 2 → ℂ) :=
         fun k l m n ↦ if k = 0 ∧ l = 0 ∧ m = 0 ∧ n = 0 then ![2, 0] else 0
       triadicInclusionSet (fun _ ↦ 2) nTest lam 1 0 ≠ ∅ ∧
         triadicInclusionSet (fun _ ↦ 2) nTest lam 1 0 ≠ Finset.univ) ∧
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ ∧
        ∃ a₁ a₂ : Ω → ℂ, a₁ ⟂ᵢ[μ] a₂ ∧
          AEStronglyMeasurable a₁ μ ∧ AEStronglyMeasurable a₂ μ ∧
          0 < (∫ ω, ‖a₁ ω‖ ^ 2 ∂μ) ∧ 0 < (∫ ω, ‖a₂ ω‖ ^ 2 ∂μ) ∧
          ∫ ω, Matrix.wNormSq (1 : Matrix (Fin 2) (Fin 2) ℂ)
              ((a₁ ω * a₂ ω) • (![(1 : ℂ), 2])) ∂μ =
            Matrix.wNormSq (1 : Matrix (Fin 2) (Fin 2) ℂ) ![(1 : ℂ), 2] *
              (∫ ω, ‖a₁ ω‖ ^ 2 ∂μ) * (∫ ω, ‖a₂ ω‖ ^ 2 ∂μ)) := by
  extract_lets W A Φ Ψfull Ψ Qhat G q₀ q qGrid aExact fhat f E H J bf nklmn mklmn NkAll
  have hG_unit (l : ZMod 2) : IsUnit (G l) := by
    rw [show G l = ((Complex.I * spodFreq 2 2 l) • 1 - A) * Qhat l from
      resolventResidualData_def A (spodFreq 2 2) Qhat l]
    refine (isUnit_resolvent_dampedCoupled_fin_two l).mul ?_
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]; simp [Qhat]
  have hG_gram (l : ZMod 2) : IsUnit ((G l)ᴴ * W * G l) :=
    (isUnit_gram_and_full_range_of_unit complex_diag_one_four_posDef (hG_unit l)).1
  have hG_range (l : ZMod 2) (v : Fin 2 → ℂ) : v ∈ LinearMap.range (G l).mulVecLin :=
    (isUnit_gram_and_full_range_of_unit complex_diag_one_four_posDef (hG_unit l)).2 v
  have hf_const (t : ℝ) : f t = ![-2, 2] := by
    dsimp only [f]
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_insert (by decide),
      Finset.sum_singleton]
    ext i; fin_cases i <;> simp [fhat, show (1 : ZMod 2) ≠ 0 by decide] <;> norm_num
  have hq : IsNonlinearODESol A 1 (fun v ↦ coupledQuadrBilinearFin2 v v) q₀ f q := by
    refine ⟨rfl, fun t ↦ ?_⟩
    have hzero : A *ᵥ q t + (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ f t +
        coupledQuadrBilinearFin2 (q t) (q t) = 0 := by
      rw [hf_const t]
      have hA : A *ᵥ q t = ![1, -4] := by
        ext i; fin_cases i <;>
          simp [A, SpectralPod.dampedCoupledTwoMatrix_apply, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two, q, q₀] <;> norm_num
      rw [hA]; ext i; fin_cases i <;> simp [q, q₀] <;> norm_num
    rw [hzero]; exact hasDerivAt_const t _
  have hnsym :
      coupledQuadrBilinearFin2 ![1, 0] ![0, 1] ≠ coupledQuadrBilinearFin2 ![0, 1] ![1, 0] :=
    fun h ↦ by have h0 := congr_fun h 0; simp at h0
  have hΨ_proj : Ψfull * (Ψfullᴴ * W) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.wOrthProj_def]
    exact isWOrthonormal_psi_fin_two.wOrthProj_eq_one_of_card_eq rfl
  have hExactQ (j : ZMod 2) : spodDecoder (fun _ ↦ 2) Ψ 1 2 aExact j = qGrid j := by
    rw [spodDecoder_eq_invDFT (fun _ ↦ 2) Ψ one_pos (by norm_num) aExact j]
    have hfn : (fun l : ZMod 2 ↦ Ψ l *ᵥ aExact l) = 𝓕 qGrid := by
      funext l
      rw [show aExact l = (Ψfull)ᴴ *ᵥ (W *ᵥ (𝓕 qGrid l)) from rfl, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mul_assoc, show Ψ l = Ψfull from rfl, hΨ_proj,
        Matrix.one_mulVec]
    rw [hfn, ZMod.dft.symm_apply_apply]
  have hn (t : ℝ) : coupledQuadrBilinearFin2 (q t) (q t) = (2 : ℂ)⁻¹ • ∑ l : ZMod 2,
      Complex.exp (Complex.I * spodFreq 2 2 l * t) • (if l = 0 then ![2, 4] else 0) := by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_insert (by decide),
      Finset.sum_singleton]
    ext i; fin_cases i <;>
      simp [q, q₀, show (1 : ZMod 2) ≠ 0 by decide]; norm_num
  have hTriExact (k : ZMod 2) : triadicNonlinearSSOP (fun _ ↦ 2) W Φ J NkAll nklmn mklmn
      q₀ fhat aExact k (E k) (H k) = aExact k :=
    triadicNonlinearSSOP_eq_exact_of_subspace_trunc (fun _ ↦ 2) W A 1 coupledQuadrBilinearFin2
      Φ isWOrthonormal_diag_one_half Ψ Ψfull isWOrthonormal_psi_fin_two Qhat NkAll (fun _ ↦ rfl)
      1 2 one_pos (by norm_num) q₀ fhat f (fun _ ↦ rfl) q hq
      (fun l ↦ if l = 0 then ![2, 4] else 0) hn isUnit_resolvent_dampedCoupled_fin_two
      isUnit_one_sub_exp_dampedCoupled_fin_two hG_gram (fun l j ↦ hG_range l _)
      (fun i _ _ _ ↦ hG_range i _) hExactQ k le_rfl (fun _ _ ↦ rfl)
  have hFilt :
      (let lam : ∀ _ : ZMod 2, Fin 2 → ℝ := fun l m ↦ if l = 0 ∧ m = 0 then 2 else 0
       let nTest : ∀ k l : ZMod 2, Fin 2 → Fin 2 → (Fin 2 → ℂ) :=
         fun k l m n ↦ if k = 0 ∧ l = 0 ∧ m = 0 ∧ n = 0 then ![2, 0] else 0
       triadicInclusionSet (fun _ ↦ 2) nTest lam 1 0 ≠ ∅ ∧
         triadicInclusionSet (fun _ ↦ 2) nTest lam 1 0 ≠ Finset.univ) := by
    dsimp only
    constructor
    · intro hem
      have hmem : (⟨0, 0, 0⟩ : (l : ZMod 2) × Fin 2 × Fin 2) ∈
          triadicInclusionSet (fun _ ↦ 2)
            (fun k l m n ↦ if k = 0 ∧ l = 0 ∧ m = 0 ∧ n = 0 then ![2, 0] else 0)
            (fun l m ↦ if l = 0 ∧ m = 0 then 2 else 0) 1 0 := by
        rw [mem_triadicInclusionSet_iff]
        have hwn : Matrix.wNormSq (1 : Matrix (Fin 2) (Fin 2) ℂ) ![2, 0] = 4 := by
          rw [Matrix.wNormSq_one, Fin.sum_univ_two]; norm_num
        simp [hwn]; norm_num
      rw [hem] at hmem; exact Finset.notMem_empty _ hmem
    · intro huniv
      have hmem : (⟨1, 0, 0⟩ : (l : ZMod 2) × Fin 2 × Fin 2) ∈
          triadicInclusionSet (fun _ ↦ 2)
            (fun k l m n ↦ if k = 0 ∧ l = 0 ∧ m = 0 ∧ n = 0 then ![2, 0] else 0)
            (fun l m ↦ if l = 0 ∧ m = 0 then 2 else 0) 1 0 := by
        rw [huniv]; exact Finset.mem_univ _
      rw [mem_triadicInclusionSet_iff] at hmem
      simp [show (1 : ZMod 2) ≠ 0 by decide] at hmem
      norm_num at hmem
  have hProb : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ ∧
      ∃ a₁ a₂ : Ω → ℂ, a₁ ⟂ᵢ[μ] a₂ ∧
        AEStronglyMeasurable a₁ μ ∧ AEStronglyMeasurable a₂ μ ∧
        0 < (∫ ω, ‖a₁ ω‖ ^ 2 ∂μ) ∧ 0 < (∫ ω, ‖a₂ ω‖ ^ 2 ∂μ) ∧
        ∫ ω, Matrix.wNormSq (1 : Matrix (Fin 2) (Fin 2) ℂ)
            ((a₁ ω * a₂ ω) • (![(1 : ℂ), 2])) ∂μ =
          Matrix.wNormSq (1 : Matrix (Fin 2) (Fin 2) ℂ) ![(1 : ℂ), 2] *
            (∫ ω, ‖a₁ ω‖ ^ 2 ∂μ) * (∫ ω, ‖a₂ ω‖ ^ 2 ∂μ) := by
    let w₁ : Bool → ENNReal := fun b ↦ if b then 2 / 3 else 1 / 3
    let hw₁ : ∑ b : Bool, w₁ b = 1 := by
      rw [Fintype.sum_bool]; simp only [w₁, ↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.add_div, show (2 : ENNReal) + 1 = 3 by norm_num]
      exact ENNReal.div_self (a := 3) (by norm_num) (by norm_num)
    let w₂ : Bool → ENNReal := fun b ↦ if b then 3 / 4 else 1 / 4
    let hw₂ : ∑ b : Bool, w₂ b = 1 := by
      rw [Fintype.sum_bool]; simp only [w₂, ↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.add_div, show (3 : ENNReal) + 1 = 4 by norm_num]
      exact ENNReal.div_self (a := 4) (by norm_num) (by norm_num)
    let p₁ : PMF Bool := PMF.ofFintype w₁ hw₁
    let p₂ : PMF Bool := PMF.ofFintype w₂ hw₂
    let μ : Measure (Bool × Bool) := p₁.toMeasure.prod p₂.toMeasure
    let f₁ : Bool → ℂ := fun b ↦ if b then 2 else -1
    let f₂ : Bool → ℂ := fun b ↦ if b then 3 else 1
    let a₁ : Bool × Bool → ℂ := fun ω ↦ f₁ ω.1
    let a₂ : Bool × Bool → ℂ := fun ω ↦ f₂ ω.2
    have hind : a₁ ⟂ᵢ[μ] a₂ :=
      ProbabilityTheory.indepFun_prod (measurable_of_finite f₁) (measurable_of_finite f₂)
    have ha₁m : AEStronglyMeasurable a₁ μ := (measurable_of_finite a₁).aestronglyMeasurable
    have ha₂m : AEStronglyMeasurable a₂ μ := (measurable_of_finite a₂).aestronglyMeasurable
    have hpos₁ : 0 < ∫ ω, ‖a₁ ω‖ ^ 2 ∂μ := by
      have hmar : ∫ ω, ‖a₁ ω‖ ^ 2 ∂μ = ∫ b₁, ‖f₁ b₁‖ ^ 2 ∂p₁.toMeasure := by
        have hmap : μ.map Prod.fst = p₁.toMeasure := by
          rw [show μ = p₁.toMeasure.prod p₂.toMeasure from rfl, Measure.map_fst_prod,
            measure_univ, one_smul]
        symm
        rw [← hmap, integral_map measurable_fst.aemeasurable
          (measurable_of_finite _).aestronglyMeasurable]
      rw [hmar, PMF.integral_eq_sum, Fintype.sum_bool]
      have hp1T : (p₁ true).toReal = 2 / 3 := by simp [p₁, w₁]
      have hp1F : (p₁ false).toReal = 1 / 3 := by simp [p₁, w₁]
      simp only [smul_eq_mul, hp1T, hp1F, f₁, ↓reduceIte, Bool.false_eq_true]; norm_num
    have hpos₂ : 0 < ∫ ω, ‖a₂ ω‖ ^ 2 ∂μ := by
      have hmar : ∫ ω, ‖a₂ ω‖ ^ 2 ∂μ = ∫ b₂, ‖f₂ b₂‖ ^ 2 ∂p₂.toMeasure := by
        have hmap : μ.map Prod.snd = p₂.toMeasure := by
          rw [show μ = p₁.toMeasure.prod p₂.toMeasure from rfl, Measure.map_snd_prod,
            measure_univ, one_smul]
        symm
        rw [← hmap, integral_map measurable_snd.aemeasurable
          (measurable_of_finite _).aestronglyMeasurable]
      rw [hmar, PMF.integral_eq_sum, Fintype.sum_bool]
      have hp2T : (p₂ true).toReal = 3 / 4 := by simp [p₂, w₂]
      have hp2F : (p₂ false).toReal = 1 / 4 := by simp [p₂, w₂]
      simp only [smul_eq_mul, hp2T, hp2F, f₂, ↓reduceIte, Bool.false_eq_true]; norm_num
    refine ⟨Bool × Bool, inferInstance, μ, inferInstance, a₁, a₂, hind, ha₁m, ha₂m, hpos₁, hpos₂,
      triadic_proxy_eq_expectation_of_indepFun μ ![1, 2] hind ha₁m ha₂m rfl rfl⟩
  exact ⟨hq, hnsym, hTriExact,
    (isFixedPoint_triadicNonlinearSSOP_iff (fun _ ↦ 2) W Φ E H J NkAll nklmn mklmn q₀ fhat
      aExact).mp fun k ↦ (hTriExact k).symm,
    hFilt, hProb⟩

/-- **Discrepancy witness for triadic bilinear DFT scaling**:
on $N_\omega = 2, \Delta t = 1, T = 2$, $\Psi_k = I_2$, $a_0 = [1, 1], a_1 = 0$, and
$b = \mathrm{coupledQuadrBilinearFin2}$, using prefactor $1$ instead of $N_\omega^{-1}$ in the
triadic convolution sum gives `![1 / 2, 5 / 4]` whereas the exact
`Papers.arxiv_2411_13531.nlFreqFromSpod` is `![1 / 4, 5 / 8]`. -/
theorem triadic_bilinear_scaling_line523_discrepancy :
    let Ψ : ∀ _ : ZMod 2, Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let a : ∀ _ : ZMod 2, Fin 2 → ℂ := fun l ↦ if l = 0 then ![1, 1] else 0
    let b : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) := coupledQuadrBilinearFin2
    let rhs_line523 : Fin 2 → ℂ := ∑ l : ZMod 2, ∑ m : Fin 2, ∑ n : Fin 2,
      (a l m * a (0 - l) n) • b ((Ψ l).col m) ((Ψ (0 - l)).col n)
    rhs_line523 ≠ nlFreqFromSpod (fun _ ↦ 2) Ψ 1 2 (fun v ↦ b v v) a 0 := by
  extract_lets Ψ a b rhs_line523
  have hsum : ∑ l : ZMod 2, ∑ m : Fin 2, ∑ n : Fin 2,
      (a l m * a (0 - l) n) • b ((Ψ l).col m) ((Ψ (0 - l)).col n) = ![(1 / 2 : ℂ), 5 / 4] := by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_insert (by decide),
      Finset.sum_singleton]
    have hl1 : ∑ m : Fin 2, ∑ n : Fin 2,
        (a 1 m * a (0 - 1) n) • b ((Ψ 1).col m) ((Ψ (0 - 1)).col n) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun n _ ↦ ?_
      simp [a, show (1 : ZMod 2) ≠ 0 by decide]
    rw [hl1, add_zero, sub_zero]
    simp only [Fin.sum_univ_two, a, ↓reduceIte, Ψ, b]
    ext i; fin_cases i <;> simp [Matrix.col_apply]; norm_num
  have hex : nlFreqFromSpod (fun _ ↦ 2) Ψ 1 2 (fun v ↦ b v v) a 0 = ![(1 / 4 : ℂ), 5 / 8] := by
    rw [nlFreqFromSpod_bilinear_exact (fun _ ↦ 2) Ψ one_pos (by norm_num) b a 0, hsum]
    ext i; fin_cases i <;> simp <;> norm_num
  dsimp only [rhs_line523]
  rw [hsum, hex]
  intro h; have h0 := congr_fun h 0; simp at h0

/-- **Discrepancy witness for sparse triadic nonlinear SSOP**: on $W = \mathrm{diag}(1, 4)$,
$A = -I_2$, $N_\omega = 2$, $\Delta t = 1, T = 2$, $\Phi = \Psi_k = \mathrm{diag}(1, 1/2)$,
$q_0 = 0$, $\hat{f} = 0$, $a_0 = [1, 0], a_1 = 0$, $b = \mathrm{coupledQuadrBilinearFin2}$, and all
triadic pairs retained, the unsummed transient formula, the summed transient formula without
$N_\omega^{-2}$ and minus sign, and the unscaled online quadratic term at $k = 1$ all differ
strictly from `Papers.arxiv_2411_13531.triadicNonlinearSSOP` and
`Papers.arxiv_2411_13531.alg4TriadicTerm`. -/
theorem triadicNonlinearSSOP_line547_discrepancy :
    let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 4]
    let A : Matrix (Fin 2) (Fin 2) ℂ := -1
    let Φ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 1 / 2]
    let Ψ : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ Φ
    let Qhat : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let G : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ := resolventResidualData A (spodFreq 2 2) Qhat
    let E : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ ssopE W (Ψ k) (Qhat k) (G k) 1
    let H : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ ssopH W A Φ Φ 2 1 2 (spodFreq 2 2 k)
    let J : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ := fun l ↦ ssopJ W Φ (Qhat l) (G l) 1
    let bf : (Fin 2 → ℂ) → (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun x y ↦ coupledQuadrBilinearFin2 x y
    let nklmn := fun i l m n ↦
      triadicVecN (fun _ ↦ 2) W i l (Ψ i) (Qhat i) (G i) bf (Ψ l) (Ψ (i - l)) m n
    let mklmn := fun i l m n ↦
      triadicVecM (fun _ ↦ 2) W Φ i l (Qhat i) (G i) bf (Ψ l) (Ψ (i - l)) m n
    let Nk : ∀ _ : ZMod 2, Finset ((_ : ZMod 2) × Fin 2 × Fin 2) := fun _ ↦ Finset.univ
    let q₀ : Fin 2 → ℂ := 0
    let fhat : ZMod 2 → Fin 2 → ℂ := 0
    let a : ZMod 2 → Fin 2 → ℂ := fun l ↦ if l = 0 then ![1, 0] else 0
    let rhs_line547_unsummed : Fin 2 → ℂ :=
      E 1 *ᵥ fhat 1 + ∑ t ∈ Nk 1, (a t.1 t.2.1 * a (1 - t.1) t.2.2) • nklmn 1 t.1 t.2.1 t.2.2 +
        H 1 *ᵥ (Φᴴ *ᵥ q₀ - ∑ l : ZMod 2, J l *ᵥ fhat l +
          ∑ t ∈ Nk 1, (a 1 t.2.1 * a (1 - 1) t.2.2) • mklmn 1 t.1 t.2.1 t.2.2)
    let rhs_line547_summed : Fin 2 → ℂ :=
      E 1 *ᵥ fhat 1 + ∑ t ∈ Nk 1, (a t.1 t.2.1 * a (1 - t.1) t.2.2) • nklmn 1 t.1 t.2.1 t.2.2 +
        H 1 *ᵥ (Φᴴ *ᵥ q₀ - ∑ l : ZMod 2, J l *ᵥ fhat l +
          ∑ l : ZMod 2, ∑ t ∈ Nk l, (a t.1 t.2.1 * a (l - t.1) t.2.2) • mklmn l t.1 t.2.1 t.2.2)
    let w_alg4_unscaled : Fin 2 → ℂ :=
      ∑ t ∈ Nk 1, (a t.1 t.2.1 * a (1 - t.1) t.2.2) • nklmn 1 t.1 t.2.1 t.2.2 -
        H 1 *ᵥ ∑ l : ZMod 2, ∑ t ∈ Nk l,
          (a t.1 t.2.1 * a (l - t.1) t.2.2) • mklmn l t.1 t.2.1 t.2.2
    rhs_line547_unsummed ≠
        triadicNonlinearSSOP (fun _ ↦ 2) W Φ J Nk nklmn mklmn q₀ fhat a 1 (E 1) (H 1) ∧
      rhs_line547_summed ≠
        triadicNonlinearSSOP (fun _ ↦ 2) W Φ J Nk nklmn mklmn q₀ fhat a 1 (E 1) (H 1) ∧
      w_alg4_unscaled ≠ alg4TriadicTerm (fun _ ↦ 2) Nk nklmn mklmn H a 1 := by
  extract_lets W A Φ Ψ Qhat G E H J bf nklmn mklmn Nk q₀ fhat a
    rhs_unsummed rhs_summed w_alg4_unscaled
  have hG0 : G 0 = 1 := by simp [G, resolventResidualData_def, A, Qhat]
  have hm0 : mklmn 0 0 0 0 = ![0, 2] := by
    have hPinv : Matrix.wPinv W (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      rw [Matrix.wPinv_def]
      simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      exact Matrix.nonsing_inv_mul W (by simp [W, Matrix.det_diagonal])
    rw [show mklmn 0 0 0 0 =
        triadicVecM (fun _ ↦ 2) W Φ 0 0 (Qhat 0) (G 0) bf (Ψ 0) (Ψ 0) 0 0 by rfl,
      triadicVecM_def, hG0, show Qhat 0 = 1 from rfl, hPinv, Matrix.mul_one, Matrix.mul_one]
    ext i; fin_cases i <;>
      simp [bf, Ψ, Φ, W, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hsum1 : ∑ t ∈ Nk 1, (a t.1 t.2.1 * a (1 - t.1) t.2.2) • nklmn 1 t.1 t.2.1 t.2.2 = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rcases t with ⟨l, m, n⟩
    by_cases hl : l = 0
    · subst hl; simp [a]
    · simp [a, hl]
  have hsum_unsum :
      ∑ t ∈ Nk 1, (a 1 t.2.1 * a (1 - 1) t.2.2) • mklmn 1 t.1 t.2.1 t.2.2 = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    simp [a, show (1 : ZMod 2) ≠ 0 by decide]
  have hsum0 :
      ∑ t ∈ Nk 0, (a t.1 t.2.1 * a (0 - t.1) t.2.2) • mklmn 0 t.1 t.2.1 t.2.2 = ![0, 2] := by
    have huniq : ∀ t ∈ Nk 0, t ≠ (⟨0, 0, 0⟩ : (_ : ZMod 2) × Fin 2 × Fin 2) →
        (a t.1 t.2.1 * a (0 - t.1) t.2.2) • mklmn 0 t.1 t.2.1 t.2.2 = 0 := by
      rintro ⟨l, m, n⟩ _ hne
      by_cases hl : l = 0
      · subst hl
        by_cases hm : m = 0
        · subst hm
          by_cases hn : n = 0
          · subst hn; exact absurd rfl hne
          · have hn1 : n = 1 := by omega
            subst hn1; simp [a]
        · have hm1 : m = 1 := by omega
          subst hm1; simp [a]
      · simp [a, hl]
    rw [Finset.sum_eq_single ⟨0, 0, 0⟩ huniq (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [a, hm0]
  have hsumAll : ∑ l : ZMod 2, ∑ t ∈ Nk l,
      (a t.1 t.2.1 * a (l - t.1) t.2.2) • mklmn l t.1 t.2.1 t.2.2 = ![0, 2] := by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_insert (by decide),
      Finset.sum_singleton, hsum0]
    have h1zero : ∑ t ∈ Nk 1, (a t.1 t.2.1 * a (1 - t.1) t.2.2) • mklmn 1 t.1 t.2.1 t.2.2 = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rcases t with ⟨l, m, n⟩
      by_cases hl : l = 0
      · subst hl; simp [a]
      · simp [a, hl]
    rw [h1zero, add_zero]
  have h_exact : triadicNonlinearSSOP (fun _ ↦ 2) W Φ J Nk nklmn mklmn q₀ fhat a 1 (E 1) (H 1) =
      alg4TriadicTerm (fun _ ↦ 2) Nk nklmn mklmn H a 1 := by
    rw [triadicNonlinearSSOP_apply, alg4TriadicTerm_def]
    simp only [fhat, q₀, Pi.zero_apply, Matrix.mulVec_zero, Finset.sum_const_zero, smul_zero,
      sub_zero, zero_sub, zero_add]
    rw [Matrix.mulVec_neg, sub_eq_add_neg]
  have h_alg4 : alg4TriadicTerm (fun _ ↦ 2) Nk nklmn mklmn H a 1 =
      -(4 : ℂ)⁻¹ • (H 1 *ᵥ ![0, 2]) := by
    rw [alg4TriadicTerm_def, hsum1, hsumAll, smul_zero, zero_sub]
    have h4 : (((2 : ℕ) : ℂ)⁻¹ * ((2 : ℕ) : ℂ)⁻¹) = (4 : ℂ)⁻¹ := by norm_num
    rw [h4, Matrix.mulVec_smul, neg_smul]
  have h_unsum : rhs_unsummed = 0 := by
    dsimp only [rhs_unsummed]; rw [hsum1, hsum_unsum]; simp [fhat, q₀]
  have h_summed : rhs_summed = H 1 *ᵥ ![0, 2] := by
    dsimp only [rhs_summed]; rw [hsum1, hsumAll]; simp [fhat, q₀]
  have h_unsc : w_alg4_unscaled = -(H 1 *ᵥ ![0, 2]) := by
    dsimp only [w_alg4_unscaled]; rw [hsum1, hsumAll, zero_sub]
  have hH1 : H 1 = (1 - Complex.exp (-1)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    ssopH_neg_one_k1_fin_two
  have hexp_pos : 0 < 1 - Real.exp (-1) := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have hexp_re : (Complex.exp (-1)).re = Real.exp (-1) := by
    rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, Complex.exp_ofReal_re]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h_unsum, h_exact, h_alg4, hH1] at h
    have h1 := congr_fun h 1
    simp only [Pi.zero_apply, Pi.smul_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul] at h1
    rw [show -(4 : ℂ)⁻¹ = (((-(1 / 4 : ℝ)) : ℝ) : ℂ) by norm_num,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.zero_re, Complex.mul_re, Complex.sub_re, Complex.one_re,
      Complex.ofReal_re, Complex.ofReal_im, hexp_re, mul_zero, sub_zero] at hre
    linarith
  · rw [h_summed, h_exact, h_alg4, hH1] at h
    have h1 := congr_fun h 1
    simp only [Pi.smul_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul] at h1
    rw [show -(4 : ℂ)⁻¹ = (((-(1 / 4 : ℝ)) : ℝ) : ℂ) by norm_num,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
      Complex.ofReal_im, hexp_re, mul_zero, sub_zero] at hre
    linarith
  · rw [h_unsc, h_alg4, hH1] at h
    have h1 := congr_fun h 1
    simp only [Pi.neg_apply, Pi.smul_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul] at h1
    rw [show -(4 : ℂ)⁻¹ = (((-(1 / 4 : ℝ)) : ℝ) : ℂ) by norm_num,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.neg_re, Complex.mul_re, Complex.sub_re, Complex.one_re,
      Complex.ofReal_re, Complex.ofReal_im, hexp_re, mul_zero, sub_zero] at hre
    linarith

end Witnesses

end Papers.arxiv_2411_13531
