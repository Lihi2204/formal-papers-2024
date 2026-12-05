module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergiy Shklyar,
"First-order planar autoregressive model", arXiv:2402.01563 (v1),
https://arxiv.org/abs/2402.01563v1 (DOI: 10.15559/24-VMSTA263; Modern Stochastics:
Theory and Applications 12(1), 83-121, 2025). Original paper copyright (c) 2024
the author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/
public import Papers.arxiv_2402_01563.TjostheimField

import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Papers.arxiv_2402_01563.AppendixProbability

/-!
# Counterexample to Tjøstheim's Sufficient Condition for Pure Nondeterminism

This module formalizes the second half of Section 6.2 ("Counterexample to Tjøstheim") of Sergiy
Shklyar, *First-order planar autoregressive model* (`arXiv:2402.01563v1`), proving under standard
Lean axioms that for every $0 < |\theta| < 1$ the wide-sense stationary Gaussian planar random
field $X = \text{`tjostheimField`}\,\theta\,\epsilon$ fails Tjøstheim pure nondeterminism
(`¬ IsPlanarPurelyNondeterministic X P`), despite possessing a continuous strictly positive
spectral density on $\mathbb{R}^2$.

## Main declarations

- `tjostheimDualNoise`, `tjostheimDualNoise_eq_tsum_ae`,
  `tjostheimDualNoise_unweighted_erratum_counterexample`: dual innovation field
  $\tilde\epsilon_{i, j} = X_{i, j-1} - \theta X_{i-1, j}$, its exact moving-average expansion in
  terms of $\epsilon$, and counterexample showing that omitting $\theta^k$ breaks square
  summability, $L^2$ convergence, and cross-covariances.
- `isPlanarWhiteNoise_tjostheimDualNoise`, `isGaussianProcess_tjostheimDualNoise`,
  `iIndepFun_tjostheimDualNoise`, `map_tjostheimDualNoise_eq_gaussianReal`,
  `hasSum_toLp_tjostheimField_dualNoise`, `tjostheimField_eq_tsum_tjostheimDualNoise_ae`:
  unit-variance planar white-noise and i.i.d. $\mathcal{N}(0, 1)$ properties of $\tilde\epsilon$,
  together with the reverse moving-average representation
  $X_{i, j} = \sum_{k=0}^\infty \theta^k \tilde\epsilon_{i - k, j + k + 1}$.
- `orthonormal_toLp_whiteNoise`, `planarFieldSpan_tjostheimField_fst_le`,
  `planarFieldSpan_tjostheimField_snd_le`,
  `IsPlanarWhiteNoise.planarFieldSpan_fst_le_inf_lt_orth`,
  `IsPlanarWhiteNoise.planarFieldSpan_snd_le_inf_lt_orth`,
  `planarFieldSpan_tjostheimField_axial_innovation_eq`: half-plane closed-span identities and
  reduction of the 4-way axial innovation intersection to
  $\overline{\mathrm{span}}_s \tilde\epsilon_{i, s} \cap
  \overline{\mathrm{span}}_r \epsilon_{r, j}$.
- `inner_toLp_tjostheimDualNoise_whiteNoise`,
  `abs_inner_toLp_tjostheimDualNoise_whiteNoise_lt_one`,
  `planarFieldSpan_tjostheimDualNoise_inf_whiteNoise_eq_bot`,
  `planarFieldSpan_tjostheimField_axial_innovation_eq_bot`,
  `not_isPlanarPurelyNondeterministic_tjostheimField`,
  `exists_gaussian_tjostheim_counterexample`: cross-covariance evaluation, triviality (`= ⊥`) of
  all axial innovation intersections, failure of pure nondeterminism, and the complete Gaussian
  counterexample.

## Source correspondence

- Section 6.2 (`L2186–2261`, `arXiv:2402.01563v1`):
  - `L2186–2202`: `tjostheimDualNoise`, `isPlanarWhiteNoise_tjostheimDualNoise`,
    `isGaussianProcess_tjostheimDualNoise`, `iIndepFun_tjostheimDualNoise`,
    `map_tjostheimDualNoise_eq_gaussianReal`, `hasSum_toLp_tjostheimField_dualNoise`,
    `tjostheimField_eq_tsum_tjostheimDualNoise_ae`, `tjostheimDualNoise_eq_tsum_ae`.
  - `L2203–2216`: `planarFieldSpan_tjostheimField_fst_le`,
    `planarFieldSpan_tjostheimField_snd_le`,
    `IsPlanarWhiteNoise.planarFieldSpan_fst_le_inf_lt_orth`,
    `IsPlanarWhiteNoise.planarFieldSpan_snd_le_inf_lt_orth`,
    `planarFieldSpan_tjostheimField_axial_innovation_eq`.
  - `L2217–2261`, `\label{eq:2eqs-2}`: `inner_toLp_tjostheimDualNoise_whiteNoise`,
    `covariance_tjostheimDualNoise_whiteNoise`,
    `inner_toLp_tjostheimDualNoise_whiteNoise_eq_zero_of_ne`,
    `abs_inner_toLp_tjostheimDualNoise_whiteNoise_lt_one`,
    `planarFieldSpan_tjostheimDualNoise_inf_whiteNoise_eq_bot`,
    `planarFieldSpan_tjostheimField_axial_innovation_eq_bot`,
    `not_isPlanarPurelyNondeterministic_tjostheimField`,
    `exists_gaussian_tjostheim_counterexample`.

## Formalization Notes

- In the unnumbered display `L2200–2201` of `arXiv:2402.01563v1`, the geometric weight $\theta^k$
  inside $\tilde\epsilon_{i, j} = -\theta \epsilon_{i, j} +
  (1 - \theta^2) \sum_{k=0}^\infty \theta^k \epsilon_{i+k+1, j-k-1}$ is omitted typographically
  (while immediately used in `L2228` to obtain
  $\mathbb{E}\tilde\epsilon_{i, s}\epsilon_{r, j} = \theta^{r-i-1}(1 - \theta^2)$).
  `tjostheimDualNoise_eq_tsum_ae` proves the repaired expansion with $\theta^k$, and
  `tjostheimDualNoise_unweighted_erratum_counterexample` verifies on a Gaussian planar white noise
  space that the literal unweighted expression fails square-summability, $L^2$ convergence, and the
  `k = 1` cross-covariance for every $|\theta| < 1$ (in particular every $0 < |\theta| < 1$).
-/

public section

namespace Papers.arxiv_2402_01563

open Filter MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ENNReal NNReal ProbabilityTheory Real RealInnerProductSpace Topology

/-! ### Orthonormal closed-span helpers in Hilbert spaces -/

section OrthonormalSpanHelpers

private lemma summable_smul_of_orthonormal {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {v : ι → H} (hv : Orthonormal ℝ v) {c : ι → ℝ} (hc : Summable (fun i ↦ (c i) ^ 2)) :
    Summable (fun i ↦ c i • v i) := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp hc (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨s, fun t hts ↦ ?_⟩
  have hnorm_sq : ‖∑ i ∈ t, c i • v i‖ ^ 2 = ∑ i ∈ t, (c i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hv.inner_sum c c t]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]
  have hlt : ∑ i ∈ t, (c i) ^ 2 < ε ^ 2 := by
    have hnn : 0 ≤ ∑ i ∈ t, (c i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    simpa [Real.norm_of_nonneg hnn] using hs t hts
  rw [← sq_lt_sq₀ (norm_nonneg _) hε.le]
  linarith

private lemma hasSum_inner_smul_of_mem_closure_span {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {v : ι → H} (hv : Orthonormal ℝ v) {x : H}
    (hx : x ∈ (Submodule.span ℝ (Set.range v)).topologicalClosure) :
    Summable (fun i ↦ ⟪v i, x⟫ ^ 2) ∧ HasSum (fun i ↦ ⟪v i, x⟫ • v i) x := by
  have hsq : Summable (fun i ↦ ⟪v i, x⟫ ^ 2) := by
    simpa [Real.norm_eq_abs, sq_abs] using hv.inner_products_summable x
  have hsum : Summable (fun i ↦ ⟪v i, x⟫ • v i) := summable_smul_of_orthonormal hv hsq
  refine ⟨hsq, ?_⟩
  let y : H := ∑' i, ⟪v i, x⟫ • v i
  have hy_mem : y ∈ (Submodule.span ℝ (Set.range v)).topologicalClosure :=
    (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hsum.hasSum
      (Filter.Eventually.of_forall fun s ↦ Submodule.le_topologicalClosure _ <|
        sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have horth_v (j : ι) : ⟪x - y, v j⟫ = 0 := by
    have hhas := (innerSL ℝ (v j)).hasSum hsum.hasSum
    simp only [innerSL_apply_apply] at hhas
    have htsum : ⟪v j, y⟫ = ⟪v j, x⟫ := by
      change ⟪v j, ∑' i, ⟪v i, x⟫ • v i⟫ = ⟪v j, x⟫
      rw [← hhas.tsum_eq, tsum_eq_single j]
      · simp [real_inner_smul_right, hv.1 j]
      · intro i hij
        simp [real_inner_smul_right, hv.2 hij.symm]
    rw [real_inner_comm, inner_sub_right, htsum, sub_self]
  let K : Submodule ℝ H := LinearMap.ker (innerSL ℝ (x - y)).toLinearMap
  have hK_closed : IsClosed (K : Set H) :=
    isClosed_eq (innerSL ℝ (x - y)).continuous continuous_const
  have hW_le_K : (Submodule.span ℝ (Set.range v)).topologicalClosure ≤ K := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hK_closed
    rintro _ ⟨j, rfl⟩
    exact horth_v j
  have hxy_zero : x - y = 0 :=
    inner_self_eq_zero.mp (hW_le_K (Submodule.sub_mem _ hx hy_mem))
  convert hsum.hasSum
  exact sub_eq_zero.mp hxy_zero

private lemma closed_span_inf_orthogonal_eq {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {v : ι → H} (hv : Orthonormal ℝ v) {A B C : Set ι}
    (hABC : A = B ∪ C) (hdisj : Disjoint B C) :
    (Submodule.span ℝ (v '' A)).topologicalClosure ⊓
        ((Submodule.span ℝ (v '' B)).topologicalClosure)ᗮ =
      (Submodule.span ℝ (v '' C)).topologicalClosure := by
  let WA := (Submodule.span ℝ (v '' A)).topologicalClosure
  let WB := (Submodule.span ℝ (v '' B)).topologicalClosure
  let WC := (Submodule.span ℝ (v '' C)).topologicalClosure
  apply le_antisymm
  · rintro x ⟨hxA, hxB⟩
    have hvA : Orthonormal ℝ (fun a : A ↦ v a.1) := hv.comp Subtype.val Subtype.val_injective
    have hxA' : x ∈ (Submodule.span ℝ (Set.range fun a : A ↦ v a.1)).topologicalClosure := by
      rwa [← Set.image_eq_range v A]
    have hhas := (hasSum_inner_smul_of_mem_closure_span hvA hxA').2
    refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hhas
      (Filter.Eventually.of_forall fun s ↦ sum_mem fun a _ ↦ ?_)
    have haBC : a.1 ∈ B ∨ a.1 ∈ C := hABC ▸ a.2
    rcases haBC with haB | haC
    · have hvB : v a.1 ∈ WB :=
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a.1, haB, rfl⟩)
      have h0 : ⟪v a.1, x⟫ = 0 := (WB.mem_orthogonal x).mp hxB (v a.1) hvB
      simp [h0]
    · exact Submodule.smul_mem WC _
        (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a.1, haC, rfl⟩))
  · refine le_inf ?_ ?_
    · exact Submodule.topologicalClosure_mono
        (Submodule.span_mono (Set.image_mono (hABC ▸ Set.subset_union_right)))
    · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        (Submodule.isClosed_orthogonal WB)
      rintro _ ⟨c, hcC, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal]
      intro y hy
      let K : Submodule ℝ H := LinearMap.ker (innerSL ℝ (v c)).toLinearMap
      have hK_closed : IsClosed (K : Set H) :=
        isClosed_eq (innerSL ℝ (v c)).continuous continuous_const
      have hWB_le_K : WB ≤ K := by
        refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hK_closed
        rintro _ ⟨b, hbB, rfl⟩
        have hcb : c ≠ b := fun h ↦ Set.disjoint_left.mp hdisj hbB (h ▸ hcC)
        exact hv.2 hcb
      have hy0 : ⟪v c, y⟫ = 0 := hWB_le_K hy
      rwa [real_inner_comm]

end OrthonormalSpanHelpers

/-! ### Dual innovation field `tjostheimDualNoise` and reverse moving average -/

section DualNoise

variable {Ω : Type*}

/-- Dual innovation field $\tilde\epsilon_{i, j}(\omega) = X_{i, j - 1}(\omega) -
\theta X_{i - 1, j}(\omega)$ associated with a planar random field $X$. -/
noncomputable def tjostheimDualNoise (θ : ℝ) (X : ℤ × ℤ → Ω → ℝ) (p : ℤ × ℤ) (ω : Ω) : ℝ :=
  X (p.1, p.2 - 1) ω - θ * X (p.1 - 1, p.2) ω

lemma tjostheimDualNoise_def (θ : ℝ) (X : ℤ × ℤ → Ω → ℝ) :
    tjostheimDualNoise θ X = fun p ω ↦ X (p.1, p.2 - 1) ω - θ * X (p.1 - 1, p.2) ω := by rfl

@[simp, grind =]
lemma tjostheimDualNoise_apply (θ : ℝ) (X : ℤ × ℤ → Ω → ℝ) (p : ℤ × ℤ) (ω : Ω) :
    tjostheimDualNoise θ X p ω = X (p.1, p.2 - 1) ω - θ * X (p.1 - 1, p.2) ω := by rfl

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- Square-integrability of `tjostheimDualNoise θ X p` whenever $X$ is sitewise in $L^2(P)$. -/
theorem memLp_tjostheimDualNoise (θ : ℝ) {X : ℤ × ℤ → Ω → ℝ}
    (hX : ∀ p, MemLp (X p) 2 P) (p : ℤ × ℤ) :
    MemLp (tjostheimDualNoise θ X p) 2 P :=
  (hX (p.1, p.2 - 1)).sub ((hX (p.1 - 1, p.2)).const_mul θ)

/-- `Lp ℝ 2 P` linear decomposition of `tjostheimDualNoise θ X p`. -/
theorem toLp_tjostheimDualNoise (θ : ℝ) {X : ℤ × ℤ → Ω → ℝ}
    (hX : ∀ p, MemLp (X p) 2 P) (p : ℤ × ℤ) :
    (memLp_tjostheimDualNoise θ hX p).toLp (tjostheimDualNoise θ X p) =
      (hX (p.1, p.2 - 1)).toLp (X (p.1, p.2 - 1)) -
        θ • (hX (p.1 - 1, p.2)).toLp (X (p.1 - 1, p.2)) := by
  apply Lp.ext
  filter_upwards [(memLp_tjostheimDualNoise θ hX p).coeFn_toLp,
    Lp.coeFn_sub ((hX (p.1, p.2 - 1)).toLp (X (p.1, p.2 - 1)))
      (θ • (hX (p.1 - 1, p.2)).toLp (X (p.1 - 1, p.2))),
    (hX (p.1, p.2 - 1)).coeFn_toLp,
    Lp.coeFn_smul θ ((hX (p.1 - 1, p.2)).toLp (X (p.1 - 1, p.2))),
    (hX (p.1 - 1, p.2)).coeFn_toLp] with ω h1 h2 h3 h4 h5
  rw [h1, h2]
  simp [tjostheimDualNoise_apply, h3, h4, h5]

/-- Almost-everywhere decomposition $\tilde\epsilon_{i, j} = -\theta \epsilon_{i, j} +
(1 - \theta^2) X_{i, j - 1}$ for `tjostheimField θ ε`. -/
theorem tjostheimDualNoise_tjostheimField_eq_ae {ε : ℤ × ℤ → Ω → ℝ}
    (hε : IsPlanarWhiteNoise ε 1 P) {θ : ℝ} (hθ : |θ| < 1) (i j : ℤ) :
    ∀ᵐ ω ∂P, tjostheimDualNoise θ (tjostheimField θ ε) (i, j) ω =
      -θ * ε (i, j) ω + (1 - θ ^ 2) * tjostheimField θ ε (i, j - 1) ω := by
  filter_upwards [tjostheimField_ar_eq hε hθ i j] with ω hω
  rw [tjostheimDualNoise_apply]
  dsimp only
  rw [hω]
  ring

/-- Almost-everywhere moving-average series representation
$\tilde\epsilon_{i, j} = -\theta \epsilon_{i, j} +
(1 - \theta^2) \sum_{k=0}^\infty \theta^k \epsilon_{i + k + 1, j - k - 1}$. -/
theorem tjostheimDualNoise_eq_tsum_ae {ε : ℤ × ℤ → Ω → ℝ}
    (hε : IsPlanarWhiteNoise ε 1 P) {θ : ℝ} (hθ : |θ| < 1) (i j : ℤ) :
    ∀ᵐ ω ∂P, tjostheimDualNoise θ (tjostheimField θ ε) (i, j) ω =
      -θ * ε (i, j) ω +
        (1 - θ ^ 2) * ∑' k : ℕ, θ ^ k * ε (i + (k : ℤ) + 1, j - (k : ℤ) - 1) ω := by
  filter_upwards [tjostheimDualNoise_tjostheimField_eq_ae hε hθ i j] with ω hω
  rw [hω, tjostheimField_apply]
  congr 2
  refine tsum_congr fun k ↦ ?_
  have hj : j - 1 - (k : ℤ) = j - (k : ℤ) - 1 := by ring
  rw [hj]

/-- `Lp ℝ 2 P` identity $\tilde\epsilon_{i, j} = -\theta \epsilon_{i, j} +
(1 - \theta^2) X_{i, j - 1}$ for `tjostheimField θ ε`. -/
theorem toLp_tjostheimDualNoise_tjostheimField {ε : ℤ × ℤ → Ω → ℝ}
    (hε : IsPlanarWhiteNoise ε 1 P) {θ : ℝ} (hθ : |θ| < 1) (i j : ℤ) :
    (memLp_tjostheimDualNoise θ (memLp_tjostheimField hε hθ) (i, j)).toLp
        (tjostheimDualNoise θ (tjostheimField θ ε) (i, j)) =
      (-θ) • (hε.memLp (i, j)).toLp (ε (i, j)) +
        (1 - θ ^ 2) • (memLp_tjostheimField hε hθ (i, j - 1)).toLp
          (tjostheimField θ ε (i, j - 1)) := by
  let u1 : Lp ℝ 2 P := (-θ) • (hε.memLp (i, j)).toLp (ε (i, j))
  let u2 : Lp ℝ 2 P := (1 - θ ^ 2) •
    (memLp_tjostheimField hε hθ (i, j - 1)).toLp (tjostheimField θ ε (i, j - 1))
  change _ = u1 + u2
  apply Lp.ext
  filter_upwards [(memLp_tjostheimDualNoise θ (memLp_tjostheimField hε hθ) (i, j)).coeFn_toLp,
    tjostheimDualNoise_tjostheimField_eq_ae hε hθ i j,
    Lp.coeFn_add u1 u2,
    Lp.coeFn_smul (-θ) ((hε.memLp (i, j)).toLp (ε (i, j))),
    (hε.memLp (i, j)).coeFn_toLp,
    Lp.coeFn_smul (1 - θ ^ 2)
      ((memLp_tjostheimField hε hθ (i, j - 1)).toLp (tjostheimField θ ε (i, j - 1))),
    (memLp_tjostheimField hε hθ (i, j - 1)).coeFn_toLp] with ω h1 h2 h3 h4 h5 h6 h7
  rw [h1, h2, h3, Pi.add_apply]
  dsimp only [u1, u2]
  rw [h4, Pi.smul_apply, smul_eq_mul, h5, h6, Pi.smul_apply, smul_eq_mul, h7]

/-- `Lp ℝ 2 P` infinite-series expansion of `tjostheimDualNoise θ (tjostheimField θ ε) (i, j)`. -/
theorem toLp_tjostheimDualNoise_eq_tsum {ε : ℤ × ℤ → Ω → ℝ}
    (hε : IsPlanarWhiteNoise ε 1 P) {θ : ℝ} (hθ : |θ| < 1) (i j : ℤ) :
    (memLp_tjostheimDualNoise θ (memLp_tjostheimField hε hθ) (i, j)).toLp
        (tjostheimDualNoise θ (tjostheimField θ ε) (i, j)) =
      (-θ) • (hε.memLp (i, j)).toLp (ε (i, j)) +
        (1 - θ ^ 2) • ∑' k : ℕ, θ ^ k •
          (hε.memLp (i + (k : ℤ) + 1, j - (k : ℤ) - 1)).toLp
            (ε (i + (k : ℤ) + 1, j - (k : ℤ) - 1)) := by
  rw [toLp_tjostheimDualNoise_tjostheimField hε hθ i j, toLp_tjostheimField hε hθ (i, j - 1)]
  congr 2
  refine tsum_congr fun k ↦ ?_
  have hj : j - 1 - (k : ℤ) = j - (k : ℤ) - 1 := by ring
  simp only [hj]

/-- Whenever $X$ is a Gaussian process, `tjostheimDualNoise θ X` is also a Gaussian process. -/
theorem isGaussianProcess_tjostheimDualNoise_of_isGaussianProcess (θ : ℝ)
    {X : ℤ × ℤ → Ω → ℝ} (hX : IsGaussianProcess X P) :
    IsGaussianProcess (tjostheimDualNoise θ X) P := by
  classical
  exact hX.of_isGaussianProcess fun p ↦
    ⟨{(p.1, p.2 - 1), (p.1 - 1, p.2)},
      ContinuousLinearMap.proj (R := ℝ) ⟨(p.1, p.2 - 1), by simp⟩ -
        θ • ContinuousLinearMap.proj (R := ℝ) ⟨(p.1 - 1, p.2), by simp⟩,
      fun ω ↦ by simp [tjostheimDualNoise_apply, Finset.restrict_def]⟩

variable [IsProbabilityMeasure P]

/-- Every site of `tjostheimDualNoise θ (tjostheimField θ ε)` has mean zero. -/
theorem integral_tjostheimDualNoise {ε : ℤ × ℤ → Ω → ℝ}
    (hε : IsPlanarWhiteNoise ε 1 P) {θ : ℝ} (hθ : |θ| < 1) (p : ℤ × ℤ) :
    ∫ ω, tjostheimDualNoise θ (tjostheimField θ ε) p ω ∂P = 0 := by
  simp only [tjostheimDualNoise_apply]
  rw [integral_sub
      ((memLp_tjostheimField hε hθ (p.1, p.2 - 1)).integrable one_le_two)
      (((memLp_tjostheimField hε hθ (p.1 - 1, p.2)).integrable one_le_two).const_mul θ),
    integral_const_mul, integral_tjostheimField hε hθ (p.1, p.2 - 1),
    integral_tjostheimField hε hθ (p.1 - 1, p.2)]
  ring

private lemma inner_toLp_tjostheimDualNoise {ε : ℤ × ℤ → Ω → ℝ}
    (hε : IsPlanarWhiteNoise ε 1 P) {θ : ℝ} (hθ : |θ| < 1) (p q : ℤ × ℤ) :
    ⟪(memLp_tjostheimDualNoise θ (memLp_tjostheimField hε hθ) p).toLp
        (tjostheimDualNoise θ (tjostheimField θ ε) p),
      (memLp_tjostheimDualNoise θ (memLp_tjostheimField hε hθ) q).toLp
        (tjostheimDualNoise θ (tjostheimField θ ε) q)⟫ =
      if p = q then 1 else 0 := by
  have h1mθ2 : 1 - θ ^ 2 ≠ 0 := by
    have : |θ| ^ 2 < 1 ^ 2 := sq_lt_sq.mpr (by simpa using hθ)
    linarith [sq_abs θ]
  rw [toLp_tjostheimDualNoise θ (memLp_tjostheimField hε hθ) p,
    toLp_tjostheimDualNoise θ (memLp_tjostheimField hε hθ) q]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    inner_toLp_tjostheimField hε hθ]
  have hd1 : ((p.1 - q.1) + (p.2 - 1 - (q.2 - 1)) = 0) ↔
      ((p.1 - q.1) + (p.2 - q.2) = 0) := by omega
  have hd2 : ((p.1 - (q.1 - 1)) + (p.2 - 1 - q.2) = 0) ↔
      ((p.1 - q.1) + (p.2 - q.2) = 0) := by omega
  have hd3 : ((p.1 - 1 - q.1) + (p.2 - (q.2 - 1)) = 0) ↔
      ((p.1 - q.1) + (p.2 - q.2) = 0) := by omega
  have hd4 : ((p.1 - 1 - (q.1 - 1)) + (p.2 - q.2) = 0) ↔
      ((p.1 - q.1) + (p.2 - q.2) = 0) := by omega
  simp only [hd1, hd2, hd3, hd4]
  by_cases hdiag : (p.1 - q.1) + (p.2 - q.2) = 0
  · simp only [hdiag, ↓reduceIte]
    have ha4 : p.1 - 1 - (q.1 - 1) = p.1 - q.1 := by ring
    have ha2 : p.1 - (q.1 - 1) = p.1 - q.1 + 1 := by ring
    have ha3 : p.1 - 1 - q.1 = p.1 - q.1 - 1 := by ring
    rw [ha4, ha2, ha3]
    rcases lt_trichotomy (p.1 - q.1) 0 with hneg | hzero | hpos
    · have hpq : p ≠ q := fun heq ↦ by subst heq; simp at hneg
      obtain ⟨m, hm⟩ : ∃ m : ℕ, p.1 - q.1 = -((m + 1 : ℕ) : ℤ) :=
        ⟨(-1 - (p.1 - q.1)).toNat, by omega⟩
      have hn0 : (p.1 - q.1).natAbs = m + 1 := by omega
      have hn1 : (p.1 - q.1 + 1).natAbs = m := by omega
      have hn2 : (p.1 - q.1 - 1).natAbs = m + 2 := by omega
      simp only [hpq, ↓reduceIte, hn0, hn1, hn2]
      field_simp [h1mθ2]
      ring
    · have hpq : p = q := Prod.ext (by omega) (by omega)
      subst hpq
      simp
      field_simp [h1mθ2]
      ring
    · have hpq : p ≠ q := fun heq ↦ by subst heq; simp at hpos
      obtain ⟨m, hm⟩ : ∃ m : ℕ, p.1 - q.1 = ((m + 1 : ℕ) : ℤ) :=
        ⟨(p.1 - q.1 - 1).toNat, by omega⟩
      have hn0 : (p.1 - q.1).natAbs = m + 1 := by omega
      have hn1 : (p.1 - q.1 + 1).natAbs = m + 2 := by omega
      have hn2 : (p.1 - q.1 - 1).natAbs = m := by omega
      simp only [hpq, ↓reduceIte, hn0, hn1, hn2]
      field_simp [h1mθ2]
      ring
  · have hpq : p ≠ q := fun heq ↦ hdiag (by subst heq; simp)
    simp [hdiag, hpq]

/-- For $|\theta| < 1$, the dual innovation field
$\tilde\epsilon = \text{`tjostheimDualNoise`}\,\theta\,(\text{`tjostheimField`}\,\theta\,\epsilon)$
is a unit-variance planar white noise. -/
theorem isPlanarWhiteNoise_tjostheimDualNoise {ε : ℤ × ℤ → Ω → ℝ}
    (hε : IsPlanarWhiteNoise ε 1 P) {θ : ℝ} (hθ : |θ| < 1) :
    IsPlanarWhiteNoise (tjostheimDualNoise θ (tjostheimField θ ε)) 1 P := by
  let hmem := memLp_tjostheimDualNoise θ (memLp_tjostheimField hε hθ)
  have hcov_inner (p q : ℤ × ℤ) :
      cov[tjostheimDualNoise θ (tjostheimField θ ε) p,
          tjostheimDualNoise θ (tjostheimField θ ε) q; P] =
        ⟪(hmem p).toLp _, (hmem q).toLp _⟫ := by
    rw [covariance_eq_sub (hmem p) (hmem q), integral_tjostheimDualNoise hε hθ p,
      integral_tjostheimDualNoise hε hθ q, mul_zero, sub_zero, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hmem p).coeFn_toLp, (hmem q).coeFn_toLp] with ω h1 h2
    simp only [Pi.mul_apply, RCLike.inner_apply, conj_trivial, h1, h2]
    ring
  refine ⟨hmem, integral_tjostheimDualNoise hε hθ, fun p ↦ ?_, fun p q hpq ↦ ?_⟩
  · rw [← covariance_self (hmem p).aemeasurable, hcov_inner p p,
      inner_toLp_tjostheimDualNoise hε hθ p p]
    simp
  · rw [hcov_inner p q, inner_toLp_tjostheimDualNoise hε hθ p q]
    simp [hpq]

/-- When $\epsilon$ is a Gaussian unit-variance planar white noise and $|\theta| < 1$,
`tjostheimDualNoise θ (tjostheimField θ ε)` is a Gaussian process. -/
theorem isGaussianProcess_tjostheimDualNoise {ε : ℤ × ℤ → Ω → ℝ}
    (hgp : IsGaussianProcess ε P) (hε : IsPlanarWhiteNoise ε 1 P) {θ : ℝ} (hθ : |θ| < 1) :
    IsGaussianProcess (tjostheimDualNoise θ (tjostheimField θ ε)) P :=
  isGaussianProcess_tjostheimDualNoise_of_isGaussianProcess θ
    (isGaussianProcess_tjostheimField hgp hε hθ)

/-- When $\epsilon$ is a Gaussian unit-variance planar white noise and $|\theta| < 1$, the sites of
`tjostheimDualNoise θ (tjostheimField θ ε)` are mutually independent. -/
theorem iIndepFun_tjostheimDualNoise {ε : ℤ × ℤ → Ω → ℝ}
    (hgp : IsGaussianProcess ε P) (hε : IsPlanarWhiteNoise ε 1 P) {θ : ℝ} (hθ : |θ| < 1) :
    iIndepFun (tjostheimDualNoise θ (tjostheimField θ ε)) P :=
  (isPlanarWhiteNoise_tjostheimDualNoise hε hθ).iIndepFun_of_isGaussianProcess
    (isGaussianProcess_tjostheimDualNoise hgp hε hθ)

/-- When $\epsilon$ is a Gaussian unit-variance planar white noise and $|\theta| < 1$, every site
of `tjostheimDualNoise θ (tjostheimField θ ε)` has standard normal law $\mathcal{N}(0, 1)$. -/
theorem map_tjostheimDualNoise_eq_gaussianReal {ε : ℤ × ℤ → Ω → ℝ}
    (hgp : IsGaussianProcess ε P) (hε : IsPlanarWhiteNoise ε 1 P) {θ : ℝ} (hθ : |θ| < 1)
    (p : ℤ × ℤ) :
    P.map (tjostheimDualNoise θ (tjostheimField θ ε) p) = gaussianReal 0 1 :=
  (isPlanarWhiteNoise_tjostheimDualNoise hε hθ).map_eq_gaussianReal_of_isGaussianProcess
    (isGaussianProcess_tjostheimDualNoise hgp hε hθ) p

/-- Unconditional `HasSum` in `Lp ℝ 2 P` for the reverse moving-average representation
$X_{i, j} = \sum_{k=0}^\infty \theta^k \tilde\epsilon_{i - k, j + k + 1}$. -/
theorem hasSum_toLp_tjostheimField_dualNoise {ε : ℤ × ℤ → Ω → ℝ}
    (hε : IsPlanarWhiteNoise ε 1 P) {θ : ℝ} (hθ : |θ| < 1) (i j : ℤ) :
    HasSum
      (fun k : ℕ ↦ θ ^ k •
        (memLp_tjostheimDualNoise θ (memLp_tjostheimField hε hθ)
          (i - (k : ℤ), j + (k : ℤ) + 1)).toLp
          (tjostheimDualNoise θ (tjostheimField θ ε) (i - (k : ℤ), j + (k : ℤ) + 1)))
      ((memLp_tjostheimField hε hθ (i, j)).toLp (tjostheimField θ ε (i, j))) := by
  let hX := memLp_tjostheimField hε hθ
  let hεd := isPlanarWhiteNoise_tjostheimDualNoise hε hθ
  let u : ℕ → Lp ℝ 2 P := fun k ↦ θ ^ k •
    (memLp_tjostheimDualNoise θ hX (i - (k : ℤ), j + (k : ℤ) + 1)).toLp
      (tjostheimDualNoise θ (tjostheimField θ ε) (i - (k : ℤ), j + (k : ℤ) + 1))
  have hu_sum : Summable u := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg θ) hθ) fun k ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_pow]
    have hnorm : ‖(memLp_tjostheimDualNoise θ hX (i - (k : ℤ), j + (k : ℤ) + 1)).toLp
        (tjostheimDualNoise θ (tjostheimField θ ε) (i - (k : ℤ), j + (k : ℤ) + 1))‖ = 1 := by
      have hsq := hεd.norm_toLp_sq (i - (k : ℤ), j + (k : ℤ) + 1)
      nlinarith [norm_nonneg ((hεd.memLp (i - (k : ℤ), j + (k : ℤ) + 1)).toLp _)]
    rw [hnorm, mul_one]
  let f : ℕ → Lp ℝ 2 P := fun k ↦
    θ ^ k • (hX (i - (k : ℤ), j + (k : ℤ))).toLp (tjostheimField θ ε (i - (k : ℤ), j + (k : ℤ)))
  have htel (k : ℕ) : u k = f k - f (k + 1) := by
    dsimp only [u, f]
    rw [toLp_tjostheimDualNoise θ hX (i - (k : ℤ), j + (k : ℤ) + 1), smul_sub, smul_smul,
      ← pow_succ]
    have h1 : (i - (k : ℤ), j + (k : ℤ) + 1 - 1) = (i - (k : ℤ), j + (k : ℤ)) :=
      Prod.ext rfl (by ring)
    have h2 : (i - (k : ℤ) - 1, j + (k : ℤ) + 1) =
        (i - ((k + 1 : ℕ) : ℤ), j + ((k + 1 : ℕ) : ℤ)) := by
      push_cast; exact Prod.ext (by ring) (by ring)
    simp only [h1, h2]
  have hpart (N : ℕ) : ∑ k ∈ Finset.range N, u k = f 0 - f N := by
    simp_rw [htel]
    exact Finset.sum_range_sub' f N
  have hf0 : f 0 = (hX (i, j)).toLp (tjostheimField θ ε (i, j)) := by
    dsimp only [f]
    simp
  have hfN_tendsto : Tendsto f atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1mθ2 : 0 ≤ (1 - θ ^ 2)⁻¹ := by
      have : |θ| ^ 2 < 1 ^ 2 := sq_lt_sq.mpr (by simpa using hθ)
      exact inv_nonneg.mpr (by linarith [sq_abs θ])
    have hfnorm (N : ℕ) : ‖f N‖ = |θ| ^ N * Real.sqrt ((1 - θ ^ 2)⁻¹) := by
      dsimp only [f]
      rw [norm_smul, Real.norm_eq_abs, abs_pow]
      congr 1
      have hsq : ‖(hX (i - (N : ℤ), j + (N : ℤ))).toLp
          (tjostheimField θ ε (i - (N : ℤ), j + (N : ℤ)))‖ ^ 2 = (1 - θ ^ 2)⁻¹ := by
        rw [← real_inner_self_eq_norm_sq, inner_toLp_tjostheimField hε hθ]
        simp [one_div]
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    simp_rw [hfnorm]
    simpa only [ zero_mul ] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg θ) hθ).mul_const
        (Real.sqrt ((1 - θ ^ 2)⁻¹))
  have hnat : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, u k) atTop
      (𝓝 ((hX (i, j)).toLp (tjostheimField θ ε (i, j)))) := by
    simp_rw [hpart, hf0]
    simpa only [sub_zero] using tendsto_const_nhds.sub hfN_tendsto
  have heq : ∑' k : ℕ, u k = (hX (i, j)).toLp (tjostheimField θ ε (i, j)) :=
    tendsto_nhds_unique hu_sum.hasSum.tendsto_sum_nat hnat
  exact heq ▸ hu_sum.hasSum

/-- `Lp ℝ 2 P` reverse moving-average equality
$X_{i, j} = \sum'_{k=0}^\infty \theta^k \tilde\epsilon_{i - k, j + k + 1}$. -/
theorem toLp_tjostheimField_eq_tsum_tjostheimDualNoise {ε : ℤ × ℤ → Ω → ℝ}
    (hε : IsPlanarWhiteNoise ε 1 P) {θ : ℝ} (hθ : |θ| < 1) (i j : ℤ) :
    (memLp_tjostheimField hε hθ (i, j)).toLp (tjostheimField θ ε (i, j)) =
      ∑' k : ℕ, θ ^ k •
        (memLp_tjostheimDualNoise θ (memLp_tjostheimField hε hθ)
          (i - (k : ℤ), j + (k : ℤ) + 1)).toLp
          (tjostheimDualNoise θ (tjostheimField θ ε) (i - (k : ℤ), j + (k : ℤ) + 1)) :=
  (hasSum_toLp_tjostheimField_dualNoise hε hθ i j).tsum_eq.symm

/-- Almost-everywhere reverse moving-average representation
$X_{i, j}(\omega) = \sum_{k=0}^\infty \theta^k \tilde\epsilon_{i - k, j + k + 1}(\omega)$. -/
theorem tjostheimField_eq_tsum_tjostheimDualNoise_ae {ε : ℤ × ℤ → Ω → ℝ}
    (hε : IsPlanarWhiteNoise ε 1 P) {θ : ℝ} (hθ : |θ| < 1) (i j : ℤ) :
    tjostheimField θ ε (i, j) =ᵐ[P] fun ω ↦
      ∑' k : ℕ, θ ^ k *
        tjostheimDualNoise θ (tjostheimField θ ε) (i - (k : ℤ), j + (k : ℤ) + 1) ω := by
  let hεd := isPlanarWhiteNoise_tjostheimDualNoise hε hθ
  let u : ℕ → Lp ℝ 2 P := fun k ↦ θ ^ k •
    (hεd.memLp (i - (k : ℤ), j + (k : ℤ) + 1)).toLp
      (tjostheimDualNoise θ (tjostheimField θ ε) (i - (k : ℤ), j + (k : ℤ) + 1))
  have hu_norm : Summable (fun k : ℕ ↦ ‖u k‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (summable_geometric_of_lt_one (abs_nonneg θ) hθ)
    rw [norm_smul, Real.norm_eq_abs, abs_pow]
    have h1 : ‖(hεd.memLp (i - (k : ℤ), j + (k : ℤ) + 1)).toLp _‖ = 1 := by
      have hsq := hεd.norm_toLp_sq (i - (k : ℤ), j + (k : ℤ) + 1)
      nlinarith [norm_nonneg ((hεd.memLp (i - (k : ℤ), j + (k : ℤ) + 1)).toLp _)]
    rw [h1, mul_one]
  have hu_enorm : (∑' k : ℕ, ‖u k‖ₑ) ≠ ⊤ :=
    tsum_eNorm_ne_top_iff_summable_norm.mpr hu_norm
  have hae_term : ∀ᵐ ω ∂P, ∀ k : ℕ, u k ω = θ ^ k *
      tjostheimDualNoise θ (tjostheimField θ ε) (i - (k : ℤ), j + (k : ℤ) + 1) ω := by
    rw [ae_all_iff]; intro k
    let vk : Lp ℝ 2 P := (hεd.memLp (i - (k : ℤ), j + (k : ℤ) + 1)).toLp
      (tjostheimDualNoise θ (tjostheimField θ ε) (i - (k : ℤ), j + (k : ℤ) + 1))
    filter_upwards [Lp.coeFn_smul (θ ^ k) vk,
      (hεd.memLp (i - (k : ℤ), j + (k : ℤ) + 1)).coeFn_toLp] with ω h1 h2
    simp [u, vk, h1, h2]
  have hae_tsum : ⇑(∑' k : ℕ, u k) =ᵐ[P] fun ω ↦ ∑' k : ℕ, θ ^ k *
      tjostheimDualNoise θ (tjostheimField θ ε) (i - (k : ℤ), j + (k : ℤ) + 1) ω := by
    filter_upwards [Lp.coeFn_tsum hu_enorm, hae_term] with ω h1 h2
    exact h1.trans (tsum_congr h2)
  have htoLp_eq : (memLp_tjostheimField hε hθ (i, j)).toLp (tjostheimField θ ε (i, j)) =
      ∑' k : ℕ, u k := toLp_tjostheimField_eq_tsum_tjostheimDualNoise hε hθ i j
  exact (memLp_tjostheimField hε hθ (i, j)).coeFn_toLp.symm.trans (htoLp_eq ▸ hae_tsum)

end DualNoise

/-! ### Half-plane closed-span identities and axial innovation reduction -/

section HalfPlaneSpans

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma planarFieldSpan_eq_closure_image {X : ℤ × ℤ → Ω → ℝ}
    (hX : ∀ p, MemLp (X p) 2 P) (S : Set (ℤ × ℤ)) :
    planarFieldSpan X P S =
      (Submodule.span ℝ ((fun p ↦ (hX p).toLp (X p)) '' S)).topologicalClosure := by
  rw [planarFieldSpan_def]
  congr 2
  ext f
  constructor
  · rintro ⟨p, hpS, _, rfl⟩; exact ⟨p, hpS, rfl⟩
  · rintro ⟨p, hpS, rfl⟩; exact ⟨p, hpS, hX p, rfl⟩

variable [IsProbabilityMeasure P]

/-- Every unit-variance planar white noise forms an orthonormal family in $L^2(\Omega, P)$. -/
theorem orthonormal_toLp_whiteNoise {η : ℤ × ℤ → Ω → ℝ}
    (hη : IsPlanarWhiteNoise η 1 P) :
    Orthonormal ℝ (fun p : ℤ × ℤ ↦ (hη.memLp p).toLp (η p)) := by
  refine ⟨fun p ↦ ?_, fun {p q} hpq ↦ hη.inner_toLp_eq_zero hpq⟩
  have hsq := hη.norm_toLp_sq p
  nlinarith [norm_nonneg ((hη.memLp p).toLp (η p))]

/-- For any unit-variance planar white noise $\eta$, the vertical innovation subspace
$\overline{\mathrm{span}}\{\eta_q : q_1 \le i\} \cap
(\overline{\mathrm{span}}\{\eta_q : q_1 < i\})^\perp$ equals the column closed span
$\overline{\mathrm{span}}\{\eta_q : q_1 = i\}$. -/
theorem IsPlanarWhiteNoise.planarFieldSpan_fst_le_inf_lt_orth {η : ℤ × ℤ → Ω → ℝ}
    (hη : IsPlanarWhiteNoise η 1 P) (i : ℤ) :
    planarFieldSpan η P {q | q.1 ≤ i} ⊓ (planarFieldSpan η P {q | q.1 < i})ᗮ =
      planarFieldSpan η P {q | q.1 = i} := by
  simp only [planarFieldSpan_eq_closure_image hη.memLp]
  refine closed_span_inf_orthogonal_eq (orthonormal_toLp_whiteNoise hη) ?_ ?_
  · ext q; change q.1 ≤ i ↔ q.1 < i ∨ q.1 = i; exact le_iff_lt_or_eq
  · rw [Set.disjoint_left]; intro q hlt heq; exact (ne_of_lt hlt) heq

/-- For any unit-variance planar white noise $\eta$, the horizontal innovation subspace
$\overline{\mathrm{span}}\{\eta_q : q_2 \le j\} \cap
(\overline{\mathrm{span}}\{\eta_q : q_2 < j\})^\perp$ equals the row closed span
$\overline{\mathrm{span}}\{\eta_q : q_2 = j\}$. -/
theorem IsPlanarWhiteNoise.planarFieldSpan_snd_le_inf_lt_orth {η : ℤ × ℤ → Ω → ℝ}
    (hη : IsPlanarWhiteNoise η 1 P) (j : ℤ) :
    planarFieldSpan η P {q | q.2 ≤ j} ⊓ (planarFieldSpan η P {q | q.2 < j})ᗮ =
      planarFieldSpan η P {q | q.2 = j} := by
  simp only [planarFieldSpan_eq_closure_image hη.memLp]
  refine closed_span_inf_orthogonal_eq (orthonormal_toLp_whiteNoise hη) ?_ ?_
  · ext q; change q.2 ≤ j ↔ q.2 < j ∨ q.2 = j; exact le_iff_lt_or_eq
  · rw [Set.disjoint_left]; intro q hlt heq; exact (ne_of_lt hlt) heq

/-- Left half-plane closed-span equality
$\overline{\mathrm{span}}\{X_{r, s} : r \le i\} =
\overline{\mathrm{span}}\{\tilde\epsilon_{r, s} : r \le i\}$. -/
theorem planarFieldSpan_tjostheimField_fst_le {ε : ℤ × ℤ → Ω → ℝ}
    (hε : IsPlanarWhiteNoise ε 1 P) {θ : ℝ} (hθ : |θ| < 1) (i : ℤ) :
    planarFieldSpan (tjostheimField θ ε) P {q | q.1 ≤ i} =
      planarFieldSpan (tjostheimDualNoise θ (tjostheimField θ ε)) P {q | q.1 ≤ i} := by
  let hX := memLp_tjostheimField hε hθ
  let hεd := memLp_tjostheimDualNoise θ hX
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (isClosed_planarFieldSpan _ _ _)
    rintro _ ⟨⟨r, s⟩, hri : r ≤ i, hp, rfl⟩
    have hp_eq : hp.toLp (tjostheimField θ ε (r, s)) = (hX (r, s)).toLp _ := rfl
    rw [hp_eq]
    refine (isClosed_planarFieldSpan _ _ _).mem_of_tendsto
      (hasSum_toLp_tjostheimField_dualNoise hε hθ r s)
      (Filter.Eventually.of_forall fun F ↦ sum_mem fun k _ ↦ ?_)
    exact Submodule.smul_mem _ (θ ^ k)
      (mem_planarFieldSpan (show r - (k : ℤ) ≤ i by omega) (hεd _))
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (isClosed_planarFieldSpan _ _ _)
    rintro _ ⟨⟨r, s⟩, hri : r ≤ i, hp, rfl⟩
    have hp_eq : hp.toLp (tjostheimDualNoise θ (tjostheimField θ ε) (r, s)) =
        (hεd (r, s)).toLp _ := rfl
    rw [hp_eq, toLp_tjostheimDualNoise θ hX (r, s)]
    exact Submodule.sub_mem _
      (mem_planarFieldSpan hri (hX (r, s - 1)))
      (Submodule.smul_mem _ θ (mem_planarFieldSpan (show r - 1 ≤ i by omega) (hX (r - 1, s))))

omit [IsProbabilityMeasure P] in
/-- Lower half-plane closed-span equality
$\overline{\mathrm{span}}\{X_{r, s} : s \le j\} =
\overline{\mathrm{span}}\{\epsilon_{r, s} : s \le j\}$. -/
theorem planarFieldSpan_tjostheimField_snd_le {ε : ℤ × ℤ → Ω → ℝ}
    (hε : IsPlanarWhiteNoise ε 1 P) {θ : ℝ} (hθ : |θ| < 1) (j : ℤ) :
    planarFieldSpan (tjostheimField θ ε) P {q | q.2 ≤ j} =
      planarFieldSpan ε P {q | q.2 ≤ j} := by
  let hX := memLp_tjostheimField hε hθ
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (isClosed_planarFieldSpan _ _ _)
    rintro _ ⟨⟨r, s⟩, hsj : s ≤ j, hp, rfl⟩
    have hp_eq : hp.toLp (tjostheimField θ ε (r, s)) = (hX (r, s)).toLp _ := rfl
    rw [hp_eq]
    refine (isClosed_planarFieldSpan _ _ _).mem_of_tendsto
      (hasSum_toLp_tjostheimField hε hθ (r, s))
      (Filter.Eventually.of_forall fun F ↦ sum_mem fun k _ ↦ ?_)
    exact Submodule.smul_mem _ (θ ^ k)
      (mem_planarFieldSpan (show s - (k : ℤ) ≤ j by omega) (hε.memLp _))
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (isClosed_planarFieldSpan _ _ _)
    rintro _ ⟨⟨r, s⟩, hsj : s ≤ j, hp, rfl⟩
    have hp_eq : hp.toLp (ε (r, s)) =
        (hX (r - 1, s)).toLp (tjostheimField θ ε (r - 1, s)) -
          θ • (hX (r, s - 1)).toLp (tjostheimField θ ε (r, s - 1)) := by
      apply Lp.ext
      filter_upwards [hp.coeFn_toLp, tjostheimField_ar_eq hε hθ r s,
        Lp.coeFn_sub ((hX (r - 1, s)).toLp _) (θ • (hX (r, s - 1)).toLp _),
        (hX (r - 1, s)).coeFn_toLp, Lp.coeFn_smul θ ((hX (r, s - 1)).toLp _),
        (hX (r, s - 1)).coeFn_toLp] with ω h1 har hsub h2 h3 h4
      rw [h1, hsub]
      simp only [Pi.sub_apply, h2, h3, Pi.smul_apply, smul_eq_mul, h4]
      linarith
    rw [hp_eq]
    exact Submodule.sub_mem _
      (mem_planarFieldSpan hsj (hX (r - 1, s)))
      (Submodule.smul_mem _ θ (mem_planarFieldSpan (show s - 1 ≤ j by omega) (hX (r, s - 1))))

/-- Reduction of the four-way axial innovation intersection of `tjostheimField` at $(i, j)$ to
$\overline{\mathrm{span}}_s \tilde\epsilon_{i, s} \cap \overline{\mathrm{span}}_r \epsilon_{r, j}$.
-/
theorem planarFieldSpan_tjostheimField_axial_innovation_eq {ε : ℤ × ℤ → Ω → ℝ}
    (hε : IsPlanarWhiteNoise ε 1 P) {θ : ℝ} (hθ : |θ| < 1) (i j : ℤ) :
    planarFieldSpan (tjostheimField θ ε) P {q | q.1 ≤ i} ⊓
        (planarFieldSpan (tjostheimField θ ε) P {q | q.1 < i})ᗮ ⊓
        planarFieldSpan (tjostheimField θ ε) P {q | q.2 ≤ j} ⊓
        (planarFieldSpan (tjostheimField θ ε) P {q | q.2 < j})ᗮ =
      planarFieldSpan (tjostheimDualNoise θ (tjostheimField θ ε)) P {q | q.1 = i} ⊓
        planarFieldSpan ε P {q | q.2 = j} := by
  have hlt1 : ({q : ℤ × ℤ | q.1 < i} : Set (ℤ × ℤ)) = {q | q.1 ≤ i - 1} := by
    ext q; change q.1 < i ↔ q.1 ≤ i - 1; omega
  have hlt2 : ({q : ℤ × ℤ | q.2 < j} : Set (ℤ × ℤ)) = {q | q.2 ≤ j - 1} := by
    ext q; change q.2 < j ↔ q.2 ≤ j - 1; omega
  have h1 : planarFieldSpan (tjostheimField θ ε) P {q | q.1 < i} =
      planarFieldSpan (tjostheimDualNoise θ (tjostheimField θ ε)) P {q | q.1 < i} := by
    rw [hlt1, planarFieldSpan_tjostheimField_fst_le hε hθ (i - 1)]
  have h2 : planarFieldSpan (tjostheimField θ ε) P {q | q.2 < j} =
      planarFieldSpan ε P {q | q.2 < j} := by
    rw [hlt2, planarFieldSpan_tjostheimField_snd_le hε hθ (j - 1)]
  rw [planarFieldSpan_tjostheimField_fst_le hε hθ i, h1,
    planarFieldSpan_tjostheimField_snd_le hε hθ j, h2,
    (isPlanarWhiteNoise_tjostheimDualNoise hε hθ).planarFieldSpan_fst_le_inf_lt_orth i,
    inf_assoc, hε.planarFieldSpan_snd_le_inf_lt_orth j]

end HalfPlaneSpans

/-! ### Cross-covariance, triviality of axial intersections, and failure of pure nondeterminism -/

section CounterexampleProof

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Exact $L^2(\Omega, P)$ inner product between $\tilde\epsilon_{i, s}$ and $\epsilon_{r, j}$. -/
theorem inner_toLp_tjostheimDualNoise_whiteNoise {ε : ℤ × ℤ → Ω → ℝ}
    (hε : IsPlanarWhiteNoise ε 1 P) {θ : ℝ} (hθ : |θ| < 1) (i s r j : ℤ) :
    ⟪(memLp_tjostheimDualNoise θ (memLp_tjostheimField hε hθ) (i, s)).toLp
        (tjostheimDualNoise θ (tjostheimField θ ε) (i, s)),
      (hε.memLp (r, j)).toLp (ε (r, j))⟫ =
      if r = i ∧ s = j then -θ
      else if r - i = s - j ∧ 0 < r - i then θ ^ (r - i - 1).toNat * (1 - θ ^ 2)
      else 0 := by
  rw [toLp_tjostheimDualNoise_tjostheimField hε hθ i s, inner_add_left,
    real_inner_smul_left, real_inner_smul_left]
  have h1 : ⟪(hε.memLp (i, s)).toLp (ε (i, s)), (hε.memLp (r, j)).toLp (ε (r, j))⟫ =
      if r = i ∧ s = j then 1 else 0 := by
    by_cases heq : r = i ∧ s = j
    · rcases heq with ⟨rfl, rfl⟩
      rw [real_inner_self_eq_norm_sq, hε.norm_toLp_sq]
      simp
    · have hne : (i, s) ≠ (r, j) := fun h ↦ heq ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2⟩
      simp [heq, hε.inner_toLp_eq_zero hne]
  have h2 : ⟪(memLp_tjostheimField hε hθ (i, s - 1)).toLp (tjostheimField θ ε (i, s - 1)),
      (hε.memLp (r, j)).toLp (ε (r, j))⟫ =
      if r - i = s - j ∧ 0 < r - i then θ ^ (r - i - 1).toNat else 0 := by
    have hhas : HasSum
        (fun k : ℕ ↦ ⟪θ ^ k • (hε.memLp (i + (k : ℤ) + 1, s - 1 - (k : ℤ))).toLp
          (ε (i + (k : ℤ) + 1, s - 1 - (k : ℤ))), (hε.memLp (r, j)).toLp (ε (r, j))⟫)
        ⟪(memLp_tjostheimField hε hθ (i, s - 1)).toLp (tjostheimField θ ε (i, s - 1)),
          (hε.memLp (r, j)).toLp (ε (r, j))⟫ := by
      simpa only [Function.comp_def, innerSL_apply_apply,
        real_inner_comm ((hε.memLp (r, j)).toLp (ε (r, j)))] using
        (innerSL ℝ ((hε.memLp (r, j)).toLp (ε (r, j)))).hasSum
          (hasSum_toLp_tjostheimField hε hθ (i, s - 1))
    rw [← hhas.tsum_eq]
    split_ifs with hcond
    · rw [tsum_eq_single (r - i - 1).toNat]
      · have hp : (i + (((r - i - 1).toNat : ℕ) : ℤ) + 1,
            s - 1 - (((r - i - 1).toNat : ℕ) : ℤ)) = (r, j) := by
          ext <;> dsimp <;> omega
        rw [real_inner_smul_left, hp, real_inner_self_eq_norm_sq, hε.norm_toLp_sq, mul_one]
      · intro k hk
        have hne : (i + (k : ℤ) + 1, s - 1 - (k : ℤ)) ≠ (r, j) := by
          intro heq
          have hfst := (Prod.mk.inj heq).1
          omega
        rw [real_inner_smul_left, hε.inner_toLp_eq_zero hne, mul_zero]
    · have hk0 (k : ℕ) :
          ⟪θ ^ k • (hε.memLp (i + (k : ℤ) + 1, s - 1 - (k : ℤ))).toLp
            (ε (i + (k : ℤ) + 1, s - 1 - (k : ℤ))), (hε.memLp (r, j)).toLp (ε (r, j))⟫ = 0 := by
        have hne : (i + (k : ℤ) + 1, s - 1 - (k : ℤ)) ≠ (r, j) := by
          intro heq
          rcases Prod.mk.inj heq with ⟨hfst, hsnd⟩
          exact hcond ⟨by omega, by omega⟩
        rw [real_inner_smul_left, hε.inner_toLp_eq_zero hne, mul_zero]
      simp [hk0]
  rw [h1, h2]
  split_ifs with heq hcond <;> first | omega | ring

/-- Cross-covariance formula between $\tilde\epsilon_{i, s}$ and $\epsilon_{r, j}$. -/
theorem covariance_tjostheimDualNoise_whiteNoise {ε : ℤ × ℤ → Ω → ℝ}
    (hε : IsPlanarWhiteNoise ε 1 P) {θ : ℝ} (hθ : |θ| < 1) (i s r j : ℤ) :
    cov[tjostheimDualNoise θ (tjostheimField θ ε) (i, s), ε (r, j); P] =
      if r = i ∧ s = j then -θ
      else if r - i = s - j ∧ 0 < r - i then θ ^ (r - i - 1).toNat * (1 - θ ^ 2)
      else 0 := by
  let hmem := memLp_tjostheimDualNoise θ (memLp_tjostheimField hε hθ) (i, s)
  rw [covariance_eq_sub hmem (hε.memLp (r, j)), integral_tjostheimDualNoise hε hθ (i, s),
    hε.integral_eq_zero (r, j), mul_zero, sub_zero, ← inner_toLp_tjostheimDualNoise_whiteNoise hε
      hθ i s r j, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hmem.coeFn_toLp, (hε.memLp (r, j)).coeFn_toLp] with ω h1 h2
  simp only [Pi.mul_apply, RCLike.inner_apply, conj_trivial, h1, h2]
  ring

/-- Off the anti-diagonal $r - i = s - j$, $\tilde\epsilon_{i, s}$ and $\epsilon_{r, j}$ are
orthogonal in $L^2(\Omega, P)$. -/
theorem inner_toLp_tjostheimDualNoise_whiteNoise_eq_zero_of_ne {ε : ℤ × ℤ → Ω → ℝ}
    (hε : IsPlanarWhiteNoise ε 1 P) {θ : ℝ} (hθ : |θ| < 1) {i s r j : ℤ}
    (hne : r - i ≠ s - j) :
    ⟪(memLp_tjostheimDualNoise θ (memLp_tjostheimField hε hθ) (i, s)).toLp
        (tjostheimDualNoise θ (tjostheimField θ ε) (i, s)),
      (hε.memLp (r, j)).toLp (ε (r, j))⟫ = 0 := by
  rw [inner_toLp_tjostheimDualNoise_whiteNoise hε hθ i s r j]
  split_ifs <;> first | omega | rfl

/-- For $0 < |\theta| < 1$, every cross-inner product
$|\langle \tilde\epsilon_{i, s}, \epsilon_{r, j} \rangle_{L^2}|$ is strictly less than $1$. -/
theorem abs_inner_toLp_tjostheimDualNoise_whiteNoise_lt_one {ε : ℤ × ℤ → Ω → ℝ}
    (hε : IsPlanarWhiteNoise ε 1 P) {θ : ℝ} (hθ0 : 0 < |θ|) (hθ1 : |θ| < 1)
    (i s r j : ℤ) :
    |⟪(memLp_tjostheimDualNoise θ (memLp_tjostheimField hε hθ1) (i, s)).toLp
        (tjostheimDualNoise θ (tjostheimField θ ε) (i, s)),
      (hε.memLp (r, j)).toLp (ε (r, j))⟫| < 1 := by
  rw [inner_toLp_tjostheimDualNoise_whiteNoise hε hθ1 i s r j]
  split_ifs with h1 h2
  · rwa [abs_neg]
  · have hθ_ne : θ ≠ 0 := abs_pos.mp hθ0
    have hθ2_pos : 0 < θ ^ 2 := sq_pos_of_ne_zero hθ_ne
    have hθ2_lt : θ ^ 2 < 1 := by
      have : |θ| ^ 2 < 1 ^ 2 := sq_lt_sq.mpr (by simpa using hθ1)
      linarith [sq_abs θ]
    have h1m : 0 < 1 - θ ^ 2 := by linarith
    have hpow : |θ| ^ (r - i - 1).toNat ≤ 1 :=
      pow_le_one₀ (abs_nonneg θ) hθ1.le
    rw [abs_mul, abs_pow, abs_of_pos h1m]
    calc |θ| ^ (r - i - 1).toNat * (1 - θ ^ 2)
        ≤ 1 * (1 - θ ^ 2) := mul_le_mul_of_nonneg_right hpow h1m.le
      _ < 1 := by linarith
  · simp

/-- Counterexample witnessing that omitting $\theta^k$ in the series for $\tilde\epsilon_{i, j}$
fails square-summability of weights, causes the $N$-term $L^2(P)$ discrepancy to diverge to
$+\infty$, and yields the wrong cross-covariance at $(i + 2, j - 2)$ for every $|\theta| < 1$
(in particular for every $0 < |\theta| < 1$). -/
theorem tjostheimDualNoise_unweighted_erratum_counterexample {θ : ℝ}
    (hθ1 : |θ| < 1) (i j : ℤ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ε : ℤ × ℤ → Ω → ℝ),
      IsGaussianProcess ε P ∧
        iIndepFun ε P ∧
        (∀ p, P.map (ε p) = gaussianReal 0 1) ∧
        IsPlanarWhiteNoise ε 1 P ∧
        ¬ Summable (fun _ : ℕ ↦ ((1 : ℝ) - θ ^ 2) ^ 2) ∧
        Tendsto (fun N : ℕ ↦
          ∫ ω, (tjostheimDualNoise θ (tjostheimField θ ε) (i, j) ω -
            (-θ * ε (i, j) ω +
              (1 - θ ^ 2) * ∑ k ∈ Finset.range N,
                ε (i + (k : ℤ) + 1, j - (k : ℤ) - 1) ω)) ^ 2 ∂P)
          atTop atTop ∧
        cov[tjostheimDualNoise θ (tjostheimField θ ε) (i, j), ε (i + 2, j - 2); P] =
          θ * (1 - θ ^ 2) ∧
        cov[tjostheimDualNoise θ (tjostheimField θ ε) (i, j), ε (i + 2, j - 2); P] ≠
          1 - θ ^ 2 := by
  obtain ⟨Ω, mΩ, P, hP, ε, _, hgp, hind, hlaw, hε, _⟩ := exists_gaussian_planarWhiteNoise
  have h1m : 0 < 1 - θ ^ 2 := by
    have : |θ| ^ 2 < 1 ^ 2 := sq_lt_sq.mpr (by simpa using hθ1)
    linarith [sq_abs θ]
  have hnot_sum : ¬ Summable (fun _ : ℕ ↦ ((1 : ℝ) - θ ^ 2) ^ 2) := fun hs ↦ by
    have ht := hs.tendsto_atTop_zero
    have hpos : 0 < (1 - θ ^ 2) ^ 2 := sq_pos_of_pos h1m
    exact (ne_of_gt hpos) (tendsto_nhds_unique ht tendsto_const_nhds).symm
  have hdiv : Tendsto (fun N : ℕ ↦
      ∫ ω, (tjostheimDualNoise θ (tjostheimField θ ε) (i, j) ω -
        (-θ * ε (i, j) ω +
          (1 - θ ^ 2) * ∑ k ∈ Finset.range N,
            ε (i + (k : ℤ) + 1, j - (k : ℤ) - 1) ω)) ^ 2 ∂P) atTop atTop := by
    let hv : ℕ → Lp ℝ 2 P := fun k ↦
      (hε.memLp (i + (k : ℤ) + 1, j - (k : ℤ) - 1)).toLp
        (ε (i + (k : ℤ) + 1, j - (k : ℤ) - 1))
    have hv_orth : Orthonormal ℝ hv :=
      (orthonormal_toLp_whiteNoise hε).comp (fun k : ℕ ↦ (i + (k : ℤ) + 1, j - (k : ℤ) - 1))
        fun k₁ k₂ h ↦ by have h1 := (Prod.mk.inj h).1; omega
    let A : Lp ℝ 2 P := (1 - θ ^ 2) •
      (memLp_tjostheimField hε hθ1 (i, j - 1)).toLp (tjostheimField θ ε (i, j - 1))
    let BN : ℕ → Lp ℝ 2 P := fun N ↦ (1 - θ ^ 2) • ∑ k ∈ Finset.range N, hv k
    have hint_eq (N : ℕ) :
        (∫ ω, (tjostheimDualNoise θ (tjostheimField θ ε) (i, j) ω -
          (-θ * ε (i, j) ω +
            (1 - θ ^ 2) * ∑ k ∈ Finset.range N,
              ε (i + (k : ℤ) + 1, j - (k : ℤ) - 1) ω)) ^ 2 ∂P) = ‖A - BN N‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hsum_ae : ⇑(∑ k ∈ Finset.range N, hv k) =ᵐ[P] fun ω ↦
          ∑ k ∈ Finset.range N, ε (i + (k : ℤ) + 1, j - (k : ℤ) - 1) ω := by
        have h1 : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range N,
            hv k ω = ε (i + (k : ℤ) + 1, j - (k : ℤ) - 1) ω :=
          (ae_ball_iff (Finset.range N).countable_toSet).mpr fun k _ ↦ (hε.memLp _).coeFn_toLp
        filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range N) hv, h1] with ω hs ht
        exact hs.trans (Finset.sum_congr rfl fun k hk ↦ ht k hk)
      refine integral_congr_ae ?_
      filter_upwards [tjostheimDualNoise_tjostheimField_eq_ae hε hθ1 i j,
        Lp.coeFn_sub A (BN N),
        Lp.coeFn_smul (1 - θ ^ 2) ((memLp_tjostheimField hε hθ1 (i, j - 1)).toLp _),
        (memLp_tjostheimField hε hθ1 (i, j - 1)).coeFn_toLp,
        Lp.coeFn_smul (1 - θ ^ 2) (∑ k ∈ Finset.range N, hv k),
        hsum_ae] with ω hdual hsub hA1 hA2 hB1 hB2
      rw [RCLike.inner_apply, conj_trivial, hdual, hsub, Pi.sub_apply]
      dsimp only [A, BN]
      rw [hA1, Pi.smul_apply, smul_eq_mul, hA2, hB1, Pi.smul_apply, smul_eq_mul, hB2]
      ring
    have hBN_norm (N : ℕ) : ‖BN N‖ = (1 - θ ^ 2) * Real.sqrt N := by
      dsimp only [BN]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1m]
      congr 1
      have hsq : ‖∑ k ∈ Finset.range N, hv k‖ ^ 2 = (N : ℝ) := by
        have hsum_1 : ∑ k ∈ Finset.range N, (1 : ℝ) • hv k = ∑ k ∈ Finset.range N, hv k := by
          simp
        rw [← hsum_1, ← real_inner_self_eq_norm_sq,
          hv_orth.inner_sum (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) (Finset.range N)]
        simp
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    have hBN_atTop : Tendsto (fun N : ℕ ↦ ‖BN N‖ - ‖A‖) atTop atTop := by
      simp_rw [hBN_norm]
      exact Filter.Tendsto.atTop_add
        ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop h1m)
        tendsto_const_nhds
    have hnorm_atTop : Tendsto (fun N : ℕ ↦ ‖A - BN N‖) atTop atTop :=
      tendsto_atTop_mono (fun N ↦ by
        have := norm_sub_norm_le (BN N) A
        rwa [norm_sub_rev] at this) hBN_atTop
    simp_rw [hint_eq]
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hnorm_atTop
  have hcov :
      cov[tjostheimDualNoise θ (tjostheimField θ ε) (i, j), ε (i + 2, j - 2); P] =
        θ * (1 - θ ^ 2) := by
    rw [covariance_tjostheimDualNoise_whiteNoise hε hθ1 i j (i + 2) (j - 2)]
    split_ifs with h1 h2
    · omega
    · have h3 : (i + 2 - i - 1).toNat = 1 := by omega
      rw [h3, pow_one]
    · exfalso; omega
  have hcov_ne :
      cov[tjostheimDualNoise θ (tjostheimField θ ε) (i, j), ε (i + 2, j - 2); P] ≠
        1 - θ ^ 2 := by
    rw [hcov]
    have hθ_lt1 : θ < 1 := (abs_lt.mp hθ1).2
    intro heq
    have : (θ - 1) * (1 - θ ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h <;> linarith
  exact ⟨Ω, mΩ, P, hP, ε, hgp, hind, hlaw, hε, hnot_sum, hdiv, hcov, hcov_ne⟩

/-- Triviality $\overline{\mathrm{span}}_s \tilde\epsilon_{i, s} \cap
\overline{\mathrm{span}}_r \epsilon_{r, j} = \{0\}$ of the intersection of the column dual-noise
span and row white-noise span for $0 < |\theta| < 1$. -/
theorem planarFieldSpan_tjostheimDualNoise_inf_whiteNoise_eq_bot {ε : ℤ × ℤ → Ω → ℝ}
    (hε : IsPlanarWhiteNoise ε 1 P) {θ : ℝ} (hθ0 : 0 < |θ|) (hθ1 : |θ| < 1) (i j : ℤ) :
    planarFieldSpan (tjostheimDualNoise θ (tjostheimField θ ε)) P {q | q.1 = i} ⊓
      planarFieldSpan ε P {q | q.2 = j} = ⊥ := by
  let hεd := isPlanarWhiteNoise_tjostheimDualNoise hε hθ1
  let u : ℤ → Lp ℝ 2 P := fun s ↦
    (hεd.memLp (i, s)).toLp (tjostheimDualNoise θ (tjostheimField θ ε) (i, s))
  let v : ℤ → Lp ℝ 2 P := fun r ↦ (hε.memLp (r, j)).toLp (ε (r, j))
  have hu_orth : Orthonormal ℝ u :=
    (orthonormal_toLp_whiteNoise hεd).comp (fun s ↦ (i, s)) fun s₁ s₂ h ↦ (Prod.mk.inj h).2
  have hv_orth : Orthonormal ℝ v :=
    (orthonormal_toLp_whiteNoise hε).comp (fun r ↦ (r, j)) fun r₁ r₂ h ↦ (Prod.mk.inj h).1
  have hu_span : planarFieldSpan (tjostheimDualNoise θ (tjostheimField θ ε)) P {q | q.1 = i} =
      (Submodule.span ℝ (Set.range u)).topologicalClosure := by
    rw [planarFieldSpan_eq_closure_image hεd.memLp]
    congr 2
    ext f
    constructor
    · rintro ⟨⟨r, s⟩, rfl : r = i, rfl⟩; exact ⟨s, rfl⟩
    · rintro ⟨s, rfl⟩; exact ⟨(i, s), rfl, rfl⟩
  have hv_span : planarFieldSpan ε P {q | q.2 = j} =
      (Submodule.span ℝ (Set.range v)).topologicalClosure := by
    rw [planarFieldSpan_eq_closure_image hε.memLp]
    congr 2
    ext f
    constructor
    · rintro ⟨⟨r, s⟩, rfl : s = j, rfl⟩; exact ⟨r, rfl⟩
    · rintro ⟨r, rfl⟩; exact ⟨(r, j), rfl, rfl⟩
  rw [eq_bot_iff]
  rintro ζ ⟨hζu, hζv⟩
  rw [hu_span] at hζu
  rw [hv_span] at hζv
  have hk_sum := (hasSum_inner_smul_of_mem_closure_span hu_orth hζu).2
  have hc_sum := (hasSum_inner_smul_of_mem_closure_span hv_orth hζv).2
  let k : ℤ → ℝ := fun s ↦ ⟪u s, ζ⟫
  let c : ℤ → ℝ := fun r ↦ ⟪v r, ζ⟫
  have hk_zero_antidiag (n : ℤ) : k (j - n) = 0 := by
    let ρ : ℝ := ⟪u (j - n), v (i - n)⟫
    have heq1 : k (j - n) = c (i - n) * ρ := by
      have hhas := (innerSL ℝ (u (j - n))).hasSum hc_sum
      simp only [innerSL_apply_apply] at hhas
      change k (j - n) = c (i - n) * ρ
      rw [show k (j - n) = ⟪u (j - n), ζ⟫ from rfl, ← hhas.tsum_eq, tsum_eq_single (i - n)]
      · rw [real_inner_smul_right]
      · intro r hr
        have hne : r - i ≠ (j - n) - j := by omega
        rw [real_inner_smul_right,
          inner_toLp_tjostheimDualNoise_whiteNoise_eq_zero_of_ne hε hθ1 hne, mul_zero]
    have heq2 : c (i - n) = k (j - n) * ρ := by
      have hhas := (innerSL ℝ (v (i - n))).hasSum hk_sum
      simp only [innerSL_apply_apply] at hhas
      change c (i - n) = k (j - n) * ρ
      rw [show c (i - n) = ⟪v (i - n), ζ⟫ from rfl, ← hhas.tsum_eq, tsum_eq_single (j - n)]
      · rw [real_inner_smul_right, real_inner_comm (u (j - n)) (v (i - n))]
      · intro s hs
        have hne : (i - n) - i ≠ s - j := by omega
        rw [real_inner_smul_right, real_inner_comm (u s) (v (i - n)),
          inner_toLp_tjostheimDualNoise_whiteNoise_eq_zero_of_ne hε hθ1 hne, mul_zero]
    have hρ_lt : |ρ| < 1 :=
      abs_inner_toLp_tjostheimDualNoise_whiteNoise_lt_one hε hθ0 hθ1 i (j - n) (i - n) j
    have hρ2_lt : ρ ^ 2 < 1 := by
      have : |ρ| ^ 2 < 1 ^ 2 := sq_lt_sq.mpr (by simpa using hρ_lt)
      linarith [sq_abs ρ]
    have hprod : k (j - n) * (1 - ρ ^ 2) = 0 := by
      calc k (j - n) * (1 - ρ ^ 2)
          = k (j - n) - (k (j - n) * ρ) * ρ := by ring
        _ = k (j - n) - c (i - n) * ρ := by rw [← heq2]
        _ = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_right (by linarith)
  have hk_zero (s : ℤ) : ⟪u s, ζ⟫ = 0 := by
    simpa [k] using hk_zero_antidiag (j - s)
  rw [Submodule.mem_bot, ← hk_sum.tsum_eq]
  simp [hk_zero]

/-- For $0 < |\theta| < 1$, every four-way axial innovation intersection of `tjostheimField θ ε`
at $(i, j) \in \mathbb{Z}^2$ is the trivial subspace `⊥`. -/
theorem planarFieldSpan_tjostheimField_axial_innovation_eq_bot {ε : ℤ × ℤ → Ω → ℝ}
    (hε : IsPlanarWhiteNoise ε 1 P) {θ : ℝ} (hθ0 : 0 < |θ|) (hθ1 : |θ| < 1) (i j : ℤ) :
    planarFieldSpan (tjostheimField θ ε) P {q | q.1 ≤ i} ⊓
      (planarFieldSpan (tjostheimField θ ε) P {q | q.1 < i})ᗮ ⊓
      planarFieldSpan (tjostheimField θ ε) P {q | q.2 ≤ j} ⊓
      (planarFieldSpan (tjostheimField θ ε) P {q | q.2 < j})ᗮ = ⊥ := by
  rw [planarFieldSpan_tjostheimField_axial_innovation_eq hε hθ1 i j,
    planarFieldSpan_tjostheimDualNoise_inf_whiteNoise_eq_bot hε hθ0 hθ1 i j]

/-- For $0 < |\theta| < 1$ and unit-variance planar white noise $\epsilon$, `tjostheimField θ ε`
is NOT purely nondeterministic in the sense of Tjøstheim. -/
theorem not_isPlanarPurelyNondeterministic_tjostheimField {ε : ℤ × ℤ → Ω → ℝ}
    (hε : IsPlanarWhiteNoise ε 1 P) {θ : ℝ} (hθ0 : 0 < |θ|) (hθ1 : |θ| < 1) :
    ¬ IsPlanarPurelyNondeterministic (tjostheimField θ ε) P := by
  intro hpnd
  have hbot : planarFieldSpan (tjostheimField θ ε) P Set.univ = ⊥ := by
    rw [hpnd.2]
    have hsup : (⨆ p : ℤ × ℤ,
        planarFieldSpan (tjostheimField θ ε) P {q | q.1 ≤ p.1} ⊓
          (planarFieldSpan (tjostheimField θ ε) P {q | q.1 < p.1})ᗮ ⊓
          planarFieldSpan (tjostheimField θ ε) P {q | q.2 ≤ p.2} ⊓
          (planarFieldSpan (tjostheimField θ ε) P {q | q.2 < p.2})ᗮ) = ⊥ := by
      simp_rw [fun p : ℤ × ℤ ↦
        planarFieldSpan_tjostheimField_axial_innovation_eq_bot hε hθ0 hθ1 p.1 p.2]
      exact iSup_bot
    rw [hsup]
    exact le_antisymm
      (Submodule.topologicalClosure_minimal _ le_rfl (by simp))
      (Submodule.le_topologicalClosure _)
  let x₀ : Lp ℝ 2 P :=
    (memLp_tjostheimField hε hθ1 (0, 0)).toLp (tjostheimField θ ε (0, 0))
  have hx₀_mem : x₀ ∈ planarFieldSpan (tjostheimField θ ε) P Set.univ :=
    mem_planarFieldSpan (Set.mem_univ (0, 0)) (memLp_tjostheimField hε hθ1 (0, 0))
  rw [hbot, Submodule.mem_bot] at hx₀_mem
  have hinner0 : ⟪x₀, x₀⟫ = 0 := by simp [hx₀_mem]
  have hinner_pos : 0 < ⟪x₀, x₀⟫ := by
    rw [inner_toLp_tjostheimField hε hθ1 (0, 0) (0, 0)]
    simp only [sub_self, add_zero, ↓reduceIte, Int.natAbs_zero, pow_zero]
    have h1m : 0 < 1 - θ ^ 2 := by
      have : |θ| ^ 2 < 1 ^ 2 := sq_lt_sq.mpr (by simpa using hθ1)
      linarith [sq_abs θ]
    exact div_pos one_pos h1m
  exact hinner_pos.ne' hinner0

/-- Complete Gaussian counterexample to Tjøstheim's sufficient condition for pure nondeterminism:
for every $\theta \in \mathbb{R}$ with $0 < |\theta| < 1$, there exist a probability space
$(\Omega, P)$, an i.i.d. $\mathcal{N}(0, 1)$ Gaussian planar white noise $\epsilon$, and a
centered wide-sense stationary Gaussian field $X$ satisfying
$X_{i-1, j} = \theta X_{i, j-1} + \epsilon_{i, j}$ almost everywhere, whose spectral density
`tjostheimSpectralDensity θ` is continuous and strictly positive everywhere on $\mathbb{R}^2$,
while `¬ IsPlanarPurelyNondeterministic X P`. -/
theorem exists_gaussian_tjostheim_counterexample {θ : ℝ} (hθ0 : 0 < |θ|) (hθ1 : |θ| < 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ε X : ℤ × ℤ → Ω → ℝ),
      IsGaussianProcess ε P ∧
        iIndepFun ε P ∧
        (∀ p, P.map (ε p) = gaussianReal 0 1) ∧
        IsPlanarWhiteNoise ε 1 P ∧
        IsGaussianProcess X P ∧
        IsPlanarStationary X P ∧
        (∀ i j, ∀ᵐ ω ∂P, X (i - 1, j) ω = θ * X (i, j - 1) ω + ε (i, j) ω) ∧
        HasPlanarSpectralDensity X (tjostheimSpectralDensity θ) P ∧
        Continuous (tjostheimSpectralDensity θ) ∧
        (∀ ν, 0 < tjostheimSpectralDensity θ ν) ∧
        ¬ IsPlanarPurelyNondeterministic X P := by
  obtain ⟨Ω, mΩ, P, hP, ε, _, hgp, hind, hlaw, hε, _⟩ := exists_gaussian_planarWhiteNoise
  exact ⟨Ω, mΩ, P, hP, ε, tjostheimField θ ε, hgp, hind, hlaw, hε,
    isGaussianProcess_tjostheimField hgp hε hθ1,
    isPlanarStationary_tjostheimField hε hθ1,
    tjostheimField_ar_eq hε hθ1,
    hasPlanarSpectralDensity_tjostheimField hε hθ1,
    continuous_tjostheimSpectralDensity hθ1,
    tjostheimSpectralDensity_pos hθ1,
    not_isPlanarPurelyNondeterministic_tjostheimField hε hθ0 hθ1⟩

end CounterexampleProof

end Papers.arxiv_2402_01563
