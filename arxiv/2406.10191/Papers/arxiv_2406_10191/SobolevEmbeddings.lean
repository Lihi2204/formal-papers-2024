module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaogan Mensah, "Sobolev spaces of
   vector-valued functions on compact groups", arXiv:2406.10191v1 (2024-06-14),
   https://arxiv.org/abs/2406.10191v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2406_10191.SobolevSpace

import PaperLib.RepresentationTheory.Compact.BurnsideBrauer.Embedding
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.PSeries
import TauCeti.RepresentationTheory.Compact.PeterWeyl

/-!
# Continuous and Lebesgue Sobolev Embeddings for Vector-Valued Functions on Compact Groups

This module formalizes Lemmas 3.4–3.6, Theorem 3.7, Lemma 3.8, and Theorem 3.9 in Section 3 of
Yaogan Mensah, *"Sobolev spaces of vector-valued functions on
compact groups"* (`arXiv:2406.10191v1`, 2024-06-14):

1. **Continuity of matrix coefficients (Lemma 3.4)**:
   `exists_nhds_norm_inner_rep_sub_lt` and `exists_nhds_dist_matrixCoeffFn_lt`.
2. **Supercritical continuity and $L^\infty$ estimate (Lemmas 3.5–3.6)**:
   when $\sum_{\sigma \in \widehat{G}} d_\sigma^3 / (1 + \gamma(\sigma)^2)^s < \infty$, every
   $f \in H_\gamma^s(G, E)$ has a continuous representative `sobolevContinuousRep hsum f` in
   $C(G, E)$ (`exists_continuous_ae_eq_of_mem_sobolev`) satisfying the uniform bound
   $\sup_{x \in G} \|f(x)\|_E \le C(\gamma, s)\|f\|_{H_\gamma^s}$ with
   $C(\gamma, s) = \bigl(\sum_{\sigma \in \widehat{G}} d_\sigma^3 /
   (1 + \gamma(\sigma)^2)^s\bigr)^{1/2}$ (`bddAbove_range_norm_sobolevContinuousRep`,
   `iSup_norm_sobolevContinuousRep_eq_norm`, `sSup_range_norm_sobolevContinuousRep_eq_norm`,
   `iSup_norm_sobolevContinuousRep_le`, `sSup_range_norm_sobolevContinuousRep_le`,
   `exists_const_sup_norm_le_sobolev`).
3. **Supercritical embedding into $C(G, E)$ (Theorem 3.7)**:
   `sobolevToContinuous`, `norm_sobolevToContinuous_le`, `sobolevToContinuous_injective`.
4. **Block $\ell^p$–$\ell^q$ comparison on $d_\sigma \times d_\sigma$ blocks (Lemma 3.8)**:
`block_schatten_norm_rpow_le`.
5. **Subcritical embedding into $L^{\alpha'}(G, E)$ (Theorem 3.9)**:
   for $t > s > 0$ and
   $\sum_{\sigma \in \widehat{G}} d_\sigma^3 / (1 + \gamma(\sigma)^2)^t < \infty$:
   * `memSchattenSpace_subcritical_of_sobolev` and `schattenNorm_subcritical_le_sobolev`: for any
     complex Banach space $E$, $\widehat{f} \in \mathscr{S}_\alpha(\widehat{G}, E)$ with
     $\alpha = 2t/(s + t)$ and $\|\widehat{f}\|_{\mathscr{S}_\alpha} \le
     \bigl(\sum_{\sigma \in \widehat{G}} d_\sigma^3 /
     (1 + \gamma(\sigma)^2)^t\bigr)^{\frac{s}{2t}} \|f\|_{H_\gamma^s}$.
   * `norm_toLp_subcritical_le_sobolev`, `fact_one_le_subcriticalExp`,
     `sobolevToSubcriticalLpHilbert`, and `norm_sobolevToSubcriticalLpHilbert_le`: when $E$ is a
     complex Hilbert space and $\alpha' = 2t/(t - s)$, $H_\gamma^s(G, E) \hookrightarrow
     L^{\alpha'}(G, E)$ with $\|f\|_{L^{\alpha'}} \le \bigl(\sum_{\sigma \in \widehat{G}}
     d_\sigma^3 / (1 + \gamma(\sigma)^2)^t\bigr)^{\frac{s}{2t}} \|f\|_{H_\gamma^s}$.
     (See `Papers/arxiv_2406_10191/Counterexamples.lean` and `README.md#formalization-notes`
     for counterexamples showing that the $L^{\alpha'}$ embedding can fail for general Banach
     spaces lacking Fourier type $\alpha$.)
6. **Non-abelian infinite-dimensional intended-domain witness**: `su2_hilbert_sobolev_nonvacuous`,
   exhibiting non-zero functions on $G = SU(2)$ valued in the infinite-dimensional complex Hilbert
   space $E = \ell^2(\mathbb{N}, \mathbb{C})$ jointly satisfying the completeness, monotonicity,
   $L^2$, supercritical $C(G, E)$, and subcritical $L^4(G, E)$ embeddings.

## Main declarations

* `Papers.arxiv_2406_10191.exists_nhds_norm_inner_rep_sub_lt`,
  `Papers.arxiv_2406_10191.exists_nhds_dist_matrixCoeffFn_lt`: neighborhood continuity of
  matrix coefficients (Lemma 3.4).
* `Papers.arxiv_2406_10191.memSchattenSpace_one_of_sobolev`,
  `Papers.arxiv_2406_10191.sobolevContinuousRep`,
  `Papers.arxiv_2406_10191.sobolevContinuousRep_ae_eq`,
  `Papers.arxiv_2406_10191.exists_continuous_ae_eq_of_mem_sobolev`: continuity of
  $H_\gamma^s(G, E)$ functions in the supercritical regime (Lemma 3.5).
* `Papers.arxiv_2406_10191.sobolevSupConst`,
  `Papers.arxiv_2406_10191.bddAbove_range_norm_sobolevContinuousRep`,
  `Papers.arxiv_2406_10191.iSup_norm_sobolevContinuousRep_eq_norm`,
  `Papers.arxiv_2406_10191.sSup_range_norm_sobolevContinuousRep_eq_norm`,
  `Papers.arxiv_2406_10191.norm_sobolevContinuousRep_le`,
  `Papers.arxiv_2406_10191.iSup_norm_sobolevContinuousRep_le`,
  `Papers.arxiv_2406_10191.sSup_range_norm_sobolevContinuousRep_le`,
  `Papers.arxiv_2406_10191.exists_const_sup_norm_le_sobolev`: uniform $C(G, E)$ norm bound
  (Lemma 3.6).
* `Papers.arxiv_2406_10191.sobolevToContinuous`,
  `Papers.arxiv_2406_10191.norm_sobolevToContinuous_le`,
  `Papers.arxiv_2406_10191.sobolevToContinuous_injective`,
  `Papers.arxiv_2406_10191.sobolevToL2OfSummable`,
  `Papers.arxiv_2406_10191.norm_sobolevToL2OfSummable_le`: continuous embedding
  $H_\gamma^s(G, E) \hookrightarrow C(G, E)$ and $L^2(G, E)$ consequence (Theorem 3.7 and
  Theorem 3.3 for general Banach spaces under supercritical summability).
* `Papers.arxiv_2406_10191.block_schatten_norm_rpow_le`: block $\ell^p$–$\ell^q$ comparison
  for sesquilinear families (Lemma 3.8).
* `Papers.arxiv_2406_10191.memSchattenSpace_subcritical_of_sobolev`,
  `Papers.arxiv_2406_10191.schattenNorm_subcritical_le_sobolev`,
  `Papers.arxiv_2406_10191.memLp_subcritical_of_sobolev`,
  `Papers.arxiv_2406_10191.eLpNorm_subcritical_le_sobolev`,
  `Papers.arxiv_2406_10191.norm_toLp_subcritical_le_sobolev`,
  `Papers.arxiv_2406_10191.fact_one_le_subcriticalExp`,
  `Papers.arxiv_2406_10191.sobolevToSubcriticalLpHilbert`,
  `Papers.arxiv_2406_10191.norm_sobolevToSubcriticalLpHilbert_le`: subcritical
  $\mathscr{S}_\alpha$ bound and $H_\gamma^s(G, E) \hookrightarrow L^{\alpha'}(G, E)$
  embedding (Theorem 3.9).
* `Papers.arxiv_2406_10191.su2_hilbert_sobolev_nonvacuous`: joint non-vacuity witness on
  $SU(2)$ and $\ell^2(\mathbb{N}, \mathbb{C})$.

## Source correspondence

* Section 3 of `arXiv:2406.10191v1`:
  * Theorem 3.3 (`main.tex:171-182`, general Banach case under supercritical summability):
    `sobolevToL2OfSummable`, `norm_sobolevToL2OfSummable_le`.
  * Lemma 3.4 (`\label{Strong}`, `main.tex:184-198`): `exists_nhds_norm_inner_rep_sub_lt`,
    `exists_nhds_dist_matrixCoeffFn_lt`.
  * Lemma 3.5 (`\label{bound}`, `main.tex:199-219`): `memSchattenSpace_one_of_sobolev`,
    `sobolevContinuousRep`, `sobolevContinuousRep_ae_eq`,
    `exists_continuous_ae_eq_of_mem_sobolev`.
  * Lemma 3.6 (`\label{bound}`, `main.tex:221-244`): `sobolevSupConst`,
    `bddAbove_range_norm_sobolevContinuousRep`, `iSup_norm_sobolevContinuousRep_eq_norm`,
    `sSup_range_norm_sobolevContinuousRep_eq_norm`, `norm_sobolevContinuousRep_le`,
    `iSup_norm_sobolevContinuousRep_le`, `sSup_range_norm_sobolevContinuousRep_le`,
    `exists_const_sup_norm_le_sobolev`.
  * Theorem 3.7 (`main.tex:246-251`): `sobolevToContinuous`, `norm_sobolevToContinuous_le`,
    `sobolevToContinuous_injective`.
  * Lemma 3.8 (`\label{douzoa}`, `main.tex:253-259`): `block_schatten_norm_rpow_le`.
  * Theorem 3.9 (`main.tex:260-299`): `memSchattenSpace_subcritical_of_sobolev`,
    `schattenNorm_subcritical_le_sobolev`, `memLp_subcritical_of_sobolev`,
    `eLpNorm_subcritical_le_sobolev`, `norm_toLp_subcritical_le_sobolev`,
    `fact_one_le_subcriticalExp`, `sobolevToSubcriticalLpHilbert`,
    `norm_sobolevToSubcriticalLpHilbert_le`.

## Formalization Notes

* Theorem 3.9 (`main.tex:260-299`) of `arXiv:2406.10191v1` invokes the constant-$1$ inverse
  Hausdorff–Young inequality $\|f\|_{L^{\alpha'}} \le \|\widehat{f}\|_{\mathscr{S}_\alpha}$ for
  an arbitrary complex Banach space $E$, whereas for general Banach spaces $E$ the inverse
  Hausdorff–Young inequality requires Fourier type $\alpha$ (with $E$ a complex Hilbert space
  having Fourier type $2 \ge \alpha$ and constant $1$). For arbitrary complex Banach spaces $E$,
  the proof unconditionally yields $\widehat{f} \in \mathscr{S}_\alpha(\widehat{G}, E)$ with the
  stated norm bound, and yields $H_\gamma^s(G, E) \hookrightarrow L^{\alpha'}(G, E)$ whenever $E$
  is a complex Hilbert space. See `Papers/arxiv_2406_10191/Counterexamples.lean` and
  `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2406_10191

open CompactGroupHarmonic

/-! ### Continuity of matrix coefficients (Lemma 3.4) -/

section MatrixCoeffContinuity

/-- Neighborhood oscillation bound for matrix entries of a strongly continuous representation
`σ : G → H →L[ℂ] H` with unit target vector `η : H`. -/
theorem exists_nhds_norm_inner_rep_sub_lt {G H : Type*} [TopologicalSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : G → H →L[ℂ] H) (hcont : ∀ v : H, Continuous fun x ↦ σ x v)
    (ξ : H) {η : H} (hη : ‖η‖ = 1) (a : G) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 a, ∀ x ∈ U, ‖⟪σ x ξ, η⟫_ℂ - ⟪σ a ξ, η⟫_ℂ‖ < ε := by
  refine ⟨(fun x ↦ σ x ξ) ⁻¹' Metric.ball (σ a ξ) ε, ?_, fun x hx ↦ ?_⟩
  · exact (hcont ξ).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (σ a ξ) hε)
  · rw [← inner_sub_left]
    calc ‖⟪σ x ξ - σ a ξ, η⟫_ℂ‖
        ≤ ‖σ x ξ - σ a ξ‖ * ‖η‖ := norm_inner_le_norm (σ x ξ - σ a ξ) η
      _ = ‖σ x ξ - σ a ξ‖ := by rw [hη, mul_one]
      _ < ε := by simpa [dist_eq_norm] using Metric.mem_ball.mp hx

/-- Neighborhood oscillation bound for matrix coefficients $u_{i,j}^\sigma$ of
`σ : UnitaryDual G`. -/
theorem exists_nhds_dist_matrixCoeffFn_lt {G : Type*} [Group G] [TopologicalSpace G]
    (σ : UnitaryDual G) (i j : Fin (repDim σ)) (a : G) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 a, ∀ x ∈ U, ‖matrixCoeffFn σ i j x - matrixCoeffFn σ i j a‖ < ε := by
  simpa only [matrixCoeffFn_apply] using
    exists_nhds_norm_inner_rep_sub_lt (repModel σ).rep
      (fun v ↦ (repModel σ).continuous_rep.clm_apply continuous_const)
      (repBasis σ i) ((repBasis σ).norm_eq_one j) a hε

end MatrixCoeffContinuity

/-! ### Supercritical continuity, uniform bound, and $C(G, E)$ embedding (Lemmas 3.5–3.6,
Theorem 3.7) -/

section SupercriticalContinuous

section SupConst

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Supercritical embedding constant
$C(\gamma, s) = \left(\sum_{\sigma \in \widehat{G}}
\frac{d_\sigma^3}{(1 + \gamma(\sigma)^2)^s}\right)^{1/2}$. -/
noncomputable def sobolevSupConst (γ : UnitaryDual G → ℝ) (s : ℝ) : ℝ :=
  (∑' σ : UnitaryDual G, (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s) ^ (1 / 2 : ℝ)

/-- Unfolding identity for `sobolevSupConst`. -/
theorem sobolevSupConst_def (γ : UnitaryDual G → ℝ) (s : ℝ) :
    sobolevSupConst γ s =
      (∑' σ : UnitaryDual G, (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s) ^ (1 / 2 : ℝ) :=
  (rfl)

/-- Nonnegativity of `sobolevSupConst`. -/
theorem sobolevSupConst_nonneg (γ : UnitaryDual G → ℝ) (s : ℝ) :
    0 ≤ sobolevSupConst γ s :=
  Real.rpow_nonneg (tsum_nonneg fun σ ↦ div_nonneg (pow_nonneg (Nat.cast_nonneg _) 3)
    (Real.rpow_nonneg (by positivity) _)) _

end SupConst

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {γ : UnitaryDual G → ℝ} {s : ℝ}

private lemma unweight_sobolevToSchatten (f : SobolevSpace G E γ s) :
    sobolevWeight γ (-s) (sobolevToSchatten f).toSesq = fourierTransformLp f.toLp := by
  rw [sobolevToSchatten_toSesq, sobolevWeight_add_exp, neg_add_cancel, sobolevWeight_zero_exp]

private lemma norm_fourierTransformLp_schatten_eq (f : SobolevSpace G E γ s)
    {α : ℝ} (hα : 0 < α)
    (hmem : MemSchattenSpace (ENNReal.ofReal α) (fourierTransformLp f.toLp)) :
    ‖(⟨fourierTransformLp f.toLp,
        (memSchattenSpace_iff_memSchattenSeq (ENNReal.ofReal α)
          (fourierTransformLp f.toLp)).1 hmem⟩ :
        SchattenSpace G E (ENNReal.ofReal α))‖ =
      (∑' σ : UnitaryDual G, (repDim σ : ℝ) *
        ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
          ‖sobolevWeight γ (-s) (sobolevToSchatten f).toSesq σ
            (repBasis σ j) (repBasis σ i)‖ ^ α) ^ (1 / α) := by
  rw [schattenNorm_ofReal_eq hα]
  congr 1; refine tsum_congr fun σ ↦ ?_
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [unweight_sobolevToSchatten]

/-- Membership of $\widehat{f}$ in $\mathscr{S}_1(\widehat{G}, E)$ for $f \in H_\gamma^s(G, E)$
whenever $\sum_{\sigma \in \widehat{G}} d_\sigma^3 / (1 + \gamma(\sigma)^2)^s < \infty$. -/
theorem memSchattenSpace_one_of_sobolev
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s)
    (f : SobolevSpace G E γ s) :
    MemSchattenSpace 1 (fourierTransformLp f.toLp) := by
  have hp2 : (2 : ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  obtain ⟨hmem, -⟩ := memSchattenSpace_unweight_and_norm_le (α := 1) zero_lt_one one_le_two
    hp2 (by norm_num) (by ring) hsum (sobolevToSchatten f)
  rwa [ENNReal.ofReal_one, unweight_sobolevToSchatten] at hmem

/-- Supercritical $\mathscr{S}_1$ norm bound for $f \in H_\gamma^s(G, E)$. -/
theorem schattenOne_norm_le_sobolev
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s)
    (f : SobolevSpace G E γ s) :
    ‖(⟨fourierTransformLp f.toLp,
        (memSchattenSpace_iff_memSchattenSeq 1 (fourierTransformLp f.toLp)).1
          (memSchattenSpace_one_of_sobolev hsum f)⟩ :
        SchattenSpace G E 1)‖ ≤
      sobolevSupConst γ s * ‖f‖ := by
  have hp2 : (2 : ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  obtain ⟨-, hle⟩ := memSchattenSpace_unweight_and_norm_le (α := 1) zero_lt_one one_le_two
    hp2 (by norm_num) (by ring) hsum (sobolevToSchatten f)
  rw [schattenNorm_eq one_ne_zero ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one]
  have heq : (∑' σ : UnitaryDual G, (repDim σ : ℝ) *
        ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
          ‖fourierTransformLp f.toLp σ (repBasis σ j) (repBasis σ i)‖ ^ (1 : ℝ)) ^
          (1 / (1 : ℝ)) =
      (∑' σ : UnitaryDual G, (repDim σ : ℝ) *
        ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
          ‖sobolevWeight γ (-s) (sobolevToSchatten f).toSesq σ
            (repBasis σ j) (repBasis σ i)‖ ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) := by
    congr 1; refine tsum_congr fun σ ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [unweight_sobolevToSchatten]
  rw [heq]
  have hexp : (1 : ℝ) / 1 - 1 / 2 = 1 / 2 := by norm_num
  have hfnorm : ‖sobolevToSchatten f‖ = ‖f‖ := sobolevToSchatten.norm_map f
  rw [hexp, hfnorm] at hle
  exact hle

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
private lemma summable_singleMode_of_memSchattenOne (φ : SchattenSpace G E 1) :
    Summable fun σ : UnitaryDual G ↦ fourierInversionSum {σ} φ.toSesq := by
  let _ : CompleteSpace C(G, E) :=
    (ContinuousMap.isometryEquivBoundedOfCompact G E).completeSpace_iff.2 inferInstance
  have hφ_sum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) *
      ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
        ‖φ.toSesq σ (repBasis σ j) (repBasis σ i)‖ :=
    (memSchattenSpace_one_iff φ.toSesq).1 φ.mem_schatten
  refine Summable.of_norm_bounded hφ_sum fun σ ↦ ?_
  simpa using norm_fourierInversionSum_le {σ} φ.toSesq

private lemma fourierTransformFun_tsum_singleMode
    (φ : SchattenSpace G E 1) (σ₀ : UnitaryDual G) (ξ η : repSpace σ₀) :
    fourierTransformFun
      ((∑' σ : UnitaryDual G, fourierInversionSum {σ} φ.toSesq : C(G, E)) : G → E) σ₀ ξ η =
      φ.toSesq σ₀ ξ η := by
  classical
  let _ : CompleteSpace C(G, E) :=
    (ContinuousMap.isometryEquivBoundedOfCompact G E).completeSpace_iff.2 inferInstance
  let g : C(G, E) := ∑' σ : UnitaryDual G, fourierInversionSum {σ} φ.toSesq
  let L : C(G, E) →L[ℂ] E := LinearMap.mkContinuous
    { toFun := fun f ↦ fourierTransformFun f σ₀ ξ η
      map_add' := fun f₁ f₂ ↦ fourierTransformFun_add
        (TauCeti.integrable_continuousMap G f₁) (TauCeti.integrable_continuousMap G f₂) σ₀ ξ η
      map_smul' := fun c f ↦ fourierTransformFun_smul c f σ₀ ξ η }
    (‖ξ‖ * ‖η‖) fun f ↦ by
      refine (norm_fourierTransformFun_le (TauCeti.integrable_continuousMap G f) σ₀ ξ η).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg ξ) (norm_nonneg η))
      have hint_le : ∫ x : G, ‖f x‖ ∂TauCeti.haarProb G ≤
          ∫ _ : G, ‖f‖ ∂TauCeti.haarProb G :=
        MeasureTheory.integral_mono (TauCeti.integrable_continuousMap G f).norm
          (MeasureTheory.integrable_const ‖f‖) fun x ↦ f.norm_coe_le_norm x
      simpa using hint_le
  have htend_g : Tendsto (fun S : Finset (UnitaryDual G) ↦
      fourierInversionSum S φ.toSesq) atTop (𝓝 g) := by
    have hsum_eq : (fun S : Finset (UnitaryDual G) ↦
        ∑ σ ∈ S, fourierInversionSum {σ} φ.toSesq) =
        fun S : Finset (UnitaryDual G) ↦ fourierInversionSum S φ.toSesq := by
      ext S x; simp [fourierInversionSum_apply]
    simpa [HasSum, hsum_eq, g] using (summable_singleMode_of_memSchattenOne φ).hasSum
  have htend_L := (L.continuous.tendsto g).comp htend_g
  have hevent : ∀ᶠ S : Finset (UnitaryDual G) in atTop,
      fourierTransformFun (fourierInversionSum S φ.toSesq) σ₀ ξ η = φ.toSesq σ₀ ξ η := by
    refine Filter.eventually_atTop.2 ⟨{σ₀}, fun S hS ↦ ?_⟩
    rw [fourierTransformFun_fourierInversionSum S φ.toSesq σ₀ ξ η,
      ite_eq_left (hS (Finset.mem_singleton_self σ₀))]
  exact tendsto_nhds_unique htend_L
    (tendsto_const_nhds.congr' (hevent.mono fun _ hx ↦ hx.symm))

/-- Continuous representative in $C(G, E)$ of $f \in H_\gamma^s(G, E)$ when
$\sum_{\sigma \in \widehat{G}} d_\sigma^3 / (1 + \gamma(\sigma)^2)^s < \infty$. -/
noncomputable def sobolevContinuousRep
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s)
    (f : SobolevSpace G E γ s) : C(G, E) :=
  ∑' σ : UnitaryDual G, fourierInversionSum {σ}
    (⟨fourierTransformLp f.toLp,
        (memSchattenSpace_iff_memSchattenSeq 1 (fourierTransformLp f.toLp)).1
          (memSchattenSpace_one_of_sobolev hsum f)⟩ :
      SchattenSpace G E 1).toSesq

/-- Continuity of `sobolevContinuousRep hsum f`. -/
@[fun_prop]
theorem continuous_sobolevContinuousRep
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s)
    (f : SobolevSpace G E γ s) :
    Continuous (sobolevContinuousRep hsum f) :=
  (sobolevContinuousRep hsum f).continuous

/-- Fourier coefficient identity for `sobolevContinuousRep`. -/
theorem fourierTransformFun_sobolevContinuousRep
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s)
    (f : SobolevSpace G E γ s) (σ : UnitaryDual G) (ξ η : repSpace σ) :
    fourierTransformFun (sobolevContinuousRep hsum f) σ ξ η =
      fourierTransformLp f.toLp σ ξ η :=
  fourierTransformFun_tsum_singleMode
    (⟨fourierTransformLp f.toLp,
        (memSchattenSpace_iff_memSchattenSeq 1 (fourierTransformLp f.toLp)).1
          (memSchattenSpace_one_of_sobolev hsum f)⟩ :
      SchattenSpace G E 1)
    σ ξ η

/-- Almost-everywhere equality `(sobolevContinuousRep hsum f : G → E) =ᵐ[haarProb G] f.toLp`. -/
theorem sobolevContinuousRep_ae_eq
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s)
    (f : SobolevSpace G E γ s) :
    (sobolevContinuousRep hsum f : G → E) =ᵐ[TauCeti.haarProb G] f.toLp := by
  have hg_int : MeasureTheory.Integrable (sobolevContinuousRep hsum f : G → E)
      (TauCeti.haarProb G) :=
    TauCeti.integrable_continuousMap G _
  have hf_int : MeasureTheory.Integrable (f.toLp : G → E) (TauCeti.haarProb G) :=
    (MeasureTheory.Lp.memLp f.toLp).integrable one_le_two
  refine (sub_ae_eq_zero _ _).1
    (ae_eq_zero_of_fourierTransformFun_eq_zero (hg_int.sub hf_int) fun σ ξ η ↦ ?_)
  rw [fourierTransformFun_sub hg_int hf_int σ ξ η,
    fourierTransformFun_sobolevContinuousRep hsum f σ ξ η, ← fourierTransformLp_apply, sub_self]

/-- Existence of a continuous representative $g \in C(G, E)$ equal to $f$ almost everywhere under
supercritical weight summability. -/
theorem exists_continuous_ae_eq_of_mem_sobolev
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s)
    (f : SobolevSpace G E γ s) :
    ∃ g : C(G, E), (g : G → E) =ᵐ[TauCeti.haarProb G] f.toLp :=
  ⟨sobolevContinuousRep hsum f, sobolevContinuousRep_ae_eq hsum f⟩

/-- Uniform norm bound `‖sobolevContinuousRep hsum f‖ ≤ sobolevSupConst γ s * ‖f‖`. -/
theorem norm_sobolevContinuousRep_le
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s)
    (f : SobolevSpace G E γ s) :
    ‖sobolevContinuousRep hsum f‖ ≤ sobolevSupConst γ s * ‖f‖ := by
  let φ : SchattenSpace G E 1 :=
    ⟨fourierTransformLp f.toLp,
      (memSchattenSpace_iff_memSchattenSeq 1 (fourierTransformLp f.toLp)).1
        (memSchattenSpace_one_of_sobolev hsum f)⟩
  have hφ_sum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) *
      ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
        ‖φ.toSesq σ (repBasis σ j) (repBasis σ i)‖ :=
    (memSchattenSpace_one_iff φ.toSesq).1 φ.mem_schatten
  have htsum_bound : ‖sobolevContinuousRep hsum f‖ ≤ ‖φ‖ := by
    refine (tsum_of_norm_bounded hφ_sum.hasSum fun σ ↦ ?_).trans_eq ?_
    · simpa [φ, sobolevContinuousRep] using norm_fourierInversionSum_le {σ} φ.toSesq
    · have hφ_norm := schattenNorm_eq one_ne_zero ENNReal.one_ne_top φ
      simpa only [ENNReal.toReal_one, Real.rpow_one, div_one] using hφ_norm.symm
  exact htsum_bound.trans (schattenOne_norm_le_sobolev hsum f)

/-- Pointwise norm estimate `‖sobolevContinuousRep hsum f x‖ ≤ sobolevSupConst γ s * ‖f‖`. -/
theorem norm_sobolevContinuousRep_apply_le
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s)
    (f : SobolevSpace G E γ s) (x : G) :
    ‖sobolevContinuousRep hsum f x‖ ≤ sobolevSupConst γ s * ‖f‖ :=
  ((sobolevContinuousRep hsum f).norm_coe_le_norm x).trans (norm_sobolevContinuousRep_le hsum f)

/-- Boundedness above of `{‖sobolevContinuousRep hsum f x‖ | x ∈ G}`, guaranteeing that the
supremum over $G$ is well-defined and finite. -/
theorem bddAbove_range_norm_sobolevContinuousRep
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s)
    (f : SobolevSpace G E γ s) :
    BddAbove (Set.range fun x : G ↦ ‖sobolevContinuousRep hsum f x‖) :=
  ⟨‖sobolevContinuousRep hsum f‖,
    Set.forall_mem_range.2 (sobolevContinuousRep hsum f).norm_coe_le_norm⟩

/-- Identification of the supremum $\sup_{x \in G} \|f(x)\|_E$ with the $C(G, E)$ norm of
`sobolevContinuousRep hsum f`. -/
theorem iSup_norm_sobolevContinuousRep_eq_norm
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s)
    (f : SobolevSpace G E γ s) :
    (⨆ x : G, ‖sobolevContinuousRep hsum f x‖) = ‖sobolevContinuousRep hsum f‖ := by
  refine le_antisymm (ciSup_le (sobolevContinuousRep hsum f).norm_coe_le_norm) ?_
  refine (ContinuousMap.norm_le _ (Real.iSup_nonneg fun x ↦ norm_nonneg _)).2 fun x ↦ ?_
  exact le_ciSup (bddAbove_range_norm_sobolevContinuousRep hsum f) x

/-- Identification of `sSup {r : ℝ | ∃ x : G, ‖sobolevContinuousRep hsum f x‖ = r}` with the
$C(G, E)$ norm of `sobolevContinuousRep hsum f`. -/
theorem sSup_range_norm_sobolevContinuousRep_eq_norm
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s)
    (f : SobolevSpace G E γ s) :
    sSup {r : ℝ | ∃ x : G, ‖sobolevContinuousRep hsum f x‖ = r} =
      ‖sobolevContinuousRep hsum f‖ :=
  iSup_norm_sobolevContinuousRep_eq_norm hsum f

/-- Supremum norm bound
$\sup_{x \in G} \|f(x)\|_E \le C(\gamma, s)\|f\|_{H_\gamma^s}$ for the continuous representative
of $f \in H_\gamma^s(G, E)$. -/
theorem iSup_norm_sobolevContinuousRep_le
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s)
    (f : SobolevSpace G E γ s) :
    ⨆ x : G, ‖sobolevContinuousRep hsum f x‖ ≤ sobolevSupConst γ s * ‖f‖ :=
  ciSup_le fun x ↦ norm_sobolevContinuousRep_apply_le hsum f x

/-- Set-supremum norm bound
$\sup \{ \|f(x)\|_E : x \in G \} \le C(\gamma, s)\|f\|_{H_\gamma^s}$. -/
theorem sSup_range_norm_sobolevContinuousRep_le
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s)
    (f : SobolevSpace G E γ s) :
    sSup {r : ℝ | ∃ x : G, ‖sobolevContinuousRep hsum f x‖ = r} ≤
      sobolevSupConst γ s * ‖f‖ :=
  iSup_norm_sobolevContinuousRep_le hsum f

/-- Existence of a constant $C(\gamma, s) \ge 0$ depending only on $\gamma$ and $s$ such that
$\sup_{x \in G} \|f(x)\|_E \le C(\gamma, s)\|f\|_{H_\gamma^s}$ for every
$f \in H_\gamma^s(G, E)$. -/
theorem exists_const_sup_norm_le_sobolev
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : SobolevSpace G E γ s,
      ⨆ x : G, ‖sobolevContinuousRep hsum f x‖ ≤ C * ‖f‖ :=
  ⟨sobolevSupConst γ s, sobolevSupConst_nonneg γ s,
    fun f ↦ iSup_norm_sobolevContinuousRep_le hsum f⟩

/-- Additivity of `sobolevContinuousRep`. -/
@[simp]
theorem sobolevContinuousRep_add
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s)
    (f₁ f₂ : SobolevSpace G E γ s) :
    sobolevContinuousRep hsum (f₁ + f₂) =
      sobolevContinuousRep hsum f₁ + sobolevContinuousRep hsum f₂ := by
  let φ₁ : SchattenSpace G E 1 :=
    ⟨fourierTransformLp f₁.toLp,
      (memSchattenSpace_iff_memSchattenSeq 1 (fourierTransformLp f₁.toLp)).1
        (memSchattenSpace_one_of_sobolev hsum f₁)⟩
  let φ₂ : SchattenSpace G E 1 :=
    ⟨fourierTransformLp f₂.toLp,
      (memSchattenSpace_iff_memSchattenSeq 1 (fourierTransformLp f₂.toLp)).1
        (memSchattenSpace_one_of_sobolev hsum f₂)⟩
  have hterm : (fun σ : UnitaryDual G ↦ fourierInversionSum {σ}
      (fourierTransformLp (f₁ + f₂).toLp)) =
      (fun σ : UnitaryDual G ↦ fourierInversionSum {σ} φ₁.toSesq) +
      (fun σ : UnitaryDual G ↦ fourierInversionSum {σ} φ₂.toSesq) := by
    ext σ x
    simp [φ₁, φ₂, fourierInversionSum_apply, fourierTransformLp_add, smul_add,
      Finset.sum_add_distrib]
  dsimp only [sobolevContinuousRep]
  rw [hterm]
  exact (summable_singleMode_of_memSchattenOne φ₁).tsum_add
    (summable_singleMode_of_memSchattenOne φ₂)

/-- Scalar homogeneity of `sobolevContinuousRep`. -/
@[simp]
theorem sobolevContinuousRep_smul
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s)
    (c : ℂ) (f : SobolevSpace G E γ s) :
    sobolevContinuousRep hsum (c • f) = c • sobolevContinuousRep hsum f := by
  let φ : SchattenSpace G E 1 :=
    ⟨fourierTransformLp f.toLp,
      (memSchattenSpace_iff_memSchattenSeq 1 (fourierTransformLp f.toLp)).1
        (memSchattenSpace_one_of_sobolev hsum f)⟩
  have hterm : (fun σ : UnitaryDual G ↦ fourierInversionSum {σ}
      (fourierTransformLp (c • f).toLp)) =
      c • (fun σ : UnitaryDual G ↦ fourierInversionSum {σ} φ.toSesq) := by
    ext σ x
    simp only [φ, Pi.smul_apply, ContinuousMap.smul_apply, fourierInversionSum_apply,
      SobolevSpace.smul_toLp, fourierTransformLp_smul, LinearMap.smul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [smul_smul]; congr 1; ring
  dsimp only [sobolevContinuousRep]
  rw [hterm]
  exact (summable_singleMode_of_memSchattenOne φ).tsum_const_smul c

/-- Continuous linear embedding $H_\gamma^s(G, E) \hookrightarrow C(G, E)$ whenever
$\sum_{\sigma \in \widehat{G}} d_\sigma^3 / (1 + \gamma(\sigma)^2)^s < \infty$. -/
@[expose]
noncomputable def sobolevToContinuous
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s) :
    SobolevSpace G E γ s →L[ℂ] C(G, E) :=
  LinearMap.mkContinuous
    { toFun := sobolevContinuousRep hsum
      map_add' := sobolevContinuousRep_add hsum
      map_smul' := sobolevContinuousRep_smul hsum }
    (sobolevSupConst γ s)
    (norm_sobolevContinuousRep_le hsum)

/-- Evaluation formula for `sobolevToContinuous`. -/
@[simp]
theorem sobolevToContinuous_apply
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s)
    (f : SobolevSpace G E γ s) :
    sobolevToContinuous hsum f = sobolevContinuousRep hsum f :=
  rfl

/-- Norm bound `‖sobolevToContinuous hsum f‖ ≤ sobolevSupConst γ s * ‖f‖`. -/
theorem norm_sobolevToContinuous_le
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s)
    (f : SobolevSpace G E γ s) :
    ‖sobolevToContinuous hsum f‖ ≤ sobolevSupConst γ s * ‖f‖ :=
  norm_sobolevContinuousRep_le hsum f

/-- Operator norm bound `‖sobolevToContinuous hsum‖ ≤ sobolevSupConst γ s`. -/
theorem opNorm_sobolevToContinuous_le
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s) :
    ‖sobolevToContinuous (G := G) (E := E) hsum‖ ≤ sobolevSupConst γ s :=
  ContinuousLinearMap.opNorm_le_bound _ (sobolevSupConst_nonneg γ s)
    (norm_sobolevContinuousRep_le hsum)

/-- Injectivity of `sobolevToContinuous`. -/
theorem sobolevToContinuous_injective
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s) :
    Function.Injective (sobolevToContinuous (G := G) (E := E) hsum) := by
  intro f₁ f₂ h
  refine SobolevSpace.ext (MeasureTheory.Lp.ext ?_)
  have hae₁ := sobolevContinuousRep_ae_eq hsum f₁
  have hae₂ := sobolevContinuousRep_ae_eq hsum f₂
  have hcoe : (sobolevContinuousRep hsum f₁ : G → E) =
      sobolevContinuousRep hsum f₂ := congrArg DFunLike.coe h
  filter_upwards [hae₁, hae₂] with x hx₁ hx₂
  rw [← hx₁, ← hx₂, hcoe]

/-- Norm inequality $\|f\|_{L^2(G, E)} \le C(\gamma, s) \|f\|_{H_\gamma^s}$ for an arbitrary
complex Banach space $E$ under supercritical weight summability. -/
theorem norm_toLp_le_sobolev_of_summable
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s)
    (f : SobolevSpace G E γ s) :
    ‖f.toLp‖ ≤ sobolevSupConst γ s * ‖f‖ := by
  have hC : 0 ≤ sobolevSupConst γ s * ‖f‖ :=
    mul_nonneg (sobolevSupConst_nonneg γ s) (norm_nonneg f)
  rw [MeasureTheory.Lp.norm_def,
    MeasureTheory.eLpNorm_congr_ae (sobolevContinuousRep_ae_eq hsum f).symm]
  have heLp_le : MeasureTheory.eLpNorm (sobolevContinuousRep hsum f : G → E) 2
      (TauCeti.haarProb G) ≤ ENNReal.ofReal ‖sobolevContinuousRep hsum f‖ :=
    (MeasureTheory.eLpNorm_le_of_ae_bound
      (TauCeti.integrable_continuousMap G _).aestronglyMeasurable
      (Eventually.of_forall (sobolevContinuousRep hsum f).norm_coe_le_norm)).trans (by simp)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (heLp_le.trans (ENNReal.ofReal_le_ofReal (norm_sobolevContinuousRep_le hsum f)))).trans_eq
    (ENNReal.toReal_ofReal hC)

/-- Continuous linear embedding $H_\gamma^s(G, E) \hookrightarrow L^2(G, E)$ for an arbitrary
complex Banach space $E$ under supercritical weight summability. -/
@[expose]
noncomputable def sobolevToL2OfSummable
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s) :
    SobolevSpace G E γ s →L[ℂ] MeasureTheory.Lp E 2 (TauCeti.haarProb G) :=
  LinearMap.mkContinuous
    { toFun := SobolevSpace.toLp
      map_add' := SobolevSpace.add_toLp
      map_smul' := SobolevSpace.smul_toLp }
    (sobolevSupConst γ s)
    (norm_toLp_le_sobolev_of_summable hsum)

/-- Evaluation formula for `sobolevToL2OfSummable`. -/
@[simp]
theorem sobolevToL2OfSummable_apply
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s)
    (f : SobolevSpace G E γ s) :
    sobolevToL2OfSummable hsum f = f.toLp :=
  rfl

/-- Norm inequality for `sobolevToL2OfSummable`. -/
theorem norm_sobolevToL2OfSummable_le
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s)
    (f : SobolevSpace G E γ s) :
    ‖sobolevToL2OfSummable hsum f‖ ≤ sobolevSupConst γ s * ‖f‖ :=
  norm_toLp_le_sobolev_of_summable hsum f

/-- Injectivity of `sobolevToL2OfSummable`. -/
theorem sobolevToL2OfSummable_injective
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s) :
    Function.Injective (sobolevToL2OfSummable (G := G) (E := E) (γ := γ) hsum) :=
  SobolevSpace.toLp_injective

end SupercriticalContinuous

/-! ### Block $\ell^p$–$\ell^q$ comparison on $d_\sigma \times d_\sigma$ blocks (Lemma 3.8) -/

section BlockComparison

/-- Finite-sum $\ell^p$–$\ell^q$ comparison on $d_\sigma \times d_\sigma$ matrix blocks for
$1 \le p \le q$, derived from `finLpNorm_le_card_rpow_mul`. -/
theorem block_schatten_norm_rpow_le {G E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (φ : SesqFormSpace G E) (σ : UnitaryDual G) {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    (∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
        ‖φ σ (repBasis σ j) (repBasis σ i)‖ ^ p) ^ (1 / p) ≤
      ((repDim σ : ℝ) ^ 2) ^ (1 / p - 1 / q) *
        (∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
          ‖φ σ (repBasis σ j) (repBasis σ i)‖ ^ q) ^ (1 / q) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq_pos : 0 < q := hp_pos.trans_le hpq
  let e : Fin (repDim σ * repDim σ) ≃ Fin (repDim σ) × Fin (repDim σ) := finProdFinEquiv.symm
  let x : Fin (repDim σ * repDim σ) → ℂ := fun k ↦
    (‖φ σ (repBasis σ (e k).2) (repBasis σ (e k).1)‖ : ℂ)
  have hcmp := finLpNorm_le_card_rpow_mul
    (p := ENNReal.ofReal p) (q := ENNReal.ofReal q)
    (ENNReal.one_le_ofReal.mpr hp) (ENNReal.ofReal_le_ofReal hpq) x
  rw [finLpNorm_of_lt_top (ENNReal.one_le_ofReal.mpr hp) ENNReal.ofReal_lt_top,
    finLpNorm_of_lt_top (ENNReal.one_le_ofReal.mpr (hp.trans hpq)) ENNReal.ofReal_lt_top,
    ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp_pos.le,
    ENNReal.toReal_ofReal hq_pos.le, ← one_div, ← one_div] at hcmp
  have hsum_eq : ∀ r : ℝ,
      (∑ k : Fin (repDim σ * repDim σ), ‖x k‖ ^ r) =
        ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
          ‖φ σ (repBasis σ j) (repBasis σ i)‖ ^ r := by
    intro r
    have hnorm : ∀ k, ‖x k‖ = ‖φ σ (repBasis σ (e k).2) (repBasis σ (e k).1)‖ := fun k ↦ by
      simp [x]
    simp_rw [hnorm]
    rw [Fintype.sum_equiv e _ (fun ij : Fin (repDim σ) × Fin (repDim σ) ↦
      ‖φ σ (repBasis σ ij.2) (repBasis σ ij.1)‖ ^ r) (fun _ ↦ rfl), Fintype.sum_prod_type]
  rw [hsum_eq p, hsum_eq q] at hcmp
  simpa [Nat.cast_mul, sq] using hcmp

end BlockComparison

/-! ### Subcritical $\mathscr{S}_\alpha$ estimate and $L^{\alpha'}(G, E)$ embedding (Theorem 3.9)
-/

section SubcriticalEmbedding

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private lemma subcritical_holder_params {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    0 < 2 * t / (s + t) ∧ 2 * t / (s + t) ≤ 2 ∧
      ((s + t) / t).HolderConjugate ((s + t) / s) ∧
      (s + t) / t = 2 / (2 * t / (s + t)) ∧
      (2 - 2 * t / (s + t)) * t = (2 * t / (s + t)) * s := by
  have ht : 0 < t := hs.trans hst
  have hst_pos : 0 < s + t := by linarith
  refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hst_pos]; linarith
  · refine Real.holderConjugate_iff.mpr ⟨?_, ?_⟩
    · rw [one_lt_div ht]; linarith
    · field_simp; ring
  · field_simp
  · field_simp; ring

section BanachSubcritical

variable [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {γ : UnitaryDual G → ℝ} {s t : ℝ}

/-- For an arbitrary complex Banach space $E$, $t > s > 0$, and
$\sum_{\sigma \in \widehat{G}} d_\sigma^3 / (1 + \gamma(\sigma)^2)^t < \infty$, the Fourier
transform $\widehat{f}$ of any $f \in H_\gamma^s(G, E)$ belongs to
$\mathscr{S}_\alpha(\widehat{G}, E)$ with $\alpha = \frac{2t}{s + t}$. -/
theorem memSchattenSpace_subcritical_of_sobolev (hs : 0 < s) (hst : s < t)
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ t)
    (f : SobolevSpace G E γ s) :
    MemSchattenSpace (ENNReal.ofReal (2 * t / (s + t))) (fourierTransformLp f.toLp) := by
  obtain ⟨hα_pos, hα_le, hp, hp₁, hst_eq⟩ := subcritical_holder_params hs hst
  obtain ⟨hmem, -⟩ := memSchattenSpace_unweight_and_norm_le
    (α := 2 * t / (s + t)) hα_pos hα_le hp hp₁ hst_eq hsum (sobolevToSchatten f)
  rwa [unweight_sobolevToSchatten] at hmem

/-- Subcritical $\mathscr{S}_\alpha$ norm inequality
$\|\widehat{f}\|_{\mathscr{S}_\alpha} \le \bigl(\sum_{\sigma \in \widehat{G}}
d_\sigma^3 / (1 + \gamma(\sigma)^2)^t\bigr)^{\frac{s}{2t}} \|f\|_{H_\gamma^s}$ for an arbitrary
complex Banach space $E$. -/
theorem schattenNorm_subcritical_le_sobolev (hs : 0 < s) (hst : s < t)
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ t)
    (f : SobolevSpace G E γ s) :
    ‖(⟨fourierTransformLp f.toLp,
        (memSchattenSpace_iff_memSchattenSeq (ENNReal.ofReal (2 * t / (s + t)))
          (fourierTransformLp f.toLp)).1
          (memSchattenSpace_subcritical_of_sobolev hs hst hsum f)⟩ :
        SchattenSpace G E (ENNReal.ofReal (2 * t / (s + t))))‖ ≤
      (∑' σ : UnitaryDual G, (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ t) ^ (s / (2 * t)) * ‖f‖ := by
  obtain ⟨hα_pos, hα_le, hp, hp₁, hst_eq⟩ := subcritical_holder_params hs hst
  obtain ⟨-, hle⟩ := memSchattenSpace_unweight_and_norm_le
    (α := 2 * t / (s + t)) hα_pos hα_le hp hp₁ hst_eq hsum (sobolevToSchatten f)
  rw [norm_fourierTransformLp_schatten_eq f hα_pos
    (memSchattenSpace_subcritical_of_sobolev hs hst hsum f)]
  have hexp : 1 / (2 * t / (s + t)) - 1 / 2 = s / (2 * t) := by
    have ht : 0 < t := hs.trans hst
    have hst_pos : 0 < s + t := by linarith
    field_simp; ring
  have hfnorm : ‖sobolevToSchatten f‖ = ‖f‖ := sobolevToSchatten.norm_map f
  rw [hexp, hfnorm] at hle
  exact hle

end BanachSubcritical

section HilbertSubcritical

variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {γ : UnitaryDual G → ℝ} {s t : ℝ}

private lemma memLp_and_eLpNorm_subcritical_aux (hs : 0 < s) (hst : s < t)
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ t)
    (f : SobolevSpace G E γ s) :
    MeasureTheory.MemLp (f.toLp : G → E) (ENNReal.ofReal (2 * t / (t - s))) (TauCeti.haarProb G) ∧
      MeasureTheory.eLpNorm (f.toLp : G → E)
        (ENNReal.ofReal (2 * t / (t - s))) (TauCeti.haarProb G) ≤
        ENNReal.ofReal
          ((∑' σ : UnitaryDual G, (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ t) ^ (s / (2 * t)) *
            ‖f‖) := by
  have ht : 0 < t := hs.trans hst
  have hst_pos : 0 < s + t := by linarith
  have hts_pos : 0 < t - s := by linarith
  let α : ℝ := 2 * t / (s + t)
  have hα_gt : 1 < α := by rw [one_lt_div hst_pos]; linarith
  have hα_le : α ≤ 2 := by rw [div_le_iff₀ hst_pos]; linarith
  have hα_enn_le : ENNReal.ofReal α ≤ 2 := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hα_le
  have hdiv_eq : α / (α - 1) = 2 * t / (t - s) := by
    dsimp only [α]
    rw [div_sub_one hst_pos.ne', div_div_div_cancel_right₀ hst_pos.ne',
      show 2 * t - (s + t) = t - s by ring]
  have hconj : (ENNReal.ofReal α).HolderConjugate (ENNReal.ofReal (2 * t / (t - s))) := by
    rw [← hdiv_eq]
    exact (Real.HolderConjugate.conjExponent hα_gt).ennrealOfReal
  have hf_int : MeasureTheory.Integrable (f.toLp : G → E) (TauCeti.haarProb G) :=
    (MeasureTheory.Lp.memLp f.toLp).integrable one_le_two
  have heq : (fun σ : UnitaryDual G ↦ CompactGroupHarmonic.fourierSesq (repModel σ) hf_int) =
      fourierTransformLp f.toLp := by
    ext σ ξ η
    rw [CompactGroupHarmonic.fourierSesq_apply, fourierTransformLp_apply,
      fourierTransformFun_eq_fourierSesqFun]
  have hφ_mem : CompactGroupHarmonic.MemSchattenSeq (repModel (G := G)) (ENNReal.ofReal α)
      fun σ : UnitaryDual G ↦ CompactGroupHarmonic.fourierSesq (repModel σ) hf_int := by
    rw [heq, ← memSchattenSpace_iff_memSchattenSeq]
    exact memSchattenSpace_subcritical_of_sobolev hs hst hsum f
  obtain ⟨hmemLp, heLp⟩ :=
    memLp_and_eLpNorm_le_of_memSchattenSeq (unitaryDualSkeleton G) hα_enn_le
      (q := ENNReal.ofReal (2 * t / (t - s))) hf_int hφ_mem
  refine ⟨hmemLp, heLp.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hsub := schattenNorm_subcritical_le_sobolev hs hst hsum f
  have hsch_eq : (⟨fun σ : UnitaryDual G ↦ CompactGroupHarmonic.fourierSesq (repModel σ) hf_int,
      hφ_mem⟩ : SchattenSpace G E (ENNReal.ofReal α)) =
      ⟨fourierTransformLp f.toLp,
        (memSchattenSpace_iff_memSchattenSeq (ENNReal.ofReal α) (fourierTransformLp f.toLp)).1
          (memSchattenSpace_subcritical_of_sobolev hs hst hsum f)⟩ :=
    SchattenSeq.ext heq
  rw [hsch_eq]
  exact hsub

/-- Subcritical $L^{\alpha'}(G, E)$ membership ($\alpha' = \frac{2t}{t - s}$) for
$f \in H_\gamma^s(G, E)$ when $E$ is a complex Hilbert space, $t > s > 0$, and
$\sum_{\sigma \in \widehat{G}} d_\sigma^3 / (1 + \gamma(\sigma)^2)^t < \infty$. -/
theorem memLp_subcritical_of_sobolev (hs : 0 < s) (hst : s < t)
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ t)
    (f : SobolevSpace G E γ s) :
    MeasureTheory.MemLp (f.toLp : G → E)
      (ENNReal.ofReal (2 * t / (t - s))) (TauCeti.haarProb G) :=
  (memLp_and_eLpNorm_subcritical_aux hs hst hsum f).1

/-- Subcritical $L^{\alpha'}(G, E)$ `eLpNorm` bound
$\|f\|_{L^{\alpha'}} \le \left(\sum_{\sigma \in \widehat{G}}
\frac{d_\sigma^3}{(1 + \gamma(\sigma)^2)^t}\right)^{\frac{s}{2t}} \|f\|_{H_\gamma^s}$ when $E$ is
a complex Hilbert space. -/
theorem eLpNorm_subcritical_le_sobolev (hs : 0 < s) (hst : s < t)
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ t)
    (f : SobolevSpace G E γ s) :
    MeasureTheory.eLpNorm (f.toLp : G → E)
      (ENNReal.ofReal (2 * t / (t - s))) (TauCeti.haarProb G) ≤
      ENNReal.ofReal
        ((∑' σ : UnitaryDual G, (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ t) ^ (s / (2 * t)) *
          ‖f‖) :=
  (memLp_and_eLpNorm_subcritical_aux hs hst hsum f).2

/-- Subcritical $L^{\alpha'}(G, E)$ norm inequality directly on `MemLp.toLp` without any `[Fact]`
binder when $E$ is a complex Hilbert space, $t > s > 0$, and
$\sum_{\sigma \in \widehat{G}} d_\sigma^3 / (1 + \gamma(\sigma)^2)^t < \infty$. -/
theorem norm_toLp_subcritical_le_sobolev (hs : 0 < s) (hst : s < t)
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ t)
    (f : SobolevSpace G E γ s) :
    ‖(memLp_subcritical_of_sobolev hs hst hsum f).toLp (f.toLp : G → E)‖ ≤
      (∑' σ : UnitaryDual G, (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ t) ^ (s / (2 * t)) * ‖f‖ := by
  have hC : 0 ≤ (∑' σ : UnitaryDual G, (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ t) ^ (s / (2 * t)) :=
    Real.rpow_nonneg (tsum_nonneg fun σ ↦ div_nonneg (pow_nonneg (Nat.cast_nonneg _) 3)
      (Real.rpow_nonneg (by positivity) _)) _
  rw [MeasureTheory.Lp.norm_def,
    MeasureTheory.eLpNorm_congr_ae (memLp_subcritical_of_sobolev hs hst hsum f).coeFn_toLp]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNorm_subcritical_le_sobolev hs hst hsum f)).trans_eq ?_
  exact ENNReal.toReal_ofReal (mul_nonneg hC (norm_nonneg f))

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] in
/-- For $0 < s < t$, the subcritical Sobolev exponent $\alpha' = \frac{2t}{t - s}$ satisfies
$1 \le \alpha'$ in `ℝ≥0∞`. -/
theorem fact_one_le_subcriticalExp {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    Fact (1 ≤ ENNReal.ofReal (2 * t / (t - s))) :=
  ⟨ENNReal.one_le_ofReal.2 (by rw [le_div_iff₀ (by linarith)]; linarith)⟩

/-- Subcritical Sobolev continuous linear embedding
$H_\gamma^s(G, E) \hookrightarrow L^{\alpha'}(G, E)$ with $q = \alpha' = \frac{2t}{t - s}$ for a
complex Hilbert space $E$, $t > s > 0$, and
$\sum_{\sigma \in \widehat{G}} d_\sigma^3 / (1 + \gamma(\sigma)^2)^t < \infty$. -/
noncomputable def sobolevToSubcriticalLpHilbert (hs : 0 < s) (hst : s < t)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q = ENNReal.ofReal (2 * t / (t - s)))
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ t) :
    SobolevSpace G E γ s →L[ℂ] MeasureTheory.Lp E q (TauCeti.haarProb G) :=
  let hmem : ∀ f : SobolevSpace G E γ s,
      MeasureTheory.MemLp (f.toLp : G → E) q (TauCeti.haarProb G) := fun f ↦
    hq ▸ memLp_subcritical_of_sobolev hs hst hsum f
  LinearMap.mkContinuous
    { toFun := fun f ↦ (hmem f).toLp (f.toLp : G → E)
      map_add' := fun f₁ f₂ ↦ by
        refine MeasureTheory.Lp.ext ?_
        filter_upwards [(hmem (f₁ + f₂)).coeFn_toLp,
          MeasureTheory.Lp.coeFn_add
            ((hmem f₁).toLp (f₁.toLp : G → E)) ((hmem f₂).toLp (f₂.toLp : G → E)),
          (hmem f₁).coeFn_toLp, (hmem f₂).coeFn_toLp,
          MeasureTheory.Lp.coeFn_add f₁.toLp f₂.toLp] with x h12 hadd h1 h2 hsum_lp
        rw [h12, hadd, Pi.add_apply, h1, h2, SobolevSpace.add_toLp, hsum_lp, Pi.add_apply]
      map_smul' := fun c f ↦ by
        refine MeasureTheory.Lp.ext ?_
        filter_upwards [(hmem (c • f)).coeFn_toLp,
          MeasureTheory.Lp.coeFn_smul c ((hmem f).toLp (f.toLp : G → E)),
          (hmem f).coeFn_toLp,
          MeasureTheory.Lp.coeFn_smul c f.toLp] with x hcf hsmul hf hsmul_lp
        rw [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, hf, SobolevSpace.smul_toLp,
          hsmul_lp, Pi.smul_apply] }
    ((∑' σ : UnitaryDual G, (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ t) ^ (s / (2 * t)))
    fun f ↦ by
      have hC : 0 ≤ (∑' σ : UnitaryDual G, (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ t) ^
          (s / (2 * t)) :=
        Real.rpow_nonneg (tsum_nonneg fun σ ↦ div_nonneg (pow_nonneg (Nat.cast_nonneg _) 3)
          (Real.rpow_nonneg (by positivity) _)) _
      change ‖(hmem f).toLp (f.toLp : G → E)‖ ≤ _ * ‖f‖
      rw [MeasureTheory.Lp.norm_def,
        MeasureTheory.eLpNorm_congr_ae (hmem f).coeFn_toLp, hq]
      refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (eLpNorm_subcritical_le_sobolev hs hst hsum f)).trans_eq ?_
      exact ENNReal.toReal_ofReal (mul_nonneg hC (norm_nonneg f))

/-- Almost-everywhere equality for `sobolevToSubcriticalLpHilbert`. -/
theorem sobolevToSubcriticalLpHilbert_ae_eq (hs : 0 < s) (hst : s < t)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q = ENNReal.ofReal (2 * t / (t - s)))
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ t)
    (f : SobolevSpace G E γ s) :
    (sobolevToSubcriticalLpHilbert hs hst hq hsum f : G → E) =ᵐ[TauCeti.haarProb G] f.toLp :=
  (hq ▸ memLp_subcritical_of_sobolev hs hst hsum f).coeFn_toLp

/-- Norm bound $\|f\|_{L^{\alpha'}} \le \left(\sum_{\sigma \in \widehat{G}}
\frac{d_\sigma^3}{(1 + \gamma(\sigma)^2)^t}\right)^{\frac{s}{2t}} \|f\|_{H_\gamma^s}$ for
`sobolevToSubcriticalLpHilbert`. -/
theorem norm_sobolevToSubcriticalLpHilbert_le (hs : 0 < s) (hst : s < t)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q = ENNReal.ofReal (2 * t / (t - s)))
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ t)
    (f : SobolevSpace G E γ s) :
    ‖sobolevToSubcriticalLpHilbert hs hst hq hsum f‖ ≤
      (∑' σ : UnitaryDual G, (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ t) ^ (s / (2 * t)) * ‖f‖ := by
  have hC : 0 ≤ (∑' σ : UnitaryDual G, (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ t) ^ (s / (2 * t)) :=
    Real.rpow_nonneg (tsum_nonneg fun σ ↦ div_nonneg (pow_nonneg (Nat.cast_nonneg _) 3)
      (Real.rpow_nonneg (by positivity) _)) _
  rw [MeasureTheory.Lp.norm_def,
    MeasureTheory.eLpNorm_congr_ae (sobolevToSubcriticalLpHilbert_ae_eq hs hst hq hsum f), hq]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNorm_subcritical_le_sobolev hs hst hsum f)).trans_eq ?_
  exact ENNReal.toReal_ofReal (mul_nonneg hC (norm_nonneg f))

/-- Operator norm bound for `sobolevToSubcriticalLpHilbert`. -/
theorem opNorm_sobolevToSubcriticalLpHilbert_le (hs : 0 < s) (hst : s < t)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q = ENNReal.ofReal (2 * t / (t - s)))
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ t) :
    ‖sobolevToSubcriticalLpHilbert (G := G) (E := E) (γ := γ) hs hst hq hsum‖ ≤
      (∑' σ : UnitaryDual G, (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ t) ^ (s / (2 * t)) :=
  ContinuousLinearMap.opNorm_le_bound _
    (Real.rpow_nonneg (tsum_nonneg fun σ ↦ div_nonneg (pow_nonneg (Nat.cast_nonneg _) 3)
      (Real.rpow_nonneg (by positivity) _)) _)
    (norm_sobolevToSubcriticalLpHilbert_le hs hst hq hsum)

/-- Injectivity of `sobolevToSubcriticalLpHilbert`. -/
theorem sobolevToSubcriticalLpHilbert_injective (hs : 0 < s) (hst : s < t)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q = ENNReal.ofReal (2 * t / (t - s)))
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ t) :
    Function.Injective
      (sobolevToSubcriticalLpHilbert (G := G) (E := E) (γ := γ) hs hst hq hsum) := by
  intro f₁ f₂ h
  refine SobolevSpace.ext (MeasureTheory.Lp.ext ?_)
  have hae₁ := sobolevToSubcriticalLpHilbert_ae_eq hs hst hq hsum f₁
  have hae₂ := sobolevToSubcriticalLpHilbert_ae_eq hs hst hq hsum f₂
  have hcoe : (sobolevToSubcriticalLpHilbert hs hst hq hsum f₁ : G → E) =
      sobolevToSubcriticalLpHilbert hs hst hq hsum f₂ :=
    congrArg (fun g : MeasureTheory.Lp E q (TauCeti.haarProb G) ↦ (g : G → E)) h
  filter_upwards [hae₁, hae₂] with x hx₁ hx₂
  rw [← hx₁, ← hx₂, hcoe]

end HilbertSubcritical

end SubcriticalEmbedding

/-! ### Joint intended-domain non-vacuity on $SU(2)$ and $\ell^2(\mathbb{N}, \mathbb{C})$ -/

section NonAbelianIntendedDomainWitness

private lemma su2_secondCountable : SecondCountableTopology SpecialUnitaryTwo := by
  let _ : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) := by
    change SecondCountableTopology (Fin 2 → Fin 2 → ℂ)
    infer_instance
  exact TopologicalSpace.Subtype.secondCountableTopology
    (Matrix.specialUnitaryGroup (Fin 2) ℂ).carrier

private lemma su2_countable_unitaryDual : Countable (UnitaryDual SpecialUnitaryTwo) :=
  let _ : SecondCountableTopology SpecialUnitaryTwo := su2_secondCountable
  (TauCeti.secondCountableTopology_iff_countable_irrepClass (G := SpecialUnitaryTwo)).1
    inferInstance

private noncomputable def su2DualRank : UnitaryDual SpecialUnitaryTwo → ℕ :=
  let _ : Countable (UnitaryDual SpecialUnitaryTwo) := su2_countable_unitaryDual
  (exists_injective_nat (UnitaryDual SpecialUnitaryTwo)).choose

private lemma su2DualRank_injective : Function.Injective su2DualRank :=
  let _ : Countable (UnitaryDual SpecialUnitaryTwo) := su2_countable_unitaryDual
  (exists_injective_nat (UnitaryDual SpecialUnitaryTwo)).choose_spec

private noncomputable def su2Weight (σ : UnitaryDual SpecialUnitaryTwo) : ℝ :=
  ((repDim σ : ℝ) ^ (3 / 2 : ℝ)) * ((su2DualRank σ : ℝ) + 1)

private lemma su2Weight_nonneg (σ : UnitaryDual SpecialUnitaryTwo) : 0 ≤ su2Weight σ := by
  dsimp only [su2Weight]
  positivity

private lemma su2Weight_summable_of_one_le {s : ℝ} (hs : 1 ≤ s) :
    Summable fun σ : UnitaryDual SpecialUnitaryTwo ↦
      (repDim σ : ℝ) ^ 3 / (1 + su2Weight σ ^ 2) ^ s := by
  have hnat : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ (2 : ℝ) := by
    have h1 := (Real.summable_one_div_nat_add_rpow 1 (2 : ℝ)).2 (by norm_num)
    refine h1.congr fun n ↦ ?_
    rw [abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have hcomp : Summable fun σ : UnitaryDual SpecialUnitaryTwo ↦
      1 / ((su2DualRank σ : ℝ) + 1) ^ (2 : ℝ) :=
    hnat.comp_injective su2DualRank_injective
  refine Summable.of_nonneg_of_le (fun σ ↦ by positivity) (fun σ ↦ ?_) hcomp
  have hd_pos : (0 : ℝ) < repDim σ := Nat.cast_pos.2 (repDim_pos σ)
  have hsq : su2Weight σ ^ 2 = (repDim σ : ℝ) ^ 3 * ((su2DualRank σ : ℝ) + 1) ^ 2 := by
    dsimp only [su2Weight]
    rw [mul_pow, ← Real.rpow_natCast ((repDim σ : ℝ) ^ (3 / 2 : ℝ)) 2,
      ← Real.rpow_mul hd_pos.le]
    norm_num
  have hden1 : (repDim σ : ℝ) ^ 3 * ((su2DualRank σ : ℝ) + 1) ^ 2 ≤ 1 + su2Weight σ ^ 2 := by
    rw [hsq]; linarith
  have hden2 : 1 + su2Weight σ ^ 2 ≤ (1 + su2Weight σ ^ 2) ^ s := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg (su2Weight σ)]) hs
  have hprod_pos : 0 < (repDim σ : ℝ) ^ 3 * ((su2DualRank σ : ℝ) + 1) ^ 2 := by positivity
  calc (repDim σ : ℝ) ^ 3 / (1 + su2Weight σ ^ 2) ^ s
      ≤ (repDim σ : ℝ) ^ 3 / ((repDim σ : ℝ) ^ 3 * ((su2DualRank σ : ℝ) + 1) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) hprod_pos (hden1.trans hden2)
    _ = 1 / ((su2DualRank σ : ℝ) + 1) ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        field_simp [hd_pos.ne']

private lemma not_finiteDimensional_l2Nat :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
  intro hfin
  have hlin : LinearIndependent ℂ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)) := by
    rw [linearIndependent_iff']
    intro S c hc i hi
    have hval := congrArg (fun u : lp (fun _ : ℕ ↦ ℂ) 2 ↦ u i) hc
    simp only [lp.coeFn_zero, Pi.zero_apply] at hval
    have hsum : ((∑ j ∈ S, c j • lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ) :
        lp (fun _ : ℕ ↦ ℂ) 2) i) = c i := by
      have hEval := map_sum (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 i)
        (fun j ↦ c j • lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ)) S
      change lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 i _ = c i
      rw [hEval, Finset.sum_eq_single i]
      · simp [lp.evalCLM, lp.single_apply]
      · intro j _ hji
        simp [lp.evalCLM, lp.single_apply, Ne.symm hji]
      · intro hni; exact absurd hi hni
    rw [hsum] at hval
    exact hval
  have hcard := hlin.cardinal_lift_le_rank
  have hlt : Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) < Cardinal.aleph0 :=
    Module.rank_lt_aleph0 ℂ (lp (fun _ : ℕ ↦ ℂ) 2)
  have hge : Cardinal.aleph0 ≤ Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
    simpa [Cardinal.mk_nat] using hcard
  exact not_lt_of_ge hge hlt

local instance instFactOneLeFourENNReal : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Joint intended-domain non-vacuity witness on the compact non-abelian group
$G = SU(2)$ (`SpecialUnitaryTwo`) and the infinite-dimensional complex Hilbert space
$E = \ell^2(\mathbb{N}, \mathbb{C})$ (`lp (fun _ : ℕ ↦ ℂ) 2`): there exist a nonnegative weight
$\gamma$ on $\widehat{SU(2)}$ satisfying the weight summability condition at $s = 1$ and $t = 2$,
together with nonzero functions $f_2 \in H_\gamma^2(SU(2), \ell^2)$ and
$f_1 \in H_\gamma^1(SU(2), \ell^2)$ witnessing simultaneously the completeness, order monotonicity,
$L^2$, supercritical $C(SU(2), \ell^2)$, and subcritical $L^4(SU(2), \ell^2)$ embeddings. -/
theorem su2_hilbert_sobolev_nonvacuous :
    (∃ A B : SpecialUnitaryTwo, A * B ≠ B * A) ∧
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
    ∃ γ : UnitaryDual SpecialUnitaryTwo → ℝ,
      (∀ σ, 0 ≤ γ σ) ∧
      ∃ (hsum1 : Summable fun σ : UnitaryDual SpecialUnitaryTwo ↦
          (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ (1 : ℝ))
        (hsum2 : Summable fun σ : UnitaryDual SpecialUnitaryTwo ↦
          (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ (2 : ℝ)),
        CompleteSpace (SobolevSpace SpecialUnitaryTwo (lp (fun _ : ℕ ↦ ℂ) 2) γ 1) ∧
        ∃ f₂ : SobolevSpace SpecialUnitaryTwo (lp (fun _ : ℕ ↦ ℂ) 2) γ 2,
          let f₁ : SobolevSpace SpecialUnitaryTwo (lp (fun _ : ℕ ↦ ℂ) 2) γ 1 :=
            sobolevEmbedOfLt one_lt_two f₂
          f₂ ≠ 0 ∧ f₁ ≠ 0 ∧ ‖f₁‖ ≤ ‖f₂‖ ∧
          sobolevToL2Hilbert zero_le_one f₁ ≠ 0 ∧
          ‖sobolevToL2Hilbert zero_le_one f₁‖ ≤ ‖f₁‖ ∧
          sobolevToContinuous hsum1 f₁ ≠ 0 ∧
          ‖sobolevToContinuous hsum1 f₁‖ ≤ sobolevSupConst γ 1 * ‖f₁‖ ∧
          sobolevToSubcriticalLpHilbert zero_lt_one one_lt_two (q := 4)
            (by norm_num : (4 : ℝ≥0∞) = ENNReal.ofReal (2 * (2 : ℝ) / (2 - 1))) hsum2 f₁ ≠ 0 ∧
          ‖sobolevToSubcriticalLpHilbert zero_lt_one one_lt_two (q := 4)
            (by norm_num : (4 : ℝ≥0∞) = ENNReal.ofReal (2 * (2 : ℝ) / (2 - 1))) hsum2 f₁‖ ≤
            (∑' σ : UnitaryDual SpecialUnitaryTwo,
              (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ (2 : ℝ)) ^ ((1 : ℝ) / (2 * 2)) * ‖f₁‖ := by
  classical
  refine ⟨specialUnitaryTwo_noncomm, not_finiteDimensional_l2Nat, su2Weight, su2Weight_nonneg,
    su2Weight_summable_of_one_le le_rfl, su2Weight_summable_of_one_le one_le_two,
    completeSpace_sobolevSpace_hilbert su2Weight zero_le_one, ?_⟩
  let v₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have hval := congrArg (fun u : lp (fun _ : ℕ ↦ ℂ) 2 ↦ u 0) h0
    simp [v₀, lp.single_apply] at hval
  let cFn : C(SpecialUnitaryTwo, lp (fun _ : ℕ ↦ ℂ) 2) := ContinuousMap.const _ v₀
  have hcMem : MeasureTheory.MemLp cFn 2 (TauCeti.haarProb SpecialUnitaryTwo) :=
    MeasureTheory.MemLp.of_bound
      (TauCeti.integrable_continuousMap SpecialUnitaryTwo cFn).aestronglyMeasurable ‖cFn‖
      (Eventually.of_forall cFn.norm_coe_le_norm)
  let cLp : MeasureTheory.Lp (lp (fun _ : ℕ ↦ ℂ) 2) 2 (TauCeti.haarProb SpecialUnitaryTwo) :=
    hcMem.toLp cFn
  have hcLp_ne : cLp ≠ 0 := by
    intro h0
    have hfalse : ∀ᵐ x : SpecialUnitaryTwo ∂TauCeti.haarProb SpecialUnitaryTwo, False := by
      filter_upwards [hcMem.coeFn_toLp.symm,
        MeasureTheory.Lp.coeFn_zero (lp (fun _ : ℕ ↦ ℂ) 2) 2 (TauCeti.haarProb SpecialUnitaryTwo)]
        with x hx hx0
      have hcx : cFn x = 0 := by
        rw [hx]
        change (cLp : SpecialUnitaryTwo → lp (fun _ : ℕ ↦ ℂ) 2) x = 0
        rw [h0]
        exact hx0
      exact hv₀_ne hcx
    have hmeas0 : (TauCeti.haarProb SpecialUnitaryTwo) {x : SpecialUnitaryTwo | ¬ False} = 0 :=
      MeasureTheory.ae_iff.1 hfalse
    simp only [not_false_eq_true, Set.ofPred_true, measure_univ] at hmeas0
    exact one_ne_zero hmeas0
  have hfour_ne : fourierTransformLp cLp ≠ 0 :=
    fun h ↦ hcLp_ne (eq_zero_of_fourierTransformLp_eq_zero 2 h)
  have hex_σ₀ : ∃ σ₀ : UnitaryDual SpecialUnitaryTwo, fourierTransformLp cLp σ₀ ≠ 0 := by
    by_contra! hall
    exact hfour_ne (funext hall)
  obtain ⟨σ₀, hσ₀_ne⟩ := hex_σ₀
  let φ₀ : SesqFormSpace SpecialUnitaryTwo (lp (fun _ : ℕ ↦ ℂ) 2) :=
    fun σ ↦ if σ = σ₀ then fourierTransformLp cLp σ else 0
  have hφ₀_mem : MemSchattenSpace 2 φ₀ := by
    rw [memSchattenSpace_two_iff]
    refine summable_of_ne_finset_zero (s := {σ₀}) fun σ hnot ↦ ?_
    have hne : σ ≠ σ₀ := Finset.notMem_singleton.1 hnot
    simp [φ₀, ite_eq_right hne]
  let ψ₀ : SchattenSpace SpecialUnitaryTwo (lp (fun _ : ℕ ↦ ℂ) 2) 2 := ⟨φ₀, hφ₀_mem⟩
  have hψ₀_ne : ψ₀ ≠ 0 := by
    intro h0
    have hval := congrFun (congrArg SchattenSeq.toSesq h0) σ₀
    simp only [ψ₀, φ₀, ite_eq_left rfl, SchattenSeq.zero_toSesq, Pi.zero_apply] at hval
    exact hσ₀_ne hval
  let f₂ : SobolevSpace SpecialUnitaryTwo (lp (fun _ : ℕ ↦ ℂ) 2) su2Weight 2 :=
    (sobolevEquivSchatten su2Weight (by norm_num : (0 : ℝ) ≤ 2)).symm ψ₀
  have hf₂_ne : f₂ ≠ 0 := fun h ↦ hψ₀_ne <| by
    have h1 := congrArg (sobolevEquivSchatten su2Weight (by norm_num : (0 : ℝ) ≤ 2)) h
    rwa [LinearIsometryEquiv.apply_symm_apply, map_zero] at h1
  have hf₁_ne : sobolevEmbedOfLt one_lt_two f₂ ≠ 0 := fun h ↦ hf₂_ne <|
    sobolevEmbedOfLt_injective one_lt_two (h.trans (map_zero _).symm)
  let hsum1 := su2Weight_summable_of_one_le (s := 1) le_rfl
  let hsum2 := su2Weight_summable_of_one_le (s := 2) one_le_two
  have hq4 : (4 : ℝ≥0∞) = ENNReal.ofReal (2 * (2 : ℝ) / (2 - 1)) := by norm_num
  refine ⟨f₂, hf₂_ne, hf₁_ne, norm_sobolevEmbedOfLt_le one_lt_two f₂,
    fun h ↦ hf₁_ne (sobolevToL2Hilbert_injective zero_le_one (h.trans (map_zero _).symm)),
    norm_sobolevToL2Hilbert_le zero_le_one _,
    fun h ↦ hf₁_ne (sobolevToContinuous_injective hsum1 (h.trans (map_zero _).symm)),
    norm_sobolevToContinuous_le hsum1 _,
    fun h ↦ hf₁_ne (sobolevToSubcriticalLpHilbert_injective zero_lt_one one_lt_two
      (q := 4) hq4 hsum2 (h.trans (map_zero _).symm)),
    norm_sobolevToSubcriticalLpHilbert_le zero_lt_one one_lt_two (q := 4) hq4 hsum2 _⟩

end NonAbelianIntendedDomainWitness

end Papers.arxiv_2406_10191
