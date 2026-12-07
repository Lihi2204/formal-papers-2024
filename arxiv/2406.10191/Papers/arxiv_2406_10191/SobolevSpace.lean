module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaogan Mensah, "Sobolev spaces of
   vector-valued functions on compact groups", arXiv:2406.10191v3 (2024-06-14),
   https://arxiv.org/abs/2406.10191v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CompactGroupPlancherel
public import Papers.arxiv_2406_10191.Preliminaries

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.RepresentationTheory.Compact.PeterWeyl

/-!
# Vector-Valued Sobolev Spaces on Compact Groups: Definition, Completeness, and Basic Embeddings

This module formalizes the definition of the weighted vector-valued Sobolev spaces
$H_\gamma^s(G, E)$ and the first three main theorems in Section 3 of
Yaogan Mensah, *"Sobolev spaces of vector-valued functions on compact groups"*
(`arXiv:2406.10191v3`, 2024-06-14):

1. **Definition and normed-space structure of $H_\gamma^s(G, E)$**: `SobolevSpace`,
   `sobolevNorm_sq_eq`, `sobolevNorm_eq`, `sobolevToSchatten`, and the isometric identification
   with $\mathscr{S}_2(\widehat{G}, E)$ via $f \mapsto (1 + \gamma(\sigma)^2)^{s/2}\widehat{f}$.
2. **Completeness (Theorem 3.1 of `arXiv:2406.10191v3`)**:
   * `sobolevEquivSchatten` and `completeSpace_sobolevSpace_hilbert`: when $E$ is a complex
     Hilbert space and $0 \le s$, $f \mapsto (1 + \gamma(\sigma)^2)^{s/2}\widehat{f}$ is a
     surjective linear isometric equivalence onto $\mathscr{S}_2(\widehat{G}, E)$, so
     $H_\gamma^s(G, E)$ is a Banach (and Hilbert) space.
   * `sobolevEquivSchattenOfSummable` and `completeSpace_sobolevSpace_of_summable`: for an
     arbitrary complex Banach space $E$, whenever
     $\sum_{\sigma \in \widehat{G}} d_\sigma^3 / (1 + \gamma(\sigma)^2)^s < \infty$, the map
     $f \mapsto (1 + \gamma(\sigma)^2)^{s/2}\widehat{f}$ is again an isometric bijection onto
     $\mathscr{S}_2(\widehat{G}, E)$ and $H_\gamma^s(G, E)$ is a Banach space.
     (See `Papers/arxiv_2406_10191/Counterexamples.lean` and `README.md#formalization-notes`
     for a counterexample showing that completeness can fail for general Banach spaces $E$
     when the summability condition is omitted.)
3. **Order monotonicity $H_\gamma^t(G, E) \hookrightarrow H_\gamma^s(G, E)$ (Theorem 3.2)**:
   `sobolevEmbedOfLt`, `sobolevEmbedOfLe`, `norm_sobolevEmbedOfLt_le`, and
   `sobolevEmbedOfLt_injective` for any complex Banach space $E$ and $s < t$ (or $s \le t$).
4. **Continuous embedding $H_\gamma^s(G, E) \hookrightarrow L^2(G, E)$ (Theorem 3.3)**:
   * `sobolevToL2Hilbert` and `norm_sobolevToL2Hilbert_le`: when $E$ is a complex Hilbert space
     and $0 \le s$, $\|f\|_{L^2} \le \|f\|_{H_\gamma^s}$ via the Plancherel identity.
   * `sobolevToL2OfSummable` and `norm_sobolevToL2OfSummable_le`: for an arbitrary complex
     Banach space $E$ under $\sum_{\sigma \in \widehat{G}} d_\sigma^3 / (1 + \gamma(\sigma)^2)^s
     < \infty$, $H_\gamma^s(G, E) \hookrightarrow L^2(G, E)$ continuously.

## Main declarations

* `Papers.arxiv_2406_10191.SobolevSpace`: the weighted vector-valued Sobolev space
  $H_\gamma^s(G, E)$.
* `Papers.arxiv_2406_10191.sobolevNorm_sq_eq`,
  `Papers.arxiv_2406_10191.sobolevNorm_eq`: exact norm formulas for $H_\gamma^s(G, E)$.
* `Papers.arxiv_2406_10191.sobolevToSchatten`,
  `Papers.arxiv_2406_10191.sobolevEquivSchatten`,
  `Papers.arxiv_2406_10191.completeSpace_sobolevSpace_hilbert`,
  `Papers.arxiv_2406_10191.sobolevEquivSchattenOfSummable`,
  `Papers.arxiv_2406_10191.completeSpace_sobolevSpace_of_summable`: isometric bijection with
  $\mathscr{S}_2(\widehat{G}, E)$ and Banach-space completeness.
* `Papers.arxiv_2406_10191.sobolevEmbedOfLt`, `Papers.arxiv_2406_10191.sobolevEmbedOfLe`,
  `Papers.arxiv_2406_10191.norm_sobolevEmbedOfLt_le`,
  `Papers.arxiv_2406_10191.sobolevEmbedOfLt_injective`: continuous embedding
  $H_\gamma^t(G, E) \hookrightarrow H_\gamma^s(G, E)$ for $t > s$.
* `Papers.arxiv_2406_10191.sobolevToL2Hilbert`,
  `Papers.arxiv_2406_10191.norm_sobolevToL2Hilbert_le`: continuous embedding
  $H_\gamma^s(G, E) \hookrightarrow L^2(G, E)$ for complex Hilbert spaces $E$
  (see `sobolevToL2OfSummable` in `Papers.arxiv_2406_10191.SobolevEmbeddings` for arbitrary
  complex Banach spaces $E$ under supercritical weight summability).

## Source correspondence

* Section 3 of `arXiv:2406.10191v3`:
  * Definition of $H_\gamma^s(G, E)$ and $\|f\|_{H_\gamma^s}$ (`main.tex:151-156`):
    `SobolevSpace`, `sobolevNorm_sq_eq`, `sobolevNorm_eq`.
  * Theorem 3.1 (`main.tex:158-163`): `sobolevEquivSchatten`,
    `completeSpace_sobolevSpace_hilbert`, `sobolevEquivSchattenOfSummable`,
    `completeSpace_sobolevSpace_of_summable`.
  * Theorem 3.2 (`main.tex:165-170`): `sobolevEmbedOfLt`, `sobolevEmbedOfLe`,
    `norm_sobolevEmbedOfLt_le`, `sobolevEmbedOfLt_injective`.
  * Theorem 3.3 (`main.tex:171-182`): `sobolevToL2Hilbert`, `norm_sobolevToL2Hilbert_le`
    (and `sobolevToL2OfSummable`, `norm_sobolevToL2OfSummable_le` in `SobolevEmbeddings`).

## Formalization Notes

* Theorems 3.1 and 3.3 (`main.tex:158-163, 171-182`) are stated in `arXiv:2406.10191v3` for
  arbitrary complex Banach spaces $E$ by appealing to the isometric Plancherel isomorphism
  $L^2(G, E) \simeq \mathscr{S}_2(\widehat{G}, E)$, which holds when $E$ is a complex Hilbert
  space (or, for completeness and $L^2$ embedding with a weight-dependent constant, under the
  supercritical summability condition
  $\sum_{\sigma \in \widehat{G}} d_\sigma^3 / (1 + \gamma(\sigma)^2)^s < \infty$).
  See `Papers/arxiv_2406_10191/Counterexamples.lean` and `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2406_10191

open CompactGroupHarmonic

/-! ### Bessel-potential weights on sesquilinear families -/

section BesselWeights

variable {G E : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Bessel-potential multiplier
$\varphi(\sigma) \mapsto (1 + \gamma(\sigma)^2)^{s/2}\varphi(\sigma)$ on
$\mathscr{S}(\widehat{G}, E)$. -/
@[expose]
noncomputable def sobolevWeight (γ : UnitaryDual G → ℝ) (s : ℝ)
    (φ : SesqFormSpace G E) : SesqFormSpace G E :=
  fun σ ↦ (((1 + γ σ ^ 2) ^ (s / 2) : ℝ) : ℂ) • φ σ

/-- Unfolding identity for `sobolevWeight`. -/
theorem sobolevWeight_def (γ : UnitaryDual G → ℝ) (s : ℝ) (φ : SesqFormSpace G E) :
    sobolevWeight γ s φ = fun σ ↦ (((1 + γ σ ^ 2) ^ (s / 2) : ℝ) : ℂ) • φ σ :=
  (rfl)

/-- Pointwise evaluation formula for `sobolevWeight`. -/
@[simp, grind =]
theorem sobolevWeight_apply (γ : UnitaryDual G → ℝ) (s : ℝ) (φ : SesqFormSpace G E)
    (σ : UnitaryDual G) (ξ η : repSpace σ) :
    sobolevWeight γ s φ σ ξ η =
      (((1 + γ σ ^ 2) ^ (s / 2) : ℝ) : ℂ) • φ σ ξ η :=
  (rfl)

/-- `sobolevWeight` preserves zero. -/
@[simp]
theorem sobolevWeight_zero (γ : UnitaryDual G → ℝ) (s : ℝ) :
    sobolevWeight γ s (0 : SesqFormSpace G E) = 0 := by
  ext σ ξ η; simp

/-- Additivity of `sobolevWeight`. -/
@[simp]
theorem sobolevWeight_add (γ : UnitaryDual G → ℝ) (s : ℝ) (φ ψ : SesqFormSpace G E) :
    sobolevWeight γ s (φ + ψ) = sobolevWeight γ s φ + sobolevWeight γ s ψ := by
  ext σ ξ η; simp [smul_add]

/-- Scalar homogeneity of `sobolevWeight`. -/
@[simp]
theorem sobolevWeight_smul (γ : UnitaryDual G → ℝ) (s : ℝ) (c : ℂ)
    (φ : SesqFormSpace G E) :
    sobolevWeight γ s (c • φ) = c • sobolevWeight γ s φ := by
  ext σ ξ η; simp [smul_comm _ c]

/-- Negation compatibility of `sobolevWeight`. -/
@[simp]
theorem sobolevWeight_neg (γ : UnitaryDual G → ℝ) (s : ℝ) (φ : SesqFormSpace G E) :
    sobolevWeight γ s (-φ) = -sobolevWeight γ s φ := by
  ext σ ξ η; simp

/-- Subtraction compatibility of `sobolevWeight`. -/
@[simp]
theorem sobolevWeight_sub (γ : UnitaryDual G → ℝ) (s : ℝ) (φ ψ : SesqFormSpace G E) :
    sobolevWeight γ s (φ - ψ) = sobolevWeight γ s φ - sobolevWeight γ s ψ := by
  ext σ ξ η; simp [smul_sub]

/-- Composition law for `sobolevWeight`. -/
theorem sobolevWeight_add_exp (γ : UnitaryDual G → ℝ) (s₁ s₂ : ℝ)
    (φ : SesqFormSpace G E) :
    sobolevWeight γ s₁ (sobolevWeight γ s₂ φ) = sobolevWeight γ (s₁ + s₂) φ := by
  ext σ ξ η
  simp only [sobolevWeight_apply, smul_smul, ← Complex.ofReal_mul]
  congr 2
  rw [← Real.rpow_add (by positivity)]
  ring_nf

/-- Zero-exponent identity for `sobolevWeight`. -/
@[simp]
theorem sobolevWeight_zero_exp (γ : UnitaryDual G → ℝ) (φ : SesqFormSpace G E) :
    sobolevWeight γ 0 φ = φ := by
  ext σ ξ η; simp

/-- Characterization of $\mathscr{S}_2(\widehat{G}, E)$ membership for Bessel-weighted
sesquilinear families `sobolevWeight γ s φ`. -/
theorem memSchattenSeq_two_sobolevWeight_iff (γ : UnitaryDual G → ℝ) (s : ℝ)
    (φ : SesqFormSpace G E) :
    CompactGroupHarmonic.MemSchattenSeq (repModel (G := G)) 2 (sobolevWeight γ s φ) ↔
      Summable fun σ : UnitaryDual G ↦
        (repDim σ : ℝ) * (1 + γ σ ^ 2) ^ s *
          ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
            ‖φ σ (repBasis σ j) (repBasis σ i)‖ ^ 2 := by
  rw [← memSchattenSpace_iff_memSchattenSeq, memSchattenSpace_two_iff]
  refine summable_congr fun σ ↦ ?_
  have hbase : 0 < 1 + γ σ ^ 2 := by positivity
  have hw : 0 ≤ (1 + γ σ ^ 2) ^ (s / 2) := Real.rpow_nonneg hbase.le (s / 2)
  have hterm : ∀ i j : Fin (repDim σ),
      ‖sobolevWeight γ s φ σ (repBasis σ j) (repBasis σ i)‖ ^ 2 =
        (1 + γ σ ^ 2) ^ s * ‖φ σ (repBasis σ j) (repBasis σ i)‖ ^ 2 := by
    intro i j
    rw [sobolevWeight_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hw,
      mul_pow, ← Real.rpow_natCast ((1 + γ σ ^ 2) ^ (s / 2)) 2, ← Real.rpow_mul hbase.le]
    ring_nf
  simp_rw [hterm, ← Finset.mul_sum]
  ring

end BesselWeights

/-! ### Definition and normed-space structure of $H_\gamma^s(G, E)$ -/

section SobolevSpaceDef

/-- The weighted vector-valued Sobolev space $H_\gamma^s(G, E)$ consisting of functions
$f \in L^2(G, E)$ satisfying
$\sum_{\sigma \in \widehat{G}} d_\sigma (1 + \gamma(\sigma)^2)^s \sum_{i,j}
\|\widehat{f}(\sigma)(\xi_j^\sigma, \xi_i^\sigma)\|_E^2 < \infty$. -/
@[ext]
structure SobolevSpace (G E : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (γ : UnitaryDual G → ℝ) (s : ℝ) where
  /-- The underlying $L^2(G, E)$ equivalence class. -/
  toLp : MeasureTheory.Lp E 2 (TauCeti.haarProb G)
  /-- Summability of the weighted squared Fourier coefficients. -/
  mem_sobolev :
    Summable fun σ : UnitaryDual G ↦
      (repDim σ : ℝ) * (1 + γ σ ^ 2) ^ s *
        ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
          ‖fourierTransformLp toLp σ (repBasis σ j) (repBasis σ i)‖ ^ 2

namespace SobolevSpace

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {γ : UnitaryDual G → ℝ} {s : ℝ}

/-- Injectivity of the forgetful map `SobolevSpace.toLp`. -/
theorem toLp_injective :
    Function.Injective (toLp (G := G) (E := E) (γ := γ) (s := s)) :=
  fun _ _ h ↦ SobolevSpace.ext h

noncomputable instance instAddCommGroup :
    AddCommGroup (SobolevSpace G E γ s) :=
  let raw : SobolevSpace G E γ s → SchattenSpace G E 2 := fun f ↦
    ⟨sobolevWeight γ s (fourierTransformLp f.toLp),
      (memSchattenSeq_two_sobolevWeight_iff γ s (fourierTransformLp f.toLp)).2 f.mem_sobolev⟩
  let _ : Zero (SobolevSpace G E γ s) := ⟨⟨0, by
    rw [← memSchattenSeq_two_sobolevWeight_iff, fourierTransformLp_zero, sobolevWeight_zero]
    exact (0 : SchattenSpace G E 2).mem_schatten⟩⟩
  let _ : Add (SobolevSpace G E γ s) := ⟨fun f g ↦ ⟨f.toLp + g.toLp, by
    rw [← memSchattenSeq_two_sobolevWeight_iff, fourierTransformLp_add, sobolevWeight_add]
    exact (raw f + raw g).mem_schatten⟩⟩
  let _ : Neg (SobolevSpace G E γ s) := ⟨fun f ↦ ⟨-f.toLp, by
    rw [← memSchattenSeq_two_sobolevWeight_iff, fourierTransformLp_neg, sobolevWeight_neg]
    exact (-raw f).mem_schatten⟩⟩
  let _ : Sub (SobolevSpace G E γ s) := ⟨fun f g ↦ ⟨f.toLp - g.toLp, by
    rw [← memSchattenSeq_two_sobolevWeight_iff, fourierTransformLp_sub, sobolevWeight_sub]
    exact (raw f - raw g).mem_schatten⟩⟩
  let _ : SMul ℕ (SobolevSpace G E γ s) := ⟨fun n f ↦ ⟨n • f.toLp, by
    rw [← memSchattenSeq_two_sobolevWeight_iff, ← Nat.cast_smul_eq_nsmul ℂ n f.toLp,
      fourierTransformLp_smul, sobolevWeight_smul]
    exact ((n : ℂ) • raw f).mem_schatten⟩⟩
  let _ : SMul ℤ (SobolevSpace G E γ s) := ⟨fun z f ↦ ⟨z • f.toLp, by
    rw [← memSchattenSeq_two_sobolevWeight_iff, ← Int.cast_smul_eq_zsmul ℂ z f.toLp,
      fourierTransformLp_smul, sobolevWeight_smul]
    exact ((z : ℂ) • raw f).mem_schatten⟩⟩
  fast_instance% toLp_injective.addCommGroup toLp
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance instModule :
    Module ℂ (SobolevSpace G E γ s) :=
  let raw : SobolevSpace G E γ s → SchattenSpace G E 2 := fun f ↦
    ⟨sobolevWeight γ s (fourierTransformLp f.toLp),
      (memSchattenSeq_two_sobolevWeight_iff γ s (fourierTransformLp f.toLp)).2 f.mem_sobolev⟩
  let _ : SMul ℂ (SobolevSpace G E γ s) := ⟨fun c f ↦ ⟨c • f.toLp, by
    rw [← memSchattenSeq_two_sobolevWeight_iff, fourierTransformLp_smul, sobolevWeight_smul]
    exact (c • raw f).mem_schatten⟩⟩
  fast_instance% toLp_injective.module ℂ
    { toFun := toLp, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

/-- Projection of `0 : SobolevSpace G E γ s` to `Lp E 2 (haarProb G)`. -/
@[simp]
theorem zero_toLp : (0 : SobolevSpace G E γ s).toLp = 0 := rfl

/-- Projection of addition in `SobolevSpace G E γ s` to `Lp E 2 (haarProb G)`. -/
@[simp]
theorem add_toLp (f g : SobolevSpace G E γ s) : (f + g).toLp = f.toLp + g.toLp := rfl

/-- Projection of negation in `SobolevSpace G E γ s` to `Lp E 2 (haarProb G)`. -/
@[simp]
theorem neg_toLp (f : SobolevSpace G E γ s) : (-f).toLp = -f.toLp := rfl

/-- Projection of subtraction in `SobolevSpace G E γ s` to `Lp E 2 (haarProb G)`. -/
@[simp]
theorem sub_toLp (f g : SobolevSpace G E γ s) : (f - g).toLp = f.toLp - g.toLp := rfl

/-- Projection of scalar multiplication in `SobolevSpace G E γ s` to `Lp E 2 (haarProb G)`. -/
@[simp]
theorem smul_toLp (c : ℂ) (f : SobolevSpace G E γ s) : (c • f).toLp = c • f.toLp := rfl

noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (SobolevSpace G E γ s) :=
  let raw : SobolevSpace G E γ s → SchattenSpace G E 2 := fun f ↦
    ⟨sobolevWeight γ s (fourierTransformLp f.toLp),
      (memSchattenSeq_two_sobolevWeight_iff γ s (fourierTransformLp f.toLp)).2 f.mem_sobolev⟩
  fast_instance% AddGroupNorm.toNormedAddCommGroup
    { toFun := fun f ↦ ‖raw f‖
      map_zero' := by
        have h : raw (0 : SobolevSpace G E γ s) = 0 :=
          SchattenSeq.ext (funext fun σ ↦ by ext ξ η; simp [raw])
        rw [h, norm_zero]
      neg' := fun f ↦ by
        have h : raw (-f) = -raw f :=
          SchattenSeq.ext (funext fun σ ↦ by ext ξ η; simp [raw])
        rw [h, norm_neg]
      add_le' := fun f g ↦ by
        have h : raw (f + g) = raw f + raw g :=
          SchattenSeq.ext (funext fun σ ↦ by ext ξ η; simp [raw])
        rw [h]
        exact norm_add_le _ _
      eq_zero_of_map_eq_zero' := fun f hf ↦ by
        have h0 : raw (0 : SobolevSpace G E γ s) = 0 :=
          SchattenSeq.ext (funext fun σ ↦ by ext ξ η; simp [raw])
        have hraw : raw f = raw 0 := (norm_eq_zero.1 hf).trans h0.symm
        have hfour : fourierTransformLp f.toLp = 0 := by
          ext σ ξ η
          have hi := DFunLike.congr_fun
            (DFunLike.congr_fun (congrFun (congrArg SchattenSeq.toSesq hraw) σ) ξ) η
          simp only [raw, sobolevWeight_apply, zero_toLp, fourierTransformLp_zero,
            Pi.zero_apply, LinearMap.zero_apply, smul_zero] at hi
          have hpos : 0 < (1 + γ σ ^ 2) ^ (s / 2) :=
            Real.rpow_pos_of_pos (by positivity) (s / 2)
          exact (smul_eq_zero.1 hi).resolve_left (Complex.ofReal_ne_zero.mpr hpos.ne')
        exact SobolevSpace.ext (by simpa only [zero_toLp] using
          eq_zero_of_fourierTransformLp_eq_zero 2 hfour) }

noncomputable instance instNormedSpace :
    NormedSpace ℂ (SobolevSpace G E γ s) where
  norm_smul_le c f := by
    let raw : SobolevSpace G E γ s → SchattenSpace G E 2 := fun g ↦
      ⟨sobolevWeight γ s (fourierTransformLp g.toLp),
        (memSchattenSeq_two_sobolevWeight_iff γ s (fourierTransformLp g.toLp)).2 g.mem_sobolev⟩
    have hsmul : raw (c • f) = c • raw f :=
      SchattenSeq.ext (funext fun σ ↦ by ext ξ η; simp [raw])
    change ‖raw (c • f)‖ ≤ ‖c‖ * ‖raw f‖
    rw [hsmul]
    exact norm_smul_le c _

end SobolevSpace

end SobolevSpaceDef

/-! ### Norm identities and isometric embedding into $\mathscr{S}_2(\widehat{G}, E)$ -/

section NormAndSchattenEmbedding

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {γ : UnitaryDual G → ℝ} {s : ℝ}

/-- Linear isometry $f \mapsto (1 + \gamma(\sigma)^2)^{s/2}\widehat{f}$ from
`SobolevSpace G E γ s` into `SchattenSpace G E 2`. -/
@[expose]
noncomputable def sobolevToSchatten :
    SobolevSpace G E γ s →ₗᵢ[ℂ] SchattenSpace G E 2 where
  toFun f :=
    ⟨sobolevWeight γ s (fourierTransformLp f.toLp),
      (memSchattenSeq_two_sobolevWeight_iff γ s (fourierTransformLp f.toLp)).2 f.mem_sobolev⟩
  map_add' f g := SchattenSeq.ext (funext fun σ ↦ by ext ξ η; simp)
  map_smul' c f := SchattenSeq.ext (funext fun σ ↦ by ext ξ η; simp)
  norm_map' _ := rfl

/-- Projection identity for `sobolevToSchatten`. -/
@[simp]
theorem sobolevToSchatten_toSesq (f : SobolevSpace G E γ s) :
    (sobolevToSchatten f).toSesq = sobolevWeight γ s (fourierTransformLp f.toLp) :=
  rfl

/-- Squared norm formula for $H_\gamma^s(G, E)$:
$\|f\|_{H_\gamma^s}^2 = \sum_{\sigma \in \widehat{G}} d_\sigma (1 + \gamma(\sigma)^2)^s
\sum_{i,j} \|\widehat{f}(\sigma)(\xi_j^\sigma, \xi_i^\sigma)\|_E^2$. -/
theorem sobolevNorm_sq_eq (f : SobolevSpace G E γ s) :
    ‖f‖ ^ 2 = ∑' σ : UnitaryDual G, (repDim σ : ℝ) * (1 + γ σ ^ 2) ^ s *
      ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
        ‖fourierTransformLp f.toLp σ (repBasis σ j) (repBasis σ i)‖ ^ 2 := by
  have hnorm : ‖f‖ = ‖sobolevToSchatten f‖ := rfl
  have h2 := schattenNorm_rpow_eq two_ne_zero ENNReal.ofNat_ne_top (sobolevToSchatten f)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h2
  rw [hnorm, h2]
  refine tsum_congr fun σ ↦ ?_
  have hbase : 0 < 1 + γ σ ^ 2 := by positivity
  have hw : 0 ≤ (1 + γ σ ^ 2) ^ (s / 2) := Real.rpow_nonneg hbase.le (s / 2)
  have hterm : ∀ i j : Fin (repDim σ),
      ‖(sobolevToSchatten f).toSesq σ (repBasis σ j) (repBasis σ i)‖ ^ 2 =
        (1 + γ σ ^ 2) ^ s *
          ‖fourierTransformLp f.toLp σ (repBasis σ j) (repBasis σ i)‖ ^ 2 := by
    intro i j
    rw [sobolevToSchatten_toSesq, sobolevWeight_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hw, mul_pow, ← Real.rpow_natCast ((1 + γ σ ^ 2) ^ (s / 2)) 2,
      ← Real.rpow_mul hbase.le]
    ring_nf
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Norm formula for $H_\gamma^s(G, E)$:
$\|f\|_{H_\gamma^s} = \left(\sum_{\sigma \in \widehat{G}} d_\sigma (1 + \gamma(\sigma)^2)^s
\sum_{i,j} \|\widehat{f}(\sigma)(\xi_j^\sigma, \xi_i^\sigma)\|_E^2\right)^{1/2}$. -/
theorem sobolevNorm_eq (f : SobolevSpace G E γ s) :
    ‖f‖ = (∑' σ : UnitaryDual G, (repDim σ : ℝ) * (1 + γ σ ^ 2) ^ s *
      ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
        ‖fourierTransformLp f.toLp σ (repBasis σ j) (repBasis σ i)‖ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [← sobolevNorm_sq_eq f, ← Real.rpow_natCast ‖f‖ 2, ← Real.rpow_mul (norm_nonneg f)]
  norm_num

end NormAndSchattenEmbedding

/-! ### Unified Hölder–block estimate for Bessel-weighted sequence families -/

section HolderUnweight

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [NormedSpace ℂ E] in
private lemma block_rpow_le_dim_mul {n : ℕ} {α : ℝ} (hn : 0 < n) (hα_pos : 0 < α)
    (hα_le : α ≤ 2) (g : Fin n → Fin n → E) :
    ∑ i : Fin n, ∑ j : Fin n, ‖g j i‖ ^ α ≤
      (n : ℝ) ^ (2 - α) *
        ((∑ i : Fin n, ∑ j : Fin n, ‖g j i‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ α := by
  have hd_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ‖g j i‖ ^ α :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hB_nonneg : 0 ≤ (∑ i : Fin n, ∑ j : Fin n, ‖g j i‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) _
  have hcmp := sum_rpow_le_rpow_sum_rpow
    (Finset.univ : Finset (Fin n × Fin n)) (f := fun ij ↦ ‖g ij.2 ij.1‖)
    (fun _ _ ↦ norm_nonneg _) hα_pos hα_le
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← sq, Nat.cast_pow,
    Fintype.sum_prod_type] at hcmp
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg hsum_nonneg (1 / α)) hcmp hα_pos.le
  rw [← Real.rpow_mul hsum_nonneg, one_div_mul_cancel hα_pos.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg (sq_nonneg _) _) hB_nonneg,
    ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hd_pos.le, ← Real.rpow_mul hd_pos.le] at hr
  refine hr.trans_eq ?_
  congr 2
  simp only [Nat.cast_ofNat]
  field_simp [hα_pos.ne']

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- Unified Hölder and representation-block estimate: if
$\sum_{\sigma \in \widehat{G}} d_\sigma^3 / (1 + \gamma(\sigma)^2)^t < \infty$ and
$(2 - \alpha) t = \alpha s$ with $0 < \alpha \le 2$, then for every $\psi \in
\mathscr{S}_2(\widehat{G}, E)$, the unweighted family `sobolevWeight γ (-s) ψ.toSesq` lies in
$\mathscr{S}_\alpha(\widehat{G}, E)$ with norm bounded by
$(\sum_{\sigma \in \widehat{G}} d_\sigma^3 / (1 + \gamma(\sigma)^2)^t)^{1/\alpha - 1/2}
\|\psi\|_{\mathscr{S}_2}$. -/
theorem memSchattenSpace_unweight_and_norm_le
    {γ : UnitaryDual G → ℝ} {s t α p₁ p₂ : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 2)
    (hp : p₁.HolderConjugate p₂) (hp₁ : p₁ = 2 / α)
    (hst_eq : (2 - α) * t = α * s)
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ t)
    (ψ : SchattenSpace G E 2) :
    MemSchattenSpace (ENNReal.ofReal α) (sobolevWeight γ (-s) ψ.toSesq) ∧
      (∑' σ : UnitaryDual G, (repDim σ : ℝ) *
        ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
          ‖sobolevWeight γ (-s) ψ.toSesq σ (repBasis σ j) (repBasis σ i)‖ ^ α) ^ (1 / α) ≤
        (∑' σ : UnitaryDual G, (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ t) ^ (1 / α - 1 / 2) *
          ‖ψ‖ := by
  let φ : SesqFormSpace G E := sobolevWeight γ (-s) ψ.toSesq
  let B : UnitaryDual G → ℝ := fun σ ↦
    (∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
      ‖ψ.toSesq σ (repBasis σ j) (repBasis σ i)‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
  have hB_nonneg : ∀ σ : UnitaryDual G, 0 ≤ B σ := fun σ ↦
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) _
  let U : UnitaryDual G → ℝ := fun σ ↦ ((repDim σ : ℝ) * B σ ^ 2) ^ (α / 2)
  let V : UnitaryDual G → ℝ := fun σ ↦
    ((repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ t) ^ (1 - α / 2)
  have hU_nonneg : ∀ σ : UnitaryDual G, 0 ≤ U σ := fun σ ↦
    Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) _
  have hV_nonneg : ∀ σ : UnitaryDual G, 0 ≤ V σ := fun σ ↦
    Real.rpow_nonneg (div_nonneg (pow_nonneg (Nat.cast_nonneg _) 3)
      (Real.rpow_nonneg (by positivity) _)) _
  have hp₂ : p₂ = (1 - α / 2)⁻¹ := by
    have hinv : p₁⁻¹ + p₂⁻¹ = 1 := hp.inv_add_inv_eq_one
    have hp₁_inv : p₁⁻¹ = α / 2 := by rw [hp₁, inv_div]
    have h1 : p₂⁻¹ = 1 - α / 2 := by linarith
    rw [← inv_inv p₂, h1]
  have hU_pow : ∀ σ : UnitaryDual G, U σ ^ p₁ =
      (repDim σ : ℝ) * ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
        ‖ψ.toSesq σ (repBasis σ j) (repBasis σ i)‖ ^ 2 := by
    intro σ
    have hbase : 0 ≤ (repDim σ : ℝ) * B σ ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have hexp : α / 2 * p₁ = 1 := by rw [hp₁]; field_simp [hα_pos.ne']
    rw [← Real.rpow_mul hbase, hexp, Real.rpow_one]
    congr 1; dsimp only [B]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    simp
  have hV_pow : ∀ σ : UnitaryDual G, V σ ^ p₂ = (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ t := by
    intro σ
    have hp₂_pos : 0 < p₂ := hp.symm.pos
    have h1a : 1 - α / 2 ≠ 0 := by rw [hp₂, inv_pos] at hp₂_pos; exact hp₂_pos.ne'
    have hbase : 0 ≤ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ t :=
      div_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) (Real.rpow_nonneg (by positivity) _)
    rw [← Real.rpow_mul hbase, hp₂, mul_inv_cancel₀ h1a, Real.rpow_one]
  have hU_sum : Summable fun σ : UnitaryDual G ↦ U σ ^ p₁ := by
    simp_rw [hU_pow]; exact (memSchattenSpace_two_iff ψ.toSesq).1 ψ.mem_schatten
  have hV_sum : Summable fun σ : UnitaryDual G ↦ V σ ^ p₂ := by simp_rw [hV_pow]; exact hsum
  have hholder := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    hp hU_nonneg hV_nonneg hU_sum hV_sum
  have hterm_le : ∀ σ : UnitaryDual G,
      (repDim σ : ℝ) * ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
        ‖φ σ (repBasis σ j) (repBasis σ i)‖ ^ α ≤ U σ * V σ := by
    intro σ
    have hd_pos : (0 : ℝ) < repDim σ := Nat.cast_pos.2 (repDim_pos σ)
    have hw_pos : 0 < 1 + γ σ ^ 2 := by positivity
    have hblock := block_rpow_le_dim_mul (repDim_pos σ) hα_pos hα_le
      fun j i ↦ ψ.toSesq σ (repBasis σ j) (repBasis σ i)
    have hφ_sum : (repDim σ : ℝ) * ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
        ‖φ σ (repBasis σ j) (repBasis σ i)‖ ^ α =
        (repDim σ : ℝ) * (1 + γ σ ^ 2) ^ (-(α * s / 2)) *
          ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
            ‖ψ.toSesq σ (repBasis σ j) (repBasis σ i)‖ ^ α := by
      have hwt : 0 ≤ (1 + γ σ ^ 2) ^ (-s / 2) := Real.rpow_nonneg hw_pos.le (-s / 2)
      have hin : ∀ i j : Fin (repDim σ),
          ‖φ σ (repBasis σ j) (repBasis σ i)‖ ^ α =
            (1 + γ σ ^ 2) ^ (-(α * s / 2)) *
              ‖ψ.toSesq σ (repBasis σ j) (repBasis σ i)‖ ^ α := by
        intro i j; dsimp only [φ]
        rw [sobolevWeight_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hwt,
          Real.mul_rpow hwt (norm_nonneg _), ← Real.rpow_mul hw_pos.le]
        ring_nf
      simp_rw [hin, ← Finset.mul_sum]; ring
    have hUV_eq : U σ * V σ =
        (repDim σ : ℝ) ^ (3 - α) * (1 + γ σ ^ 2) ^ (-(α * s / 2)) * B σ ^ α := by
      have hV_eq : V σ = ((repDim σ : ℝ) ^ 3 * (1 + γ σ ^ 2) ^ (-t)) ^ (1 - α / 2) := by
        dsimp only [V]
        rw [Real.rpow_neg hw_pos.le t, ← div_eq_mul_inv]
      dsimp only [U]
      rw [hV_eq, Real.mul_rpow hd_pos.le (sq_nonneg _), ← Real.rpow_natCast (B σ) 2,
        ← Real.rpow_mul (hB_nonneg σ),
        Real.mul_rpow (pow_nonneg hd_pos.le 3) (Real.rpow_nonneg hw_pos.le (-t)),
        ← Real.rpow_natCast (repDim σ : ℝ) 3, ← Real.rpow_mul hd_pos.le,
        ← Real.rpow_mul hw_pos.le]
      simp only [Nat.cast_ofNat]
      have hB_exp : (2 : ℝ) * (α / 2) = α := by ring
      have hd_exp : (repDim σ : ℝ) ^ ((α / 2) + (3 : ℝ) * (1 - α / 2)) =
          (repDim σ : ℝ) ^ (3 - α) := by congr 1; ring
      have hw_exp : (1 + γ σ ^ 2) ^ ((-t) * (1 - α / 2)) =
          (1 + γ σ ^ 2) ^ (-(α * s / 2)) := by congr 1; linarith
      rw [hB_exp]
      calc (repDim σ : ℝ) ^ (α / 2) * B σ ^ α *
            ((repDim σ : ℝ) ^ ((3 : ℝ) * (1 - α / 2)) *
              (1 + γ σ ^ 2) ^ ((-t) * (1 - α / 2)))
          = ((repDim σ : ℝ) ^ (α / 2) * (repDim σ : ℝ) ^ ((3 : ℝ) * (1 - α / 2))) *
              (1 + γ σ ^ 2) ^ ((-t) * (1 - α / 2)) * B σ ^ α := by ring
        _ = (repDim σ : ℝ) ^ (3 - α) * (1 + γ σ ^ 2) ^ (-(α * s / 2)) * B σ ^ α := by
            rw [← Real.rpow_add hd_pos, hd_exp, hw_exp]
    rw [hφ_sum, hUV_eq]
    calc (repDim σ : ℝ) * (1 + γ σ ^ 2) ^ (-(α * s / 2)) *
          ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
            ‖ψ.toSesq σ (repBasis σ j) (repBasis σ i)‖ ^ α
        ≤ (repDim σ : ℝ) * (1 + γ σ ^ 2) ^ (-(α * s / 2)) *
            ((repDim σ : ℝ) ^ (2 - α) * B σ ^ α) := by gcongr
      _ = ((repDim σ : ℝ) ^ (1 : ℝ) * (repDim σ : ℝ) ^ (2 - α)) *
            (1 + γ σ ^ 2) ^ (-(α * s / 2)) * B σ ^ α := by rw [Real.rpow_one]; ring
      _ = (repDim σ : ℝ) ^ (3 - α) * (1 + γ σ ^ 2) ^ (-(α * s / 2)) * B σ ^ α := by
          rw [← Real.rpow_add hd_pos]; ring_nf
  have hmem : MemSchattenSpace (ENNReal.ofReal α) φ := by
    rw [memSchattenSpace_ofReal_iff hα_pos]
    exact Summable.of_nonneg_of_le (fun σ ↦ mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _)) hterm_le hholder.1
  refine ⟨hmem, ?_⟩
  have hφ_tsum_nonneg : 0 ≤ ∑' σ : UnitaryDual G, (repDim σ : ℝ) *
      ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
        ‖φ σ (repBasis σ j) (repBasis σ i)‖ ^ α :=
    tsum_nonneg fun σ ↦ mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have htsum_le := (((memSchattenSpace_ofReal_iff hα_pos φ).1 hmem).tsum_le_tsum hterm_le
    hholder.1).trans hholder.2
  have hrpow_le := Real.rpow_le_rpow hφ_tsum_nonneg htsum_le (one_div_pos.2 hα_pos).le
  have hU_tsum_eq : ∑' σ : UnitaryDual G, U σ ^ p₁ = ‖ψ‖ ^ (2 : ℝ) := by
    simp_rw [hU_pow]
    have h2 := schattenNorm_rpow_eq two_ne_zero ENNReal.ofNat_ne_top ψ
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h2
    rw [Real.rpow_two]
    exact h2.symm
  have hV_tsum_eq : ∑' σ : UnitaryDual G, V σ ^ p₂ =
      ∑' σ : UnitaryDual G, (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ t := by simp_rw [hV_pow]
  rw [hU_tsum_eq, hV_tsum_eq,
    Real.mul_rpow (Real.rpow_nonneg (Real.rpow_nonneg (norm_nonneg ψ) 2) _)
      (Real.rpow_nonneg (tsum_nonneg fun σ ↦ div_nonneg (pow_nonneg (Nat.cast_nonneg _) 3)
        (Real.rpow_nonneg (by positivity) _)) _),
    ← Real.rpow_mul (Real.rpow_nonneg (norm_nonneg ψ) 2), ← Real.rpow_mul (norm_nonneg ψ),
    ← Real.rpow_mul (tsum_nonneg fun σ ↦ div_nonneg (pow_nonneg (Nat.cast_nonneg _) 3)
      (Real.rpow_nonneg (by positivity) _))] at hrpow_le
  refine hrpow_le.trans_eq ?_
  have hexpU : (2 : ℝ) * ((1 / p₁) * (1 / α)) = 1 := by rw [hp₁]; field_simp [hα_pos.ne']
  have hexpV : (1 / p₂) * (1 / α) = 1 / α - 1 / 2 := by rw [hp₂]; field_simp [hα_pos.ne']
  rw [hexpU, Real.rpow_one, hexpV, mul_comm]

end HolderUnweight

/-! ### Completeness of $H_\gamma^s(G, E)$ (Theorem 3.1) -/

section Completeness

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- For $0 \le s$, the negative-exponent Bessel weight preserves
$\mathscr{S}_2(\widehat{G}, E)$. -/
theorem memSchattenSeq_sobolevWeight_neg
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (γ : UnitaryDual G → ℝ) {s : ℝ} (hs : 0 ≤ s) (ψ : SchattenSpace G E 2) :
    CompactGroupHarmonic.MemSchattenSeq (repModel (G := G)) 2
      (sobolevWeight γ (-s) ψ.toSesq) := by
  rw [memSchattenSeq_two_sobolevWeight_iff]
  refine Summable.of_nonneg_of_le (fun σ ↦ ?_) (fun σ ↦ ?_)
    ((memSchattenSpace_two_iff ψ.toSesq).1 ψ.mem_schatten)
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by positivity) _))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · have hle1 : (1 + γ σ ^ 2) ^ (-s) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg (γ σ)]) (by linarith)
    calc (repDim σ : ℝ) * (1 + γ σ ^ 2) ^ (-s) *
          ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
            ‖ψ.toSesq σ (repBasis σ j) (repBasis σ i)‖ ^ 2
        ≤ (repDim σ : ℝ) * 1 *
            ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
              ‖ψ.toSesq σ (repBasis σ j) (repBasis σ i)‖ ^ 2 := by gcongr
      _ = (repDim σ : ℝ) *
            ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
              ‖ψ.toSesq σ (repBasis σ j) (repBasis σ i)‖ ^ 2 := by rw [mul_one]

section HilbertCompleteness

variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Inverse isometric map $\mathscr{S}_2(\widehat{G}, E) \to H_\gamma^s(G, E)$ when $E$ is a
complex Hilbert space and $0 \le s$. -/
@[expose]
noncomputable def schattenToSobolev (γ : UnitaryDual G → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    SchattenSpace G E 2 →ₗᵢ[ℂ] SobolevSpace G E γ s where
  toFun ψ :=
    ⟨hilbertFourierSynthesis (unitaryDualSkeleton G)
        ⟨sobolevWeight γ (-s) ψ.toSesq, memSchattenSeq_sobolevWeight_neg γ hs ψ⟩,
      by
        rw [← memSchattenSeq_two_sobolevWeight_iff]
        have hfour : fourierTransformLp (hilbertFourierSynthesis (unitaryDualSkeleton G)
            ⟨sobolevWeight γ (-s) ψ.toSesq, memSchattenSeq_sobolevWeight_neg γ hs ψ⟩) =
            sobolevWeight γ (-s) ψ.toSesq := by
          ext σ ξ η
          rw [fourierTransformLp_apply, fourierTransformFun_eq_fourierSesqFun,
            ← lpFourierSesq_apply,
            lpFourierSesq_hilbertFourierSynthesis (unitaryDualSkeleton G) _ σ]
        rw [hfour, sobolevWeight_add_exp, add_neg_cancel, sobolevWeight_zero_exp]
        exact ψ.mem_schatten⟩
  map_add' ψ₁ ψ₂ := by
    ext : 1
    rw [SobolevSpace.add_toLp, ← map_add (hilbertFourierSynthesis (unitaryDualSkeleton G))]
    exact congrArg (hilbertFourierSynthesis (unitaryDualSkeleton G))
      (SchattenSeq.ext (funext fun σ ↦ by ext ξ η; simp))
  map_smul' c ψ := by
    ext : 1
    rw [SobolevSpace.smul_toLp, ← map_smul (hilbertFourierSynthesis (unitaryDualSkeleton G))]
    exact congrArg (hilbertFourierSynthesis (unitaryDualSkeleton G))
      (SchattenSeq.ext (funext fun σ ↦ by ext ξ η; simp))
  norm_map' ψ := by
    have hnorm : ∀ (g : SobolevSpace G E γ s), ‖g‖ = ‖sobolevToSchatten g‖ := fun _ ↦ rfl
    rw [hnorm]
    congr 1
    refine SchattenSeq.ext (funext fun σ ↦ ?_); ext ξ η
    rw [sobolevToSchatten_toSesq, sobolevWeight_apply]
    change (((1 + γ σ ^ 2) ^ (s / 2) : ℝ) : ℂ) •
      fourierTransformLp (hilbertFourierSynthesis (unitaryDualSkeleton G)
        ⟨sobolevWeight γ (-s) ψ.toSesq, memSchattenSeq_sobolevWeight_neg γ hs ψ⟩) σ ξ η =
      ψ.toSesq σ ξ η
    rw [fourierTransformLp_apply, fourierTransformFun_eq_fourierSesqFun,
      ← lpFourierSesq_apply,
      lpFourierSesq_hilbertFourierSynthesis (unitaryDualSkeleton G) _ σ]
    change (((1 + γ σ ^ 2) ^ (s / 2) : ℝ) : ℂ) • sobolevWeight γ (-s) ψ.toSesq σ ξ η =
      ψ.toSesq σ ξ η
    rw [← sobolevWeight_apply, sobolevWeight_add_exp, add_neg_cancel, sobolevWeight_zero_exp]

/-- Isometric bijection $H_\gamma^s(G, E) \simeq \mathscr{S}_2(\widehat{G}, E)$ via
$f \mapsto (1 + \gamma(\sigma)^2)^{s/2}\widehat{f}$ when $E$ is a complex Hilbert space and
$0 \le s$. -/
@[expose]
noncomputable def sobolevEquivSchatten (γ : UnitaryDual G → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    SobolevSpace G E γ s ≃ₗᵢ[ℂ] SchattenSpace G E 2 where
  toLinearEquiv :=
    { toFun := sobolevToSchatten
      invFun := schattenToSobolev γ hs
      left_inv := fun f ↦ by
        ext : 1
        dsimp only [schattenToSobolev, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        have heq : (⟨sobolevWeight γ (-s) (sobolevToSchatten f).toSesq,
            memSchattenSeq_sobolevWeight_neg γ hs (sobolevToSchatten f)⟩ :
            SchattenSpace G E 2) = lpToSchattenTwo (unitaryDualSkeleton G) f.toLp := by
          refine SchattenSeq.ext (funext fun σ ↦ ?_); ext ξ η
          change sobolevWeight γ (-s) (sobolevToSchatten f).toSesq σ ξ η =
            (lpToSchattenTwo (unitaryDualSkeleton G) f.toLp).toSesq σ ξ η
          rw [sobolevToSchatten_toSesq, sobolevWeight_add_exp, neg_add_cancel,
            sobolevWeight_zero_exp, lpToSchattenTwo_toSesq]
          rfl
        rw [heq, hilbertFourierSynthesis_lpToSchattenTwo]
      right_inv := fun ψ ↦ by
        refine SchattenSeq.ext (funext fun σ ↦ ?_); ext ξ η
        rw [sobolevToSchatten_toSesq, sobolevWeight_apply]
        dsimp only [schattenToSobolev, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        rw [fourierTransformLp_apply, fourierTransformFun_eq_fourierSesqFun,
          ← lpFourierSesq_apply,
          lpFourierSesq_hilbertFourierSynthesis (unitaryDualSkeleton G) _ σ]
        change (((1 + γ σ ^ 2) ^ (s / 2) : ℝ) : ℂ) • sobolevWeight γ (-s) ψ.toSesq σ ξ η =
          ψ.toSesq σ ξ η
        rw [← sobolevWeight_apply, sobolevWeight_add_exp, add_neg_cancel, sobolevWeight_zero_exp]
      map_add' := LinearIsometry.map_add sobolevToSchatten
      map_smul' := LinearIsometry.map_smul sobolevToSchatten }
  norm_map' := sobolevToSchatten.norm_map

/-- Forward evaluation of `sobolevEquivSchatten`. -/
@[simp]
theorem sobolevEquivSchatten_apply (γ : UnitaryDual G → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (f : SobolevSpace G E γ s) :
    sobolevEquivSchatten γ hs f = sobolevToSchatten f := rfl

/-- Inverse evaluation of `sobolevEquivSchatten`. -/
@[simp]
theorem sobolevEquivSchatten_symm_apply (γ : UnitaryDual G → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (ψ : SchattenSpace G E 2) :
    (sobolevEquivSchatten γ hs).symm ψ = schattenToSobolev γ hs ψ := rfl

/-- Completeness of $H_\gamma^s(G, E)$ when $E$ is a complex Hilbert space and $0 \le s$. -/
theorem completeSpace_sobolevSpace_hilbert (γ : UnitaryDual G → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    CompleteSpace (SobolevSpace G E γ s) :=
  (sobolevEquivSchatten (G := G) (E := E) γ hs).toIsometryEquiv.completeSpace_iff.2
    inferInstance

end HilbertCompleteness

section BanachCompleteness

variable [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [NormedSpace ℂ E] [CompleteSpace E] in
private lemma memLp_continuousMap_two (g : C(G, E)) :
    MeasureTheory.MemLp g 2 (TauCeti.haarProb G) :=
  MeasureTheory.MemLp.of_bound (TauCeti.integrable_continuousMap G g).aestronglyMeasurable ‖g‖
    (Eventually.of_forall g.norm_coe_le_norm)

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [CompleteSpace E] in
private lemma memSchattenOne_unweight_of_summable
    {γ : UnitaryDual G → ℝ} {s : ℝ}
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s)
    (ψ : SchattenSpace G E 2) :
    MemSchattenSpace 1 (sobolevWeight γ (-s) ψ.toSesq) := by
  have hp2 : (2 : ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  simpa only [ENNReal.ofReal_one] using
    (memSchattenSpace_unweight_and_norm_le (α := 1) zero_lt_one one_le_two
      hp2 (by norm_num) (by ring) hsum ψ).1

/-- For an arbitrary complex Banach space $E$, whenever
$\sum_{\sigma \in \widehat{G}} d_\sigma^3 / (1 + \gamma(\sigma)^2)^s < \infty$, the map
$f \mapsto (1 + \gamma(\sigma)^2)^{s/2}\widehat{f}$ is a surjective linear isometric equivalence
$H_\gamma^s(G, E) \simeq \mathscr{S}_2(\widehat{G}, E)$. -/
noncomputable def sobolevEquivSchattenOfSummable
    {γ : UnitaryDual G → ℝ} {s : ℝ}
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s) :
    SobolevSpace G E γ s ≃ₗᵢ[ℂ] SchattenSpace G E 2 := by
  have hsurj : Function.Surjective (sobolevToSchatten (G := G) (E := E) (γ := γ) (s := s)) := by
    intro ψ
    obtain ⟨g, hg⟩ := exists_continuousMap_fourierTransformFun_eq
      (sobolevWeight γ (-s) ψ.toSesq) (memSchattenOne_unweight_of_summable hsum ψ)
    let gLp : MeasureTheory.Lp E 2 (TauCeti.haarProb G) := (memLp_continuousMap_two g).toLp g
    have hgLp_four : fourierTransformLp gLp = sobolevWeight γ (-s) ψ.toSesq := by
      ext σ ξ η
      rw [fourierTransformLp_apply,
        fourierTransformFun_congr_ae (memLp_continuousMap_two g).coeFn_toLp, hg σ ξ η]
    have hf_mem : Summable fun σ : UnitaryDual G ↦
        (repDim σ : ℝ) * (1 + γ σ ^ 2) ^ s *
          ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
            ‖fourierTransformLp gLp σ (repBasis σ j) (repBasis σ i)‖ ^ 2 := by
      rw [← memSchattenSeq_two_sobolevWeight_iff, hgLp_four, sobolevWeight_add_exp,
        add_neg_cancel, sobolevWeight_zero_exp]
      exact ψ.mem_schatten
    refine ⟨⟨gLp, hf_mem⟩, ?_⟩
    refine SchattenSeq.ext (funext fun σ ↦ ?_); ext ξ η
    rw [sobolevToSchatten_toSesq, hgLp_four, sobolevWeight_add_exp, add_neg_cancel,
      sobolevWeight_zero_exp]
  exact LinearIsometryEquiv.ofSurjective sobolevToSchatten hsurj

/-- Completeness of $H_\gamma^s(G, E)$ for an arbitrary complex Banach space $E$ under the
supercritical summability condition
$\sum_{\sigma \in \widehat{G}} d_\sigma^3 / (1 + \gamma(\sigma)^2)^s < \infty$. -/
theorem completeSpace_sobolevSpace_of_summable
    {γ : UnitaryDual G → ℝ} {s : ℝ}
    (hsum : Summable fun σ : UnitaryDual G ↦ (repDim σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s) :
    CompleteSpace (SobolevSpace G E γ s) :=
  (sobolevEquivSchattenOfSummable (G := G) (E := E) hsum).toIsometryEquiv.completeSpace_iff.2
    inferInstance

end BanachCompleteness

end Completeness

/-! ### Continuous embedding $H_\gamma^t(G, E) \hookrightarrow H_\gamma^s(G, E)$ (Theorem 3.2) -/

section OrderMonotonicity

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {γ : UnitaryDual G → ℝ}

/-- Continuous linear embedding $H_\gamma^t(G, E) \hookrightarrow H_\gamma^s(G, E)$ for
$s \le t$ and any complex Banach space $E$. -/
@[expose]
noncomputable def sobolevEmbedOfLe {s t : ℝ} (hst : s ≤ t) :
    SobolevSpace G E γ t →L[ℂ] SobolevSpace G E γ s :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨f.toLp, by
        refine Summable.of_nonneg_of_le (fun σ ↦ ?_) (fun σ ↦ ?_) f.mem_sobolev
        · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by positivity) _))
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        · have hle : (1 + γ σ ^ 2) ^ s ≤ (1 + γ σ ^ 2) ^ t :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg (γ σ)]) hst
          gcongr⟩
      map_add' := fun _ _ ↦ by ext : 1; simp
      map_smul' := fun _ _ ↦ by ext : 1; simp }
    1
    fun f ↦ by
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [sobolevNorm_sq_eq, sobolevNorm_sq_eq]
      have hmem : Summable fun σ : UnitaryDual G ↦
          (repDim σ : ℝ) * (1 + γ σ ^ 2) ^ s *
            ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
              ‖fourierTransformLp f.toLp σ (repBasis σ j) (repBasis σ i)‖ ^ 2 := by
        refine Summable.of_nonneg_of_le (fun σ ↦ ?_) (fun σ ↦ ?_) f.mem_sobolev
        · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by positivity) _))
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        · have hle : (1 + γ σ ^ 2) ^ s ≤ (1 + γ σ ^ 2) ^ t :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg (γ σ)]) hst
          gcongr
      refine hmem.tsum_le_tsum (fun σ ↦ ?_) f.mem_sobolev
      have hle : (1 + γ σ ^ 2) ^ s ≤ (1 + γ σ ^ 2) ^ t :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg (γ σ)]) hst
      change (repDim σ : ℝ) * (1 + γ σ ^ 2) ^ s *
          ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
            ‖fourierTransformLp f.toLp σ (repBasis σ j) (repBasis σ i)‖ ^ 2 ≤
        (repDim σ : ℝ) * (1 + γ σ ^ 2) ^ t *
          ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
            ‖fourierTransformLp f.toLp σ (repBasis σ j) (repBasis σ i)‖ ^ 2
      gcongr

/-- Projection identity for `sobolevEmbedOfLe`. -/
@[simp]
theorem sobolevEmbedOfLe_toLp {s t : ℝ} (hst : s ≤ t) (f : SobolevSpace G E γ t) :
    (sobolevEmbedOfLe hst f).toLp = f.toLp :=
  rfl

/-- Norm contraction inequality $\|f\|_{H_\gamma^s} \le \|f\|_{H_\gamma^t}$ for $s \le t$. -/
theorem norm_sobolevEmbedOfLe_le {s t : ℝ} (hst : s ≤ t) (f : SobolevSpace G E γ t) :
    ‖sobolevEmbedOfLe hst f‖ ≤ ‖f‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [sobolevNorm_sq_eq, sobolevNorm_sq_eq]
  refine (sobolevEmbedOfLe hst f).mem_sobolev.tsum_le_tsum (fun σ ↦ ?_) f.mem_sobolev
  have hle : (1 + γ σ ^ 2) ^ s ≤ (1 + γ σ ^ 2) ^ t :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg (γ σ)]) hst
  simp only [sobolevEmbedOfLe_toLp]
  gcongr

/-- Continuous linear embedding $H_\gamma^t(G, E) \hookrightarrow H_\gamma^s(G, E)$ for
$t > s$ and any complex Banach space $E$. -/
@[expose]
noncomputable def sobolevEmbedOfLt {s t : ℝ} (hst : s < t) :
    SobolevSpace G E γ t →L[ℂ] SobolevSpace G E γ s :=
  sobolevEmbedOfLe hst.le

/-- Projection identity for `sobolevEmbedOfLt`. -/
@[simp]
theorem sobolevEmbedOfLt_toLp {s t : ℝ} (hst : s < t) (f : SobolevSpace G E γ t) :
    (sobolevEmbedOfLt hst f).toLp = f.toLp :=
  rfl

/-- Norm contraction inequality $\|f\|_{H_\gamma^s} \le \|f\|_{H_\gamma^t}$ for $t > s$. -/
theorem norm_sobolevEmbedOfLt_le {s t : ℝ} (hst : s < t) (f : SobolevSpace G E γ t) :
    ‖sobolevEmbedOfLt hst f‖ ≤ ‖f‖ :=
  norm_sobolevEmbedOfLe_le hst.le f

/-- Operator norm bound $\|H_\gamma^t \hookrightarrow H_\gamma^s\| \le 1$ for $t > s$. -/
theorem opNorm_sobolevEmbedOfLt_le {s t : ℝ} (hst : s < t) :
    ‖sobolevEmbedOfLt (G := G) (E := E) (γ := γ) hst‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦
    (norm_sobolevEmbedOfLt_le hst f).trans_eq (one_mul ‖f‖).symm

/-- Injectivity of `sobolevEmbedOfLe`. -/
theorem sobolevEmbedOfLe_injective {s t : ℝ} (hst : s ≤ t) :
    Function.Injective (sobolevEmbedOfLe (G := G) (E := E) (γ := γ) hst) :=
  fun _ _ h ↦ SobolevSpace.ext
    (by simpa only [sobolevEmbedOfLe_toLp] using congrArg SobolevSpace.toLp h)

/-- Injectivity of `sobolevEmbedOfLt`. -/
theorem sobolevEmbedOfLt_injective {s t : ℝ} (hst : s < t) :
    Function.Injective (sobolevEmbedOfLt (G := G) (E := E) (γ := γ) hst) :=
  sobolevEmbedOfLe_injective hst.le

end OrderMonotonicity

/-! ### Continuous embedding $H_\gamma^s(G, E) \hookrightarrow L^2(G, E)$ (Theorem 3.3) -/

section L2Embedding

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

section HilbertL2

variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {γ : UnitaryDual G → ℝ}

/-- Norm inequality $\|f\|_{L^2(G, E)} \le \|f\|_{H_\gamma^s}$ for $0 \le s$ when $E$ is a
complex Hilbert space. -/
theorem norm_toLp_le_sobolev {s : ℝ} (hs : 0 ≤ s) (f : SobolevSpace G E γ s) :
    ‖f.toLp‖ ≤ ‖f‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← tsum_norm_sq_lpFourierSesq (unitaryDualSkeleton G) f.toLp, sobolevNorm_sq_eq]
  have h2_sum := (memSchattenSpace_two_iff (fourierTransformLp f.toLp)).1
    ((memSchattenSpace_iff_memSchattenSeq 2 (fourierTransformLp f.toLp)).2
      (memSchattenSeq_lpFourierSesq (unitaryDualSkeleton G) f.toLp))
  refine h2_sum.tsum_le_tsum (fun σ ↦ ?_) f.mem_sobolev
  have h1 : (1 : ℝ) ≤ (1 + γ σ ^ 2) ^ s :=
    Real.one_le_rpow (by linarith [sq_nonneg (γ σ)]) hs
  change (repDim σ : ℝ) *
      ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
        ‖fourierTransformLp f.toLp σ (repBasis σ j) (repBasis σ i)‖ ^ 2 ≤
    (repDim σ : ℝ) * (1 + γ σ ^ 2) ^ s *
      ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
        ‖fourierTransformLp f.toLp σ (repBasis σ j) (repBasis σ i)‖ ^ 2
  calc (repDim σ : ℝ) *
        ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
          ‖fourierTransformLp f.toLp σ (repBasis σ j) (repBasis σ i)‖ ^ 2
      = (repDim σ : ℝ) * 1 *
          ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
            ‖fourierTransformLp f.toLp σ (repBasis σ j) (repBasis σ i)‖ ^ 2 := by
        rw [mul_one]
    _ ≤ (repDim σ : ℝ) * (1 + γ σ ^ 2) ^ s *
          ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
            ‖fourierTransformLp f.toLp σ (repBasis σ j) (repBasis σ i)‖ ^ 2 := by
        gcongr

/-- Continuous linear embedding $H_\gamma^s(G, E) \hookrightarrow L^2(G, E)$ with
$\|f\|_{L^2} \le \|f\|_{H_\gamma^s}$ when $E$ is a complex Hilbert space and $0 \le s$. -/
@[expose]
noncomputable def sobolevToL2Hilbert {s : ℝ} (hs : 0 ≤ s) :
    SobolevSpace G E γ s →L[ℂ] MeasureTheory.Lp E 2 (TauCeti.haarProb G) :=
  LinearMap.mkContinuous
    { toFun := SobolevSpace.toLp
      map_add' := SobolevSpace.add_toLp
      map_smul' := SobolevSpace.smul_toLp }
    1
    fun f ↦ (norm_toLp_le_sobolev hs f).trans_eq (one_mul ‖f‖).symm

/-- Evaluation of `sobolevToL2Hilbert`. -/
@[simp]
theorem sobolevToL2Hilbert_apply {s : ℝ} (hs : 0 ≤ s) (f : SobolevSpace G E γ s) :
    sobolevToL2Hilbert hs f = f.toLp :=
  rfl

/-- Norm inequality $\|f\|_{L^2(G, E)} \le \|f\|_{H_\gamma^s}$ for `sobolevToL2Hilbert`. -/
theorem norm_sobolevToL2Hilbert_le {s : ℝ} (hs : 0 ≤ s) (f : SobolevSpace G E γ s) :
    ‖sobolevToL2Hilbert hs f‖ ≤ ‖f‖ :=
  norm_toLp_le_sobolev hs f

/-- Operator norm bound $\|H_\gamma^s \hookrightarrow L^2\| \le 1$ for `sobolevToL2Hilbert`. -/
theorem opNorm_sobolevToL2Hilbert_le {s : ℝ} (hs : 0 ≤ s) :
    ‖sobolevToL2Hilbert (G := G) (E := E) (γ := γ) hs‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦
    (norm_sobolevToL2Hilbert_le hs f).trans_eq (one_mul ‖f‖).symm

/-- Injectivity of `sobolevToL2Hilbert`. -/
theorem sobolevToL2Hilbert_injective {s : ℝ} (hs : 0 ≤ s) :
    Function.Injective (sobolevToL2Hilbert (G := G) (E := E) (γ := γ) hs) :=
  SobolevSpace.toLp_injective

end HilbertL2

end L2Embedding

end Papers.arxiv_2406_10191
