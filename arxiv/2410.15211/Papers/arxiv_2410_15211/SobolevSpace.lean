module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaogan Mensah, "Vector Fourier analysis on
   compact groups and Assiamoua spaces", arXiv:2410.15211 (v1), https://arxiv.org/abs/2410.15211v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15211.Basic
public import Papers.arxiv_2410_15211.TensorAndTopology
public import Papers.arxiv_2410_15211.VectorFourier

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Tensor Plancherel Isometry and Bessel-Potential Sobolev Spaces $H_\gamma^s(G, A)$

This module formalizes under standard Lean axioms the tensor Plancherel isometry from Section 5
and the Bessel-potential Sobolev spaces $H_\gamma^s(G, A)$ and $H_\gamma^{s, p}(G, A)$ from
Sections 7 and 8 of Yaogan Mensah's paper *Vector Fourier analysis on compact groups and Assiamoua
spaces*. Non-Hilbert Banach counterexamples and intended-domain non-vacuity witnesses are placed
in `Papers.arxiv_2410_15211.SobolevExamples`.

## Main declarations

* `Papers.arxiv_2410_15211.tensorPlancherelEquiv`,
  `Papers.arxiv_2410_15211.tensorPlancherelEquiv_apply`,
  `Papers.arxiv_2410_15211.norm_tensorPlancherelEquiv`: surjective `ℂ`-linear Plancherel
  isometry $L^2(G, A) \simeq_{\ell i} \mathfrak{B}_2(\widehat{G}, A)$ for complex Hilbert spaces
  $A$.
* `Papers.arxiv_2410_15211.sobolevWeight`,
  `Papers.arxiv_2410_15211.sobolevWeightedFourier`,
  `Papers.arxiv_2410_15211.MemSobolev`,
  `Papers.arxiv_2410_15211.SobolevSpace`,
  `Papers.arxiv_2410_15211.MemSobolevLp`,
  `Papers.arxiv_2410_15211.SobolevLpSpace`,
  `Papers.arxiv_2410_15211.sobolevSpaceEquivSobolevLpTwo`: the Bessel-potential Sobolev spaces
  $H_\gamma^s(G, A)$ and $H_\gamma^{s, p}(G, A)$ ($1 \le p \le \infty$) with exact norm and
  Banach-space structure for any complex Banach space $A$.
* `Papers.arxiv_2410_15211.sobolevEquivAssiamouaTwo`,
  `Papers.arxiv_2410_15211.completeSpace_sobolevSpace`,
  `Papers.arxiv_2410_15211.sobolevToLpCLM`,
  `Papers.arxiv_2410_15211.norm_toLp_le_sobolevSpace`: repaired Theorem 7.1(1)–(2) for complex
  Hilbert spaces $A$ and $s \ge 0$ (completeness, Hilbert structure, and contractive $L^2$
  embedding).
* `Papers.arxiv_2410_15211.sobolevToContinuousMapCLM`,
  `Papers.arxiv_2410_15211.norm_sobolevToContinuousMapCLM_apply_le`,
  `Papers.arxiv_2410_15211.completeSpace_sobolevSpace_of_summable`: Theorem 7.1(3) continuous
  embedding $H_\gamma^s(G, A) \hookrightarrow C(G, A)$ for arbitrary complex Banach spaces $A$
  under $\sum_{\sigma \in \widehat{G}} d_\sigma^3 / (1 + \gamma(\sigma)^2)^s < \infty$, together
  with Banach completeness under that summability hypothesis.

## Source correspondence

* Section 5 (lines 198–199): `tensorPlancherelEquiv`, `tensorPlancherelEquiv_apply`,
  `norm_tensorPlancherelEquiv`.
* Section 7 (lines 230–244) and Section 8, item 4 (lines 272–276): `sobolevWeight`,
  `sobolevWeightedFourier`, `MemSobolev`, `SobolevSpace`, `MemSobolevLp`, `SobolevLpSpace`,
  `sobolevSpaceEquivSobolevLpTwo`, `sobolevEquivAssiamouaTwo`, `completeSpace_sobolevSpace`,
  `sobolevToLpCLM`, `sobolevToContinuousMapCLM`, `completeSpace_sobolevSpace_of_summable`.

## Formalization Notes

* Section 7, Theorem 7.1(1)–(2) (`arXiv:2410.15211v1`, lines 237–241): the theorem assumes only
  that $A$ is a complex Banach space, claiming that $H_\gamma^s(G, A)$ is always a Banach space
  and continuously embeds into $L^2(G, A)$ with $\|f\|_{L^2(G, A)} \le \|f\|_{H_\gamma^s(G, A)}$.
  Both claims fail for non-Hilbert Banach spaces $A$ in general (explicit counterexamples in
  `SobolevExamples.lean`). The formalization establishes Theorem 7.1(1)–(2) for complex Hilbert
  spaces $A$ when $s \ge 0$, and also proves completeness for arbitrary complex Banach spaces $A$
  under the embedding summability hypothesis of Theorem 7.1(3).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2410_15211

/-! ### Section 5: Tensor Plancherel isometry -/

section TensorPlancherel

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [CompleteSpace A]

/-- Surjective `ℂ`-linear Plancherel isometry `Lp A 2 (TauCeti.haarProb G) ≃ₗᵢ[ℂ]
TensorAssiamouaSpace G A 2` mapping `f` to `tensorFourier (f : G → A)`. -/
noncomputable def tensorPlancherelEquiv :
    Lp A 2 (TauCeti.haarProb G) ≃ₗᵢ[ℂ] TensorAssiamouaSpace G A 2 :=
  vectorPlancherelEquiv.trans assiamouaEquivTensorAssiamoua

/-- Unfolding identity for `tensorPlancherelEquiv`. -/
lemma tensorPlancherelEquiv_def :
    tensorPlancherelEquiv (G := G) (A := A) =
      vectorPlancherelEquiv.trans assiamouaEquivTensorAssiamoua := by
  rw [tensorPlancherelEquiv]

/-- Pointwise evaluation of `tensorPlancherelEquiv` recovers `tensorFourier`. -/
@[simp, grind =]
theorem tensorPlancherelEquiv_apply (f : Lp A 2 (TauCeti.haarProb G)) (σ : UnitaryDual G) :
    tensorPlancherelEquiv f σ = tensorFourier (f : G → A) σ := by
  rw [tensorPlancherelEquiv, LinearIsometryEquiv.trans_apply, assiamouaEquivTensorAssiamoua_apply,
    vectorPlancherelEquiv_apply, tensorFourier_def]

/-- Isometry identity `‖tensorPlancherelEquiv f‖ = ‖f‖`. -/
theorem norm_tensorPlancherelEquiv (f : Lp A 2 (TauCeti.haarProb G)) :
    ‖tensorPlancherelEquiv f‖ = ‖f‖ :=
  tensorPlancherelEquiv.norm_map f

end TensorPlancherel

/-! ### Sobolev weights and weighted Fourier transforms -/

section SobolevWeights

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Bessel-potential weight $(1 + \gamma(\sigma)^2)^{s/2}$ on `UnitaryDual G`. -/
noncomputable def sobolevWeight (γ : UnitaryDual G → ℝ) (s : ℝ) (σ : UnitaryDual G) : ℝ :=
  (1 + γ σ ^ 2) ^ (s / 2)

/-- Unfolding identity for `sobolevWeight`. -/
lemma sobolevWeight_def (γ : UnitaryDual G → ℝ) (s : ℝ) (σ : UnitaryDual G) :
    sobolevWeight γ s σ = (1 + γ σ ^ 2) ^ (s / 2) := by
  rw [sobolevWeight]

/-- `sobolevWeight γ s σ` is strictly positive for every `γ`, `s`, and `σ`. -/
theorem sobolevWeight_pos (γ : UnitaryDual G → ℝ) (s : ℝ) (σ : UnitaryDual G) :
    0 < sobolevWeight γ s σ := by
  rw [sobolevWeight_def]
  exact Real.rpow_pos_of_pos (by linarith [sq_nonneg (γ σ)]) _

/-- `sobolevWeight γ s σ` is nonzero for every `γ`, `s`, and `σ`. -/
theorem sobolevWeight_ne_zero (γ : UnitaryDual G → ℝ) (s : ℝ) (σ : UnitaryDual G) :
    sobolevWeight γ s σ ≠ 0 :=
  (sobolevWeight_pos γ s σ).ne'

/-- For `s ≥ 0`, `sobolevWeight γ s σ ≥ 1`. -/
theorem one_le_sobolevWeight (γ : UnitaryDual G → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (σ : UnitaryDual G) : 1 ≤ sobolevWeight γ s σ := by
  rw [sobolevWeight_def]
  exact Real.one_le_rpow (by linarith [sq_nonneg (γ σ)]) (by linarith)

/-- For `s ≥ 0`, `sobolevWeight γ (-s) σ ≤ 1`. -/
theorem sobolevWeight_neg_le_one (γ : UnitaryDual G → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (σ : UnitaryDual G) : sobolevWeight γ (-s) σ ≤ 1 := by
  rw [sobolevWeight_def]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg (γ σ)]) (by linarith)

/-- Squaring `sobolevWeight γ s σ` yields `(1 + γ σ ^ 2) ^ s`. -/
theorem sobolevWeight_sq (γ : UnitaryDual G → ℝ) (s : ℝ) (σ : UnitaryDual G) :
    sobolevWeight γ s σ ^ 2 = (1 + γ σ ^ 2) ^ s := by
  rw [sobolevWeight_def, ← Real.rpow_natCast,
    ← Real.rpow_mul (by linarith [sq_nonneg (γ σ)])]
  norm_num

/-- Multiplicative inverse identity for `sobolevWeight` at opposite orders `s` and `-s`. -/
@[simp]
theorem sobolevWeight_mul_neg (γ : UnitaryDual G → ℝ) (s : ℝ) (σ : UnitaryDual G) :
    sobolevWeight γ s σ * sobolevWeight γ (-s) σ = 1 := by
  rw [sobolevWeight_def, sobolevWeight_def, ← Real.rpow_add (by linarith [sq_nonneg (γ σ)])]
  have h0 : s / 2 + -s / 2 = 0 := by ring
  rw [h0, Real.rpow_zero]

end SobolevWeights

section WeightedFourier

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup A] [NormedSpace ℂ A]

/-- Weighted vector Fourier transform $(1 + \gamma(\sigma)^2)^{s/2} \widehat{f}(\sigma)$ in
`AssiamouaAmbient G A`. -/
noncomputable def sobolevWeightedFourier (γ : UnitaryDual G → ℝ) (s : ℝ) (f : G → A) :
    AssiamouaAmbient G A :=
  fun σ ↦ (sobolevWeight γ s σ : ℂ) • vectorFourier f σ

/-- Pointwise evaluation of `sobolevWeightedFourier`. -/
@[simp, grind =]
lemma sobolevWeightedFourier_apply (γ : UnitaryDual G → ℝ) (s : ℝ) (f : G → A)
    (σ : UnitaryDual G) :
    sobolevWeightedFourier γ s f σ = (sobolevWeight γ s σ : ℂ) • vectorFourier f σ := by
  rw [sobolevWeightedFourier]

/-- Unfolding identity for `sobolevWeightedFourier`. -/
lemma sobolevWeightedFourier_def (γ : UnitaryDual G → ℝ) (s : ℝ) (f : G → A) :
    sobolevWeightedFourier γ s f =
      fun σ ↦ (sobolevWeight γ s σ : ℂ) • vectorFourier f σ :=
  funext (sobolevWeightedFourier_apply γ s f)

/-- Almost-everywhere congruence for `sobolevWeightedFourier`. -/
theorem sobolevWeightedFourier_congr_ae (γ : UnitaryDual G → ℝ) (s : ℝ) {f₁ f₂ : G → A}
    (h : f₁ =ᵐ[TauCeti.haarProb G] f₂) :
    sobolevWeightedFourier γ s f₁ = sobolevWeightedFourier γ s f₂ :=
  funext fun σ ↦ by rw [sobolevWeightedFourier_apply, sobolevWeightedFourier_apply,
    vectorFourier_congr_ae h σ]

/-- Zero property for `sobolevWeightedFourier`. -/
@[simp, grind =]
theorem sobolevWeightedFourier_zero (γ : UnitaryDual G → ℝ) (s : ℝ) :
    sobolevWeightedFourier γ s (0 : G → A) = 0 :=
  funext fun σ ↦ by simp

/-- Negation property for `sobolevWeightedFourier`. -/
@[simp]
theorem sobolevWeightedFourier_neg (γ : UnitaryDual G → ℝ) (s : ℝ) (f : G → A) :
    sobolevWeightedFourier γ s (-f) = -sobolevWeightedFourier γ s f :=
  funext fun σ ↦ by simp

/-- Additivity of `sobolevWeightedFourier` on Bochner-integrable functions. -/
theorem sobolevWeightedFourier_add (γ : UnitaryDual G → ℝ) (s : ℝ) {f₁ f₂ : G → A}
    (hf₁ : Integrable f₁ (TauCeti.haarProb G)) (hf₂ : Integrable f₂ (TauCeti.haarProb G)) :
    sobolevWeightedFourier γ s (f₁ + f₂) =
      sobolevWeightedFourier γ s f₁ + sobolevWeightedFourier γ s f₂ :=
  funext fun σ ↦ by simp [vectorFourier_add hf₁ hf₂ σ, smul_add]

/-- Scalar homogeneity of `sobolevWeightedFourier`. -/
@[simp]
theorem sobolevWeightedFourier_smul (γ : UnitaryDual G → ℝ) (s : ℝ) (c : ℂ) (f : G → A) :
    sobolevWeightedFourier γ s (c • f) = c • sobolevWeightedFourier γ s f :=
  funext fun σ ↦ by
    simp only [sobolevWeightedFourier_apply, vectorFourier_smul, Pi.smul_apply]
    exact smul_comm _ c _

/-- Squared norm of a basis entry of `sobolevWeightedFourier`. -/
theorem norm_sobolevWeightedFourier_basis_sq (γ : UnitaryDual G → ℝ) (s : ℝ) (f : G → A)
    (σ : UnitaryDual G) (j i : Fin (repDimNat σ)) :
    ‖sobolevWeightedFourier γ s f σ (repBasis σ j) (repBasis σ i)‖ ^ 2 =
      (1 + γ σ ^ 2) ^ s * ‖vectorFourier f σ (repBasis σ j) (repBasis σ i)‖ ^ 2 := by
  rw [sobolevWeightedFourier_apply, smul_apply, smul_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (sobolevWeight_pos γ s σ).le, mul_pow, sobolevWeight_sq]

end WeightedFourier

/-! ### Membership predicates `MemSobolev` and `MemSobolevLp` -/

section MemSobolevPredicates

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup A] [NormedSpace ℂ A]

/-- Membership predicate for the Bessel-potential Sobolev space $H_\gamma^s(G, A)$:
`sobolevWeightedFourier γ s (f : G → A)` belongs to `MemAssiamoua G A 2`. -/
def MemSobolev (γ : UnitaryDual G → ℝ) (s : ℝ) (f : Lp A 2 (TauCeti.haarProb G)) : Prop :=
  MemAssiamoua G A 2 (sobolevWeightedFourier γ s (f : G → A))

/-- Unfolding identity for `MemSobolev`. -/
lemma memSobolev_def (γ : UnitaryDual G → ℝ) (s : ℝ) (f : Lp A 2 (TauCeti.haarProb G)) :
    MemSobolev γ s f = MemAssiamoua G A 2 (sobolevWeightedFourier γ s (f : G → A)) := by
  rw [MemSobolev]

/-- Characterization of `MemSobolev`. -/
@[simp, grind =]
lemma memSobolev_iff (γ : UnitaryDual G → ℝ) (s : ℝ) (f : Lp A 2 (TauCeti.haarProb G)) :
    MemSobolev γ s f ↔ MemAssiamoua G A 2 (sobolevWeightedFourier γ s (f : G → A)) := by
  rw [MemSobolev]

/-- Explicit summability characterization of `MemSobolev`. -/
theorem memSobolev_iff_summable (γ : UnitaryDual G → ℝ) (s : ℝ)
    (f : Lp A 2 (TauCeti.haarProb G)) :
    MemSobolev γ s f ↔
      Summable fun σ : UnitaryDual G ↦ (repDimNat σ : ℝ) * (1 + γ σ ^ 2) ^ s *
        ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
          ‖vectorFourier (f : G → A) σ (repBasis σ j) (repBasis σ i)‖ ^ 2 := by
  rw [memSobolev_iff, memAssiamoua_of_ne_top_iff ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine summable_congr fun σ ↦ ?_
  simp_rw [norm_sobolevWeightedFourier_basis_sq, ← Finset.mul_sum, mul_assoc]

/-- Membership predicate for the generalized Bessel-potential Sobolev space
$H_\gamma^{s, p}(G, A)$ (`1 ≤ p ≤ ∞`): `sobolevWeightedFourier γ s (f : G → A)` belongs to
`MemAssiamoua G A p`. -/
def MemSobolevLp (γ : UnitaryDual G → ℝ) (s : ℝ) (p : ℝ≥0∞)
    (f : Lp A 2 (TauCeti.haarProb G)) : Prop :=
  MemAssiamoua G A p (sobolevWeightedFourier γ s (f : G → A))

/-- Unfolding identity for `MemSobolevLp`. -/
lemma memSobolevLp_def (γ : UnitaryDual G → ℝ) (s : ℝ) (p : ℝ≥0∞)
    (f : Lp A 2 (TauCeti.haarProb G)) :
    MemSobolevLp γ s p f = MemAssiamoua G A p (sobolevWeightedFourier γ s (f : G → A)) := by
  rw [MemSobolevLp]

/-- Characterization of `MemSobolevLp`. -/
@[simp, grind =]
lemma memSobolevLp_iff (γ : UnitaryDual G → ℝ) (s : ℝ) (p : ℝ≥0∞)
    (f : Lp A 2 (TauCeti.haarProb G)) :
    MemSobolevLp γ s p f ↔ MemAssiamoua G A p (sobolevWeightedFourier γ s (f : G → A)) := by
  rw [MemSobolevLp]

/-- At `p = 2`, `MemSobolevLp` coincides with `MemSobolev`. -/
theorem memSobolevLp_two_iff (γ : UnitaryDual G → ℝ) (s : ℝ)
    (f : Lp A 2 (TauCeti.haarProb G)) :
    MemSobolevLp γ s 2 f ↔ MemSobolev γ s f := by
  rw [memSobolevLp_iff, memSobolev_iff]

/-- Zero belongs to `MemSobolevLp`. -/
theorem zero_memSobolevLp (γ : UnitaryDual G → ℝ) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    MemSobolevLp γ s p (0 : Lp A 2 (TauCeti.haarProb G)) := by
  rw [memSobolevLp_iff,
    sobolevWeightedFourier_congr_ae γ s (Lp.coeFn_zero A 2 (TauCeti.haarProb G)),
    sobolevWeightedFourier_zero]
  exact zero_memAssiamoua

/-- Negation preserves `MemSobolevLp`. -/
theorem neg_memSobolevLp {γ : UnitaryDual G → ℝ} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : Lp A 2 (TauCeti.haarProb G)} (hf : MemSobolevLp γ s p f) :
    MemSobolevLp γ s p (-f) := by
  rw [memSobolevLp_iff, sobolevWeightedFourier_congr_ae γ s (Lp.coeFn_neg f),
    show (-(f : G → A)) = -(f : G → A) from rfl, sobolevWeightedFourier_neg]
  exact neg_memAssiamoua ((memSobolevLp_iff _ _ _ _).mp hf)

/-- Addition preserves `MemSobolevLp`. -/
theorem add_memSobolevLp {γ : UnitaryDual G → ℝ} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f₁ f₂ : Lp A 2 (TauCeti.haarProb G)}
    (hf₁ : MemSobolevLp γ s p f₁) (hf₂ : MemSobolevLp γ s p f₂) :
    MemSobolevLp γ s p (f₁ + f₂) := by
  rw [memSobolevLp_iff, sobolevWeightedFourier_congr_ae γ s (Lp.coeFn_add f₁ f₂),
    sobolevWeightedFourier_add γ s ((Lp.memLp f₁).integrable one_le_two)
      ((Lp.memLp f₂).integrable one_le_two)]
  exact add_memAssiamoua ((memSobolevLp_iff _ _ _ _).mp hf₁) ((memSobolevLp_iff _ _ _ _).mp hf₂)

/-- Scalar multiplication preserves `MemSobolevLp`. -/
theorem smul_memSobolevLp {γ : UnitaryDual G → ℝ} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : ℂ)
    {f : Lp A 2 (TauCeti.haarProb G)} (hf : MemSobolevLp γ s p f) :
    MemSobolevLp γ s p (c • f) := by
  rw [memSobolevLp_iff, sobolevWeightedFourier_congr_ae γ s (Lp.coeFn_smul c f),
    sobolevWeightedFourier_smul]
  exact smul_memAssiamoua c ((memSobolevLp_iff _ _ _ _).mp hf)

/-- Zero belongs to `MemSobolev`. -/
theorem zero_memSobolev (γ : UnitaryDual G → ℝ) (s : ℝ) :
    MemSobolev γ s (0 : Lp A 2 (TauCeti.haarProb G)) :=
  (memSobolevLp_two_iff γ s 0).mp (zero_memSobolevLp γ s 2)

/-- Negation preserves `MemSobolev`. -/
theorem neg_memSobolev {γ : UnitaryDual G → ℝ} {s : ℝ} {f : Lp A 2 (TauCeti.haarProb G)}
    (hf : MemSobolev γ s f) : MemSobolev γ s (-f) :=
  (memSobolevLp_two_iff γ s (-f)).mp
    (neg_memSobolevLp ((memSobolevLp_two_iff γ s f).mpr hf))

/-- Addition preserves `MemSobolev`. -/
theorem add_memSobolev {γ : UnitaryDual G → ℝ} {s : ℝ} {f₁ f₂ : Lp A 2 (TauCeti.haarProb G)}
    (hf₁ : MemSobolev γ s f₁) (hf₂ : MemSobolev γ s f₂) : MemSobolev γ s (f₁ + f₂) :=
  (memSobolevLp_two_iff γ s (f₁ + f₂)).mp
    (add_memSobolevLp ((memSobolevLp_two_iff γ s f₁).mpr hf₁)
      ((memSobolevLp_two_iff γ s f₂).mpr hf₂))

/-- Scalar multiplication preserves `MemSobolev`. -/
theorem smul_memSobolev {γ : UnitaryDual G → ℝ} {s : ℝ} (c : ℂ)
    {f : Lp A 2 (TauCeti.haarProb G)} (hf : MemSobolev γ s f) : MemSobolev γ s (c • f) :=
  (memSobolevLp_two_iff γ s (c • f)).mp
    (smul_memSobolevLp c ((memSobolevLp_two_iff γ s f).mpr hf))

end MemSobolevPredicates

/-! ### The Sobolev spaces `SobolevSpace` and `SobolevLpSpace` -/

/-- The Bessel-potential Sobolev space $H_\gamma^s(G, A)$ consisting of functions
`f ∈ Lp A 2 (TauCeti.haarProb G)` whose weighted Fourier transform `(1 + γ^2)^{s/2} \widehat{f}`
lies in `AssiamouaSpace G A 2`. -/
@[ext]
structure SobolevSpace (G A : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    (γ : UnitaryDual G → ℝ) (s : ℝ) where
  /-- Underlying `L²(G, A)` element. -/
  toLp : Lp A 2 (TauCeti.haarProb G)
  /-- Weighted Fourier square-summability condition. -/
  memSobolev : MemSobolev γ s toLp

/-- The generalized Bessel-potential Sobolev space $H_\gamma^{s, p}(G, A)$ ($1 \le p \le \infty$)
consisting of functions `f ∈ Lp A 2 (TauCeti.haarProb G)` whose weighted Fourier transform
`(1 + γ^2)^{s/2} \widehat{f}` lies in `AssiamouaSpace G A p`. -/
@[ext]
structure SobolevLpSpace (G A : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    (γ : UnitaryDual G → ℝ) (s : ℝ) (p : ℝ≥0∞) where
  /-- Underlying `L²(G, A)` element. -/
  toLp : Lp A 2 (TauCeti.haarProb G)
  /-- Weighted Fourier `AssiamouaSpace G A p` membership condition. -/
  memSobolevLp : MemSobolevLp γ s p toLp

section SobolevSpaceAPI

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup A] [NormedSpace ℂ A]
  {γ : UnitaryDual G → ℝ} {s : ℝ}

/-- `SobolevSpace.toLp` is injective. -/
theorem SobolevSpace.toLp_injective :
    Function.Injective (SobolevSpace.toLp (G := G) (A := A) (γ := γ) (s := s)) := by
  intro f₁ f₂ h; exact SobolevSpace.ext h

noncomputable instance instZeroSobolevSpace : Zero (SobolevSpace G A γ s) :=
  ⟨⟨0, zero_memSobolev γ s⟩⟩
noncomputable instance instNegSobolevSpace : Neg (SobolevSpace G A γ s) :=
  ⟨fun f ↦ ⟨-f.toLp, neg_memSobolev f.memSobolev⟩⟩
noncomputable instance instAddSobolevSpace : Add (SobolevSpace G A γ s) :=
  ⟨fun f₁ f₂ ↦ ⟨f₁.toLp + f₂.toLp, add_memSobolev f₁.memSobolev f₂.memSobolev⟩⟩
noncomputable instance instSubSobolevSpace : Sub (SobolevSpace G A γ s) :=
  ⟨fun f₁ f₂ ↦ ⟨f₁.toLp - f₂.toLp, by
    rw [sub_eq_add_neg]; exact add_memSobolev f₁.memSobolev (neg_memSobolev f₂.memSobolev)⟩⟩
noncomputable instance instSMulComplexSobolevSpace : SMul ℂ (SobolevSpace G A γ s) :=
  ⟨fun c f ↦ ⟨c • f.toLp, smul_memSobolev c f.memSobolev⟩⟩

/-- Projection `toLp` on constructor, `0`, `-`, `+`, `-`, and `•` in `SobolevSpace`. -/
@[simp] lemma SobolevSpace.toLp_mk (f : Lp A 2 (TauCeti.haarProb G))
    (h : MemSobolev γ s f) : (⟨f, h⟩ : SobolevSpace G A γ s).toLp = f := rfl
@[simp, grind =] lemma SobolevSpace.toLp_zero :
    (0 : SobolevSpace G A γ s).toLp = 0 := rfl
@[simp, grind =] lemma SobolevSpace.toLp_neg (f : SobolevSpace G A γ s) :
    (-f).toLp = -f.toLp := rfl
@[simp, grind =] lemma SobolevSpace.toLp_add (f₁ f₂ : SobolevSpace G A γ s) :
    (f₁ + f₂).toLp = f₁.toLp + f₂.toLp := rfl
@[simp, grind =] lemma SobolevSpace.toLp_sub (f₁ f₂ : SobolevSpace G A γ s) :
    (f₁ - f₂).toLp = f₁.toLp - f₂.toLp := rfl
@[simp, grind =] lemma SobolevSpace.toLp_smul (c : ℂ) (f : SobolevSpace G A γ s) :
    (c • f).toLp = c • f.toLp := rfl

noncomputable instance instAddCommGroupSobolevSpace : AddCommGroup (SobolevSpace G A γ s) where
  add_assoc f₁ f₂ f₃ := SobolevSpace.ext (add_assoc f₁.toLp f₂.toLp f₃.toLp)
  zero_add f := SobolevSpace.ext (zero_add f.toLp)
  add_zero f := SobolevSpace.ext (add_zero f.toLp)
  add_comm f₁ f₂ := SobolevSpace.ext (add_comm f₁.toLp f₂.toLp)
  neg_add_cancel f := SobolevSpace.ext (neg_add_cancel f.toLp)
  sub_eq_add_neg f₁ f₂ := SobolevSpace.ext (sub_eq_add_neg f₁.toLp f₂.toLp)
  nsmul := nsmulRec
  zsmul := zsmulRec

noncomputable instance instModuleComplexSobolevSpace : Module ℂ (SobolevSpace G A γ s) where
  one_smul f := SobolevSpace.ext (one_smul ℂ f.toLp)
  mul_smul a b f := SobolevSpace.ext (mul_smul a b f.toLp)
  smul_zero a := SobolevSpace.ext (smul_zero a)
  smul_add a f₁ f₂ := SobolevSpace.ext (smul_add a f₁.toLp f₂.toLp)
  add_smul a b f := SobolevSpace.ext (add_smul a b f.toLp)
  zero_smul f := SobolevSpace.ext (zero_smul ℂ f.toLp)

/-- Canonical `ℂ`-linear embedding of `SobolevSpace G A γ s` into `AssiamouaSpace G A 2`
sending `f` to `sobolevWeightedFourier γ s (f.toLp : G → A)`. -/
noncomputable def SobolevSpace.toWeightedAssiamoua :
    SobolevSpace G A γ s →ₗ[ℂ] AssiamouaSpace G A 2 where
  toFun f := ⟨sobolevWeightedFourier γ s (f.toLp : G → A), (memSobolev_iff _ _ _).mp f.memSobolev⟩
  map_add' f₁ f₂ := DFunLike.ext _ _ fun σ ↦ by
    rw [AssiamouaSpace.coe_mk, AssiamouaSpace.add_apply, AssiamouaSpace.coe_mk,
      AssiamouaSpace.coe_mk]
    have heq := congrFun (sobolevWeightedFourier_congr_ae γ s (Lp.coeFn_add f₁.toLp f₂.toLp)) σ
    have hadd := congrFun (sobolevWeightedFourier_add γ s
      ((Lp.memLp f₁.toLp).integrable one_le_two)
      ((Lp.memLp f₂.toLp).integrable one_le_two)) σ
    exact heq.trans hadd
  map_smul' c f := DFunLike.ext _ _ fun σ ↦ by
    rw [RingHom.id_apply, AssiamouaSpace.coe_mk, AssiamouaSpace.smul_apply,
      AssiamouaSpace.coe_mk]
    have heq := congrFun (sobolevWeightedFourier_congr_ae γ s (Lp.coeFn_smul c f.toLp)) σ
    have hsmul := congrFun (sobolevWeightedFourier_smul γ s c (f.toLp : G → A)) σ
    exact heq.trans hsmul

/-- Pointwise evaluation of `SobolevSpace.toWeightedAssiamoua`. -/
@[simp, grind =]
lemma SobolevSpace.toWeightedAssiamoua_apply (f : SobolevSpace G A γ s) (σ : UnitaryDual G) :
    f.toWeightedAssiamoua σ =
      (sobolevWeight γ s σ : ℂ) • vectorFourier (f.toLp : G → A) σ := by
  rw [SobolevSpace.toWeightedAssiamoua]; rfl

/-- Injectivity of `SobolevSpace.toWeightedAssiamoua` when `A` is complete. -/
theorem SobolevSpace.toWeightedAssiamoua_injective [CompleteSpace A] :
    Function.Injective (SobolevSpace.toWeightedAssiamoua (G := G) (A := A) (γ := γ) (s := s)) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  refine SobolevSpace.ext (Lp.ext ?_)
  refine (ae_eq_zero_of_vectorFourier_eq_zero ((Lp.memLp f.toLp).integrable one_le_two)
    fun σ ↦ ?_).trans (Lp.coeFn_zero A 2 (TauCeti.haarProb G)).symm
  have hσ : (sobolevWeight γ s σ : ℂ) • vectorFourier (f.toLp : G → A) σ = 0 := by
    simpa only [SobolevSpace.toWeightedAssiamoua_apply, AssiamouaSpace.zero_apply] using
      DFunLike.congr_fun hf σ
  have hw : (sobolevWeight γ s σ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sobolevWeight_ne_zero γ s σ)
  exact (smul_eq_zero.mp hσ).resolve_left hw

section SobolevNormed

variable [CompleteSpace A]

noncomputable instance instNormedAddCommGroupSobolevSpace :
    NormedAddCommGroup (SobolevSpace G A γ s) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun f := ‖f.toWeightedAssiamoua‖
      map_zero' := by rw [map_zero, norm_zero]
      neg' f := by rw [map_neg, norm_neg]
      add_le' f₁ f₂ := by rw [map_add]; exact norm_add_le _ _
      eq_zero_of_map_eq_zero' f hf := by
        rw [norm_eq_zero] at hf
        exact SobolevSpace.toWeightedAssiamoua_injective (hf.trans (map_zero _).symm) }

noncomputable instance instNormedSpaceComplexSobolevSpace :
    NormedSpace ℂ (SobolevSpace G A γ s) where
  norm_smul_le c f := by
    change ‖(c • f).toWeightedAssiamoua‖ ≤ ‖c‖ * ‖f.toWeightedAssiamoua‖
    rw [map_smul]; exact norm_smul_le c _

/-- `SobolevSpace.toWeightedAssiamoua` as a linear isometry into `AssiamouaSpace G A 2`. -/
noncomputable def SobolevSpace.toWeightedAssiamouaIsometry :
    SobolevSpace G A γ s →ₗᵢ[ℂ] AssiamouaSpace G A 2 where
  toLinearMap := SobolevSpace.toWeightedAssiamoua
  norm_map' _ := rfl

/-- Pointwise evaluation of `SobolevSpace.toWeightedAssiamouaIsometry`. -/
@[simp, grind =]
lemma SobolevSpace.toWeightedAssiamouaIsometry_apply (f : SobolevSpace G A γ s)
    (σ : UnitaryDual G) :
    f.toWeightedAssiamouaIsometry σ =
      (sobolevWeight γ s σ : ℂ) • vectorFourier (f.toLp : G → A) σ := by
  rw [SobolevSpace.toWeightedAssiamouaIsometry]
  exact SobolevSpace.toWeightedAssiamoua_apply f σ

/-- The norm on `SobolevSpace G A γ s` agrees with the norm of `f.toWeightedAssiamoua`. -/
theorem norm_sobolevSpace_eq_toWeightedAssiamoua (f : SobolevSpace G A γ s) :
    ‖f‖ = ‖f.toWeightedAssiamoua‖ := rfl

/-- Exact norm-squared series formula on `SobolevSpace G A γ s`. -/
theorem norm_sq_sobolevSpace_eq (f : SobolevSpace G A γ s) :
    ‖f‖ ^ 2 =
      ∑' σ : UnitaryDual G, (repDimNat σ : ℝ) * (1 + γ σ ^ 2) ^ s *
        ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
          ‖vectorFourier (f.toLp : G → A) σ (repBasis σ j) (repBasis σ i)‖ ^ 2 := by
  have hr := norm_assiamouaSpace_rpow_of_ne_top (G := G) (A := A) (p := 2) ENNReal.ofNat_ne_top
    f.toWeightedAssiamoua
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hr
  rw [norm_sobolevSpace_eq_toWeightedAssiamoua, hr]
  refine tsum_congr fun σ ↦ ?_
  simp only [SobolevSpace.toWeightedAssiamoua_apply]
  simp_rw [← sobolevWeightedFourier_apply γ s (f.toLp : G → A) σ,
    norm_sobolevWeightedFourier_basis_sq, ← Finset.mul_sum, mul_assoc]

/-- Exact norm formula on `SobolevSpace G A γ s`. -/
theorem norm_sobolevSpace_eq (f : SobolevSpace G A γ s) :
    ‖f‖ =
      (∑' σ : UnitaryDual G, (repDimNat σ : ℝ) * (1 + γ σ ^ 2) ^ s *
        ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
          ‖vectorFourier (f.toLp : G → A) σ (repBasis σ j) (repBasis σ i)‖ ^ 2) ^
        (1 / 2 : ℝ) := by
  rw [← norm_sq_sobolevSpace_eq f, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg f)]
  norm_num

end SobolevNormed

end SobolevSpaceAPI

section SobolevLpSpaceAPI

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup A] [NormedSpace ℂ A]
  {γ : UnitaryDual G → ℝ} {s : ℝ} {p : ℝ≥0∞}

/-- `SobolevLpSpace.toLp` is injective. -/
theorem SobolevLpSpace.toLp_injective :
    Function.Injective (SobolevLpSpace.toLp (G := G) (A := A) (γ := γ) (s := s) (p := p)) := by
  intro f₁ f₂ h; exact SobolevLpSpace.ext h

noncomputable instance instZeroSobolevLpSpace [Fact (1 ≤ p)] :
    Zero (SobolevLpSpace G A γ s p) :=
  ⟨⟨0, zero_memSobolevLp γ s p⟩⟩
noncomputable instance instNegSobolevLpSpace [Fact (1 ≤ p)] :
    Neg (SobolevLpSpace G A γ s p) :=
  ⟨fun f ↦ ⟨-f.toLp, neg_memSobolevLp f.memSobolevLp⟩⟩
noncomputable instance instAddSobolevLpSpace [Fact (1 ≤ p)] :
    Add (SobolevLpSpace G A γ s p) :=
  ⟨fun f₁ f₂ ↦ ⟨f₁.toLp + f₂.toLp, add_memSobolevLp f₁.memSobolevLp f₂.memSobolevLp⟩⟩
noncomputable instance instSubSobolevLpSpace [Fact (1 ≤ p)] :
    Sub (SobolevLpSpace G A γ s p) :=
  ⟨fun f₁ f₂ ↦ ⟨f₁.toLp - f₂.toLp, by
    rw [sub_eq_add_neg]
    exact add_memSobolevLp f₁.memSobolevLp (neg_memSobolevLp f₂.memSobolevLp)⟩⟩
noncomputable instance instSMulComplexSobolevLpSpace [Fact (1 ≤ p)] :
    SMul ℂ (SobolevLpSpace G A γ s p) :=
  ⟨fun c f ↦ ⟨c • f.toLp, smul_memSobolevLp c f.memSobolevLp⟩⟩

/-- Projection `toLp` on constructor, `0`, `-`, `+`, `-`, and `•` in `SobolevLpSpace`. -/
@[simp] lemma SobolevLpSpace.toLp_mk (f : Lp A 2 (TauCeti.haarProb G))
    (h : MemSobolevLp γ s p f) : (⟨f, h⟩ : SobolevLpSpace G A γ s p).toLp = f := rfl
@[simp, grind =] lemma SobolevLpSpace.toLp_zero [Fact (1 ≤ p)] :
    (0 : SobolevLpSpace G A γ s p).toLp = 0 := rfl
@[simp, grind =] lemma SobolevLpSpace.toLp_neg [Fact (1 ≤ p)]
    (f : SobolevLpSpace G A γ s p) : (-f).toLp = -f.toLp := rfl
@[simp, grind =] lemma SobolevLpSpace.toLp_add [Fact (1 ≤ p)]
    (f₁ f₂ : SobolevLpSpace G A γ s p) : (f₁ + f₂).toLp = f₁.toLp + f₂.toLp := rfl
@[simp, grind =] lemma SobolevLpSpace.toLp_sub [Fact (1 ≤ p)]
    (f₁ f₂ : SobolevLpSpace G A γ s p) : (f₁ - f₂).toLp = f₁.toLp - f₂.toLp := rfl
@[simp, grind =] lemma SobolevLpSpace.toLp_smul [Fact (1 ≤ p)] (c : ℂ)
    (f : SobolevLpSpace G A γ s p) : (c • f).toLp = c • f.toLp := rfl

noncomputable instance instAddCommGroupSobolevLpSpace [Fact (1 ≤ p)] :
    AddCommGroup (SobolevLpSpace G A γ s p) where
  add_assoc f₁ f₂ f₃ := SobolevLpSpace.ext (add_assoc f₁.toLp f₂.toLp f₃.toLp)
  zero_add f := SobolevLpSpace.ext (zero_add f.toLp)
  add_zero f := SobolevLpSpace.ext (add_zero f.toLp)
  add_comm f₁ f₂ := SobolevLpSpace.ext (add_comm f₁.toLp f₂.toLp)
  neg_add_cancel f := SobolevLpSpace.ext (neg_add_cancel f.toLp)
  sub_eq_add_neg f₁ f₂ := SobolevLpSpace.ext (sub_eq_add_neg f₁.toLp f₂.toLp)
  nsmul := nsmulRec
  zsmul := zsmulRec

noncomputable instance instModuleComplexSobolevLpSpace [Fact (1 ≤ p)] :
    Module ℂ (SobolevLpSpace G A γ s p) where
  one_smul f := SobolevLpSpace.ext (one_smul ℂ f.toLp)
  mul_smul a b f := SobolevLpSpace.ext (mul_smul a b f.toLp)
  smul_zero a := SobolevLpSpace.ext (smul_zero a)
  smul_add a f₁ f₂ := SobolevLpSpace.ext (smul_add a f₁.toLp f₂.toLp)
  add_smul a b f := SobolevLpSpace.ext (add_smul a b f.toLp)
  zero_smul f := SobolevLpSpace.ext (zero_smul ℂ f.toLp)

/-- Canonical `ℂ`-linear embedding of `SobolevLpSpace G A γ s p` into `AssiamouaSpace G A p`. -/
noncomputable def SobolevLpSpace.toWeightedAssiamoua [Fact (1 ≤ p)] :
    SobolevLpSpace G A γ s p →ₗ[ℂ] AssiamouaSpace G A p where
  toFun f :=
    ⟨sobolevWeightedFourier γ s (f.toLp : G → A), (memSobolevLp_iff _ _ _ _).mp f.memSobolevLp⟩
  map_add' f₁ f₂ := DFunLike.ext _ _ fun σ ↦ by
    rw [AssiamouaSpace.coe_mk, AssiamouaSpace.add_apply, AssiamouaSpace.coe_mk,
      AssiamouaSpace.coe_mk]
    have heq := congrFun (sobolevWeightedFourier_congr_ae γ s (Lp.coeFn_add f₁.toLp f₂.toLp)) σ
    have hadd := congrFun (sobolevWeightedFourier_add γ s
      ((Lp.memLp f₁.toLp).integrable one_le_two)
      ((Lp.memLp f₂.toLp).integrable one_le_two)) σ
    exact heq.trans hadd
  map_smul' c f := DFunLike.ext _ _ fun σ ↦ by
    rw [RingHom.id_apply, AssiamouaSpace.coe_mk, AssiamouaSpace.smul_apply,
      AssiamouaSpace.coe_mk]
    have heq := congrFun (sobolevWeightedFourier_congr_ae γ s (Lp.coeFn_smul c f.toLp)) σ
    have hsmul := congrFun (sobolevWeightedFourier_smul γ s c (f.toLp : G → A)) σ
    exact heq.trans hsmul

/-- Pointwise evaluation of `SobolevLpSpace.toWeightedAssiamoua`. -/
@[simp, grind =]
lemma SobolevLpSpace.toWeightedAssiamoua_apply [Fact (1 ≤ p)] (f : SobolevLpSpace G A γ s p)
    (σ : UnitaryDual G) :
    f.toWeightedAssiamoua σ =
      (sobolevWeight γ s σ : ℂ) • vectorFourier (f.toLp : G → A) σ := by
  rw [SobolevLpSpace.toWeightedAssiamoua]; rfl

/-- Injectivity of `SobolevLpSpace.toWeightedAssiamoua` when `A` is complete. -/
theorem SobolevLpSpace.toWeightedAssiamoua_injective [Fact (1 ≤ p)] [CompleteSpace A] :
    Function.Injective
      (SobolevLpSpace.toWeightedAssiamoua (G := G) (A := A) (γ := γ) (s := s) (p := p)) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  refine SobolevLpSpace.ext (Lp.ext ?_)
  refine (ae_eq_zero_of_vectorFourier_eq_zero ((Lp.memLp f.toLp).integrable one_le_two)
    fun σ ↦ ?_).trans (Lp.coeFn_zero A 2 (TauCeti.haarProb G)).symm
  have hσ : (sobolevWeight γ s σ : ℂ) • vectorFourier (f.toLp : G → A) σ = 0 := by
    simpa only [SobolevLpSpace.toWeightedAssiamoua_apply, AssiamouaSpace.zero_apply] using
      DFunLike.congr_fun hf σ
  have hw : (sobolevWeight γ s σ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sobolevWeight_ne_zero γ s σ)
  exact (smul_eq_zero.mp hσ).resolve_left hw

section SobolevLpNormed

variable [Fact (1 ≤ p)] [CompleteSpace A]

noncomputable instance instNormedAddCommGroupSobolevLpSpace :
    NormedAddCommGroup (SobolevLpSpace G A γ s p) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun f := ‖f.toWeightedAssiamoua‖
      map_zero' := by rw [map_zero, norm_zero]
      neg' f := by rw [map_neg, norm_neg]
      add_le' f₁ f₂ := by rw [map_add]; exact norm_add_le _ _
      eq_zero_of_map_eq_zero' f hf := by
        rw [norm_eq_zero] at hf
        exact SobolevLpSpace.toWeightedAssiamoua_injective (hf.trans (map_zero _).symm) }

noncomputable instance instNormedSpaceComplexSobolevLpSpace :
    NormedSpace ℂ (SobolevLpSpace G A γ s p) where
  norm_smul_le c f := by
    change ‖(c • f).toWeightedAssiamoua‖ ≤ ‖c‖ * ‖f.toWeightedAssiamoua‖
    rw [map_smul]; exact norm_smul_le c _

/-- `SobolevLpSpace.toWeightedAssiamoua` as a linear isometry into `AssiamouaSpace G A p`. -/
noncomputable def SobolevLpSpace.toWeightedAssiamouaIsometry :
    SobolevLpSpace G A γ s p →ₗᵢ[ℂ] AssiamouaSpace G A p where
  toLinearMap := SobolevLpSpace.toWeightedAssiamoua
  norm_map' _ := rfl

/-- Exact norm formula on `SobolevLpSpace G A γ s ∞`. -/
@[simp, grind =]
theorem norm_sobolevLpSpace_top (f : SobolevLpSpace G A γ s ∞) :
    ‖f‖ = ⨆ σ : UnitaryDual G, sobolevWeight γ s σ * ‖vectorFourier (f.toLp : G → A) σ‖ := by
  change ‖f.toWeightedAssiamoua‖ = _
  rw [norm_assiamouaSpace_top]
  refine iSup_congr fun σ ↦ ?_
  rw [SobolevLpSpace.toWeightedAssiamoua_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (sobolevWeight_pos γ s σ).le]

/-- Exact norm formula on `SobolevLpSpace G A γ s p` for `1 ≤ p < ∞`. -/
theorem norm_sobolevLpSpace_of_ne_top (hp : p ≠ ∞) (f : SobolevLpSpace G A γ s p) :
    ‖f‖ = (∑' σ : UnitaryDual G, (repDimNat σ : ℝ) * sobolevWeight γ s σ ^ p.toReal *
      ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
        ‖vectorFourier (f.toLp : G → A) σ (repBasis σ j) (repBasis σ i)‖ ^ p.toReal) ^
      (1 / p.toReal) := by
  change ‖f.toWeightedAssiamoua‖ = _
  rw [norm_assiamouaSpace_of_ne_top hp]
  congr 1; refine tsum_congr fun σ ↦ ?_
  rw [mul_assoc]; congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [SobolevLpSpace.toWeightedAssiamoua_apply, smul_apply, smul_apply, norm_smul,
    Complex.norm_real, Real.norm_of_nonneg (sobolevWeight_pos γ s σ).le,
    Real.mul_rpow (sobolevWeight_pos γ s σ).le (norm_nonneg _)]

/-- Linear isometric equivalence `SobolevSpace G A γ s ≃ₗᵢ[ℂ] SobolevLpSpace G A γ s 2`. -/
noncomputable def sobolevSpaceEquivSobolevLpTwo :
    SobolevSpace G A γ s ≃ₗᵢ[ℂ] SobolevLpSpace G A γ s 2 where
  toFun f := ⟨f.toLp, (memSobolevLp_two_iff γ s f.toLp).mpr f.memSobolev⟩
  invFun f := ⟨f.toLp, (memSobolevLp_two_iff γ s f.toLp).mp f.memSobolevLp⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    change ‖(⟨f.toLp, _⟩ : SobolevLpSpace G A γ s 2).toWeightedAssiamoua‖ =
      ‖f.toWeightedAssiamoua‖
    rfl

/-- Pointwise `toLp` identity for `sobolevSpaceEquivSobolevLpTwo`. -/
@[simp, grind =]
lemma sobolevSpaceEquivSobolevLpTwo_apply (f : SobolevSpace G A γ s) :
    (sobolevSpaceEquivSobolevLpTwo f).toLp = f.toLp := by
  rw [sobolevSpaceEquivSobolevLpTwo]; rfl

/-- Pointwise `toLp` identity for `sobolevSpaceEquivSobolevLpTwo.symm`. -/
@[simp, grind =]
lemma sobolevSpaceEquivSobolevLpTwo_symm_apply (f : SobolevLpSpace G A γ s 2) :
    (sobolevSpaceEquivSobolevLpTwo.symm f).toLp = f.toLp := by
  rw [sobolevSpaceEquivSobolevLpTwo]; rfl

end SobolevLpNormed

end SobolevLpSpaceAPI

/-! ### Theorem 7.1(1)–(2): Hilbert-space completeness and contractive $L^2$ embedding -/

section Theorem71Hilbert

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [CompleteSpace A] {γ : UnitaryDual G → ℝ} {s : ℝ}

/-- Complex inner-product space structure on `SobolevSpace G A γ s` when `A` is a complex
Hilbert space, pulled back along `SobolevSpace.toWeightedAssiamouaIsometry`. -/
noncomputable instance instInnerProductSpaceSobolevSpace :
    InnerProductSpace ℂ (SobolevSpace G A γ s) where
  toNormedSpace := instNormedSpaceComplexSobolevSpace
  inner f₁ f₂ := ⟪f₁.toWeightedAssiamoua, f₂.toWeightedAssiamoua⟫_ℂ
  norm_sq_eq_re_inner f := by
    rw [norm_sobolevSpace_eq_toWeightedAssiamoua]
    exact InnerProductSpace.norm_sq_eq_re_inner _
  conj_inner_symm _ _ := inner_conj_symm _ _
  add_left _ _ _ := by simp only [map_add, inner_add_left]
  smul_left _ _ _ := by simp only [map_smul, inner_smul_left]

/-- Inner product on `SobolevSpace G A γ s` expressed via `toWeightedAssiamoua`. -/
@[simp]
theorem inner_sobolevSpace_eq (f₁ f₂ : SobolevSpace G A γ s) :
    ⟪f₁, f₂⟫_ℂ = ⟪f₁.toWeightedAssiamoua, f₂.toWeightedAssiamoua⟫_ℂ := rfl

/-- Explicit series formula for the inner product on `SobolevSpace G A γ s`. -/
theorem inner_sobolevSpace_tsum (f₁ f₂ : SobolevSpace G A γ s) :
    ⟪f₁, f₂⟫_ℂ =
      ∑' σ : UnitaryDual G, (repDimNat σ : ℂ) * (((1 + γ σ ^ 2) ^ s : ℝ) : ℂ) *
        ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
          ⟪vectorFourier (f₁.toLp : G → A) σ (repBasis σ j) (repBasis σ i),
            vectorFourier (f₂.toLp : G → A) σ (repBasis σ j) (repBasis σ i)⟫_ℂ := by
  rw [inner_sobolevSpace_eq, inner_assiamouaSpace_two]
  refine tsum_congr fun σ ↦ ?_
  have hsq : ((sobolevWeight γ s σ : ℝ) : ℂ) * (sobolevWeight γ s σ : ℂ) =
      (((1 + γ σ ^ 2) ^ s : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, sobolevWeight_sq]
  have hinner :
      (∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
          ⟪f₁.toWeightedAssiamoua σ (repBasis σ j) (repBasis σ i),
            f₂.toWeightedAssiamoua σ (repBasis σ j) (repBasis σ i)⟫_ℂ) =
        (((1 + γ σ ^ 2) ^ s : ℝ) : ℂ) *
          ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
            ⟪vectorFourier (f₁.toLp : G → A) σ (repBasis σ j) (repBasis σ i),
              vectorFourier (f₂.toLp : G → A) σ (repBasis σ j) (repBasis σ i)⟫_ℂ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [SobolevSpace.toWeightedAssiamoua_apply, smul_apply]
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, hsq]
  rw [hinner, mul_assoc]

private lemma sobolev_toWeightedAssiamoua_surjective (hs : 0 ≤ s) :
    Function.Surjective
      (SobolevSpace.toWeightedAssiamouaIsometry (G := G) (A := A) (γ := γ) (s := s)) := by
  intro φ
  let ψ_raw : AssiamouaAmbient G A := fun σ ↦ (sobolevWeight γ (-s) σ : ℂ) • φ σ
  have hψ_mem : MemAssiamoua G A 2 ψ_raw := by
    rw [memAssiamoua_of_ne_top_iff ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hφ := (memAssiamoua_of_ne_top_iff ENNReal.ofNat_ne_top _).mp φ.memAssiamoua
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hφ
    refine hφ.of_nonneg_of_le (fun _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) fun σ ↦ ?_
    refine mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_) (Nat.cast_nonneg _)
    dsimp only [ψ_raw]
    rw [smul_apply, smul_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (sobolevWeight_pos γ (-s) σ).le]
    have hle : sobolevWeight γ (-s) σ * ‖φ σ (repBasis σ j) (repBasis σ i)‖ ≤
        1 * ‖φ σ (repBasis σ j) (repBasis σ i)‖ :=
      mul_le_mul_of_nonneg_right (sobolevWeight_neg_le_one γ hs σ) (norm_nonneg _)
    rw [one_mul] at hle
    exact (sq_le_sq₀ (mul_nonneg (sobolevWeight_pos γ (-s) σ).le (norm_nonneg _))
      (norm_nonneg _)).mpr hle
  let ψ : AssiamouaSpace G A 2 := ⟨ψ_raw, hψ_mem⟩
  let f₀ : Lp A 2 (TauCeti.haarProb G) := vectorPlancherelEquiv.symm ψ
  have hf₀_four : ∀ σ : UnitaryDual G,
      sobolevWeightedFourier γ s (f₀ : G → A) σ = φ σ := fun σ ↦ by
    have hv : vectorFourier (f₀ : G → A) σ = ψ_raw σ := by
      simpa only [vectorPlancherelEquiv_apply, AssiamouaSpace.coe_mk, ψ] using
        DFunLike.congr_fun (vectorPlancherelEquiv.apply_symm_apply ψ) σ
    rw [sobolevWeightedFourier_apply, hv]
    dsimp only [ψ_raw]
    rw [smul_smul, ← Complex.ofReal_mul, sobolevWeight_mul_neg, Complex.ofReal_one, one_smul]
  have hf₀_mem : MemSobolev γ s f₀ := by
    rw [memSobolev_iff, show sobolevWeightedFourier γ s (f₀ : G → A) = φ.toFun from
      funext hf₀_four]
    exact φ.memAssiamoua
  exact ⟨⟨f₀, hf₀_mem⟩, DFunLike.ext _ _ hf₀_four⟩

/-- Repaired Theorem 7.1(1) for complex Hilbert spaces `A` and `0 ≤ s`:
`SobolevSpace.toWeightedAssiamouaIsometry` upgrades to a surjective `ℂ`-linear isometric
equivalence `SobolevSpace G A γ s ≃ₗᵢ[ℂ] AssiamouaSpace G A 2`. -/
noncomputable def sobolevEquivAssiamouaTwo (hs : 0 ≤ s) :
    SobolevSpace G A γ s ≃ₗᵢ[ℂ] AssiamouaSpace G A 2 :=
  LinearIsometryEquiv.ofSurjective
    (SobolevSpace.toWeightedAssiamouaIsometry (G := G) (A := A) (γ := γ) (s := s))
    (sobolev_toWeightedAssiamoua_surjective hs)

/-- Pointwise evaluation of `sobolevEquivAssiamouaTwo`. -/
@[simp, grind =]
lemma sobolevEquivAssiamouaTwo_apply (hs : 0 ≤ s) (f : SobolevSpace G A γ s)
    (σ : UnitaryDual G) :
    sobolevEquivAssiamouaTwo hs f σ =
      (sobolevWeight γ s σ : ℂ) • vectorFourier (f.toLp : G → A) σ := by
  rw [sobolevEquivAssiamouaTwo, LinearIsometryEquiv.coe_ofSurjective]
  exact SobolevSpace.toWeightedAssiamouaIsometry_apply f σ

/-- Repaired Theorem 7.1(1) for complex Hilbert spaces `A` and `0 ≤ s`: `SobolevSpace G A γ s`
is a complete inner-product (Hilbert) space. -/
theorem completeSpace_sobolevSpace (hs : 0 ≤ s) : CompleteSpace (SobolevSpace G A γ s) :=
  (completeSpace_congr
    (e := (sobolevEquivAssiamouaTwo (G := G) (A := A) (γ := γ) hs).toLinearEquiv.toEquiv)
    (sobolevEquivAssiamouaTwo (G := G) (A := A) (γ := γ) hs).isometry.isUniformEmbedding).mpr
    inferInstance

/-- Repaired Theorem 7.1(2) norm inequality for complex Hilbert spaces `A` and `0 ≤ s`:
`‖f.toLp‖ ≤ ‖f‖`. -/
theorem norm_toLp_le_sobolevSpace (hs : 0 ≤ s) (f : SobolevSpace G A γ s) : ‖f.toLp‖ ≤ ‖f‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← norm_sq_assiamoua_two_vectorFourier f.toLp,
    norm_sq_sobolevSpace_eq f]
  have hnorm_rpow := norm_assiamouaSpace_rpow_of_ne_top (G := G) (A := A) (p := 2)
    ENNReal.ofNat_ne_top ⟨vectorFourier (f.toLp : G → A), memAssiamoua_two_vectorFourier f.toLp⟩
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, AssiamouaSpace.coe_mk] at hnorm_rpow
  rw [hnorm_rpow]
  have hf_sum := (memSobolev_iff_summable γ s f.toLp).mp f.memSobolev
  have hf2_sum := (memAssiamoua_of_ne_top_iff (G := G) (A := A) ENNReal.ofNat_ne_top _).mp
    (memAssiamoua_two_vectorFourier f.toLp)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hf2_sum
  refine hf2_sum.tsum_le_tsum (fun σ ↦ ?_) hf_sum
  have h1s : 1 ≤ (1 + γ σ ^ 2) ^ s := Real.one_le_rpow (by linarith [sq_nonneg (γ σ)]) hs
  have hS_nonneg : 0 ≤ ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
      ‖vectorFourier (f.toLp : G → A) σ (repBasis σ j) (repBasis σ i)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc (repDimNat σ : ℝ) * ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
        ‖vectorFourier (f.toLp : G → A) σ (repBasis σ j) (repBasis σ i)‖ ^ 2
      = (repDimNat σ : ℝ) * 1 * ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
          ‖vectorFourier (f.toLp : G → A) σ (repBasis σ j) (repBasis σ i)‖ ^ 2 := by ring
    _ ≤ (repDimNat σ : ℝ) * (1 + γ σ ^ 2) ^ s *
          ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
            ‖vectorFourier (f.toLp : G → A) σ (repBasis σ j) (repBasis σ i)‖ ^ 2 := by
        gcongr

/-- Repaired Theorem 7.1(2) for complex Hilbert spaces `A` and `0 ≤ s`: canonical continuous
`ℂ`-linear embedding `SobolevSpace G A γ s →L[ℂ] Lp A 2 (TauCeti.haarProb G)`. -/
noncomputable def sobolevToLpCLM (hs : 0 ≤ s) :
    SobolevSpace G A γ s →L[ℂ] Lp A 2 (TauCeti.haarProb G) :=
  LinearMap.mkContinuous
    { toFun := SobolevSpace.toLp
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    1
    fun f ↦ by rw [one_mul]; exact norm_toLp_le_sobolevSpace hs f

/-- Pointwise evaluation of `sobolevToLpCLM`. -/
@[simp, grind =]
lemma sobolevToLpCLM_apply (hs : 0 ≤ s) (f : SobolevSpace G A γ s) :
    sobolevToLpCLM hs f = f.toLp := by
  rw [sobolevToLpCLM]; rfl

/-- Injectivity of `sobolevToLpCLM`. -/
theorem sobolevToLpCLM_injective (hs : 0 ≤ s) :
    Function.Injective (sobolevToLpCLM (G := G) (A := A) (γ := γ) hs) :=
  SobolevSpace.toLp_injective

/-- Operator norm bound `‖sobolevToLpCLM hs‖ ≤ 1`. -/
theorem norm_sobolevToLpCLM_le (hs : 0 ≤ s) :
    ‖sobolevToLpCLM (G := G) (A := A) (γ := γ) hs‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [one_mul, sobolevToLpCLM_apply] using norm_toLp_le_sobolevSpace hs f

end Theorem71Hilbert

/-! ### Theorem 7.1(3) and Banach completeness under embedding summability -/

section Theorem71Banach

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
  {γ : UnitaryDual G → ℝ} {s : ℝ}

omit [NormedSpace ℂ A] [CompleteSpace A] in
private lemma integrable_continuousMap_sob (g : C(G, A)) :
    Integrable (g : G → A) (TauCeti.haarProb G) :=
  (MemLp.of_bound (g.continuous.stronglyMeasurable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace g)).aestronglyMeasurable ‖g‖
    (Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm g x)).integrable le_rfl

private noncomputable def sobVectorFourierEvalCLM (τ : UnitaryDual G) :
    C(G, A) →L[ℂ] SesqMap (repSpace τ) A :=
  LinearMap.mkContinuous
    { toFun := fun h : C(G, A) ↦ vectorFourier (h : G → A) τ
      map_add' := fun h₁ h₂ ↦
        vectorFourier_add (integrable_continuousMap_sob h₁) (integrable_continuousMap_sob h₂) τ
      map_smul' := fun c h ↦ vectorFourier_smul c (h : G → A) τ }
    1
    fun h ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk]
      refine (norm_vectorFourier_le (integrable_continuousMap_sob h) τ).trans ?_
      have hle : ∫ x : G, ‖h x‖ ∂TauCeti.haarProb G ≤ ∫ _ : G, ‖h‖ ∂TauCeti.haarProb G :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const ‖h‖) (Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm h x)
      refine hle.trans_eq ?_
      rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]

omit [CompleteSpace A] in
private lemma sobVectorFourierEvalCLM_apply (τ : UnitaryDual G) (h : C(G, A)) :
    sobVectorFourierEvalCLM τ h = vectorFourier (h : G → A) τ := by
  rw [sobVectorFourierEvalCLM]; rfl

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [CompleteSpace A] in
private lemma sum_synthesis_singleton_norm_le
    (hsumm : Summable fun σ : UnitaryDual G ↦ (repDimNat σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s)
    (φ : AssiamouaSpace G A 2) (S : Finset (UnitaryDual G)) :
    ∑ σ ∈ S, ‖vectorFourierSynthesis {σ}
        (fun τ ↦ (sobolevWeight γ (-s) τ : ℂ) • φ τ)‖ ≤
      (∑' σ : UnitaryDual G, (repDimNat σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s) ^ (1 / 2 : ℝ) *
        ‖φ‖ := by
  classical
  let ψ : AssiamouaAmbient G A := fun τ ↦ (sobolevWeight γ (-s) τ : ℂ) • φ τ
  let F : Finset (Σ σ : UnitaryDual G, Fin (repDimNat σ) × Fin (repDimNat σ)) :=
    S.sigma fun _ ↦ Finset.univ
  let a : (Σ σ : UnitaryDual G, Fin (repDimNat σ) × Fin (repDimNat σ)) → ℝ :=
    fun idx ↦ Real.sqrt ((repDimNat idx.1 : ℝ) / (1 + γ idx.1 ^ 2) ^ s)
  let b : (Σ σ : UnitaryDual G, Fin (repDimNat σ) × Fin (repDimNat σ)) → ℝ :=
    fun idx ↦ Real.sqrt (repDimNat idx.1 : ℝ) *
      ‖φ idx.1 (repBasis idx.1 idx.2.1) (repBasis idx.1 idx.2.2)‖
  have h1g : ∀ σ : UnitaryDual G, 0 < 1 + γ σ ^ 2 := fun σ ↦ by linarith [sq_nonneg (γ σ)]
  have hprod : ∀ idx : Σ σ : UnitaryDual G, Fin (repDimNat σ) × Fin (repDimNat σ),
      a idx * b idx = (repDimNat idx.1 : ℝ) *
        ‖ψ idx.1 (repBasis idx.1 idx.2.1) (repBasis idx.1 idx.2.2)‖ := by
    rintro ⟨σ, i, j⟩
    dsimp only [a, b, ψ]
    rw [smul_apply, smul_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (sobolevWeight_pos γ (-s) σ).le]
    have hpow : ((1 + γ σ ^ 2) ^ s)⁻¹ = (sobolevWeight γ (-s) σ) ^ 2 := by
      rw [sobolevWeight_sq, Real.rpow_neg (h1g σ).le]
    have hsqrt_div : Real.sqrt ((repDimNat σ : ℝ) / (1 + γ σ ^ 2) ^ s) =
        Real.sqrt (repDimNat σ : ℝ) * sobolevWeight γ (-s) σ := by
      rw [div_eq_mul_inv, hpow, Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_sq (sobolevWeight_pos γ (-s) σ).le]
    rw [hsqrt_div]
    calc Real.sqrt (repDimNat σ : ℝ) * sobolevWeight γ (-s) σ *
          (Real.sqrt (repDimNat σ : ℝ) * ‖φ σ (repBasis σ i) (repBasis σ j)‖)
        = (Real.sqrt (repDimNat σ : ℝ) * Real.sqrt (repDimNat σ : ℝ)) *
            (sobolevWeight γ (-s) σ * ‖φ σ (repBasis σ i) (repBasis σ j)‖) := by ring
      _ = (repDimNat σ : ℝ) * (sobolevWeight γ (-s) σ * ‖φ σ (repBasis σ i) (repBasis σ j)‖) := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have ha_sum : ∑ idx ∈ F, a idx ^ 2 ≤
      ∑' σ : UnitaryDual G, (repDimNat σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s := by
    have hF : ∑ idx ∈ F, a idx ^ 2 = ∑ σ ∈ S, (repDimNat σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hsq : ∀ p : Fin (repDimNat σ) × Fin (repDimNat σ),
          a ⟨σ, p⟩ ^ 2 = (repDimNat σ : ℝ) / (1 + γ σ ^ 2) ^ s := fun _ ↦
        Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (h1g σ).le _))
      simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]
      ring
    rw [hF]
    exact hsumm.sum_le_tsum S fun _ _ ↦
      div_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) (Real.rpow_nonneg (h1g _).le _)
  have hb_sum : ∑ idx ∈ F, b idx ^ 2 ≤ ‖φ‖ ^ 2 := by
    have hF : ∑ idx ∈ F, b idx ^ 2 = ∑ σ ∈ S, (repDimNat σ : ℝ) *
        ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
          ‖φ σ (repBasis σ j) (repBasis σ i)‖ ^ 2 := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [b]
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hr := norm_assiamouaSpace_rpow_of_ne_top (G := G) (A := A) (p := 2) ENNReal.ofNat_ne_top φ
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hr
    have hsum_φ := (memAssiamoua_of_ne_top_iff (G := G) (A := A) ENNReal.ofNat_ne_top _).mp
      φ.memAssiamoua
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsum_φ
    rw [hF, hr]
    exact hsum_φ.sum_le_tsum S fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq F a b
  have hsum_ab : ∑ σ ∈ S, ‖vectorFourierSynthesis {σ} ψ‖ ≤ ∑ idx ∈ F, a idx * b idx := by
    have hF_ab : ∑ idx ∈ F, a idx * b idx = ∑ σ ∈ S, (repDimNat σ : ℝ) *
        ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
          ‖ψ σ (repBasis σ i) (repBasis σ j)‖ := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ hprod ⟨σ, i, j⟩
    rw [hF_ab]
    exact Finset.sum_le_sum fun σ _ ↦ norm_vectorFourierSynthesis_singleton_le σ ψ
  have htsum_nonneg : 0 ≤ ∑' σ : UnitaryDual G, (repDimNat σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s :=
    tsum_nonneg fun σ ↦
      div_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) (Real.rpow_nonneg (h1g σ).le _)
  have hsq_le : (∑ σ ∈ S, ‖vectorFourierSynthesis {σ} ψ‖) ^ 2 ≤
      (∑' σ : UnitaryDual G, (repDimNat σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s) * ‖φ‖ ^ 2 := by
    calc (∑ σ ∈ S, ‖vectorFourierSynthesis {σ} ψ‖) ^ 2
        ≤ (∑ idx ∈ F, a idx * b idx) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hsum_ab 2
      _ ≤ (∑ idx ∈ F, a idx ^ 2) * (∑ idx ∈ F, b idx ^ 2) := hcs
      _ ≤ (∑' σ : UnitaryDual G, (repDimNat σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s) * ‖φ‖ ^ 2 :=
          mul_le_mul ha_sum hb_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) htsum_nonneg
  have hrhs_eq :
      ((∑' σ : UnitaryDual G, (repDimNat σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s) ^ (1 / 2 : ℝ) *
          ‖φ‖) ^ 2 =
        (∑' σ : UnitaryDual G, (repDimNat σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s) * ‖φ‖ ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul htsum_nonneg]
    norm_num
  rw [← hrhs_eq] at hsq_le
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (Real.rpow_nonneg htsum_nonneg _) (norm_nonneg _)) hsq_le

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [CompleteSpace A] in
private lemma summable_synthesis_singleton_norm
    (hsumm : Summable fun σ : UnitaryDual G ↦ (repDimNat σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s)
    (φ : AssiamouaSpace G A 2) :
    Summable fun σ : UnitaryDual G ↦
      ‖vectorFourierSynthesis {σ} (fun τ ↦ (sobolevWeight γ (-s) τ : ℂ) • φ τ)‖ :=
  summable_of_sum_le (fun _ ↦ norm_nonneg _) (sum_synthesis_singleton_norm_le hsumm φ)

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
private lemma summable_synthesis_singleton
    (hsumm : Summable fun σ : UnitaryDual G ↦ (repDimNat σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s)
    (φ : AssiamouaSpace G A 2) :
    Summable fun σ : UnitaryDual G ↦
      vectorFourierSynthesis {σ} (fun τ ↦ (sobolevWeight γ (-s) τ : ℂ) • φ τ) :=
  (summable_synthesis_singleton_norm hsumm φ).of_norm

private noncomputable def synthesisFromAssiamouaCLM
    (hsumm : Summable fun σ : UnitaryDual G ↦ (repDimNat σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s) :
    AssiamouaSpace G A 2 →L[ℂ] C(G, A) :=
  LinearMap.mkContinuous
    { toFun φ := ∑' σ : UnitaryDual G,
        vectorFourierSynthesis {σ} (fun τ ↦ (sobolevWeight γ (-s) τ : ℂ) • φ τ)
      map_add' φ₁ φ₂ := by
        have hlin : ∀ σ : UnitaryDual G,
            vectorFourierSynthesis {σ} (fun τ ↦ (sobolevWeight γ (-s) τ : ℂ) • (φ₁ + φ₂) τ) =
              vectorFourierSynthesis {σ} (fun τ ↦ (sobolevWeight γ (-s) τ : ℂ) • φ₁ τ) +
                vectorFourierSynthesis {σ} (fun τ ↦ (sobolevWeight γ (-s) τ : ℂ) • φ₂ τ) :=
          fun σ ↦ ContinuousMap.ext fun x ↦ by
            simp [vectorFourierSynthesis_apply, smul_add, Finset.sum_add_distrib]
        simp_rw [hlin]
        exact (summable_synthesis_singleton hsumm φ₁).tsum_add
          (summable_synthesis_singleton hsumm φ₂)
      map_smul' c φ := by
        have hlin : ∀ σ : UnitaryDual G,
            vectorFourierSynthesis {σ} (fun τ ↦ (sobolevWeight γ (-s) τ : ℂ) • (c • φ) τ) =
              c • vectorFourierSynthesis {σ} (fun τ ↦ (sobolevWeight γ (-s) τ : ℂ) • φ τ) :=
          fun σ ↦ ContinuousMap.ext fun x ↦ by
            simp only [vectorFourierSynthesis_apply, AssiamouaSpace.smul_apply, smul_apply,
              ContinuousMap.coe_smul, Pi.smul_apply, Finset.sum_singleton, Finset.smul_sum]
            simp only [smul_comm _ c]
        simp_rw [hlin, RingHom.id_apply]
        exact ((summable_synthesis_singleton hsumm φ).hasSum.const_smul c).tsum_eq }
    ((∑' σ : UnitaryDual G, (repDimNat σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s) ^ (1 / 2 : ℝ))
    fun φ ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      exact (norm_tsum_le_tsum_norm (summable_synthesis_singleton_norm hsumm φ)).trans
        (Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _)
          (sum_synthesis_singleton_norm_le hsumm φ))

omit [MeasurableSpace G] [BorelSpace G] in
private lemma synthesisFromAssiamouaCLM_apply
    (hsumm : Summable fun σ : UnitaryDual G ↦ (repDimNat σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s)
    (φ : AssiamouaSpace G A 2) :
    synthesisFromAssiamouaCLM hsumm φ = ∑' σ : UnitaryDual G,
      vectorFourierSynthesis {σ} (fun τ ↦ (sobolevWeight γ (-s) τ : ℂ) • φ τ) := by
  rw [synthesisFromAssiamouaCLM]; rfl

private lemma vectorFourier_synthesisFromAssiamouaCLM
    (hsumm : Summable fun σ : UnitaryDual G ↦ (repDimNat σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s)
    (φ : AssiamouaSpace G A 2) (τ : UnitaryDual G) :
    vectorFourier (synthesisFromAssiamouaCLM hsumm φ : G → A) τ =
      (sobolevWeight γ (-s) τ : ℂ) • φ τ := by
  classical
  have hs : HasSum (fun σ : UnitaryDual G ↦
      vectorFourierSynthesis {σ} (fun ν ↦ (sobolevWeight γ (-s) ν : ℂ) • φ ν))
      (synthesisFromAssiamouaCLM hsumm φ) := by
    rw [synthesisFromAssiamouaCLM_apply]
    exact (summable_synthesis_singleton hsumm φ).hasSum
  have h1 := (sobVectorFourierEvalCLM (G := G) (A := A) τ).hasSum hs
  have h1' : HasSum (fun σ : UnitaryDual G ↦
      if σ = τ then (sobolevWeight γ (-s) τ : ℂ) • φ τ else 0)
      (vectorFourier (synthesisFromAssiamouaCLM hsumm φ : G → A) τ) := by
    rw [sobVectorFourierEvalCLM_apply] at h1
    refine h1.congr_fun fun σ ↦ ?_
    rw [sobVectorFourierEvalCLM_apply, vectorFourier_vectorFourierSynthesis (Classical.decEq _)]
    by_cases hστ : σ = τ
    · subst hστ; simp
    · have hnot : τ ∉ ({σ} : Finset (UnitaryDual G)) := by simpa using Ne.symm hστ
      simp [hστ, hnot]
  exact h1'.unique (hasSum_ite_eq τ ((sobolevWeight γ (-s) τ : ℂ) • φ τ))

/-- Theorem 7.1(3) for arbitrary complex Banach spaces `A`: assuming
`∑' σ, d_σ^3 / (1 + γ σ^2)^s < ∞`, the continuous linear embedding
`SobolevSpace G A γ s →L[ℂ] C(G, A)`. -/
noncomputable def sobolevToContinuousMapCLM
    (hsumm : Summable fun σ : UnitaryDual G ↦ (repDimNat σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s) :
    SobolevSpace G A γ s →L[ℂ] C(G, A) :=
  (synthesisFromAssiamouaCLM hsumm).comp
    (SobolevSpace.toWeightedAssiamouaIsometry
      (G := G) (A := A) (γ := γ) (s := s)).toContinuousLinearMap

/-- Unfolding identity for `sobolevToContinuousMapCLM`. -/
lemma sobolevToContinuousMapCLM_def
    (hsumm : Summable fun σ : UnitaryDual G ↦ (repDimNat σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s)
    (f : SobolevSpace G A γ s) :
    sobolevToContinuousMapCLM hsumm f =
      ∑' σ : UnitaryDual G, vectorFourierSynthesis {σ} (vectorFourier (f.toLp : G → A)) := by
  rw [sobolevToContinuousMapCLM, ContinuousLinearMap.comp_apply]
  change synthesisFromAssiamouaCLM hsumm f.toWeightedAssiamoua = _
  rw [synthesisFromAssiamouaCLM_apply]
  refine tsum_congr fun σ ↦ congrArg (vectorFourierSynthesis {σ}) (funext fun τ ↦ ?_)
  rw [SobolevSpace.toWeightedAssiamoua_apply, smul_smul, ← Complex.ofReal_mul, mul_comm,
    sobolevWeight_mul_neg, Complex.ofReal_one, one_smul]

/-- Unconditional Fourier series convergence of `sobolevToContinuousMapCLM hsumm f` in `C(G, A)`. -/
theorem hasSum_sobolevToContinuousMapCLM
    (hsumm : Summable fun σ : UnitaryDual G ↦ (repDimNat σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s)
    (f : SobolevSpace G A γ s) :
    HasSum (fun σ : UnitaryDual G ↦
      vectorFourierSynthesis {σ} (vectorFourier (f.toLp : G → A)))
      (sobolevToContinuousMapCLM hsumm f) := by
  have heq : (fun σ : UnitaryDual G ↦
      vectorFourierSynthesis {σ} (vectorFourier (f.toLp : G → A))) =
      fun σ : UnitaryDual G ↦ vectorFourierSynthesis {σ}
        (fun τ ↦ (sobolevWeight γ (-s) τ : ℂ) • f.toWeightedAssiamoua τ) := by
    funext σ; congr 1; funext τ
    rw [SobolevSpace.toWeightedAssiamoua_apply, smul_smul, ← Complex.ofReal_mul, mul_comm,
      sobolevWeight_mul_neg, Complex.ofReal_one, one_smul]
  rw [sobolevToContinuousMapCLM_def, heq]
  exact (summable_synthesis_singleton hsumm f.toWeightedAssiamoua).hasSum

/-- Norm bound `‖sobolevToContinuousMapCLM hsumm f‖ ≤ (∑' σ, d_σ^3 / (1 + γ σ^2)^s)^(1/2) * ‖f‖`. -/
theorem norm_sobolevToContinuousMapCLM_apply_le
    (hsumm : Summable fun σ : UnitaryDual G ↦ (repDimNat σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s)
    (f : SobolevSpace G A γ s) :
    ‖sobolevToContinuousMapCLM hsumm f‖ ≤
      (∑' σ : UnitaryDual G, (repDimNat σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s) ^ (1 / 2 : ℝ) *
        ‖f‖ := by
  have hnonneg : 0 ≤ ∑' σ : UnitaryDual G, (repDimNat σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s :=
    tsum_nonneg fun σ ↦ div_nonneg (pow_nonneg (Nat.cast_nonneg _) 3)
      (Real.rpow_nonneg (by linarith [sq_nonneg (γ σ)]) _)
  change ‖synthesisFromAssiamouaCLM hsumm f.toWeightedAssiamoua‖ ≤ _
  exact (synthesisFromAssiamouaCLM hsumm).le_of_opNorm_le
    (LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg hnonneg (1 / 2 : ℝ))
      (fun φ ↦ (norm_tsum_le_tsum_norm (summable_synthesis_singleton_norm hsumm φ)).trans
        (Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _)
          (sum_synthesis_singleton_norm_le hsumm φ))))
    f.toWeightedAssiamoua

/-- Operator norm bound on `sobolevToContinuousMapCLM hsumm`. -/
theorem norm_sobolevToContinuousMapCLM_le
    (hsumm : Summable fun σ : UnitaryDual G ↦ (repDimNat σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s) :
    ‖sobolevToContinuousMapCLM (G := G) (A := A) (γ := γ) (s := s) hsumm‖ ≤
      (∑' σ : UnitaryDual G, (repDimNat σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s) ^ (1 / 2 : ℝ) := by
  have hnonneg : 0 ≤ ∑' σ : UnitaryDual G, (repDimNat σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s :=
    tsum_nonneg fun σ ↦ div_nonneg (pow_nonneg (Nat.cast_nonneg _) 3)
      (Real.rpow_nonneg (by linarith [sq_nonneg (γ σ)]) _)
  exact ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg hnonneg _)
    (norm_sobolevToContinuousMapCLM_apply_le hsumm)

/-- `sobolevToContinuousMapCLM hsumm f` agrees almost everywhere with `f.toLp`. -/
theorem sobolevToContinuousMapCLM_ae_eq
    (hsumm : Summable fun σ : UnitaryDual G ↦ (repDimNat σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s)
    (f : SobolevSpace G A γ s) :
    (sobolevToContinuousMapCLM hsumm f : G → A) =ᵐ[TauCeti.haarProb G] (f.toLp : G → A) := by
  have hfour : ∀ τ : UnitaryDual G,
      vectorFourier ((sobolevToContinuousMapCLM hsumm f : G → A) - (f.toLp : G → A)) τ = 0 := by
    intro τ
    rw [vectorFourier_sub (integrable_continuousMap_sob _)
      ((Lp.memLp f.toLp).integrable one_le_two) τ]
    change vectorFourier (synthesisFromAssiamouaCLM hsumm f.toWeightedAssiamoua : G → A) τ -
      vectorFourier (f.toLp : G → A) τ = 0
    rw [vectorFourier_synthesisFromAssiamouaCLM hsumm f.toWeightedAssiamoua τ,
      SobolevSpace.toWeightedAssiamoua_apply, smul_smul, ← Complex.ofReal_mul, mul_comm,
      sobolevWeight_mul_neg, Complex.ofReal_one, one_smul, sub_self]
  filter_upwards [ae_eq_zero_of_vectorFourier_eq_zero
    ((integrable_continuousMap_sob _).sub ((Lp.memLp f.toLp).integrable one_le_two))
    hfour] with x hx
  exact sub_eq_zero.mp hx

/-- `continuousMapToLpCLM 2 (sobolevToContinuousMapCLM hsumm f) = f.toLp`. -/
@[simp]
theorem continuousMapToLpCLM_sobolevToContinuousMapCLM
    (hsumm : Summable fun σ : UnitaryDual G ↦ (repDimNat σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s)
    (f : SobolevSpace G A γ s) :
    continuousMapToLpCLM 2 (sobolevToContinuousMapCLM hsumm f) = f.toLp :=
  Lp.ext ((coeFn_continuousMapToLpCLM 2 (sobolevToContinuousMapCLM hsumm f)).trans
    (sobolevToContinuousMapCLM_ae_eq hsumm f))

/-- Injectivity of `sobolevToContinuousMapCLM hsumm`. -/
theorem sobolevToContinuousMapCLM_injective
    (hsumm : Summable fun σ : UnitaryDual G ↦ (repDimNat σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s) :
    Function.Injective (sobolevToContinuousMapCLM (G := G) (A := A) (γ := γ) (s := s) hsumm) := by
  intro f₁ f₂ h
  refine SobolevSpace.ext ?_
  calc f₁.toLp = continuousMapToLpCLM 2 (sobolevToContinuousMapCLM hsumm f₁) :=
        (continuousMapToLpCLM_sobolevToContinuousMapCLM hsumm f₁).symm
    _ = continuousMapToLpCLM 2 (sobolevToContinuousMapCLM hsumm f₂) := by rw [h]
    _ = f₂.toLp := continuousMapToLpCLM_sobolevToContinuousMapCLM hsumm f₂

/-- Completeness of `SobolevSpace G A γ s` for ANY complex Banach space `A` (without Hilbert
structure) under the embedding summability hypothesis `∑' σ, d_σ^3 / (1 + γ σ^2)^s < ∞`. -/
theorem completeSpace_sobolevSpace_of_summable
    (hsumm : Summable fun σ : UnitaryDual G ↦ (repDimNat σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ s) :
    CompleteSpace (SobolevSpace G A γ s) := by
  let e : SobolevSpace G A γ s ≃ₗᵢ[ℂ] AssiamouaSpace G A 2 :=
    LinearIsometryEquiv.ofSurjective
      (SobolevSpace.toWeightedAssiamouaIsometry (G := G) (A := A) (γ := γ) (s := s)) <| by
        intro φ
        let g : C(G, A) := synthesisFromAssiamouaCLM hsumm φ
        let f₀ : Lp A 2 (TauCeti.haarProb G) := continuousMapToLpCLM 2 g
        have hf₀_four : ∀ σ : UnitaryDual G,
            sobolevWeightedFourier γ s (f₀ : G → A) σ = φ σ := fun σ ↦ by
          rw [sobolevWeightedFourier_apply,
            vectorFourier_congr_ae (coeFn_continuousMapToLpCLM 2 g) σ,
            vectorFourier_synthesisFromAssiamouaCLM hsumm φ σ, smul_smul, ← Complex.ofReal_mul,
            sobolevWeight_mul_neg, Complex.ofReal_one, one_smul]
        have hf₀_mem : MemSobolev γ s f₀ := by
          rw [memSobolev_iff, show sobolevWeightedFourier γ s (f₀ : G → A) = φ.toFun from
            funext hf₀_four]
          exact φ.memAssiamoua
        exact ⟨⟨f₀, hf₀_mem⟩, DFunLike.ext _ _ hf₀_four⟩
  exact (completeSpace_congr (e := e.toLinearEquiv.toEquiv)
    e.isometry.isUniformEmbedding).mpr inferInstance

end Theorem71Banach

end Papers.arxiv_2410_15211
