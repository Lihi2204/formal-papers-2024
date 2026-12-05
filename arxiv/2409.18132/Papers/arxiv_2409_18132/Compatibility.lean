module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungcheol Shin, Myungjoo Kang,
   "Decomposition of one-layer neural networks via the infinite sum of reproducing kernel Banach
   spaces", arXiv:2409.18132, https://arxiv.org/abs/2409.18132. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18132.RKBS

/-!
# Compatibility Between Infinite Sums of RKBSs and Direct Sums of Feature Spaces

This module formalizes under standard Lean axioms the compatibility theory between infinite
`ℓ^p`-sums of reproducing kernel Banach spaces (RKBSs) and `ℓ^p`-direct sums of Banach feature
spaces, together with isometric feature-space pullback invariance, from `arXiv:2409.18132` (§4.1
and §4.2):

1. **Coordinatewise quotient projections and isometries**: `directSumQuotientCLM`, its operator-norm
   bound and surjectivity `surjective_directSumQuotientCLM`, and `directSumCongrEquiv`.
2. **Coordinatewise RKBS realization operator and comparable fiber norms**: `directSumApplyCLM`
   ($\widetilde{(A_i)_{i \in I}} = \widetilde{(\hat{A}_i)_{i \in I}} \circ \widetilde{(\pi_i)}$),
   surjectivity, and exact fiber-norm identities `sInf_norm_preimage_directSumApplyCLM` and
   `sInf_norm_rpow_preimage_directSumApplyCLM`.
3. **Bidirectional compatibility and commutative factorization over arbitrary index sets**:
   `directSumTripleOfFamily` constructs a direct-sum feature triple inducing `sumRKBS`; conversely,
   any `T : RKBSTriple X (lp Ψ p)` decomposes into `RKBSTriple.coordTriple` with `ℓ^q`-summable
   evaluations recovering `T.toRKBS` and `RKBSTriple.quotientSumRKBSEquiv` (with no `DecidableEq ι`
   or `Nonempty ι` leaked into public compatibility signatures).
4. **Isometric feature-space pullback invariance**: `RKBSTriple.pullbackIso` and
   `RKBSTriple.pullbackQuotientEquiv` along `ξ : Ψ₁ ≃ₗᵢ[ℝ] Ψ₂`.
5. **Infinite-dimensional tent-wavelet round-trip compatibility benchmark**: `tentDirectSumTriple`,
   coordinate recovery, `tentDirectSumIso : ℓ^2(ℕ) ≃ₗᵢ[ℝ] tentSumRKBS`, and canonical pullback.

## Main declarations

- `Papers.arxiv_2409_18132.directSumQuotientCLM`, `Papers.arxiv_2409_18132.directSumCongrEquiv`,
  `Papers.arxiv_2409_18132.norm_directSumQuotientCLM_le`,
  `Papers.arxiv_2409_18132.surjective_directSumQuotientCLM`
- `Papers.arxiv_2409_18132.directSumApplyCLM`,
  `Papers.arxiv_2409_18132.directSumApplyCLM_apply`,
  `Papers.arxiv_2409_18132.coe_directSumApplyCLM_apply`,
  `Papers.arxiv_2409_18132.norm_directSumApplyCLM_le`,
  `Papers.arxiv_2409_18132.norm_directSumApplyCLM_apply_le`,
  `Papers.arxiv_2409_18132.surjective_directSumApplyCLM`,
  `Papers.arxiv_2409_18132.sInf_norm_preimage_directSumApplyCLM`,
  `Papers.arxiv_2409_18132.sInf_norm_rpow_preimage_directSumApplyCLM`
- `Papers.arxiv_2409_18132.directSumTripleOfFamily`,
  `Papers.arxiv_2409_18132.directSumTripleOfFamily_rkbsMap_eq`,
  `Papers.arxiv_2409_18132.directSumTripleOfFamily_toRKBS`,
  `Papers.arxiv_2409_18132.exists_directSumRKBSTriple_identical_sumRKBS`
- `Papers.arxiv_2409_18132.RKBSTriple.coordTriple`,
  `Papers.arxiv_2409_18132.RKBSTriple.memℓp_coordTriple_featureMap`,
  `Papers.arxiv_2409_18132.RKBSTriple.memℓp_coordTriple_evalCLM`,
  `Papers.arxiv_2409_18132.RKBSTriple.coordTriple_diagram_commutes`,
  `Papers.arxiv_2409_18132.RKBSTriple.toRKBS_eq_sumRKBS_coordTriple`,
  `Papers.arxiv_2409_18132.RKBSTriple.quotientSumRKBSEquiv`,
  `Papers.arxiv_2409_18132.exists_coordRKBSTriples_identical_sumRKBS`
- `Papers.arxiv_2409_18132.RKBSTriple.pullbackIso`,
  `Papers.arxiv_2409_18132.RKBSTriple.pullbackQuotientEquiv`,
  `Papers.arxiv_2409_18132.RKBSTriple.pullbackIso_toRKBS`,
  `Papers.arxiv_2409_18132.exists_rkbsTriple_of_linearIsometryEquiv`
- `Papers.arxiv_2409_18132.tentDirectSumTriple`, `Papers.arxiv_2409_18132.tentDirectSumIso`,
  `Papers.arxiv_2409_18132.pullbackIso_tentDirectSumIso`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.18132`):
- §4.1, `\label{lem. for compatibility}` (lines 396–439): `directSumQuotientCLM`,
  `norm_directSumQuotientCLM_le`, `surjective_directSumQuotientCLM`, `directSumCongrEquiv`.
- §4.1,
  `\label{eq. compatability (3).1}` (lines 444–636; also applied in §5.3 lines 1083–1087):
  `directSumApplyCLM`, `sInf_norm_preimage_directSumApplyCLM`,
  `sInf_norm_rpow_preimage_directSumApplyCLM`, `directSumTripleOfFamily`,
  `directSumTripleOfFamily_rkbsMap_eq`, `directSumTripleOfFamily_toRKBS`,
  `exists_directSumRKBSTriple_identical_sumRKBS`, `RKBSTriple.coordTriple`,
  `RKBSTriple.memℓp_coordTriple_featureMap`, `RKBSTriple.memℓp_coordTriple_evalCLM`,
  `RKBSTriple.coordTriple_diagram_commutes`, `RKBSTriple.toRKBS_eq_sumRKBS_coordTriple`,
  `RKBSTriple.quotientSumRKBSEquiv`, `exists_coordRKBSTriples_identical_sumRKBS`.
- §4.2, `\label{lem. using lee 4.2.2}` (lines 641–667): `RKBSTriple.pullbackIso`,
  `RKBSTriple.pullbackQuotientEquiv`, `RKBSTriple.pullbackIso_toRKBS`,
  `exists_rkbsTriple_of_linearIsometryEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2409_18132

universe u v w w'

/-! ### 1. Coordinatewise Quotient Operators and Isometric Isomorphisms on `lp` Direct Sums -/

section DirectSumOperators

variable {ι : Type v} {E : ι → Type w} {Y : ι → Type w'}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]

/-- **Coordinatewise quotient projection** $\widetilde{(\pi_i)_{i \in I}} : \bigoplus_{i \in I}^p
E_i \to \bigoplus_{i \in I}^p (E_i / D_i)$ on real `ℓ^p`-direct sums (`1 ≤ p ≤ ∞`) for closed
linear subspaces `D i ≤ E i`. -/
def directSumQuotientCLM (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (D : ∀ i, Submodule ℝ (E i)) [∀ i, IsClosed (D i : Set (E i))] :
    lp E p →L[ℝ] lp (fun i ↦ E i ⧸ D i) p :=
  lp.quotientMapCLM p D

theorem directSumQuotientCLM_def (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (D : ∀ i, Submodule ℝ (E i)) [∀ i, IsClosed (D i : Set (E i))] :
    directSumQuotientCLM p D = lp.quotientMapCLM p D := by rfl

@[simp, grind =]
theorem directSumQuotientCLM_apply (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (D : ∀ i, Submodule ℝ (E i)) [∀ i, IsClosed (D i : Set (E i))] (x : lp E p) (i : ι) :
    directSumQuotientCLM p D x i = Submodule.Quotient.mk (x i) :=
  lp.quotientMapCLM_apply p D x i

theorem directSumQuotientCLM_single [DecidableEq ι] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (D : ∀ i, Submodule ℝ (E i)) [∀ i, IsClosed (D i : Set (E i))] (i : ι) (v : E i) :
    directSumQuotientCLM p D (lp.single p i v) = lp.single p i (Submodule.Quotient.mk v) :=
  lp.quotientMapCLM_single p D i v

/-- Operator-norm bound $\lVert \widetilde{(\pi_i)_{i \in I}} \rVert \le 1$. -/
theorem norm_directSumQuotientCLM_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (D : ∀ i, Submodule ℝ (E i)) [∀ i, IsClosed (D i : Set (E i))] :
    ‖directSumQuotientCLM p D‖ ≤ 1 :=
  lp.norm_quotientMapCLM_le p D

/-- Pointwise contraction $\lVert \widetilde{(\pi_i)_{i \in I}}(x) \rVert \le \lVert x \rVert$. -/
theorem norm_directSumQuotientCLM_apply_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (D : ∀ i, Submodule ℝ (E i)) [∀ i, IsClosed (D i : Set (E i))] (x : lp E p) :
    ‖directSumQuotientCLM p D x‖ ≤ ‖x‖ :=
  lp.norm_quotientMapCLM_apply_le p D x

/-- **Surjectivity of the coordinatewise quotient operator** $\widetilde{(\pi_i)_{i \in I}}$ over
arbitrary index sets (`1 ≤ p ≤ ∞`). -/
theorem surjective_directSumQuotientCLM (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (D : ∀ i, Submodule ℝ (E i)) [∀ i, IsClosed (D i : Set (E i))] :
    Function.Surjective (directSumQuotientCLM p D) :=
  lp.surjective_quotientMapCLM p D

/-- **Coordinatewise linear isometric isomorphism** $\widetilde{(\phi_i)_{i \in I}} :
\bigoplus_{i \in I}^p E_i \simeq_{\ell i} \bigoplus_{i \in I}^p Y_i$ induced by a family of linear
isometric isomorphisms `φ : ∀ i, E i ≃ₗᵢ[ℝ] Y i` (`1 ≤ p ≤ ∞`). -/
def directSumCongrEquiv (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : ∀ i, E i ≃ₗᵢ[ℝ] Y i) :
    lp E p ≃ₗᵢ[ℝ] lp Y p :=
  lp.congrLinearIsometryEquiv ℝ p φ

theorem directSumCongrEquiv_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : ∀ i, E i ≃ₗᵢ[ℝ] Y i) :
    directSumCongrEquiv p φ = lp.congrLinearIsometryEquiv ℝ p φ := by rfl

@[simp, grind =]
theorem directSumCongrEquiv_apply (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (φ : ∀ i, E i ≃ₗᵢ[ℝ] Y i) (x : lp E p) (i : ι) :
    directSumCongrEquiv p φ x i = φ i (x i) :=
  lp.congrLinearIsometryEquiv_apply φ x i

@[simp, grind =]
theorem directSumCongrEquiv_symm_apply (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (φ : ∀ i, E i ≃ₗᵢ[ℝ] Y i) (y : lp Y p) (i : ι) :
    (directSumCongrEquiv p φ).symm y i = (φ i).symm (y i) :=
  lp.congrLinearIsometryEquiv_symm_apply φ y i

theorem directSumCongrEquiv_single [DecidableEq ι] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (φ : ∀ i, E i ≃ₗᵢ[ℝ] Y i) (i : ι) (v : E i) :
    directSumCongrEquiv p φ (lp.single p i v) = lp.single p i (φ i v) :=
  lp.congrLinearIsometryEquiv_single φ i v

end DirectSumOperators

/-! ### 2. Coordinatewise RKBS Realization Operator and Comparable Fiber-Norm Identities -/

section DirectSumApply

variable {X : Type u} {ι : Type v} {Ψ : ι → Type w}
  [∀ i, NormedAddCommGroup (Ψ i)] [∀ i, NormedSpace ℝ (Ψ i)] [∀ i, CompleteSpace (Ψ i)]

/-- **Coordinatewise RKBS realization operator**
$\widetilde{(A_i)_{i \in I}} := \widetilde{(\hat{A}_i)_{i \in I}} \circ
\widetilde{(\pi_i)_{i \in I}} : \bigoplus_{i \in I}^p \Psi_i \to \bigoplus_{i \in I}^p
\mathcal{B}_i$ (`1 ≤ p ≤ ∞`) for a family of RKBS triples `T : ∀ i, RKBSTriple X (Ψ i)`. -/
def directSumApplyCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : ∀ i, RKBSTriple X (Ψ i)) :
    lp Ψ p →L[ℝ] lp (fun i ↦ (T i).toRKBS) p :=
  (lp.congrLinearIsometryEquiv ℝ p
      (fun i ↦ (T i).quotientEquiv)).toLinearIsometry.toContinuousLinearMap.comp
    (lp.quotientMapCLM p (fun i ↦ LinearMap.ker (T i).rkbsMap))

theorem directSumApplyCLM_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : ∀ i, RKBSTriple X (Ψ i)) :
    directSumApplyCLM p T =
      (lp.congrLinearIsometryEquiv ℝ p
          (fun i ↦ (T i).quotientEquiv)).toLinearIsometry.toContinuousLinearMap.comp
        (lp.quotientMapCLM p (fun i ↦ LinearMap.ker (T i).rkbsMap)) := by rfl

theorem directSumApplyCLM_eq_comp_directSum (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (T : ∀ i, RKBSTriple X (Ψ i)) :
    directSumApplyCLM p T =
      (directSumCongrEquiv p
          (fun i ↦ (T i).quotientEquiv)).toLinearIsometry.toContinuousLinearMap.comp
        (directSumQuotientCLM p (fun i ↦ LinearMap.ker (T i).rkbsMap)) := by rfl

@[simp, grind =]
theorem directSumApplyCLM_apply (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (T : ∀ i, RKBSTriple X (Ψ i)) (μ : lp Ψ p) (i : ι) :
    directSumApplyCLM p T μ i = (T i).applyCLM (μ i) := by
  change lp.congrLinearIsometryEquiv ℝ p (fun j ↦ (T j).quotientEquiv)
    (lp.quotientMapCLM p (fun j ↦ LinearMap.ker (T j).rkbsMap) μ) i = (T i).applyCLM (μ i)
  rw [lp.congrLinearIsometryEquiv_apply, lp.quotientMapCLM_apply, RKBSTriple.quotientEquiv_mk]

@[grind =]
theorem coe_directSumApplyCLM_apply (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (T : ∀ i, RKBSTriple X (Ψ i)) (μ : lp Ψ p) (i : ι) :
    (directSumApplyCLM p T μ i : X → ℝ) = (T i).rkbsMap (μ i) := by
  rw [directSumApplyCLM_apply, RKBSTriple.coe_applyCLM]

theorem directSumApplyCLM_apply_eval (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (T : ∀ i, RKBSTriple X (Ψ i)) (μ : lp Ψ p) (i : ι) (x : X) :
    directSumApplyCLM p T μ i x = (T i).featureMap x (μ i) := by
  rw [directSumApplyCLM_apply, RKBSTriple.applyCLM_apply]

theorem directSumApplyCLM_single [DecidableEq ι] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (T : ∀ i, RKBSTriple X (Ψ i)) (i : ι) (ν : Ψ i) :
    directSumApplyCLM p T (lp.single p i ν) = lp.single p i ((T i).applyCLM ν) := by
  ext j; rcases eq_or_ne j i with rfl | hji <;> simp [Pi.single_eq_of_ne, *]

/-- Pointwise norm contraction
$\lVert \widetilde{(A_i)_{i \in I}}(\mu) \rVert \le \lVert \mu \rVert$ (`1 ≤ p ≤ ∞`). -/
theorem norm_directSumApplyCLM_apply_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (T : ∀ i, RKBSTriple X (Ψ i)) (μ : lp Ψ p) :
    ‖directSumApplyCLM p T μ‖ ≤ ‖μ‖ := by
  change ‖lp.congrLinearIsometryEquiv ℝ p (fun i ↦ (T i).quotientEquiv)
    (lp.quotientMapCLM p (fun i ↦ LinearMap.ker (T i).rkbsMap) μ)‖ ≤ ‖μ‖
  rw [LinearIsometryEquiv.norm_map]
  exact lp.norm_quotientMapCLM_apply_le p (fun i ↦ LinearMap.ker (T i).rkbsMap) μ

/-- Operator-norm bound $\lVert \widetilde{(A_i)_{i \in I}} \rVert \le 1$ (`1 ≤ p ≤ ∞`). -/
theorem norm_directSumApplyCLM_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : ∀ i, RKBSTriple X (Ψ i)) :
    ‖directSumApplyCLM p T‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun μ ↦ by
    simpa only [one_mul] using norm_directSumApplyCLM_apply_le p T μ

/-- **Surjectivity of $\widetilde{(A_i)_{i \in I}}$** (`1 ≤ p ≤ ∞`) onto
`lp (fun i ↦ (T i).toRKBS) p`. -/
theorem surjective_directSumApplyCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : ∀ i, RKBSTriple X (Ψ i)) :
    Function.Surjective (directSumApplyCLM p T) :=
  (lp.congrLinearIsometryEquiv ℝ p (fun i ↦ (T i).quotientEquiv)).surjective.comp
    (lp.surjective_quotientMapCLM p (fun i ↦ LinearMap.ker (T i).rkbsMap))

/-- Coordinatewise characterization of the fiber $\widetilde{(A_i)_{i \in I}}^{-1}(g)$:
`μ ∈ directSumApplyCLM p T ⁻¹' {g}` iff `∀ i, (T i).rkbsMap (μ i) = g i`. -/
theorem mem_preimage_directSumApplyCLM_iff (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (T : ∀ i, RKBSTriple X (Ψ i)) (g : lp (fun i ↦ (T i).toRKBS) p) (μ : lp Ψ p) :
    μ ∈ directSumApplyCLM p T ⁻¹' {g} ↔ ∀ i : ι, (T i).rkbsMap (μ i) = (g i : X → ℝ) := by
  rw [Set.mem_preimage, Set.mem_singleton_iff, lp.ext_iff, funext_iff]
  exact forall_congr' fun i ↦ by rw [← RKBS.coe_inj, coe_directSumApplyCLM_apply]

private theorem preimage_directSumApplyCLM_eq_quotientMapCLM (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (T : ∀ i, RKBSTriple X (Ψ i)) (g : lp (fun i ↦ (T i).toRKBS) p) :
    directSumApplyCLM p T ⁻¹' {g} =
      lp.quotientMapCLM p (fun i ↦ LinearMap.ker (T i).rkbsMap) ⁻¹'
        {(lp.congrLinearIsometryEquiv ℝ p (fun i ↦ (T i).quotientEquiv)).symm g} := by
  let e := lp.congrLinearIsometryEquiv ℝ p (fun i ↦ (T i).quotientEquiv)
  ext μ; simp only [Set.mem_preimage, Set.mem_singleton_iff]
  change e (lp.quotientMapCLM p (fun i ↦ LinearMap.ker (T i).rkbsMap) μ) = g ↔
    lp.quotientMapCLM p (fun i ↦ LinearMap.ker (T i).rkbsMap) μ = e.symm g
  exact ⟨fun h ↦ by rw [← h, e.symm_apply_apply], fun h ↦ by rw [h, e.apply_symm_apply]⟩

/-- **Exact fiber-infimum norm identity for $\widetilde{(A_i)_{i \in I}}$** (`1 ≤ p ≤ ∞`). -/
theorem sInf_norm_preimage_directSumApplyCLM (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (T : ∀ i, RKBSTriple X (Ψ i)) (g : lp (fun i ↦ (T i).toRKBS) p) :
    sInf (norm '' (directSumApplyCLM p T ⁻¹' {g})) = ‖g‖ := by
  rw [preimage_directSumApplyCLM_eq_quotientMapCLM,
    lp.sInf_norm_preimage_quotientMapCLM, LinearIsometryEquiv.norm_map]

/-- **`p`-th power norm of `g : lp (fun i ↦ (T i).toRKBS) p` as a sum of coordinate fiber infima**
(`1 ≤ p < ∞`). -/
theorem norm_rpow_lp_toRKBS_eq_tsum_sInf (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (T : ∀ i, RKBSTriple X (Ψ i)) (g : lp (fun i ↦ (T i).toRKBS) p) :
    ‖g‖ ^ p.toReal =
      ∑' i, sInf ((fun ν : Ψ i ↦ ‖ν‖ ^ p.toReal) '' ((T i).rkbsMap ⁻¹' {(g i : X → ℝ)})) := by
  have hp₀ : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  rw [lp.norm_rpow_eq_tsum hp₀]
  exact tsum_congr fun i ↦ (T i).norm_rpow_eq_sInf hp₀ (g i)

/-- **Exact `p`-th power fiber-infimum norm identity (`= ‖g‖^p` form, `1 ≤ p < ∞`)**. -/
theorem sInf_norm_rpow_preimage_directSumApplyCLM_eq_norm_rpow (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (T : ∀ i, RKBSTriple X (Ψ i)) (g : lp (fun i ↦ (T i).toRKBS) p) :
    sInf ((fun μ : lp Ψ p ↦ ‖μ‖ ^ p.toReal) '' (directSumApplyCLM p T ⁻¹' {g})) =
      ‖g‖ ^ p.toReal := by
  rw [preimage_directSumApplyCLM_eq_quotientMapCLM,
    lp.sInf_norm_rpow_preimage_quotientMapCLM _ _ hp, LinearIsometryEquiv.norm_map]

/-- **Comparable `p`-th power fiber-norm identity for $\widetilde{(A_i)_{i \in I}}$** (`1 ≤ p < ∞`):
$\inf \{ \lVert \mu \rVert_{\bigoplus^p \Psi_i}^p : \mu \in \widetilde{(A_i)_{i \in I}}^{-1}(g) \}
= \sum_{i \in I} \inf \{ \lVert \nu \rVert_{\Psi_i}^p : \nu \in A_i^{-1}(g_i) \}$. -/
theorem sInf_norm_rpow_preimage_directSumApplyCLM (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (T : ∀ i, RKBSTriple X (Ψ i)) (g : lp (fun i ↦ (T i).toRKBS) p) :
    sInf ((fun μ : lp Ψ p ↦ ‖μ‖ ^ p.toReal) '' (directSumApplyCLM p T ⁻¹' {g})) =
      ∑' i, sInf ((fun ν : Ψ i ↦ ‖ν‖ ^ p.toReal) '' ((T i).rkbsMap ⁻¹' {(g i : X → ℝ)})) := by
  rw [sInf_norm_rpow_preimage_directSumApplyCLM_eq_norm_rpow p hp T g,
    norm_rpow_lp_toRKBS_eq_tsum_sInf p hp T g]

/-- Coordinatewise `tsum` form of the `p`-th power fiber-norm infimum (`1 ≤ p < ∞`). -/
theorem sInf_tsum_norm_rpow_preimage_directSumApplyCLM (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (T : ∀ i, RKBSTriple X (Ψ i)) (g : lp (fun i ↦ (T i).toRKBS) p) :
    sInf ((fun μ : lp Ψ p ↦ ∑' i, ‖μ i‖ ^ p.toReal) '' (directSumApplyCLM p T ⁻¹' {g})) =
      ∑' i, sInf ((fun ν : Ψ i ↦ ‖ν‖ ^ p.toReal) '' ((T i).rkbsMap ⁻¹' {(g i : X → ℝ)})) := by
  have hp₀ : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  have hfun : (fun μ : lp Ψ p ↦ ∑' i, ‖μ i‖ ^ p.toReal) = fun μ ↦ ‖μ‖ ^ p.toReal :=
    funext fun μ ↦ (lp.norm_rpow_eq_tsum hp₀ μ).symm
  rw [hfun, sInf_norm_rpow_preimage_directSumApplyCLM p hp T g]

end DirectSumApply

/-! ### 3. Compatibility from a Family of RKBS Triples to the Direct-Sum Feature Space -/

section FactorizationHelper

variable {X : Type u} {E₁ : Type v} {E₂ : Type w}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]

/-- Whenever `T₁.rkbsMap` factors as `T₂.rkbsMap ∘ₗ Φ` through a surjective linear map `Φ` whose
fibers achieve the exact norm infimum `sInf (norm '' (Φ ⁻¹' {y})) = ‖y‖`, `T₁` and `T₂` induce the
exact same `RKBS X`. -/
private theorem toRKBS_eq_of_surjective_factorization {T₁ : RKBSTriple X E₁} {T₂ : RKBSTriple X E₂}
    (Φ : E₁ →ₗ[ℝ] E₂) (hsurj : Function.Surjective Φ)
    (hrkbs : T₁.rkbsMap = T₂.rkbsMap ∘ₗ Φ)
    (hinf : ∀ y : E₂, sInf (norm '' (Φ ⁻¹' {y})) = ‖y‖) :
    T₁.toRKBS = T₂.toRKBS := by
  have hsub : T₁.toRKBS.toSubmodule = T₂.toRKBS.toSubmodule := by
    rw [T₁.toRKBS_toSubmodule, T₂.toRKBS_toSubmodule, hrkbs]
    exact LinearMap.range_comp_of_range_eq_top T₂.rkbsMap (LinearMap.range_eq_top.2 hsurj)
  refine RKBS.ext_of_toSubmodule_eq hsub fun f h₁ h₂ ↦ ?_
  rw [T₁.norm_eq_sInf ⟨f, h₁⟩, T₂.norm_eq_sInf ⟨f, h₂⟩, RKBS.coe_mk, RKBS.coe_mk]
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : E₁, T₁.rkbsMap x₀ = f := LinearMap.mem_range.1 h₁
  have hy₀ : T₂.rkbsMap (Φ x₀) = f := by rw [← LinearMap.comp_apply, ← hrkbs, hx₀]
  have hne₂ : (norm '' (T₂.rkbsMap ⁻¹' {f})).Nonempty := ⟨‖Φ x₀‖, Φ x₀, hy₀, rfl⟩
  have hbdd₂ : BddBelow (norm '' (T₂.rkbsMap ⁻¹' {f})) :=
    ⟨0, by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg y⟩
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨‖x₀‖, x₀, hx₀, rfl⟩ ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff, hrkbs, LinearMap.comp_apply] at hx
    have hbddΦ : BddBelow (norm '' (Φ ⁻¹' {Φ x})) :=
      ⟨0, by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg z⟩
    calc sInf (norm '' (T₂.rkbsMap ⁻¹' {f}))
        ≤ ‖Φ x‖ := csInf_le hbdd₂ ⟨Φ x, hx, rfl⟩
      _ = sInf (norm '' (Φ ⁻¹' {Φ x})) := (hinf (Φ x)).symm
      _ ≤ ‖x‖ := csInf_le hbddΦ ⟨x, rfl, rfl⟩
  · intro r hr
    obtain ⟨_, ⟨y, hy, rfl⟩, hy_lt⟩ := exists_lt_of_csInf_lt hne₂ hr
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hy
    obtain ⟨z₀, hz₀⟩ := hsurj y
    have hneΦ : (norm '' (Φ ⁻¹' {y})).Nonempty := ⟨‖z₀‖, z₀, hz₀, rfl⟩
    rw [← hinf y] at hy_lt
    obtain ⟨_, ⟨x, hx, rfl⟩, hx_lt⟩ := exists_lt_of_csInf_lt hneΦ hy_lt
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
    have hx_mem : x ∈ T₁.rkbsMap ⁻¹' {f} := by
      rw [Set.mem_preimage, Set.mem_singleton_iff, hrkbs, LinearMap.comp_apply, hx, hy]
    exact ⟨‖x‖, ⟨x, hx_mem, rfl⟩, hx_lt⟩

end FactorizationHelper

section CompatibilityFromFamily

variable {X : Type u} {ι : Type v} {Ψ : ι → Type w}
  [∀ i, NormedAddCommGroup (Ψ i)] [∀ i, NormedSpace ℝ (Ψ i)] [∀ i, CompleteSpace (Ψ i)]

/-- Congruence of `sumRKBS` under pointwise equality of the summand RKBS family. -/
theorem sumRKBS_congr {B₁ B₂ : ι → RKBS X} (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞)
    (hev₁ : ∀ x : X, Memℓp (fun i ↦ (B₁ i).evalCLM x) q)
    (hev₂ : ∀ x : X, Memℓp (fun i ↦ (B₂ i).evalCLM x) q) (hB : ∀ i, B₁ i = B₂ i) :
    sumRKBS B₁ p q hp hev₁ = sumRKBS B₂ p q hp hev₂ := by
  have hfun : B₁ = B₂ := funext hB; subst hfun; rfl

/-- Congruence of `sumRKBSOne` under pointwise equality of the summand RKBS family. -/
theorem sumRKBSOne_congr {B₁ B₂ : ι → RKBS X}
    (hev₁ : ∀ x : X, Memℓp (fun i ↦ (B₁ i).evalCLM x) ∞)
    (hev₂ : ∀ x : X, Memℓp (fun i ↦ (B₂ i).evalCLM x) ∞) (hB : ∀ i, B₁ i = B₂ i) :
    sumRKBSOne B₁ hev₁ = sumRKBSOne B₂ hev₂ :=
  sumRKBS_congr 1 ∞ ENNReal.one_ne_top hev₁ hev₂ hB

/-- **Direct-sum feature-space RKBS triple**
$\mathcal{B} = (\bigoplus_{i \in I}^p \Psi_i, \psi, A)$ associated to a family
`T : ∀ i, RKBSTriple X (Ψ i)` with `ℓ^q`-summable evaluation functionals (`1 ≤ p < ∞`), defined by
$\psi(x) := \mathbf{s}(x) \circ \widetilde{(A_i)_{i \in I}}$. -/
def directSumTripleOfFamily (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞)
    (T : ∀ i, RKBSTriple X (Ψ i)) (hev : ∀ x : X, Memℓp (fun i ↦ (T i).toRKBS.evalCLM x) q) :
    RKBSTriple X (lp Ψ p) :=
  RKBSTriple.ofFeatureMap fun x ↦
    (sumFeatureMap (fun i ↦ (T i).toRKBS) p q hp hev x).comp (directSumApplyCLM p T)

@[simp, grind =]
theorem directSumTripleOfFamily_featureMap (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞)
    (T : ∀ i, RKBSTriple X (Ψ i)) (hev : ∀ x : X, Memℓp (fun i ↦ (T i).toRKBS.evalCLM x) q)
    (x : X) :
    (directSumTripleOfFamily p q hp T hev).featureMap x =
      (sumFeatureMap (fun i ↦ (T i).toRKBS) p q hp hev x).comp (directSumApplyCLM p T) := by rfl

@[grind =]
theorem directSumTripleOfFamily_featureMap_apply (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞)
    (T : ∀ i, RKBSTriple X (Ψ i)) (hev : ∀ x : X, Memℓp (fun i ↦ (T i).toRKBS.evalCLM x) q)
    (x : X) (μ : lp Ψ p) :
    (directSumTripleOfFamily p q hp T hev).featureMap x μ = ∑' i, (T i).featureMap x (μ i) := by
  rw [directSumTripleOfFamily_featureMap, ContinuousLinearMap.comp_apply, sumFeatureMap_apply]
  exact tsum_congr fun i ↦ directSumApplyCLM_apply_eval p T μ i x

@[grind =]
theorem directSumTripleOfFamily_rkbsMap_apply (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞)
    (T : ∀ i, RKBSTriple X (Ψ i)) (hev : ∀ x : X, Memℓp (fun i ↦ (T i).toRKBS.evalCLM x) q)
    (μ : lp Ψ p) (x : X) :
    (directSumTripleOfFamily p q hp T hev).rkbsMap μ x = ∑' i, (T i).featureMap x (μ i) :=
  directSumTripleOfFamily_featureMap_apply p q hp T hev x μ

/-- Factorization $A = \mathcal{S} \circ \widetilde{(A_i)_{i \in I}}$ through
`directSumApplyCLM`. -/
theorem directSumTripleOfFamily_rkbsMap_eq_comp (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞)
    (T : ∀ i, RKBSTriple X (Ψ i)) (hev : ∀ x : X, Memℓp (fun i ↦ (T i).toRKBS.evalCLM x) q) :
    (directSumTripleOfFamily p q hp T hev).rkbsMap =
      (sumRKBSTriple (fun i ↦ (T i).toRKBS) p q hp hev).rkbsMap ∘ₗ
        (directSumApplyCLM p T).toLinearMap := by ext μ x; rfl

/-- **Commutative diagram for compatibility (from a family of RKBS triples)**:
$A = \mathcal{S} \circ \widetilde{(\hat{A}_i)_{i \in I}} \circ \widetilde{(\pi_i)_{i \in I}}$ on
$\bigoplus_{i \in I}^p \Psi_i$. -/
theorem directSumTripleOfFamily_rkbsMap_eq (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞)
    (T : ∀ i, RKBSTriple X (Ψ i)) (hev : ∀ x : X, Memℓp (fun i ↦ (T i).toRKBS.evalCLM x) q) :
    (directSumTripleOfFamily p q hp T hev).rkbsMap =
      (sumRKBSTriple (fun i ↦ (T i).toRKBS) p q hp hev).rkbsMap ∘ₗ
        (lp.congrLinearIsometryEquiv ℝ p
          (fun i ↦ (T i).quotientEquiv)).toLinearEquiv.toLinearMap ∘ₗ
          (lp.quotientMapCLM p (fun i ↦ LinearMap.ker (T i).rkbsMap)).toLinearMap := by
  ext μ x; rfl

/-- **Compatibility from feature-space triples to `sumRKBS` (exact equality)**. -/
@[simp, grind =]
theorem directSumTripleOfFamily_toRKBS (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞)
    (T : ∀ i, RKBSTriple X (Ψ i)) (hev : ∀ x : X, Memℓp (fun i ↦ (T i).toRKBS.evalCLM x) q) :
    (directSumTripleOfFamily p q hp T hev).toRKBS =
      sumRKBS (fun i ↦ (T i).toRKBS) p q hp hev :=
  toRKBS_eq_of_surjective_factorization (directSumApplyCLM p T).toLinearMap
    (surjective_directSumApplyCLM p T) (directSumTripleOfFamily_rkbsMap_eq_comp p q hp T hev)
    (sInf_norm_preimage_directSumApplyCLM p T)

/-- **Compatibility from feature-space triples to `sumRKBS` (`RKBS.Identical` form)**. -/
theorem directSumTripleOfFamily_toRKBS_identical (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞)
    (T : ∀ i, RKBSTriple X (Ψ i)) (hev : ∀ x : X, Memℓp (fun i ↦ (T i).toRKBS.evalCLM x) q) :
    (directSumTripleOfFamily p q hp T hev).toRKBS.Identical
      (sumRKBS (fun i ↦ (T i).toRKBS) p q hp hev) :=
  RKBS.identical_iff_eq.2 (directSumTripleOfFamily_toRKBS p q hp T hev)

/-- **Existential compatibility from a family of RKBS triples to a direct sum of feature spaces**.
-/
theorem exists_directSumRKBSTriple_identical_sumRKBS (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞)
    (T : ∀ i, RKBSTriple X (Ψ i)) (hev : ∀ x : X, Memℓp (fun i ↦ (T i).toRKBS.evalCLM x) q) :
    ∃ T_sum : RKBSTriple X (lp Ψ p),
      T_sum.toRKBS.Identical (sumRKBS (fun i ↦ (T i).toRKBS) p q hp hev) :=
  ⟨directSumTripleOfFamily p q hp T hev, directSumTripleOfFamily_toRKBS_identical p q hp T hev⟩

end CompatibilityFromFamily

/-! ### 4. Compatibility from a Direct-Sum RKBS Triple to Coordinate RKBS Triples -/

namespace RKBSTriple

section CoordTriple

variable {X : Type u} {ι : Type v} {Ψ : ι → Type w}
  [∀ i, NormedAddCommGroup (Ψ i)] [∀ i, NormedSpace ℝ (Ψ i)] [∀ i, CompleteSpace (Ψ i)]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **`i`-th coordinate RKBS triple** $\mathcal{B}_i = (\Psi_i, \psi_i, A_i)$ extracted from
`T : RKBSTriple X (lp Ψ p)` along $\Psi_i \hookrightarrow \bigoplus_{j \in I}^p \Psi_j$. -/
def coordTriple (T : RKBSTriple X (lp Ψ p)) (i : ι) : RKBSTriple X (Ψ i) :=
  let _ : DecidableEq ι := Classical.decEq ι
  RKBSTriple.ofFeatureMap fun x ↦ (T.featureMap x).comp (lp.singleContinuousLinearMap ℝ Ψ p i)

/-- Under `[DecidableEq ι]`, `(T.coordTriple i).featureMap x` composes `T.featureMap x` with
`lp.singleContinuousLinearMap ℝ Ψ p i`. -/
theorem coordTriple_featureMap_eq [DecidableEq ι] (T : RKBSTriple X (lp Ψ p)) (i : ι) (x : X) :
    (T.coordTriple i).featureMap x =
      (T.featureMap x).comp (lp.singleContinuousLinearMap ℝ Ψ p i) := by
  have hdec : Classical.decEq ι = ‹DecidableEq ι› := Subsingleton.elim _ _
  unfold coordTriple; rw [hdec]; rfl

@[simp, grind =]
theorem coordTriple_featureMap_apply [DecidableEq ι] (T : RKBSTriple X (lp Ψ p))
    (x : X) (i : ι) (ν : Ψ i) :
    (T.coordTriple i).featureMap x ν = T.featureMap x (lp.single p i ν) := by
  rw [T.coordTriple_featureMap_eq i x, ContinuousLinearMap.comp_apply,
    lp.singleContinuousLinearMap_apply]

@[simp, grind =]
theorem coordTriple_rkbsMap_eq [DecidableEq ι] (T : RKBSTriple X (lp Ψ p)) (i : ι) (ν : Ψ i) :
    (T.coordTriple i).rkbsMap ν = T.rkbsMap (lp.single p i ν) := by
  ext x; rw [(T.coordTriple i).rkbsMap_apply, T.coordTriple_featureMap_apply, T.rkbsMap_apply]

theorem coordTriple_rkbsMap_apply [DecidableEq ι] (T : RKBSTriple X (lp Ψ p))
    (i : ι) (ν : Ψ i) (x : X) :
    (T.coordTriple i).rkbsMap ν x = T.rkbsMap (lp.single p i ν) x :=
  congrFun (T.coordTriple_rkbsMap_eq i ν) x

/-- Operator-norm bound `‖(T.coordTriple i).featureMap x‖ ≤ ‖T.featureMap x‖`. -/
theorem norm_coordTriple_featureMap_le (T : RKBSTriple X (lp Ψ p)) (i : ι) (x : X) :
    ‖(T.coordTriple i).featureMap x‖ ≤ ‖T.featureMap x‖ := by
  classical
  rw [T.coordTriple_featureMap_eq i x]; exact lp.norm_comp_singleCLM_le (T.featureMap x) i

/-- Duality projection formula $\psi_i(x) = p_i(\Phi_0^{-1}(\psi(x)))$ via `lp.dualSpaceEquiv`. -/
theorem coordTriple_featureMap_eq_dualSpaceEquiv_symm (T : RKBSTriple X (lp Ψ p))
    (q : ℝ≥0∞) [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) (x : X) (i : ι) :
    (T.coordTriple i).featureMap x =
      let _ : q.HolderConjugate p := ENNReal.HolderConjugate.symm (p := p) (q := q)
      (lp.dualSpaceEquiv ℝ Ψ q p hp).symm (T.featureMap x) i := by
  classical
  let _ : q.HolderConjugate p := ENNReal.HolderConjugate.symm (p := p) (q := q)
  rw [lp.dualSpaceEquiv_symm_apply, T.coordTriple_featureMap_eq]

/-- **`ℓ^q`-summability of coordinate feature maps** (`1 ≤ p < ∞`). -/
theorem memℓp_coordTriple_featureMap (T : RKBSTriple X (lp Ψ p))
    (q : ℝ≥0∞) [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) (x : X) :
    Memℓp (fun i ↦ (T.coordTriple i).featureMap x) q := by
  let _ : q.HolderConjugate p := ENNReal.HolderConjugate.symm (p := p) (q := q)
  have hfun : (fun i ↦ (T.coordTriple i).featureMap x) =
      fun i ↦ (lp.dualSpaceEquiv ℝ Ψ q p hp).symm (T.featureMap x) i :=
    funext (T.coordTriple_featureMap_eq_dualSpaceEquiv_symm q hp x)
  rw [hfun]; exact lp.memℓp ((lp.dualSpaceEquiv ℝ Ψ q p hp).symm (T.featureMap x))

/-- **`ℓ^q`-summability of coordinate evaluation functionals** (`1 ≤ p < ∞`). -/
theorem memℓp_coordTriple_evalCLM (T : RKBSTriple X (lp Ψ p))
    (q : ℝ≥0∞) [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) (x : X) :
    Memℓp (fun i ↦ (T.coordTriple i).toRKBS.evalCLM x) q :=
  memℓp_evalCLM_of_memℓp_featureMap T.coordTriple (T.memℓp_coordTriple_featureMap q hp) x

/-- Pointwise series expansion $(A\mu)(x) = \sum_{i \in I} \langle \psi_i(x), \mu_i \rangle$. -/
theorem rkbsMap_apply_eq_tsum_coordTriple (T : RKBSTriple X (lp Ψ p))
    (hp : p ≠ ∞) (μ : lp Ψ p) (x : X) :
    T.rkbsMap μ x = ∑' i, (T.coordTriple i).featureMap x (μ i) := by
  classical
  have hsum := lp.hasSum_apply_single hp (T.featureMap x) μ
  rw [T.rkbsMap_apply, ← hsum.tsum_eq]
  exact tsum_congr fun i ↦ (T.coordTriple_featureMap_apply x i (μ i)).symm

/-- Factorization $A = \mathcal{S} \circ \widetilde{(A_i)_{i \in I}}$ through
`directSumApplyCLM p T.coordTriple`. -/
theorem coordTriple_rkbsMap_eq_comp (T : RKBSTriple X (lp Ψ p))
    (q : ℝ≥0∞) [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) :
    T.rkbsMap =
      (sumRKBSTriple (fun i ↦ (T.coordTriple i).toRKBS) p q hp
        (T.memℓp_coordTriple_evalCLM q hp)).rkbsMap ∘ₗ
        (directSumApplyCLM p T.coordTriple).toLinearMap := by
  ext μ x
  rw [T.rkbsMap_apply_eq_tsum_coordTriple hp μ x, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, sumRKBSTriple_rkbsMap_apply]
  exact tsum_congr fun i ↦ (directSumApplyCLM_apply_eval p T.coordTriple μ i x).symm

/-- **Commutative diagram for compatibility (from a direct-sum RKBS triple)**:
$A = \mathcal{S} \circ \widetilde{(\hat{A}_i)_{i \in I}} \circ \widetilde{(\pi_i)_{i \in I}}$ for
the extracted coordinate triples `T.coordTriple`. -/
theorem coordTriple_diagram_commutes (T : RKBSTriple X (lp Ψ p))
    (q : ℝ≥0∞) [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) :
    T.rkbsMap =
      (sumRKBSTriple (fun i ↦ (T.coordTriple i).toRKBS) p q hp
        (T.memℓp_coordTriple_evalCLM q hp)).rkbsMap ∘ₗ
        (lp.congrLinearIsometryEquiv ℝ p
          (fun i ↦ (T.coordTriple i).quotientEquiv)).toLinearEquiv.toLinearMap ∘ₗ
          (lp.quotientMapCLM p
            (fun i ↦ LinearMap.ker (T.coordTriple i).rkbsMap)).toLinearMap :=
  T.coordTriple_rkbsMap_eq_comp q hp

/-- **Round-trip identity on direct-sum RKBS triples**. -/
@[simp, grind =]
theorem directSumTripleOfFamily_coordTriple (T : RKBSTriple X (lp Ψ p))
    (q : ℝ≥0∞) [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) :
    directSumTripleOfFamily p q hp T.coordTriple (T.memℓp_coordTriple_evalCLM q hp) = T := by
  ext x μ
  rw [directSumTripleOfFamily_featureMap_apply, ← T.rkbsMap_apply_eq_tsum_coordTriple hp μ x,
    T.rkbsMap_apply]

/-- **Compatibility from a direct-sum RKBS triple to `sumRKBS` (exact equality)**. -/
theorem toRKBS_eq_sumRKBS_coordTriple (T : RKBSTriple X (lp Ψ p))
    (q : ℝ≥0∞) [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) :
    T.toRKBS =
      sumRKBS (fun i ↦ (T.coordTriple i).toRKBS) p q hp (T.memℓp_coordTriple_evalCLM q hp) := by
  have hT := congrArg RKBSTriple.toRKBS (T.directSumTripleOfFamily_coordTriple q hp).symm
  exact hT.trans
    (directSumTripleOfFamily_toRKBS p q hp T.coordTriple (T.memℓp_coordTriple_evalCLM q hp))

/-- **Compatibility from a direct-sum RKBS triple to `sumRKBS` (`RKBS.Identical` form)**. -/
theorem toRKBS_identical_sumRKBS_coordTriple (T : RKBSTriple X (lp Ψ p))
    (q : ℝ≥0∞) [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) :
    T.toRKBS.Identical
      (sumRKBS (fun i ↦ (T.coordTriple i).toRKBS) p q hp (T.memℓp_coordTriple_evalCLM q hp)) :=
  RKBS.identical_iff_eq.2 (T.toRKBS_eq_sumRKBS_coordTriple q hp)

/-- **Quotient linear isometric isomorphism**
$(\bigoplus_{i \in I}^p \Psi_i) / \ker A \simeq_{\ell i} \sum_{i \in I}^p \mathcal{B}_i$. -/
def quotientSumRKBSEquiv (T : RKBSTriple X (lp Ψ p))
    (q : ℝ≥0∞) [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) :
    (lp Ψ p ⧸ LinearMap.ker T.rkbsMap) ≃ₗᵢ[ℝ]
      sumRKBS (fun i ↦ (T.coordTriple i).toRKBS) p q hp (T.memℓp_coordTriple_evalCLM q hp) :=
  T.quotientEquiv.trans (T.toRKBS.isoOfEq (T.toRKBS_eq_sumRKBS_coordTriple q hp))

@[simp, grind =]
theorem coe_quotientSumRKBSEquiv_mk (T : RKBSTriple X (lp Ψ p))
    (q : ℝ≥0∞) [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) (μ : lp Ψ p) :
    (T.quotientSumRKBSEquiv q hp (Submodule.Quotient.mk μ) : X → ℝ) = T.rkbsMap μ := by rfl

end CoordTriple

section CoordTripleOneAndRoundTrip

variable {X : Type u} {ι : Type v} {Ψ : ι → Type w}
  [∀ i, NormedAddCommGroup (Ψ i)] [∀ i, NormedSpace ℝ (Ψ i)] [∀ i, CompleteSpace (Ψ i)]

/-- **Round-trip identity on families of RKBS triples**. -/
@[simp, grind =]
theorem coordTriple_directSumTripleOfFamily (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞)
    (T : ∀ i, RKBSTriple X (Ψ i)) (hev : ∀ x : X, Memℓp (fun i ↦ (T i).toRKBS.evalCLM x) q)
    (i : ι) :
    (directSumTripleOfFamily p q hp T hev).coordTriple i = T i := by
  classical
  ext x ν
  rw [coordTriple_featureMap_apply, directSumTripleOfFamily_featureMap,
    ContinuousLinearMap.comp_apply, directSumApplyCLM_single, ← sumRKBSTriple_featureMap,
    ← RKBSTriple.rkbsMap_apply, sumRKBSTriple_rkbsMap_single, RKBSTriple.coe_applyCLM,
    RKBSTriple.rkbsMap_apply]

/-- `ℓ^1`-direct-sum specialization: `T.toRKBS = sumRKBSOne (fun i ↦ (T.coordTriple i).toRKBS) _`.
-/
theorem toRKBS_eq_sumRKBSOne_coordTriple (T : RKBSTriple X (lp Ψ 1)) :
    T.toRKBS =
      sumRKBSOne (fun i ↦ (T.coordTriple i).toRKBS)
        (T.memℓp_coordTriple_evalCLM ∞ ENNReal.one_ne_top) :=
  T.toRKBS_eq_sumRKBS_coordTriple ∞ ENNReal.one_ne_top

/-- `ℓ^1`-direct-sum specialization of the quotient isometric isomorphism
$(\bigoplus_{i \in I}^1 \Psi_i) / \ker A \simeq_{\ell i} \sum_{i \in I} \mathcal{B}_i$. -/
def quotientSumRKBSOneEquiv (T : RKBSTriple X (lp Ψ 1)) :
    (lp Ψ 1 ⧸ LinearMap.ker T.rkbsMap) ≃ₗᵢ[ℝ]
      sumRKBSOne (fun i ↦ (T.coordTriple i).toRKBS)
        (T.memℓp_coordTriple_evalCLM ∞ ENNReal.one_ne_top) :=
  T.quotientSumRKBSEquiv ∞ ENNReal.one_ne_top

@[simp, grind =]
theorem coe_quotientSumRKBSOneEquiv_mk (T : RKBSTriple X (lp Ψ 1)) (μ : lp Ψ 1) :
    (T.quotientSumRKBSOneEquiv (Submodule.Quotient.mk μ) : X → ℝ) = T.rkbsMap μ := by rfl

end CoordTripleOneAndRoundTrip

end RKBSTriple

/-- **Existential compatibility from a direct-sum RKBS triple to coordinate RKBS triples**. -/
theorem exists_coordRKBSTriples_identical_sumRKBS {X : Type u} {ι : Type v} {Ψ : ι → Type w}
    [∀ i, NormedAddCommGroup (Ψ i)] [∀ i, NormedSpace ℝ (Ψ i)] [∀ i, CompleteSpace (Ψ i)]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞)
    (T : RKBSTriple X (lp Ψ p)) :
    ∃ (T_coord : ∀ i, RKBSTriple X (Ψ i))
      (hev : ∀ x : X, Memℓp (fun i ↦ (T_coord i).toRKBS.evalCLM x) q),
      T.toRKBS.Identical (sumRKBS (fun i ↦ (T_coord i).toRKBS) p q hp hev) :=
  ⟨T.coordTriple, T.memℓp_coordTriple_evalCLM q hp, T.toRKBS_identical_sumRKBS_coordTriple q hp⟩

/-! ### 5. Isometric Feature-Space Pullback Invariance of RKBS Triples -/

namespace RKBSTriple

section PullbackIso

variable {X : Type u} {Ψ₁ : Type v} {Ψ₂ : Type w} {Ψ₃ : Type w'}
  [NormedAddCommGroup Ψ₁] [NormedSpace ℝ Ψ₁] [CompleteSpace Ψ₁]
  [NormedAddCommGroup Ψ₂] [NormedSpace ℝ Ψ₂] [CompleteSpace Ψ₂]
  [NormedAddCommGroup Ψ₃] [NormedSpace ℝ Ψ₃] [CompleteSpace Ψ₃]

/-- **Pullback of an RKBS triple along a linear isometric isomorphism** `ξ : Ψ₁ ≃ₗᵢ[ℝ] Ψ₂`, with
feature map $\psi_1(x) := \psi_2(x) \circ \xi$ and RKBS map $A_1 := A_2 \circ \xi$. -/
def pullbackIso (T₂ : RKBSTriple X Ψ₂) (ξ : Ψ₁ ≃ₗᵢ[ℝ] Ψ₂) : RKBSTriple X Ψ₁ where
  featureMap x := (T₂.featureMap x).comp ξ.toLinearIsometry.toContinuousLinearMap
  rkbsMap := T₂.rkbsMap ∘ₗ ξ.toLinearEquiv.toLinearMap
  rkbsMap_apply μ x := by exact T₂.rkbsMap_apply (ξ μ) x

@[simp, grind =]
theorem pullbackIso_featureMap (T₂ : RKBSTriple X Ψ₂) (ξ : Ψ₁ ≃ₗᵢ[ℝ] Ψ₂) (x : X) :
    (T₂.pullbackIso ξ).featureMap x =
      (T₂.featureMap x).comp ξ.toLinearIsometry.toContinuousLinearMap := by rfl

@[grind =]
theorem pullbackIso_featureMap_apply (T₂ : RKBSTriple X Ψ₂) (ξ : Ψ₁ ≃ₗᵢ[ℝ] Ψ₂)
    (x : X) (μ : Ψ₁) :
    (T₂.pullbackIso ξ).featureMap x μ = T₂.featureMap x (ξ μ) := by rfl

@[simp, grind =]
theorem pullbackIso_rkbsMap (T₂ : RKBSTriple X Ψ₂) (ξ : Ψ₁ ≃ₗᵢ[ℝ] Ψ₂) :
    (T₂.pullbackIso ξ).rkbsMap = T₂.rkbsMap ∘ₗ ξ.toLinearEquiv.toLinearMap := by rfl

theorem pullbackIso_rkbsMap_apply_eq (T₂ : RKBSTriple X Ψ₂) (ξ : Ψ₁ ≃ₗᵢ[ℝ] Ψ₂) (μ : Ψ₁) :
    (T₂.pullbackIso ξ).rkbsMap μ = T₂.rkbsMap (ξ μ) := by rfl

@[simp]
theorem pullbackIso_refl (T₂ : RKBSTriple X Ψ₂) :
    T₂.pullbackIso (LinearIsometryEquiv.refl ℝ Ψ₂) = T₂ := by ext x μ; rfl

theorem pullbackIso_trans (T₃ : RKBSTriple X Ψ₃) (ξ₁₂ : Ψ₁ ≃ₗᵢ[ℝ] Ψ₂) (ξ₂₃ : Ψ₂ ≃ₗᵢ[ℝ] Ψ₃) :
    T₃.pullbackIso (ξ₁₂.trans ξ₂₃) = (T₃.pullbackIso ξ₂₃).pullbackIso ξ₁₂ := by ext x μ; rfl

theorem mem_ker_pullbackIso_rkbsMap_iff (T₂ : RKBSTriple X Ψ₂) (ξ : Ψ₁ ≃ₗᵢ[ℝ] Ψ₂) (μ : Ψ₁) :
    μ ∈ LinearMap.ker (T₂.pullbackIso ξ).rkbsMap ↔ ξ μ ∈ LinearMap.ker T₂.rkbsMap := by rfl

/-- **Isometric feature-space invariance of the induced RKBS**. -/
@[simp, grind =]
theorem pullbackIso_toRKBS (T₂ : RKBSTriple X Ψ₂) (ξ : Ψ₁ ≃ₗᵢ[ℝ] Ψ₂) :
    (T₂.pullbackIso ξ).toRKBS = T₂.toRKBS := by
  refine toRKBS_eq_of_surjective_factorization ξ.toLinearEquiv.toLinearMap ξ.surjective rfl
    fun ν ↦ ?_
  have hpre : ξ.toLinearEquiv.toLinearMap ⁻¹' {ν} = {ξ.symm ν} := by
    ext μ; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    change ξ μ = ν ↔ μ = ξ.symm ν
    exact ⟨fun h ↦ by rw [← h, ξ.symm_apply_apply], fun h ↦ by rw [h, ξ.apply_symm_apply]⟩
  rw [hpre, Set.image_singleton, csInf_singleton, ξ.symm.norm_map]

/-- **`RKBS.Identical` invariance under `RKBSTriple.pullbackIso`**. -/
theorem pullbackIso_toRKBS_identical (T₂ : RKBSTriple X Ψ₂) (ξ : Ψ₁ ≃ₗᵢ[ℝ] Ψ₂) :
    (T₂.pullbackIso ξ).toRKBS.Identical T₂.toRKBS :=
  RKBS.identical_iff_eq.2 (T₂.pullbackIso_toRKBS ξ)

/-- **Quotient linear isometric isomorphism**
$\Psi_1 / \ker A_1 \simeq_{\ell i} \Psi_2 / \ker A_2$ induced by `ξ : Ψ₁ ≃ₗᵢ[ℝ] Ψ₂`. -/
def pullbackQuotientEquiv (T₂ : RKBSTriple X Ψ₂) (ξ : Ψ₁ ≃ₗᵢ[ℝ] Ψ₂) :
    (Ψ₁ ⧸ LinearMap.ker (T₂.pullbackIso ξ).rkbsMap) ≃ₗᵢ[ℝ] (Ψ₂ ⧸ LinearMap.ker T₂.rkbsMap) :=
  ((T₂.pullbackIso ξ).quotientEquiv.trans
    ((T₂.pullbackIso ξ).toRKBS.isoOfEq (T₂.pullbackIso_toRKBS ξ))).trans T₂.quotientEquiv.symm

@[simp, grind =]
theorem pullbackQuotientEquiv_mk (T₂ : RKBSTriple X Ψ₂) (ξ : Ψ₁ ≃ₗᵢ[ℝ] Ψ₂) (μ : Ψ₁) :
    T₂.pullbackQuotientEquiv ξ (Submodule.Quotient.mk μ) = Submodule.Quotient.mk (ξ μ) := by
  have hcoe : (((T₂.pullbackIso ξ).quotientEquiv.trans
      ((T₂.pullbackIso ξ).toRKBS.isoOfEq (T₂.pullbackIso_toRKBS ξ)))
        (Submodule.Quotient.mk μ)) = T₂.applyCLM (ξ μ) := RKBS.coe_injective _ rfl
  change T₂.quotientEquiv.symm (((T₂.pullbackIso ξ).quotientEquiv.trans
    ((T₂.pullbackIso ξ).toRKBS.isoOfEq (T₂.pullbackIso_toRKBS ξ)))
      (Submodule.Quotient.mk μ)) = Submodule.Quotient.mk (ξ μ)
  rw [hcoe, T₂.quotientEquiv_symm_applyCLM]

@[simp, grind =]
theorem pullbackQuotientEquiv_symm_mk (T₂ : RKBSTriple X Ψ₂) (ξ : Ψ₁ ≃ₗᵢ[ℝ] Ψ₂) (ν : Ψ₂) :
    (T₂.pullbackQuotientEquiv ξ).symm (Submodule.Quotient.mk ν) =
      Submodule.Quotient.mk (ξ.symm ν) := by
  apply (T₂.pullbackQuotientEquiv ξ).injective
  rw [LinearIsometryEquiv.apply_symm_apply, pullbackQuotientEquiv_mk, ξ.apply_symm_apply]

end PullbackIso

end RKBSTriple

/-- **Existential isometric feature-space pullback lemma**. -/
theorem exists_rkbsTriple_of_linearIsometryEquiv {X : Type u} {Ψ₁ : Type v} {Ψ₂ : Type w}
    [NormedAddCommGroup Ψ₁] [NormedSpace ℝ Ψ₁] [CompleteSpace Ψ₁]
    [NormedAddCommGroup Ψ₂] [NormedSpace ℝ Ψ₂] [CompleteSpace Ψ₂]
    (T₂ : RKBSTriple X Ψ₂) (ξ : Ψ₁ ≃ₗᵢ[ℝ] Ψ₂) :
    ∃ T₁ : RKBSTriple X Ψ₁,
      Nonempty ((Ψ₁ ⧸ LinearMap.ker T₁.rkbsMap) ≃ₗᵢ[ℝ] (Ψ₂ ⧸ LinearMap.ker T₂.rkbsMap)) ∧
        T₁.toRKBS.Identical T₂.toRKBS :=
  ⟨T₂.pullbackIso ξ, ⟨T₂.pullbackQuotientEquiv ξ⟩, T₂.pullbackIso_toRKBS_identical ξ⟩

/-! ### 6. Round-Trip Compatibility Benchmark on Infinite Tent-Wavelet RKBS Sums -/

section TentCompatibilityBenchmark

/-- Direct-sum `ℓ^2(ℕ)` feature-space RKBS triple realizing `tentSumRKBS` on `ℝ`. -/
def tentDirectSumTriple : RKBSTriple ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  directSumTripleOfFamily 2 2 ENNReal.ofNat_ne_top tentRKBSTriple
    (memℓp_evalCLM_of_memℓp_featureMap tentRKBSTriple memℓp_tentRKBSTriple_featureMap)

/-- The direct-sum triple `tentDirectSumTriple` induces `tentSumRKBS` identically. -/
@[simp]
theorem tentDirectSumTriple_toRKBS : tentDirectSumTriple.toRKBS = tentSumRKBS :=
  directSumTripleOfFamily_toRKBS 2 2 ENNReal.ofNat_ne_top tentRKBSTriple
    (memℓp_evalCLM_of_memℓp_featureMap tentRKBSTriple memℓp_tentRKBSTriple_featureMap)

/-- Pointwise wavelet expansion `(tentDirectSumTriple.rkbsMap c) x = ∑' n, c n * tentMode n x`. -/
theorem tentDirectSumTriple_rkbsMap_apply (c : lp (fun _ : ℕ ↦ ℝ) 2) (x : ℝ) :
    tentDirectSumTriple.rkbsMap c x = ∑' n : ℕ, c n * tentMode n x := by
  rw [tentDirectSumTriple, directSumTripleOfFamily_rkbsMap_apply]
  refine tsum_congr fun n ↦ ?_
  change (tentMode n x • ContinuousLinearMap.id ℝ ℝ) (c n) = c n * tentMode n x; simp [mul_comm]

/-- Round-trip coordinate recovery `tentDirectSumTriple.coordTriple n = tentRKBSTriple n`. -/
@[simp]
theorem tentDirectSumTriple_coordTriple (n : ℕ) :
    tentDirectSumTriple.coordTriple n = tentRKBSTriple n :=
  RKBSTriple.coordTriple_directSumTripleOfFamily 2 2 ENNReal.ofNat_ne_top tentRKBSTriple
    (memℓp_evalCLM_of_memℓp_featureMap tentRKBSTriple memℓp_tentRKBSTriple_featureMap) n

/-- Round-trip compatibility identity re-summing `tentDirectSumTriple.coordTriple` to
`tentSumRKBS`. -/
theorem tentSumRKBS_eq_sumRKBS_coordTriple :
    tentSumRKBS =
      sumRKBS (fun n : ℕ ↦ (tentDirectSumTriple.coordTriple n).toRKBS) 2 2 ENNReal.ofNat_ne_top
        (tentDirectSumTriple.memℓp_coordTriple_evalCLM 2 ENNReal.ofNat_ne_top) := by
  rw [← tentDirectSumTriple_toRKBS]
  exact tentDirectSumTriple.toRKBS_eq_sumRKBS_coordTriple 2 ENNReal.ofNat_ne_top

/-- Each 1-dimensional tent triple `tentRKBSTriple n` has trivial kernel (`ker = ⊥`). -/
theorem ker_tentRKBSTriple_rkbsMap (n : ℕ) : LinearMap.ker (tentRKBSTriple n).rkbsMap = ⊥ := by
  ext c; rw [Submodule.mem_bot, LinearMap.mem_ker]
  refine ⟨fun hc ↦ ?_, fun hc ↦ by rw [hc, map_zero]⟩
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 (tentMode_mem_tentSumRKBS_and_ne_zero n).2
  have hx : (tentRKBSTriple n).rkbsMap c x₀ = 0 := congrFun hc x₀
  change (tentMode n x₀ • ContinuousLinearMap.id ℝ ℝ) c = 0 at hx
  rw [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at hx
  exact (mul_eq_zero.1 hx).resolve_left hx₀

/-- The direct-sum RKBS map `tentDirectSumTriple.rkbsMap` on `ℓ^2(ℕ)` is injective (`ker = ⊥`). -/
theorem ker_tentDirectSumTriple_rkbsMap : LinearMap.ker tentDirectSumTriple.rkbsMap = ⊥ := by
  ext c; rw [Submodule.mem_bot, LinearMap.mem_ker]
  refine ⟨fun hc ↦ ?_, fun hc ↦ by rw [hc, map_zero]⟩
  have hS : directSumApplyCLM 2 tentRKBSTriple c ∈
      LinearMap.ker (sumRKBSTripleOfTriples tentRKBSTriple 2 2 ENNReal.ofNat_ne_top
        memℓp_tentRKBSTriple_featureMap).rkbsMap := LinearMap.mem_ker.2 hc
  rw [ker_sumRKBSTriple_tentRKBS_eq_bot, Submodule.mem_bot] at hS
  ext n
  have hn : (tentRKBSTriple n).rkbsMap (c n) = 0 := by
    rw [← coe_directSumApplyCLM_apply 2 tentRKBSTriple c n, hS, lp.coeFn_zero, Pi.zero_apply,
      RKBS.coe_zero]
  exact (Submodule.mem_bot ℝ).1 (ker_tentRKBSTriple_rkbsMap n ▸ LinearMap.mem_ker.2 hn)

/-- Concrete linear isometric isomorphism `lp (fun _ : ℕ ↦ ℝ) 2 ≃ₗᵢ[ℝ] tentSumRKBS` obtained from
`tentDirectSumTriple.quotientEquiv`, `ker_tentDirectSumTriple_rkbsMap`, and compatibility. -/
def tentDirectSumIso : lp (fun _ : ℕ ↦ ℝ) 2 ≃ₗᵢ[ℝ] tentSumRKBS :=
  let eBot : lp (fun _ : ℕ ↦ ℝ) 2 ≃ₗᵢ[ℝ]
      (lp (fun _ : ℕ ↦ ℝ) 2 ⧸ LinearMap.ker tentDirectSumTriple.rkbsMap) :=
    { LinearEquiv.ofBijective (LinearMap.ker tentDirectSumTriple.rkbsMap).mkQ (by
        exact ⟨LinearMap.ker_eq_bot.1 (by rw [Submodule.ker_mkQ, ker_tentDirectSumTriple_rkbsMap]),
          Submodule.Quotient.mk_surjective _⟩) with
      norm_map' := by
        intro x
        change ‖(Submodule.Quotient.mk x :
          lp (fun _ : ℕ ↦ ℝ) 2 ⧸ LinearMap.ker tentDirectSumTriple.rkbsMap)‖ = ‖x‖
        refine le_antisymm (Submodule.Quotient.norm_mk_le _ x)
          (QuotientAddGroup.le_norm_iff.2 fun z hz ↦ ?_)
        have hsub := (Submodule.Quotient.eq (LinearMap.ker tentDirectSumTriple.rkbsMap)).1 hz
        rw [ker_tentDirectSumTriple_rkbsMap, Submodule.mem_bot, sub_eq_zero] at hsub
        rw [hsub] }
  (eBot.trans tentDirectSumTriple.quotientEquiv).trans
    (tentDirectSumTriple.toRKBS.isoOfEq tentDirectSumTriple_toRKBS)

@[simp]
theorem coe_tentDirectSumIso (c : lp (fun _ : ℕ ↦ ℝ) 2) :
    (tentDirectSumIso c : ℝ → ℝ) = tentDirectSumTriple.rkbsMap c := by rfl

/-- Pulling back `tentSumRKBS.canonicalTriple` along `tentDirectSumIso` recovers
`tentDirectSumTriple` on `ℓ^2(ℕ)` and preserves `tentSumRKBS` identically. -/
theorem pullbackIso_tentDirectSumIso :
    tentSumRKBS.canonicalTriple.pullbackIso tentDirectSumIso = tentDirectSumTriple ∧
      (tentSumRKBS.canonicalTriple.pullbackIso tentDirectSumIso).toRKBS = tentSumRKBS ∧
      Nonempty
        ((lp (fun _ : ℕ ↦ ℝ) 2 ⧸
            LinearMap.ker (tentSumRKBS.canonicalTriple.pullbackIso tentDirectSumIso).rkbsMap)
          ≃ₗᵢ[ℝ] (tentSumRKBS ⧸ LinearMap.ker tentSumRKBS.canonicalTriple.rkbsMap)) := by
  refine ⟨?_, (tentSumRKBS.canonicalTriple.pullbackIso_toRKBS tentDirectSumIso).trans
    tentSumRKBS.canonicalTriple_toRKBS,
    ⟨tentSumRKBS.canonicalTriple.pullbackQuotientEquiv tentDirectSumIso⟩⟩
  ext x c
  change tentSumRKBS.evalCLM x (tentDirectSumIso c) = tentDirectSumTriple.featureMap x c
  rw [RKBS.evalCLM_apply, coe_tentDirectSumIso, tentDirectSumTriple.rkbsMap_apply]

end TentCompatibilityBenchmark

end Papers.arxiv_2409_18132

end
