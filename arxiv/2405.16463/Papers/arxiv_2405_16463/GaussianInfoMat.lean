module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dor Tsur, Haim Permuter, "InfoMat: A Tool
   for the Analysis and Visualization Sequential Information Transfer", arXiv:2405.16463 (v1),
   https://arxiv.org/abs/2405.16463. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16463.Defs
public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import Mathlib.Probability.StrongLaw
public import TauCeti.Probability.Distributions.Gaussian.Affine

import PaperLib.InformationTheory.Entropy.CompactGroup
import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInfo
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Probability.Distributions.Gaussian.Independence

/-!
# Gaussian Approximation and Sample Covariance Estimator of the InfoMat

Formalization of Section 3.1 (`\label{sec:gaussian_approx}`, Lemma 1 `\label{lemma:gaussian_form}`,
equations (9)–(10), and Algorithm 1 `\label{alg:infomat_est}`) and Appendix A.4 (`ISIT.tex:742-755`)
of Tsur and Permuter (`arXiv:2405.16463v1`):

1. **Entropy decompositions of InfoMat entries (Lemma 1 Part 1, Eq. (9))**:
   * `condMutualInfoRVReal_infoMat_eq_shannonEntropy`: discrete four-entropy decomposition
     $I(X_i; Y_j \mid X^{i-1}, Y^{j-1}) = H(X^i, Y^{j-1}) + H(X^{i-1}, Y^j) -
     H(X^{i-1}, Y^{j-1}) - H(X^i, Y^j)$ on finite alphabets via `condMutualInfoRVReal_eq_joint`
     and measurable prefix-snoc equivalences.
   * `gaussianCondMutualInfo_eq_diffEntropy_comb` and `gaussianInfoMatEntry_eq_diffEntropy_comb`:
     continuous differential entropy four-term decomposition for jointly Gaussian blocks.
2. **Closed-form Gaussian InfoMat (Lemma 1 Part 2, Eq. (10))**:
   * `prefixCovSubmatrix`, `gaussianInfoMatEntry`, and `gaussianInfoMat`: principal prefix
     covariance submatrices $\mathbf{K}_{X^r, Y^s}$ and log-determinant formula
     $\mathrm{I}_{G,i,j} = \frac{1}{2}\log\frac{|\mathbf{K}_{X^i,Y^{j-1}}|
     |\mathbf{K}_{X^{i-1},Y^j}|}{|\mathbf{K}_{X^{i-1},Y^{j-1}}||\mathbf{K}_{X^i,Y^j}|}$.
   * `gaussianInfoMatEntry_eq_gaussianCondMutualInfo`, `gaussianInfoMatEntry_nonneg`,
     `gaussianInfoMat_transpose`, and `infoMat_eq_ofReal_gaussianInfoMat`: equivalence with
     `InformationTheory.gaussianCondMutualInfo`, nonnegativity, transpose symmetry under swapping
     $(X, Y)$, and exact equality $\mathrm{I}^{X,Y}_{i,j} = \mathrm{I}_{G,i,j}$ when
     $(X^m, Y^m) \sim \mathcal{N}(0, \mathbf{K})$ with $\mathbf{K} \succ 0$.
3. **Sample covariance InfoMat estimator and strong consistency (Algorithm 1)**:
   * `sampleJointCovMatrix`, `blockPartitionX`, `blockPartitionY`, `gaussianInfoMatEstimator`, and
     `gaussianInfoMatEstimatorFromSeq`: sample covariance calculation from $N$ trajectories or
     $N = \lfloor n / m \rfloor$ blocks of length $m$.
   * `gaussianInfoMatEstimator_nonneg` and `tendsto_gaussianInfoMatEstimator_ae`: nonnegativity for
     positive-definite sample covariance and almost-sure strong consistency as $N \to \infty$ via
     the strong law of large numbers (`ProbabilityTheory.strong_law_ae`).

## Main declarations

* `Papers.arxiv_2405_16463.condMutualInfoRVReal_infoMat_eq_shannonEntropy`
* `Papers.arxiv_2405_16463.gaussianCondMutualInfo_eq_diffEntropy_comb`
* `Papers.arxiv_2405_16463.gaussianInfoMatEntry_eq_diffEntropy_comb`
* `Papers.arxiv_2405_16463.prefixCovSubmatrix`,
  `Papers.arxiv_2405_16463.gaussianInfoMatEntry`,
  `Papers.arxiv_2405_16463.gaussianInfoMat`
* `Papers.arxiv_2405_16463.gaussianInfoMatEntry_eq_gaussianCondMutualInfo`,
  `Papers.arxiv_2405_16463.gaussianInfoMatEntry_nonneg`,
  `Papers.arxiv_2405_16463.gaussianInfoMat_transpose`,
  `Papers.arxiv_2405_16463.infoMat_eq_ofReal_gaussianInfoMat`
* `Papers.arxiv_2405_16463.sampleJointCovMatrix`,
  `Papers.arxiv_2405_16463.blockPartitionX`,
  `Papers.arxiv_2405_16463.blockPartitionY`,
  `Papers.arxiv_2405_16463.gaussianInfoMatEstimator`,
  `Papers.arxiv_2405_16463.gaussianInfoMatEstimator_nonneg`,
  `Papers.arxiv_2405_16463.tendsto_gaussianInfoMatEstimator_ae`

## Source correspondence

* `\label{lemma:gaussian_form}`, `\label{eq:cmi_entropies}` (`ISIT.tex:298-304` and Appendix A.4
  `ISIT.tex:742-753` in `arXiv:2405.16463v1`): `condMutualInfoRVReal_infoMat_eq_shannonEntropy`,
  `gaussianCondMutualInfo_eq_diffEntropy_comb`, `gaussianInfoMatEntry_eq_diffEntropy_comb`.
* `\label{eq:cmi_entropies_gaussian}` (`ISIT.tex:305-311` and `ISIT.tex:754-755` in
  `arXiv:2405.16463v1`): `prefixCovSubmatrix`, `gaussianInfoMatEntry`, `gaussianInfoMat`,
  `gaussianInfoMatEntry_eq_gaussianCondMutualInfo`, `gaussianInfoMatEntry_nonneg`,
  `gaussianInfoMat_transpose`, `infoMat_eq_ofReal_gaussianInfoMat`.
* `\label{alg:infomat_est}` (`ISIT.tex:313-339` in `arXiv:2405.16463v1`): `sampleJointCovMatrix`,
  `blockPartitionX`, `blockPartitionY`, `gaussianInfoMatEstimator`,
  `gaussianInfoMatEstimatorFromSeq`, `gaussianInfoMatEstimator_nonneg`,
  `tendsto_gaussianInfoMatEstimator_ae`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology TauCeti.Probability
open scoped ENNReal NNReal BigOperators Matrix

namespace Papers.arxiv_2405_16463

/-! ### Section 1: Entropy Decompositions of InfoMat Entries (Lemma 1 Part 1, Eq. (9)) -/

section DiscreteEntropyDecomposition

private def prefixSnocEquiv (α : Type*) {m : ℕ} (i : Fin m) :
    α × (Fin (min i.1 m) → α) ≃ (Fin (min (i.1 + 1) m) → α) where
  toFun p k :=
    if hk : k.1 < i.1 then
      p.2 ⟨k.1, Nat.lt_min.mpr ⟨hk, Nat.lt_trans hk i.2⟩⟩
    else
      p.1
  invFun f :=
    (f ⟨i.1, Nat.lt_min.mpr ⟨Nat.lt_succ_self i.1, i.2⟩⟩,
      fun k ↦ f ⟨k.1, Nat.lt_min.mpr
        ⟨Nat.lt_trans (Nat.lt_of_lt_of_le k.2 (Nat.min_le_left _ _)) (Nat.lt_succ_self i.1),
          Nat.lt_of_lt_of_le k.2 (Nat.min_le_right _ _)⟩⟩)
  left_inv := by
    rintro ⟨x, v⟩
    ext1
    · simp
    · funext k
      have hk : k.1 < i.1 := Nat.lt_of_lt_of_le k.2 (Nat.min_le_left _ _)
      simp [hk]
  right_inv := by
    intro f
    ext k
    dsimp only
    split_ifs with hk
    · rfl
    · have hki : k.1 = i.1 := by
        have hlt := Nat.lt_of_lt_of_le k.2 (Nat.min_le_left _ _)
        omega
      congr 1
      exact Fin.ext hki.symm

private lemma prefixSnocEquiv_apply_seqPrefix {Ω α : Type*} {m : ℕ}
    (X : Fin m → Ω → α) (i : Fin m) (ω : Ω) :
    prefixSnocEquiv α i (X i ω, seqPrefix X i.1 ω) = seqPrefix X (i.1 + 1) ω := by
  ext k
  simp only [prefixSnocEquiv, Equiv.coe_fn_mk, seqPrefix_apply]
  split_ifs with hk
  · rfl
  · have hki : k.1 = i.1 := by
      have hlt := Nat.lt_of_lt_of_le k.2 (Nat.min_le_left _ _)
      omega
    congr 1
    exact Fin.ext hki.symm

/-- **Lemma 1 Part 1 (`\label{eq:cmi_entropies}`, discrete Shannon entropy decomposition)**:
on finite alphabets `α, β`, the `(i, j)` InfoMat entry decomposes into four joint Shannon
entropies:
`I(X_i; Y_j | X^{i-1}, Y^{j-1}) = H(X^i, Y^{j-1}) + H(X^{i-1}, Y^j) - H(X^{i-1}, Y^{j-1}) -
H(X^i, Y^j)`. -/
theorem condMutualInfoRVReal_infoMat_eq_shannonEntropy
    {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {m : ℕ} {X : Fin m → Ω → α} {Y : Fin m → Ω → β} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : ∀ t, AEMeasurable (X t) P) (hY : ∀ t, AEMeasurable (Y t) P) (i j : Fin m) :
    condMutualInfoRVReal (X i) (Y j) (fun ω ↦ (seqPrefix X i.1 ω, seqPrefix Y j.1 ω)) P =
      shannonEntropyRVReal (fun ω ↦ (seqPrefix X (i.1 + 1) ω, seqPrefix Y j.1 ω)) P +
        shannonEntropyRVReal (fun ω ↦ (seqPrefix X i.1 ω, seqPrefix Y (j.1 + 1) ω)) P -
        shannonEntropyRVReal (fun ω ↦ (seqPrefix X i.1 ω, seqPrefix Y j.1 ω)) P -
        shannonEntropyRVReal (fun ω ↦ (seqPrefix X (i.1 + 1) ω, seqPrefix Y (j.1 + 1) ω)) P := by
  have hWi : AEMeasurable (seqPrefix X i.1) P := aemeasurable_seqPrefix hX i.1
  have hWj : AEMeasurable (seqPrefix Y j.1) P := aemeasurable_seqPrefix hY j.1
  have hW : AEMeasurable (fun ω ↦ (seqPrefix X i.1 ω, seqPrefix Y j.1 ω)) P := hWi.prodMk hWj
  let e1 : (α × ((Fin (min i.1 m) → α) × (Fin (min j.1 m) → β))) ≃ᵐ
      ((Fin (min (i.1 + 1) m) → α) × (Fin (min j.1 m) → β)) :=
    { toEquiv := (Equiv.prodAssoc _ _ _).symm.trans
        ((prefixSnocEquiv α i).prodCongr (Equiv.refl _))
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  let e2 : (β × ((Fin (min i.1 m) → α) × (Fin (min j.1 m) → β))) ≃ᵐ
      ((Fin (min i.1 m) → α) × (Fin (min (j.1 + 1) m) → β)) :=
    { toEquiv := ((Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _)).trans
        ((Equiv.refl _).prodCongr ((Equiv.prodComm _ _).trans (prefixSnocEquiv β j)))
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  let e12 : ((α × β) × ((Fin (min i.1 m) → α) × (Fin (min j.1 m) → β))) ≃ᵐ
      ((Fin (min (i.1 + 1) m) → α) × (Fin (min (j.1 + 1) m) → β)) :=
    { toEquiv := (Equiv.prodProdProdComm _ _ _ _).trans
        ((prefixSnocEquiv α i).prodCongr (prefixSnocEquiv β j))
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have h1 : shannonEntropyRVReal (fun ω ↦ (X i ω, (seqPrefix X i.1 ω, seqPrefix Y j.1 ω))) P =
      shannonEntropyRVReal (fun ω ↦ (seqPrefix X (i.1 + 1) ω, seqPrefix Y j.1 ω)) P := by
    have hcomp : (e1 ∘ fun ω ↦ (X i ω, (seqPrefix X i.1 ω, seqPrefix Y j.1 ω))) =
        fun ω ↦ (seqPrefix X (i.1 + 1) ω, seqPrefix Y j.1 ω) := by
      ext ω : 1
      exact Prod.ext (prefixSnocEquiv_apply_seqPrefix X i ω) rfl
    rw [← hcomp]
    exact (shannonEntropyRVReal_comp_equiv e1 ((hX i).prodMk hW)).symm
  have h2 : shannonEntropyRVReal (fun ω ↦ (Y j ω, (seqPrefix X i.1 ω, seqPrefix Y j.1 ω))) P =
      shannonEntropyRVReal (fun ω ↦ (seqPrefix X i.1 ω, seqPrefix Y (j.1 + 1) ω)) P := by
    have hcomp : (e2 ∘ fun ω ↦ (Y j ω, (seqPrefix X i.1 ω, seqPrefix Y j.1 ω))) =
        fun ω ↦ (seqPrefix X i.1 ω, seqPrefix Y (j.1 + 1) ω) := by
      ext ω : 1
      exact Prod.ext rfl (prefixSnocEquiv_apply_seqPrefix Y j ω)
    rw [← hcomp]
    exact (shannonEntropyRVReal_comp_equiv e2 ((hY j).prodMk hW)).symm
  have h12 : shannonEntropyRVReal
      (fun ω ↦ ((X i ω, Y j ω), (seqPrefix X i.1 ω, seqPrefix Y j.1 ω))) P =
      shannonEntropyRVReal (fun ω ↦ (seqPrefix X (i.1 + 1) ω, seqPrefix Y (j.1 + 1) ω)) P := by
    have hcomp : (e12 ∘ fun ω ↦ ((X i ω, Y j ω), (seqPrefix X i.1 ω, seqPrefix Y j.1 ω))) =
        fun ω ↦ (seqPrefix X (i.1 + 1) ω, seqPrefix Y (j.1 + 1) ω) := by
      ext ω : 1
      exact Prod.ext (prefixSnocEquiv_apply_seqPrefix X i ω)
        (prefixSnocEquiv_apply_seqPrefix Y j ω)
    rw [← hcomp]
    exact (shannonEntropyRVReal_comp_equiv e12 (((hX i).prodMk (hY j)).prodMk hW)).symm
  rw [condMutualInfoRVReal_eq_joint (hX i) (hY j) hW, h1, h2, h12]
  ring

/-- **Lemma 1 Part 1 (`\label{eq:cmi_entropies}`, Gaussian differential entropy decomposition)**:
for any positive-definite joint covariance matrix `R` on `ιY ⊕ (ιX ⊕ ιZ)` and arbitrary marginal
means, `gaussianCondMutualInfo R` equals the four-term differential entropy combination
`(h(Y, X) - h(Y)) - (h(Y, X, Z) - h(Y, Z))`. -/
theorem gaussianCondMutualInfo_eq_diffEntropy_comb
    {ιY ιX ιZ : Type*} [Fintype ιY] [DecidableEq ιY] [Fintype ιX] [DecidableEq ιX]
    [Fintype ιZ] [DecidableEq ιZ]
    {R : Matrix (ιY ⊕ (ιX ⊕ ιZ)) (ιY ⊕ (ιX ⊕ ιZ)) ℝ} (hR : R.PosDef)
    (mY : EuclideanSpace ℝ ιY) (mYX : EuclideanSpace ℝ (ιY ⊕ ιX))
    (mYZ : EuclideanSpace ℝ (ιY ⊕ ιZ)) (m : EuclideanSpace ℝ (ιY ⊕ (ιX ⊕ ιZ))) :
    (multivariateDiffEntropy (multivariateGaussian mYX (covBlockYX R)) -
        multivariateDiffEntropy (multivariateGaussian mY (covBlockY R))) -
      (multivariateDiffEntropy (multivariateGaussian m R) -
        multivariateDiffEntropy (multivariateGaussian mYZ (covBlockYZ R))) =
      (gaussianCondMutualInfo R : EReal) :=
  InformationTheory.gaussianCondMutualInfo_eq_multivariateDiffEntropy_comb hR mY mYX mYZ m

end DiscreteEntropyDecomposition

/-! ### Section 2: Closed-Form Gaussian InfoMat (Lemma 1 Part 2, Eq. (10)) -/

section GaussianInfoMatClosedForm

/-- Principal `(Fin r × Fin dx) ⊕ (Fin s × Fin dy)` prefix covariance submatrix
$\mathbf{K}_{X^r, Y^s}$ extracted from a joint trajectory covariance matrix `K`. -/
def prefixCovSubmatrix {m dx dy : ℕ}
    (K : Matrix ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ℝ)
    (r s : ℕ) (hr : r ≤ m := by omega) (hs : s ≤ m := by omega) :
    Matrix ((Fin r × Fin dx) ⊕ (Fin s × Fin dy)) ((Fin r × Fin dx) ⊕ (Fin s × Fin dy)) ℝ := by
  exact K.submatrix
    (Sum.map (Prod.map (Fin.castLE hr) id) (Prod.map (Fin.castLE hs) id))
    (Sum.map (Prod.map (Fin.castLE hr) id) (Prod.map (Fin.castLE hs) id))

/-- Definitional unfolding of `prefixCovSubmatrix`. -/
theorem prefixCovSubmatrix_def {m dx dy : ℕ}
    (K : Matrix ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ℝ)
    (r s : ℕ) (hr : r ≤ m := by omega) (hs : s ≤ m := by omega) :
    prefixCovSubmatrix K r s hr hs = K.submatrix
      (Sum.map (Prod.map (Fin.castLE hr) id) (Prod.map (Fin.castLE hs) id))
      (Sum.map (Prod.map (Fin.castLE hr) id) (Prod.map (Fin.castLE hs) id)) := by rfl

/-- Entrywise evaluation of `prefixCovSubmatrix`. -/
@[simp]
theorem prefixCovSubmatrix_apply {m dx dy : ℕ}
    (K : Matrix ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ℝ)
    (r s : ℕ) (hr : r ≤ m := by omega) (hs : s ≤ m := by omega)
    (u v : (Fin r × Fin dx) ⊕ (Fin s × Fin dy)) :
    prefixCovSubmatrix K r s hr hs u v = K
      (Sum.map (Prod.map (Fin.castLE hr) id) (Prod.map (Fin.castLE hs) id) u)
      (Sum.map (Prod.map (Fin.castLE hr) id) (Prod.map (Fin.castLE hs) id) v) := by rfl

private theorem posDef_prefixCovSubmatrix {m dx dy : ℕ}
    {K : Matrix ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ℝ}
    (hK : K.PosDef) (r s : ℕ) (hr : r ≤ m := by omega) (hs : s ≤ m := by omega) :
    (prefixCovSubmatrix K r s hr hs).PosDef := by
  refine hK.submatrix (Sum.map_injective.mpr ⟨?_, ?_⟩)
  · exact (Fin.castLE_injective hr).prodMap Function.injective_id
  · exact (Fin.castLE_injective hs).prodMap Function.injective_id

/-- **Gaussian InfoMat entry** $\mathrm{I}_{G,i,j}$ (`ISIT.tex:306-311`, Eq. (10)):
`2⁻¹ * log ((det K_{X^i, Y^{j-1}} * det K_{X^{i-1}, Y^j}) /
(det K_{X^{i-1}, Y^{j-1}} * det K_{X^i, Y^j}))`. -/
noncomputable def gaussianInfoMatEntry {m dx dy : ℕ}
    (K : Matrix ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ℝ)
    (i j : Fin m) : ℝ :=
  2⁻¹ * Real.log
    (((prefixCovSubmatrix K (i.1 + 1) j.1).det * (prefixCovSubmatrix K i.1 (j.1 + 1)).det) /
      ((prefixCovSubmatrix K i.1 j.1).det * (prefixCovSubmatrix K (i.1 + 1) (j.1 + 1)).det))

/-- Definitional unfolding of `gaussianInfoMatEntry`. -/
theorem gaussianInfoMatEntry_def {m dx dy : ℕ}
    (K : Matrix ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ℝ)
    (i j : Fin m) :
    gaussianInfoMatEntry K i j =
      2⁻¹ * Real.log
        (((prefixCovSubmatrix K (i.1 + 1) j.1).det * (prefixCovSubmatrix K i.1 (j.1 + 1)).det) /
          ((prefixCovSubmatrix K i.1 j.1).det *
            (prefixCovSubmatrix K (i.1 + 1) (j.1 + 1)).det)) := by
  rfl

/-- **Gaussian InfoMat** $\mathrm{I}_G \in \mathbb{R}^{m \times m}$ (`ISIT.tex:311, 317`). -/
noncomputable def gaussianInfoMat {m dx dy : ℕ}
    (K : Matrix ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ gaussianInfoMatEntry K i j

/-- Definitional unfolding of `gaussianInfoMat`. -/
theorem gaussianInfoMat_def {m dx dy : ℕ}
    (K : Matrix ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ℝ) :
    gaussianInfoMat K = Matrix.of fun i j ↦ gaussianInfoMatEntry K i j := by rfl

/-- Entrywise evaluation of `gaussianInfoMat`. -/
@[simp]
theorem gaussianInfoMat_apply {m dx dy : ℕ}
    (K : Matrix ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ℝ)
    (i j : Fin m) :
    gaussianInfoMat K i j = gaussianInfoMatEntry K i j := by rfl

/-- **Lemma 1 Part 1 (`\label{eq:cmi_entropies}`, prefix differential entropy form)**:
for positive-definite `K`, `gaussianInfoMatEntry K i j` equals the four-term centered multivariate
Gaussian differential entropy combination
`(h(X^i, Y^{j-1}) + h(X^{i-1}, Y^j)) - h(X^{i-1}, Y^{j-1}) - h(X^i, Y^j)`. -/
theorem gaussianInfoMatEntry_eq_diffEntropy_comb {m dx dy : ℕ}
    {K : Matrix ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ℝ}
    (hK : K.PosDef) (i j : Fin m) :
    ((multivariateDiffEntropy (multivariateGaussian 0 (prefixCovSubmatrix K (i.1 + 1) j.1)) +
        multivariateDiffEntropy (multivariateGaussian 0 (prefixCovSubmatrix K i.1 (j.1 + 1)))) -
      multivariateDiffEntropy (multivariateGaussian 0 (prefixCovSubmatrix K i.1 j.1)) -
      multivariateDiffEntropy (multivariateGaussian 0 (prefixCovSubmatrix K (i.1 + 1) (j.1 + 1)))) =
      (gaussianInfoMatEntry K i j : EReal) := by
  have h1 := posDef_prefixCovSubmatrix hK (i.1 + 1) j.1
  have h2 := posDef_prefixCovSubmatrix hK i.1 (j.1 + 1)
  have h3 := posDef_prefixCovSubmatrix hK i.1 j.1
  have h4 := posDef_prefixCovSubmatrix hK (i.1 + 1) (j.1 + 1)
  rw [multivariateDiffEntropy_multivariateGaussian 0 h1,
    multivariateDiffEntropy_multivariateGaussian 0 h2,
    multivariateDiffEntropy_multivariateGaussian 0 h3,
    multivariateDiffEntropy_multivariateGaussian 0 h4,
    ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_eq_coe_iff,
    gaussianInfoMatEntry_def,
    Real.log_div (mul_pos h1.det_pos h2.det_pos).ne' (mul_pos h3.det_pos h4.det_pos).ne',
    Real.log_mul h1.det_pos.ne' h2.det_pos.ne',
    Real.log_mul h3.det_pos.ne' h4.det_pos.ne']
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul]
  ring

/-- Reindexing equivalence decomposing the `(i+1, j+1)` joint prefix coordinates into
conditioning past `(X^{i-1}, Y^{j-1})` and current pair `(X_i, Y_j)`. -/
def infoMatBlockEquiv {m dx dy : ℕ} (i j : Fin m) :
    ((Fin i.1 × Fin dx) ⊕ (Fin j.1 × Fin dy)) ⊕ (Fin dx ⊕ Fin dy) ≃
      (Fin (i.1 + 1) × Fin dx) ⊕ (Fin (j.1 + 1) × Fin dy) where
  toFun
    | Sum.inl (Sum.inl ⟨t, a⟩) => Sum.inl ⟨t.castSucc, a⟩
    | Sum.inl (Sum.inr ⟨s, b⟩) => Sum.inr ⟨s.castSucc, b⟩
    | Sum.inr (Sum.inl a) => Sum.inl ⟨Fin.last i.1, a⟩
    | Sum.inr (Sum.inr b) => Sum.inr ⟨Fin.last j.1, b⟩
  invFun
    | Sum.inl ⟨t, a⟩ =>
        Fin.lastCases (Sum.inr (Sum.inl a)) (fun t' ↦ Sum.inl (Sum.inl ⟨t', a⟩)) t
    | Sum.inr ⟨s, b⟩ =>
        Fin.lastCases (Sum.inr (Sum.inr b)) (fun s' ↦ Sum.inl (Sum.inr ⟨s', b⟩)) s
  left_inv := by
    rintro ((⟨t, a⟩ | ⟨s, b⟩) | (a | b)) <;> simp
  right_inv := by
    rintro (⟨t, a⟩ | ⟨s, b⟩)
    · refine Fin.lastCases ?_ (fun _ ↦ ?_) t <;> simp
    · refine Fin.lastCases ?_ (fun _ ↦ ?_) s <;> simp

private def infoMatYXEquiv {m dx dy : ℕ} (i j : Fin m) :
    ((Fin i.1 × Fin dx) ⊕ (Fin j.1 × Fin dy)) ⊕ Fin dx ≃
      (Fin (i.1 + 1) × Fin dx) ⊕ (Fin j.1 × Fin dy) where
  toFun
    | Sum.inl (Sum.inl ⟨t, a⟩) => Sum.inl ⟨t.castSucc, a⟩
    | Sum.inl (Sum.inr ⟨s, b⟩) => Sum.inr ⟨s, b⟩
    | Sum.inr a => Sum.inl ⟨Fin.last i.1, a⟩
  invFun
    | Sum.inl ⟨t, a⟩ => Fin.lastCases (Sum.inr a) (fun t' ↦ Sum.inl (Sum.inl ⟨t', a⟩)) t
    | Sum.inr ⟨s, b⟩ => Sum.inl (Sum.inr ⟨s, b⟩)
  left_inv := by
    rintro ((⟨t, a⟩ | ⟨s, b⟩) | a) <;> simp
  right_inv := by
    rintro (⟨t, a⟩ | ⟨s, b⟩)
    · refine Fin.lastCases ?_ (fun _ ↦ ?_) t <;> simp
    · rfl

private def infoMatYZEquiv {m dx dy : ℕ} (i j : Fin m) :
    ((Fin i.1 × Fin dx) ⊕ (Fin j.1 × Fin dy)) ⊕ Fin dy ≃
      (Fin i.1 × Fin dx) ⊕ (Fin (j.1 + 1) × Fin dy) where
  toFun
    | Sum.inl (Sum.inl ⟨t, a⟩) => Sum.inl ⟨t, a⟩
    | Sum.inl (Sum.inr ⟨s, b⟩) => Sum.inr ⟨s.castSucc, b⟩
    | Sum.inr b => Sum.inr ⟨Fin.last j.1, b⟩
  invFun
    | Sum.inl ⟨t, a⟩ => Sum.inl (Sum.inl ⟨t, a⟩)
    | Sum.inr ⟨s, b⟩ => Fin.lastCases (Sum.inr b) (fun s' ↦ Sum.inl (Sum.inr ⟨s', b⟩)) s
  left_inv := by
    rintro ((⟨t, a⟩ | ⟨s, b⟩) | b) <;> simp
  right_inv := by
    rintro (⟨t, a⟩ | ⟨s, b⟩)
    · rfl
    · refine Fin.lastCases ?_ (fun _ ↦ ?_) s <;> simp

/-- **Gaussian InfoMat entry as `InformationTheory.gaussianCondMutualInfo`**:
permuting the `(i+1, j+1)` prefix block `(X^{i-1}, Y^{j-1}, X_i, Y_j)` into `Z ⊕ (X ⊕ Y)`
identifies `gaussianInfoMatEntry K i j` with `InformationTheory.gaussianCondMutualInfo`. -/
theorem gaussianInfoMatEntry_eq_gaussianCondMutualInfo {m dx dy : ℕ}
    {K : Matrix ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ℝ}
    (hK : K.PosDef) (i j : Fin m) :
    gaussianInfoMatEntry K i j =
      gaussianCondMutualInfo
        ((prefixCovSubmatrix K (i.1 + 1) (j.1 + 1)).submatrix
          (infoMatBlockEquiv i j) (infoMatBlockEquiv i j)) := by
  set R := (prefixCovSubmatrix K (i.1 + 1) (j.1 + 1)).submatrix
    (infoMatBlockEquiv i j) (infoMatBlockEquiv i j)
  have h1 := posDef_prefixCovSubmatrix hK (i.1 + 1) j.1
  have h2 := posDef_prefixCovSubmatrix hK i.1 (j.1 + 1)
  have h3 := posDef_prefixCovSubmatrix hK i.1 j.1
  have h4 := posDef_prefixCovSubmatrix hK (i.1 + 1) (j.1 + 1)
  have hR_det : R.det = (prefixCovSubmatrix K (i.1 + 1) (j.1 + 1)).det :=
    Matrix.det_submatrix_equiv_self (infoMatBlockEquiv i j) _
  have hY_eq : covBlockY R = prefixCovSubmatrix K i.1 j.1 := by
    ext (⟨t, a⟩ | ⟨s, b⟩) (⟨t', a'⟩ | ⟨s', b'⟩) <;> rfl
  have hYX_eq : covBlockYX R =
      (prefixCovSubmatrix K (i.1 + 1) j.1).submatrix (infoMatYXEquiv i j) (infoMatYXEquiv i j) := by
    ext ((⟨t, a⟩ | ⟨s, b⟩) | a) ((⟨t', a'⟩ | ⟨s', b'⟩) | a') <;> rfl
  have hYZ_eq : covBlockYZ R =
      (prefixCovSubmatrix K i.1 (j.1 + 1)).submatrix (infoMatYZEquiv i j) (infoMatYZEquiv i j) := by
    ext ((⟨t, a⟩ | ⟨s, b⟩) | b) ((⟨t', a'⟩ | ⟨s', b'⟩) | b') <;> rfl
  have hYX_det : (covBlockYX R).det = (prefixCovSubmatrix K (i.1 + 1) j.1).det := by
    rw [hYX_eq, Matrix.det_submatrix_equiv_self]
  have hYZ_det : (covBlockYZ R).det = (prefixCovSubmatrix K i.1 (j.1 + 1)).det := by
    rw [hYZ_eq, Matrix.det_submatrix_equiv_self]
  rw [gaussianCondMutualInfo_def, hYX_det, hY_eq, hR_det, hYZ_det, gaussianInfoMatEntry_def,
    Real.log_div (mul_pos h1.det_pos h2.det_pos).ne' (mul_pos h3.det_pos h4.det_pos).ne',
    Real.log_mul h1.det_pos.ne' h2.det_pos.ne',
    Real.log_mul h3.det_pos.ne' h4.det_pos.ne']
  ring

/-- Every entry of `gaussianInfoMat K` is nonnegative when `K` is positive definite. -/
theorem gaussianInfoMatEntry_nonneg {m dx dy : ℕ}
    {K : Matrix ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ℝ}
    (hK : K.PosDef) (i j : Fin m) :
    0 ≤ gaussianInfoMatEntry K i j := by
  rw [gaussianInfoMatEntry_eq_gaussianCondMutualInfo hK i j]
  exact gaussianCondMutualInfo_nonneg
    ((posDef_prefixCovSubmatrix hK (i.1 + 1) (j.1 + 1)).submatrix
      (infoMatBlockEquiv i j).injective)

/-- Swapping the `X` and `Y` coordinate blocks transposes `gaussianInfoMat K`. -/
theorem gaussianInfoMat_transpose {m dx dy : ℕ}
    (K : Matrix ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ℝ) :
    gaussianInfoMat (K.submatrix
      (Equiv.sumComm (Fin m × Fin dy) (Fin m × Fin dx))
      (Equiv.sumComm (Fin m × Fin dy) (Fin m × Fin dx))) =
      (gaussianInfoMat K)ᵀ := by
  ext j i
  simp only [gaussianInfoMat_apply, Matrix.transpose_apply, gaussianInfoMatEntry_def]
  have hdet (r s : ℕ) (hr : r ≤ m) (hs : s ≤ m) :
      (prefixCovSubmatrix (K.submatrix
        (Equiv.sumComm (Fin m × Fin dy) (Fin m × Fin dx))
        (Equiv.sumComm (Fin m × Fin dy) (Fin m × Fin dx))) s r hs hr).det =
      (prefixCovSubmatrix K r s hr hs).det := by
    have hsub : prefixCovSubmatrix (K.submatrix
        (Equiv.sumComm (Fin m × Fin dy) (Fin m × Fin dx))
        (Equiv.sumComm (Fin m × Fin dy) (Fin m × Fin dx))) s r hs hr =
        (prefixCovSubmatrix K r s hr hs).submatrix
          (Equiv.sumComm (Fin s × Fin dy) (Fin r × Fin dx))
          (Equiv.sumComm (Fin s × Fin dy) (Fin r × Fin dx)) := by
      ext (p | p) (q | q) <;> rfl
    rw [hsub, Matrix.det_submatrix_equiv_self]
  rw [hdet (i.1 + 1) j.1 (by omega) (by omega),
    hdet i.1 (j.1 + 1) (by omega) (by omega),
    hdet i.1 j.1 (by omega) (by omega),
    hdet (i.1 + 1) (j.1 + 1) (by omega) (by omega)]
  ring_nf

/-- Pack a pair of length-`m` trajectories `(x, y)` into a single joint vector in
`EuclideanSpace ℝ ((Fin m × Fin dx) ⊕ (Fin m × Fin dy))`. -/
def packJointTraj {m dx dy : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin dx)) (y : Fin m → EuclideanSpace ℝ (Fin dy)) :
    EuclideanSpace ℝ ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) :=
  WithLp.toLp 2 fun idx ↦ match idx with
    | Sum.inl ⟨t, a⟩ => x t a
    | Sum.inr ⟨s, b⟩ => y s b

/-- Definitional unfolding of `packJointTraj`. -/
theorem packJointTraj_def {m dx dy : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin dx)) (y : Fin m → EuclideanSpace ℝ (Fin dy)) :
    packJointTraj x y = WithLp.toLp 2 fun idx ↦ match idx with
      | Sum.inl ⟨t, a⟩ => x t a
      | Sum.inr ⟨s, b⟩ => y s b := by rfl

/-- Left coordinate evaluation of `packJointTraj`. -/
@[simp]
theorem packJointTraj_inl {m dx dy : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin dx)) (y : Fin m → EuclideanSpace ℝ (Fin dy))
    (t : Fin m) (a : Fin dx) :
    packJointTraj x y (Sum.inl ⟨t, a⟩) = x t a := by rfl

/-- Right coordinate evaluation of `packJointTraj`. -/
@[simp]
theorem packJointTraj_inr {m dx dy : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin dx)) (y : Fin m → EuclideanSpace ℝ (Fin dy))
    (s : Fin m) (b : Fin dy) :
    packJointTraj x y (Sum.inr ⟨s, b⟩) = y s b := by rfl

private lemma inv_fromBlocks_zero₁₂ {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α α ℝ) (D : Matrix β β ℝ)
    (hA : A.PosDef) (hD : D.PosDef) :
    (Matrix.fromBlocks A (0 : Matrix α β ℝ) (0 : Matrix β α ℝ) D)⁻¹ =
      Matrix.fromBlocks A⁻¹ (0 : Matrix α β ℝ) (0 : Matrix β α ℝ) D⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.fromBlocks_multiply]
  simp [Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'),
    Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr hD.det_pos.ne'),
    Matrix.fromBlocks_one]

private lemma mutualInfoRV_coord_blocks {ι α₁ α₂ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α₁] [DecidableEq α₁] [Fintype α₂] [DecidableEq α₂]
    {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (f₁ : α₁ → ι) (f₂ : α₂ → ι) (hf : Function.Injective (Sum.elim f₁ f₂)) :
    mutualInfoRV
        (fun z : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 fun a ↦ z (f₁ a))
        (fun z : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 fun b ↦ z (f₂ b))
        (multivariateGaussian 0 S) =
      ENNReal.ofReal (2⁻¹ * Real.log
        (((S.submatrix f₁ f₁).det * (S.submatrix f₂ f₂).det) /
          (S.submatrix (Sum.elim f₁ f₂) (Sum.elim f₁ f₂)).det)) := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  let U₁ : EuclideanSpace ℝ ι → EuclideanSpace ℝ α₁ := fun z ↦ WithLp.toLp 2 fun a ↦ z (f₁ a)
  let U₂ : EuclideanSpace ℝ ι → EuclideanSpace ℝ α₂ := fun z ↦ WithLp.toLp 2 fun b ↦ z (f₂ b)
  let U₁₂ : EuclideanSpace ℝ ι → EuclideanSpace ℝ (α₁ ⊕ α₂) :=
    fun z ↦ WithLp.toLp 2 fun k ↦ z (Sum.elim f₁ f₂ k)
  let S₁ : Matrix α₁ α₁ ℝ := S.submatrix f₁ f₁
  let S₂ : Matrix α₂ α₂ ℝ := S.submatrix f₂ f₂
  let S₁₂ : Matrix (α₁ ⊕ α₂) (α₁ ⊕ α₂) ℝ := S.submatrix (Sum.elim f₁ f₂) (Sum.elim f₁ f₂)
  have hf₁ : Function.Injective f₁ := fun a a' h ↦ Sum.inl.inj (hf h)
  have hf₂ : Function.Injective f₂ := fun b b' h ↦ Sum.inr.inj (hf h)
  have hS₁ : S₁.PosDef := hS.submatrix hf₁
  have hS₂ : S₂.PosDef := hS.submatrix hf₂
  have hS₁₂ : S₁₂.PosDef := hS.submatrix hf
  let B : Matrix (α₁ ⊕ α₂) (α₁ ⊕ α₂) ℝ := Matrix.fromBlocks S₁ 0 0 S₂
  have hB : B.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext (a | b) (a' | b') <;> simp [B, S₁, S₂] <;>
        simpa using (hS.isHermitian.apply _ _).symm
    · intro v hv
      have hquad : star v ⬝ᵥ B *ᵥ v =
          star (v ∘ Sum.inl) ⬝ᵥ S₁ *ᵥ (v ∘ Sum.inl) +
            star (v ∘ Sum.inr) ⬝ᵥ S₂ *ᵥ (v ∘ Sum.inr) := by
        simp [B, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.sum_add_distrib,
          mul_add]
      rw [hquad]
      by_cases hv₁ : v ∘ Sum.inl = 0
      · have hv₂ : v ∘ Sum.inr ≠ 0 := fun h0 ↦ hv (funext fun k ↦ match k with
          | Sum.inl a => congrFun hv₁ a
          | Sum.inr b => congrFun h0 b)
        have hpos₂ := (Matrix.posDef_iff_dotProduct_mulVec.mp hS₂).2 hv₂
        simp only [hv₁, Matrix.mulVec_zero, dotProduct_zero, zero_add]
        exact hpos₂
      · have hpos₁ := (Matrix.posDef_iff_dotProduct_mulVec.mp hS₁).2 hv₁
        have hnonneg₂ : 0 ≤ star (v ∘ Sum.inr) ⬝ᵥ S₂ *ᵥ (v ∘ Sum.inr) := by
          by_cases hv₂ : v ∘ Sum.inr = 0
          · simp [hv₂]
          · exact ((Matrix.posDef_iff_dotProduct_mulVec.mp hS₂).2 hv₂).le
        linarith
  let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := α₁) (κ := α₂)
  have hU₁ : μ.map U₁ = multivariateGaussian 0 S₁ := by
    rw [show μ = multivariateGaussian 0 S from rfl,
      show U₁ = fun x ↦ WithLp.toLp 2 fun k ↦ x (f₁ k) from rfl,
      map_comp_multivariateGaussian (0 : EuclideanSpace ℝ ι) hS.posSemidef f₁,
      show (WithLp.toLp 2 fun k ↦ (0 : EuclideanSpace ℝ ι) (f₁ k)) = 0 by ext; rfl]
  have hU₂ : μ.map U₂ = multivariateGaussian 0 S₂ := by
    rw [show μ = multivariateGaussian 0 S from rfl,
      show U₂ = fun x ↦ WithLp.toLp 2 fun k ↦ x (f₂ k) from rfl,
      map_comp_multivariateGaussian (0 : EuclideanSpace ℝ ι) hS.posSemidef f₂,
      show (WithLp.toLp 2 fun k ↦ (0 : EuclideanSpace ℝ ι) (f₂ k)) = 0 by ext; rfl]
  have hU₁₂ : μ.map U₁₂ = multivariateGaussian 0 S₁₂ := by
    rw [show μ = multivariateGaussian 0 S from rfl,
      show U₁₂ = fun x ↦ WithLp.toLp 2 fun k ↦ x (Sum.elim f₁ f₂ k) from rfl,
      map_comp_multivariateGaussian (0 : EuclideanSpace ℝ ι) hS.posSemidef (Sum.elim f₁ f₂),
      show (WithLp.toLp 2 fun k ↦ (0 : EuclideanSpace ℝ ι) (Sum.elim f₁ f₂ k)) = 0 by ext; rfl]
  have hpair : μ.map (fun z ↦ (U₁ z, U₂ z)) = (multivariateGaussian 0 S₁₂).map e := by
    have hcomp : (fun z ↦ (U₁ z, U₂ z)) = e ∘ U₁₂ := by
      ext z <;> rfl
    rw [hcomp, ← Measure.map_map e.continuous.measurable (by fun_prop), hU₁₂]
  have hprod : (multivariateGaussian (0 : EuclideanSpace ℝ (α₁ ⊕ α₂)) B).map e =
      (multivariateGaussian 0 S₁).prod (multivariateGaussian 0 S₂) := by
    have hind : IndepFun
        (fun w : EuclideanSpace ℝ (α₁ ⊕ α₂) ↦ (e w).1)
        (fun w : EuclideanSpace ℝ (α₁ ⊕ α₂) ↦ (e w).2)
        (multivariateGaussian 0 B) := by
      rw [indepFun_sumEquivProd_multivariateGaussian_iff 0 hB.posSemidef]
      rfl
    rw [(indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).mp hind]
    congr 1
    · rw [show (fun w : EuclideanSpace ℝ (α₁ ⊕ α₂) ↦ (e w).1) =
          fun w ↦ WithLp.toLp 2 fun k ↦ w (Sum.inl k) from rfl,
        map_comp_multivariateGaussian (0 : EuclideanSpace ℝ (α₁ ⊕ α₂)) hB.posSemidef Sum.inl,
        show (WithLp.toLp 2 fun k ↦ (0 : EuclideanSpace ℝ (α₁ ⊕ α₂)) (Sum.inl k)) = 0 by ext; rfl,
        show B.submatrix Sum.inl Sum.inl = S₁ by ext; rfl]
    · rw [show (fun w : EuclideanSpace ℝ (α₁ ⊕ α₂) ↦ (e w).2) =
          fun w ↦ WithLp.toLp 2 fun k ↦ w (Sum.inr k) from rfl,
        map_comp_multivariateGaussian (0 : EuclideanSpace ℝ (α₁ ⊕ α₂)) hB.posSemidef Sum.inr,
        show (WithLp.toLp 2 fun k ↦ (0 : EuclideanSpace ℝ (α₁ ⊕ α₂)) (Sum.inr k)) = 0 by ext; rfl,
        show B.submatrix Sum.inr Sum.inr = S₂ by ext; rfl]
  have hfst : ((multivariateGaussian (0 : EuclideanSpace ℝ (α₁ ⊕ α₂)) S₁₂).map e).fst =
      multivariateGaussian 0 S₁ := by
    rw [← hpair, Measure.fst_map_prodMk₀ (by fun_prop) (by fun_prop), hU₁]
  have hsnd : ((multivariateGaussian (0 : EuclideanSpace ℝ (α₁ ⊕ α₂)) S₁₂).map e).snd =
      multivariateGaussian 0 S₂ := by
    rw [← hpair, Measure.snd_map_prodMk₀ (by fun_prop) (by fun_prop), hU₂]
  rw [mutualInfoRV_def, mutualInfo_def, hpair, hfst, hsnd, ← hprod]
  let em : EuclideanSpace ℝ (α₁ ⊕ α₂) ≃ᵐ EuclideanSpace ℝ α₁ × EuclideanSpace ℝ α₂ :=
    e.toHomeomorph.toMeasurableEquiv
  have hkl_map : klDiv ((multivariateGaussian 0 S₁₂).map e) ((multivariateGaussian 0 B).map e) =
      klDiv (multivariateGaussian 0 S₁₂) (multivariateGaussian 0 B) :=
    InformationTheory.klDiv_map_measurableEquiv _ _ em
  rw [hkl_map, klDiv_multivariateGaussian_same_mean 0 hS₁₂ hB]
  have hB_det : B.det = S₁.det * S₂.det := Matrix.det_fromBlocks_zero₁₂ S₁ 0 S₂
  have hB_inv : B⁻¹ = Matrix.fromBlocks S₁⁻¹ 0 0 S₂⁻¹ := inv_fromBlocks_zero₁₂ S₁ S₂ hS₁ hS₂
  have htrace : (B⁻¹ * S₁₂).trace = Fintype.card (α₁ ⊕ α₂) := by
    have hS₁₂_blk : S₁₂ = Matrix.fromBlocks S₁ S₁₂.toBlocks₁₂ S₁₂.toBlocks₂₁ S₂ := by
      ext (a | b) (a' | b') <;> rfl
    rw [hB_inv, hS₁₂_blk, Matrix.fromBlocks_multiply]
    simp [Matrix.trace, Fintype.sum_sum_type,
      Matrix.nonsing_inv_mul S₁ (isUnit_iff_ne_zero.mpr hS₁.det_pos.ne'),
      Matrix.nonsing_inv_mul S₂ (isUnit_iff_ne_zero.mpr hS₂.det_pos.ne')]
  rw [hB_det, htrace]
  congr 1
  ring

private lemma condMutualInfoRV_gaussian_blocks
    {ιZ ιX ιY : Type*} [Fintype ιZ] [DecidableEq ιZ]
    [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]
    {R : Matrix (ιZ ⊕ (ιX ⊕ ιY)) (ιZ ⊕ (ιX ⊕ ιY)) ℝ} (hR : R.PosDef) :
    condMutualInfoRV
        (fun z : EuclideanSpace ℝ (ιZ ⊕ (ιX ⊕ ιY)) ↦ WithLp.toLp 2 fun a ↦ z (Sum.inr (Sum.inl a)))
        (fun z : EuclideanSpace ℝ (ιZ ⊕ (ιX ⊕ ιY)) ↦ WithLp.toLp 2 fun b ↦ z (Sum.inr (Sum.inr b)))
        (fun z : EuclideanSpace ℝ (ιZ ⊕ (ιX ⊕ ιY)) ↦ WithLp.toLp 2 fun c ↦ z (Sum.inl c))
        (multivariateGaussian 0 R) =
      ENNReal.ofReal (gaussianCondMutualInfo R) := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (ιZ ⊕ (ιX ⊕ ιY))) R
  let U₀ : EuclideanSpace ℝ (ιZ ⊕ (ιX ⊕ ιY)) → EuclideanSpace ℝ ιX :=
    fun z ↦ WithLp.toLp 2 fun a ↦ z (Sum.inr (Sum.inl a))
  let V₀ : EuclideanSpace ℝ (ιZ ⊕ (ιX ⊕ ιY)) → EuclideanSpace ℝ ιY :=
    fun z ↦ WithLp.toLp 2 fun b ↦ z (Sum.inr (Sum.inr b))
  let W₀ : EuclideanSpace ℝ (ιZ ⊕ (ιX ⊕ ιY)) → EuclideanSpace ℝ ιZ :=
    fun z ↦ WithLp.toLp 2 fun c ↦ z (Sum.inl c)
  have hchain := mutualInfoRV_prod_right_eq_add
    (X := U₀) (Y := V₀) (Z := W₀) (P := μ)
    (by fun_prop) (by fun_prop) (by fun_prop)
  let fX : ιX → ιZ ⊕ (ιX ⊕ ιY) := Sum.inr ∘ Sum.inl
  let fZ : ιZ → ιZ ⊕ (ιX ⊕ ιY) := Sum.inl
  let fYZ : ιY ⊕ ιZ → ιZ ⊕ (ιX ⊕ ιY) := Sum.elim (Sum.inr ∘ Sum.inr) Sum.inl
  have hfXZ : Function.Injective (Sum.elim fX fZ) := by
    rintro (a | c) (a' | c') h
    · cases h; rfl
    · cases h
    · cases h
    · cases h; rfl
  have hfXYZ : Function.Injective (Sum.elim fX fYZ) := by
    rintro (a | (b | c)) (a' | (b' | c')) h
    · cases h; rfl
    · cases h
    · cases h
    · cases h
    · cases h; rfl
    · cases h
    · cases h
    · cases h
    · cases h; rfl
  let e : EuclideanSpace ℝ (ιY ⊕ ιZ) ≃ᵐ EuclideanSpace ℝ ιY × EuclideanSpace ℝ ιZ :=
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ιY) (κ := ιZ)).toHomeomorph.toMeasurableEquiv
  have hmi_XYZ : mutualInfoRV U₀ (fun z ↦ (V₀ z, W₀ z)) μ =
      ENNReal.ofReal (2⁻¹ * Real.log
        (((R.submatrix fX fX).det * (covBlockYZ R).det) / R.det)) := by
    let em' := (MeasurableEquiv.refl (EuclideanSpace ℝ ιX)).prodCongr e
    let ν := μ.map (fun z ↦ (U₀ z, WithLp.toLp 2 fun k ↦ z (fYZ k)))
    have hcomp : (fun z ↦ (U₀ z, (V₀ z, W₀ z))) =
        em' ∘ fun z : EuclideanSpace ℝ (ιZ ⊕ (ιX ⊕ ιY)) ↦
          (U₀ z, WithLp.toLp 2 fun k ↦ z (fYZ k)) := by
      ext z <;> rfl
    have hmap_eq : μ.map (fun z ↦ (U₀ z, (V₀ z, W₀ z))) = ν.map em' := by
      rw [hcomp, ← Measure.map_map em'.measurable (by fun_prop)]
    have hinv : mutualInfo (ν.map em') = mutualInfo ν := by
      rw [mutualInfo_def, mutualInfo_def]
      have hfst' : (ν.map em').fst = ν.fst := by
        rw [Measure.fst, Measure.map_map measurable_fst em'.measurable]
        rfl
      have hsnd' : (ν.map em').snd = ν.snd.map e := by
        rw [Measure.snd, Measure.map_map measurable_snd em'.measurable, Measure.snd,
          Measure.map_map e.measurable measurable_snd]
        rfl
      have hprod' : ν.fst.prod (ν.snd.map e) = (ν.fst.prod ν.snd).map em' := by
        change ν.fst.prod (ν.snd.map e) = (ν.fst.prod ν.snd).map (Prod.map id e)
        conv_lhs => rw [← Measure.map_id (μ := ν.fst)]
        exact Measure.map_prod_map ν.fst ν.snd measurable_id e.measurable
      rw [hfst', hsnd', hprod']
      exact InformationTheory.klDiv_map_measurableEquiv ν (ν.fst.prod ν.snd) em'
    rw [mutualInfoRV_def, hmap_eq, hinv, ← mutualInfoRV_def,
      show U₀ = fun z ↦ WithLp.toLp 2 fun a ↦ z (fX a) from rfl,
      mutualInfoRV_coord_blocks hR fX fYZ hfXYZ]
    have hdet1 : (R.submatrix fYZ fYZ).det = (covBlockYZ R).det := by
      have hsub : R.submatrix fYZ fYZ =
          (covBlockYZ R).submatrix (Equiv.sumComm ιY ιZ) (Equiv.sumComm ιY ιZ) := by
        ext (b | c) (b' | c') <;> rfl
      rw [hsub, Matrix.det_submatrix_equiv_self]
    have hdet2 : (R.submatrix (Sum.elim fX fYZ) (Sum.elim fX fYZ)).det = R.det := by
      let p : ιX ⊕ (ιY ⊕ ιZ) ≃ ιZ ⊕ (ιX ⊕ ιY) :=
        { toFun
            | Sum.inl a => Sum.inr (Sum.inl a)
            | Sum.inr (Sum.inl b) => Sum.inr (Sum.inr b)
            | Sum.inr (Sum.inr c) => Sum.inl c
          invFun
            | Sum.inl c => Sum.inr (Sum.inr c)
            | Sum.inr (Sum.inl a) => Sum.inl a
            | Sum.inr (Sum.inr b) => Sum.inr (Sum.inl b)
          left_inv := by rintro (a | (b | c)) <;> rfl
          right_inv := by rintro (c | (a | b)) <;> rfl }
      have hsub : R.submatrix (Sum.elim fX fYZ) (Sum.elim fX fYZ) = R.submatrix p p := by
        ext (a | (b | c)) (a' | (b' | c')) <;> rfl
      rw [hsub, Matrix.det_submatrix_equiv_self]
    rw [hdet1, hdet2]
  have hmi_XZ : mutualInfoRV U₀ W₀ μ =
      ENNReal.ofReal (2⁻¹ * Real.log
        (((R.submatrix fX fX).det * (covBlockY R).det) / (covBlockYX R).det)) := by
    have hU₀ : U₀ = fun z ↦ WithLp.toLp 2 fun a ↦ z (fX a) := rfl
    have hW₀ : W₀ = fun z ↦ WithLp.toLp 2 fun c ↦ z (fZ c) := rfl
    rw [hU₀, hW₀, mutualInfoRV_coord_blocks hR fX fZ hfXZ]
    have hdet : (R.submatrix (Sum.elim fX fZ) (Sum.elim fX fZ)).det = (covBlockYX R).det := by
      have hsub : R.submatrix (Sum.elim fX fZ) (Sum.elim fX fZ) =
          (covBlockYX R).submatrix (Equiv.sumComm ιX ιZ) (Equiv.sumComm ιX ιZ) := by
        ext (a | c) (a' | c') <;> rfl
      rw [hsub, Matrix.det_submatrix_equiv_self]
    rw [hdet]
    rfl
  rw [hmi_XYZ, hmi_XZ] at hchain
  obtain ⟨hY, hYX, hYZ⟩ := posDef_covBlocks hR
  have hX_pd : (R.submatrix fX fX).PosDef :=
    hR.submatrix (Sum.inr_injective.comp Sum.inl_injective)
  have hdiff : (2⁻¹ * Real.log (((R.submatrix fX fX).det * (covBlockYZ R).det) / R.det)) -
      (2⁻¹ * Real.log (((R.submatrix fX fX).det * (covBlockY R).det) / (covBlockYX R).det)) =
      gaussianCondMutualInfo R := by
    rw [gaussianCondMutualInfo_def,
      Real.log_div (mul_pos hX_pd.det_pos hYZ.det_pos).ne' hR.det_pos.ne',
      Real.log_mul hX_pd.det_pos.ne' hYZ.det_pos.ne',
      Real.log_div (mul_pos hX_pd.det_pos hY.det_pos).ne' hYX.det_pos.ne',
      Real.log_mul hX_pd.det_pos.ne' hY.det_pos.ne']
    ring
  have hnonneg_cmi : 0 ≤ gaussianCondMutualInfo R := gaussianCondMutualInfo_nonneg hR
  have hfischer : (covBlockYX R).det ≤ (R.submatrix fX fX).det * (covBlockY R).det := by
    let M : Matrix (ιX ⊕ ιZ) (ιX ⊕ ιZ) ℝ :=
      Matrix.fromBlocks (R.submatrix fX fX) (R.submatrix fX fZ)
        (R.submatrix fX fZ)ᴴ (covBlockY R)
    have hM_eq : M = (covBlockYX R).submatrix (Equiv.sumComm ιX ιZ) (Equiv.sumComm ιX ιZ) := by
      ext (a | c) (a' | c') <;> simp [M, fX, fZ, covBlockY_def, covBlockYX_def]
      simpa using (hR.isHermitian.apply _ _).symm
    have hM_psd : M.PosSemidef := by
      rw [hM_eq]
      exact hYX.posSemidef.submatrix _
    have hdetM : M.det = (covBlockYX R).det := by
      rw [hM_eq, Matrix.det_submatrix_equiv_self]
    exact hdetM ▸ hM_psd.det_fromBlocks_le
  have hnonneg_B : 0 ≤ 2⁻¹ * Real.log
      (((R.submatrix fX fX).det * (covBlockY R).det) / (covBlockYX R).det) := by
    refine mul_nonneg (by norm_num) (Real.log_nonneg ?_)
    exact (one_le_div hYX.det_pos).mpr hfischer
  have hsum_eq : ENNReal.ofReal
      (2⁻¹ * Real.log (((R.submatrix fX fX).det * (covBlockY R).det) / (covBlockYX R).det) +
        gaussianCondMutualInfo R) =
      ENNReal.ofReal
        (2⁻¹ * Real.log (((R.submatrix fX fX).det * (covBlockY R).det) / (covBlockYX R).det)) +
      condMutualInfoRV U₀ V₀ W₀ μ := by
    have harg : 2⁻¹ * Real.log
        (((R.submatrix fX fX).det * (covBlockY R).det) / (covBlockYX R).det) +
        gaussianCondMutualInfo R =
        2⁻¹ * Real.log (((R.submatrix fX fX).det * (covBlockYZ R).det) / R.det) := by
      linarith [hdiff]
    rw [harg]
    exact hchain
  rw [ENNReal.ofReal_add hnonneg_B hnonneg_cmi] at hsum_eq
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp hsum_eq.symm

/-- **Lemma 1 Part 2 (`\label{eq:cmi_entropies_gaussian}`, Gaussian InfoMat identity)**:
if the joint length-`m` process `(X^m, Y^m)` has centered multivariate Gaussian law
`multivariateGaussian 0 K` with positive-definite covariance matrix `K`, then every entry of
`infoMat X Y P` equals `ENNReal.ofReal (gaussianInfoMatEntry K i j)`. -/
theorem infoMat_eq_ofReal_gaussianInfoMat {Ω : Type*} [MeasurableSpace Ω]
    {m dx dy : ℕ}
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin dx)}
    {Y : Fin m → Ω → EuclideanSpace ℝ (Fin dy)}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K : Matrix ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ℝ}
    (hK : K.PosDef)
    (hLaw : HasLaw (fun ω ↦ packJointTraj (fun t ↦ X t ω) (fun s ↦ Y s ω))
      (multivariateGaussian 0 K) P)
    (i j : Fin m) :
    infoMat X Y P i j = ENNReal.ofReal (gaussianInfoMatEntry K i j) := by
  let emb : ((Fin i.1 × Fin dx) ⊕ (Fin j.1 × Fin dy)) ⊕ (Fin dx ⊕ Fin dy) →
      (Fin m × Fin dx) ⊕ (Fin m × Fin dy) :=
    fun u ↦ Sum.map (Prod.map (Fin.castLE (by omega)) id) (Prod.map (Fin.castLE (by omega)) id)
      (infoMatBlockEquiv i j u)
  let Z_vec : Ω →
      EuclideanSpace ℝ (((Fin i.1 × Fin dx) ⊕ (Fin j.1 × Fin dy)) ⊕ (Fin dx ⊕ Fin dy)) :=
    fun ω ↦ WithLp.toLp 2 fun u ↦ packJointTraj (fun t ↦ X t ω) (fun s ↦ Y s ω) (emb u)
  have hZ_meas : AEMeasurable Z_vec P := by
    have hcomp : Z_vec =
        (fun z : EuclideanSpace ℝ ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ↦
          WithLp.toLp 2 fun u ↦ z (emb u)) ∘
          fun ω ↦ packJointTraj (fun t ↦ X t ω) (fun s ↦ Y s ω) := rfl
    rw [hcomp]
    exact (Continuous.measurable (by fun_prop)).comp_aemeasurable hLaw.aemeasurable
  have hZ_map : P.map Z_vec =
      multivariateGaussian 0
        ((prefixCovSubmatrix K (i.1 + 1) (j.1 + 1)).submatrix
          (infoMatBlockEquiv i j) (infoMatBlockEquiv i j)) := by
    have hcomp : Z_vec =
        (fun z : EuclideanSpace ℝ ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ↦
          WithLp.toLp 2 fun u ↦ z (emb u)) ∘
          fun ω ↦ packJointTraj (fun t ↦ X t ω) (fun s ↦ Y s ω) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hLaw.aemeasurable,
      hLaw.map_eq, map_comp_multivariateGaussian 0 hK.posSemidef emb,
      show (WithLp.toLp 2 fun u ↦ (0 : EuclideanSpace ℝ ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)))
        (emb u)) = 0 by ext; rfl]
    have hmat_eq : K.submatrix emb emb =
        (prefixCovSubmatrix K (i.1 + 1) (j.1 + 1)).submatrix
          (infoMatBlockEquiv i j) (infoMatBlockEquiv i j) := by
      ext u v
      simp only [Matrix.submatrix_apply, prefixCovSubmatrix_apply, emb]
    rw [hmat_eq]
  let eZ : (Fin (min i.1 m) → EuclideanSpace ℝ (Fin dx)) ×
      (Fin (min j.1 m) → EuclideanSpace ℝ (Fin dy)) ≃ᵐ
      EuclideanSpace ℝ ((Fin i.1 × Fin dx) ⊕ (Fin j.1 × Fin dy)) :=
    { toEquiv :=
        { toFun := fun p ↦ WithLp.toLp 2 fun c ↦ match c with
            | Sum.inl ⟨t, a⟩ => p.1 ⟨t.1, Nat.lt_min.mpr ⟨t.2, lt_trans t.2 i.2⟩⟩ a
            | Sum.inr ⟨s, b⟩ => p.2 ⟨s.1, Nat.lt_min.mpr ⟨s.2, lt_trans s.2 j.2⟩⟩ b
          invFun := fun w ↦
            (fun t ↦ WithLp.toLp 2 fun a ↦
                w (Sum.inl ⟨⟨t.1, Nat.lt_of_lt_of_le t.2 (Nat.min_le_left _ _)⟩, a⟩),
              fun s ↦ WithLp.toLp 2 fun b ↦
                w (Sum.inr ⟨⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.min_le_left _ _)⟩, b⟩))
          left_inv := by
            rintro ⟨px, py⟩
            ext1 <;> rfl
          right_inv := by
            intro w
            ext (⟨t, a⟩ | ⟨s, b⟩) <;> rfl }
      measurable_toFun := by
        refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr ?_)
        rintro (⟨t, a⟩ | ⟨s, b⟩) <;> fun_prop
      measurable_invFun := by
        refine Measurable.prodMk
          (measurable_pi_iff.mpr fun t ↦ (WithLp.measurable_toLp 2 _).comp
            (measurable_pi_iff.mpr fun a ↦ by fun_prop))
          (measurable_pi_iff.mpr fun s ↦ (WithLp.measurable_toLp 2 _).comp
            (measurable_pi_iff.mpr fun b ↦ by fun_prop)) }
  let U₀ : EuclideanSpace ℝ (((Fin i.1 × Fin dx) ⊕ (Fin j.1 × Fin dy)) ⊕ (Fin dx ⊕ Fin dy)) →
      EuclideanSpace ℝ (Fin dx) :=
    fun z ↦ WithLp.toLp 2 fun a ↦ z (Sum.inr (Sum.inl a))
  let V₀ : EuclideanSpace ℝ (((Fin i.1 × Fin dx) ⊕ (Fin j.1 × Fin dy)) ⊕ (Fin dx ⊕ Fin dy)) →
      EuclideanSpace ℝ (Fin dy) :=
    fun z ↦ WithLp.toLp 2 fun b ↦ z (Sum.inr (Sum.inr b))
  let W₀ : EuclideanSpace ℝ (((Fin i.1 × Fin dx) ⊕ (Fin j.1 × Fin dy)) ⊕ (Fin dx ⊕ Fin dy)) →
      EuclideanSpace ℝ ((Fin i.1 × Fin dx) ⊕ (Fin j.1 × Fin dy)) :=
    fun z ↦ WithLp.toLp 2 fun c ↦ z (Sum.inl c)
  have hXi : X i = U₀ ∘ Z_vec := by
    ext ω a
    rfl
  have hYj : Y j = V₀ ∘ Z_vec := by
    ext ω b
    rfl
  have heZ_comp : (eZ ∘ fun ω ↦ (seqPrefix X i.1 ω, seqPrefix Y j.1 ω)) = W₀ ∘ Z_vec := by
    ext ω (⟨t, a⟩ | ⟨s, b⟩)
    · change (seqPrefix X i.1 ω ⟨t.1, Nat.lt_min.mpr ⟨t.2, lt_trans t.2 i.2⟩⟩) a =
        packJointTraj (fun r ↦ X r ω) (fun s ↦ Y s ω)
          (Sum.inl ⟨Fin.castLE (by omega) t.castSucc, a⟩)
      rw [seqPrefix_apply, packJointTraj_inl]
      rfl
    · change (seqPrefix Y j.1 ω ⟨s.1, Nat.lt_min.mpr ⟨s.2, lt_trans s.2 j.2⟩⟩) b =
        packJointTraj (fun r ↦ X r ω) (fun s ↦ Y s ω)
          (Sum.inr ⟨Fin.castLE (by omega) s.castSucc, b⟩)
      rw [seqPrefix_apply, packJointTraj_inr]
      rfl
  have hX_meas : ∀ t, AEMeasurable (X t) P := fun t ↦ by
    have hcomp : X t =
        (fun z : EuclideanSpace ℝ ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ↦
          WithLp.toLp 2 fun a ↦ z (Sum.inl ⟨t, a⟩)) ∘
          fun ω ↦ packJointTraj (fun r ↦ X r ω) (fun s ↦ Y s ω) := by
      ext ω a
      rfl
    rw [hcomp]
    exact (Continuous.measurable (by fun_prop)).comp_aemeasurable hLaw.aemeasurable
  have hY_meas : ∀ s, AEMeasurable (Y s) P := fun s ↦ by
    have hcomp : Y s =
        (fun z : EuclideanSpace ℝ ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ↦
          WithLp.toLp 2 fun b ↦ z (Sum.inr ⟨s, b⟩)) ∘
          fun ω ↦ packJointTraj (fun r ↦ X r ω) (fun s' ↦ Y s' ω) := by
      ext ω b
      rfl
    rw [hcomp]
    exact (Continuous.measurable (by fun_prop)).comp_aemeasurable hLaw.aemeasurable
  rw [infoMat_apply, gaussianInfoMatEntry_eq_gaussianCondMutualInfo hK i j,
    ← InformationTheory.condMutualInfoRV_comp_cond_equiv eZ (hX_meas i) (hY_meas j)
      ((aemeasurable_seqPrefix hX_meas i.1).prodMk (aemeasurable_seqPrefix hY_meas j.1)),
    heZ_comp, hXi, hYj]
  have hpush : condMutualInfoRV (U₀ ∘ Z_vec) (V₀ ∘ Z_vec) (W₀ ∘ Z_vec) P =
      condMutualInfoRV U₀ V₀ W₀ (P.map Z_vec) := by
    rw [condMutualInfoRV_def, condMutualInfoRV_def]
    have hmap_triple :
        P.map (fun ω ↦ ((W₀ ∘ Z_vec) ω, ((U₀ ∘ Z_vec) ω, (V₀ ∘ Z_vec) ω))) =
          (P.map Z_vec).map (fun z ↦ (W₀ z, (U₀ z, V₀ z))) := by
      rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ_meas]
      rfl
    simp only [hmap_triple]
  rw [hpush]
  simp only [hZ_map]
  exact condMutualInfoRV_gaussian_blocks
    ((posDef_prefixCovSubmatrix hK (i.1 + 1) (j.1 + 1)).submatrix
      (infoMatBlockEquiv i j).injective)

end GaussianInfoMatClosedForm

/-! ### Section 3: Algorithm 1 Sample Covariance Estimator & Strong Consistency -/

section SampleCovarianceEstimator

/-- **Sample joint covariance matrix** $\hat{\mathbf{K}} = \frac{1}{N} \sum_{l=1}^N
(x_l^m, y_l^m)(x_l^m, y_l^m)^\top$ computed from `N` centered length-`m` trajectories
(`ISIT.tex:314-315, 334`, Algorithm 1). -/
noncomputable def sampleJointCovMatrix {N m dx dy : ℕ}
    (x : Fin N → Fin m → EuclideanSpace ℝ (Fin dx))
    (y : Fin N → Fin m → EuclideanSpace ℝ (Fin dy)) :
    Matrix ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ℝ :=
  (N : ℝ)⁻¹ • ∑ r : Fin N,
    Matrix.of fun u v ↦ packJointTraj (x r) (y r) u * packJointTraj (x r) (y r) v

/-- Definitional unfolding of `sampleJointCovMatrix`. -/
theorem sampleJointCovMatrix_def {N m dx dy : ℕ}
    (x : Fin N → Fin m → EuclideanSpace ℝ (Fin dx))
    (y : Fin N → Fin m → EuclideanSpace ℝ (Fin dy)) :
    sampleJointCovMatrix x y = (N : ℝ)⁻¹ • ∑ r : Fin N,
      Matrix.of fun u v ↦ packJointTraj (x r) (y r) u * packJointTraj (x r) (y r) v := by rfl

/-- Entrywise evaluation of `sampleJointCovMatrix`. -/
@[simp]
theorem sampleJointCovMatrix_apply {N m dx dy : ℕ}
    (x : Fin N → Fin m → EuclideanSpace ℝ (Fin dx))
    (y : Fin N → Fin m → EuclideanSpace ℝ (Fin dy))
    (u v : (Fin m × Fin dx) ⊕ (Fin m × Fin dy)) :
    sampleJointCovMatrix x y u v =
      (N : ℝ)⁻¹ * ∑ r : Fin N, packJointTraj (x r) (y r) u * packJointTraj (x r) (y r) v := by
  simp [sampleJointCovMatrix_def, Matrix.sum_apply]

/-- `sampleJointCovMatrix x y` is always positive semidefinite. -/
theorem sampleJointCovMatrix_posSemidef {N m dx dy : ℕ}
    (x : Fin N → Fin m → EuclideanSpace ℝ (Fin dx))
    (y : Fin N → Fin m → EuclideanSpace ℝ (Fin dy)) :
    (sampleJointCovMatrix x y).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext u v
    simp [mul_comm]
  · intro w
    have hquad : star w ⬝ᵥ (sampleJointCovMatrix x y) *ᵥ w =
        (N : ℝ)⁻¹ * ∑ r : Fin N, (∑ u, w u * packJointTraj (x r) (y r) u) ^ 2 := by
      simp only [sampleJointCovMatrix_apply, dotProduct, Matrix.mulVec, star_trivial,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2
        ext v
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      ring
    rw [hquad]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Index bound `r * m + t < n` for block `r : Fin (n / m)` and offset `t : Fin m`. -/
theorem block_index_lt {n m : ℕ} (r : Fin (n / m)) (t : Fin m) :
    r.1 * m + t.1 < n := by
  have h1 : (r.1 + 1) * m ≤ (n / m) * m := Nat.mul_le_mul_right m r.2
  have h2 : (n / m) * m ≤ n := Nat.div_mul_le_self n m
  have h3 : r.1 * m + t.1 < (r.1 + 1) * m := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left t.2 (r.1 * m)
  exact lt_of_lt_of_le h3 (le_trans h1 h2)

/-- Divide a length-`n` sequence `x` into `N = n / m` non-overlapping length-`m` blocks
(`ISIT.tex:315, 330-333`). -/
def blockPartitionX {n dx : ℕ} (m : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin dx)) :
    Fin (n / m) → Fin m → EuclideanSpace ℝ (Fin dx) :=
  fun r t ↦ x ⟨r.1 * m + t.1, block_index_lt r t⟩

/-- Pointwise evaluation of `blockPartitionX`. -/
@[simp]
theorem blockPartitionX_apply {n dx : ℕ} (m : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin dx))
    (r : Fin (n / m)) (t : Fin m) :
    blockPartitionX m x r t = x ⟨r.1 * m + t.1, block_index_lt r t⟩ := by rfl

/-- Divide a length-`n` sequence `y` into `N = n / m` non-overlapping length-`m` blocks
(`ISIT.tex:315, 330-333`). -/
def blockPartitionY {n dy : ℕ} (m : ℕ) (y : Fin n → EuclideanSpace ℝ (Fin dy)) :
    Fin (n / m) → Fin m → EuclideanSpace ℝ (Fin dy) :=
  fun r t ↦ y ⟨r.1 * m + t.1, block_index_lt r t⟩

/-- Pointwise evaluation of `blockPartitionY`. -/
@[simp]
theorem blockPartitionY_apply {n dy : ℕ} (m : ℕ) (y : Fin n → EuclideanSpace ℝ (Fin dy))
    (r : Fin (n / m)) (t : Fin m) :
    blockPartitionY m y r t = y ⟨r.1 * m + t.1, block_index_lt r t⟩ := by rfl

/-- **Gaussian InfoMat estimator** $\hat{\mathrm{I}}_G$ (Algorithm 1,
`ISIT.tex:320-339`): evaluates `gaussianInfoMat` at the sample joint covariance matrix
`sampleJointCovMatrix x y`. -/
noncomputable def gaussianInfoMatEstimator {N m dx dy : ℕ}
    (x : Fin N → Fin m → EuclideanSpace ℝ (Fin dx))
    (y : Fin N → Fin m → EuclideanSpace ℝ (Fin dy)) : Matrix (Fin m) (Fin m) ℝ :=
  gaussianInfoMat (sampleJointCovMatrix x y)

/-- Definitional unfolding of `gaussianInfoMatEstimator`. -/
theorem gaussianInfoMatEstimator_def {N m dx dy : ℕ}
    (x : Fin N → Fin m → EuclideanSpace ℝ (Fin dx))
    (y : Fin N → Fin m → EuclideanSpace ℝ (Fin dy)) :
    gaussianInfoMatEstimator x y = gaussianInfoMat (sampleJointCovMatrix x y) := by rfl

/-- Entrywise evaluation of `gaussianInfoMatEstimator`. -/
@[simp]
theorem gaussianInfoMatEstimator_apply {N m dx dy : ℕ}
    (x : Fin N → Fin m → EuclideanSpace ℝ (Fin dx))
    (y : Fin N → Fin m → EuclideanSpace ℝ (Fin dy)) (i j : Fin m) :
    gaussianInfoMatEstimator x y i j = gaussianInfoMatEntry (sampleJointCovMatrix x y) i j := by rfl

/-- **Gaussian InfoMat estimator from a single length-`n` stream** (Algorithm 1,
`ISIT.tex:323-337`): partitions `(x, y)` into `N = n / m` blocks of
length `m` and applies `gaussianInfoMatEstimator`. -/
noncomputable def gaussianInfoMatEstimatorFromSeq {n dx dy : ℕ} (m : ℕ)
    (x : Fin n → EuclideanSpace ℝ (Fin dx)) (y : Fin n → EuclideanSpace ℝ (Fin dy)) :
    Matrix (Fin m) (Fin m) ℝ :=
  gaussianInfoMatEstimator (blockPartitionX m x) (blockPartitionY m y)

/-- Definitional unfolding of `gaussianInfoMatEstimatorFromSeq`. -/
theorem gaussianInfoMatEstimatorFromSeq_def {n dx dy : ℕ} (m : ℕ)
    (x : Fin n → EuclideanSpace ℝ (Fin dx)) (y : Fin n → EuclideanSpace ℝ (Fin dy)) :
    gaussianInfoMatEstimatorFromSeq m x y =
      gaussianInfoMatEstimator (blockPartitionX m x) (blockPartitionY m y) := by rfl

/-- Entrywise evaluation of `gaussianInfoMatEstimatorFromSeq`. -/
@[simp]
theorem gaussianInfoMatEstimatorFromSeq_apply {n dx dy : ℕ} (m : ℕ)
    (x : Fin n → EuclideanSpace ℝ (Fin dx)) (y : Fin n → EuclideanSpace ℝ (Fin dy))
    (i j : Fin m) :
    gaussianInfoMatEstimatorFromSeq m x y i j =
      gaussianInfoMatEstimator (blockPartitionX m x) (blockPartitionY m y) i j := by rfl

/-- Every entry of `gaussianInfoMatEstimator x y` is nonnegative when `sampleJointCovMatrix x y` is
positive definite. -/
theorem gaussianInfoMatEstimator_nonneg {N m dx dy : ℕ}
    {x : Fin N → Fin m → EuclideanSpace ℝ (Fin dx)}
    {y : Fin N → Fin m → EuclideanSpace ℝ (Fin dy)}
    (hPos : (sampleJointCovMatrix x y).PosDef) (i j : Fin m) :
    0 ≤ gaussianInfoMatEstimator x y i j :=
  gaussianInfoMatEntry_nonneg hPos i j

private lemma continuousAt_gaussianInfoMatEntry {m dx dy : ℕ}
    {K : Matrix ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ℝ}
    (hK : K.PosDef) (i j : Fin m) :
    ContinuousAt (fun S ↦ gaussianInfoMatEntry S i j) K := by
  have h1 := posDef_prefixCovSubmatrix hK (i.1 + 1) j.1
  have h2 := posDef_prefixCovSubmatrix hK i.1 (j.1 + 1)
  have h3 := posDef_prefixCovSubmatrix hK i.1 j.1
  have h4 := posDef_prefixCovSubmatrix hK (i.1 + 1) (j.1 + 1)
  have hdet_cont : ∀ (r s : ℕ) (hr : r ≤ m) (hs : s ≤ m),
      Continuous fun S : Matrix ((Fin m × Fin dx) ⊕ (Fin m × Fin dy))
        ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ℝ ↦
        (prefixCovSubmatrix S r s hr hs).det := fun r s hr hs ↦
    Continuous.matrix_det (continuous_matrix fun u v ↦ continuous_apply_apply _ _)
  have hnum : ContinuousAt
      (fun S ↦ (prefixCovSubmatrix S (i.1 + 1) j.1).det *
        (prefixCovSubmatrix S i.1 (j.1 + 1)).det) K :=
    (hdet_cont (i.1 + 1) j.1 (by omega) (by omega)).continuousAt.mul
      (hdet_cont i.1 (j.1 + 1) (by omega) (by omega)).continuousAt
  have hden : ContinuousAt
      (fun S ↦ (prefixCovSubmatrix S i.1 j.1).det *
        (prefixCovSubmatrix S (i.1 + 1) (j.1 + 1)).det) K :=
    (hdet_cont i.1 j.1 (by omega) (by omega)).continuousAt.mul
      (hdet_cont (i.1 + 1) (j.1 + 1) (by omega) (by omega)).continuousAt
  have hden_ne : (prefixCovSubmatrix K i.1 j.1).det *
      (prefixCovSubmatrix K (i.1 + 1) (j.1 + 1)).det ≠ 0 :=
    (mul_pos h3.det_pos h4.det_pos).ne'
  have hratio_ne :
      ((prefixCovSubmatrix K (i.1 + 1) j.1).det * (prefixCovSubmatrix K i.1 (j.1 + 1)).det) /
      ((prefixCovSubmatrix K i.1 j.1).det * (prefixCovSubmatrix K (i.1 + 1) (j.1 + 1)).det) ≠ 0 :=
    (div_pos (mul_pos h1.det_pos h2.det_pos) (mul_pos h3.det_pos h4.det_pos)).ne'
  exact ((hnum.div hden hden_ne).log hratio_ne).const_mul 2⁻¹

/-- **Almost-sure strong consistency of Algorithm 1**:
for an i.i.d. sequence of centered jointly Gaussian trajectories `(X_r, Y_r)` with
positive-definite covariance `K`, the sample Gaussian InfoMat estimator
`gaussianInfoMatEstimator (fun r : Fin N ↦ X r.1 ω) (fun r : Fin N ↦ Y r.1 ω) i j` converges
almost surely to `gaussianInfoMatEntry K i j` as `N → ∞`. -/
theorem tendsto_gaussianInfoMatEstimator_ae {Ω : Type*} [MeasurableSpace Ω]
    {m dx dy : ℕ}
    {X : ℕ → Ω → Fin m → EuclideanSpace ℝ (Fin dx)}
    {Y : ℕ → Ω → Fin m → EuclideanSpace ℝ (Fin dy)}
    {P : Measure Ω}
    {K : Matrix ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ℝ}
    (hK : K.PosDef)
    (hindep : iIndepFun (fun r ω ↦ packJointTraj (X r ω) (Y r ω)) P)
    (hlaw : ∀ r : ℕ, HasLaw (fun ω ↦ packJointTraj (X r ω) (Y r ω)) (multivariateGaussian 0 K) P)
    (i j : Fin m) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N ↦ gaussianInfoMatEstimator (fun r : Fin N ↦ X r.1 ω) (fun r : Fin N ↦ Y r.1 ω) i j)
      atTop (𝓝 (gaussianInfoMatEntry K i j)) := by
  let Z : ℕ → Ω → EuclideanSpace ℝ ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) :=
    fun r ω ↦ packJointTraj (X r ω) (Y r ω)
  have hcoord_memLp : ∀ u,
      MemLp (fun z : EuclideanSpace ℝ ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ↦ z u)
        2 (multivariateGaussian 0 K) := fun u ↦ by
    simpa only [EuclideanSpace.coe_proj] using
      IsGaussian.memLp_dual (multivariateGaussian 0 K) (EuclideanSpace.proj u) 2 (by simp)
  have hentry_ae : ∀ u v, ∀ᵐ ω ∂P, Tendsto
      (fun N ↦ sampleJointCovMatrix (fun r : Fin N ↦ X r.1 ω) (fun r : Fin N ↦ Y r.1 ω) u v)
      atTop (𝓝 (K u v)) := by
    intro u v
    let φuv : EuclideanSpace ℝ ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) → ℝ :=
      fun z ↦ z u * z v
    have hφuv_cont : Continuous φuv := by fun_prop
    let Muv : ℕ → Ω → ℝ := fun r ω ↦ φuv (Z r ω)
    have hM0_int : Integrable (Muv 0) P := by
      have hint_g : Integrable φuv (multivariateGaussian 0 K) :=
        (hcoord_memLp u).integrable_mul (hcoord_memLp v)
      rw [← (hlaw 0).map_eq] at hint_g
      exact (integrable_map_measure hφuv_cont.aestronglyMeasurable (hlaw 0).aemeasurable).mp hint_g
    have hM_indep : Pairwise fun r s ↦ Muv r ⟂ᵢ[P] Muv s := fun r s hrs ↦
      (hindep.indepFun hrs).comp hφuv_cont.measurable hφuv_cont.measurable
    have hM_ident : ∀ r, IdentDistrib (Muv r) (Muv 0) P P := fun r ↦
      IdentDistrib.comp ⟨(hlaw r).aemeasurable, (hlaw 0).aemeasurable,
        (hlaw r).map_eq.trans (hlaw 0).map_eq.symm⟩ hφuv_cont.measurable
    have hM_exp : P[Muv 0] = K u v := by
      change ∫ ω, φuv (Z 0 ω) ∂P = K u v
      rw [← integral_map (hlaw 0).aemeasurable hφuv_cont.aestronglyMeasurable, (hlaw 0).map_eq]
      have hcov := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ _))
        hK.posSemidef u v
      rw [covariance_eq_sub (hcoord_memLp u) (hcoord_memLp v),
        integral_eval_multivariateGaussian 0 K u,
        integral_eval_multivariateGaussian 0 K v] at hcov
      simp only [PiLp.zero_apply, zero_mul, sub_zero] at hcov
      exact hcov
    have hslln := strong_law_ae Muv hM0_int hM_indep hM_ident
    filter_upwards [hslln] with ω hω
    rw [hM_exp] at hω
    have hsample_eq :
        (fun N : ℕ ↦ sampleJointCovMatrix (fun r : Fin N ↦ X r.1 ω) (fun r : Fin N ↦ Y r.1 ω) u v) =
          fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ r ∈ Finset.range N, Muv r ω := by
      ext N
      simp only [sampleJointCovMatrix_apply, smul_eq_mul, Muv, φuv, Z]
      congr 1
      exact Fin.sum_univ_eq_sum_range (fun r ↦ packJointTraj (X r ω) (Y r ω) u *
        packJointTraj (X r ω) (Y r ω) v) N
    rwa [hsample_eq]
  have hall_ae : ∀ᵐ ω ∂P, ∀ u v, Tendsto
      (fun N ↦ sampleJointCovMatrix (fun r : Fin N ↦ X r.1 ω) (fun r : Fin N ↦ Y r.1 ω) u v)
      atTop (𝓝 (K u v)) :=
    ae_all_iff.mpr fun u ↦ ae_all_iff.mpr fun v ↦ hentry_ae u v
  filter_upwards [hall_ae] with ω hω
  have hcov_tendsto : Tendsto
      (fun N ↦ sampleJointCovMatrix (fun r : Fin N ↦ X r.1 ω) (fun r : Fin N ↦ Y r.1 ω))
      atTop (𝓝 K) :=
    tendsto_pi_nhds.mpr fun u ↦ tendsto_pi_nhds.mpr fun v ↦ hω u v
  exact (continuousAt_gaussianInfoMatEntry hK i j).tendsto.comp hcov_tendsto

end SampleCovarianceEstimator

end Papers.arxiv_2405_16463
