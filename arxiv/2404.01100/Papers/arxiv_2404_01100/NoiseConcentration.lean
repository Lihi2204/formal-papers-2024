module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Tsiamis, Mohamed Abdalmoaty, Roy
   S. Smith, John Lygeros, "Finite Sample Frequency Domain Identification", arXiv:2404.01100
   (v2), https://arxiv.org/abs/2404.01100. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Cover
public import Papers.arxiv_2404_01100.SemiInfiniteHansonWright

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Sphere Covering, Real-Lifted Convolution Operator, and Noise Concentration

Formalizes the concentration of the frequency-domain filtered noise matrix $V_k$ around
$\sqrt{\mathrm{tr}(\Phi_{v,N}(k))}$ under standard Lean axioms:

1. **Hermitian operator norm on an $\varepsilon$-net**: bounds the $\ell^2$ operator norm of a
   complex Hermitian matrix by $(1 - 2\varepsilon)^{-1}$ times the maximum quadratic form over a
   finite $\varepsilon$-net of the complex unit sphere (`l2_opNorm_hermitian_le_of_isCover_sphere`)
   and derives the corresponding union-bound tail estimate (`measureReal_l2_opNorm_hermitian_ge_le`)
   with covering-number bound $(1 + 2 / \varepsilon)^{2d}$.
2. **Elementary modulus inequality**: proves $\max\{s, s^2\} \le |z^2 - 1|$ whenever $z, s \ge 0$
   and $s \le |z - 1|$ (`abs_sq_sub_one_ge_max`).
3. **Real-lifted DFT-convolution operator**: groups the multi-experiment white-noise innovations
   into `groupedNoise`, constructs the Hilbert–Schmidt operator `noiseLiftOp` into
   $\mathbb{R}^{2 d_y}$, and establishes the almost-sure quadratic-form identity
   (`semiInfiniteExt_noiseLiftOp_ae_eq`), exact Frobenius-norm trace formula
   (`sq_hilbertSchmidtNorm_noiseLiftOp`), and operator-norm upper bound
   (`l2_opNorm_noiseLiftOp_le`).
4. **Noise concentration**: combines the elementary modulus inequality, the $\varepsilon = 1/4$
   sphere-covering reduction on $V_k^* V_k - \mathrm{tr}(\Phi_{v,N}(k)) I_{d_u}$, and the
   semi-infinite Hanson–Wright inequality to prove `noise_concentration` with the exact literal
   paper constants $9^{2 d_u} \cdot 2$ and $1 / 144$.

## Main declarations

* `Papers.«arxiv-2404.01100».l2_opNorm_hermitian_le_of_isCover_sphere`,
  `Papers.«arxiv-2404.01100».measureReal_l2_opNorm_hermitian_ge_le`.
* `Papers.«arxiv-2404.01100».abs_sq_sub_one_ge_max`.
* `Papers.«arxiv-2404.01100».groupedNoise`, `Papers.«arxiv-2404.01100».noiseLiftOp`,
  `Papers.«arxiv-2404.01100».noiseLiftOp_hilbertSchmidtEnergy_ne_top`,
  `Papers.«arxiv-2404.01100».semiInfiniteExt_noiseLiftOp_ae_eq`,
  `Papers.«arxiv-2404.01100».sq_hilbertSchmidtNorm_noiseLiftOp`,
  `Papers.«arxiv-2404.01100».l2_opNorm_noiseLiftOp_le`.
* `Papers.«arxiv-2404.01100».noise_concentration`.

## Source correspondence

From `arXiv:2404.01100v2` (`sections/analysis.tex`, `sections/appendix.tex`):

* `\label{lem:operator_norm_covering}`: `l2_opNorm_hermitian_le_of_isCover_sphere`,
  `measureReal_l2_opNorm_hermitian_ge_le`.
* `\label{lem:elementary_inequality}`: `abs_sq_sub_one_ge_max`.
* `\label{eq:lifted_space_norm}`, `\label{eq:forbenius_mathcal_A}`,
  `\label{eq:opnorm_mathcal_A}`: `groupedNoise`, `noiseLiftOp`,
  `noiseLiftOp_hilbertSchmidtEnergy_ne_top`, `semiInfiniteExt_noiseLiftOp_ae_eq`,
  `sq_hilbertSchmidtNorm_noiseLiftOp`, `l2_opNorm_noiseLiftOp_le`.
* `\label{lem:noise_concentration}`: `noise_concentration`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_01100

/-! ### 1. Operator Norm on an $\varepsilon$-Net -/

section SphereCover

private lemma star_dotProduct_mulVec_eq_inner {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) (x y : EuclideanSpace ℂ (Fin d)) :
    star x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) = ⟪x, A.toEuclideanLin y⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

private lemma norm_star_dotProduct_mulVec_le {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) (x y : EuclideanSpace ℂ (Fin d)) :
    ‖star x.ofLp ⬝ᵥ (A *ᵥ y.ofLp)‖ ≤ ‖A‖ * ‖x‖ * ‖y‖ := by
  rw [star_dotProduct_mulVec_eq_inner]
  calc ‖⟪x, A.toEuclideanLin y⟫_ℂ‖
      ≤ ‖x‖ * ‖A.toEuclideanLin y‖ := norm_inner_le_norm x (A.toEuclideanLin y)
    _ ≤ ‖x‖ * (‖A‖ * ‖y‖) := mul_le_mul_of_nonneg_left (A.l2_opNorm_mulVec y) (norm_nonneg x)
    _ = ‖A‖ * ‖x‖ * ‖y‖ := by ring

private lemma exists_mem_isCover_sphere_quadForm_ge {d : ℕ} (hd : 0 < d)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    {ε : ℝ} (hε0 : 0 < ε)
    {𝒩 : Finset (EuclideanSpace ℂ (Fin d))}
    (h𝒩_sub : (𝒩 : Set (EuclideanSpace ℂ (Fin d))) ⊆ Metric.sphere 0 1)
    (h𝒩_cov : Metric.IsCover ⟨ε, hε0.le⟩ (Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) 𝒩) :
    ∃ z ∈ 𝒩, (1 - 2 * ε) * ‖A‖ ≤ ‖star z.ofLp ⬝ᵥ (A *ᵥ z.ofLp)‖ := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' hne (fun i : Fin d ↦ ‖hA.eigenvalues i‖)
  have hnorm_eig : ‖hA.eigenvalues‖ = ‖hA.eigenvalues j‖ := by
    rw [Pi.norm_def]
    refine congrArg NNReal.toReal (le_antisymm (Finset.sup_le fun i _ ↦ ?_)
      (Finset.le_sup (f := fun i : Fin d ↦ ‖hA.eigenvalues i‖₊) (Finset.mem_univ j)))
    rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, ← hj]
    exact Finset.le_sup' (fun k : Fin d ↦ ‖hA.eigenvalues k‖) (Finset.mem_univ i)
  let x : EuclideanSpace ℂ (Fin d) := hA.eigenvectorBasis j
  have hx_norm : ‖x‖ = 1 := hA.eigenvectorBasis.orthonormal.1 j
  have hx_mem : x ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 := by simp [hx_norm]
  have hx_quad : ‖star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)‖ = ‖A‖ := by
    have hxx : star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) = (hA.eigenvalues j : ℂ) := by
      rw [hA.mulVec_eigenvectorBasis j, dotProduct_smul, Complex.real_smul, dotProduct_comm,
        ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K, hx_norm]
      simp
    rw [hxx, Complex.norm_real, hA.l2_opNorm_eq_norm_eigenvalues, hnorm_eig]
  have hx_cov := (Metric.isCover_iff_subset_iUnion_closedBall.mp h𝒩_cov) hx_mem
  simp only [Set.mem_iUnion, Finset.mem_coe, Metric.mem_closedBall] at hx_cov
  obtain ⟨z, hz_mem, hxz_dist⟩ := hx_cov
  have hz_norm : ‖z‖ = 1 := by simpa [Metric.mem_sphere] using h𝒩_sub hz_mem
  have hxz_norm : ‖x - z‖ ≤ ε := by
    rw [dist_eq_norm] at hxz_dist
    exact hxz_dist
  refine ⟨z, hz_mem, ?_⟩
  have hdiff_eq : star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) - star z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) =
      star (x - z).ofLp ⬝ᵥ (A *ᵥ x.ofLp) + star z.ofLp ⬝ᵥ (A *ᵥ (x - z).ofLp) := by
    simp only [WithLp.ofLp_sub, star_sub, sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub]
    ring
  have hterm1 : ‖star (x - z).ofLp ⬝ᵥ (A *ᵥ x.ofLp)‖ ≤ ε * ‖A‖ := by
    calc ‖star (x - z).ofLp ⬝ᵥ (A *ᵥ x.ofLp)‖
        ≤ ‖A‖ * ‖x - z‖ * ‖x‖ := norm_star_dotProduct_mulVec_le A (x - z) x
      _ = ‖x - z‖ * ‖A‖ := by rw [hx_norm]; ring
      _ ≤ ε * ‖A‖ := mul_le_mul_of_nonneg_right hxz_norm (norm_nonneg A)
  have hterm2 : ‖star z.ofLp ⬝ᵥ (A *ᵥ (x - z).ofLp)‖ ≤ ε * ‖A‖ := by
    calc ‖star z.ofLp ⬝ᵥ (A *ᵥ (x - z).ofLp)‖
        ≤ ‖A‖ * ‖z‖ * ‖x - z‖ := norm_star_dotProduct_mulVec_le A z (x - z)
      _ = ‖x - z‖ * ‖A‖ := by rw [hz_norm]; ring
      _ ≤ ε * ‖A‖ := mul_le_mul_of_nonneg_right hxz_norm (norm_nonneg A)
  have htri : ‖A‖ - ‖star z.ofLp ⬝ᵥ (A *ᵥ z.ofLp)‖ ≤ 2 * ε * ‖A‖ := by
    calc ‖A‖ - ‖star z.ofLp ⬝ᵥ (A *ᵥ z.ofLp)‖
        = ‖star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)‖ - ‖star z.ofLp ⬝ᵥ (A *ᵥ z.ofLp)‖ := by rw [hx_quad]
      _ ≤ ‖star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) - star z.ofLp ⬝ᵥ (A *ᵥ z.ofLp)‖ := norm_sub_norm_le _ _
      _ ≤ ‖star (x - z).ofLp ⬝ᵥ (A *ᵥ x.ofLp)‖ + ‖star z.ofLp ⬝ᵥ (A *ᵥ (x - z).ofLp)‖ := by
          rw [hdiff_eq]; exact norm_add_le _ _
      _ ≤ 2 * ε * ‖A‖ := by linarith
  linarith

/-- Variational $\varepsilon$-net bound on the $\ell^2$ operator norm of a complex Hermitian
matrix: for any $\varepsilon \in (0, 1/2)$ and finite $\varepsilon$-net $\mathcal{N}$ of the
complex unit sphere, $\|A\|_{\mathrm{op}} \le (1 - 2\varepsilon)^{-1} \sup_{z \in \mathcal{N}}
|z^* A z|$. -/
theorem l2_opNorm_hermitian_le_of_isCover_sphere {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2)
    {𝒩 : Finset (EuclideanSpace ℂ (Fin d))}
    (h𝒩_sub : (𝒩 : Set (EuclideanSpace ℂ (Fin d))) ⊆ Metric.sphere 0 1)
    (h𝒩_cov : Metric.IsCover (⟨ε, hε0.le⟩) (Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) 𝒩) :
    ‖A‖ ≤ (1 - 2 * ε)⁻¹ * ⨆ z ∈ 𝒩, ‖star z.ofLp ⬝ᵥ (A *ᵥ z.ofLp)‖ := by
  let f : EuclideanSpace ℂ (Fin d) → ℝ := fun w ↦ ‖star w.ofLp ⬝ᵥ (A *ᵥ w.ofLp)‖
  let g : EuclideanSpace ℂ (Fin d) → ℝ := fun w ↦ ⨆ (_ : w ∈ 𝒩), f w
  have hg_eval : ∀ w, g w = if w ∈ 𝒩 then f w else 0 := by
    intro w
    dsimp only [g]
    by_cases hw : w ∈ 𝒩
    · have hrange : Set.range (fun _ : w ∈ 𝒩 ↦ f w) = {f w} :=
        Set.ext fun y ↦ ⟨fun ⟨_, hy⟩ ↦ hy.symm, fun hy ↦ ⟨hw, hy.symm⟩⟩
      rw [ite_eq_left hw, iSup, hrange, csSup_singleton]
    · have hrange : Set.range (fun _ : w ∈ 𝒩 ↦ f w) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨h, _⟩ ↦ hw h
      rw [ite_eq_right hw, iSup, hrange, Real.sSup_empty]
  have hg_bdd : BddAbove (Set.range g) := by
    refine ⟨∑ w ∈ 𝒩, f w, ?_⟩
    rintro _ ⟨w, rfl⟩
    rw [hg_eval]
    split_ifs with hw
    · exact Finset.single_le_sum (f := f) (fun u _ ↦ norm_nonneg _) hw
    · exact Finset.sum_nonneg fun u _ ↦ norm_nonneg _
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hA0 : A = 0 := Subsingleton.elim A 0
    rw [hA0, norm_zero]
    refine mul_nonneg (inv_nonneg.mpr (by linarith)) ?_
    have hg0 : 0 ≤ g 0 := by rw [hg_eval]; split_ifs <;> positivity
    exact hg0.trans (le_ciSup hg_bdd 0)
  · obtain ⟨z, hz_mem, hz_le⟩ :=
      exists_mem_isCover_sphere_quadForm_ge hd hA hε0 h𝒩_sub h𝒩_cov
    have hgz : f z ≤ ⨆ w, g w := by
      calc f z = g z := by rw [hg_eval, ite_eq_left hz_mem]
        _ ≤ ⨆ w, g w := le_ciSup hg_bdd z
    have h12 : 0 < (1 - 2 * ε)⁻¹ := inv_pos.mpr (by linarith)
    have hmul := mul_le_mul_of_nonneg_left (hz_le.trans hgz) h12.le
    rwa [← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul] at hmul

/-- Tail bound for the $\ell^2$ operator norm of a random complex Hermitian matrix via an
$\varepsilon$-net of the complex unit sphere of cardinality at most $(1 + 2/\varepsilon)^{2d}$. -/
theorem measureReal_l2_opNorm_hermitian_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ}
    (A : Ω → Matrix (Fin d) (Fin d) ℂ) (hA : ∀ ω, (A ω).IsHermitian)
    {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) {t : ℝ} (ht : 0 < t) :
    ∃ 𝒩 : Finset (EuclideanSpace ℂ (Fin d)),
      (𝒩 : Set (EuclideanSpace ℂ (Fin d))) ⊆ Metric.sphere 0 1 ∧
      (𝒩.card : ℝ) ≤ (1 + 2 / ε) ^ (2 * d) ∧
      P.real {ω | t ≤ ‖A ω‖} ≤
        ∑ z ∈ 𝒩, P.real {ω | (1 - 2 * ε) * t ≤ ‖star z.ofLp ⬝ᵥ (A ω *ᵥ z.ofLp)‖} := by
  let η : ℝ≥0 := ⟨ε, hε0.le⟩
  have hη : η ≠ 0 := fun h0 ↦ hε0.ne' (congrArg NNReal.toReal h0)
  have : FiniteDimensional ℝ (EuclideanSpace ℂ (Fin d)) :=
    Module.Finite.trans ℂ (EuclideanSpace ℂ (Fin d))
  obtain ⟨𝒩, h𝒩_sub, h𝒩_cov, h𝒩_card⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℂ (Fin d)) hη
  have hdim : Module.finrank ℝ (EuclideanSpace ℂ (Fin d)) = 2 * d := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin d)),
      Complex.finrank_real_complex, finrank_euclideanSpace_fin]
  rw [hdim] at h𝒩_card
  refine ⟨𝒩, h𝒩_sub, h𝒩_card, ?_⟩
  have hsub : {ω | t ≤ ‖A ω‖} ⊆
      ⋃ z ∈ 𝒩, {ω | (1 - 2 * ε) * t ≤ ‖star z.ofLp ⬝ᵥ (A ω *ᵥ z.ofLp)‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have hA0 : A ω = 0 := Subsingleton.elim (A ω) 0
      rw [hA0, norm_zero] at hω
      linarith
    · obtain ⟨z, hz_mem, hz_le⟩ :=
        exists_mem_isCover_sphere_quadForm_ge hd (hA ω) hε0 h𝒩_sub h𝒩_cov
      refine Set.mem_iUnion₂.mpr ⟨z, hz_mem, ?_⟩
      simp only [Set.mem_ofPred_eq]
      exact (mul_le_mul_of_nonneg_left hω (by linarith)).trans hz_le
  exact (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_biUnion_finset_le 𝒩 _)

end SphereCover

/-! ### 2. Elementary Modulus Inequality -/

/-- For any $z, s \ge 0$ satisfying $s \le |z - 1|$, one has $\max\{s, s^2\} \le |z^2 - 1|$. -/
theorem abs_sq_sub_one_ge_max {z s : ℝ} (hz : 0 ≤ z) (hs : 0 ≤ s) (h : s ≤ |z - 1|) :
    max s (s ^ 2) ≤ |z ^ 2 - 1| := by
  have hfac : |z ^ 2 - 1| = |z - 1| * (z + 1) := by
    rw [show z ^ 2 - 1 = (z - 1) * (z + 1) by ring, abs_mul,
      abs_of_nonneg (show 0 ≤ z + 1 by linarith)]
  rw [hfac]
  refine max_le ?_ ?_
  · calc s ≤ |z - 1| := h
      _ = |z - 1| * 1 := (mul_one _).symm
      _ ≤ |z - 1| * (z + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  · have habs_le : |z - 1| ≤ z + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc s ^ 2 = s * s := sq s
      _ ≤ |z - 1| * (z + 1) := mul_le_mul h (h.trans habs_le) hs (abs_nonneg _)

/-! ### 3. Real-Lifted Convolution Operator and Quadratic Form Identity -/

section RealLift

/-- Multi-experiment innovation sequence grouped at reverse time $(N : \mathbb{Z}) - 1 - s$ and
indexed across experiment-channel pairs `Fin (d_u * d_e)` via `finProdFinEquiv.symm`. -/
def groupedNoise {Ω : Type*} {d_u d_e : ℕ}
    (e : Fin d_u → ℤ → Fin d_e → Ω → ℝ) (N : ℕ) (s : ℕ) (iq : Fin (d_u * d_e)) (ω : Ω) : ℝ :=
  let p := finProdFinEquiv.symm iq
  e p.1 ((N : ℤ) - 1 - (s : ℤ)) p.2 ω

/-- Definitional unfolding of `groupedNoise`. -/
theorem groupedNoise_def {Ω : Type*} {d_u d_e : ℕ}
    (e : Fin d_u → ℤ → Fin d_e → Ω → ℝ) (N : ℕ) (s : ℕ) (iq : Fin (d_u * d_e)) (ω : Ω) :
    groupedNoise e N s iq ω =
      e (finProdFinEquiv.symm iq).1 ((N : ℤ) - 1 - (s : ℤ)) (finProdFinEquiv.symm iq).2 ω := by
  rfl

/-- Evaluation of `groupedNoise` at `finProdFinEquiv (i, q)`. -/
@[simp]
theorem groupedNoise_finProdFinEquiv {Ω : Type*} {d_u d_e : ℕ}
    (e : Fin d_u → ℤ → Fin d_e → Ω → ℝ) (N : ℕ) (s : ℕ)
    (i : Fin d_u) (q : Fin d_e) (ω : Ω) :
    groupedNoise e N s (finProdFinEquiv (i, q)) ω = e i ((N : ℤ) - 1 - (s : ℤ)) q ω := by
  simp [groupedNoise]

private noncomputable def dftFilterCoeff {d_y d_e : ℕ}
    (h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ) (N k s : ℕ) (r : Fin d_y) (q : Fin d_e) : ℂ :=
  (Real.sqrt N : ℂ)⁻¹ *
    ∑ t ∈ Finset.range N with N - 1 - t ≤ s,
      Complex.exp (-Complex.I * (2 * Real.pi * (k : ℂ) / (N : ℂ)) * (t : ℂ)) *
        (h (s - (N - 1 - t)) r q : ℂ)

private lemma norm_sq_dftFilterCoeff_le {d_y d_e : ℕ}
    (h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ) (N k s : ℕ) (r : Fin d_y) (q : Fin d_e) :
    ‖dftFilterCoeff h N k s r q‖ ^ 2 ≤
      ∑ t ∈ Finset.range N, (if N - 1 - t ≤ s then h (s - (N - 1 - t)) r q ^ 2 else 0) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [dftFilterCoeff]
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
    rw [dftFilterCoeff, norm_mul, mul_pow, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hsqrt_pos.le, inv_pow, Real.sq_sqrt hN_pos.le]
    let g : ℕ → ℝ := fun t ↦ if N - 1 - t ≤ s then |h (s - (N - 1 - t)) r q| else 0
    have hsum_norm : ‖∑ t ∈ Finset.range N with N - 1 - t ≤ s,
        Complex.exp (-Complex.I * (2 * Real.pi * (k : ℂ) / (N : ℂ)) * (t : ℂ)) *
          (h (s - (N - 1 - t)) r q : ℂ)‖ ≤ ∑ t ∈ Finset.range N, g t := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      rw [show ∑ t ∈ Finset.range N, g t =
          ∑ t ∈ Finset.range N with N - 1 - t ≤ s, |h (s - (N - 1 - t)) r q| by
        simp [g, Finset.sum_filter]]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hexp : ‖Complex.exp (-Complex.I * (2 * Real.pi * (k : ℂ) / (N : ℂ)) * (t : ℂ))‖ = 1 := by
        rw [show -Complex.I * (2 * Real.pi * (k : ℂ) / (N : ℂ)) * (t : ℂ) =
          ((-(2 * Real.pi * (k : ℝ) / (N : ℝ) * (t : ℝ)) : ℝ) : ℂ) * Complex.I by
            push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hexp, one_mul]
    have hcs : (∑ t ∈ Finset.range N, g t) ^ 2 ≤ (N : ℝ) * ∑ t ∈ Finset.range N, g t ^ 2 := by
      simpa [one_mul, Finset.sum_const, Finset.card_range] using
        Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun _ ↦ (1 : ℝ)) g
    calc (N : ℝ)⁻¹ * ‖∑ t ∈ Finset.range N with N - 1 - t ≤ s,
            Complex.exp (-Complex.I * (2 * Real.pi * (k : ℂ) / (N : ℂ)) * (t : ℂ)) *
              (h (s - (N - 1 - t)) r q : ℂ)‖ ^ 2
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ∑ t ∈ Finset.range N, g t ^ 2) :=
          mul_le_mul_of_nonneg_left
            ((pow_le_pow_left₀ (norm_nonneg _) hsum_norm 2).trans hcs) (inv_nonneg.mpr hN_pos.le)
      _ = ∑ t ∈ Finset.range N, (if N - 1 - t ≤ s then h (s - (N - 1 - t)) r q ^ 2 else 0) := by
          rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          dsimp only [g]; split_ifs <;> simp [sq_abs]

private lemma summable_norm_sq_dftFilterCoeff {d_y d_e : ℕ}
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h) (N k : ℕ) :
    Summable fun s : ℕ ↦ ∑ r : Fin d_y, ∑ q : Fin d_e, ‖dftFilterCoeff h N k s r q‖ ^ 2 := by
  have hh_rq : ∀ (r : Fin d_y) (q : Fin d_e), Summable fun τ : ℕ ↦ h τ r q ^ 2 := fun r q ↦
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun τ ↦ (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ q)).trans
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ r)))
      ((isSquareSummableFilter_iff h).mp hh)
  have hshift : ∀ (m : ℕ) (r : Fin d_y) (q : Fin d_e),
      Summable fun s : ℕ ↦ (if m ≤ s then h (s - m) r q ^ 2 else 0) := by
    intro m r q
    refine (summable_nat_add_iff m).mp ?_
    simpa using hh_rq r q
  exact Summable.of_nonneg_of_le
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun s ↦ Finset.sum_le_sum fun r _ ↦
      Finset.sum_le_sum fun q _ ↦ norm_sq_dftFilterCoeff_le h N k s r q)
    (summable_sum fun r _ ↦ summable_sum fun q _ ↦
      summable_sum fun t _ ↦ hshift (N - 1 - t) r q)

private noncomputable def noiseLiftEntry {d_u d_y d_e : ℕ}
    (h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ) (N k : ℕ)
    (ξ : EuclideanSpace ℂ (Fin d_u)) (idx : Fin (2 * d_y))
    (s : ℕ) (iq : Fin (d_u * d_e)) : ℝ :=
  let br : Fin 2 × Fin d_y := finProdFinEquiv.symm idx
  let p : Fin d_u × Fin d_e := finProdFinEquiv.symm iq
  let z : ℂ := ξ.ofLp p.1 * dftFilterCoeff h N k s br.2 p.2
  if br.1 = 0 then z.re else z.im

private lemma sum_idx_noiseLiftEntry_sq {d_u d_y d_e : ℕ}
    (h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ) (N k s : ℕ)
    (ξ : EuclideanSpace ℂ (Fin d_u)) (i : Fin d_u) (q : Fin d_e) :
    (∑ idx : Fin (2 * d_y), noiseLiftEntry h N k ξ idx s (finProdFinEquiv (i, q)) ^ 2) =
      ‖ξ.ofLp i‖ ^ 2 * ∑ r : Fin d_y, ‖dftFilterCoeff h N k s r q‖ ^ 2 := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [noiseLiftEntry, Equiv.symm_apply_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  set z : ℂ := ξ.ofLp i * dftFilterCoeff h N k s r q
  have hz : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  rw [hz, norm_mul, mul_pow]

private lemma memℓp_noiseLiftRow {d_u d_y d_e : ℕ}
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h)
    (N k : ℕ) (ξ : EuclideanSpace ℂ (Fin d_u)) (idx : Fin (2 * d_y)) :
    Memℓp (fun s : ℕ ↦ WithLp.toLp 2 (fun iq : Fin (d_u * d_e) ↦
      noiseLiftEntry h N k ξ idx s iq)) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have hp : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun s ↦ ?_)
    ((summable_norm_sq_dftFilterCoeff hh N k).mul_left (‖ξ‖ ^ 2))
  rw [hp, Real.rpow_natCast, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  calc ∑ iq : Fin (d_u * d_e), noiseLiftEntry h N k ξ idx s iq ^ 2
      ≤ ∑ iq : Fin (d_u * d_e), ∑ idx' : Fin (2 * d_y),
          noiseLiftEntry h N k ξ idx' s iq ^ 2 :=
        Finset.sum_le_sum fun iq _ ↦
          Finset.single_le_sum (f := fun idx' ↦ noiseLiftEntry h N k ξ idx' s iq ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ idx)
    _ = ∑ i : Fin d_u, ∑ q : Fin d_e, ∑ idx' : Fin (2 * d_y),
          noiseLiftEntry h N k ξ idx' s (finProdFinEquiv (i, q)) ^ 2 := by
        rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    _ = ‖ξ‖ ^ 2 * ∑ r : Fin d_y, ∑ q : Fin d_e, ‖dftFilterCoeff h N k s r q‖ ^ 2 := by
        simp_rw [sum_idx_noiseLiftEntry_sq, ← Finset.mul_sum]
        rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
        congr 1; exact Finset.sum_comm

private noncomputable def noiseLiftRow {d_u d_y d_e : ℕ}
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h)
    (N k : ℕ) (ξ : EuclideanSpace ℂ (Fin d_u)) (idx : Fin (2 * d_y)) :
    L2Seq (d_u * d_e) :=
  ⟨fun s ↦ WithLp.toLp 2 (fun iq ↦ noiseLiftEntry h N k ξ idx s iq),
    memℓp_noiseLiftRow hh N k ξ idx⟩

/-- Bounded Hilbert–Schmidt linear operator
$\mathcal{A} : \mathcal{L}_2(d_u d_e) \to \mathbb{R}^{2 d_y}$ stacking the real and imaginary parts
of $(H_k \circ \Xi)(e) = V_k \xi$ across output channels `Fin d_y`. -/
noncomputable def noiseLiftOp {d_u d_y d_e : ℕ}
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h)
    (N k : ℕ) (ξ : EuclideanSpace ℂ (Fin d_u)) :
    L2Seq (d_u * d_e) →L[ℝ] EuclideanSpace ℝ (Fin (2 * d_y)) :=
  (EuclideanSpace.equiv (Fin (2 * d_y)) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun idx : Fin (2 * d_y) ↦ innerSL ℝ (noiseLiftRow hh N k ξ idx))

private lemma noiseLiftOp_apply_l2Basis {d_u d_y d_e : ℕ}
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h)
    (N k : ℕ) (ξ : EuclideanSpace ℂ (Fin d_u))
    (s : ℕ) (iq : Fin (d_u * d_e)) (idx : Fin (2 * d_y)) :
    (noiseLiftOp hh N k ξ (l2Basis (d_u * d_e) (s, iq))).ofLp idx =
      noiseLiftEntry h N k ξ idx s iq := by
  change (innerSL ℝ (noiseLiftRow hh N k ξ idx)) (l2Basis (d_u * d_e) (s, iq)) = _
  rw [innerSL_apply_apply, l2Basis_apply, lp.inner_single_right]
  simp [noiseLiftRow, EuclideanSpace.inner_single_right]

private lemma sum_norm_sq_noiseLiftOp_l2Basis {d_u d_y d_e : ℕ}
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h)
    (N k : ℕ) (ξ : EuclideanSpace ℂ (Fin d_u)) (s : ℕ) :
    (∑ iq : Fin (d_u * d_e), ‖noiseLiftOp hh N k ξ (l2Basis (d_u * d_e) (s, iq))‖ ^ 2) =
      ‖ξ‖ ^ 2 * ∑ r : Fin d_y, ∑ q : Fin d_e, ‖dftFilterCoeff h N k s r q‖ ^ 2 := by
  have hterm : ∀ iq : Fin (d_u * d_e),
      ‖noiseLiftOp hh N k ξ (l2Basis (d_u * d_e) (s, iq))‖ ^ 2 =
        ∑ idx : Fin (2 * d_y), noiseLiftEntry h N k ξ idx s iq ^ 2 := fun iq ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun idx _ ↦ by
      rw [Real.norm_eq_abs, sq_abs, noiseLiftOp_apply_l2Basis]
  simp_rw [hterm]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp_rw [sum_idx_noiseLiftEntry_sq, ← Finset.mul_sum]
  rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
  congr 1; exact Finset.sum_comm

/-- `noiseLiftOp hh N k ξ` has finite Hilbert–Schmidt energy on `l2Basis (d_u * d_e)`. -/
theorem noiseLiftOp_hilbertSchmidtEnergy_ne_top {d_u d_y d_e : ℕ}
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h)
    (N k : ℕ) (ξ : EuclideanSpace ℂ (Fin d_u)) :
    (noiseLiftOp hh N k ξ).hilbertSchmidtEnergy (l2Basis (d_u * d_e)) ≠ ⊤ := by
  rw [hilbertSchmidtEnergy_ne_top_iff_summable]
  simp_rw [sum_norm_sq_noiseLiftOp_l2Basis]
  exact (summable_norm_sq_dftFilterCoeff hh N k).mul_left (‖ξ‖ ^ 2)

private lemma sq_hilbertSchmidtNorm_noiseLiftOp_eq_tsum {d_u d_y d_e : ℕ}
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h)
    (N k : ℕ) (ξ : EuclideanSpace ℂ (Fin d_u)) :
    (noiseLiftOp hh N k ξ).hilbertSchmidtNorm ^ 2 =
      ‖ξ‖ ^ 2 * ∑' s : ℕ, ∑ r : Fin d_y, ∑ q : Fin d_e, ‖dftFilterCoeff h N k s r q‖ ^ 2 := by
  rw [sq_hilbertSchmidtNorm_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun s ↦ ?_
  rw [Finset.sum_comm, show (∑ iq : Fin (d_u * d_e), ∑ idx : Fin (2 * d_y),
      ⟪EuclideanSpace.single idx (1 : ℝ),
        noiseLiftOp hh N k ξ (l2Basis (d_u * d_e) (s, iq))⟫_ℝ ^ 2) =
      ∑ iq : Fin (d_u * d_e), ‖noiseLiftOp hh N k ξ (l2Basis (d_u * d_e) (s, iq))‖ ^ 2 from
    Finset.sum_congr rfl fun iq _ ↦ (sq_norm_apply_l2Basis _ s iq).symm,
    sum_norm_sq_noiseLiftOp_l2Basis]

private lemma groupedNoise_props {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_e : ℕ} {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ}
    (he : IsSubgaussianNoise P e σ_e K) (N : ℕ) :
    iIndepFun (fun idx : ℕ × Fin (d_u * d_e) ↦ fun ω ↦ groupedNoise e N idx.1 idx.2 ω) P ∧
      (∀ s iq, HasSubgaussianMGF (groupedNoise e N s iq) ⟨K ^ 2, sq_nonneg K⟩ P) ∧
      (∀ s iq, ∫ ω, groupedNoise e N s iq ω ∂P = 0) ∧
      (∀ s iq, ∫ ω, groupedNoise e N s iq ω ^ 2 ∂P = σ_e ^ 2) ∧
      (∀ s iq₁ iq₂, iq₁ ≠ iq₂ →
        ∫ ω, groupedNoise e N s iq₁ ω * groupedNoise e N s iq₂ ω ∂P = 0) := by
  have he' := (isSubgaussianNoise_iff P e σ_e K).mp he
  have hinj : Function.Injective (fun idx : ℕ × Fin (d_u * d_e) ↦
      ((finProdFinEquiv.symm idx.2).1, (N : ℤ) - 1 - (idx.1 : ℤ),
        (finProdFinEquiv.symm idx.2).2)) := by
    intro a b hab
    have htime : (N : ℤ) - 1 - (a.1 : ℤ) = (N : ℤ) - 1 - (b.1 : ℤ) :=
      congrArg (fun x ↦ x.2.1) hab
    have ha1 : a.1 = b.1 := Nat.cast_injective (sub_right_inj.mp htime)
    have hp : finProdFinEquiv.symm a.2 = finProdFinEquiv.symm b.2 :=
      Prod.ext (congrArg (fun x ↦ x.1) hab) (congrArg (fun x ↦ x.2.2) hab)
    exact Prod.ext ha1 (finProdFinEquiv.symm.injective hp)
  have hind : iIndepFun
      (fun idx : ℕ × Fin (d_u * d_e) ↦ fun ω ↦ groupedNoise e N idx.1 idx.2 ω) P :=
    he'.2.2.1.precomp hinj
  have hsubg : ∀ s iq, HasSubgaussianMGF (groupedNoise e N s iq) ⟨K ^ 2, sq_nonneg K⟩ P :=
    fun s iq ↦ he'.2.2.2.2.2 _ _ _
  have hmean : ∀ s iq, ∫ ω, groupedNoise e N s iq ω ∂P = 0 :=
    fun s iq ↦ he'.2.2.2.1 _ _ _
  refine ⟨hind, hsubg, hmean, fun s iq ↦ he'.2.2.2.2.1 _ _ _, fun s iq₁ iq₂ hne ↦ ?_⟩
  have hind_q : IndepFun (groupedNoise e N s iq₁) (groupedNoise e N s iq₂) P :=
    hind.indepFun (show (s, iq₁) ≠ (s, iq₂) by simp [Prod.ext_iff, hne])
  rw [hind_q.integral_fun_mul_eq_mul_integral (hsubg s iq₁).aestronglyMeasurable
    (hsubg s iq₂).aestronglyMeasurable, hmean s iq₁, zero_mul]

private lemma partialSum_noiseLiftOp_coord {Ω : Type*} {d_u d_y d_e : ℕ}
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h)
    (e : Fin d_u → ℤ → Fin d_e → Ω → ℝ) {N : ℕ} (hN : 0 < N) (k : ℕ)
    (ξ : EuclideanSpace ℂ (Fin d_u)) (M : ℕ) (ω : Ω) (b : Fin 2) (r : Fin d_y) :
    (partialSum (noiseLiftOp hh N k ξ) (groupedNoise e N) M ω).ofLp (finProdFinEquiv (b, r)) =
      let z : ℂ := ∑ i : Fin d_u, ξ.ofLp i * ((Real.sqrt N : ℂ)⁻¹ *
        ∑ t ∈ Finset.range N,
          ((∑ τ ∈ Finset.range (M - (N - 1 - t)),
              (h τ *ᵥ fun q ↦ e i ((t : ℤ) - (τ : ℤ)) q ω) r : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (2 * Real.pi * (k : ℂ) / (N : ℂ)) * (t : ℂ)))
      if b = 0 then z.re else z.im := by
  have _ := hN
  have hcoord :
      (partialSum (noiseLiftOp hh N k ξ) (groupedNoise e N) M ω).ofLp (finProdFinEquiv (b, r)) =
        ∑ s ∈ Finset.range M, ∑ i : Fin d_u, ∑ q : Fin d_e,
          groupedNoise e N s (finProdFinEquiv (i, q)) ω *
            noiseLiftEntry h N k ξ (finProdFinEquiv (b, r)) s (finProdFinEquiv (i, q)) := by
    rw [partialSum_def, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [WithLp.ofLp_sum, Finset.sum_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    simp [noiseLiftOp_apply_l2Basis]
  rw [hcoord]
  have hcomplex_eq :
      (∑ s ∈ Finset.range M, ∑ i : Fin d_u, ∑ q : Fin d_e,
        (e i ((N : ℤ) - 1 - (s : ℤ)) q ω : ℂ) *
          (ξ.ofLp i * dftFilterCoeff h N k s r q)) =
      ∑ i : Fin d_u, ξ.ofLp i * ((Real.sqrt N : ℂ)⁻¹ *
        ∑ t ∈ Finset.range N,
          ((∑ τ ∈ Finset.range (M - (N - 1 - t)),
              (h τ *ᵥ fun q ↦ e i ((t : ℤ) - (τ : ℤ)) q ω) r : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (2 * Real.pi * (k : ℂ) / (N : ℂ)) * (t : ℂ))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlhs_i :
        (∑ s ∈ Finset.range M, ∑ q : Fin d_e,
          (e i ((N : ℤ) - 1 - (s : ℤ)) q ω : ℂ) * (ξ.ofLp i * dftFilterCoeff h N k s r q)) =
        ξ.ofLp i * ((Real.sqrt N : ℂ)⁻¹ *
          ∑ s ∈ Finset.range M, ∑ t ∈ Finset.range N with N - 1 - t ≤ s,
            Complex.exp (-Complex.I * (2 * Real.pi * (k : ℂ) / (N : ℂ)) * (t : ℂ)) *
              ∑ q : Fin d_e, (h (s - (N - 1 - t)) r q : ℂ) *
                (e i ((N : ℤ) - 1 - (s : ℤ)) q ω : ℂ)) := by
      simp only [dftFilterCoeff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hlhs_i]
    congr 2
    have hswap :
        (∑ s ∈ Finset.range M, ∑ t ∈ Finset.range N with N - 1 - t ≤ s,
          Complex.exp (-Complex.I * (2 * Real.pi * (k : ℂ) / (N : ℂ)) * (t : ℂ)) *
            ∑ q : Fin d_e, (h (s - (N - 1 - t)) r q : ℂ) *
              (e i ((N : ℤ) - 1 - (s : ℤ)) q ω : ℂ)) =
        ∑ t ∈ Finset.range N, ∑ s ∈ Finset.range M with N - 1 - t ≤ s,
          Complex.exp (-Complex.I * (2 * Real.pi * (k : ℂ) / (N : ℂ)) * (t : ℂ)) *
            ∑ q : Fin d_e, (h (s - (N - 1 - t)) r q : ℂ) *
              (e i ((N : ℤ) - 1 - (s : ℤ)) q ω : ℂ) := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    rw [hswap]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht_lt : t < N := Finset.mem_range.mp ht
    have hbij : (∑ s ∈ Finset.range M with N - 1 - t ≤ s,
        Complex.exp (-Complex.I * (2 * Real.pi * (k : ℂ) / (N : ℂ)) * (t : ℂ)) *
          ∑ q : Fin d_e, (h (s - (N - 1 - t)) r q : ℂ) *
            (e i ((N : ℤ) - 1 - (s : ℤ)) q ω : ℂ)) =
        ∑ τ ∈ Finset.range (M - (N - 1 - t)),
          Complex.exp (-Complex.I * (2 * Real.pi * (k : ℂ) / (N : ℂ)) * (t : ℂ)) *
            ∑ q : Fin d_e, (h τ r q : ℂ) * (e i ((t : ℤ) - (τ : ℤ)) q ω : ℂ) := by
      refine Finset.sum_bij (fun s _ ↦ s - (N - 1 - t)) ?_ ?_ ?_ ?_
      · intro s hs; simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢; omega
      · intro s₁ hs₁ s₂ hs₂ _; simp only [Finset.mem_filter] at hs₁ hs₂; omega
      · intro τ hτ
        simp only [Finset.mem_range] at hτ
        exact ⟨τ + (N - 1 - t), by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩
      · intro s hs
        simp only [Finset.mem_filter] at hs
        have htime : (N : ℤ) - 1 - (s : ℤ) = (t : ℤ) - ((s - (N - 1 - t) : ℕ) : ℤ) := by omega
        rw [htime]
    rw [hbij, ← Finset.mul_sum, mul_comm]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
  by_cases hb : b = 0
  · subst hb
    simp only [noiseLiftEntry, Equiv.symm_apply_apply, ↓reduceIte, groupedNoise_finProdFinEquiv]
    simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using congrArg Complex.re hcomplex_eq
  · simp only [noiseLiftEntry, Equiv.symm_apply_apply, hb, ↓reduceIte,
      groupedNoise_finProdFinEquiv]
    simpa only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero] using congrArg Complex.im hcomplex_eq

private lemma tendsto_finset_sum_seq {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ) (g : ι → ℂ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun M ↦ ∑ i ∈ s, f i M) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma semiInfiniteExt_noiseLiftOp_ae_eq_coords {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d_u d_y d_e : ℕ}
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h)
    {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ} (he : IsSubgaussianNoise P e σ_e K)
    {N : ℕ} (hN : 0 < N) (k : ℕ) (ξ : EuclideanSpace ℂ (Fin d_u)) :
    ∀ᵐ ω ∂P, ∀ (b : Fin 2) (r : Fin d_y),
      (semiInfiniteExt (noiseLiftOp hh N k ξ) (groupedNoise e N) ω).ofLp
          (finProdFinEquiv (b, r)) =
        if b = 0 then
          (((stackedRealDft N (fun i t r' ↦ filteredNoise h e i (t : ℤ) ω r') k) *ᵥ
            ξ.ofLp) r).re
        else
          (((stackedRealDft N (fun i t r' ↦ filteredNoise h e i (t : ℤ) ω r') k) *ᵥ
            ξ.ofLp) r).im := by
  have ⟨hind, hsubg, hmean, hvar, _⟩ := groupedNoise_props he N
  have hprob : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hind_t := iIndepFun_time_of_prod (fun s iq ↦ (hsubg s iq).aemeasurable) hind
  have hae_ps := ae_tendsto_partialSum (noiseLiftOp hh N k ξ)
    (noiseLiftOp_hilbertSchmidtEnergy_ne_top hh N k ξ)
    (fun s iq ↦ (hsubg s iq).memLp 2) hind_t hmean (sq_nonneg σ_e) (fun s iq ↦ (hvar s iq).le)
  have hae_fn : ∀ᵐ ω ∂P, ∀ (i : Fin d_u) (t : ℕ) (r : Fin d_y),
      Tendsto (fun L : ℕ ↦ ∑ τ ∈ Finset.range L, (h τ *ᵥ fun q ↦ e i ((t : ℤ) - (τ : ℤ)) q ω) r)
        atTop (𝓝 (filteredNoise h e i (t : ℤ) ω r)) := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro t; rw [ae_all_iff]; intro r
    exact ae_tendsto_filteredNoise hh he i (t : ℤ) r
  filter_upwards [hae_ps, hae_fn] with ω hω_ps hω_fn b r
  have htend_lhs : Tendsto
      (fun M ↦ (partialSum (noiseLiftOp hh N k ξ) (groupedNoise e N) M ω).ofLp
        (finProdFinEquiv (b, r)))
      atTop
      (𝓝 ((semiInfiniteExt (noiseLiftOp hh N k ξ) (groupedNoise e N) ω).ofLp
        (finProdFinEquiv (b, r)))) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (finProdFinEquiv (b, r))).continuous.continuousAt.tendsto.comp
      hω_ps
  have htend_complex : Tendsto
      (fun M : ℕ ↦ ∑ i : Fin d_u, ξ.ofLp i * ((Real.sqrt N : ℂ)⁻¹ *
        ∑ t ∈ Finset.range N,
          ((∑ τ ∈ Finset.range (M - (N - 1 - t)),
              (h τ *ᵥ fun q ↦ e i ((t : ℤ) - (τ : ℤ)) q ω) r : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (2 * Real.pi * (k : ℂ) / (N : ℂ)) * (t : ℂ))))
      atTop
      (𝓝 (((stackedRealDft N (fun i t r' ↦ filteredNoise h e i (t : ℤ) ω r') k) *ᵥ
        ξ.ofLp) r)) := by
    have htarget :
        ((stackedRealDft N (fun i t r' ↦ filteredNoise h e i (t : ℤ) ω r') k) *ᵥ ξ.ofLp) r =
          ∑ i : Fin d_u, ξ.ofLp i * ((Real.sqrt N : ℂ)⁻¹ *
            ∑ t ∈ Finset.range N, (filteredNoise h e i (t : ℤ) ω r : ℂ) *
              Complex.exp (-Complex.I * (2 * Real.pi * (k : ℂ) / (N : ℂ)) * (t : ℂ))) := by
      simp only [Matrix.mulVec, dotProduct, stackedRealDft_apply, normDft_def]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [htarget]
    refine tendsto_finset_sum_seq Finset.univ _ _ fun i _ ↦
      Tendsto.const_mul _ (Tendsto.const_mul _ ?_)
    refine tendsto_finset_sum_seq (Finset.range N) _ _ fun t _ ↦ Tendsto.mul_const _ ?_
    have hsub_tend : Tendsto (fun M : ℕ ↦ M - (N - 1 - t)) atTop atTop :=
      tendsto_atTop_atTop_of_monotone (fun _ _ hle ↦ Nat.sub_le_sub_right hle _)
        fun B ↦ ⟨B + (N - 1 - t), by omega⟩
    exact (Complex.continuous_ofReal.tendsto _).comp ((hω_fn i t r).comp hsub_tend)
  simp_rw [partialSum_noiseLiftOp_coord hh e hN k ξ _ ω b r] at htend_lhs
  by_cases hb : b = 0
  · subst hb
    simp only [↓reduceIte] at htend_lhs ⊢
    exact tendsto_nhds_unique htend_lhs ((Complex.continuous_re.tendsto _).comp htend_complex)
  · simp only [hb, ↓reduceIte] at htend_lhs ⊢
    exact tendsto_nhds_unique htend_lhs ((Complex.continuous_im.tendsto _).comp htend_complex)

/-- Almost-sure equality between the squared Euclidean norm of `semiInfiniteExt (noiseLiftOp ...)`
on `groupedNoise e N` and $\|V_k \xi\|_2^2$. -/
theorem semiInfiniteExt_noiseLiftOp_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_y d_e : ℕ} {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h)
    {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ} (he : IsSubgaussianNoise P e σ_e K)
    {N : ℕ} (hN : 0 < N) (k : ℕ) (ξ : EuclideanSpace ℂ (Fin d_u)) :
    ∀ᵐ ω ∂P,
      ‖semiInfiniteExt (noiseLiftOp hh N k ξ) (groupedNoise e N) ω‖ ^ 2 =
        ‖(EuclideanSpace.equiv (Fin d_y) ℂ).symm
          ((stackedRealDft N (fun i t r ↦ filteredNoise h e i (t : ℤ) ω r) k) *ᵥ ξ.ofLp)‖ ^ 2 := by
  filter_upwards [semiInfiniteExt_noiseLiftOp_ae_eq_coords hh he hN k ξ] with ω hω
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, hω, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff]
  set z : ℂ :=
    ((stackedRealDft N (fun i t r' ↦ filteredNoise h e i (t : ℤ) ω r') k) *ᵥ ξ.ofLp) r
  change z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2
  rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]

private lemma memLp_vecNormDft_filteredNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_y d_e : ℕ} [NeZero d_u]
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h)
    {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ} (he : IsSubgaussianNoise P e σ_e K)
    (N k : ℕ) (r : Fin d_y) :
    MemLp (fun ω ↦ vecNormDft N (fun t r' ↦ (filteredNoise h e 0 (t : ℤ) ω r' : ℂ)) k r) 2 P := by
  have heq : (fun ω ↦ vecNormDft N (fun t r' ↦ (filteredNoise h e 0 (t : ℤ) ω r' : ℂ)) k r) =
      ∑ t ∈ Finset.range N, fun ω ↦
        ((Real.sqrt N : ℂ)⁻¹ *
          Complex.exp (-Complex.I * (2 * Real.pi * (k : ℂ) / (N : ℂ)) * (t : ℂ))) *
          (filteredNoise h e 0 (t : ℤ) ω r : ℂ) := by
    ext ω
    simp only [vecNormDft_def, normDft_def, Finset.mul_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  rw [heq]
  refine memLp_finsetSum' (Finset.range N) fun t _ ↦ ?_
  exact (Complex.ofRealCLM.comp_memLp' (memLp_filteredNoise hh he 0 (t : ℤ) r)).const_mul _

/-- Exact Frobenius-norm identity $\sigma_e^2 \|\mathcal{A}\|_{\mathrm{F}}^2 =
\mathrm{tr}(\Phi_{v,N}(k))$ for any unit vector $\xi \in \mathbb{C}^{d_u}$. -/
theorem sq_hilbertSchmidtNorm_noiseLiftOp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_y d_e : ℕ} [NeZero d_u]
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h)
    {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ} (he : IsSubgaussianNoise P e σ_e K)
    {N : ℕ} (hN : 0 < N) (k : ℕ) {ξ : EuclideanSpace ℂ (Fin d_u)} (hξ : ‖ξ‖ = 1) :
    σ_e ^ 2 * (noiseLiftOp hh N k ξ).hilbertSchmidtNorm ^ 2 =
      (aliasedPSD P h e N k).trace.re := by
  let ξ₀ : EuclideanSpace ℂ (Fin d_u) := EuclideanSpace.single 0 (1 : ℂ)
  have hξ₀ : ‖ξ₀‖ = 1 := by simp [ξ₀]
  have hhs_eq : (noiseLiftOp hh N k ξ).hilbertSchmidtNorm ^ 2 =
      (noiseLiftOp hh N k ξ₀).hilbertSchmidtNorm ^ 2 := by
    rw [sq_hilbertSchmidtNorm_noiseLiftOp_eq_tsum, sq_hilbertSchmidtNorm_noiseLiftOp_eq_tsum,
      hξ, hξ₀]
  rw [hhs_eq]
  have ⟨hind, hsubg, hmean, hvar, hcov⟩ := groupedNoise_props he N
  have hprob : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hind_t := iIndepFun_time_of_prod (fun s iq ↦ (hsubg s iq).aemeasurable) hind
  rw [← integral_sq_norm_semiInfiniteExt_of_cov (noiseLiftOp hh N k ξ₀)
    (noiseLiftOp_hilbertSchmidtEnergy_ne_top hh N k ξ₀)
    (fun s iq ↦ (hsubg s iq).memLp 2) hind_t hmean hvar hcov]
  have hae := semiInfiniteExt_noiseLiftOp_ae_eq hh he hN k ξ₀
  have hmul_ξ₀ : ∀ ω,
      ‖(EuclideanSpace.equiv (Fin d_y) ℂ).symm
        ((stackedRealDft N (fun i t r ↦ filteredNoise h e i (t : ℤ) ω r) k) *ᵥ ξ₀.ofLp)‖ ^ 2 =
      ∑ r : Fin d_y,
        ‖vecNormDft N (fun t r' ↦ (filteredNoise h e 0 (t : ℤ) ω r' : ℂ)) k r‖ ^ 2 := by
    intro ω
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hentry :
        ((stackedRealDft N (fun i t r' ↦ filteredNoise h e i (t : ℤ) ω r') k) *ᵥ ξ₀.ofLp) r =
          vecNormDft N (fun t r' ↦ (filteredNoise h e 0 (t : ℤ) ω r' : ℂ)) k r := by
      simp [ξ₀, Matrix.mulVec, dotProduct, PiLp.single_apply, stackedRealDft_apply,
        vecNormDft_def]
    exact congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hentry
  rw [integral_congr_ae (hae.mono fun ω hω ↦ hω.trans (hmul_ξ₀ ω)),
    integral_finsetSum Finset.univ fun r _ ↦
      (memLp_vecNormDft_filteredNoise hh he N k r).norm.integrable_sq]
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum, aliasedPSD_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hz : ∀ ω,
      vecNormDft N (fun t r' ↦ (filteredNoise h e 0 (t : ℤ) ω r' : ℂ)) k r *
        star (vecNormDft N (fun t r' ↦ (filteredNoise h e 0 (t : ℤ) ω r' : ℂ)) k r) =
      ((‖vecNormDft N (fun t r' ↦ (filteredNoise h e 0 (t : ℤ) ω r' : ℂ)) k r‖ ^ 2 : ℝ) : ℂ) := by
    intro ω
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hz]
  have hint_sq := (memLp_vecNormDft_filteredNoise hh he N k r).norm.integrable_sq
  have hof := congrArg Complex.re (Complex.ofRealCLM.integral_comp_comm hint_sq)
  exact hof.symm

private noncomputable def liftCoordCLM (d_y : ℕ) (r : Fin d_y) :
    EuclideanSpace ℝ (Fin (2 * d_y)) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj (finProdFinEquiv (0, r))) +
    ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) Complex.I).comp
      (EuclideanSpace.proj (finProdFinEquiv (1, r))))

private lemma liftCoordCLM_apply {d_y : ℕ} (r : Fin d_y) (v : EuclideanSpace ℝ (Fin (2 * d_y))) :
    liftCoordCLM d_y r v =
      ⟨v.ofLp (finProdFinEquiv (0, r)), v.ofLp (finProdFinEquiv (1, r))⟩ := by
  refine Complex.ext ?_ ?_ <;> simp [liftCoordCLM]

private noncomputable def complexInnerLiftLin {d_y : ℕ}
    (η : EuclideanSpace ℂ (Fin d_y)) :
    EuclideanSpace ℝ (Fin (2 * d_y)) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let φ : EuclideanSpace ℝ (Fin (2 * d_y)) →L[ℝ] ℂ :=
    ∑ r : Fin d_y, (ContinuousLinearMap.mul ℝ ℂ (star (η.ofLp r))).comp (liftCoordCLM d_y r)
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun b : Fin 2 ↦
      if b = 0 then Complex.reCLM.comp φ else Complex.imCLM.comp φ)

private lemma norm_sq_complexInnerLiftLin {d_y : ℕ}
    (η : EuclideanSpace ℂ (Fin d_y)) (v : EuclideanSpace ℝ (Fin (2 * d_y))) :
    ‖complexInnerLiftLin η v‖ ^ 2 =
      ‖∑ r : Fin d_y, star (η.ofLp r) *
        (⟨v.ofLp (finProdFinEquiv (0, r)), v.ofLp (finProdFinEquiv (1, r))⟩ : ℂ)‖ ^ 2 := by
  set w : ℂ := ∑ r : Fin d_y, star (η.ofLp r) *
    (⟨v.ofLp (finProdFinEquiv (0, r)), v.ofLp (finProdFinEquiv (1, r))⟩ : ℂ)
  have h0 : (complexInnerLiftLin η v).ofLp 0 = w.re := by
    change (Complex.reCLM.comp (∑ r : Fin d_y,
      (ContinuousLinearMap.mul ℝ ℂ (star (η.ofLp r))).comp (liftCoordCLM d_y r))) v = w.re
    simp [w, sum_apply, liftCoordCLM_apply]
  have h1 : (complexInnerLiftLin η v).ofLp 1 = w.im := by
    change (Complex.imCLM.comp (∑ r : Fin d_y,
      (ContinuousLinearMap.mul ℝ ℂ (star (η.ofLp r))).comp (liftCoordCLM d_y r))) v = w.im
    simp [w, sum_apply, liftCoordCLM_apply]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, h0, h1]
  rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]

private lemma adjoint_dftFilterCoeff_tsum_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_y d_e : ℕ} [NeZero d_u]
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h)
    {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ} (he : IsSubgaussianNoise P e σ_e K)
    {N : ℕ} (hN : 0 < N) (k : ℕ) (η : EuclideanSpace ℂ (Fin d_y)) :
    σ_e ^ 2 * (∑' s : ℕ, ∑ q : Fin d_e,
        ‖∑ r : Fin d_y, star (η.ofLp r) * dftFilterCoeff h N k s r q‖ ^ 2) ≤
      ‖aliasedPSD P h e N k‖ * ‖η‖ ^ 2 := by
  let ξ₀ : EuclideanSpace ℂ (Fin d_u) := EuclideanSpace.single 0 (1 : ℂ)
  let B : L2Seq (d_u * d_e) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (complexInnerLiftLin η).comp (noiseLiftOp hh N k ξ₀)
  have hB_basis_norm : ∀ (s : ℕ) (i : Fin d_u) (q : Fin d_e),
      ‖B (l2Basis (d_u * d_e) (s, finProdFinEquiv (i, q)))‖ ^ 2 =
        if i = 0 then ‖∑ r : Fin d_y, star (η.ofLp r) * dftFilterCoeff h N k s r q‖ ^ 2 else 0 := by
    intro s i q
    dsimp only [B, ContinuousLinearMap.comp_apply]
    rw [norm_sq_complexInnerLiftLin]
    have hcoord : ∀ r : Fin d_y,
        (⟨(noiseLiftOp hh N k ξ₀ (l2Basis (d_u * d_e) (s, finProdFinEquiv (i, q)))).ofLp
            (finProdFinEquiv (0, r)),
          (noiseLiftOp hh N k ξ₀ (l2Basis (d_u * d_e) (s, finProdFinEquiv (i, q)))).ofLp
            (finProdFinEquiv (1, r))⟩ : ℂ) =
          ξ₀.ofLp i * dftFilterCoeff h N k s r q := fun r ↦ by
      rw [noiseLiftOp_apply_l2Basis, noiseLiftOp_apply_l2Basis]
      simp only [noiseLiftEntry, Equiv.symm_apply_apply, ↓reduceIte, Fin.one_eq_zero_iff]
      rfl
    simp_rw [hcoord]
    by_cases hi : i = 0
    · subst hi; simp [ξ₀]
    · simp [ξ₀, hi]
  have hB_sum_s : ∀ s : ℕ,
      (∑ iq : Fin (d_u * d_e), ‖B (l2Basis (d_u * d_e) (s, iq))‖ ^ 2) =
        ∑ q : Fin d_e, ‖∑ r : Fin d_y, star (η.ofLp r) * dftFilterCoeff h N k s r q‖ ^ 2 := by
    intro s
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp_rw [hB_basis_norm]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi; simp [hi]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  have hB_energy : B.hilbertSchmidtEnergy (l2Basis (d_u * d_e)) ≠ ⊤ := by
    rw [hilbertSchmidtEnergy_ne_top_iff_summable]
    refine Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (fun s ↦ ?_)
      (((hilbertSchmidtEnergy_ne_top_iff_summable (noiseLiftOp hh N k ξ₀)).mp
        (noiseLiftOp_hilbertSchmidtEnergy_ne_top hh N k ξ₀)).mul_left (‖complexInnerLiftLin η‖ ^ 2))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun iq _ ↦ ?_
    have hle := (complexInnerLiftLin η).le_opNorm
      (noiseLiftOp hh N k ξ₀ (l2Basis (d_u * d_e) (s, iq)))
    calc ‖B (l2Basis (d_u * d_e) (s, iq))‖ ^ 2
        ≤ (‖complexInnerLiftLin η‖ *
            ‖noiseLiftOp hh N k ξ₀ (l2Basis (d_u * d_e) (s, iq))‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = ‖complexInnerLiftLin η‖ ^ 2 *
            ‖noiseLiftOp hh N k ξ₀ (l2Basis (d_u * d_e) (s, iq))‖ ^ 2 := by ring
  have hB_hs : B.hilbertSchmidtNorm ^ 2 =
      ∑' s : ℕ, ∑ q : Fin d_e,
        ‖∑ r : Fin d_y, star (η.ofLp r) * dftFilterCoeff h N k s r q‖ ^ 2 := by
    rw [sq_hilbertSchmidtNorm_eq_tsum]
    refine tsum_congr fun s ↦ ?_
    rw [Finset.sum_comm, show (∑ iq : Fin (d_u * d_e), ∑ idx : Fin 2,
        ⟪EuclideanSpace.single idx (1 : ℝ), B (l2Basis (d_u * d_e) (s, iq))⟫_ℝ ^ 2) =
        ∑ iq : Fin (d_u * d_e), ‖B (l2Basis (d_u * d_e) (s, iq))‖ ^ 2 from
      Finset.sum_congr rfl fun iq _ ↦ (sq_norm_apply_l2Basis B s iq).symm, hB_sum_s]
  rw [← hB_hs]
  have ⟨hind, hsubg, hmean, hvar, hcov⟩ := groupedNoise_props he N
  have hprob : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hind_t := iIndepFun_time_of_prod (fun s iq ↦ (hsubg s iq).aemeasurable) hind
  rw [← integral_sq_norm_semiInfiniteExt_of_cov B hB_energy
    (fun s iq ↦ (hsubg s iq).memLp 2) hind_t hmean hvar hcov]
  have hae_A := ae_tendsto_partialSum (noiseLiftOp hh N k ξ₀)
    (noiseLiftOp_hilbertSchmidtEnergy_ne_top hh N k ξ₀)
    (fun s iq ↦ (hsubg s iq).memLp 2) hind_t hmean (sq_nonneg σ_e) (fun s iq ↦ (hvar s iq).le)
  let W : Ω → Fin d_y → ℂ := fun ω r ↦
    vecNormDft N (fun t r' ↦ (filteredNoise h e 0 (t : ℤ) ω r' : ℂ)) k r
  have hae_B : ∀ᵐ ω ∂P,
      ‖semiInfiniteExt B (groupedNoise e N) ω‖ ^ 2 =
        ‖∑ r : Fin d_y, star (η.ofLp r) * W ω r‖ ^ 2 := by
    filter_upwards [hae_A, semiInfiniteExt_noiseLiftOp_ae_eq_coords hh he hN k ξ₀] with ω hA hcoord
    have hps_B : (fun M ↦ partialSum B (groupedNoise e N) M ω) = fun M ↦
        complexInnerLiftLin η (partialSum (noiseLiftOp hh N k ξ₀) (groupedNoise e N) M ω) := by
      ext M b; simp only [partialSum_def, map_sum, map_smul]; rfl
    have htend_B : Tendsto (fun M ↦ partialSum B (groupedNoise e N) M ω) atTop
        (𝓝 (complexInnerLiftLin η
          (semiInfiniteExt (noiseLiftOp hh N k ξ₀) (groupedNoise e N) ω))) := by
      rw [hps_B]; exact ((complexInnerLiftLin η).continuous.tendsto _).comp hA
    rw [semiInfiniteExt_def, htend_B.limUnder_eq, norm_sq_complexInnerLiftLin]
    congr 2
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    have hmul0 :
        ((stackedRealDft N (fun i t r' ↦ filteredNoise h e i (t : ℤ) ω r') k) *ᵥ ξ₀.ofLp) r =
          W ω r := by
      simp [W, ξ₀, Matrix.mulVec, dotProduct, PiLp.single_apply, stackedRealDft_apply,
        vecNormDft_def]
    refine Complex.ext ?_ ?_
    · simpa [hmul0] using hcoord 0 r
    · simpa [hmul0] using hcoord 1 r
  rw [integral_congr_ae hae_B]
  let Φ := aliasedPSD P h e N k
  have hmem_W : ∀ r : Fin d_y, MemLp (fun ω ↦ W ω r) 2 P :=
    memLp_vecNormDft_filteredNoise hh he N k
  have hquad_re :
      ∫ ω, ‖∑ r : Fin d_y, star (η.ofLp r) * W ω r‖ ^ 2 ∂P =
        (star η.ofLp ⬝ᵥ (Φ *ᵥ η.ofLp)).re := by
    have hpt : ∀ ω, ((‖∑ r : Fin d_y, star (η.ofLp r) * W ω r‖ ^ 2 : ℝ) : ℂ) =
        ∑ r₁ : Fin d_y, ∑ r₂ : Fin d_y,
          star (η.ofLp r₁) * (W ω r₁ * star (W ω r₂)) * η.ofLp r₂ := fun ω ↦ by
      have h1 : ((‖∑ r : Fin d_y, star (η.ofLp r) * W ω r‖ ^ 2 : ℝ) : ℂ) =
          (∑ r₁ : Fin d_y, star (η.ofLp r₁) * W ω r₁) *
            star (∑ r₂ : Fin d_y, star (η.ofLp r₂) * W ω r₂) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h1, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
      rw [star_mul', star_star]; ring
    have hint_pair : ∀ r₁ r₂ : Fin d_y, Integrable (fun ω ↦ W ω r₁ * star (W ω r₂)) P :=
      fun r₁ r₂ ↦ (hmem_W r₁).integrable_mul
        ((Complex.conjCLE.toContinuousLinearMap).comp_memLp' (hmem_W r₂))
    have hc : (∫ ω, ((‖∑ r : Fin d_y, star (η.ofLp r) * W ω r‖ ^ 2 : ℝ) : ℂ) ∂P) =
        star η.ofLp ⬝ᵥ (Φ *ᵥ η.ofLp) := by
      simp_rw [hpt]
      rw [integral_finsetSum Finset.univ fun r₁ _ ↦
        integrable_finsetSum Finset.univ fun r₂ _ ↦
          ((hint_pair r₁ r₂).const_mul _).mul_const _]
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Φ, aliasedPSD_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun r₂ _ ↦
        ((hint_pair r₁ r₂).const_mul _).mul_const _]
      refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
      rw [integral_mul_const, integral_const_mul]; ring
    have hre := congrArg Complex.re hc
    have hsum_mem : MemLp (fun ω ↦ ∑ r : Fin d_y, star (η.ofLp r) * W ω r) 2 P :=
      memLp_finsetSum Finset.univ fun r _ ↦ (hmem_W r).const_mul _
    have hof := congrArg Complex.re
      (Complex.ofRealCLM.integral_comp_comm hsum_mem.norm.integrable_sq)
    exact hof.symm.trans hre
  rw [hquad_re]
  calc (star η.ofLp ⬝ᵥ (Φ *ᵥ η.ofLp)).re
      ≤ ‖star η.ofLp ⬝ᵥ (Φ *ᵥ η.ofLp)‖ := Complex.re_le_norm _
    _ ≤ ‖Φ‖ * ‖η‖ * ‖η‖ := norm_star_dotProduct_mulVec_le Φ η η
    _ = ‖Φ‖ * ‖η‖ ^ 2 := by ring

/-- Operator-norm bound
$\sigma_e^2 \|\mathcal{A}\|_{\mathrm{op}}^2 \le \|\Phi_{v,N}(k)\|_{\mathrm{op}}$ for any unit
vector $\xi \in \mathbb{C}^{d_u}$. -/
theorem l2_opNorm_noiseLiftOp_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_y d_e : ℕ} [NeZero d_u]
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h)
    {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ} (he : IsSubgaussianNoise P e σ_e K)
    {N : ℕ} (hN : 0 < N) (k : ℕ) {ξ : EuclideanSpace ℂ (Fin d_u)} (hξ : ‖ξ‖ = 1) :
    σ_e ^ 2 * ‖noiseLiftOp hh N k ξ‖ ^ 2 ≤ ‖aliasedPSD P h e N k‖ := by
  have hσ : 0 < σ_e := ((isSubgaussianNoise_iff P e σ_e K).mp he).1
  let Φ := aliasedPSD P h e N k
  have hop_le : ‖noiseLiftOp hh N k ξ‖ ≤ Real.sqrt ‖Φ‖ / σ_e := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    let y : EuclideanSpace ℝ (Fin (2 * d_y)) := noiseLiftOp hh N k ξ x
    let w : EuclideanSpace ℂ (Fin d_y) :=
      WithLp.toLp 2 fun r : Fin d_y ↦
        (⟨y.ofLp (finProdFinEquiv (0, r)), y.ofLp (finProdFinEquiv (1, r))⟩ : ℂ)
    have hyw : ‖y‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← finProdFinEquiv.sum_comp,
        Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, w]
      set z : ℂ := ⟨y.ofLp (finProdFinEquiv (0, r)), y.ofLp (finProdFinEquiv (1, r))⟩
      change z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    by_cases hw0 : ‖w‖ = 0
    · have hy0 : ‖y‖ = 0 := by nlinarith [norm_nonneg y]
      change ‖y‖ ≤ _
      rw [hy0]; positivity
    · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
      let u : ℕ → Fin d_e → ℂ := fun s q ↦
        ∑ i : Fin d_u, ξ.ofLp i * (x s (finProdFinEquiv (i, q)) : ℂ)
      have hu_sq_le : ∀ (s : ℕ) (q : Fin d_e),
          ‖u s q‖ ^ 2 ≤ ∑ i : Fin d_u, (x s (finProdFinEquiv (i, q))) ^ 2 := fun s q ↦ by
        have h1 : ‖u s q‖ ≤ ∑ i : Fin d_u, ‖ξ.ofLp i‖ * |x s (finProdFinEquiv (i, q))| :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun i : Fin d_u ↦ ‖ξ.ofLp i‖) (fun i : Fin d_u ↦ |x s (finProdFinEquiv (i, q))|)
        have hξ_sq : (∑ i : Fin d_u, ‖ξ.ofLp i‖ ^ 2) = 1 := by
          rw [← EuclideanSpace.norm_sq_eq, hξ, one_pow]
        simp_rw [sq_abs] at hcs
        rw [hξ_sq, one_mul] at hcs
        exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs
      have hsum_x : Summable fun s : ℕ ↦ ‖x s‖ ^ (2 : ℝ≥0∞).toReal :=
        (lp.memℓp x).summable (by norm_num)
      have hp2 : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
      have hx_s_eq : ∀ s : ℕ, ‖x s‖ ^ (2 : ℝ≥0∞).toReal =
          ∑ i : Fin d_u, ∑ q : Fin d_e, (x s (finProdFinEquiv (i, q))) ^ 2 := fun s ↦ by
        rw [hp2, Real.rpow_natCast, EuclideanSpace.norm_sq_eq, ← finProdFinEquiv.sum_comp,
          Fintype.sum_prod_type]
        simp [Real.norm_eq_abs, sq_abs]
      have hu_summable : Summable fun s : ℕ ↦ ∑ q : Fin d_e, ‖u s q‖ ^ 2 :=
        Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (fun s ↦ (Finset.sum_le_sum fun q _ ↦ hu_sq_le s q).trans_eq <| by
            rw [Finset.sum_comm, ← hx_s_eq s]) hsum_x
      have hu_tsum_le : (∑' s : ℕ, ∑ q : Fin d_e, ‖u s q‖ ^ 2) ≤ ‖x‖ ^ 2 := by
        have hx_norm_tsum : ‖x‖ ^ 2 = ∑' s : ℕ, ‖x s‖ ^ (2 : ℝ≥0∞).toReal := by
          have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x
          rwa [hp2, Real.rpow_natCast] at h
        rw [hx_norm_tsum]
        exact hu_summable.tsum_le_tsum (fun s ↦ (Finset.sum_le_sum fun q _ ↦ hu_sq_le s q).trans_eq
          (by rw [Finset.sum_comm, ← hx_s_eq s])) hsum_x
      have hw_coord : ∀ r : Fin d_y,
          HasSum (fun s : ℕ ↦ ∑ q : Fin d_e, dftFilterCoeff h N k s r q * u s q) (w.ofLp r) := by
        intro r
        have hre_has : HasSum (fun s : ℕ ↦
            ∑ iq : Fin (d_u * d_e), noiseLiftEntry h N k ξ (finProdFinEquiv (0, r)) s iq *
              x s iq) (y.ofLp (finProdFinEquiv (0, r))) := by
          have h1 := lp.hasSum_inner (𝕜 := ℝ) (noiseLiftRow hh N k ξ (finProdFinEquiv (0, r))) x
          have hy_eq : ⟪noiseLiftRow hh N k ξ (finProdFinEquiv (0, r)), x⟫_ℝ =
              y.ofLp (finProdFinEquiv (0, r)) := rfl
          rw [hy_eq] at h1
          exact h1.congr_fun fun s ↦ by simp [noiseLiftRow, PiLp.inner_apply, mul_comm]
        have him_has : HasSum (fun s : ℕ ↦
            ∑ iq : Fin (d_u * d_e), noiseLiftEntry h N k ξ (finProdFinEquiv (1, r)) s iq *
              x s iq) (y.ofLp (finProdFinEquiv (1, r))) := by
          have h1 := lp.hasSum_inner (𝕜 := ℝ) (noiseLiftRow hh N k ξ (finProdFinEquiv (1, r))) x
          have hy_eq : ⟪noiseLiftRow hh N k ξ (finProdFinEquiv (1, r)), x⟫_ℝ =
              y.ofLp (finProdFinEquiv (1, r)) := rfl
          rw [hy_eq] at h1
          exact h1.congr_fun fun s ↦ by simp [noiseLiftRow, PiLp.inner_apply, mul_comm]
        rw [Complex.hasSum_iff]
        refine ⟨hre_has.congr_fun fun s ↦ ?_, him_has.congr_fun fun s ↦ ?_⟩
        · rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
          simp only [noiseLiftEntry, Equiv.symm_apply_apply, ↓reduceIte, Complex.re_sum, u]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp only [Finset.mul_sum, Complex.re_sum, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        · rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
          simp only [noiseLiftEntry, Equiv.symm_apply_apply, one_ne_zero, ↓reduceIte,
            Complex.im_sum, u]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp only [Finset.mul_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      let a : ℕ → Fin d_e → ℂ := fun s q ↦
        ∑ r : Fin d_y, star (w.ofLp r) * dftFilterCoeff h N k s r q
      have ha_summable : Summable fun s : ℕ ↦ ∑ q : Fin d_e, ‖a s q‖ ^ 2 := by
        refine Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (fun s ↦ ?_) ((summable_norm_sq_dftFilterCoeff hh N k).mul_left (‖w‖ ^ 2))
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun q _ ↦ ?_
        have h1 : ‖a s q‖ ≤ ∑ r : Fin d_y, ‖w.ofLp r‖ * ‖dftFilterCoeff h N k s r q‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ by rw [norm_mul, norm_star])
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun r : Fin d_y ↦ ‖w.ofLp r‖) (fun r : Fin d_y ↦ ‖dftFilterCoeff h N k s r q‖)
        rw [← EuclideanSpace.norm_sq_eq, Finset.mul_sum] at hcs
        exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs
      have hw_sq_hasSum : HasSum (fun s : ℕ ↦ ∑ q : Fin d_e, a s q * u s q)
          (((‖w‖ ^ 2 : ℝ) : ℂ)) := by
        have hsum_r : HasSum (fun s : ℕ ↦
            ∑ r : Fin d_y, star (w.ofLp r) * ∑ q : Fin d_e, dftFilterCoeff h N k s r q * u s q)
            (∑ r : Fin d_y, star (w.ofLp r) * w.ofLp r) :=
          hasSum_sum fun r _ ↦ (hw_coord r).mul_left (star (w.ofLp r))
        have hrhs : (∑ r : Fin d_y, star (w.ofLp r) * w.ofLp r) = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
          rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hrhs] at hsum_r
        refine hsum_r.congr_fun fun s ↦ ?_
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ ↦ by simp only [a, Finset.sum_mul, mul_assoc]
      have hw4_le : ‖w‖ ^ 4 ≤
          (∑' s : ℕ, ∑ q : Fin d_e, ‖a s q‖ ^ 2) * (∑' s : ℕ, ∑ q : Fin d_e, ‖u s q‖ ^ 2) := by
        have hlim_lhs : Tendsto
            (fun M : ℕ ↦ ‖∑ s ∈ Finset.range M, ∑ q : Fin d_e, a s q * u s q‖ ^ 2)
            atTop (𝓝 (‖w‖ ^ 4)) := by
          have h1 := hw_sq_hasSum.tendsto_sum_nat.norm.pow 2
          have hnorm_w : ‖((‖w‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 = ‖w‖ ^ 4 := by
            rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]; ring
          rwa [hnorm_w] at h1
        have hlim_rhs :=
          ha_summable.hasSum.tendsto_sum_nat.mul hu_summable.hasSum.tendsto_sum_nat
        refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall fun M ↦ ?_)
        have htri : ‖∑ s ∈ Finset.range M, ∑ q : Fin d_e, a s q * u s q‖ ≤
            ∑ p ∈ Finset.range M ×ˢ (Finset.univ : Finset (Fin d_e)),
              ‖a p.1 p.2‖ * ‖u p.1 p.2‖ := by
          rw [Finset.sum_product]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ by rw [norm_mul]))
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq
          (Finset.range M ×ˢ (Finset.univ : Finset (Fin d_e)))
          (fun p ↦ ‖a p.1 p.2‖) (fun p ↦ ‖u p.1 p.2‖)
        simp only [Finset.sum_product] at htri hcs
        exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
      have hadj := adjoint_dftFilterCoeff_tsum_le hh he hN k w
      have hmul_σ : σ_e ^ 2 * ‖w‖ ^ 4 ≤ (‖Φ‖ * ‖w‖ ^ 2) * ‖x‖ ^ 2 := by
        calc σ_e ^ 2 * ‖w‖ ^ 4
            ≤ (σ_e ^ 2 * ∑' s : ℕ, ∑ q : Fin d_e, ‖a s q‖ ^ 2) *
                (∑' s : ℕ, ∑ q : Fin d_e, ‖u s q‖ ^ 2) := by
              nlinarith [sq_nonneg σ_e]
          _ ≤ (‖Φ‖ * ‖w‖ ^ 2) * ‖x‖ ^ 2 :=
              mul_le_mul hadj hu_tsum_le
                (tsum_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
                (mul_nonneg (norm_nonneg Φ) (sq_nonneg _))
      have hy_sq_le : ‖y‖ ^ 2 ≤ (Real.sqrt ‖Φ‖ / σ_e * ‖x‖) ^ 2 := by
        have hw_sq_le : σ_e ^ 2 * ‖w‖ ^ 2 ≤ ‖Φ‖ * ‖x‖ ^ 2 := by
          have hw2_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos hw_pos
          nlinarith
        rw [hyw, mul_pow, div_pow, Real.sq_sqrt (norm_nonneg Φ), div_mul_eq_mul_div,
          le_div_iff₀ (sq_pos_of_pos hσ)]
        linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg y) (by positivity) two_ne_zero).mp hy_sq_le
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hop_le 2
  rw [div_pow, Real.sq_sqrt (norm_nonneg Φ), le_div_iff₀ (sq_pos_of_pos hσ)] at hsq
  linarith

end RealLift

/-! ### 4. Noise Concentration Lemma -/

section Concentration

private lemma hansonWright_of_cov_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p d : ℕ} (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hA_ne : A ≠ 0) (hA : A.hilbertSchmidtEnergy (l2Basis p) ≠ ⊤)
    (hfrob_pos : 0 < A.hilbertSchmidtNorm ^ 2)
    {z : ℕ → Fin p → Ω → ℝ} {σ_e K : ℝ} (hK : 0 < K)
    (hind : iIndepFun (fun idx : ℕ × Fin p ↦ fun ω ↦ z idx.1 idx.2 ω) P)
    (hz : ∀ t q, HasSubgaussianMGF (z t q) ⟨K ^ 2, sq_nonneg K⟩ P)
    (hvar : ∀ t q, ∫ ω, z t q ω ^ 2 ∂P = σ_e ^ 2)
    {α : ℝ} (hα : 0 < α) :
    P.real {ω | α * A.hilbertSchmidtNorm ^ 2 ≤
        |‖semiInfiniteExt A z ω‖ ^ 2 - σ_e ^ 2 * A.hilbertSchmidtNorm ^ 2|} ≤
      2 * Real.exp (-min (α ^ 2 * A.hilbertSchmidtNorm ^ 2 / (144 * K ^ 4 * ‖A‖ ^ 2))
        (α * A.hilbertSchmidtNorm ^ 2 / (16 * √2 * K ^ 2 * ‖A‖ ^ 2))) := by
  have hprob : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let αSeq : ℕ → ℝ := fun n ↦ α * (1 - (n + 2 : ℝ)⁻¹)
  have hαSeq_pos : ∀ n, 0 < αSeq n := fun n ↦ by
    have hlt : (n + 2 : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    exact mul_pos hα (by linarith)
  have hαSeq_lt : ∀ n, αSeq n < α := fun n ↦ by
    have hpos : 0 < (n + 2 : ℝ)⁻¹ := by positivity
    dsimp only [αSeq]; nlinarith
  have hαSeq_tend : Tendsto αSeq atTop (𝓝 α) := by
    have hinv : Tendsto (fun n : ℕ ↦ (n + 2 : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [αSeq] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).const_mul α
  let B : ℝ → ℝ := fun u ↦
    2 * Real.exp (-min (u ^ 2 * A.hilbertSchmidtNorm ^ 2 / (144 * K ^ 4 * ‖A‖ ^ 2))
      (u * A.hilbertSchmidtNorm ^ 2 / (16 * √2 * K ^ 2 * ‖A‖ ^ 2)))
  have hB_cont : Continuous B := by fun_prop
  have hle_n : ∀ n : ℕ,
      P.real {ω | α * A.hilbertSchmidtNorm ^ 2 ≤
        |‖semiInfiniteExt A z ω‖ ^ 2 - σ_e ^ 2 * A.hilbertSchmidtNorm ^ 2|} ≤ B (αSeq n) := by
    intro n
    have hsub : {ω | α * A.hilbertSchmidtNorm ^ 2 ≤
          |‖semiInfiniteExt A z ω‖ ^ 2 - σ_e ^ 2 * A.hilbertSchmidtNorm ^ 2|} ⊆
        {ω | αSeq n * A.hilbertSchmidtNorm ^ 2 <
          |‖semiInfiniteExt A z ω‖ ^ 2 - σ_e ^ 2 * A.hilbertSchmidtNorm ^ 2|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact (mul_lt_mul_of_pos_right (hαSeq_lt n) hfrob_pos).trans_le hω
    exact (measureReal_mono hsub (measure_ne_top P _)).trans
      (semiInfinite_hansonWright_of_cov A hA_ne hA hK hind hz hvar (hαSeq_pos n))
  exact ge_of_tendsto ((hB_cont.tendsto α).comp hαSeq_tend) (Eventually.of_forall hle_n)

private lemma neZero_de_of_aliasedPSD_trace_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_y d_e : ℕ} [NeZero d_u]
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ}
    {N k : ℕ} (htr : 0 < (aliasedPSD P h e N k).trace.re) : NeZero d_e := by
  refine ⟨fun hde ↦ ?_⟩
  subst hde
  have hfn0 : ∀ t ω r, filteredNoise h e 0 t ω r = 0 := fun t ω r ↦ by
    rw [filteredNoise_def, show (fun M : ℕ ↦ ∑ s ∈ Finset.range M,
        (h s *ᵥ fun q : Fin 0 ↦ e 0 (t - (s : ℤ)) q ω) r) = fun _ ↦ 0 from
      funext fun _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Matrix.mulVec, dotProduct]]
    exact tendsto_const_nhds.limUnder_eq
  have hpsd0 : aliasedPSD P h e N k = 0 := by
    ext r₁ r₂; simp [aliasedPSD_apply, vecNormDft_def, normDft_def, hfn0]
  rw [hpsd0, Matrix.trace_zero, Complex.zero_re] at htr
  exact lt_irrefl 0 htr

/-- Concentration of the stacked frequency-domain noise matrix $V_k$ around
$\sqrt{\mathrm{tr}(\Phi_{v,N}(k))}$: for every $s > 0$,
$$\mathbb{P}\left\{\left|\|V_k\|_{\mathrm{op}} - \sqrt{\mathrm{tr}(\Phi_{v,N}(k))}\right| >
2 s \sqrt{\mathrm{tr}(\Phi_{v,N}(k))}\right\} \le
9^{2 d_u} \cdot 2 \exp\left(-\frac{1}{144} s^2 \frac{\sigma_e^4}{K^4}
\frac{\mathrm{tr}(\Phi_{v,N}(k))}{\|\Phi_{v,N}(k)\|_{\mathrm{op}}}\right).$$ -/
theorem noise_concentration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_y d_e : ℕ} [NeZero d_u]
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h)
    {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ} (he : IsSubgaussianNoise P e σ_e K)
    {N : ℕ} (hN : 0 < N) (k : ℕ)
    (htr : 0 < (aliasedPSD P h e N k).trace.re) {s : ℝ} (hs : 0 < s) :
    P.real {ω | 2 * s * Real.sqrt ((aliasedPSD P h e N k).trace.re) <
        |‖stackedRealDft N (fun i t r ↦ filteredNoise h e i (t : ℤ) ω r) k‖ -
          Real.sqrt ((aliasedPSD P h e N k).trace.re)|} ≤
      (9 : ℝ) ^ (2 * d_u) * 2 *
        Real.exp (-(1 / 144 : ℝ) * s ^ 2 * (σ_e ^ 4 / K ^ 4) *
          ((aliasedPSD P h e N k).trace.re / ‖aliasedPSD P h e N k‖)) := by
  have : NeZero d_e := neZero_de_of_aliasedPSD_trace_pos htr
  have he' := (isSubgaussianNoise_iff P e σ_e K).mp he
  have hσ_pos : 0 < σ_e := he'.1
  have hK_pos : 0 < K := he'.2.1
  have hσ_le_K : σ_e ≤ K := sigma_le_subgaussianParam he
  have ⟨hind, hsubg, _, hvar, _⟩ := groupedNoise_props he N
  have hprob : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let Φ := aliasedPSD P h e N k
  let tr : ℝ := Φ.trace.re
  have htr' : 0 < tr := htr
  have hsqrt_tr : 0 < Real.sqrt tr := Real.sqrt_pos.mpr htr'
  have hΦ_pos : 0 < ‖Φ‖ := by
    have hle : tr ≤ (d_y : ℝ) * ‖Φ‖ := by
      calc tr ≤ ‖Φ.trace‖ := Complex.re_le_norm Φ.trace
        _ ≤ (Fintype.card (Fin d_y) : ℝ) * ‖Φ‖ := Matrix.norm_trace_le_card_mul_l2_opNorm Φ
        _ = (d_y : ℝ) * ‖Φ‖ := by simp
    by_contra hnp
    push Not at hnp
    have h0 : ‖Φ‖ = 0 := le_antisymm hnp (norm_nonneg Φ)
    rw [h0, mul_zero] at hle; linarith
  let V : Ω → Matrix (Fin d_y) (Fin d_u) ℂ :=
    fun ω ↦ stackedRealDft N (fun i t r ↦ filteredNoise h e i (t : ℤ) ω r) k
  let M : Ω → Matrix (Fin d_u) (Fin d_u) ℂ :=
    fun ω ↦ (V ω)ᴴ * V ω - (tr : ℂ) • (1 : Matrix (Fin d_u) (Fin d_u) ℂ)
  have hM_herm : ∀ ω, (M ω).IsHermitian := fun ω ↦
    (Matrix.isHermitian_conjTranspose_mul_self (V ω)).sub (by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal])
  let β : ℝ := max s (s ^ 2)
  have hβ_pos : 0 < β := lt_max_of_lt_left hs
  have hevent_sub :
      {ω | 2 * s * Real.sqrt tr < |‖V ω‖ - Real.sqrt tr|} ⊆ {ω | 2 * β * tr ≤ ‖M ω‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    let z : ℝ := ‖V ω‖ / Real.sqrt tr
    have hz_nonneg : 0 ≤ z := div_nonneg (norm_nonneg _) hsqrt_tr.le
    have hz_sub : 2 * s ≤ |z - 1| := by
      have heq : ‖V ω‖ - Real.sqrt tr = (z - 1) * Real.sqrt tr := by
        dsimp only [z]; field_simp [hsqrt_tr.ne']
      rw [heq, abs_mul, abs_of_pos hsqrt_tr] at hω
      nlinarith
    have h2β_le : 2 * β ≤ |z ^ 2 - 1| := by
      refine le_trans ?_ (abs_sq_sub_one_ge_max hz_nonneg (by positivity) hz_sub)
      dsimp only [β]
      rw [mul_max_of_nonneg _ _ zero_le_two]
      exact max_le_max le_rfl (by nlinarith)
    have hsq_diff : 2 * β * tr ≤ |‖V ω‖ ^ 2 - tr| := by
      have h1 : ‖V ω‖ ^ 2 - tr = (z ^ 2 - 1) * tr := by
        dsimp only [z]
        rw [div_pow, Real.sq_sqrt htr'.le]
        field_simp [htr'.ne']
      rw [h1, abs_mul, abs_of_pos htr']
      exact mul_le_mul_of_nonneg_right h2β_le htr'.le
    obtain ⟨v, hv_norm, hv_eig, _⟩ := Matrix.exists_unit_eigenvector_conjTranspose_mul_self (V ω)
    have hMv : (M ω).toEuclideanLin v = (((‖V ω‖ ^ 2 - tr : ℝ) : ℂ)) • v := by
      have hlin : (M ω).toEuclideanLin v =
          ((V ω)ᴴ * V ω).toEuclideanLin v - (tr : ℂ) • v := by
        ext i
        simp [M, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.smul_mulVec]
      rw [hlin, hv_eig, ← sub_smul]
      push_cast; rfl
    have hop_ge : |‖V ω‖ ^ 2 - tr| ≤ ‖M ω‖ := by
      have h1 : ‖(M ω).toEuclideanLin v‖ ≤ ‖M ω‖ * ‖v‖ := (M ω).l2_opNorm_mulVec v
      rw [hMv, norm_smul, Complex.norm_real, Real.norm_eq_abs, hv_norm] at h1
      linarith
    exact hsq_diff.trans hop_ge
  obtain ⟨𝒩, h𝒩_sub, h𝒩_card, h𝒩_meas⟩ :=
    measureReal_l2_opNorm_hermitian_ge_le (P := P) M hM_herm
      (ε := (1 / 4 : ℝ)) (by norm_num) (by norm_num) (t := 2 * β * tr) (by positivity)
  have hcard_9 : (𝒩.card : ℝ) ≤ (9 : ℝ) ^ (2 * d_u) := by
    norm_num at h𝒩_card
    exact h𝒩_card
  let tailBound : ℝ := 2 * Real.exp (-(1 / 144 : ℝ) * s ^ 2 * (σ_e ^ 4 / K ^ 4) * (tr / ‖Φ‖))
  have hpoint_bound : ∀ ξ ∈ 𝒩,
      P.real {ω | (1 - 2 * (1 / 4 : ℝ)) * (2 * β * tr) ≤ ‖star ξ.ofLp ⬝ᵥ (M ω *ᵥ ξ.ofLp)‖} ≤
        tailBound := by
    intro ξ hξ_mem
    have hξ_norm : ‖ξ‖ = 1 := by simpa [Metric.mem_sphere] using h𝒩_sub hξ_mem
    let A := noiseLiftOp hh N k ξ
    have hF : σ_e ^ 2 * A.hilbertSchmidtNorm ^ 2 = tr :=
      sq_hilbertSchmidtNorm_noiseLiftOp hh he hN k hξ_norm
    have hF_eq : A.hilbertSchmidtNorm ^ 2 = tr / σ_e ^ 2 := by
      field_simp [hσ_pos.ne']; linarith
    have hF_pos : 0 < A.hilbertSchmidtNorm ^ 2 := by rw [hF_eq]; positivity
    have hA_ne : A ≠ 0 := fun h0 ↦ by
      rw [h0, ContinuousLinearMap.hilbertSchmidtNorm_zero] at hF_pos
      norm_num at hF_pos
    have hop_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA_ne
    have hop_A : σ_e ^ 2 * ‖A‖ ^ 2 ≤ ‖Φ‖ :=
      l2_opNorm_noiseLiftOp_le hh he hN k hξ_norm
    have hae_quad :
        ({ω | (1 - 2 * (1 / 4 : ℝ)) * (2 * β * tr) ≤
          ‖star ξ.ofLp ⬝ᵥ (M ω *ᵥ ξ.ofLp)‖} : Set Ω) =ᵐ[P]
        {ω | (β * σ_e ^ 2) * A.hilbertSchmidtNorm ^ 2 ≤
          |‖semiInfiniteExt A (groupedNoise e N) ω‖ ^ 2 -
            σ_e ^ 2 * A.hilbertSchmidtNorm ^ 2|} := by
      filter_upwards [semiInfiniteExt_noiseLiftOp_ae_eq hh he hN k ξ] with ω hω
      have hquad_M : ‖star ξ.ofLp ⬝ᵥ (M ω *ᵥ ξ.ofLp)‖ =
          |‖(EuclideanSpace.equiv (Fin d_y) ℂ).symm (V ω *ᵥ ξ.ofLp)‖ ^ 2 - tr| := by
        have h1 : star ξ.ofLp ⬝ᵥ (((V ω)ᴴ * V ω) *ᵥ ξ.ofLp) =
            ((‖(EuclideanSpace.equiv (Fin d_y) ℂ).symm (V ω *ᵥ ξ.ofLp)‖ ^ 2 : ℝ) : ℂ) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
            star_star, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
          simp only [dotProduct, Pi.star_apply]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rfl
        have h2 : star ξ.ofLp ⬝ᵥ (((tr : ℂ) • (1 : Matrix (Fin d_u) (Fin d_u) ℂ)) *ᵥ ξ.ofLp) =
            (tr : ℂ) := by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
            dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
            inner_self_eq_norm_sq_to_K, hξ_norm]
          simp
        have hsub_M : star ξ.ofLp ⬝ᵥ (M ω *ᵥ ξ.ofLp) =
            (((‖(EuclideanSpace.equiv (Fin d_y) ℂ).symm (V ω *ᵥ ξ.ofLp)‖ ^ 2 - tr : ℝ) : ℂ)) := by
          dsimp only [M]
          rw [Matrix.sub_mulVec, dotProduct_sub, h1, h2]
          push_cast; rfl
        rw [hsub_M, Complex.norm_real, Real.norm_eq_abs]
      have hlhs_simp : (1 - 2 * (1 / 4 : ℝ)) * (2 * β * tr) =
          (β * σ_e ^ 2) * A.hilbertSchmidtNorm ^ 2 := by
        rw [← hF]; ring
      rw [hlhs_simp, hquad_M, hF,
        show ‖(EuclideanSpace.equiv (Fin d_y) ℂ).symm (V ω *ᵥ ξ.ofLp)‖ ^ 2 =
          ‖semiInfiniteExt A (groupedNoise e N) ω‖ ^ 2 from hω.symm]
    rw [measureReal_congr hae_quad]
    have hhw := hansonWright_of_cov_ge_le A hA_ne
      (noiseLiftOp_hilbertSchmidtEnergy_ne_top hh N k ξ) hF_pos hK_pos hind hsubg hvar
      (α := β * σ_e ^ 2) (by positivity)
    refine hhw.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
    rw [show -(1 / 144 : ℝ) * s ^ 2 * (σ_e ^ 4 / K ^ 4) * (tr / ‖Φ‖) =
      -((1 / 144 : ℝ) * s ^ 2 * (σ_e ^ 4 / K ^ 4) * (tr / ‖Φ‖)) by ring]
    refine neg_le_neg ?_
    have hmin_β : min (β ^ 2) β = s ^ 2 := by
      dsimp only [β]
      by_cases hs1 : s ≤ 1
      · have hs2 : s ^ 2 ≤ s := by nlinarith
        rw [max_eq_left hs2, min_eq_left hs2]
      · push Not at hs1
        have hs2 : s ≤ s ^ 2 := by nlinarith
        have hs4 : s ^ 2 ≤ (s ^ 2) ^ 2 := by nlinarith
        rw [max_eq_right hs2, min_eq_right hs4]
    refine le_min ?_ ?_
    · have hs_le_β2 : s ^ 2 ≤ β ^ 2 := by rw [← hmin_β]; exact min_le_left _ _
      calc (1 / 144 : ℝ) * s ^ 2 * (σ_e ^ 4 / K ^ 4) * (tr / ‖Φ‖)
          ≤ (1 / 144 : ℝ) * β ^ 2 * (σ_e ^ 4 / K ^ 4) * (tr / ‖Φ‖) := by gcongr
        _ = (β * σ_e ^ 2) ^ 2 * (tr / σ_e ^ 2) / (144 * K ^ 4 * (‖Φ‖ / σ_e ^ 2)) := by
            field_simp [hσ_pos.ne', hK_pos.ne', hΦ_pos.ne']
        _ ≤ (β * σ_e ^ 2) ^ 2 * A.hilbertSchmidtNorm ^ 2 / (144 * K ^ 4 * ‖A‖ ^ 2) := by
            rw [hF_eq]
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            exact mul_le_mul_of_nonneg_left
              ((le_div_iff₀' (sq_pos_of_pos hσ_pos)).mpr hop_A) (by positivity)
    · have hs_le_β : s ^ 2 ≤ β := by rw [← hmin_β]; exact min_le_right _ _
      have h144_le : (1 / 144 : ℝ) ≤ (16 * √2)⁻¹ := by
        rw [one_div, inv_le_inv₀ (by norm_num) (by positivity)]
        have hsq : (16 * √2) ^ 2 ≤ (144 : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).mp hsq
      have hrat_le : σ_e ^ 4 / K ^ 4 ≤ σ_e ^ 2 / K ^ 2 := by
        have h1 : σ_e / K ≤ 1 := (div_le_one hK_pos).mpr hσ_le_K
        calc σ_e ^ 4 / K ^ 4 = (σ_e / K) ^ 2 * (σ_e / K) ^ 2 := by rw [← div_pow]; ring
          _ ≤ (σ_e / K) ^ 2 * 1 ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 2) (sq_nonneg _)
          _ = σ_e ^ 2 / K ^ 2 := by rw [one_pow, mul_one, div_pow]
      calc (1 / 144 : ℝ) * s ^ 2 * (σ_e ^ 4 / K ^ 4) * (tr / ‖Φ‖)
          ≤ (16 * √2)⁻¹ * β * (σ_e ^ 2 / K ^ 2) * (tr / ‖Φ‖) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul h144_le hs_le_β (sq_nonneg s) (by positivity))
                hrat_le (by positivity) (by positivity))
              (by positivity)
        _ = (β * σ_e ^ 2) * (tr / σ_e ^ 2) / (16 * √2 * K ^ 2 * (‖Φ‖ / σ_e ^ 2)) := by
            field_simp [hσ_pos.ne', hK_pos.ne', hΦ_pos.ne']
        _ ≤ (β * σ_e ^ 2) * A.hilbertSchmidtNorm ^ 2 / (16 * √2 * K ^ 2 * ‖A‖ ^ 2) := by
            rw [hF_eq]
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            exact mul_le_mul_of_nonneg_left
              ((le_div_iff₀' (sq_pos_of_pos hσ_pos)).mpr hop_A) (by positivity)
  calc P.real {ω | 2 * s * Real.sqrt tr < |‖V ω‖ - Real.sqrt tr|}
      ≤ P.real {ω | 2 * β * tr ≤ ‖M ω‖} := measureReal_mono hevent_sub (measure_ne_top P _)
    _ ≤ ∑ ξ ∈ 𝒩, P.real {ω | (1 - 2 * (1 / 4 : ℝ)) * (2 * β * tr) ≤
          ‖star ξ.ofLp ⬝ᵥ (M ω *ᵥ ξ.ofLp)‖} := h𝒩_meas
    _ ≤ ∑ _ξ ∈ 𝒩, tailBound := Finset.sum_le_sum hpoint_bound
    _ = (𝒩.card : ℝ) * tailBound := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (9 : ℝ) ^ (2 * d_u) * tailBound := mul_le_mul_of_nonneg_right hcard_9 (by positivity)
    _ = (9 : ℝ) ^ (2 * d_u) * 2 *
          Real.exp (-(1 / 144 : ℝ) * s ^ 2 * (σ_e ^ 4 / K ^ 4) * (tr / ‖Φ‖)) := by
        dsimp only [tailBound]; ring

end Concentration

end Papers.arxiv_2404_01100
