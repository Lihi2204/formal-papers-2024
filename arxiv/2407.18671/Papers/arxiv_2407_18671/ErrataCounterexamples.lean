module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose C. Garay, Hannah Mohr, Daniel
   Peterseim, Christoph Zimmer, "Hierarchical Super-Localized Orthogonal Decomposition Method",
   arXiv:2407.18671v1, https://arxiv.org/abs/2407.18671v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_18671.CompressionError
public import Papers.arxiv_2407_18671.Witnesses
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.TestFunction
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Formal Counterexamples and Section 4 Witnesses (`arXiv:2407.18671`)

Constructs genuine-carrier counterexamples on Sobolev spaces $(0, 1)^1$, $(0, 2)^1$, and 3D
Cartesian SPD matrices documenting four mathematical discrepancies in `arXiv:2407.18671`, together
with the joint Section 3.2–4 non-vacuity witness on $(0, 1)^1$:

1. **Thresholding matrix count (`Eq. 4.17` and `Theorem 4.10`)**: defining $N_\epsilon$ as the
   maximum number of nonzeros per row/column of the retained matrix $\mathbb{S}_\epsilon$ rather
   than the discarded matrix $S_k - \mathbb{S}_\epsilon$ fails whenever all entries of $S_k$ have
   magnitude strictly below $\epsilon$ (`erratum_thresholdMatrix_opNorm_bound_false`,
   `erratum_stage4_error_bound_false`).
2. **Interior-patch Poincaré inequality (`Eq. 2.9`, proof of `Lemma 2.2`)**: applying the
   Dirichlet Poincaré–Friedrichs inequality on an interior patch $\omega \subsetneq \Omega$ to
   $v|_{\omega}$ for $v \in H^1(\Omega)$ fails for functions constant on $\omega$
   (`erratum_interior_patch_poincare_false`).
3. **Multi-level patch overlap multiplicity (`Eq. 4.3`, `Eq. 4.6`, and `Eq. 4.19`)**:
   across $L + 1$ hierarchy levels with $L \ge 2$, the multi-level overlap multiplicity and
   $L^2$-restriction sum can exceed the single-level element-per-patch bound $N_E$
   (`erratum_multilevel_overlap_exceeds_NE`).
4. **3D Krylov CG sparsity bound (`Eq. 4.11` / `nnz-bound`)**: the linear-in-$k$ bound
   $8(2^d - 1)(2(2k - 1)m_j^2 + m_j)$ fails in $d = 3$ (e.g. $k = 2$, $m_j = 1$, $5^3 \times 7$
   Cartesian block, where $\mathrm{nnz}(\mathbf{c}^{(p,2)}) \ge 874 > 392$), whereas the repaired
   bound `card_support_cgIterate_cartesian_le` holds with $(2^d - 1)(4(k - 1)m_j + 1)^d = 875$
   (`erratum_nnz_bound_d3_false`).

## Main declarations

* `erratum_thresholdMatrix_opNorm_bound_false`: refutes the literal `Eq. 4.17` bound using the
  retained matrix nonzero count `maxRowColNNZ (thresholdMatrix S ε)`.
* `erratum_stage4_error_bound_false`: refutes the literal `Theorem 4.10` bound on $H^1_0((0, 1))$
  when $N_\epsilon = 0$ and $\|\bar{\mathcal{S}} f - \mathcal{S}_\epsilon f\|_a > 0$.
* `erratum_interior_patch_poincare_false`: constructs $v \in H^1_0((0, 2))$ identically equal to
  $1$ on $\omega = (1/2, 3/2) \subsetneq (0, 2)$, giving $\|v|_{\omega}\|_{a_\omega} = 0$ and
  $\|v|_{\omega}\|_{H^1(\omega)} = 1$.
* `erratum_multilevel_overlap_exceeds_NE`: constructs an explicit point $x = 1/3 \in (0, 1)$ and
  unit-norm $f \in L^2(0, 1)$ whose multi-level overlap count and $L^2$-restriction sum exceed
  $N_E = 2$ for $L \ge 2$.
* `erratum_nnz_bound_d3_false`: constructs a 3D Cartesian SPD matrix $M$ on $(5^3 \times 7)$ with
  edge radius $r_0 = 2 m_j = 2$ whose $2$-step CG iterate has $874 > 392$ nonzeros, refuting
  literal `Eq. 4.11` while satisfying `card_support_cgIterate_cartesian_le`.
* `unitInterval_hslod_and_compression_nonvacuous`: joint non-vacuity witness on $(0, 1)^1$ for
  `hslod_localization_error_le`, `stage1Op_error_le`, `energyNorm_stage1Op_sub_stage2Op_le`,
  `energyNorm_stage2Op_sub_stage3Op_cg_le`, `energyNorm_stage3Op_sub_stage4Op_le`, and
  `overall_compression_error_stage3_le`.

## Source correspondence

Formalizes the counterexamples and Section 3.2–4 witnesses analyzed in
`Papers/arxiv-2407.18671/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2407_18671

open scoped Real InnerProductSpace ENNReal Matrix Matrix.Norms.L2Operator Distributions
open scoped Topology
open MeasureTheory Metric Set TopologicalSpace Function TauCeti TauCeti.PDE FiniteElement

private lemma proj_opNorm_le_one {d : ℕ} (i : Fin d) :
    ‖EuclideanSpace.proj (𝕜 := ℝ) i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  rw [one_mul]; exact PiLp.norm_apply_le y i

private lemma isFiniteMeasure_restrict_openBox {d : ℕ} (a b : Fin d → ℝ) :
    IsFiniteMeasure (volume.restrict
      (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d)))) :=
  ⟨by rw [Measure.restrict_apply_univ]
      exact lt_top_iff_ne_top.mpr (FiniteElement.volume_openBox_ne_top a b)⟩

/-! ### Section 2: Formal Counterexamples for Source Discrepancies -/

/-- **Counterexample 1a (matrix thresholding count, `Eq. 4.17`)**: when all entries of $S$ have
magnitude strictly smaller than $\epsilon$, the retained matrix $\mathbb{S}_\epsilon$ is zero, so
$\mathrm{maxRowColNNZ}(\mathbb{S}_\epsilon) \cdot \epsilon = 0 < \|\mathbb{S}_\epsilon - S\|_2$.
In contrast, `l2_opNorm_thresholdMatrix_sub_le` holds with
$\mathrm{maxRowColNNZ}(S - \mathbb{S}_\epsilon) = 2$. -/
theorem erratum_thresholdMatrix_opNorm_bound_false :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
    let ε : ℝ := 1
    0 < ε ∧ thresholdMatrix S ε = 0 ∧ maxRowColNNZ (thresholdMatrix S ε) = 0 ∧
      maxRowColNNZ (discardedMatrix S ε) = 2 ∧
      (maxRowColNNZ (thresholdMatrix S ε) : ℝ) * ε < ‖thresholdMatrix S ε - S‖ := by
  intro S ε
  have hthresh : thresholdMatrix S ε = 0 := by
    ext i j; rw [thresholdMatrix_apply, Matrix.zero_apply, ite_eq_left_iff.mpr]
    intro hnot; dsimp [S, ε] at hnot; norm_num at hnot
  have hnnz_thresh : maxRowColNNZ (thresholdMatrix S ε) = 0 := by
    rw [hthresh, maxRowColNNZ_def]; simp [supportFinset_def]
  have hnnz_disc : maxRowColNNZ (discardedMatrix S ε) = 2 := by
    rw [discardedMatrix_def, hthresh, sub_zero, maxRowColNNZ_def]
    have hrow : ∀ i : Fin 2, (supportFinset fun j : Fin 2 ↦ S i j).card = 2 := fun i ↦ by
      have huniv : (supportFinset fun j : Fin 2 ↦ S i j) = Finset.univ := by
        ext j; simp [S]
      rw [huniv, Finset.card_fin]
    have hcol : ∀ j : Fin 2, (supportFinset fun i : Fin 2 ↦ S i j).card = 2 := fun j ↦ by
      have huniv : (supportFinset fun i : Fin 2 ↦ S i j) = Finset.univ := by
        ext i; simp [S]
      rw [huniv, Finset.card_fin]
    have hsup_eq : ∀ f : Fin 2 → ℕ, (∀ i, f i = 2) → Finset.univ.sup f = 2 := fun f hf ↦
      le_antisymm (Finset.sup_le fun i _ ↦ (hf i).le)
        ((hf 0).symm.trans_le (Finset.le_sup (Finset.mem_univ (0 : Fin 2))))
    simp only [hsup_eq _ hrow, hsup_eq _ hcol, max_self]
  have hnorm_ge : (1 : ℝ) ≤ ‖thresholdMatrix S ε - S‖ := by
    rw [hthresh, zero_sub]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    have hx_norm : ‖x‖ = Real.sqrt 2 := by rw [EuclideanSpace.norm_eq]; simp [x]
    have hmul : (EuclideanSpace.equiv (Fin 2) ℝ).symm ((-S) *ᵥ x) = -x := by
      ext i; simp [x, S, Matrix.mulVec, dotProduct]
    have hle := (-S).l2_opNorm_mulVec x
    rw [hmul, norm_neg, hx_norm] at hle
    have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  refine ⟨by norm_num, hthresh, hnnz_thresh, hnnz_disc, ?_⟩
  rw [hnnz_thresh]; simp only [Nat.cast_zero, zero_mul]; linarith

private lemma stage4_counterexample_hinner_nonneg :
    0 ≤ ⟪W1p.value (hat1DBasis 0 : W1p volume unitIntervalDomain 2),
      W1p.value (hat1DBasis 1 : W1p volume unitIntervalDomain 2)⟫_ℝ := by
  have hposL : 0 < unitIntervalStepElliptic.energyNorm
      (hat1DLeft : W1p volume unitIntervalDomain 2) :=
    lt_of_le_of_ne (unitIntervalStepElliptic.energyNorm_nonneg _)
      (Ne.symm (mt (unitIntervalStepElliptic.energyNorm_eq_zero_iff hat1DLeft).mp
        hat1DLeft_ne_zero))
  have hposR : 0 < unitIntervalStepElliptic.energyNorm
      (hat1DRight : W1p volume unitIntervalDomain 2) :=
    lt_of_le_of_ne (unitIntervalStepElliptic.energyNorm_nonneg _)
      (Ne.symm (mt (unitIntervalStepElliptic.energyNorm_eq_zero_iff hat1DRight).mp
        hat1DRight_ne_zero))
  rw [L2.inner_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hat1DBasis0_value_ae, hat1DBasis1_value_ae] with x h0 h1
  rw [RCLike.inner_apply, conj_trivial, h1, h0]
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hposR.le) (tentFun_nonneg _ _ _ _))
    (mul_nonneg (inv_nonneg.mpr hposL.le) (tentFun_nonneg _ _ _ _))

private lemma sum_sigma_fin1_fin2 (g : (Σ _ : Fin 1, Fin 2) → ℝ) :
    ∑ p : Σ _ : Fin 1, Fin 2, g p = g ⟨0, 0⟩ + g ⟨0, 1⟩ := by
  rw [Fintype.sum_sigma, Fin.sum_univ_one, Fin.sum_univ_two]

private lemma reconstruct_zero {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {I : Type*} [Fintype I] (φ : I → W1p0 volume Ω 2) :
    reconstruct φ (0 : I → ℝ) = 0 := by
  rw [reconstruct_def]
  have hsm : ∀ u : W1p0 volume Ω 2, (0 : ℝ) • u = 0 := fun u ↦ zero_smul ℝ u
  exact Finset.sum_eq_zero fun i _ ↦ hsm (φ i)

private lemma stage4Op_zero_matrix {n : ℕ} {I : Type*} [Fintype I]
    (E : EllipticCoefficient n) (φ : I → W1p0 volume E.domain 2)
    (S_k : Matrix I I ℝ) (ε : ℝ) (h0 : thresholdMatrix S_k ε = 0)
    (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    stage4Op E φ S_k ε f = 0 := by
  rw [stage4Op_def, h0]
  exact (compressedOp_def E φ 0 f).trans
    ((congrArg (reconstruct φ) (Matrix.zero_mulVec (loadVec E φ f))).trans
      (reconstruct_zero φ))

private lemma mulVec_half_ones_loadVec {n : ℕ} (E : EllipticCoefficient n)
    (φ : (Σ _ : Fin 1, Fin 2) → W1p0 volume E.domain 2) :
    ((Matrix.of fun (_ _ : Σ _ : Fin 1, Fin 2) ↦ (1 / 2 : ℝ)) *ᵥ
      loadVec E φ (W1p.value (φ ⟨0, 0⟩ : W1p volume E.domain 2))) ⟨0, 0⟩ =
      (1 / 2 : ℝ) * (‖W1p.value (φ ⟨0, 0⟩ : W1p volume E.domain 2)‖ ^ 2 +
        ⟪W1p.value (φ ⟨0, 0⟩ : W1p volume E.domain 2),
          W1p.value (φ ⟨0, 1⟩ : W1p volume E.domain 2)⟫_ℝ) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, loadVec_apply]
  have hdot := sum_sigma_fin1_fin2
    (fun x ↦ (1 / 2 : ℝ) * ⟪W1p.value (φ ⟨0, 0⟩ : W1p volume E.domain 2),
      W1p.value (φ x : W1p volume E.domain 2)⟫_ℝ)
  exact hdot.trans (by rw [real_inner_self_eq_norm_sq]; ring)

private lemma compressedOp_half_ones_ne_zero {n : ℕ} (E : EllipticCoefficient n)
    (φ : (Σ _ : Fin 1, Fin 2) → W1p0 volume E.domain 2) (hφ : LinearIndependent ℝ φ)
    (hinner : 0 ≤ ⟪W1p.value (φ ⟨0, 0⟩ : W1p volume E.domain 2),
      W1p.value (φ ⟨0, 1⟩ : W1p volume E.domain 2)⟫_ℝ)
    (hne : W1p.value (φ ⟨0, 0⟩ : W1p volume E.domain 2) ≠ 0) :
    compressedOp E φ (Matrix.of fun _ _ ↦ (1 / 2 : ℝ))
      (W1p.value (φ ⟨0, 0⟩ : W1p volume E.domain 2)) ≠ 0 := by
  intro h0
  rw [compressedOp_def, reconstruct_def] at h0
  have hcoeff := Fintype.linearIndependent_iff.mp hφ _ h0 ⟨0, 0⟩
  rw [mulVec_half_ones_loadVec] at hcoeff
  nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hne)]

/-- **Counterexample 1b (Stage-4 compression error bound, `Theorem 4.10`)**: on $\Omega = (0, 1)$
with the two-function energy-orthonormal hat basis $\hat{\varphi}$,
$S_k = \frac{1}{2}\mathbf{1}_{2\times 2}$, $\epsilon = 1$, and
$f = W^{1,2}.\mathrm{value}(\hat{\varphi}_0)$, we have
$N_\epsilon = \mathrm{maxRowColNNZ}(\mathbb{S}_\epsilon) = 0$ (making the literal Theorem 4.10
right-hand side equal to $0$), while $\|\bar{\mathcal{S}} f - \mathcal{S}_\epsilon f\|_a > 0$. -/
theorem erratum_stage4_error_bound_false :
    let E := unitIntervalStepElliptic
    let φ : (Σ _ : Fin 1, Fin 2) → W1p0 volume E.domain 2 := fun p ↦ hat1DBasis p.2
    let S_k : Matrix (Σ _ : Fin 1, Fin 2) (Σ _ : Fin 1, Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
    let ε : ℝ := 1
    let f : Lp ℝ 2 (volume.restrict E.domSet) :=
      W1p.value (hat1DBasis 0 : W1p volume unitIntervalDomain 2)
    LinearIndependent ℝ φ ∧
      (∀ p : Σ _ : Fin 1, Fin 2, E.energyNorm (φ p : W1p volume E.domain 2) = 1) ∧
      0 < ε ∧ maxRowColNNZ (thresholdMatrix S_k ε) = 0 ∧
      0 < E.energyNorm ((compressedOp E φ S_k f : W1p volume E.domain 2) -
        (stage4Op E φ S_k ε f : W1p volume E.domain 2)) := by
  intro E φ S_k ε f
  have hφ : LinearIndependent ℝ φ := by
    let e : (Σ _ : Fin 1, Fin 2) ≃ Fin 2 :=
      ⟨fun p ↦ p.2, fun i ↦ ⟨0, i⟩, fun ⟨a, _⟩ ↦ by fin_cases a; rfl, fun _ ↦ rfl⟩
    exact linearIndependent_hat1DBasis.comp e e.injective
  have hthresh : thresholdMatrix S_k ε = 0 := by
    ext p q; rw [thresholdMatrix_apply, Matrix.zero_apply, ite_eq_left_iff.mpr]
    intro hnot; dsimp [S_k, ε] at hnot; norm_num at hnot
  have hnnz : maxRowColNNZ (thresholdMatrix S_k ε) = 0 := by
    rw [hthresh, maxRowColNNZ_def]; simp [supportFinset_def]
  have hstage4 : stage4Op E φ S_k ε f = 0 := stage4Op_zero_matrix E φ S_k ε hthresh f
  have hcomp_ne : compressedOp E φ S_k f ≠ 0 :=
    compressedOp_half_ones_ne_zero E φ hφ
      stage4_counterexample_hinner_nonneg hat1DBasis0_value_ne_zero
  refine ⟨hφ, fun p ↦ energyNorm_hat1DBasis p.2, by norm_num, hnnz, ?_⟩
  rw [hstage4, Submodule.coe_zero, sub_zero]
  exact lt_of_le_of_ne (E.energyNorm_nonneg _)
    (Ne.symm (mt (E.energyNorm_eq_zero_iff _).mp hcomp_ne))

private lemma energyNorm_restrict_eq_zero_of_gradient_eq_zero
    (E : EllipticCoefficient 0) {ω : Opens (EuclideanSpace ℝ (Fin (0 + 1)))}
    (hω : ω ≤ E.domain) (u : W1p volume (E.restrict ω hω).domain 2)
    (hgrad : W1p.gradient u = 0) :
    (E.restrict ω hω).energyNorm u = 0 := by
  have hle := (E.restrict ω hω).energyNorm_le_sqrt_beta_mul_norm_gradient u
  rw [hgrad, norm_zero, mul_zero] at hle
  exact le_antisymm hle ((E.restrict ω hω).energyNorm_nonneg u)

private lemma interior_patch_bump_witness
    (Ω : Opens (EuclideanSpace ℝ (Fin (0 + 1))))
    (hΩ : Ω = FiniteElement.openBox (0 : Fin (0 + 1) → ℝ) (fun _ ↦ (2 : ℝ)))
    (ω : Opens (EuclideanSpace ℝ (Fin (0 + 1))))
    (hω_eq : ω = FiniteElement.openBox (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (3 / 2 : ℝ)))
    (hω : ω ≤ Ω) :
    ∃ v : W1p0 volume Ω 2,
      (∀ᵐ x ∂volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (0 + 1)))),
        W1p.value (W1p.restrictL hω (v : W1p volume Ω 2)) x = 1) ∧
      W1p.gradient (W1p.restrictL hω (v : W1p volume Ω 2)) = 0 ∧
      ‖W1p.restrictL hω (v : W1p volume Ω 2)‖ = 1 := by
  have : IsFiniteMeasure (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (0 + 1))))) := by
    rw [hω_eq]; exact isFiniteMeasure_restrict_openBox _ _
  let c : EuclideanSpace ℝ (Fin (0 + 1)) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let b : ContDiffBump c := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  have hb_sub : tsupport (b : EuclideanSpace ℝ (Fin (0 + 1)) → ℝ) ⊆ Ω := by
    rw [b.tsupport_eq]; intro x hx; rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have hcoord : |x 0 - 1| ≤ 3 / 4 := by
      have hle := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (0 + 1))).le_opNorm (x - c)
      exact (hle.trans (mul_le_of_le_one_left (norm_nonneg _) (proj_opNorm_le_one 0))).trans hx
    rw [hΩ, SetLike.mem_coe, FiniteElement.mem_openBox_iff]
    intro i; fin_cases i
    rw [abs_le] at hcoord
    have hx0 : x ⟨0, Nat.zero_lt_one⟩ = x 0 := rfl
    simp only [Pi.zero_apply]; rw [hx0]; constructor <;> linarith
  let φ : 𝓓(Ω, ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, hb_sub⟩
  let v : W1p0 volume Ω 2 :=
    ⟨W1p.ofTestFunctionₗ volume Ω 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  have hrest_eq : W1p.restrictL hω (v : W1p volume Ω 2) =
      W1p.const (mu := volume) (Omega := ω) (p := 2) (1 : ℝ) := by
    refine W1p.restrictL_eq_of_value_ae_eq hω ?_
    have hv_ae := (W1p.value_ofTestFunctionₗ_ae (p := (2 : ℝ≥0∞)) φ).filter_mono
      (MeasureTheory.ae_mono (Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr hω)))
    have hconst_ae : W1p.value (W1p.const (mu := volume) (Omega := ω) (p := 2) (1 : ℝ)) =ᵐ[
        volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (0 + 1))))] fun _ ↦ (1 : ℝ) := by
      rw [W1p.value_const]
      exact Lp.coeFn_const 2 (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (0 + 1))))) (1 : ℝ)
    filter_upwards [hv_ae, hconst_ae, ae_restrict_mem ω.isOpen.measurableSet] with x hx1 hx2 hxω
    rw [hx1, hx2]; refine b.one_of_mem_closedBall ?_; rw [Metric.mem_closedBall, dist_eq_norm]
    rw [hω_eq, SetLike.mem_coe, FiniteElement.mem_openBox_iff] at hxω
    have hnorm : ‖x - c‖ = |x 0 - 1| := by
      rw [EuclideanSpace.norm_eq]; simp [c, Real.sqrt_sq_eq_abs]
    have h0 := (hxω 0).1
    have h1 := (hxω 0).2
    dsimp [b] at *
    rw [hnorm, abs_le]; constructor <;> linarith
  have hae_one : ∀ᵐ x ∂volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (0 + 1)))),
      W1p.value (W1p.restrictL hω (v : W1p volume Ω 2)) x = 1 := by
    rw [hrest_eq, W1p.value_const]
    filter_upwards [Lp.coeFn_const 2 (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (0 + 1)))))
      (1 : ℝ)] with x hx; exact hx
  have hgrad : W1p.gradient (W1p.restrictL hω (v : W1p volume Ω 2)) = 0 := by
    rw [hrest_eq, W1p.gradient_const]
  have hnorm_one : ‖W1p.restrictL hω (v : W1p volume Ω 2)‖ = 1 := by
    rw [hrest_eq]
    have hsq := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
      (W1p.const (mu := volume) (Omega := ω) (p := 2) (1 : ℝ))
    have hgrad0 : ‖W1p.gradient (W1p.const (mu := volume) (Omega := ω) (p := 2) (1 : ℝ))‖ = 0 := by
      rw [W1p.gradient_const, norm_zero]
    have hvol : volume.real (ω : Set (EuclideanSpace ℝ (Fin (0 + 1)))) = 1 := by
      rw [hω_eq, Measure.real_def, FiniteElement.volume_openBox]; simp; norm_num
    have hval1 : ‖W1p.value (W1p.const (mu := volume) (Omega := ω) (p := 2) (1 : ℝ))‖ = 1 := by
      rw [W1p.value_const, Lp.norm_const' 2 _ (1 : ℝ) (by norm_num) (by norm_num)]
      simp only [norm_one, one_mul, ENNReal.toReal_ofNat]
      rw [Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def, hvol]
      norm_num
    rw [hgrad0, hval1] at hsq
    nlinarith [norm_nonneg (W1p.const (mu := volume) (Omega := ω) (p := 2) (1 : ℝ))]
  exact ⟨v, hae_one, hgrad, hnorm_one⟩

/-- **Counterexample 2 (interior-patch Poincaré step, `Eq. 2.9` in proof of `Lemma 2.2`)**: on
$\Omega = (0, 2)^1$ and interior patch $\omega = (1/2, 3/2)^1 \subsetneq \Omega$, there exists a
genuine $v \in H^1_0(\Omega)$ that is identically $1$ on $\omega$, so
$\|v|_\omega\|_{a_\omega} = 0$ while $\|v|_\omega\|_{H^1(\omega)} = 1$. Thus no inequality
$\|v|_\omega\|_{H^1(\omega)} \le C \|v|_\omega\|_{a_\omega}$ holds on $H^1(\omega)$. -/
theorem erratum_interior_patch_poincare_false :
    let Ω : Opens (EuclideanSpace ℝ (Fin (0 + 1))) :=
      FiniteElement.openBox (0 : Fin (0 + 1) → ℝ) (fun _ ↦ (2 : ℝ))
    let ω : Opens (EuclideanSpace ℝ (Fin (0 + 1))) :=
      FiniteElement.openBox (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (3 / 2 : ℝ))
    let hω : ω ≤ Ω := fun x hx ↦ by
      rw [FiniteElement.mem_openBox_iff] at hx ⊢
      intro i; obtain ⟨h1, h2⟩ := hx i; simp only [Pi.zero_apply]; constructor <;> linarith
    let E : EllipticCoefficient 0 := {
      domain := Ω, isBounded := FiniteElement.isBounded_openBox _ _, coeff := fun _ ↦ 1,
      alpha := 1, beta := 1, measurable := aestronglyMeasurable_const,
      symm := Filter.Eventually.of_forall fun _ ↦ Matrix.isSymm_one,
      elliptic := by
        simpa using uniformlyEllipticOn_const_smul_one_self
          (Ω : Set (EuclideanSpace ℝ (Fin (0 + 1)))) (c := (1 : ℝ)) zero_lt_one
    }
    ∃ v : W1p0 volume Ω 2,
      (∀ᵐ x ∂volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (0 + 1)))),
        W1p.value (W1p.restrictL hω (v : W1p volume Ω 2)) x = 1) ∧
      W1p.gradient (W1p.restrictL hω (v : W1p volume Ω 2)) = 0 ∧
      (E.restrict ω hω).energyNorm (W1p.restrictL hω (v : W1p volume Ω 2)) = 0 ∧
      ‖W1p.restrictL hω (v : W1p volume Ω 2)‖ = 1 ∧
      ∀ C : ℝ, C * (E.restrict ω hω).energyNorm (W1p.restrictL hω (v : W1p volume Ω 2)) <
        ‖W1p.restrictL hω (v : W1p volume Ω 2)‖ := by
  intro Ω ω hω E
  have hv := interior_patch_bump_witness Ω rfl ω rfl hω
  rcases hv with ⟨v, hae_one, hgrad, hnorm_one⟩
  have henergy : (E.restrict ω hω).energyNorm (W1p.restrictL hω (v : W1p volume Ω 2)) = 0 :=
    energyNorm_restrict_eq_zero_of_gradient_eq_zero E hω
      (W1p.restrictL hω (v : W1p volume Ω 2)) hgrad
  exact ⟨v, hae_one, hgrad, henergy, hnorm_one, fun C ↦ by rw [henergy, hnorm_one]; linarith⟩

private lemma two_pow_mod_three_ne_zero (k : ℕ) : 2 ^ k % 3 ≠ 0 := by
  induction k with | zero => decide | succ k ih => rw [pow_succ]; omega

private lemma hNE_zero_helper (L : ℕ) (q : Fin (L + 1)) (hq : q = 0)
    (j : (dyadicUnitIntervalHierarchy L).Idx q) :
    (((dyadicUnitIntervalHierarchy L).mesh 0).cellsIn
      (((dyadicUnitIntervalHierarchy L).mesh q).patchDomain {j})).card ≤ 2 := by
  subst hq
  rw [CartesianMesh.cellsIn_patchDomain, Finset.card_singleton]
  norm_num

private lemma hNE_succ_helper (L : ℕ) (ℓ' : Fin L) (q : Fin (L + 1)) (hq : q = ℓ'.castSucc)
    (j : (dyadicUnitIntervalHierarchy L).Idx q) :
    (((dyadicUnitIntervalHierarchy L).mesh ℓ'.succ).cellsIn
      (((dyadicUnitIntervalHierarchy L).mesh q).patchDomain {j})).card ≤ 2 := by
  subst hq
  have hsub : ((dyadicUnitIntervalHierarchy L).mesh ℓ'.succ).cellsIn
      (((dyadicUnitIntervalHierarchy L).mesh ℓ'.castSucc).patchDomain {j}) ⊆
      (dyadicUnitIntervalHierarchy L).children ℓ' j := fun K hK ↦ by
    rw [CartesianMesh.mem_cellsIn_iff] at hK
    rw [DyadicMeshHierarchy.mem_children_iff]
    by_contra hne
    have hdisj :=
      ((dyadicUnitIntervalHierarchy L).mesh ℓ'.castSucc).disjoint_cell_patchDomain_of_notMem
        (S := ({j} : Finset ((dyadicUnitIntervalHierarchy L).Idx ℓ'.castSucc)))
        (i := (dyadicUnitIntervalHierarchy L).parent ℓ' K) (by rw [Finset.mem_singleton]; exact hne)
    obtain ⟨_, hy⟩ := ((dyadicUnitIntervalHierarchy L).mesh ℓ'.succ).cell_nonempty K
    exact Set.disjoint_left.mp hdisj ((dyadicUnitIntervalHierarchy L).child_le_parent ℓ' K hy)
      (hK hy)
  exact (Finset.card_le_card hsub).trans
    (le_of_eq ((dyadicUnitIntervalHierarchy L).card_children_eq ℓ' j))

private lemma norm_restrictL2_congr {n : ℕ} (E : EllipticCoefficient n)
    {ω₁ ω₂ : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (heq : ω₁ = ω₂)
    (h₁ : ω₁ ≤ E.domain) (h₂ : ω₂ ≤ E.domain)
    (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    ‖E.restrictL2 h₁ f‖ = ‖E.restrictL2 h₂ f‖ := by
  subst heq; rfl

private lemma cell_eq_of_heq {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {H : ℝ}
    {ι₁ ι₂ : Type} [instF₁ : Fintype ι₁] [instD₁ : DecidableEq ι₁]
    [instF₂ : Fintype ι₂] [instD₂ : DecidableEq ι₂]
    (hι : ι₁ = ι₂) (M₁ : CartesianMesh Ω H ι₁) (M₂ : CartesianMesh Ω H ι₂)
    (hM : HEq M₁ M₂) (k₁ : ι₁) (k₂ : ι₂) (hk : HEq k₁ k₂) :
    M₁.cell k₁ = M₂.cell k₂ := by
  subst hι
  have hF : instF₁ = instF₂ := Subsingleton.elim _ _
  have hD : instD₁ = instD₂ := Subsingleton.elim _ _
  subst hF hD
  cases eq_of_heq hM
  cases eq_of_heq hk
  rfl

private lemma hterm_val_helper
    (L : ℕ) (ℓ : Fin (L + 1))
    (j : (dyadicUnitIntervalHierarchy L).Idx (DyadicMeshHierarchy.coarseLevel ℓ))
    (f : Lp ℝ 2 (volume.restrict (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin (0 + 1))))))
    (hf : (f : EuclideanSpace ℝ (Fin (0 + 1)) → ℝ) =ᵐ[volume.restrict
      (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin (0 + 1))))] fun _ ↦ (1 : ℝ)) :
    ‖unitIntervalStepElliptic.restrictL2
      ((dyadicUnitIntervalHierarchy L).hierPatchDomain_le_dom ℓ j 0) f‖ ^ 2 =
      ((dyadicUnitIntervalHierarchy L).meshSize (DyadicMeshHierarchy.coarseLevel ℓ)) ^ 1 := by
  let q := DyadicMeshHierarchy.coarseLevel ℓ
  let M := (dyadicUnitIntervalHierarchy L).mesh q
  let ω := M.patchDomain {j}
  have hω_eq : (dyadicUnitIntervalHierarchy L).hierPatchDomain ℓ j 0 = ω := by
    rw [DyadicMeshHierarchy.hierPatchDomain_def, DyadicMeshHierarchy.hierPatchCells_def,
      CartesianMesh.patchCells_zero]
  have hω_le : ω ≤ unitIntervalDomain := M.patchDomain_le_dom {j}
  rw [norm_restrictL2_congr unitIntervalStepElliptic hω_eq
    ((dyadicUnitIntervalHierarchy L).hierPatchDomain_le_dom ℓ j 0)
    (le_trans hω_le le_rfl)]
  have hfin_ω : IsFiniteMeasure (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (0 + 1))))) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono (SetLike.coe_subset_coe.mpr hω_le))
        unitIntervalStepElliptic.isBounded.measure_lt_top⟩
  have hconst : unitIntervalStepElliptic.restrictL2
      (le_trans hω_le le_rfl : ω ≤ unitIntervalStepElliptic.domain) f =
      Lp.const 2 (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (0 + 1))))) (1 : ℝ) := by
    apply Lp.ext
    have h1 := unitIntervalStepElliptic.restrictL2_coeFn_ae
      (le_trans hω_le le_rfl : ω ≤ unitIntervalStepElliptic.domain) f
    have h2 := hf.filter_mono
      (MeasureTheory.ae_mono (Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr hω_le)))
    filter_upwards [h1, h2, Lp.coeFn_const 2
      (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (0 + 1))))) (1 : ℝ)] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]; rfl
  have hsub1 : (M.cell j : Set (EuclideanSpace ℝ (Fin (0 + 1)))) ⊆
      (ω : Set (EuclideanSpace ℝ (Fin (0 + 1)))) :=
    SetLike.coe_subset_coe.mpr (M.cell_le_patchDomain (Finset.mem_singleton_self j))
  have hnull := M.volume_patchDomain_sdiff_biUnion_eq_zero {j}
  rw [show (⋃ k ∈ ({j} : Finset _),
    (M.cell k : Set (EuclideanSpace ℝ (Fin (0 + 1))))) =
    (M.cell j : Set (EuclideanSpace ℝ (Fin (0 + 1)))) by simp] at hnull
  have hvol_eq : volume (ω : Set (EuclideanSpace ℝ (Fin (0 + 1)))) =
      volume (M.cell j : Set (EuclideanSpace ℝ (Fin (0 + 1)))) := by
    rw [← Set.union_sdiff_cancel hsub1]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [hnull, add_zero]))
      (measure_mono Set.subset_union_left)
  rw [hconst, Lp.norm_const' 2 _ (1 : ℝ) (by norm_num) (by norm_num),
    norm_one, one_mul, ENNReal.toReal_ofNat, Measure.real_def, Measure.restrict_apply_univ,
    hvol_eq, ← Measure.real_def, CartesianMesh.volume_real_cell,
    DyadicMeshHierarchy.meshSize_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]

/-- **Counterexample 3 (multi-level patch overlap multiplicity, `Eq. 4.3`, `Eq. 4.6`,
and `Eq. 4.19`)**: for the 1D dyadic mesh hierarchy on $\Omega = (0, 1)$ with $m = 0$, every
single-level supporting patch contains at most $N_E = 2$ fine elements of its level, yet for
$L \ge 2$ the multi-level overlap multiplicity at $x = 1/3 \in (0, 1)$ is at least $L + 1 > 2 = N_E$
(and for $L = 2$ the multi-level $L^2$-restriction norm sum of $f \equiv 1$ equals
$3 > 2 \|f\|_{L^2(\Omega)}^2$). -/
theorem erratum_multilevel_overlap_exceeds_NE :
    let oneThird : EuclideanSpace ℝ (Fin (0 + 1)) := WithLp.toLp 2 (fun _ ↦ (1 / 3 : ℝ))
    oneThird ∈ (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin (0 + 1)))) ∧
      (∀ (L : ℕ) (ℓ : Fin (L + 1))
        (j : (dyadicUnitIntervalHierarchy L).Idx (DyadicMeshHierarchy.coarseLevel ℓ)),
        (((dyadicUnitIntervalHierarchy L).mesh ℓ).cellsIn
          ((dyadicUnitIntervalHierarchy L).hierPatchDomain ℓ j 0)).card ≤ 2) ∧
      (∀ L : ℕ, 2 ≤ L →
        2 < (∑ j : (dyadicUnitIntervalHierarchy L).Idx
              (DyadicMeshHierarchy.coarseLevel (0 : Fin (L + 1))),
            ((dyadicUnitIntervalHierarchy L).hierPatchDomain 0 j 0 :
              Set (EuclideanSpace ℝ (Fin (0 + 1)))).indicator (fun _ ↦ (1 : ℕ)) oneThird) +
          ∑ ℓ : Fin L, (2 ^ (0 + 1) - 1) *
            (∑ j : (dyadicUnitIntervalHierarchy L).Idx (DyadicMeshHierarchy.coarseLevel ℓ.succ),
              ((dyadicUnitIntervalHierarchy L).hierPatchDomain ℓ.succ j 0 :
                Set (EuclideanSpace ℝ (Fin (0 + 1)))).indicator (fun _ ↦ (1 : ℕ)) oneThird)) ∧
      (∃ f : Lp ℝ 2 (volume.restrict (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin (0 + 1))))),
        ‖f‖ = 1 ∧
        let κ : Fin 3 → Type := fun ℓ ↦
          (dyadicUnitIntervalHierarchy 2).Idx (DyadicMeshHierarchy.coarseLevel ℓ)
        let patchOf : ∀ ℓ : Fin 3, κ ℓ →
          (dyadicUnitIntervalHierarchy 2).Idx (DyadicMeshHierarchy.coarseLevel ℓ) := fun _ i ↦ i
        (2 : ℝ) * ‖f‖ ^ 2 <
          ∑ ℓ : Fin 3, ∑ i : κ ℓ,
            ‖unitIntervalStepElliptic.restrictL2
              ((dyadicUnitIntervalHierarchy 2).hierPatchDomain_le_dom ℓ (patchOf ℓ i) 0) f‖ ^ 2)
                := by
  intro oneThird
  have honeThird_mem : oneThird ∈ (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin (0 + 1)))) := by
    rw [SetLike.mem_coe, unitIntervalDomain_def, FiniteElement.mem_openBox_iff]
    intro i; fin_cases i; simp [oneThird]; norm_num
  have hNE : ∀ (L : ℕ) (ℓ : Fin (L + 1))
      (j : (dyadicUnitIntervalHierarchy L).Idx (DyadicMeshHierarchy.coarseLevel ℓ)),
      (((dyadicUnitIntervalHierarchy L).mesh ℓ).cellsIn
        ((dyadicUnitIntervalHierarchy L).hierPatchDomain ℓ j 0)).card ≤ 2 := by
    intro L ℓ
    refine Fin.cases (motive := fun ℓ : Fin (L + 1) ↦
      ∀ j : (dyadicUnitIntervalHierarchy L).Idx (DyadicMeshHierarchy.coarseLevel ℓ),
        (((dyadicUnitIntervalHierarchy L).mesh ℓ).cellsIn
          ((dyadicUnitIntervalHierarchy L).hierPatchDomain ℓ j 0)).card ≤ 2) ?_ (fun ℓ' ↦ ?_) ℓ
    · intro j
      rw [DyadicMeshHierarchy.hierPatchDomain_def, DyadicMeshHierarchy.hierPatchCells_def,
        CartesianMesh.patchCells_zero]
      exact hNE_zero_helper L (DyadicMeshHierarchy.coarseLevel (0 : Fin (L + 1)))
        DyadicMeshHierarchy.coarseLevel_zero j
    · intro j
      rw [DyadicMeshHierarchy.hierPatchDomain_def, DyadicMeshHierarchy.hierPatchCells_def,
        CartesianMesh.patchCells_zero]
      exact hNE_succ_helper L ℓ' (DyadicMeshHierarchy.coarseLevel ℓ'.succ)
        (DyadicMeshHierarchy.coarseLevel_succ ℓ') j
  have honeThird_cover : ∀ (L : ℕ) (p : Fin (L + 1)),
      ∃ k : (dyadicUnitIntervalHierarchy L).Idx p,
        oneThird ∈ ((dyadicUnitIntervalHierarchy L).mesh p).cell k := fun L p ↦ by
    have hmod := two_pow_mod_three_ne_zero (p : ℕ)
    have hidx : (dyadicUnitIntervalHierarchy L).Idx p = Fin (2 ^ (p : ℕ)) :=
      dyadicUnitIntervalHierarchy_idx L p
    let k0 : Fin (2 ^ (p : ℕ)) :=
      ⟨2 ^ (p : ℕ) / 3, Nat.div_lt_self (by positivity) (by norm_num)⟩
    let k : (dyadicUnitIntervalHierarchy L).Idx p := cast hidx.symm k0
    refine ⟨k, ?_⟩
    have hcell_eq :
        (((dyadicUnitIntervalHierarchy L).mesh p).cell k :
          Set (EuclideanSpace ℝ (Fin (0 + 1)))) =
        ((dyadicIntervalMesh (p : ℕ)).cell k0 : Set (EuclideanSpace ℝ (Fin (0 + 1)))) :=
      congrArg (fun (U : Opens (EuclideanSpace ℝ (Fin (0 + 1)))) ↦
        (U : Set (EuclideanSpace ℝ (Fin (0 + 1)))))
        (cell_eq_of_heq hidx ((dyadicUnitIntervalHierarchy L).mesh p)
          (dyadicIntervalMesh (p : ℕ)) (dyadicUnitIntervalHierarchy_mesh L p)
          k k0 (cast_heq hidx.symm k0))
    change oneThird ∈
      (((dyadicUnitIntervalHierarchy L).mesh p).cell k : Set (EuclideanSpace ℝ (Fin (0 + 1))))
    rw [hcell_eq, dyadicIntervalMesh_cell, SetLike.mem_coe, FiniteElement.mem_openBox_iff]
    intro i; fin_cases i
    dsimp [k0, oneThird]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (p : ℕ) := by positivity
    have hr1 : 3 * ((2 ^ (p : ℕ) / 3 : ℕ) : ℝ) < (2 : ℝ) ^ (p : ℕ) := by
      exact_mod_cast (by omega : 3 * (2 ^ (p : ℕ) / 3) < 2 ^ (p : ℕ))
    have hr2 : (2 : ℝ) ^ (p : ℕ) < 3 * (((2 ^ (p : ℕ) / 3 : ℕ) : ℝ) + 1) := by
      exact_mod_cast (by omega : 2 ^ (p : ℕ) < 3 * (2 ^ (p : ℕ) / 3 + 1))
    exact ⟨(div_lt_div_iff₀ hpow_pos (by norm_num)).mpr (by linarith),
      (div_lt_div_iff₀ (by norm_num) hpow_pos).mpr (by linarith)⟩
  have hlevel_ge : ∀ (L : ℕ) (ℓ : Fin (L + 1)),
      1 ≤ ∑ j : (dyadicUnitIntervalHierarchy L).Idx (DyadicMeshHierarchy.coarseLevel ℓ),
        ((dyadicUnitIntervalHierarchy L).hierPatchDomain ℓ j 0 :
          Set (EuclideanSpace ℝ (Fin (0 + 1)))).indicator (fun _ ↦ (1 : ℕ)) oneThird := fun L ℓ ↦ by
    obtain ⟨j, hj⟩ := honeThird_cover L (DyadicMeshHierarchy.coarseLevel ℓ)
    have hj_mem : oneThird ∈ ((dyadicUnitIntervalHierarchy L).hierPatchDomain ℓ j 0 :
        Set (EuclideanSpace ℝ (Fin (0 + 1)))) := by
      rw [DyadicMeshHierarchy.hierPatchDomain_def, DyadicMeshHierarchy.hierPatchCells_def,
        CartesianMesh.patchCells_zero]
      exact ((dyadicUnitIntervalHierarchy L).mesh
        (DyadicMeshHierarchy.coarseLevel ℓ)).cell_le_patchDomain
        (Finset.mem_singleton_self j) hj
    have h1 : ((dyadicUnitIntervalHierarchy L).hierPatchDomain ℓ j 0 :
        Set (EuclideanSpace ℝ (Fin (0 + 1)))).indicator (fun _ ↦ (1 : ℕ)) oneThird = 1 :=
      Set.indicator_of_mem hj_mem _
    calc (1 : ℕ)
      _ = ((dyadicUnitIntervalHierarchy L).hierPatchDomain ℓ j 0 :
            Set (EuclideanSpace ℝ (Fin (0 + 1)))).indicator (fun _ ↦ (1 : ℕ)) oneThird := h1.symm
      _ ≤ ∑ j : (dyadicUnitIntervalHierarchy L).Idx (DyadicMeshHierarchy.coarseLevel ℓ),
            ((dyadicUnitIntervalHierarchy L).hierPatchDomain ℓ j 0 :
              Set (EuclideanSpace ℝ (Fin (0 + 1)))).indicator (fun _ ↦ (1 : ℕ)) oneThird :=
          Finset.single_le_sum
            (f := fun j : (dyadicUnitIntervalHierarchy L).Idx (DyadicMeshHierarchy.coarseLevel ℓ) ↦
              ((dyadicUnitIntervalHierarchy L).hierPatchDomain ℓ j 0 :
                Set (EuclideanSpace ℝ (Fin (0 + 1)))).indicator (fun _ ↦ (1 : ℕ)) oneThird)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have hpointwise : ∀ L : ℕ, 2 ≤ L →
      2 < (∑ j : (dyadicUnitIntervalHierarchy L).Idx
            (DyadicMeshHierarchy.coarseLevel (0 : Fin (L + 1))),
          ((dyadicUnitIntervalHierarchy L).hierPatchDomain 0 j 0 :
            Set (EuclideanSpace ℝ (Fin (0 + 1)))).indicator (fun _ ↦ (1 : ℕ)) oneThird) +
        ∑ ℓ : Fin L, (2 ^ (0 + 1) - 1) *
          (∑ j : (dyadicUnitIntervalHierarchy L).Idx (DyadicMeshHierarchy.coarseLevel ℓ.succ),
            ((dyadicUnitIntervalHierarchy L).hierPatchDomain ℓ.succ j 0 :
              Set (EuclideanSpace ℝ (Fin (0 + 1)))).indicator (fun _ ↦ (1 : ℕ)) oneThird) := by
    intro L hL; have h0 := hlevel_ge L 0
    have hs : L ≤ ∑ ℓ : Fin L, (2 ^ (0 + 1) - 1) *
        (∑ j : (dyadicUnitIntervalHierarchy L).Idx (DyadicMeshHierarchy.coarseLevel ℓ.succ),
          ((dyadicUnitIntervalHierarchy L).hierPatchDomain ℓ.succ j 0 :
            Set (EuclideanSpace ℝ (Fin (0 + 1)))).indicator (fun _ ↦ (1 : ℕ)) oneThird) :=
      (by simp : L = ∑ _ℓ : Fin L, 1).trans_le
        (Finset.sum_le_sum fun ℓ _ ↦ by simpa using hlevel_ge L ℓ.succ)
    omega
  refine ⟨honeThird_mem, hNE, hpointwise, ?_⟩
  have hfin_dom : IsFiniteMeasure
      (volume.restrict (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin (0 + 1))))) :=
    unitIntervalStepElliptic.isFiniteMeasure
  let f : Lp ℝ 2 (volume.restrict (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin (0 + 1))))) :=
    Lp.const 2 (volume.restrict (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin (0 + 1))))) (1 : ℝ)
  have hvol_dom : volume.real (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin (0 + 1)))) = 1 := by
    rw [Measure.real_def, unitIntervalDomain_def, FiniteElement.volume_openBox]; simp
  have hf_norm : ‖f‖ = 1 := by
    rw [Lp.norm_const' 2 _ (1 : ℝ) (by norm_num) (by norm_num)]
    simp only [norm_one, one_mul, ENNReal.toReal_ofNat]
    rw [Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def, hvol_dom]; norm_num
  have hf_ae : (f : EuclideanSpace ℝ (Fin (0 + 1)) → ℝ) =ᵐ[volume.restrict
      (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin (0 + 1))))] fun _ ↦ (1 : ℝ) :=
    Lp.coeFn_const 2 (volume.restrict (unitIntervalDomain :
      Set (EuclideanSpace ℝ (Fin (0 + 1))))) (1 : ℝ)
  refine ⟨f, hf_norm, ?_⟩
  intro κ patchOf
  have hterm_val : ∀ (ℓ : Fin 3) (i : κ ℓ),
      ‖unitIntervalStepElliptic.restrictL2
        ((dyadicUnitIntervalHierarchy 2).hierPatchDomain_le_dom ℓ (patchOf ℓ i) 0) f‖ ^ 2 =
      ((dyadicUnitIntervalHierarchy 2).meshSize (DyadicMeshHierarchy.coarseLevel ℓ)) ^ 1 :=
    fun ℓ i ↦ hterm_val_helper 2 ℓ (patchOf ℓ i) f hf_ae
  simp_rw [hterm_val, DyadicMeshHierarchy.meshSize_def]
  rw [hf_norm, one_pow, mul_one, Fin.sum_univ_three]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_eq : ∀ q : Fin 3,
      Fintype.card ((dyadicUnitIntervalHierarchy 2).Idx q) = 2 ^ (q : ℕ) := fun q ↦ by
    rw [Fintype.card_congr (Equiv.cast (dyadicUnitIntervalHierarchy_idx 2 q)), Fintype.card_fin]
  have hκ : ∀ ℓ : Fin 3,
      Fintype.card (κ ℓ) = 2 ^ ((DyadicMeshHierarchy.coarseLevel ℓ : Fin 3) : ℕ) :=
    fun ℓ ↦ hcard_eq _
  have hc0 : DyadicMeshHierarchy.coarseLevel (0 : Fin 3) = 0 := DyadicMeshHierarchy.coarseLevel_zero
  have hc1 : DyadicMeshHierarchy.coarseLevel (1 : Fin 3) = 0 :=
    DyadicMeshHierarchy.coarseLevel_succ (0 : Fin 2)
  have hc2 : DyadicMeshHierarchy.coarseLevel (2 : Fin 3) = 1 :=
    DyadicMeshHierarchy.coarseLevel_succ (1 : Fin 2)
  rw [hκ 0, hκ 1, hκ 2, hc0, hc1, hc2]
  norm_num

private abbrev NnzGridIdx : Type := (Fin 3 → Fin 5) × Fin 7

private noncomputable def nnzCounterexampleB : Matrix NnzGridIdx NnzGridIdx ℝ :=
  Matrix.of fun v u ↦ if ∀ c : Fin 3, |(v.1 c : ℤ) - (u.1 c : ℤ)| ≤ 2 then 1 else 0

private noncomputable def nnzCounterexampleM : Matrix NnzGridIdx NnzGridIdx ℝ :=
  1 + (1 / 1000 : ℝ) • nnzCounterexampleB

private lemma nnzCounterexampleM_symm : nnzCounterexampleM.IsHermitian := by
  ext v u
  simp only [nnzCounterexampleM, nnzCounterexampleB, Matrix.conjTranspose_apply, star_trivial,
    Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  have hcomm : (∀ c : Fin 3, |(u.1 c : ℤ) - (v.1 c : ℤ)| ≤ 2) ↔
      (∀ c : Fin 3, |(v.1 c : ℤ) - (u.1 c : ℤ)| ≤ 2) :=
    forall_congr' fun c ↦ by rw [abs_sub_comm]
  simp [eq_comm, hcomm]

private lemma nnzCounterexampleM_posDef : nnzCounterexampleM.PosDef := by
  have hcardV : Fintype.card NnzGridIdx = 875 := by
    simp [NnzGridIdx, Fintype.card_prod, Fintype.card_fin]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨nnzCounterexampleM_symm, fun x hx ↦ ?_⟩
  rw [star_trivial]
  have hsplit :
      x ⬝ᵥ nnzCounterexampleM *ᵥ x =
        (x ⬝ᵥ x) + (1 / 1000 : ℝ) * (x ⬝ᵥ nnzCounterexampleB *ᵥ x) := by
    dsimp [nnzCounterexampleM]
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have hB_entry : ∀ v u : NnzGridIdx, |nnzCounterexampleB v u| ≤ 1 := fun v u ↦ by
    dsimp [nnzCounterexampleB]; split_ifs <;> norm_num
  have hsum_abs : |x ⬝ᵥ nnzCounterexampleB *ᵥ x| ≤
      ∑ v : NnzGridIdx, ∑ u : NnzGridIdx, |x v| * |x u| := by
    calc |x ⬝ᵥ nnzCounterexampleB *ᵥ x|
        = |∑ v : NnzGridIdx, x v * ∑ u : NnzGridIdx, nnzCounterexampleB v u * x u| := by
          simp [dotProduct, Matrix.mulVec]
      _ ≤ ∑ v : NnzGridIdx, |x v * ∑ u : NnzGridIdx, nnzCounterexampleB v u * x u| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v : NnzGridIdx, ∑ u : NnzGridIdx, |x v| * |x u| := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          calc |x v * ∑ u : NnzGridIdx, nnzCounterexampleB v u * x u|
              = |x v| * |∑ u : NnzGridIdx, nnzCounterexampleB v u * x u| := abs_mul _ _
            _ ≤ |x v| * ∑ u : NnzGridIdx, |nnzCounterexampleB v u * x u| :=
                mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
            _ = ∑ u : NnzGridIdx, |x v| * |nnzCounterexampleB v u * x u| := Finset.mul_sum _ _ _
            _ ≤ ∑ u : NnzGridIdx, |x v| * |x u| := by
                refine Finset.sum_le_sum fun u _ ↦ ?_
                rw [abs_mul, ← mul_assoc]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_of_le_one_right (abs_nonneg _) (hB_entry v u)) (abs_nonneg _)
  have hfact : (∑ v : NnzGridIdx, ∑ u : NnzGridIdx, |x v| * |x u|) =
      (∑ v : NnzGridIdx, |x v|) ^ 2 := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [← Finset.mul_sum]
  have hcs : (∑ v : NnzGridIdx, |x v|) ^ 2 ≤
      (Fintype.card NnzGridIdx : ℝ) * ∑ v : NnzGridIdx, x v ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset NnzGridIdx)
      (fun _ ↦ (1 : ℝ)) (fun v ↦ |x v|)
    simpa [sq_abs] using h1
  have hdot : (∑ v : NnzGridIdx, x v ^ 2) = x ⬝ᵥ x := by simp [dotProduct, sq]
  rw [hcardV, hdot] at hcs
  have hB_le : |x ⬝ᵥ nnzCounterexampleB *ᵥ x| ≤ 875 * (x ⬝ᵥ x) :=
    hsum_abs.trans (hfact.symm ▸ hcs)
  have hxx_pos : 0 < x ⬝ᵥ x := by
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : NnzGridIdx, x v₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hx (funext h0)
    simpa [dotProduct] using Finset.sum_pos' (fun v _ ↦ mul_self_nonneg (x v))
      ⟨v₀, Finset.mem_univ v₀, mul_self_pos.mpr hv₀⟩
  have hlow : -(875 * (x ⬝ᵥ x)) ≤ x ⬝ᵥ nnzCounterexampleB *ᵥ x := (abs_le.mp hB_le).1
  have hmul : (-(875 : ℝ) / 1000) * (x ⬝ᵥ x) ≤
      (1 / 1000 : ℝ) * (x ⬝ᵥ nnzCounterexampleB *ᵥ x) := by
    calc (-(875 : ℝ) / 1000) * (x ⬝ᵥ x)
        = (1 / 1000 : ℝ) * (-(875 * (x ⬝ᵥ x))) := by ring
      _ ≤ (1 / 1000 : ℝ) * (x ⬝ᵥ nnzCounterexampleB *ᵥ x) :=
          mul_le_mul_of_nonneg_left hlow (by norm_num)
  have hge : (125 / 1000 : ℝ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ nnzCounterexampleM *ᵥ x := by
    rw [hsplit]; linarith
  exact lt_of_lt_of_le (mul_pos (by norm_num) hxx_pos) hge

private lemma card_support_ge_of_ne_zero {ι : Type*} [Fintype ι]
    (x : EuclideanSpace ℝ ι) (p : ι) (hx : ∀ q : ι, q ≠ p → x.ofLp q ≠ 0) :
    Fintype.card ι - 1 ≤ (supportFinset fun v ↦ x.ofLp v).card := by
  classical
  have hsub : Finset.univ.erase p ⊆ supportFinset fun v ↦ x.ofLp v := by
    intro q hq
    rw [mem_supportFinset]
    exact hx q (Finset.ne_of_mem_erase hq)
  calc Fintype.card ι - 1 = (Finset.univ.erase p).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ]
    _ ≤ (supportFinset fun v ↦ x.ofLp v).card := Finset.card_le_card hsub

private lemma nnzCounterexample_cg_aux
    (M : Matrix NnzGridIdx NnzGridIdx ℝ) (hM_pd : M.PosDef) (p : NnzGridIdx)
    (hp : p = (fun _ ↦ 2, 0))
    (hMp : ∀ q : NnzGridIdx, M q p = (if q = p then 1 else 0) + (1 / 1000 : ℝ)) :
    874 ≤ (supportFinset fun v ↦
      M.cgIterate (EuclideanSpace.single p (1 : ℝ)) 0 2 v).card := by
  have hcardV : Fintype.card NnzGridIdx = 875 := by
    simp [NnzGridIdx, Fintype.card_prod, Fintype.card_fin]
  let b : EuclideanSpace ℝ NnzGridIdx := EuclideanSpace.single p (1 : ℝ)
  let x₂ : EuclideanSpace ℝ NnzGridIdx := M.cgIterate b 0 2
  have hx₂_mem : x₂ ∈ Module.End.krylovSubspace M.toEuclideanLin b 2 := by
    simpa [x₂] using Matrix.cgIterate_sub_mem_krylovSubspace hM_pd b 0 2
  have hspan : Module.End.krylovSubspace M.toEuclideanLin b 2 ≤
      Submodule.span ℝ ({b, M.toEuclideanLin b} :
        Set (EuclideanSpace ℝ NnzGridIdx)) := by
    rw [Module.End.krylovSubspace_def, Submodule.span_le]
    rintro y ⟨j, hj, rfl⟩
    rw [Set.mem_Iio] at hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
  obtain ⟨a, β, hx₂_eq⟩ := Submodule.mem_span_pair.mp (hspan hx₂_mem)
  have hbq_single : ∀ q : NnzGridIdx, b.ofLp q = if q = p then 1 else 0 := fun q ↦
    PiLp.single_apply 2 ℝ p 1 q
  have hMb_apply : ∀ q : NnzGridIdx, (M.toEuclideanLin b).ofLp q = M q p := fun q ↦ by
    have h1 : (M.toEuclideanLin b).ofLp q = ∑ u : NnzGridIdx, M q u * b.ofLp u := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply]; rfl
    rw [h1]
    refine (Finset.sum_eq_single p (fun u _ hu ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
    · rw [hbq_single u, ite_eq_right hu, mul_zero]
    · rw [hbq_single p, ite_eq_left rfl, mul_one]
  have hbb : ⟪b, b⟫_ℝ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine (Finset.sum_eq_single p (fun u _ hu ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
    · rw [star_trivial, hbq_single u, ite_eq_right hu, mul_zero]
    · rw [star_trivial, hbq_single p, ite_eq_left rfl, mul_one]
  have hbMb : ⟪b, M.toEuclideanLin b⟫_ℝ = 1 + 1 / 1000 := by
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine (Finset.sum_eq_single p (fun u _ hu ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
    · rw [star_trivial, hbq_single u, ite_eq_right hu, zero_mul]
    · rw [star_trivial, hbq_single p, ite_eq_left rfl, one_mul, hMb_apply p, hMp p, ite_eq_left rfl]
  have hMb_b : ⟪M.toEuclideanLin b, b⟫_ℝ = 1 + 1 / 1000 := by
    rw [real_inner_comm]; exact hbMb
  have hMbMb_gt : (1 + 1 / 1000 : ℝ) ^ 2 < ⟪M.toEuclideanLin b, M.toEuclideanLin b⟫_ℝ := by
    let q₀ : NnzGridIdx := (fun _ ↦ 2, 1)
    have hq₀_ne : q₀ ≠ p := fun h ↦ by
      have h2 := congrArg Prod.snd h
      simp [q₀, hp] at h2
    have hsq_eq : ⟪M.toEuclideanLin b, M.toEuclideanLin b⟫_ℝ = ∑ q : NnzGridIdx, M q p ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [star_trivial, hMb_apply q, sq]
    have hsub : {p, q₀} ⊆ (Finset.univ : Finset NnzGridIdx) := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ ↦ sq_nonneg (M q p))
    rw [Finset.sum_pair hq₀_ne.symm, hMp p, hMp q₀, ite_eq_left rfl, ite_eq_right hq₀_ne] at hle
    rw [hsq_eq]; nlinarith
  have hβ_ne : β ≠ 0 := by
    intro hβ0
    have hx₂_a : x₂ = a • b := by simpa [hβ0] using hx₂_eq.symm
    have horth1 := Matrix.cgIterate_orthog hM_pd b 0 2 (w := b) (by
      rw [map_zero, sub_zero, Module.End.krylovSubspace_def]
      exact Submodule.subset_span ⟨0, by norm_num, by simp⟩)
    have horth2 := Matrix.cgIterate_orthog hM_pd b 0 2 (w := M.toEuclideanLin b) (by
      rw [map_zero, sub_zero, Module.End.krylovSubspace_def]
      exact Submodule.subset_span ⟨1, by norm_num, by simp⟩)
    change ⟪b - M.toEuclideanLin x₂, b⟫_ℝ = 0 at horth1
    change ⟪b - M.toEuclideanLin x₂, M.toEuclideanLin b⟫_ℝ = 0 at horth2
    rw [hx₂_a, map_smul, inner_sub_left, real_inner_smul_left, hbb, hMb_b] at horth1
    rw [hx₂_a, map_smul, inner_sub_left, real_inner_smul_left, hbMb] at horth2
    have heq1 : a * (1 + 1 / 1000 : ℝ) = 1 := by linarith
    have heq2 : a * ⟪M.toEuclideanLin b, M.toEuclideanLin b⟫_ℝ = 1 + 1 / 1000 := by linarith
    have ha_pos : 0 < a := by nlinarith
    nlinarith
  have hx₂_ne : ∀ q : NnzGridIdx, q ≠ p → x₂.ofLp q ≠ 0 := fun q hqp ↦ by
    have hbq : b.ofLp q = 0 := by rw [hbq_single q, ite_eq_right hqp]
    have hMq : M q p = 1 / 1000 := by rw [hMp q, ite_eq_right hqp, zero_add]
    have hsum : x₂.ofLp q = a * b.ofLp q + β * (M.toEuclideanLin b).ofLp q := by
      have heq := congrArg (fun v : EuclideanSpace ℝ NnzGridIdx ↦ v.ofLp q) hx₂_eq.symm
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using heq
    have hq_val : x₂.ofLp q = β * (1 / 1000 : ℝ) := by
      rw [hsum, hbq, hMb_apply q, hMq]; ring
    rw [hq_val]
    exact mul_ne_zero hβ_ne (by norm_num)
  have h1 : Fintype.card NnzGridIdx - 1 ≤ (supportFinset fun v ↦ x₂.ofLp v).card :=
    card_support_ge_of_ne_zero x₂ p hx₂_ne
  rw [hcardV] at h1
  exact h1

/-- **Counterexample 4 (3D Krylov CG sparsity bound, `Eq. 4.11` / `nnz-bound`,
`HSLODmanuscript.tex:818–820`)**: on the 3D Cartesian block `(Fin 3 → Fin 5) × Fin 7` ($d = 3$,
$m_j = 1$, $k = 2$, $875$ unknowns) with Chebyshev overlap radius $r_0 = 2 m_j = 2$, the SPD
matrix $M = I + 10^{-3} B$ satisfies every overlap assumption of `Eq. 4.11`, yet its $2$-step CG
iterate starting from $\mathbf{x}_0 = 0$ has at least $874$ nonzero entries, strictly exceeding
the literal `Eq. 4.11` bound $8(2^3 - 1)(2(2\cdot 2 - 1)\cdot 1^2 + 1) = 392$. By contrast, the
repaired bound `card_support_cgIterate_cartesian_le` holds with
$(2^3 - 1)(4(2 - 1)\cdot 1 + 1)^3 = 875$. -/
theorem erratum_nnz_bound_d3_false :
    let V := (Fin 3 → Fin 5) × Fin 7
    let B : Matrix V V ℝ :=
      Matrix.of fun v u ↦ if ∀ c : Fin 3, |(v.1 c : ℤ) - (u.1 c : ℤ)| ≤ 2 then 1 else 0
    let M : Matrix V V ℝ := 1 + (1 / 1000 : ℝ) • B
    let p : V := (fun _ ↦ 2, 0)
    M.PosDef ∧
      (∀ u v : V, M v u ≠ 0 → ∀ c : Fin 3, |(v.1 c : ℤ) - (u.1 c : ℤ)| ≤ (2 * 1 : ℤ)) ∧
      8 * (2 ^ 3 - 1) * (2 * (2 * 2 - 1) * 1 ^ 2 + 1) <
        (supportFinset fun v ↦ M.cgIterate (EuclideanSpace.single p (1 : ℝ)) 0 2 v).card ∧
      (supportFinset fun v ↦ M.cgIterate (EuclideanSpace.single p (1 : ℝ)) 0 2 v).card ≤
        (2 ^ 3 - 1) * (4 * (2 - 1) * 1 + 1) ^ 3 := by
  change nnzCounterexampleM.PosDef ∧ _
  let p : NnzGridIdx := (fun _ ↦ 2, 0)
  have hM_edge : ∀ u v : NnzGridIdx, nnzCounterexampleM v u ≠ 0 →
      ∀ c : Fin 3, |(v.1 c : ℤ) - (u.1 c : ℤ)| ≤ (2 * 1 : ℤ) := by
    intro u v hne c
    by_cases hvu : v = u
    · subst hvu; simp
    · have hBne : nnzCounterexampleB v u ≠ 0 := fun h0 ↦
        hne (by simp [nnzCounterexampleM, hvu, h0])
      dsimp [nnzCounterexampleB] at hBne
      split_ifs at hBne with h
      · exact (h c).trans (by norm_num)
      · exact absurd rfl hBne
  have hMp : ∀ q : NnzGridIdx,
      nnzCounterexampleM q p = (if q = p then 1 else 0) + (1 / 1000 : ℝ) := by
    intro q
    have hdist : ∀ c : Fin 3, |(q.1 c : ℤ) - (p.1 c : ℤ)| ≤ 2 := fun c ↦ by
      have hq : (q.1 c).1 < 5 := (q.1 c).2
      have hpc : (p.1 c : ℤ) = 2 := by simp [p]
      rw [hpc]; exact abs_le.mpr ⟨by omega, by omega⟩
    simp [nnzCounterexampleM, nnzCounterexampleB, Matrix.one_apply, hdist]
  have hcard_ge := nnzCounterexample_cg_aux nnzCounterexampleM nnzCounterexampleM_posDef p rfl hMp
  refine ⟨nnzCounterexampleM_posDef, hM_edge, lt_of_lt_of_le (by norm_num) hcard_ge, ?_⟩
  exact card_support_cgIterate_cartesian_le (d := 3) (N := 5) (κ := Fin 7)
    (by norm_num) nnzCounterexampleM_posDef (m_j := 1) hM_edge p (k := 2) (by norm_num)

private lemma hslod_unnorm_singleton_ne_zero
    (E : EllipticCoefficient 0) (ℋ : DyadicMeshHierarchy E.domain 1 1)
    (hD : ∀ ℓ T, (lodSchurMatrix E (ℋ.mesh ℓ) {T} ⊤ isClosed_univ).PosDef)
    (T₀ : ∀ ℓ : Fin 2, ℋ.Idx ℓ) (ℓ : Fin 2) :
    let θ : ∀ ℓ' : Fin 2, ℋ.Idx ℓ' → W1p0 volume E.domain 2 := fun ℓ' T ↦
      slodNormalized E (ℋ.mesh ℓ') {T} ⊤ isClosed_univ ⟨T, Finset.mem_singleton_self T⟩ 0
    hslodUnnorm E ℋ ℓ (θ ℓ) (T₀ ℓ) Finset.univ (fun _ ↦ 1) ≠ 0 := by
  intro θ h0
  by_cases hℓ : ℓ.1 = 0
  · have hun : hslodUnnorm E ℋ ℓ (θ ℓ) (T₀ ℓ) Finset.univ (fun _ ↦ 1) = θ ℓ (T₀ ℓ) :=
      (hslodUnnorm_def E ℋ ℓ _ _ _ _).trans (ite_eq_left_iff.mpr fun h ↦ absurd hℓ h)
    have h1 := energyNorm_slodNormalized E (ℋ.mesh ℓ) {T₀ ℓ} ⊤ isClosed_univ (hD ℓ (T₀ ℓ))
      ⟨T₀ ℓ, Finset.mem_singleton_self _⟩ 0
    have h0' : (θ ℓ (T₀ ℓ) : W1p volume E.domain 2) = 0 := by rw [← hun, h0, Submodule.coe_zero]
    change E.energyNorm (θ ℓ (T₀ ℓ) : W1p volume E.domain 2) = 1 at h1
    rw [h0', E.energyNorm_zero] at h1; exact zero_ne_one h1
  · have hun : (hslodUnnorm E ℋ ℓ (θ ℓ) (T₀ ℓ) Finset.univ (fun _ ↦ 1) :
        W1p volume E.domain 2) = ∑ T : ℋ.Idx ℓ, (θ ℓ T : W1p volume E.domain 2) := by
      rw [hslodUnnorm_coe, ite_eq_right_iff.mpr fun h ↦ absurd h hℓ]
      exact Finset.sum_congr rfl fun T _ ↦ one_smul ℝ _
    have hcoe0 : (hslodUnnorm E ℋ ℓ (θ ℓ) (T₀ ℓ) Finset.univ (fun _ ↦ 1) :
        W1p volume E.domain 2) = 0 :=
      (congrArg Subtype.val h0).trans (W1p0 volume E.domain 2).coe_zero
    have hsum0 : ∑ T : ℋ.Idx ℓ, (θ ℓ T : W1p volume E.domain 2) = 0 := hun.symm.trans hcoe0
    have hproj0 : (ℋ.mesh ℓ).l2Proj
        (W1p.value (∑ T : ℋ.Idx ℓ, (θ ℓ T : W1p volume E.domain 2))) = 0 := by
      rw [hsum0, ← W1p.valueL_apply, map_zero, (ℋ.mesh ℓ).l2Proj_zero]
    have hproj_sum : ∑ T : ℋ.Idx ℓ,
        (E.energyNorm (slodUnnorm E (ℋ.mesh ℓ) {T} ⊤ isClosed_univ
          ⟨T, Finset.mem_singleton_self T⟩ 0 : W1p volume E.domain 2))⁻¹ •
          (ℋ.mesh ℓ).cellIndicator T = 0 := by
      have hterm : ∀ T : ℋ.Idx ℓ,
          (ℋ.mesh ℓ).l2Proj (W1p.value (θ ℓ T : W1p volume E.domain 2)) =
            (E.energyNorm (slodUnnorm E (ℋ.mesh ℓ) {T} ⊤ isClosed_univ
              ⟨T, Finset.mem_singleton_self T⟩ 0 : W1p volume E.domain 2))⁻¹ •
              (ℋ.mesh ℓ).cellIndicator T := fun T ↦ by
        have hcoeT := coe_slodNormalized E (ℋ.mesh ℓ) {T} ⊤ isClosed_univ
          ⟨T, Finset.mem_singleton_self T⟩ 0
        have hvalT : W1p.value (θ ℓ T : W1p volume E.domain 2) =
            (E.energyNorm (slodUnnorm E (ℋ.mesh ℓ) {T} ⊤ isClosed_univ
              ⟨T, Finset.mem_singleton_self T⟩ 0 : W1p volume E.domain 2))⁻¹ •
              W1p.value (slodUnnorm E (ℋ.mesh ℓ) {T} ⊤ isClosed_univ
                ⟨T, Finset.mem_singleton_self T⟩ 0 : W1p volume E.domain 2) :=
          (W1p.valueL_apply (θ ℓ T : W1p volume E.domain 2)).symm.trans
            (((congrArg W1p.valueL hcoeT).trans (W1p.valueL.map_smul _ _)).trans
              (congrArg (_ • ·) (W1p.valueL_apply _)))
        have hprojT := l2Proj_slodUnnorm E (ℋ.mesh ℓ) {T} ⊤ isClosed_univ (hD ℓ T)
          ⟨T, Finset.mem_singleton_self T⟩ 0
        have hprojT0 : (ℋ.mesh ℓ).l2Proj (W1p.value (slodUnnorm E (ℋ.mesh ℓ) {T} ⊤ isClosed_univ
            ⟨T, Finset.mem_singleton_self T⟩ 0 : W1p volume E.domain 2)) =
            (ℋ.mesh ℓ).cellIndicator T := by
          simpa only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] using hprojT
        exact (congrArg (ℋ.mesh ℓ).l2Proj hvalT).trans
          (((ℋ.mesh ℓ).l2Proj_smul _ _).trans (congrArg (_ • ·) hprojT0))
      have hsum_val : W1p.value (∑ T : ℋ.Idx ℓ, (θ ℓ T : W1p volume E.domain 2)) =
          ∑ T : ℋ.Idx ℓ, W1p.value (θ ℓ T : W1p volume E.domain 2) :=
        (W1p.valueL_apply _).symm.trans
          ((map_sum W1p.valueL (fun T ↦ (θ ℓ T : W1p volume E.domain 2)) Finset.univ).trans
            (Finset.sum_congr rfl fun T _ ↦ W1p.valueL_apply _))
      calc ∑ T : ℋ.Idx ℓ,
            (E.energyNorm (slodUnnorm E (ℋ.mesh ℓ) {T} ⊤ isClosed_univ
              ⟨T, Finset.mem_singleton_self T⟩ 0 : W1p volume E.domain 2))⁻¹ •
              (ℋ.mesh ℓ).cellIndicator T
          = ∑ T : ℋ.Idx ℓ, (ℋ.mesh ℓ).l2Proj (W1p.value (θ ℓ T : W1p volume E.domain 2)) :=
            Finset.sum_congr rfl fun T _ ↦ (hterm T).symm
        _ = (ℋ.mesh ℓ).l2Proj (W1p.value (∑ T : ℋ.Idx ℓ, (θ ℓ T : W1p volume E.domain 2))) :=
            ((ℋ.mesh ℓ).l2Proj_sum Finset.univ _).symm.trans
              (congrArg (ℋ.mesh ℓ).l2Proj hsum_val.symm)
        _ = 0 := hproj0
    have hlin := Fintype.linearIndependent_iff.mp
      (ℋ.mesh ℓ).linearIndependent_cellIndicator _ hproj_sum (T₀ ℓ)
    exact (inv_pos.mpr (energyNorm_slodUnnorm_pos E (ℋ.mesh ℓ) {T₀ ℓ} ⊤
      isClosed_univ (hD ℓ (T₀ ℓ)) ⟨T₀ ℓ, Finset.mem_singleton_self _⟩ 0)).ne' hlin

private lemma hslod_localization_error_sum_bound {n L : ℕ} {H₀ : ℝ}
    (E : EllipticCoefficient n) (ℋ : DyadicMeshHierarchy E.domain H₀ L)
    (slodPatch : ∀ ℓ : Fin (L + 1), ℋ.Idx ℓ → Finset (ℋ.Idx ℓ))
    (hmem : ∀ ℓ T, T ∈ slodPatch ℓ T)
    (Vtilde : ∀ ℓ (T : ℋ.Idx ℓ),
      Submodule ℝ (W1p volume ((ℋ.mesh ℓ).patchDomain (slodPatch ℓ T)) 2))
    (hclosed : ∀ ℓ (T : ℋ.Idx ℓ),
      IsClosed (Vtilde ℓ T : Set (W1p volume ((ℋ.mesh ℓ).patchDomain (slodPatch ℓ T)) 2)))
    (Vh : Submodule ℝ (W1p volume E.domain 2)) (hVh : Vh ≤ W1p0 volume E.domain 2)
    (hVh_cl : IsClosed (Vh : Set (W1p volume E.domain 2)))
    (c : ∀ ℓ (T : ℋ.Idx ℓ),
      {K : {K : ℋ.Idx ℓ // K ∈ slodPatch ℓ T} // K ≠ ⟨T, hmem ℓ T⟩} → ℝ)
    (T₀ : ∀ ℓ : Fin (L + 1), Fin (ℋ.levelBasisCount ℓ) → ℋ.Idx ℓ)
    (S : ∀ ℓ : Fin (L + 1), Fin (ℋ.levelBasisCount ℓ) → Finset (ℋ.Idx ℓ))
    (d : ∀ ℓ : Fin (L + 1), Fin (ℋ.levelBasisCount ℓ) → ℋ.Idx ℓ → ℝ)
    (hrest : ∀ ℓ (i : Fin (ℋ.levelBasisCount ℓ)),
      ∀ T ∈ hslodSupport ℋ ℓ (T₀ ℓ i) (S ℓ i),
        ∀ v ∈ Vh, W1p.restrictL ((ℋ.mesh ℓ).patchDomain_le_dom (slodPatch ℓ T)) v ∈ Vtilde ℓ T)
    (hext : ∀ ℓ (i : Fin (ℋ.levelBasisCount ℓ)),
      ∀ T ∈ hslodSupport ℋ ℓ (T₀ ℓ i) (S ℓ i),
        ∀ u (hu : u ∈ localZeroSpace (Vtilde ℓ T)),
          ((E.extendW1p0 ((ℋ.mesh ℓ).patchDomain_le_dom (slodPatch ℓ T))
            ⟨u, localZeroSpace_le_right (Vtilde ℓ T) hu⟩ :
            W1p0 volume E.domain 2) : W1p volume E.domain 2) ∈ Vh)
    {N_E : ℕ} (hcard_idx : ∀ ℓ (i : Fin (ℋ.levelBasisCount ℓ)),
      (hslodSupport ℋ ℓ (T₀ ℓ i) (S ℓ i)).card ≤ N_E) :
    ∃ ζ ≥ (0 : ℝ), ∃ σ ≥ (0 : ℝ), ∀ ℓ (i : Fin (ℋ.levelBasisCount ℓ)),
      E.energyNorm ((hslodGlobalCounterpart E ℋ ℓ
          (fun T ↦ slodNormalized E (ℋ.mesh ℓ) (slodPatch ℓ T) (Vtilde ℓ T) (hclosed ℓ T)
            ⟨T, hmem ℓ T⟩ (c ℓ T)) (T₀ ℓ i) (S ℓ i) (d ℓ i)
          (fun T ↦ slodGlobalCounterpart E (ℋ.mesh ℓ) (slodPatch ℓ T) (Vtilde ℓ T)
            (hclosed ℓ T) Vh hVh hVh_cl ⟨T, hmem ℓ T⟩ (c ℓ T)) : W1p volume E.domain 2) -
        (hslodNormalized E ℋ ℓ
          (fun T ↦ slodNormalized E (ℋ.mesh ℓ) (slodPatch ℓ T) (Vtilde ℓ T) (hclosed ℓ T)
            ⟨T, hmem ℓ T⟩ (c ℓ T)) (T₀ ℓ i) (S ℓ i) (d ℓ i) : W1p volume E.domain 2)) ≤
        (((1 + Metric.diam E.domSet / π) * Real.sqrt (N_E : ℝ)) / Real.sqrt E.alpha) * ζ * σ := by
  let gCoeff : ∀ ℓ : Fin (L + 1), Fin (ℋ.levelBasisCount ℓ) → ℝ := fun ℓ i ↦
    ‖hslodCoeffVector E ℋ ℓ (fun T ↦ slodNormalized E (ℋ.mesh ℓ) (slodPatch ℓ T)
      (Vtilde ℓ T) (hclosed ℓ T) ⟨T, hmem ℓ T⟩ (c ℓ T)) (T₀ ℓ i) (S ℓ i) (d ℓ i)‖
  let gConorm : ∀ ℓ : Fin (L + 1), ℋ.Idx ℓ → ℝ := fun ℓ T ↦
    let _instS :
        SeminormedAddCommGroup (TraceSpace ((ℋ.mesh ℓ).patchDomain (slodPatch ℓ T))
          (Vtilde ℓ T)) := inferInstance
    let _instN :
        NormedSpace ℝ (TraceSpace ((ℋ.mesh ℓ).patchDomain (slodPatch ℓ T))
          (Vtilde ℓ T)) := inferInstance
    ‖E.conormalFunctional ((ℋ.mesh ℓ).patchDomain_le_dom (slodPatch ℓ T))
      (Vtilde ℓ T) (hclosed ℓ T)
      (slodCompanion E (ℋ.mesh ℓ) (slodPatch ℓ T) (Vtilde ℓ T) (hclosed ℓ T)
        ⟨T, hmem ℓ T⟩ (c ℓ T))‖
  have hgC_nn : ∀ ℓ i, 0 ≤ gCoeff ℓ i := fun _ _ ↦ norm_nonneg _
  have hgN_nn : ∀ ℓ T, 0 ≤ gConorm ℓ T := fun ℓ T ↦ by
    dsimp only [gConorm]
    let _instS :
        SeminormedAddCommGroup (TraceSpace ((ℋ.mesh ℓ).patchDomain (slodPatch ℓ T))
          (Vtilde ℓ T)) := inferInstance
    let _instN :
        NormedSpace ℝ (TraceSpace ((ℋ.mesh ℓ).patchDomain (slodPatch ℓ T))
          (Vtilde ℓ T)) := inferInstance
    exact norm_nonneg _
  let ζ₀ : ℝ := ∑ ℓ : Fin (L + 1), ∑ i : Fin (ℋ.levelBasisCount ℓ), gCoeff ℓ i
  let σ₀ : ℝ := ∑ ℓ : Fin (L + 1), ∑ T : ℋ.Idx ℓ, gConorm ℓ T
  have hζ₀ : 0 ≤ ζ₀ := Finset.sum_nonneg fun ℓ _ ↦ Finset.sum_nonneg fun i _ ↦ hgC_nn ℓ i
  have hσ₀ : 0 ≤ σ₀ := Finset.sum_nonneg fun ℓ _ ↦ Finset.sum_nonneg fun T _ ↦ hgN_nn ℓ T
  refine ⟨ζ₀, hζ₀, σ₀, hσ₀, hslod_localization_error_le E ℋ slodPatch hmem Vtilde hclosed Vh hVh
    hVh_cl c T₀ S d hrest hext hζ₀ hσ₀ hcard_idx
    (fun ℓ i ↦ (Finset.single_le_sum (f := fun i' ↦ gCoeff ℓ i')
        (fun i' _ ↦ hgC_nn ℓ i') (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun ℓ' ↦ ∑ i' : Fin (ℋ.levelBasisCount ℓ'), gCoeff ℓ' i')
        (fun ℓ' _ ↦ Finset.sum_nonneg fun i' _ ↦ hgC_nn ℓ' i') (Finset.mem_univ ℓ)))
    (fun ℓ _ T _ ↦ (Finset.single_le_sum (f := fun T' ↦ gConorm ℓ T')
        (fun T' _ ↦ hgN_nn ℓ T') (Finset.mem_univ T)).trans
      (Finset.single_le_sum (f := fun ℓ' ↦ ∑ T' : ℋ.Idx ℓ', gConorm ℓ' T')
        (fun ℓ' _ ↦ Finset.sum_nonneg fun T' _ ↦ hgN_nn ℓ' T') (Finset.mem_univ ℓ)))⟩

/-- Non-vacuity witness statement predicate for the HSLOD basis and localization estimate
(Section 3.2, Lemma 3.5) on `unitIntervalStepElliptic` and `unitIntervalHierarchy`. -/
def UnitIntervalHSLODWitnessProp : Prop :=
  let E := unitIntervalStepElliptic
  let ℋ := unitIntervalHierarchy
  let Vh : Submodule ℝ (W1p volume E.domain 2) := W1p0 volume E.domain 2
  let hVh : Vh ≤ W1p0 volume E.domain 2 := le_rfl
  let hVh_cl : IsClosed (Vh : Set (W1p volume E.domain 2)) :=
    (w1p0Submodule volume E.domain 2).isClosed
  let slodPatch : ∀ ℓ : Fin 2, ℋ.Idx ℓ → Finset (ℋ.Idx ℓ) := fun _ T ↦ {T}
  let hmem : ∀ ℓ T, T ∈ slodPatch ℓ T := fun _ T ↦ Finset.mem_singleton_self T
  let Vtilde : ∀ ℓ (T : ℋ.Idx ℓ),
      Submodule ℝ (W1p volume ((ℋ.mesh ℓ).patchDomain (slodPatch ℓ T)) 2) := fun _ _ ↦ ⊤
  let hclosed : ∀ ℓ (T : ℋ.Idx ℓ),
      IsClosed (Vtilde ℓ T : Set (W1p volume ((ℋ.mesh ℓ).patchDomain (slodPatch ℓ T)) 2)) :=
    fun _ _ ↦ isClosed_univ
  let c : ∀ ℓ (T : ℋ.Idx ℓ),
      {K : {K : ℋ.Idx ℓ // K ∈ slodPatch ℓ T} // K ≠ ⟨T, hmem ℓ T⟩} → ℝ := fun _ _ _ ↦ 0
  let T₀ : ∀ ℓ : Fin 2, Fin (ℋ.levelBasisCount ℓ) → ℋ.Idx ℓ := fun ℓ _ ↦
    cast (unitIntervalHierarchy_idx ℓ).symm ⟨0, pow_pos (by norm_num) (ℓ : ℕ)⟩
  let S : ∀ ℓ : Fin 2, Fin (ℋ.levelBasisCount ℓ) → Finset (ℋ.Idx ℓ) := fun _ _ ↦ Finset.univ
  let d : ∀ ℓ : Fin 2, Fin (ℋ.levelBasisCount ℓ) → ℋ.Idx ℓ → ℝ := fun _ _ _ ↦ 1
  let θ : ∀ ℓ : Fin 2, ℋ.Idx ℓ → W1p0 volume E.domain 2 := fun ℓ T ↦
    slodNormalized E (ℋ.mesh ℓ) (slodPatch ℓ T) (Vtilde ℓ T) (hclosed ℓ T)
      ⟨T, hmem ℓ T⟩ (c ℓ T)
  (∀ ℓ (i : Fin (ℋ.levelBasisCount ℓ)), hslodUnnorm E ℋ ℓ (θ ℓ) (T₀ ℓ i) (S ℓ i) (d ℓ i) ≠ 0) ∧
    (∃ ζ ≥ (0 : ℝ), ∃ σ ≥ (0 : ℝ), ∀ ℓ (i : Fin (ℋ.levelBasisCount ℓ)),
      E.energyNorm ((hslodGlobalCounterpart E ℋ ℓ (θ ℓ) (T₀ ℓ i) (S ℓ i) (d ℓ i)
          (fun T ↦ slodGlobalCounterpart E (ℋ.mesh ℓ) (slodPatch ℓ T) (Vtilde ℓ T)
            (hclosed ℓ T) Vh hVh hVh_cl ⟨T, hmem ℓ T⟩ (c ℓ T)) : W1p volume E.domain 2) -
        (hslodNormalized E ℋ ℓ (θ ℓ) (T₀ ℓ i) (S ℓ i) (d ℓ i) :
          W1p volume E.domain 2)) ≤
        (((1 + Metric.diam E.domSet / π) * Real.sqrt (2 : ℕ)) / Real.sqrt E.alpha) * ζ * σ)

private lemma unitInterval_hslod_nonvacuous_aux : UnitIntervalHSLODWitnessProp := by
  let E := unitIntervalStepElliptic
  let ℋ := unitIntervalHierarchy
  let Vh : Submodule ℝ (W1p volume E.domain 2) := W1p0 volume E.domain 2
  let hVh : Vh ≤ W1p0 volume E.domain 2 := le_rfl
  let hVh_cl : IsClosed (Vh : Set (W1p volume E.domain 2)) :=
    (w1p0Submodule volume E.domain 2).isClosed
  let slodPatch : ∀ ℓ : Fin 2, ℋ.Idx ℓ → Finset (ℋ.Idx ℓ) := fun _ T ↦ {T}
  let hmem : ∀ ℓ T, T ∈ slodPatch ℓ T := fun _ T ↦ Finset.mem_singleton_self T
  let Vtilde : ∀ ℓ (T : ℋ.Idx ℓ),
      Submodule ℝ (W1p volume ((ℋ.mesh ℓ).patchDomain (slodPatch ℓ T)) 2) := fun _ _ ↦ ⊤
  let hclosed : ∀ ℓ (T : ℋ.Idx ℓ),
      IsClosed (Vtilde ℓ T : Set (W1p volume ((ℋ.mesh ℓ).patchDomain (slodPatch ℓ T)) 2)) :=
    fun _ _ ↦ isClosed_univ
  let c : ∀ ℓ (T : ℋ.Idx ℓ),
      {K : {K : ℋ.Idx ℓ // K ∈ slodPatch ℓ T} // K ≠ ⟨T, hmem ℓ T⟩} → ℝ := fun _ _ _ ↦ 0
  let T₀ : ∀ ℓ : Fin 2, Fin (ℋ.levelBasisCount ℓ) → ℋ.Idx ℓ := fun ℓ _ ↦
    cast (unitIntervalHierarchy_idx ℓ).symm ⟨0, pow_pos (by norm_num) (ℓ : ℕ)⟩
  let S : ∀ ℓ : Fin 2, Fin (ℋ.levelBasisCount ℓ) → Finset (ℋ.Idx ℓ) := fun _ _ ↦ Finset.univ
  let d : ∀ ℓ : Fin 2, Fin (ℋ.levelBasisCount ℓ) → ℋ.Idx ℓ → ℝ := fun _ _ _ ↦ 1
  let θ : ∀ ℓ : Fin 2, ℋ.Idx ℓ → W1p0 volume E.domain 2 := fun ℓ T ↦
    slodNormalized E (ℋ.mesh ℓ) (slodPatch ℓ T) (Vtilde ℓ T) (hclosed ℓ T)
      ⟨T, hmem ℓ T⟩ (c ℓ T)
  have h_unnorm_ne : ∀ ℓ (i : Fin (ℋ.levelBasisCount ℓ)),
      hslodUnnorm E ℋ ℓ (θ ℓ) (T₀ ℓ i) (S ℓ i) (d ℓ i) ≠ 0 := fun ℓ _ ↦
    hslod_unnorm_singleton_ne_zero E ℋ dyadicInterval_lodSchurMatrix_posDef
      (fun ℓ' ↦ cast (unitIntervalHierarchy_idx ℓ').symm ⟨0, pow_pos (by norm_num) (ℓ' : ℕ)⟩) ℓ
  have hcard_idx : ∀ ℓ (i : Fin (ℋ.levelBasisCount ℓ)),
      (hslodSupport ℋ ℓ (T₀ ℓ i) (S ℓ i)).card ≤ 2 := fun ℓ _ ↦ by
    have hcard : Fintype.card (ℋ.Idx ℓ) = 2 ^ (ℓ : ℕ) := by
      rw [Fintype.card_congr (Equiv.cast (unitIntervalHierarchy_idx ℓ)), Fintype.card_fin]
    exact (Finset.card_le_univ _).trans (by rw [hcard]; fin_cases ℓ <;> simp)
  exact ⟨h_unnorm_ne, hslod_localization_error_sum_bound E ℋ slodPatch hmem Vtilde hclosed Vh hVh
    hVh_cl c T₀ S d (fun _ _ _ _ _ _ ↦ Submodule.mem_top)
    (fun _ _ _ _ u hu ↦ (E.extendW1p0 _ ⟨u, localZeroSpace_le_right _ hu⟩).2) hcard_idx⟩

private lemma hat1DBasis_stiffness_one :
    stiffnessMatrix unitIntervalStepElliptic
      (fun p : Σ _ : Fin 1, Fin 2 ↦ hat1DBasis p.2) = 1 := by
  ext ⟨a, i⟩ ⟨b, j⟩; fin_cases a; fin_cases b
  simp only [stiffnessMatrix_apply, Matrix.one_apply, Sigma.ext_iff, heq_eq_eq, true_and]
  simpa [stiffnessMatrix_apply, Matrix.one_apply] using
    congrFun (congrFun stiffnessMatrix_hat1DBasis i) j

private lemma hat1DBasis_stage3_one :
    stage3Matrix unitIntervalStepElliptic
      (fun p : Σ _ : Fin 1, Fin 2 ↦ hat1DBasis p.2) 1 = 1 := by
  have hstiff := hat1DBasis_stiffness_one
  have hdiag1 : ∀ ℓ : Fin 1,
      diagBlock (stiffnessMatrix unitIntervalStepElliptic
        (fun p : Σ _ : Fin 1, Fin 2 ↦ hat1DBasis p.2)) ℓ = 1 := fun ℓ ↦ by
    fin_cases ℓ; ext u v; simp [hstiff, Matrix.one_apply]
  have hcg_eq : ∀ j : Fin 2,
      (1 : Matrix (Fin 2) (Fin 2) ℝ).cgIterate (EuclideanSpace.single j (1 : ℝ)) 0 1 =
        EuclideanSpace.single j (1 : ℝ) := fun j ↦ by
    have hle := Matrix.energyNorm_cgIterate_sub_le_l2CondNumber
      (Matrix.PosDef.one (n := Fin 2) (R := ℝ)) (EuclideanSpace.single j (1 : ℝ)) 0 1
    dsimp only at hle
    rw [Matrix.l2CondNumber_one, Real.sqrt_one, sub_self, zero_div, pow_one, mul_zero,
      zero_mul] at hle
    have h0 : (1 : Matrix (Fin 2) (Fin 2) ℝ).cgIterate (EuclideanSpace.single j (1 : ℝ)) 0 1 -
        (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.toEuclideanLin (EuclideanSpace.single j (1 : ℝ)) = 0 :=
      (Matrix.energyNorm_eq_zero_iff (Matrix.PosDef.one (n := Fin 2) (R := ℝ))).mp
        (le_antisymm hle (Matrix.energyNorm_nonneg _ _))
    have hinv : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.toEuclideanLin
        (EuclideanSpace.single j (1 : ℝ)) = EuclideanSpace.single j (1 : ℝ) := by
      ext i; simp [Matrix.toEuclideanLin]
    rw [hinv] at h0
    exact sub_eq_zero.mp h0
  ext ⟨a, i⟩ ⟨b, j⟩; fin_cases a; fin_cases b
  rw [stage3Matrix_apply_same, hdiag1, hcg_eq j]
  change (EuclideanSpace.single j (1 : ℝ)).ofLp i = _
  rw [EuclideanSpace.single, PiLp.single_apply, Matrix.one_apply]
  by_cases hij : i = j <;> simp [hij]

private lemma hat1DBasis_ops_ne_zero :
    let E := unitIntervalStepElliptic
    let φhat : (Σ _ : Fin 1, Fin 2) → W1p0 volume E.domain 2 := fun p ↦ hat1DBasis p.2
    let f : Lp ℝ 2 (volume.restrict E.domSet) :=
      W1p.value (hat1DBasis 0 : W1p volume E.domain 2)
    stage1Op E φhat f ≠ 0 ∧ stage2Op E φhat f ≠ 0 ∧
      stage3Op E φhat 1 f ≠ 0 ∧ stage4Op E φhat (stage3Matrix E φhat 1) (1 / 2) f ≠ 0 := by
  intro E φhat f
  let e : (Σ _ : Fin 1, Fin 2) ≃ Fin 2 :=
    ⟨fun p ↦ p.2, fun i ↦ ⟨0, i⟩, fun ⟨a, _⟩ ↦ by fin_cases a; rfl, fun _ ↦ rfl⟩
  have hφhat : LinearIndependent ℝ φhat := linearIndependent_hat1DBasis.comp e e.injective
  have hstiff_one : stiffnessMatrix E φhat = 1 := hat1DBasis_stiffness_one
  have hstage3_one : stage3Matrix E φhat 1 = 1 := hat1DBasis_stage3_one
  have hthresh_one : thresholdMatrix (stage3Matrix E φhat 1) (1 / 2) = 1 := by
    ext p q
    rw [hstage3_one, thresholdMatrix_apply]
    by_cases hpq : p = q
    · subst hpq
      rw [Matrix.one_apply_eq, abs_one, ite_eq_right_iff]
      intro h; exact absurd h (by norm_num)
    · rw [Matrix.one_apply_ne hpq, abs_zero, ite_eq_left_iff]
      intro h; exact absurd (by norm_num : (0 : ℝ) < 1 / 2) h
  have hrec_ne : reconstruct φhat (loadVec E φhat f) ≠ 0 := fun h0 ↦ by
    rw [reconstruct_def] at h0
    have hc0 := Fintype.linearIndependent_iff.mp hφhat _ h0 ⟨0, 0⟩
    rw [loadVec_apply, real_inner_self_eq_norm_sq] at hc0
    exact hat1DBasis0_value_ne_zero (norm_eq_zero.mp (sq_eq_zero_iff.mp hc0))
  have hs1_ne : stage1Op E φhat f ≠ 0 :=
    ne_of_eq_of_ne ((stage1Op_def E φhat f).trans ((compressedOp_def E φhat _ f).trans
      (congrArg (reconstruct φhat) ((congrArg (· *ᵥ loadVec E φhat f)
        (by rw [hstiff_one, inv_one] : (stiffnessMatrix E φhat)⁻¹ = 1)).trans
        (Matrix.one_mulVec (loadVec E φhat f)))))) hrec_ne
  have hs2_ne : stage2Op E φhat f ≠ 0 := by
    have hbd1 : blockDiagMatrix (stiffnessMatrix E φhat) = 1 := by
      rw [hstiff_one]
      ext ⟨a, i⟩ ⟨b, j⟩; fin_cases a; fin_cases b
      rw [blockDiagMatrix_apply]; exact ite_eq_left rfl
    exact ne_of_eq_of_ne ((stage2Op_def E φhat f).trans ((compressedOp_def E φhat _ f).trans
      (congrArg (reconstruct φhat) ((congrArg (· *ᵥ loadVec E φhat f)
        (by rw [hbd1, inv_one] : (blockDiagMatrix (stiffnessMatrix E φhat))⁻¹ = 1)).trans
        (Matrix.one_mulVec (loadVec E φhat f)))))) hrec_ne
  have hs3_ne : stage3Op E φhat 1 f ≠ 0 :=
    ne_of_eq_of_ne ((stage3Op_def E φhat 1 f).trans ((compressedOp_def E φhat _ f).trans
      (congrArg (reconstruct φhat) ((congrArg (· *ᵥ loadVec E φhat f) hstage3_one).trans
        (Matrix.one_mulVec (loadVec E φhat f)))))) hrec_ne
  have hs4_ne : stage4Op E φhat (stage3Matrix E φhat 1) (1 / 2) f ≠ 0 :=
    ne_of_eq_of_ne ((stage4Op_def E φhat (stage3Matrix E φhat 1) (1 / 2) f).trans
      ((compressedOp_def E φhat _ f).trans
        (congrArg (reconstruct φhat) ((congrArg (· *ᵥ loadVec E φhat f) hthresh_one).trans
          (Matrix.one_mulVec (loadVec E φhat f)))))) hrec_ne
  exact ⟨hs1_ne, hs2_ne, hs3_ne, hs4_ne⟩

/-- Non-vacuity witness statement predicate for the four-stage sparse compression bounds
(Section 4, Theorems 4.3, 4.6, 4.9, 4.10, and 4.11) on `hat1DBasis` and `stage3Matrix`. -/
def UnitIntervalCompressionWitnessProp : Prop :=
  let E := unitIntervalStepElliptic
  let ℋ := unitIntervalHierarchy
  let Vh : Submodule ℝ (W1p volume E.domain 2) := W1p0 volume E.domain 2
  let hVh : Vh ≤ W1p0 volume E.domain 2 := le_rfl
  let hVh_cl : IsClosed (Vh : Set (W1p volume E.domain 2)) :=
    (w1p0Submodule volume E.domain 2).isClosed
  let φhat : (Σ _ : Fin 1, Fin 2) → W1p0 volume E.domain 2 := fun p ↦ hat1DBasis p.2
  let f : Lp ℝ 2 (volume.restrict E.domSet) :=
    W1p.value (hat1DBasis 0 : W1p volume E.domain 2)
  f ≠ 0 ∧ stage1Op E φhat f ≠ 0 ∧ stage2Op E φhat f ≠ 0 ∧
    stage3Op E φhat 1 f ≠ 0 ∧ stage4Op E φhat (stage3Matrix E φhat 1) (1 / 2) f ≠ 0 ∧
  ∃ ζ ≥ (0 : ℝ), ∃ σ ≥ (0 : ℝ),
    let g : (Σ _ : Fin 1, Fin 2) → Lp ℝ 2 (volume.restrict E.domSet) := fun p ↦
      (ℋ.mesh 1).cellIndicator
        (cast (by rw [unitIntervalHierarchy_idx]; rfl : Fin 2 = ℋ.Idx 1) p.2)
    let hA : (stiffnessMatrix E φhat).PosDef :=
      stiffnessMatrix_posDef_of_linearIndependent E
        (linearIndependent_hat1DBasis.comp (fun p : Σ _ : Fin 1, Fin 2 ↦ p.2)
          (fun ⟨a, x⟩ ⟨b, y⟩ h ↦ by fin_cases a; fin_cases b; cases h; rfl))
    let C_block := Real.sqrt
      (Finset.univ.sup' Finset.univ_nonempty
          (fun ℓ ↦ (posDef_diagBlock_of_posDef hA ℓ).isHermitian.maxEigenvalue) +
        ‖offBlockDiag (stiffnessMatrix E φhat)‖)
    let δ_tr := Real.sqrt (∑ ℓ : Fin 1,
      ‖offBlockRow (stiffnessMatrix E φhat) ℓ‖ ^ 2 /
        (posDef_diagBlock_of_posDef hA ℓ).isHermitian.minEigenvalue ^ 2)
    E.energyNorm (((E.solOp f : W1p0 volume E.domain 2) : W1p volume E.domain 2) -
        (stage1Op E φhat f : W1p volume E.domain 2)) ≤
      E.energyNorm (((E.solOp f : W1p0 volume E.domain 2) : W1p volume E.domain 2) -
        (E.galerkinSolOp Vh hVh hVh_cl f).1) +
      (ℋ.meshSize ⟨1, by norm_num⟩ / (π * Real.sqrt E.alpha)) *
        ‖f - (ℋ.mesh ⟨1, by norm_num⟩).l2Proj f‖ +
      ((Real.sqrt (1 : ℕ) * Real.sqrt (2 : ℝ) * (1 + Metric.diam E.domSet / π)) /
        Real.sqrt E.alpha) * ζ * σ *
        (‖f‖ / Real.sqrt (gramMatrix_isHermitian g).minEigenvalue) ∧
    E.energyNorm ((stage1Op E φhat f : W1p volume E.domain 2) -
        (stage2Op E φhat f : W1p volume E.domain 2)) ≤
      Real.sqrt ((Finset.univ.sup' Finset.univ_nonempty
          (fun ℓ ↦ (posDef_diagBlock_of_posDef hA ℓ).isHermitian.maxEigenvalue) +
        ‖offBlockDiag (stiffnessMatrix E φhat)‖) *
        ∑ ℓ : Fin 1, ‖offBlockRow (stiffnessMatrix E φhat) ℓ‖ ^ 2 /
          (posDef_diagBlock_of_posDef hA ℓ).isHermitian.minEigenvalue ^ 2) *
        (Metric.diam E.domSet * ‖f‖ /
          (π * Real.sqrt (hA.isHermitian.minEigenvalue * E.alpha))) ∧
    E.energyNorm ((stage2Op E φhat f : W1p volume E.domain 2) -
        (stage3Op E φhat 1 f : W1p volume E.domain 2)) ≤
      C_block * (0 : ℝ) * Real.sqrt (2 : ℝ) *
        (Metric.diam E.domSet / (π * Real.sqrt E.alpha)) * ‖f‖ ∧
    E.energyNorm ((compressedOp E φhat (stage3Matrix E φhat 1) f : W1p volume E.domain 2) -
        (stage4Op E φhat (stage3Matrix E φhat 1) (1 / 2) f :
          W1p volume E.domain 2)) ≤
      C_block * ((maxRowColNNZ (discardedMatrix (stage3Matrix E φhat 1) (1 / 2)) : ℝ) *
        (1 / 2 : ℝ)) * Real.sqrt (2 : ℝ) *
        (Metric.diam E.domSet / (π * Real.sqrt E.alpha)) * ‖f‖ ∧
    E.energyNorm (((E.solOp f : W1p0 volume E.domain 2) : W1p volume E.domain 2) -
        (stage4Op E φhat (stage3Matrix E φhat 1) (1 / 2) f :
          W1p volume E.domain 2)) ≤
      E.energyNorm (((E.solOp f : W1p0 volume E.domain 2) : W1p volume E.domain 2) -
        (E.galerkinSolOp Vh hVh hVh_cl f).1) +
      (ℋ.meshSize ⟨1, by norm_num⟩ / (π * Real.sqrt E.alpha)) *
        ‖f - (ℋ.mesh ⟨1, by norm_num⟩).l2Proj f‖ +
      ((Real.sqrt (1 : ℕ) * Real.sqrt (2 : ℝ) * (1 + Metric.diam E.domSet / π)) /
        Real.sqrt E.alpha) * ζ * σ *
        (‖f‖ / Real.sqrt (gramMatrix_isHermitian g).minEigenvalue) +
      C_block * δ_tr * (Metric.diam E.domSet * ‖f‖ /
        (π * Real.sqrt (hA.isHermitian.minEigenvalue * E.alpha))) +
      C_block * (0 : ℝ) * Real.sqrt (2 : ℝ) *
        (Metric.diam E.domSet / (π * Real.sqrt E.alpha)) * ‖f‖ +
      C_block * ((maxRowColNNZ (discardedMatrix (stage3Matrix E φhat 1) (1 / 2)) : ℝ) *
        (1 / 2 : ℝ)) * Real.sqrt (2 : ℝ) *
        (Metric.diam E.domSet / (π * Real.sqrt E.alpha)) * ‖f‖

private lemma unitInterval_compression_nonvacuous_aux :
    UnitIntervalCompressionWitnessProp := by
  let E := unitIntervalStepElliptic
  let ℋ := unitIntervalHierarchy
  let Vh : Submodule ℝ (W1p volume E.domain 2) := W1p0 volume E.domain 2
  let hVh : Vh ≤ W1p0 volume E.domain 2 := le_rfl
  let hVh_cl : IsClosed (Vh : Set (W1p volume E.domain 2)) :=
    (w1p0Submodule volume E.domain 2).isClosed
  let φhat : (Σ _ : Fin 1, Fin 2) → W1p0 volume E.domain 2 := fun p ↦ hat1DBasis p.2
  let f : Lp ℝ 2 (volume.restrict E.domSet) :=
    W1p.value (hat1DBasis 0 : W1p volume E.domain 2)
  let e : (Σ _ : Fin 1, Fin 2) ≃ Fin 2 :=
    ⟨fun p ↦ p.2, fun i ↦ ⟨0, i⟩, fun ⟨a, _⟩ ↦ by fin_cases a; rfl, fun _ ↦ rfl⟩
  have hφhat : LinearIndependent ℝ φhat := linearIndependent_hat1DBasis.comp e e.injective
  have hidx1_eq : Fin 2 = ℋ.Idx 1 := by rw [unitIntervalHierarchy_idx]; rfl
  let g : (Σ _ : Fin 1, Fin 2) → Lp ℝ 2 (volume.restrict E.domSet) := fun p ↦
    (ℋ.mesh 1).cellIndicator (cast hidx1_eq p.2)
  let eIdx : (Σ _ : Fin 1, Fin 2) ≃ ℋ.Idx 1 := e.trans (Equiv.cast hidx1_eq)
  have hg_lin : LinearIndependent ℝ g :=
    (ℋ.mesh 1).linearIndependent_cellIndicator.comp eIdx eIdx.injective
  have hg_span : (ℋ.mesh ⟨1, by norm_num⟩).piecewiseConstSpace ≤
      Submodule.span ℝ (Set.range g) := by
    change (ℋ.mesh 1).piecewiseConstSpace ≤ Submodule.span ℝ (Set.range g)
    intro v hv
    rw [← (ℋ.mesh 1).l2Proj_eq_self_of_mem hv, (ℋ.mesh 1).l2Proj_def]
    refine Submodule.sum_mem _ fun T _ ↦ Submodule.smul_mem _ _ ?_
    refine Submodule.subset_span ⟨⟨0, cast hidx1_eq.symm T⟩, ?_⟩
    dsimp only [g]; rw [cast_cast, cast_eq]
  let σ₁ : ℝ := ∑ p : Σ _ : Fin 1, Fin 2,
    E.energyNorm ((E.galerkinSolOp Vh hVh hVh_cl (g p)).1 - (φhat p : W1p volume E.domain 2)) *
      Real.sqrt E.beta
  have hσ₁ : 0 ≤ σ₁ := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (E.energyNorm_nonneg _)
    (Real.sqrt_nonneg _)
  have hconorm₁ : ∀ p : Σ _ : Fin 1, Fin 2, ∀ w : W1p volume E.domain 2, w ∈ Vh →
      |E.energyForm ((E.galerkinSolOp Vh hVh hVh_cl (g p)).1 -
          (φhat p : W1p volume E.domain 2)) w| ≤
        (Real.sqrt (1 : ℕ) * (1 : ℝ) * σ₁) * ‖W1p.restrictL le_rfl w‖ := fun p w _ ↦ by
    have h1 := E.abs_energyForm_le_energyNorm_mul
      ((E.galerkinSolOp Vh hVh hVh_cl (g p)).1 - (φhat p : W1p volume E.domain 2)) w
    have h2 : E.energyNorm w ≤ Real.sqrt E.beta * ‖W1p.restrictL le_rfl w‖ := by
      rw [W1p.restrictL_self]
      exact (E.energyNorm_le_sqrt_beta_mul_norm_gradient w).trans
        (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le w) (Real.sqrt_nonneg _))
    have h3 : E.energyNorm ((E.galerkinSolOp Vh hVh hVh_cl (g p)).1 -
        (φhat p : W1p volume E.domain 2)) * Real.sqrt E.beta ≤ σ₁ :=
      Finset.single_le_sum (f := fun q : Σ _ : Fin 1, Fin 2 ↦
          E.energyNorm ((E.galerkinSolOp Vh hVh hVh_cl (g q)).1 -
            (φhat q : W1p volume E.domain 2)) * Real.sqrt E.beta)
        (fun _ _ ↦ mul_nonneg (E.energyNorm_nonneg _) (Real.sqrt_nonneg _)) (Finset.mem_univ p)
    calc |E.energyForm ((E.galerkinSolOp Vh hVh hVh_cl (g p)).1 -
          (φhat p : W1p volume E.domain 2)) w|
        ≤ E.energyNorm ((E.galerkinSolOp Vh hVh hVh_cl (g p)).1 -
            (φhat p : W1p volume E.domain 2)) * (Real.sqrt E.beta * ‖W1p.restrictL le_rfl w‖) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (E.energyNorm_nonneg _))
      _ = (E.energyNorm ((E.galerkinSolOp Vh hVh hVh_cl (g p)).1 -
            (φhat p : W1p volume E.domain 2)) * Real.sqrt E.beta) * ‖W1p.restrictL le_rfl w‖ := by
          ring
      _ ≤ (Real.sqrt (1 : ℕ) * (1 : ℝ) * σ₁) * ‖W1p.restrictL le_rfl w‖ := by
          simp only [Nat.cast_one, Real.sqrt_one, one_mul]
          exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
  have hov : ∀ᵐ x ∂volume.restrict E.domSet,
      (∑ p : Σ _ : Fin 1, Fin 2,
        (E.domain : Set (EuclideanSpace ℝ (Fin (0 + 1)))).indicator (fun _ ↦ (1 : ℝ)) x) ≤ 2 :=
    Filter.Eventually.of_forall fun x ↦ by
      calc ∑ p : Σ _ : Fin 1, Fin 2,
            (E.domain : Set (EuclideanSpace ℝ (Fin (0 + 1)))).indicator (fun _ ↦ (1 : ℝ)) x
          ≤ ∑ _p : Σ _ : Fin 1, Fin 2, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl)
              (fun _ ↦ zero_le_one)
        _ = 2 := by simp
  have hSk : ‖(blockDiagMatrix (stiffnessMatrix E φhat))⁻¹ - stage3Matrix E φhat 1‖ ≤ 0 := by
    have hbd1 : blockDiagMatrix (stiffnessMatrix E φhat) = 1 := by
      rw [hat1DBasis_stiffness_one]
      ext ⟨a, i⟩ ⟨b, j⟩; fin_cases a; fin_cases b
      rw [blockDiagMatrix_apply]; exact ite_eq_left rfl
    rw [hbd1, inv_one, hat1DBasis_stage3_one, sub_self, norm_zero]
  have hΩ_le : ∀ _p : Σ _ : Fin 1, Fin 2, E.domain ≤ E.domain := fun _ ↦ le_rfl
  have hsupp_φ : ∀ p : Σ _ : Fin 1, Fin 2, ∀ᵐ x ∂volume.restrict E.domSet,
      x ∉ (E.domain : Set (EuclideanSpace ℝ (Fin (0 + 1)))) →
        W1p.value (φhat p : W1p volume E.domain 2) x = 0 :=
    fun _ ↦ Filter.Eventually.mono (ae_restrict_mem E.domain.isOpen.measurableSet)
      fun _ hx hnot ↦ absurd hx hnot
  have hφ_mem : ∀ p : Σ _ : Fin 1, Fin 2, (φhat p : W1p volume E.domain 2) ∈ Vh :=
    fun p ↦ (φhat p).2
  have hnorm_φ : ∀ p : Σ _ : Fin 1, Fin 2, E.energyNorm (φhat p : W1p volume E.domain 2) = 1 :=
    fun p ↦ energyNorm_hat1DBasis p.2
  exact ⟨hat1DBasis0_value_ne_zero, hat1DBasis_ops_ne_zero.1, hat1DBasis_ops_ne_zero.2.1,
    hat1DBasis_ops_ne_zero.2.2.1, hat1DBasis_ops_ne_zero.2.2.2,
    ⟨1, zero_le_one, σ₁, hσ₁,
      stage1Op_error_le E ℋ Vh hVh hVh_cl g hg_lin hg_span φhat hφhat hφ_mem (fun _ ↦ E.domain)
        hΩ_le (by norm_num) hov zero_le_one hσ₁ hconorm₁ f,
      energyNorm_stage1Op_sub_stage2Op_le E hφhat f,
      energyNorm_stage2Op_sub_stage3Op_cg_le E hφhat hnorm_φ (fun _ ↦ E.domain) hΩ_le hsupp_φ
        (by norm_num) hov 1 hSk f,
      energyNorm_stage3Op_sub_stage4Op_le E hφhat hnorm_φ (fun _ ↦ E.domain) hΩ_le hsupp_φ
        (by norm_num) hov (stage3Matrix E φhat 1) (by norm_num) f,
      overall_compression_error_stage3_le E ℋ Vh hVh hVh_cl g hg_lin hg_span φhat hφhat hφ_mem
        hnorm_φ (fun _ ↦ E.domain) hΩ_le hsupp_φ (by norm_num) hov zero_le_one hσ₁ hconorm₁
        1 hSk (by norm_num) f⟩⟩

/-- Joint non-vacuity witness on $\Omega = (0, 1)$ for Section 3.2 (HSLOD basis and Lemma 3.5),
Section 3.3 (Theorem 3.8 eigenvalue positivity on `hat1DOsc`), and Section 4 (Theorems 4.3, 4.6,
4.9, 4.10, and 4.11 on `hat1DBasis` and `stage3Matrix`). -/
theorem unitInterval_hslod_and_compression_nonvacuous :
    UnitIntervalHSLODWitnessProp ∧
      0 < (transpose_mul_self_isHermitian
        (scaledProjMatrix unitIntervalHierarchy 1 hat1DOsc)).minEigenvalue ∧
      UnitIntervalCompressionWitnessProp :=
  ⟨unitInterval_hslod_nonvacuous_aux, hat1DOsc_projMatrix_minEigenvalue_pos,
    unitInterval_compression_nonvacuous_aux⟩

end Papers.arxiv_2407_18671
