module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Klingler, Tim Netzer, "Homotopy
   Methods for Convex Optimization", arXiv:2403.02095, https://arxiv.org/abs/2403.02095, DOI:
   https://doi.org/10.1137/24m1693416. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02095.Defs
public import Mathlib.Topology.ClusterPt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Existence and Uniqueness of the Optimal Homotopy Path

Invertibility of `linearHomotopyMatrix` and existence, uniqueness, boundedness, and cluster-point
optimality of the optimal trajectory under standard Lean axioms (`arXiv:2403.02095`,
`\label{lem:invertability}`, `\label{prop:uniqueness}`).

## Main declarations

* `inner_gradient_parallelQ`, `isUnit_linearHomotopyMatrix`, `regular_homotopy_radial_dilation`,
  `isBounded_iUnion_of_isRegularHomotopy`, `existsUnique_optimal_path_on_interval`,
  `existsUnique_optimal_homotopy_path_Ico`, `clusterPt_optimal_homotopy_path_one`,
  `tendsto_optimal_homotopy_path_one`, `existsUnique_optimal_homotopy_path_Icc`.
-/

public section

namespace Papers.arxiv_2403_02095

open Filter Matrix Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace NNReal Pointwise

/-! ### 1. Gradient of `parallelQ` and Invertibility of `linearHomotopyMatrix` -/

private lemma inner_gradient_eq_fderiv' {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x v : EuclideanSpace ℝ (Fin n)} : ⟪∇ g x, v⟫_ℝ = fderiv ℝ g x v := by
  change InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ g x) v = fderiv ℝ g x v
  simp [gradient]

private noncomputable def coordCLM {n : ℕ} (m : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.single m (1 : ℝ))
private lemma coordCLM_apply {n : ℕ} (m : Fin n) (u : EuclideanSpace ℝ (Fin n)) :
    coordCLM m u = u.ofLp m := by simp [coordCLM, EuclideanSpace.inner_single_left]

private lemma sum_single_ofLp {n : ℕ} (c : Fin n → ℝ) (j : Fin n) :
    (∑ i : Fin n, c i • EuclideanSpace.single i (1 : ℝ)).ofLp j = c j := by
  rw [← coordCLM_apply, map_sum, Finset.sum_eq_single j]
  · simp [coordCLM_apply, EuclideanSpace.single]
  · intro b _ hbj; simp [coordCLM_apply, EuclideanSpace.single, hbj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma Icc_max_min_eq (a b t δ : ℝ) :
    Icc (max a (t - δ)) (min b (t + δ)) = Icc (t - δ) (t + δ) ∩ Icc a b := by
  ext s; simp only [mem_inter_iff, mem_Icc, max_le_iff, le_min_iff]; tauto

private lemma picard_mul_max_le {tMin₀ tMax₀ tStar r δ : ℝ} {L : ℝ≥0}
    (htStar : tStar ∈ Icc (max tMin₀ (tStar - δ)) (min tMax₀ (tStar + δ)))
    (hδ_le : δ ≤ r / ((L : ℝ) + 1)) (hr_pos : 0 < r) :
    (L : ℝ) * max (min tMax₀ (tStar + δ) -
        (⟨tStar, htStar⟩ : Icc (max tMin₀ (tStar - δ)) (min tMax₀ (tStar + δ))))
      ((⟨tStar, htStar⟩ : Icc (max tMin₀ (tStar - δ)) (min tMax₀ (tStar + δ))) -
        max tMin₀ (tStar - δ)) ≤ (r : ℝ) - (0 : ℝ≥0) := by
  change (L : ℝ) * max (min tMax₀ (tStar + δ) - tStar) (tStar - max tMin₀ (tStar - δ)) ≤ r - 0
  have hmax_le : max (min tMax₀ (tStar + δ) - tStar) (tStar - max tMin₀ (tStar - δ)) ≤ δ :=
    max_le (by linarith [min_le_right tMax₀ (tStar + δ)])
      (by linarith [le_max_right tMin₀ (tStar - δ)])
  have hpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hL_mul : (L : ℝ) * δ ≤ r := (mul_le_mul_of_nonneg_left hδ_le L.coe_nonneg).trans
    ((mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hr_pos.le hpos.le)).trans_eq
      (mul_div_cancel₀ r hpos.ne'))
  linarith [mul_le_mul_of_nonneg_left hmax_le L.coe_nonneg]

private lemma norm_single_one_le {n : ℕ} (j : Fin n) : ‖EuclideanSpace.single j (1 : ℝ)‖ ≤ 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_one, Finset.sum_eq_single j]
  · simp [EuclideanSpace.single]
  · intro b _ hbj; simp [EuclideanSpace.single, hbj]
  · intro hj; exact absurd (Finset.mem_univ j) hj
private lemma single_zero_ne_zero {n : ℕ} (hn_pos : 0 < n) :
    (EuclideanSpace.single (⟨0, hn_pos⟩ : Fin n) (1 : ℝ)) ≠ 0 := fun h0 ↦ by
  have := congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp ⟨0, hn_pos⟩) h0
  simp [EuclideanSpace.single] at this
private lemma hasFDerivAt_gradient_coord {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {a : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ a) (m : Fin n) :
    HasFDerivAt (fun y ↦ (∇ φ y).ofLp m) ((coordCLM m).comp (fderiv ℝ (∇ φ) a)) a := by
  have hdiff_fd := (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdiff_grad : DifferentiableAt ℝ (∇ φ) a :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearEquiv
      ).differentiableAt.comp a hdiff_fd
  exact ((coordCLM m).hasFDerivAt.comp a hdiff_grad.hasFDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ (coordCLM_apply m (∇ φ y)).symm)
private lemma fderiv_gradient_coord_apply {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {a : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ a) (m : Fin n)
    (v : EuclideanSpace ℝ (Fin n)) :
    ((coordCLM m).comp (fderiv ℝ (∇ φ) a)) v = (Optimization.hessianMatrix φ a *ᵥ v.ofLp) m := by
  have hdiff_fd := (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  conv_lhs => rw [show v = ∑ j : Fin n, v.ofLp j • EuclideanSpace.single j (1 : ℝ) by
    ext j; exact (sum_single_ofLp v.ofLp j).symm]
  rw [map_sum]; simp only [ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul, coordCLM_apply,
    mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Optimization.hessianMatrix_eq_fderiv_gradient hdiff_fd j m,
    ← (Optimization.hessianMatrix_isSymm hφ).apply m j, mul_comm]

/-- Directional derivative of `parallelQ k i g q` at `a` expressed via the Hessian matrices of `g`
and `q`. -/
theorem inner_gradient_parallelQ {n : ℕ} (k i : Fin n)
    {g q : EuclideanSpace ℝ (Fin n) → ℝ} {a : EuclideanSpace ℝ (Fin n)}
    (hg : ContDiffAt ℝ 2 g a) (hq : ContDiffAt ℝ 2 q a) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪∇ (parallelQ k i g q) a, v⟫_ℝ =
      (Optimization.hessianMatrix g a *ᵥ v.ofLp) k * (∇ q a).ofLp i +
        (∇ g a).ofLp k * (Optimization.hessianMatrix q a *ᵥ v.ofLp) i -
        (Optimization.hessianMatrix g a *ᵥ v.ofLp) i * (∇ q a).ofLp k -
        (∇ g a).ofLp i * (Optimization.hessianMatrix q a *ᵥ v.ofLp) k := by
  have hQ : HasFDerivAt (parallelQ k i g q)
      (((∇ g a).ofLp k • ((coordCLM i).comp (fderiv ℝ (∇ q) a)) +
          (∇ q a).ofLp i • ((coordCLM k).comp (fderiv ℝ (∇ g) a))) -
        ((∇ g a).ofLp i • ((coordCLM k).comp (fderiv ℝ (∇ q) a)) +
          (∇ q a).ofLp k • ((coordCLM i).comp (fderiv ℝ (∇ g) a)))) a :=
    (((hasFDerivAt_gradient_coord hg k).mul (hasFDerivAt_gradient_coord hq i)).sub
      ((hasFDerivAt_gradient_coord hg i).mul (hasFDerivAt_gradient_coord hq k))
      ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ parallelQ_apply k i g q y)
  rw [inner_gradient_eq_fderiv', hQ.fderiv]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, fderiv_gradient_coord_apply hg,
    fderiv_gradient_coord_apply hq]; ring
private lemma hessianMatrix_linear_eq_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (a : EuclideanSpace ℝ (Fin n)) :
    Optimization.hessianMatrix (f : EuclideanSpace ℝ (Fin n) → ℝ) a = 0 := by
  ext j m; rw [Optimization.hessianMatrix_apply,
    show fderiv ℝ (f : EuclideanSpace ℝ (Fin n) → ℝ) = Function.const _ f from funext fun _ ↦
      f.fderiv, fderiv_const]; simp

/-- At any stationary point `a` of a continuous linear objective `f` on `{p t = 0}` where
`(∇ f a).ofLp k ≠ 0`, `p t` is $C^2$, and `p t` is strictly quasi-concave, the coefficient matrix
`linearHomotopyMatrix k f p a t` is invertible. -/
theorem isUnit_linearHomotopyMatrix {n : ℕ} {k : Fin n}
    {f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {a : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hfk : (∇ (f : EuclideanSpace ℝ (Fin n) → ℝ) a).ofLp k ≠ 0)
    (hp_c2 : ContDiffAt ℝ 2 (p t) a)
    (hstat : IsStationaryPoint f (p t) a)
    (hsqc : IsStrictlyQuasiConcaveAt (p t) a) :
    IsUnit (linearHomotopyMatrix k f p a t) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet
  obtain ⟨w, hw_ne, hw_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 w
  have hv_ne : v ≠ 0 := fun hv0 ↦ hw_ne (by ext i; exact congr_arg (fun z ↦ z.ofLp i) hv0)
  rw [linearHomotopyMatrix_def] at hw_ker
  obtain ⟨hvp, hvQ⟩ := (homotopyMatrix_mulVec_eq_zero_iff k (fun _ ↦ f) p a v t).mp hw_ker
  obtain ⟨_, lam, hlam⟩ := (isStationaryPoint_iff f (p t) a).mp hstat
  have hvf : ⟪∇ (f : EuclideanSpace ℝ (Fin n) → ℝ) a, v⟫_ℝ = 0 := by
    rw [hlam, inner_smul_left, RCLike.conj_to_real, hvp, mul_zero]
  have hall : ∀ i : Fin n,
      (∇ (f : EuclideanSpace ℝ (Fin n) → ℝ) a).ofLp k *
        (Optimization.hessianMatrix (p t) a *ᵥ v.ofLp) i =
      (∇ (f : EuclideanSpace ℝ (Fin n) → ℝ) a).ofLp i *
        (Optimization.hessianMatrix (p t) a *ᵥ v.ofLp) k := fun i ↦ by
    by_cases hik : i = k
    · subst hik; ring
    · have hQi := hvQ i hik
      rw [inner_gradient_parallelQ k i f.contDiff.contDiffAt hp_c2 v,
        hessianMatrix_linear_eq_zero] at hQi
      simp only [zero_mulVec, Pi.zero_apply, zero_mul, zero_add, sub_zero] at hQi; linarith
  have hsum : (∇ (f : EuclideanSpace ℝ (Fin n) → ℝ) a).ofLp k *
      (v.ofLp ⬝ᵥ (Optimization.hessianMatrix (p t) a *ᵥ v.ofLp)) = 0 := calc
    _ = ∑ i : Fin n, v.ofLp i * ((∇ (f : EuclideanSpace ℝ (Fin n) → ℝ) a).ofLp k *
          (Optimization.hessianMatrix (p t) a *ᵥ v.ofLp) i) := by
        simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i : Fin n, v.ofLp i * ((∇ (f : EuclideanSpace ℝ (Fin n) → ℝ) a).ofLp i *
          (Optimization.hessianMatrix (p t) a *ᵥ v.ofLp) k) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hall i]
    _ = ⟪∇ (f : EuclideanSpace ℝ (Fin n) → ℝ) a, v⟫_ℝ *
          (Optimization.hessianMatrix (p t) a *ᵥ v.ofLp) k := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 0 := by rw [hvf, zero_mul]
  exact ((isStrictlyQuasiConcaveAt_iff (p t) a).mp hsqc v hv_ne (by rwa [real_inner_comm])).ne
    ((mul_eq_zero.mp hsum).resolve_left hfk)

/-! ### 2. Smooth Matrix Inversion and Local $C^1$ ODE Existence -/

private lemma contDiffOn_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ∞} {n : ℕ} {A : E → Matrix (Fin n) (Fin n) ℝ} {s : Set E}
    (hA : ∀ r c, ContDiffOn ℝ m (fun z ↦ A z r c) s) : ContDiffOn ℝ m (fun z ↦ (A z).det) s := by
  have heq : (fun z ↦ (A z).det) = fun z ↦
      ∑ σ ∈ Finset.univ, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i ∈ Finset.univ, A z (σ i) i :=
    funext fun z ↦ by
      rw [Matrix.det_apply]
      exact Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
  rw [heq]; exact ContDiffOn.sum fun σ _ ↦
    contDiffOn_const.mul (contDiffOn_prod fun i _ ↦ hA (σ i) i)
private lemma contDiffOn_matrix_inv_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ∞} {n : ℕ} {A : E → Matrix (Fin n) (Fin n) ℝ} {s : Set E}
    (hA : ∀ r c, ContDiffOn ℝ m (fun z ↦ A z r c) s)
    (hdet : ∀ z ∈ s, (A z).det ≠ 0) (i j : Fin n) : ContDiffOn ℝ m (fun z ↦ (A z)⁻¹ i j) s := by
  have hadj : ContDiffOn ℝ m (fun z ↦ (A z).adjugate i j) s := by
    rw [show (fun z ↦ (A z).adjugate i j) = fun z ↦ ((A z).updateRow j (Pi.single i 1)).det from
      funext fun z ↦ Matrix.adjugate_apply _ i j]
    refine contDiffOn_matrix_det fun r c ↦ ?_
    by_cases hrj : r = j
    · subst hrj; simp only [Matrix.updateRow_self]; exact contDiffOn_const
    · simp only [Matrix.updateRow_ne hrj]; exact hA r c
  rw [show (fun z ↦ (A z)⁻¹ i j) = fun z ↦ ((A z).det)⁻¹ * (A z).adjugate i j from
    funext fun z ↦ by rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]]
  exact ((contDiffOn_matrix_det hA).inv hdet).mul hadj
private lemma contDiffOn_uncurry_parallelQ {n : ℕ} (k i : Fin n)
    {f p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ 3 (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hp : ContDiffOn ℝ 3 (Function.uncurry p) (Icc (0 : ℝ) 1 ×ˢ univ)) :
    ContDiffOn ℝ 2 (Function.uncurry fun t x ↦ parallelQ k i (f t) (p t) x)
      (Icc (0 : ℝ) 1 ×ˢ univ) :=
  (((contDiffOn_uncurry_gradient_coord (m := 2) hf k).mul
    (contDiffOn_uncurry_gradient_coord (m := 2) hp i)).sub
    ((contDiffOn_uncurry_gradient_coord (m := 2) hf i).mul
      (contDiffOn_uncurry_gradient_coord (m := 2) hp k))).congr
    fun ⟨t, x⟩ _ ↦ by simp [parallelQ_apply]
private lemma contDiffOn_uncurry_homotopyMatrix {n : ℕ} (k : Fin n)
    {f p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ 3 (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hp : ContDiffOn ℝ 3 (Function.uncurry p) (Icc (0 : ℝ) 1 ×ˢ univ)) (r c : Fin n) :
    ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ homotopyMatrix k f p x t r c)
      (Icc (0 : ℝ) 1 ×ˢ univ) := by
  by_cases hr0 : r.val = 0
  · exact ((contDiffOn_uncurry_gradient_coord (m := 2) hp c).of_le (by norm_num)).congr
      fun ⟨t, x⟩ _ ↦ by
        simp only [Function.uncurry_apply_pair, homotopyMatrix_apply, hr0, dite_true]
  · by_cases hrk : r.val ≤ k.val
    · exact (contDiffOn_uncurry_gradient_coord (m := 1)
        (contDiffOn_uncurry_parallelQ k ⟨r.val - 1, by omega⟩ hf hp) c).congr fun ⟨t, x⟩ _ ↦ by
        simp only [Function.uncurry_apply_pair, homotopyMatrix_apply, hr0, dite_false,
          hrk, dite_true]
    · exact (contDiffOn_uncurry_gradient_coord (m := 1)
        (contDiffOn_uncurry_parallelQ k r hf hp) c).congr fun ⟨t, x⟩ _ ↦ by
        simp only [Function.uncurry_apply_pair, homotopyMatrix_apply, hr0, dite_false, hrk]
private lemma contDiffOn_uncurry_homotopyRhs {n : ℕ} (k : Fin n)
    {f p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ 3 (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hp : ContDiffOn ℝ 3 (Function.uncurry p) (Icc (0 : ℝ) 1 ×ˢ univ)) (r : Fin n) :
    ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ homotopyRhs k f p x t r)
      (Icc (0 : ℝ) 1 ×ˢ univ) := by
  by_cases hr0 : r.val = 0
  · exact ((contDiffOn_uncurry_derivWithin_time (m := 2) hp).of_le (by norm_num)).congr
      fun ⟨t, x⟩ _ ↦ by simp only [Function.uncurry_apply_pair, homotopyRhs_apply, hr0, dite_true]
  · by_cases hrk : r.val ≤ k.val
    · exact (contDiffOn_uncurry_derivWithin_time (m := 1)
        (contDiffOn_uncurry_parallelQ k ⟨r.val - 1, by omega⟩ hf hp)).congr fun ⟨t, x⟩ _ ↦ by
        simp only [Function.uncurry_apply_pair, homotopyRhs_apply, hr0, dite_false, hrk, dite_true]
    · exact (contDiffOn_uncurry_derivWithin_time (m := 1)
        (contDiffOn_uncurry_parallelQ k r hf hp)).congr fun ⟨t, x⟩ _ ↦ by
        simp only [Function.uncurry_apply_pair, homotopyRhs_apply, hr0, dite_false, hrk]
private lemma exists_picard_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {V : ℝ → E → E} {tMin₀ tMax₀ tStar r δ : ℝ} {U : Set E} {x₀ : E} {L K : ℝ≥0}
    (hr_pos : 0 < r) (hδ_pos : 0 < δ) (hδ_le : δ ≤ r / ((L : ℝ) + 1))
    (hcb_sub : closedBall x₀ r ⊆ U)
    (hV : ContDiffOn ℝ 1 (Function.uncurry V) (Icc tMin₀ tMax₀ ×ˢ U))
    (htStar : tStar ∈ Icc tMin₀ tMax₀)
    (hLip : ∀ t ∈ Icc (max tMin₀ (tStar - δ)) (min tMax₀ (tStar + δ)),
      LipschitzOnWith K (V t) (closedBall x₀ r))
    (hCont : ∀ x ∈ closedBall x₀ r,
      ContinuousOn (fun t ↦ V t x) (Icc (max tMin₀ (tStar - δ)) (min tMax₀ (tStar + δ))))
    (hNorm : ∀ t ∈ Icc (max tMin₀ (tStar - δ)) (min tMax₀ (tStar + δ)),
      ∀ x ∈ closedBall x₀ r, ‖V t x‖ ≤ L) :
    ∃ α : ℝ → E, α tStar = x₀ ∧
      ContDiffOn ℝ 1 α (Icc (max tMin₀ (tStar - δ)) (min tMax₀ (tStar + δ))) ∧
      ∀ t ∈ Icc (max tMin₀ (tStar - δ)) (min tMax₀ (tStar + δ)),
        α t ∈ closedBall x₀ r ∧
        HasDerivWithinAt α (V t (α t)) (Icc (max tMin₀ (tStar - δ)) (min tMax₀ (tStar + δ))) t := by
  let tmin : ℝ := max tMin₀ (tStar - δ); let tmax : ℝ := min tMax₀ (tStar + δ)
  have hJ_eq := Icc_max_min_eq tMin₀ tMax₀ tStar δ
  have htStar_J : tStar ∈ Icc tmin tmax := by rw [hJ_eq]; exact ⟨⟨by linarith, by linarith⟩, htStar⟩
  have hJ_sub : Icc tmin tmax ⊆ Icc tMin₀ tMax₀ := by rw [hJ_eq]; exact inter_subset_right
  let rNN : ℝ≥0 := ⟨r, hr_pos.le⟩
  have hPL : IsPicardLindelof V ⟨tStar, htStar_J⟩ x₀ rNN 0 L K :=
    { lipschitzOnWith := hLip, continuousOn := hCont, norm_le := hNorm
      mul_max_le := picard_mul_max_le htStar_J hδ_le hr_pos }
  obtain ⟨α₀, hα₀⟩ := ODE.FunSpace.exists_isFixedPt_next hPL (mem_closedBall_self le_rfl)
  let α : ℝ → E := α₀.compProj
  have hα_deriv : ∀ t ∈ Icc tmin tmax, HasDerivWithinAt α (V t (α t)) (Icc tmin tmax) t :=
    fun t ht ↦ (ODE.hasDerivWithinAt_picard_Icc htStar_J hPL.continuousOn_uncurry
      α₀.continuous_compProj.continuousOn (fun _ _ ↦ α₀.compProj_mem_closedBall hPL.mul_max_le)
      x₀ ht).congr_of_mem (fun t' ht' ↦ by
        change α₀.compProj t' = _; nth_rw 1 [← hα₀]
        rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]) ht
  refine ⟨α, ?_, ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt
      (hV.mono (Set.prod_mono hJ_sub Subset.rfl)) hα_deriv
      (fun _ _ ↦ hcb_sub (α₀.compProj_mem_closedBall hPL.mul_max_le)),
    fun t ht ↦ ⟨α₀.compProj_mem_closedBall hPL.mul_max_le, hα_deriv t ht⟩⟩
  change α₀.compProj (⟨tStar, htStar_J⟩ : Icc tmin tmax) = x₀
  rw [ODE.FunSpace.compProj_val, ← hα₀, ODE.FunSpace.next_apply₀]
private lemma exists_local_contDiffOn_ode_solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E]
    {V : ℝ → E → E} {tMin₀ tMax₀ : ℝ} {U : Set E} (hU : IsOpen U)
    (hV : ContDiffOn ℝ 1 (Function.uncurry V) (Icc tMin₀ tMax₀ ×ˢ U))
    {tStar : ℝ} (htStar : tStar ∈ Icc tMin₀ tMax₀) {x₀ : E} (hx₀ : x₀ ∈ U)
    {rMax δMax : ℝ} (hrMax : 0 < rMax) (hδMax : 0 < δMax) (ht_lt₀ : tMin₀ < tMax₀) :
    ∃ (r δ : ℝ) (K : ℝ≥0) (α : ℝ → E),
      0 < r ∧ r ≤ rMax ∧ closedBall x₀ r ⊆ U ∧ 0 < δ ∧ δ ≤ δMax ∧
      (∀ t ∈ Icc tMin₀ tMax₀, LipschitzOnWith K (V t) (closedBall x₀ r)) ∧ α tStar = x₀ ∧
      ContDiffOn ℝ 1 α (Icc (tStar - δ) (tStar + δ) ∩ Icc tMin₀ tMax₀) ∧
      ∀ t ∈ Icc (tStar - δ) (tStar + δ) ∩ Icc tMin₀ tMax₀,
        α t ∈ closedBall x₀ r ∧
        HasDerivWithinAt α (V t (α t)) (Icc (tStar - δ) (tStar + δ) ∩ Icc tMin₀ tMax₀) t := by
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let r : ℝ := min rMax (r₀ / 2); have hr_pos : 0 < r := lt_min hrMax (half_pos hr₀_pos)
  have hcb_sub : closedBall x₀ r ⊆ U :=
    (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hr₀_pos))).trans hr₀_ball
  let S := Icc tMin₀ tMax₀ ×ˢ U; let Q := Icc tMin₀ tMax₀ ×ˢ closedBall x₀ r
  have hQ_comp : IsCompact Q := isCompact_Icc.prod (isCompact_closedBall x₀ r)
  have hQ_sub : Q ⊆ S := Set.prod_mono Subset.rfl hcb_sub
  have hV_cont : ContinuousOn (Function.uncurry V) Q := hV.continuousOn.mono hQ_sub
  obtain ⟨L₀, hL₀⟩ := hQ_comp.exists_bound_of_continuousOn hV_cont
  let L : ℝ≥0 := ⟨max L₀ 0, le_max_right _ _⟩
  obtain ⟨K₀, hK₀⟩ := hQ_comp.exists_bound_of_continuousOn ((hV.continuousOn_fderivWithin
    (UniqueDiffOn.prod (uniqueDiffOn_Icc ht_lt₀) hU.uniqueDiffOn) le_rfl).mono hQ_sub)
  let K : ℝ≥0 := ⟨max K₀ 0, le_max_right _ _⟩
  have hLip : ∀ t ∈ Icc tMin₀ tMax₀, LipschitzOnWith K (V t) (closedBall x₀ r) := fun t ht ↦ by
    have hdiff_x : ∀ x ∈ closedBall x₀ r, HasFDerivAt (V t)
        ((fderivWithin ℝ (Function.uncurry V) S (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
      fun x hx ↦ ((((hV (t, x) ⟨ht, hcb_sub hx⟩).differentiableWithinAt
        one_ne_zero).hasFDerivWithinAt).comp x
        ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)).hasFDerivWithinAt
          (fun _ hy ↦ ⟨ht, hy⟩)).hasFDerivAt (hU.mem_nhds (hcb_sub hx))
    refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx ↦ (hdiff_x x hx).differentiableAt) (fun x hx ↦ ?_) (convex_closedBall x₀ r)
    rw [← NNReal.coe_le_coe, coe_nnNorm, (hdiff_x x hx).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg fun v ↦
      (ContinuousLinearMap.le_opNorm (fderivWithin ℝ (Function.uncurry V) S (t, x)) (0, v)).trans ?_
    rw [show ‖((0 : ℝ), v)‖ = ‖v‖ by simp [Prod.norm_def]]
    exact mul_le_mul_of_nonneg_right
      ((hK₀ (t, x) ⟨ht, hx⟩).trans (le_max_left _ _)) (norm_nonneg v)
  let δ : ℝ := min δMax (r / ((L : ℝ) + 1))
  have hδ_pos : 0 < δ := lt_min hδMax (div_pos hr_pos (by positivity))
  have hJ_eq := Icc_max_min_eq tMin₀ tMax₀ tStar δ
  have hJ_sub : Icc (max tMin₀ (tStar - δ)) (min tMax₀ (tStar + δ)) ⊆ Icc tMin₀ tMax₀ := by
    rw [hJ_eq]; exact inter_subset_right
  obtain ⟨α, hα_init, hα_c1, hα_sol⟩ := exists_picard_Icc hr_pos hδ_pos (min_le_right _ _) hcb_sub
    hV htStar (fun t ht ↦ hLip t (hJ_sub ht))
    (fun x hx ↦ hV_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun t ht ↦ ⟨hJ_sub ht, hx⟩)
    (fun t ht x hx ↦ (hL₀ (t, x) ⟨hJ_sub ht, hx⟩).trans (le_max_left _ _))
  rw [hJ_eq] at hα_c1 hα_sol
  exact ⟨r, δ, K, α, hr_pos, min_le_left _ _, hcb_sub, hδ_pos, min_le_left _ _, hLip,
    hα_init, hα_c1, hα_sol⟩

/-! ### 3. Radial Persistence and Hausdorff Dilation for Regular Homotopies -/

private lemma gauge_pos_of_isCompact_nhds_zero {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_comp : IsCompact K) (hK_nhds : K ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)))
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) : 0 < gauge K z := by
  obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall 0
  have hR'_pos : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  exact (div_pos (norm_pos_iff.mpr hz) hR'_pos).trans_le (le_gauge_of_subset_closedBall
    (absorbent_nhds_zero hK_nhds) hR'_pos.le
    (hR.trans (closedBall_subset_closedBall (le_max_left R 1))))
private lemma const_along_ray_ode {J : Set ℝ} (hJ_conv : Convex ℝ J) {φ : ℝ → ℝ}
    (hderiv : ∀ t ∈ J, HasDerivWithinAt φ 0 J t) {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    φ t = φ t₀ := by
  have hzero : ∀ a b : ℝ, a < b → Icc a b ⊆ J → φ b = φ a := fun a b hlt hIcc ↦ by
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun _ ↦ 0) hlt
      (fun s hs ↦ (hderiv s (hIcc hs)).continuousWithinAt.mono hIcc) fun s hs ↦
      ((hderiv s (hIcc (Ioo_subset_Icc_self hs))).mono hIcc).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne')]
  have huIcc := hJ_conv.ordConnected.uIcc_subset ht₀ ht
  rcases lt_trichotomy t₀ t with hlt | rfl | hgt
  · exact hzero t₀ t hlt (by rwa [uIcc_of_le hlt.le] at huIcc)
  · rfl
  · exact (hzero t t₀ hgt (by rwa [uIcc_of_ge hgt.le] at huIcc)).symm
private lemma radial_dilation_of_frontier_rays {n : ℕ} (hn_pos : 0 < n)
    {KStar Kt : Set (EuclideanSpace ℝ (Fin n))}
    (hKS_comp : IsCompact KStar) (hKS_conv : Convex ℝ KStar)
    (h0_intKS : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior KStar)
    (hKt_closed : IsClosed Kt) (hKt_conv : Convex ℝ Kt)
    {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1)
    (hray : ∀ w, gauge KStar w = 1 → ∃ σ ∈ Icc (1 - η) (1 + η), σ • w ∈ frontier Kt) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior Kt ∧ (1 - η) • KStar ⊆ Kt ∧ Kt ⊆ (1 + η) • KStar := by
  have hKS_nhds : KStar ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)) := mem_interior_iff_mem_nhds.mp h0_intKS
  have h1mη_pos : 0 < 1 - η := by linarith [hη.2]
  have h0_Kt : (0 : EuclideanSpace ℝ (Fin n)) ∈ Kt := by
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn_pos⟩ (1 : ℝ)
    have hg₁ := gauge_pos_of_isCompact_nhds_zero hKS_comp hKS_nhds (single_zero_ne_zero hn_pos)
    have hg₂ := gauge_pos_of_isCompact_nhds_zero hKS_comp hKS_nhds
      (neg_ne_zero.mpr (single_zero_ne_zero hn_pos))
    obtain ⟨σ₁, hσ₁, hmem₁⟩ := hray ((gauge KStar e₀)⁻¹ • e₀) (by
      rw [gauge_smul_of_nonneg (inv_nonneg.mpr hg₁.le), smul_eq_mul, inv_mul_cancel₀ hg₁.ne'])
    obtain ⟨σ₂, hσ₂, hmem₂⟩ := hray ((gauge KStar (-e₀))⁻¹ • (-e₀)) (by
      rw [gauge_smul_of_nonneg (inv_nonneg.mpr hg₂.le), smul_eq_mul, inv_mul_cancel₀ hg₂.ne'])
    let a₁ := σ₁ * (gauge KStar e₀)⁻¹; let a₂ := σ₂ * (gauge KStar (-e₀))⁻¹
    have ha₁_pos : 0 < a₁ := mul_pos (lt_of_lt_of_le h1mη_pos hσ₁.1) (inv_pos.mpr hg₁)
    have ha₂_pos : 0 < a₂ := mul_pos (lt_of_lt_of_le h1mη_pos hσ₂.1) (inv_pos.mpr hg₂)
    have hsum_pos : 0 < a₁ + a₂ := add_pos ha₁_pos ha₂_pos
    have hcomb := hKt_conv
      (by rw [← smul_smul]; exact hKt_closed.closure_subset hmem₁.1 : a₁ • e₀ ∈ Kt)
      (by rw [show -(a₂ • e₀) = σ₂ • (gauge KStar (-e₀))⁻¹ • (-e₀) by rw [smul_smul, smul_neg]]
          exact hKt_closed.closure_subset hmem₂.1 : -(a₂ • e₀) ∈ Kt)
      (div_nonneg ha₂_pos.le hsum_pos.le) (div_nonneg ha₁_pos.le hsum_pos.le)
      (by field_simp [hsum_pos.ne']; ring)
    rw [show (a₂ / (a₁ + a₂)) • (a₁ • e₀) + (a₁ / (a₁ + a₂)) • (-(a₂ • e₀)) = 0 by
      rw [smul_neg, smul_smul, smul_smul,
        show a₂ / (a₁ + a₂) * a₁ = a₁ / (a₁ + a₂) * a₂ by ring, add_neg_cancel]] at hcomb
    exact hcomb
  have hsub_in : (1 - η) • KStar ⊆ Kt := by
    rintro _ ⟨z, hz, rfl⟩; by_cases hz0 : z = 0
    · simp [hz0, h0_Kt]
    · have hg_pos := gauge_pos_of_isCompact_nhds_zero hKS_comp hKS_nhds hz0
      have hg_le : gauge KStar z ≤ 1 := gauge_le_one_of_mem hz
      obtain ⟨σ, hσ, hmem⟩ := hray ((gauge KStar z)⁻¹ • z) (by
        rw [gauge_smul_of_nonneg (inv_nonneg.mpr hg_pos.le), smul_eq_mul,
          inv_mul_cancel₀ hg_pos.ne'])
      have hσ_pos : 0 < σ := lt_of_lt_of_le h1mη_pos hσ.1
      let θ : ℝ := (1 - η) * gauge KStar z / σ
      have hcomb := hKt_conv h0_Kt (hKt_closed.closure_subset hmem.1)
        (sub_nonneg.mpr ((div_le_one hσ_pos).mpr (by nlinarith [hσ.1])))
        (div_nonneg (mul_nonneg h1mη_pos.le hg_pos.le) hσ_pos.le) (sub_add_cancel 1 θ)
      rw [show (1 - θ) • (0 : EuclideanSpace ℝ (Fin n)) + θ • (σ • (gauge KStar z)⁻¹ • z) =
        (1 - η) • z by
        simp only [smul_zero, zero_add, smul_smul, θ]; congr 1; field_simp [hσ_pos.ne', hg_pos.ne']
        ] at hcomb
      exact hcomb
  have h0_intKt : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior Kt := by
    obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.mem_nhds_iff.mp hKS_nhds
    refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr
      ⟨(1 - η) * ρ, mul_pos h1mη_pos hρ_pos, fun y hy ↦ hsub_in
        ⟨(1 - η)⁻¹ • y, hρ_ball ?_, smul_inv_smul₀ h1mη_pos.ne' y⟩⟩)
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h1mη_pos]
    rw [mem_ball_zero_iff] at hy; exact (inv_mul_lt_iff₀ h1mη_pos).mpr hy
  refine ⟨h0_intKt, hsub_in, fun y hy ↦ ?_⟩
  by_cases hy0 : y = 0
  · subst hy0; exact ⟨0, interior_subset h0_intKS, smul_zero (1 + η)⟩
  · by_contra hnot; have h1pη_pos : 0 < 1 + η := by linarith [hη.1]
    have hgt1 : 1 < gauge KStar ((1 + η)⁻¹ • y) := lt_of_not_ge (mt
      (gauge_le_one_iff_mem_closure hKS_conv hKS_nhds).mp (by
        rw [hKS_comp.isClosed.closure_eq]
        exact fun hmem ↦ hnot ⟨(1 + η)⁻¹ • y, hmem, smul_inv_smul₀ h1pη_pos.ne' y⟩))
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr h1pη_pos.le), smul_eq_mul, mul_comm,
      lt_mul_inv_iff₀ h1pη_pos, one_mul] at hgt1
    let g := gauge KStar y; have hg_pos : 0 < g := h1pη_pos.trans hgt1
    obtain ⟨σ, hσ, hmem_f⟩ := hray (g⁻¹ • y) (by
      rw [gauge_smul_of_nonneg (inv_nonneg.mpr hg_pos.le), smul_eq_mul, inv_mul_cancel₀ hg_pos.ne'])
    have hint := hKt_conv.add_smul_mem_interior hy
      (show y + (0 - y) ∈ interior Kt by simp [h0_intKt])
      ⟨sub_pos.mpr ((div_lt_one hg_pos).mpr (hσ.2.trans_lt hgt1)),
        sub_le_self 1 (div_nonneg (lt_of_lt_of_le h1mη_pos hσ.1).le hg_pos.le)⟩
    rw [show y + (1 - σ / g) • ((0 : EuclideanSpace ℝ (Fin n)) - y) = σ • (g⁻¹ • y) by
      rw [zero_sub, smul_neg, smul_smul, sub_smul, one_smul, div_eq_mul_inv]; abel] at hint
    exact hmem_f.2 hint

private noncomputable def rayNum {n : ℕ} (p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ := -derivWithin (fun s ↦ p s x) (Icc 0 1) t
private noncomputable def rayDen {n : ℕ} (p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (cStar : EuclideanSpace ℝ (Fin n)) (t : ℝ) (w : EuclideanSpace ℝ (Fin n)) (σ : ℝ) : ℝ :=
  ∑ j : Fin n, (∇ (p t) (cStar + σ • w)).ofLp j * w.ofLp j
private lemma rayDen_eq_inner {n : ℕ} (p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (cStar : EuclideanSpace ℝ (Fin n)) (t : ℝ) (w : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    rayDen p cStar t w σ = ⟪∇ (p t) (cStar + σ • w), w⟫_ℝ := by
  rw [rayDen, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
private lemma convex_preimage_addLeft {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [ContinuousAdd E] [Module ℝ E]
    (c : E) {S : Set E} (hS : Convex ℝ S) : Convex ℝ ((Homeomorph.addLeft c) ⁻¹' S) :=
  fun u hu v hv a b ha hb hab ↦ by
    change c + (a • u + b • v) ∈ S
    rw [show c + (a • u + b • v) = a • (c + u) + b • (c + v) from calc
      c + (a • u + b • v) = (a + b) • c + (a • u + b • v) := by rw [hab, one_smul]
      _ = a • (c + u) + b • (c + v) := by rw [add_smul, smul_add, smul_add]; abel]
    exact hS hu hv ha hb hab

/-- Along any $C^2$ regular homotopy `(C, p)` of compact convex bodies, every interior point
`cStar ∈ interior (C tStar)` persists in `interior (C t)` for nearby times `t`, and the shifted
sets `(Homeomorph.addLeft cStar) ⁻¹' C t` satisfy two-sided radial `(1 ± η)` dilation inclusions. -/
theorem regular_homotopy_radial_dilation {n : ℕ}
    {C : ℝ → Set (EuclideanSpace ℝ (Fin n))} {p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, IsCompact (C t) ∧ Convex ℝ (C t) ∧ (interior (C t)).Nonempty)
    (hreg : IsRegularHomotopy C p)
    (hp_c2 : ContDiffOn ℝ 2 (Function.uncurry p) (Icc (0 : ℝ) 1 ×ˢ univ))
    {tStar : ℝ} (htStar : tStar ∈ Icc (0 : ℝ) 1)
    {cStar : EuclideanSpace ℝ (Fin n)} (hcStar : cStar ∈ interior (C tStar))
    {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) :
    ∃ δ > 0, ∀ t ∈ Icc (tStar - δ) (tStar + δ) ∩ Icc 0 1,
      cStar ∈ interior (C t) ∧
      (1 - η) • ((Homeomorph.addLeft cStar) ⁻¹' C tStar) ⊆
        (Homeomorph.addLeft cStar) ⁻¹' C t ∧
      (Homeomorph.addLeft cStar) ⁻¹' C t ⊆
        (1 + η) • ((Homeomorph.addLeft cStar) ⁻¹' C tStar) := by
  by_cases hn0 : n = 0
  · subst hn0; refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
    obtain ⟨c_t, hc_t⟩ := (hC t ht.2).2.2
    have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) := inferInstance
    refine ⟨(hsub.elim cStar c_t).symm ▸ hc_t, fun u _ ↦ ?_, fun u _ ↦ ?_⟩
    · change cStar + u ∈ C t; rw [hsub.elim (cStar + u) c_t]; exact interior_subset hc_t
    · refine ⟨0, ?_, hsub.elim _ _⟩
      change cStar + 0 ∈ C tStar; rw [add_zero]; exact interior_subset hcStar
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    have hhom := (isSmoothDescriptionHomotopy_iff C p).mp ((isRegularHomotopy_iff C p).mp hreg).1
    have hreg_prop := ((isRegularHomotopy_iff C p).mp hreg).2
    obtain ⟨hCtS_comp, hCtS_conv, _⟩ := hC tStar htStar
    let KS := (Homeomorph.addLeft cStar) ⁻¹' C tStar
    let FS := (Homeomorph.addLeft cStar) ⁻¹' frontier (C tStar)
    have hKS_comp : IsCompact KS :=
      (Homeomorph.addLeft cStar).isClosedEmbedding.isCompact_preimage hCtS_comp
    have hKS_conv : Convex ℝ KS := convex_preimage_addLeft cStar hCtS_conv
    have h0_intKS : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior KS := by
      rw [← (Homeomorph.addLeft cStar).preimage_interior]; simpa using hcStar
    have hKS_nhds := mem_interior_iff_mem_nhds.mp h0_intKS
    have hFS_comp : IsCompact FS := (Homeomorph.addLeft cStar).isClosedEmbedding.isCompact_preimage
      (hCtS_comp.of_isClosed_subset isClosed_frontier
        (frontier_subset_closure.trans hCtS_comp.isClosed.closure_eq.subset))
    have hg_iff_F : ∀ w, gauge KS w = 1 ↔ w ∈ FS := fun w ↦ by
      rw [show FS = frontier KS from (Homeomorph.addLeft cStar).preimage_frontier (C tStar)]
      exact gauge_eq_one_iff_mem_frontier hKS_conv hKS_nhds
    have hFS_nonempty : FS.Nonempty := by
      let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn_pos⟩ (1 : ℝ)
      have hg_pos := gauge_pos_of_isCompact_nhds_zero hKS_comp hKS_nhds (single_zero_ne_zero hn_pos)
      refine ⟨(gauge KS e₀)⁻¹ • e₀, (hg_iff_F _).mp ?_⟩
      rw [gauge_smul_of_nonneg (inv_nonneg.mpr hg_pos.le), smul_eq_mul, inv_mul_cancel₀ hg_pos.ne']
    have hS_ud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) :=
      UniqueDiffOn.prod (uniqueDiffOn_Icc zero_lt_one) uniqueDiffOn_univ
    have hN_c1 : ContDiffOn ℝ 1 (Function.uncurry (rayNum p)) (Icc (0 : ℝ) 1 ×ˢ univ) :=
      (contDiffOn_uncurry_derivWithin_time (m := 1) hp_c2).neg
    have hG_c1 : ∀ j : Fin n,
        ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ (∇ (p t) x).ofLp j) (Icc (0 : ℝ) 1 ×ˢ univ) :=
      fun j ↦ contDiffOn_uncurry_gradient_coord (m := 1) hp_c2 j
    have harg_cont : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦
        (z.1, cStar + z.2.2 • z.2.1)) :=
      continuous_fst.prodMk (continuous_const.add
        ((continuous_snd.comp continuous_snd).smul (continuous_fst.comp continuous_snd)))
    have hD_cont_all : ContinuousOn
        (fun z : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ rayDen p cStar z.1 z.2.1 z.2.2)
        (Icc (0 : ℝ) 1 ×ˢ univ ×ˢ univ) :=
      (continuousOn_finsetSum Finset.univ fun j _ ↦
        ((hG_c1 j).continuousOn.comp harg_cont.continuousOn
          fun z hz ↦ ⟨(mem_prod.mp hz).1, mem_univ _⟩).mul
          ((coordCLM j).continuous.comp (continuous_fst.comp continuous_snd)).continuousOn).congr
        fun z _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [coordCLM_apply]
    have hD_pos_tStar : ∀ w ∈ FS, 0 < |rayDen p cStar tStar w 1| := fun w hw ↦ by
      have hne := inner_gradient_sub_interior_ne_zero hCtS_conv (hhom.2 tStar htStar) hw hcStar
      change ⟪∇ (p tStar) (cStar + w), cStar + w - cStar⟫_ℝ ≠ 0 at hne
      rw [add_sub_cancel_left] at hne; rw [rayDen_eq_inner, one_smul]; exact abs_pos.mpr hne
    have hD_w_cont : ContinuousOn (fun w ↦ |rayDen p cStar tStar w 1|) FS :=
      continuous_abs.comp_continuousOn ((continuousOn_finsetSum Finset.univ fun j _ ↦
        (((hG_c1 j).continuousOn.comp
            (continuous_const.prodMk
              ((continuous_const (y := cStar)).add
                ((continuous_const (y := (1 : ℝ))).smul continuous_id))).continuousOn
          fun w _ ↦ ⟨htStar, mem_univ _⟩).mono (subset_univ _)).mul
          (coordCLM j).continuous.continuousOn).congr fun w _ ↦
            Finset.sum_congr rfl fun j _ ↦ by simp [coordCLM_apply])
    obtain ⟨w_min, hw_min, hmin_w⟩ := hFS_comp.exists_isMinOn hFS_nonempty hD_w_cont
    let m₁ : ℝ := |rayDen p cStar tStar w_min 1| / 2
    have hm₁_pos : 0 < m₁ := half_pos (hD_pos_tStar w_min hw_min)
    let Ω₀ := Icc (0 : ℝ) 1 ×ˢ FS ×ˢ closedBall (1 : ℝ) (η / 2)
    have hΩ_comp : IsCompact Ω₀ :=
      isCompact_Icc.prod (hFS_comp.prod (isCompact_closedBall 1 (η / 2)))
    have hD_Ω : ContinuousOn
        (fun z : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ |rayDen p cStar z.1 z.2.1 z.2.2|) Ω₀ :=
      (continuous_abs.comp_continuousOn hD_cont_all).mono
        (Set.prod_mono Subset.rfl (Set.prod_mono (subset_univ _) (subset_univ _)))
    obtain ⟨δ₀, hδ₀_pos, huc⟩ := Metric.uniformContinuousOn_iff.mp
      (hΩ_comp.uniformContinuousOn_of_continuous hD_Ω) m₁ hm₁_pos
    let δ₁ : ℝ := δ₀ / 2; let r₁ : ℝ := min (η / 2) (δ₀ / 2)
    have hδ₁_pos : 0 < δ₁ := half_pos hδ₀_pos
    have hr₁_pos : 0 < r₁ := lt_min (half_pos hη.1) (half_pos hδ₀_pos)
    have hD_lb : ∀ t ∈ Icc (tStar - δ₁) (tStar + δ₁) ∩ Icc 0 1,
        ∀ w ∈ FS, ∀ σ ∈ closedBall (1 : ℝ) r₁, m₁ ≤ |rayDen p cStar t w σ| := by
      intro t ht w hw σ hσ
      have hdist : dist (t, w, σ) (tStar, w, (1 : ℝ)) < δ₀ := by
        simp only [Prod.dist_eq, Real.dist_eq, dist_self, max_lt_iff]
        refine ⟨?_, hδ₀_pos, (by simpa [Real.dist_eq] using hσ : |σ - 1| ≤ r₁).trans_lt
          ((min_le_right _ _).trans_lt (half_lt_self hδ₀_pos))⟩
        rw [abs_sub_lt_iff]; have hδ1_lt : δ₁ < δ₀ := half_lt_self hδ₀_pos
        exact ⟨by linarith [ht.1.2], by linarith [ht.1.1]⟩
      have hdiff_lt := huc (t, w, σ) ⟨ht.2, hw, closedBall_subset_closedBall (min_le_left _ _) hσ⟩
        (tStar, w, 1) ⟨htStar, hw, mem_closedBall_self (half_pos hη.1).le⟩ hdist
      rw [Real.dist_eq, abs_lt] at hdiff_lt
      have hw_ge : 2 * m₁ ≤ |rayDen p cStar tStar w 1| := by
        have := isMinOn_iff.mp hmin_w w hw; dsimp [m₁]; linarith
      linarith [hdiff_lt.1]
    let r : ℝ := r₁ / 2; have hr_pos : 0 < r := half_pos hr₁_pos
    let J₁ : Set ℝ := Icc (max 0 (tStar - δ₁)) (min 1 (tStar + δ₁))
    have hJ₁_eq : J₁ = Icc (tStar - δ₁) (tStar + δ₁) ∩ Icc 0 1 := Icc_max_min_eq 0 1 tStar δ₁
    let Ω₁ := J₁ ×ˢ FS ×ˢ closedBall (1 : ℝ) r
    have hΩ₁_comp : IsCompact Ω₁ := isCompact_Icc.prod (hFS_comp.prod (isCompact_closedBall 1 r))
    have hmap₁ : MapsTo (fun z : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦
        (z.1, cStar + z.2.2 • z.2.1)) Ω₁ (Icc (0 : ℝ) 1 ×ˢ univ) :=
      fun z hz ↦ ⟨(hJ₁_eq ▸ hz.1).2, mem_univ _⟩
    have hV_num_cont : ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦
        rayNum p z.1 (cStar + z.2.2 • z.2.1)) Ω₁ :=
      hN_c1.continuousOn.comp harg_cont.continuousOn hmap₁
    have hD_Ω₁ : ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦
        rayDen p cStar z.1 z.2.1 z.2.2) Ω₁ :=
      hD_cont_all.mono fun z hz ↦ ⟨(hJ₁_eq ▸ hz.1).2, mem_univ _, mem_univ _⟩
    have hV_den_ne : ∀ z ∈ Ω₁, rayDen p cStar z.1 z.2.1 z.2.2 ≠ 0 := fun z hz h0 ↦ by
      have hge := hD_lb z.1 (hJ₁_eq ▸ hz.1) z.2.1 hz.2.1 z.2.2
        (closedBall_subset_closedBall (half_lt_self hr₁_pos).le hz.2.2)
      rw [h0, abs_zero] at hge; linarith
    obtain ⟨L₀, hL₀⟩ := hΩ₁_comp.exists_bound_of_continuousOn (hV_num_cont.div hD_Ω₁ hV_den_ne)
    let L : ℝ≥0 := ⟨max L₀ 0, le_max_right _ _⟩
    have hdir_cont : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ ((0 : ℝ), z.2.1)) :=
      continuous_const.prodMk (continuous_fst.comp continuous_snd)
    have hdN_cont : ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦
        fderivWithin ℝ (Function.uncurry (rayNum p)) (Icc 0 1 ×ˢ univ)
          (z.1, cStar + z.2.2 • z.2.1) (0, z.2.1)) Ω₁ :=
      isBoundedBilinearMap_apply.continuous.comp_continuousOn
        (((hN_c1.continuousOn_fderivWithin hS_ud le_rfl).comp harg_cont.continuousOn hmap₁).prodMk
          hdir_cont.continuousOn)
    have hdD_cont : ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦
        ∑ j : Fin n,
          fderivWithin ℝ (Function.uncurry fun t x ↦ (∇ (p t) x).ofLp j) (Icc 0 1 ×ˢ univ)
            (z.1, cStar + z.2.2 • z.2.1) (0, z.2.1) * z.2.1.ofLp j) Ω₁ :=
      (continuousOn_finsetSum Finset.univ fun j _ ↦
        (isBoundedBilinearMap_apply.continuous.comp_continuousOn
          ((((hG_c1 j).continuousOn_fderivWithin hS_ud le_rfl).comp
            harg_cont.continuousOn hmap₁).prodMk hdir_cont.continuousOn)).mul
          ((coordCLM j).continuous.comp (continuous_fst.comp continuous_snd)).continuousOn).congr
        fun z _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [coordCLM_apply]
    obtain ⟨K₀, hK₀⟩ := hΩ₁_comp.exists_bound_of_continuousOn
      (((hdN_cont.mul hD_Ω₁).sub (hV_num_cont.mul hdD_cont)).div
        (hD_Ω₁.pow 2) (fun z hz ↦ pow_ne_zero 2 (hV_den_ne z hz)))
    let K : ℝ≥0 := ⟨max K₀ 0, le_max_right _ _⟩
    let δ : ℝ := min δ₁ (r / ((L : ℝ) + 1))
    have hδ_pos : 0 < δ := lt_min hδ₁_pos (div_pos hr_pos (by positivity))
    let tmin : ℝ := max 0 (tStar - δ); let tmax : ℝ := min 1 (tStar + δ)
    have hJ_eq : Icc tmin tmax = Icc (tStar - δ) (tStar + δ) ∩ Icc 0 1 := Icc_max_min_eq 0 1 tStar δ
    have htStar_J : tStar ∈ Icc tmin tmax := by
      rw [hJ_eq]; exact ⟨⟨by linarith, by linarith⟩, htStar⟩
    have hJ_sub_J₁ : Icc tmin tmax ⊆ J₁ := fun s hs ↦ by
      rw [hJ_eq] at hs; rw [hJ₁_eq]
      exact ⟨⟨by linarith [hs.1.1, min_le_left δ₁ (r / ((L : ℝ) + 1))],
        by linarith [hs.1.2, min_le_left δ₁ (r / ((L : ℝ) + 1))]⟩, hs.2⟩
    refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
    have ht_J : t ∈ Icc tmin tmax := hJ_eq.symm ▸ ht
    obtain ⟨hCt_comp, hCt_conv, _⟩ := hC t ht.2
    have h0_eq : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior ((Homeomorph.addLeft cStar) ⁻¹' C t) ↔
        cStar ∈ interior (C t) := by rw [← (Homeomorph.addLeft cStar).preimage_interior]; simp
    rw [← h0_eq]
    refine radial_dilation_of_frontier_rays hn_pos hKS_comp hKS_conv h0_intKS
      (hCt_comp.isClosed.preimage (Homeomorph.addLeft cStar).continuous)
      (convex_preimage_addLeft cStar hCt_conv) hη fun w hgw ↦ ?_
    have hw : w ∈ FS := (hg_iff_F w).mp hgw
    let Vw : ℝ → ℝ → ℝ := fun s σ ↦ rayNum p s (cStar + σ • w) / rayDen p cStar s w σ
    have hVw_deriv : ∀ s ∈ J₁, ∀ σ ∈ ball (1 : ℝ) r₁, HasDerivAt (Vw s)
        ((fderivWithin ℝ (Function.uncurry (rayNum p)) (Icc 0 1 ×ˢ univ)
            (s, cStar + σ • w) (0, w) * rayDen p cStar s w σ -
          rayNum p s (cStar + σ • w) * ∑ j : Fin n,
            fderivWithin ℝ (Function.uncurry fun τ x ↦ (∇ (p τ) x).ofLp j)
              (Icc 0 1 ×ˢ univ) (s, cStar + σ • w) (0, w) * w.ofLp j) /
          (rayDen p cStar s w σ) ^ 2) σ := fun s hs σ hσ ↦ by
      have hs01 : s ∈ Icc (0 : ℝ) 1 := (hJ₁_eq ▸ hs).2
      have h_ray : HasDerivWithinAt (fun σ' : ℝ ↦ (s, cStar + σ' • w)) (0, w) univ σ :=
        (hasDerivAt_iff_hasFDerivAt.mpr (((hasFDerivAt_const s σ).prodMk
          (((hasDerivAt_id' σ).smul_const w).const_add cStar).hasFDerivAt).congr_fderiv
            (ContinuousLinearMap.ext fun u ↦ by simp))).hasDerivWithinAt
      have hmt_u : MapsTo (fun σ' : ℝ ↦ (s, cStar + σ' • w)) univ (Icc 0 1 ×ˢ univ) :=
        fun _ _ ↦ ⟨hs01, mem_univ _⟩
      have hdN : HasDerivAt (fun σ' : ℝ ↦ rayNum p s (cStar + σ' • w))
          (fderivWithin ℝ (Function.uncurry (rayNum p)) (Icc 0 1 ×ˢ univ)
            (s, cStar + σ • w) (0, w)) σ := by
        have hfN := ((hN_c1 (s, cStar + σ • w) ⟨hs01, mem_univ _⟩).differentiableWithinAt
          one_ne_zero).hasFDerivWithinAt
        exact (hasDerivWithinAt_univ.mp (hfN.comp_hasDerivWithinAt σ h_ray hmt_u)
          ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      have hdD : HasDerivAt (fun σ' : ℝ ↦ rayDen p cStar s w σ')
          (∑ j : Fin n, fderivWithin ℝ (Function.uncurry fun τ x ↦ (∇ (p τ) x).ofLp j)
            (Icc 0 1 ×ˢ univ) (s, cStar + σ • w) (0, w) * w.ofLp j) σ := by
        have hsum := HasDerivAt.sum (u := Finset.univ)
          (A := fun (j : Fin n) (σ' : ℝ) ↦ (∇ (p s) (cStar + σ' • w)).ofLp j * w.ofLp j)
          fun j _ ↦ by
            have hfG := ((hG_c1 j (s, cStar + σ • w) ⟨hs01, mem_univ _⟩).differentiableWithinAt
              one_ne_zero).hasFDerivWithinAt
            exact (hasDerivWithinAt_univ.mp
              (hfG.comp_hasDerivWithinAt σ h_ray hmt_u)).mul_const (w.ofLp j)
        exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun σ' ↦ by simp [rayDen])
      refine hdN.div hdD fun h0 ↦ ?_
      have hge := hD_lb s (hJ₁_eq ▸ hs) w hw σ (ball_subset_closedBall hσ)
      rw [h0, abs_zero] at hge; linarith
    have hLip_w : ∀ s ∈ Icc tmin tmax, LipschitzOnWith K (Vw s) (closedBall 1 r) := fun s hs ↦ by
      have hs1 := hJ_sub_J₁ hs
      refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le (fun σ hσ ↦ (hVw_deriv s hs1 σ
        (closedBall_subset_ball (half_lt_self hr₁_pos) hσ)).differentiableAt)
        (fun σ hσ ↦ ?_) (convex_closedBall 1 r)
      rw [← NNReal.coe_le_coe, coe_nnNorm,
        (hVw_deriv s hs1 σ (closedBall_subset_ball (half_lt_self hr₁_pos) hσ)).hasFDerivAt.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg fun u ↦ ?_
      rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, norm_mul, mul_comm ‖u‖]
      exact mul_le_mul_of_nonneg_right
        ((hK₀ (s, w, σ) ⟨hs1, hw, hσ⟩).trans (le_max_left _ _)) (norm_nonneg u)
    have hVw_c1 : ContDiffOn ℝ 1 (Function.uncurry Vw) (Icc tmin tmax ×ˢ ball (1 : ℝ) r₁) := by
      have hsub_u : MapsTo (fun tx : ℝ × ℝ ↦ (tx.1, cStar + tx.2 • w))
          (Icc tmin tmax ×ˢ ball (1 : ℝ) r₁) (Icc 0 1 ×ˢ univ) :=
        fun _ htx ↦ ⟨(hJ₁_eq ▸ hJ_sub_J₁ htx.1).2, mem_univ _⟩
      have hmap_c1 : ContDiff ℝ 1 (fun tx : ℝ × ℝ ↦ (tx.1, cStar + tx.2 • w)) :=
        contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.smul contDiff_const))
      have hden_c1 : ContDiffOn ℝ 1 (fun tx : ℝ × ℝ ↦ rayDen p cStar tx.1 w tx.2)
          (Icc tmin tmax ×ˢ ball (1 : ℝ) r₁) :=
        ContDiffOn.sum fun j _ ↦ ((hG_c1 j).comp hmap_c1.contDiffOn hsub_u).mul contDiffOn_const
      refine (hN_c1.comp hmap_c1.contDiffOn hsub_u).div hden_c1 fun tx htx h0 ↦ ?_
      have hge := hD_lb tx.1 (hJ₁_eq ▸ hJ_sub_J₁ htx.1) w hw tx.2 (ball_subset_closedBall htx.2)
      rw [h0, abs_zero] at hge; linarith
    have hpic := exists_picard_Icc (L := L) (K := K) hr_pos hδ_pos (min_le_right _ _)
      (closedBall_subset_ball (half_lt_self hr₁_pos)) hVw_c1 htStar_J
    rw [max_eq_left (le_max_right 0 (tStar - δ)), min_eq_left (min_le_right 1 (tStar + δ))] at hpic
    obtain ⟨σf, hσ_init, hσ_c1, hσ_sol⟩ := hpic hLip_w
      (fun σ hσ ↦ ((hV_num_cont.div hD_Ω₁ hV_den_ne).comp
        (continuous_id.prodMk (continuous_const (y := (w, σ)))).continuousOn
        fun s hs ↦ ⟨hJ_sub_J₁ hs, hw, hσ⟩).congr fun _ _ ↦ rfl)
      (fun s hs σ hσ ↦ show ‖Vw s σ‖ ≤ max L₀ 0 by
        simpa only [Pi.div_apply] using
          (hL₀ (s, w, σ) ⟨hJ_sub_J₁ hs, hw, hσ⟩).trans (le_max_left _ _))
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ cStar + σf s • w
    have hγ_c1 : ContDiffOn ℝ 1 γ (Icc tmin tmax) :=
      contDiffOn_const.add (hσ_c1.smul contDiffOn_const)
    have hp_zero : ∀ s ∈ Icc tmin tmax, p s (γ s) = 0 := by
      have hderiv0 : ∀ s ∈ Icc tmin tmax,
          HasDerivWithinAt (fun τ ↦ p τ (γ τ)) 0 (Icc tmin tmax) s := fun s hs ↦ by
        have hchain := hasDerivWithinAt_along_curve (hp_c2.of_le (by norm_num))
          (by rw [hJ_eq]; exact inter_subset_right) hγ_c1 hs
        have hγ_d : HasDerivWithinAt γ (Vw s (σf s) • w) (Icc tmin tmax) s := by
          simpa [γ] using (((hσ_sol s hs).2).smul_const w).const_add cStar
        by_cases hlt_mm : tmin < tmax
        · rw [hγ_d.derivWithin (uniqueDiffOn_Icc hlt_mm s hs), inner_smul_right] at hchain
          have hD_ne : rayDen p cStar s w (σf s) ≠ 0 := fun h0 ↦ by
            have hge := hD_lb s (hJ₁_eq ▸ hJ_sub_J₁ hs) w hw (σf s)
              (closedBall_subset_closedBall (half_lt_self hr₁_pos).le (hσ_sol s hs).1)
            rw [h0, abs_zero] at hge; linarith
          have hcancel : Vw s (σf s) * ⟪∇ (p s) (γ s), w⟫_ℝ +
              derivWithin (fun τ ↦ p τ (γ s)) (Icc 0 1) s = 0 := by
            rw [← rayDen_eq_inner]
            change (rayNum p s (γ s) / rayDen p cStar s w (σf s)) *
              rayDen p cStar s w (σf s) + derivWithin (fun τ ↦ p τ (γ s)) (Icc 0 1) s = 0
            rw [div_mul_cancel₀ _ hD_ne, rayNum, neg_add_cancel]
          rwa [hcancel] at hchain
        · have heq_mm : tmin = tmax := le_antisymm (htStar_J.1.trans htStar_J.2) (not_lt.mp hlt_mm)
          refine hasDerivWithinAt_iff_tendsto_slope.mpr ?_
          rw [heq_mm, Icc_self] at hs ⊢
          rw [mem_singleton_iff.mp hs, Set.sdiff_self, nhdsWithin_empty]; simp
      intro s hs; rw [const_along_ray_ode (convex_Icc tmin tmax) hderiv0 htStar_J hs]
      exact (hhom.2 tStar htStar).apply_eq_zero
        (by simpa [γ, hσ_init] using (show cStar + w ∈ frontier (C tStar) from hw))
    have hγ_front : ∀ s ∈ Icc tmin tmax, γ s ∈ frontier (C s) := by
      rw [hJ_eq] at hγ_c1 hp_zero ⊢
      exact hreg_prop tStar htStar δ hδ_pos γ hγ_c1
        (by simpa [γ, hσ_init] using (show cStar + w ∈ frontier (C tStar) from hw)) hp_zero
    refine ⟨σf t, ?_, ?_⟩
    · have hdist : |σf t - 1| ≤ r := by simpa [Real.dist_eq] using (hσ_sol t ht_J).1
      have hr_le : r ≤ η := by have : r₁ ≤ η / 2 := min_le_left _ _; dsimp [r]; linarith [hη.1]
      exact ⟨by linarith [(abs_le.mp hdist).1], by linarith [(abs_le.mp hdist).2]⟩
    · have hmem := hγ_front t ht_J; rwa [← (Homeomorph.addLeft cStar).preimage_frontier]

/-- For any $C^2$ regular homotopy `(C, p)` of compact convex bodies, the union `⋃ t ∈ [0, 1], C t`
is uniformly bounded in `EuclideanSpace ℝ (Fin n)`. -/
theorem isBounded_iUnion_of_isRegularHomotopy {n : ℕ}
    {C : ℝ → Set (EuclideanSpace ℝ (Fin n))} {p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, IsCompact (C t) ∧ Convex ℝ (C t) ∧ (interior (C t)).Nonempty)
    (hreg : IsRegularHomotopy C p)
    (hp_c2 : ContDiffOn ℝ 2 (Function.uncurry p) (Icc (0 : ℝ) 1 ×ˢ univ)) :
    Bornology.IsBounded (⋃ t ∈ Icc (0 : ℝ) 1, C t) := by
  have hlocal : ∀ tStar ∈ Icc (0 : ℝ) 1, ∃ δ > 0,
      Bornology.IsBounded (⋃ t ∈ Ioo (tStar - δ) (tStar + δ) ∩ Icc 0 1, C t) := by
    intro tStar htStar; obtain ⟨cStar, hcStar⟩ := (hC tStar htStar).2.2
    obtain ⟨δ, hδ, hdil⟩ := regular_homotopy_radial_dilation hC hreg hp_c2 htStar hcStar
      (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num)
    obtain ⟨R, hR⟩ := (hC tStar htStar).1.isBounded.subset_closedBall cStar
    refine ⟨δ, hδ, (isBounded_closedBall (x := cStar) (r := (3 / 2 : ℝ) * max R 0)).subset ?_⟩
    intro x hx; simp only [mem_iUnion, mem_inter_iff] at hx
    obtain ⟨t, ⟨ht_oo, ht01⟩, hxt⟩ := hx
    obtain ⟨z, hz, hzx⟩ := (hdil t ⟨Ioo_subset_Icc_self ht_oo, ht01⟩).2.2
      (show x - cStar ∈ (Homeomorph.addLeft cStar) ⁻¹' C t by
        change cStar + (x - cStar) ∈ C t; simp [hxt])
    have hnz : ‖z‖ ≤ max R 0 :=
      (by simpa [dist_eq_norm] using hR hz : ‖z‖ ≤ R).trans (le_max_left R 0)
    rw [mem_closedBall, dist_eq_norm, ← hzx, norm_smul, Real.norm_eq_abs,
      show |(1 + (1 / 2 : ℝ))| = 3 / 2 by norm_num]
    exact mul_le_mul_of_nonneg_left hnz (by norm_num)
  choose δ hδ_pos hδ_bdd using fun t : Icc (0 : ℝ) 1 ↦ hlocal t.1 t.2
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover
    (fun i : Icc (0 : ℝ) 1 ↦ Ioo (i.1 - δ i) (i.1 + δ i)) (fun _ ↦ isOpen_Ioo)
    (fun t ht ↦ mem_iUnion.mpr ⟨⟨t, ht⟩, by simp [hδ_pos ⟨t, ht⟩]⟩)
  refine ((Bornology.isBounded_biUnion_finset F).mpr fun i _ ↦ hδ_bdd i).subset fun x hx ↦ ?_
  simp only [mem_iUnion] at hx; obtain ⟨t, ht01, hxt⟩ := hx
  obtain ⟨i, hiF, hti⟩ := mem_iUnion₂.mp (hF ht01)
  simp only [mem_iUnion, mem_inter_iff]; exact ⟨i, hiF, t, ⟨hti, ht01⟩, hxt⟩

private lemma tendsto_one_div_add_two : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun m ↦ by
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring

private lemma one_div_add_two_mem_Ioo (m : ℕ) : (1 / ((m : ℝ) + 2)) ∈ Ioo (0 : ℝ) 1 :=
  ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

private lemma tendsto_of_isCompact_unique_clusterPt {α X : Type*} [TopologicalSpace X]
    {F : Filter α} {K : Set X} (hK : IsCompact K) {a : α → X}
    (hmap : Filter.map a F ≤ 𝓟 K) {a₁ : X}
    (hcl_uniq : ∀ b, MapClusterPt b F a → b = a₁) : Tendsto a F (𝓝 a₁) := by
  rw [Filter.tendsto_def]; intro U hU_nhds; by_contra hU_not
  obtain ⟨V, hVU, hV_open, ha₁V⟩ := _root_.mem_nhds_iff.mp hU_nhds
  have hV_not : a ⁻¹' V ∉ F := fun h ↦ hU_not (Filter.mem_of_superset h fun _ ht ↦ hVU ht)
  let G : Filter α := F ⊓ 𝓟 (a ⁻¹' Vᶜ)
  have hG_ne : G.NeBot := Filter.inf_principal_neBot_iff.mpr fun s hs ↦ by
    by_contra hdisj; exact hV_not (Filter.mem_of_superset hs fun t hts ↦ by
      by_contra htV; exact hdisj ⟨t, hts, htV⟩)
  have hmapG : Filter.map a G ≤ 𝓟 (K ∩ Vᶜ) := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    exact Filter.inter_mem
      (Filter.mem_inf_of_left (Filter.mem_map.mp (Filter.le_principal_iff.mp hmap)))
      (Filter.mem_inf_of_right (Filter.mem_principal_self _))
  obtain ⟨b, ⟨_, hb_nV⟩, hb_cl⟩ := (hK.inter_right hV_open.isClosed_compl).exists_mapClusterPt hmapG
  exact hb_nV ((hcl_uniq b (hb_cl.mono (Filter.map_mono inf_le_left))) ▸ ha₁V)

/-- For any $C^2$ regular homotopy `(C, p)` and jointly continuous objective `f`, any trajectory
`a` selecting maximizers `IsMaxOn (f t) (C t) (a t)` on `[0, 1)` is bounded, admits a cluster point
along `𝓝[<] 1`, every such cluster point maximizes `f 1` on `C 1`, and `a` converges as `t → 1⁻`
whenever `C 1` has a unique maximizer of `f 1`. -/
theorem clusterPt_isMaxOn_one_of_regular_homotopy {n : ℕ}
    {C : ℝ → Set (EuclideanSpace ℝ (Fin n))} {f p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, IsCompact (C t) ∧ Convex ℝ (C t) ∧ (interior (C t)).Nonempty)
    (hreg : IsRegularHomotopy C p)
    (hp_c2 : ContDiffOn ℝ 2 (Function.uncurry p) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hf_cont : ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ univ))
    {a : ℝ → EuclideanSpace ℝ (Fin n)}
    (ha : ∀ t ∈ Ico (0 : ℝ) 1, a t ∈ C t ∧ IsMaxOn (f t) (C t) (a t)) :
    Bornology.IsBounded (a '' Ico (0 : ℝ) 1) ∧
      (∃ a₁ ∈ C 1, MapClusterPt a₁ (𝓝[<] (1 : ℝ)) a) ∧
      (∀ a₁, MapClusterPt a₁ (𝓝[<] (1 : ℝ)) a → a₁ ∈ C 1 ∧ IsMaxOn (f 1) (C 1) a₁) ∧
      (∀ a₁ ∈ C 1, IsMaxOn (f 1) (C 1) a₁ →
        (∀ y ∈ C 1, IsMaxOn (f 1) (C 1) y → y = a₁) → Tendsto a (𝓝[<] (1 : ℝ)) (𝓝 a₁)) := by
  have hbdd : Bornology.IsBounded (a '' Ico (0 : ℝ) 1) :=
    (isBounded_iUnion_of_isRegularHomotopy hC hreg hp_c2).subset
      (by rintro _ ⟨t, ht, rfl⟩; exact Set.mem_iUnion₂.mpr ⟨t, Ico_subset_Icc_self ht, (ha t ht).1⟩)
  have hK_comp : IsCompact (closure (a '' Ico (0 : ℝ) 1)) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hbdd.closure⟩
  have hneBot : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot (1 : ℝ)
  have hmap_le : Filter.map a (𝓝[<] (1 : ℝ)) ≤ 𝓟 (closure (a '' Ico (0 : ℝ) 1)) := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    exact Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun t ht ↦
      subset_closure ⟨t, Ioo_subset_Ico_self ht, rfl⟩
  have hcl_opt : ∀ a₁, MapClusterPt a₁ (𝓝[<] (1 : ℝ)) a → a₁ ∈ C 1 ∧ IsMaxOn (f 1) (C 1) a₁ := by
    intro a₁ hcl; have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
    obtain ⟨cStar, hcStar⟩ := (hC 1 h1_mem).2.2
    have hKS1_comp : IsCompact ((Homeomorph.addLeft cStar) ⁻¹' C 1) :=
      (Homeomorph.addLeft cStar).isClosedEmbedding.isCompact_preimage (hC 1 h1_mem).1
    have ha₁_C1 : a₁ ∈ C 1 := by
      have hmem_dil : ∀ m : ℕ,
          a₁ - cStar ∈ (1 + (1 / ((m : ℝ) + 2))) • ((Homeomorph.addLeft cStar) ⁻¹' C 1) := by
        intro m; let η : ℝ := 1 / ((m : ℝ) + 2)
        obtain ⟨δ, _, hdil⟩ := regular_homotopy_radial_dilation hC hreg hp_c2 h1_mem hcStar
          (one_div_add_two_mem_Ioo m)
        have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ),
            a t - cStar ∈ (1 + η) • ((Homeomorph.addLeft cStar) ⁻¹' C 1) := by
          filter_upwards [Ioo_mem_nhdsLT (by linarith : 1 - δ < 1),
            Ioo_mem_nhdsLT zero_lt_one] with t ht1 ht2
          exact (hdil t ⟨⟨ht1.1.le, by linarith [ht1.2]⟩, ⟨ht2.1.le, ht2.2.le⟩⟩).2.2
            (show a t - cStar ∈ (Homeomorph.addLeft cStar) ⁻¹' C t by
              change cStar + (a t - cStar) ∈ C t; simp [(ha t ⟨ht2.1.le, ht2.2⟩).1])
        by_contra hnot
        obtain ⟨t, ht1, ht2⟩ := (hev.and_frequently
          ((mapClusterPt_iff_frequently.mp hcl)
            ((fun x ↦ x - cStar) ⁻¹' ((1 + η) • ((Homeomorph.addLeft cStar) ⁻¹' C 1))ᶜ)
            (((hKS1_comp.smul (1 + η)).isClosed.isOpen_compl.preimage
              (continuous_id.sub continuous_const)).mem_nhds hnot))).exists
        exact ht2 ht1
      have htend : Tendsto (fun m : ℕ ↦ (1 + (1 / ((m : ℝ) + 2)))⁻¹ • (a₁ - cStar))
          atTop (𝓝 (((1 : ℝ) + 0)⁻¹ • (a₁ - cStar))) :=
        ((tendsto_const_nhds.add tendsto_one_div_add_two).inv₀ (by norm_num)).smul_const _
      rw [add_zero, inv_one, one_smul] at htend
      have hmem_KS1 : a₁ - cStar ∈ (Homeomorph.addLeft cStar) ⁻¹' C 1 :=
        hKS1_comp.isClosed.mem_of_tendsto htend (Filter.Eventually.of_forall fun m ↦ by
          obtain ⟨z, hz, hzeq⟩ := hmem_dil m
          rwa [← hzeq, inv_smul_smul₀ (by positivity : (0 : ℝ) < 1 + 1 / ((m : ℝ) + 2)).ne'])
      change cStar + (a₁ - cStar) ∈ C 1 at hmem_KS1; simpa using hmem_KS1
    refine ⟨ha₁_C1, isMaxOn_iff.mpr fun y hy ↦ ?_⟩
    have hy_le : ∀ m : ℕ, f 1 (cStar + (1 - (1 / ((m : ℝ) + 2))) • (y - cStar)) ≤ f 1 a₁ := by
      intro m; let η : ℝ := 1 / ((m : ℝ) + 2)
      obtain ⟨δ, _, hdil⟩ := regular_homotopy_radial_dilation hC hreg hp_c2 h1_mem hcStar
        (one_div_add_two_mem_Ioo m)
      let ym : EuclideanSpace ℝ (Fin n) := cStar + (1 - η) • (y - cStar)
      have hev_ym : ∀ᶠ t in 𝓝[<] (1 : ℝ), ym ∈ C t := by
        filter_upwards [Ioo_mem_nhdsLT (by linarith : 1 - δ < 1),
          Ioo_mem_nhdsLT zero_lt_one] with t ht1 ht2
        exact (hdil t ⟨⟨ht1.1.le, by linarith [ht1.2]⟩, ⟨ht2.1.le, ht2.2.le⟩⟩).2.1
          ⟨y - cStar, show y - cStar ∈ (Homeomorph.addLeft cStar) ⁻¹' C 1 by
            change cStar + (y - cStar) ∈ C 1; simp [hy], rfl⟩
      by_contra hlt; push Not at hlt
      let g : ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
        fun tx ↦ Function.uncurry f tx - Function.uncurry f (tx.1, ym)
      have hg_within : ContinuousWithinAt g (Icc (0 : ℝ) 1 ×ˢ univ) (1, a₁) :=
        (hf_cont (1, a₁) ⟨h1_mem, mem_univ _⟩).sub ((hf_cont.comp
          (continuous_fst.prodMk continuous_const).continuousOn
            fun (tx : ℝ × EuclideanSpace ℝ (Fin n)) (htx : tx ∈ Icc (0 : ℝ) 1 ×ˢ univ) ↦
              ⟨htx.1, mem_univ _⟩) (1, a₁) ⟨h1_mem, mem_univ _⟩)
      obtain ⟨W, hW_open, hW_mem, hW_sub⟩ :=
        mem_nhdsWithin.mp (hg_within (Iio_mem_nhds (sub_neg.mpr hlt)))
      obtain ⟨U, hU1, V, hVa₁, hUV⟩ := mem_nhds_prod_iff.mp (hW_open.mem_nhds hW_mem)
      have hU_ev : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ U := nhdsWithin_le_nhds hU1
      have hfreq_V : ∃ᶠ t in 𝓝[<] (1 : ℝ), a t ∈ V := (mapClusterPt_iff_frequently.mp hcl) V hVa₁
      obtain ⟨t, ⟨htU, htym, ht01⟩, hatV⟩ :=
        ((hU_ev.and (hev_ym.and (Ioo_mem_nhdsLT zero_lt_one))).and_frequently hfreq_V).exists
      have ht_lt : g (t, a t) < 0 := hW_sub ⟨hUV (mk_mem_prod htU hatV),
        ⟨Ioo_subset_Icc_self ht01, mem_univ _⟩⟩
      have hmax_t : f t ym ≤ f t (a t) := (ha t (Ioo_subset_Ico_self ht01)).2 htym
      dsimp only [g, Function.uncurry] at ht_lt; linarith
    have htend_ym : Tendsto (fun m : ℕ ↦ cStar + (1 - (1 / ((m : ℝ) + 2))) • (y - cStar))
        atTop (𝓝 (cStar + (1 - (0 : ℝ)) • (y - cStar))) :=
      tendsto_const_nhds.add ((tendsto_const_nhds.sub tendsto_one_div_add_two).smul_const _)
    rw [sub_zero, one_smul, add_sub_cancel] at htend_ym
    have hf1_cont : Continuous (f 1) := continuousOn_univ.mp (hf_cont.comp
      (continuous_const.prodMk continuous_id).continuousOn fun x _ ↦ ⟨h1_mem, mem_univ x⟩)
    exact le_of_tendsto (hf1_cont.continuousAt.tendsto.comp htend_ym)
      (Filter.Eventually.of_forall hy_le)
  refine ⟨hbdd, ?_, hcl_opt, fun a₁ _ _ huniq ↦ tendsto_of_isCompact_unique_clusterPt hK_comp
    hmap_le fun b hb ↦ huniq b (hcl_opt b hb).1 (hcl_opt b hb).2⟩
  obtain ⟨a₁, _, hcl⟩ := hK_comp.exists_mapClusterPt hmap_le; exact ⟨a₁, (hcl_opt a₁ hcl).1, hcl⟩

/-! ### 4. General Concave-Objective Homotopy Solver and Linear Theorem 5 -/

private lemma hasDerivAt_line_comp {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_c1 : ContDiff ℝ 1 g) (x y : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun θ : ℝ ↦ g (x + θ • (y - x))) ⟪∇ g x, y - x⟫_ℝ 0 := by
  have hline : HasDerivAt (fun θ : ℝ ↦ x + θ • (y - x)) (y - x) (0 : ℝ) := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (y - x)).const_add x
  have hfg : HasFDerivAt g (fderiv ℝ g (x + (0 : ℝ) • (y - x))) (x + (0 : ℝ) • (y - x)) :=
    (hg_c1.differentiable one_ne_zero _).hasFDerivAt
  simpa [Function.comp_def, inner_gradient_eq_fderiv'] using hfg.comp_hasDerivAt (0 : ℝ) hline

private lemma add_smul_sub_eq_line {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x y : E) (θ : ℝ) : x + θ • (y - x) = (1 - θ) • x + θ • y := by simp [smul_sub, sub_smul]; abel

/-- First-order gradient upper bound for a $C^1$ concave function on a convex set. -/
theorem concaveOn_le_inner_gradient {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_c1 : ContDiff ℝ 1 g) (hg_conc : ConcaveOn ℝ C g)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) (hy : y ∈ C) :
    g y - g x ≤ ⟪∇ g x, y - x⟫_ℝ := by
  have htend : Tendsto (fun θ : ℝ ↦ (g (x + θ • (y - x)) - g x) / θ) (𝓝[>] (0 : ℝ))
      (𝓝 ⟪∇ g x, y - x⟫_ℝ) :=
    ((hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_line_comp hg_c1 x y)).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ (h : _ ∈ Ioi (0 : ℝ)) ↦ h.ne')).congr
      fun θ ↦ by simp [div_eq_inv_mul]
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with θ hθ
  have hineq := hg_conc.2 hx hy (sub_nonneg.mpr hθ.2.le) hθ.1.le (sub_add_cancel 1 θ)
  rw [← add_smul_sub_eq_line x y θ] at hineq; simp only [smul_eq_mul] at hineq
  exact (le_div_iff₀ hθ.1).mpr (by linarith)

/-- First-order optimality, boundary membership, and nonzero normal-multiplier condition for a
maximizer of a $C^1$ objective with nonvanishing gradient at `x` over a smooth compact convex
body. -/
theorem isMaxOn_concave_props {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {g q : EuclideanSpace ℝ (Fin n) → ℝ}
    (hC_comp : IsCompact C) (hC_conv : Convex ℝ C) (hC_int : (interior C).Nonempty)
    (hq : IsSmoothDescription C q) (hg_c1 : ContDiff ℝ 1 g)
    {x : EuclideanSpace ℝ (Fin n)} (hg_grad : ∇ g x ≠ 0) (hx : x ∈ C) (hx_max : IsMaxOn g C x) :
    (∀ y ∈ C, ⟪∇ g x, y - x⟫_ℝ ≤ 0) ∧
      x ∈ frontier C ∧ ∃ lam : ℝ, lam ≠ 0 ∧ ∇ g x = lam • ∇ q x := by
  obtain ⟨cStar, hcStar⟩ := hC_int
  have hfirst : ∀ y ∈ C, ⟪∇ g x, y - x⟫_ℝ ≤ 0 := fun y hy ↦ by
    by_contra hpos; push Not at hpos
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
      ((hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_line_comp hg_c1 x y)).eventually
        (Ioi_mem_nhds hpos)))
    let θ : ℝ := min (1 / 2 : ℝ) (δ / 2)
    have hθ_pos : 0 < θ := lt_min (by norm_num) (half_pos hδ_pos)
    have hslope := hδ_lt (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)) hθ_pos.ne'
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul, inv_mul_eq_div] at hslope
    have hle : g (x + θ • (y - x)) ≤ g x := hx_max (by
      rw [add_smul_sub_eq_line]
      exact hC_conv hx hy (sub_nonneg.mpr ((min_le_left _ _).trans (by norm_num)))
        hθ_pos.le (sub_add_cancel 1 θ))
    linarith [(div_pos_iff_of_pos_right hθ_pos).mp hslope]
  have hx_front : x ∈ frontier C := ⟨subset_closure hx, fun hint ↦ by
    obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp isOpen_interior x hint
    refine hg_grad ?_; ext j
    have hball : ∀ s : ℝ, |s| ≤ ε / 2 → x + s • EuclideanSpace.single j (1 : ℝ) ∈ C := fun s hs ↦
      interior_subset (hε_ball (by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg s) (norm_single_one_le j)).trans_lt
          (hs.trans_lt (half_lt_self hε_pos))))
    have h1 := hfirst _ (hball (ε / 2) (by rw [abs_of_pos (half_pos hε_pos)]))
    have h2 := hfirst _ (hball (-(ε / 2)) (by rw [abs_neg, abs_of_pos (half_pos hε_pos)]))
    rw [add_sub_cancel_left, inner_smul_right, EuclideanSpace.inner_single_right,
      RCLike.conj_to_real, one_mul] at h1 h2
    have hpos_e : 0 < ε / 2 := half_pos hε_pos; change (∇ g x).ofLp j = 0; nlinarith⟩
  let lam : ℝ := ⟪∇ g x, x - cStar⟫_ℝ / ⟪∇ q x, x - cStar⟫_ℝ
  have hlam : ∇ g x = lam • ∇ q x :=
    eq_smul_gradient_of_supporting_normal hC_conv hC_comp.isClosed hq hx_front hcStar hfirst
  exact ⟨hfirst, hx_front, lam, fun h0 ↦ hg_grad (by rw [hlam, h0, zero_smul]), hlam⟩

private lemma matrix_mulVec_neg_inv_add_eq_zero {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hdet : A.det ≠ 0) (b : Fin n → ℝ) :
    A *ᵥ ((-A⁻¹) *ᵥ b) + b = 0 := by
  rw [Matrix.neg_mulVec, Matrix.mulVec_neg, mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec, neg_add_cancel]

private lemma prod_ball_nhdsWithin_Icc_univ {E : Type*} [PseudoMetricSpace E]
    {g : ℝ × E → ℝ} {tStar : ℝ} {xStar : E}
    (hg_cont : ContinuousWithinAt g (Icc (0 : ℝ) 1 ×ˢ univ) (tStar, xStar))
    {V : Set ℝ} (hV : V ∈ 𝓝 (g (tStar, xStar))) :
    ∃ δ r, 0 < δ ∧ 0 < r ∧
      ∀ t ∈ ball tStar δ ∩ Icc (0 : ℝ) 1, ∀ x ∈ ball xStar r, g (t, x) ∈ V := by
  obtain ⟨W, hW_open, hW_mem, hW_sub⟩ := mem_nhdsWithin.mp (hg_cont hV)
  obtain ⟨U₁, hU₁, U₂, hU₂, hU_prod⟩ := mem_nhds_prod_iff.mp (hW_open.mem_nhds hW_mem)
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp hU₁
  obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.mp hU₂
  exact ⟨δ, r, hδ, hr, fun t ht x hx ↦
    hW_sub ⟨hU_prod (mk_mem_prod (hδ_ball ht.1) (hr_ball hx)), ⟨ht.2, mem_univ _⟩⟩⟩

private structure LocalHomotopyChart {n : ℕ} (k : Fin n)
    (f p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (V : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (a : ℝ → EuclideanSpace ℝ (Fin n)) (J : Set ℝ) (tStar : ℝ) where
  (ε r : ℝ) (L_K : ℝ≥0) (hε_pos : 0 < ε) (hJ_sub : Icc (tStar - ε) (tStar + ε) ∩ Icc 0 1 ⊆ J)
  (hr_pos : 0 < r)
  (hchart : ∀ t ∈ Icc (tStar - ε) (tStar + ε) ∩ Icc 0 1,
    (∀ x ∈ closedBall (a tStar) r, (homotopyMatrix k f p x t).det ≠ 0) ∧
    LipschitzOnWith L_K (V t) (closedBall (a tStar) r))
  (ha_cwa : ContDiffWithinAt ℝ 1 a J tStar)
  (ha_ode : homotopyMatrix k f p (a tStar) tStar *ᵥ (derivWithin a J tStar).ofLp +
    homotopyRhs k f p (a tStar) tStar = 0)

private lemma ode_local_unique_on_open {n : ℕ} {k : Fin n}
    {f p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {V : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hV_def : ∀ t x, V t x = WithLp.toLp 2 (-(homotopyMatrix k f p x t)⁻¹ *ᵥ homotopyRhs k f p x t))
    {J : Set ℝ} {T : ℝ} (hIcc_J : Icc (0 : ℝ) T ⊆ J) {tStar : ℝ} (htStar : tStar ∈ Icc (0 : ℝ) T)
    (f_center : EuclideanSpace ℝ (Fin n))
    {ε r : ℝ} {L_K : ℝ≥0} (hε_pos : 0 < ε) (hr_pos : 0 < r)
    (hchart : ∀ t ∈ Icc (tStar - ε) (tStar + ε) ∩ Icc 0 1,
      (∀ x ∈ closedBall f_center r, (homotopyMatrix k f p x t).det ≠ 0) ∧
      LipschitzOnWith L_K (V t) (closedBall f_center r))
    (hJ_sub : J ⊆ Icc 0 1) {a b : ℝ → EuclideanSpace ℝ (Fin n)}
    (ha_c1 : ContDiffOn ℝ 1 a J) (hb_c1 : ContDiffOn ℝ 1 b J)
    (ha_ode : ∀ t ∈ J, homotopyMatrix k f p (a t) t *ᵥ (derivWithin a J t).ofLp +
      homotopyRhs k f p (a t) t = 0)
    (hb_ode : ∀ t ∈ J, homotopyMatrix k f p (b t) t *ᵥ (derivWithin b J t).ofLp +
      homotopyRhs k f p (b t) t = 0)
    (ha_cont : ContinuousOn a (Icc 0 T)) (hb_cont : ContinuousOn b (Icc 0 T))
    (ha_eq : a tStar = f_center) (hba_eq : b tStar = a tStar) :
    ∀ᶠ t : Icc (0 : ℝ) T in 𝓝 ⟨tStar, htStar⟩, b t = a t := by
  obtain ⟨δa, hδa_pos, hδa_ball⟩ :=
    Metric.continuousOn_iff.mp ha_cont tStar htStar (r / 2) (half_pos hr_pos)
  obtain ⟨δb, hδb_pos, hδb_ball⟩ :=
    Metric.continuousOn_iff.mp hb_cont tStar htStar (r / 2) (half_pos hr_pos)
  let δ' : ℝ := min (ε / 2) (min (δa / 4) (δb / 4))
  have hδ'_pos : 0 < δ' := lt_min (half_pos hε_pos) (lt_min (by positivity) (by positivity))
  have h2δ'_ε : 2 * δ' ≤ ε := by linarith [min_le_left (ε / 2) (min (δa / 4) (δb / 4))]
  have hnear : ∀ {γ : ℝ → EuclideanSpace ℝ (Fin n)} {δγ : ℝ}, 0 < δγ → 2 * δ' ≤ δγ / 2 →
      (∀ t ∈ Icc 0 T, dist t tStar < δγ → dist (γ t) (γ tStar) < r / 2) → γ tStar = f_center →
      ∀ t ∈ Ioo (tStar - 2 * δ') (tStar + 2 * δ') ∩ Icc 0 T, γ t ∈ closedBall f_center r := by
    rintro γ δγ hδγ hle hball heq t ⟨ht_oo, ht_Icc⟩
    have hd : dist t tStar < δγ := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [ht_oo.2, half_lt_self hδγ], by linarith [ht_oo.1, half_lt_self hδγ]⟩
    have h1 := hball t ht_Icc hd; rw [heq] at h1
    exact mem_closedBall.mpr (h1.le.trans (half_lt_self hr_pos).le)
  have ha_near := hnear hδa_pos
    (by linarith [(min_le_right (ε / 2) _).trans (min_le_left (δa / 4) (δb / 4))]) hδa_ball ha_eq
  have hb_near := hnear hδb_pos
    (by linarith [(min_le_right (ε / 2) _).trans (min_le_right (δa / 4) (δb / 4))])
    hδb_ball (hba_eq.trans ha_eq)
  have hsolve : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin n)), ContDiffOn ℝ 1 γ J →
      (∀ t ∈ J, homotopyMatrix k f p (γ t) t *ᵥ (derivWithin γ J t).ofLp +
        homotopyRhs k f p (γ t) t = 0) →
      (∀ t ∈ Ioo (tStar - 2 * δ') (tStar + 2 * δ') ∩ Icc 0 T, γ t ∈ closedBall f_center r) →
      ∀ t ∈ Ioo (tStar - 2 * δ') (tStar + 2 * δ') ∩ Icc 0 T,
        HasDerivWithinAt γ (V t (γ t)) (Icc 0 T) t := fun γ hγ_c1 hγ_ode hγ_ball t ht ↦ by
    have hdet_ne := (hchart t ⟨⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩,
      hJ_sub (hIcc_J ht.2)⟩).1 (γ t) (hγ_ball t ht)
    have hd_eq : derivWithin γ J t = V t (γ t) := by
      ext j
      have hmul := congr_arg (fun w : Fin n → ℝ ↦ ((homotopyMatrix k f p (γ t) t)⁻¹ *ᵥ w) j)
        (hγ_ode t (hIcc_J ht.2))
      simp only [mulVec_add, mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne),
        one_mulVec, mulVec_zero, Pi.add_apply, Pi.zero_apply] at hmul
      rw [hV_def, Matrix.neg_mulVec]; change (derivWithin γ J t).ofLp j =
        -((homotopyMatrix k f p (γ t) t)⁻¹ *ᵥ homotopyRhs k f p (γ t) t) j; linarith
    have hd_J := ((hγ_c1 t (hIcc_J ht.2)).differentiableWithinAt one_ne_zero).hasDerivWithinAt
    rw [hd_eq] at hd_J; exact hd_J.mono hIcc_J
  have hsub_r : Icc tStar (min T (tStar + δ')) ⊆ Ioo (tStar - 2 * δ') (tStar + 2 * δ') ∩ Icc 0 T :=
    fun s hs ↦ ⟨⟨by linarith [hs.1], by linarith [hs.2, min_le_right T (tStar + δ')]⟩,
      ⟨htStar.1.trans hs.1, hs.2.trans (min_le_left _ _)⟩⟩
  have hsol_r : ∀ γ, ContDiffOn ℝ 1 γ J →
      (∀ t ∈ J, homotopyMatrix k f p (γ t) t *ᵥ (derivWithin γ J t).ofLp +
        homotopyRhs k f p (γ t) t = 0) →
      (∀ t ∈ Ioo (tStar - 2 * δ') (tStar + 2 * δ') ∩ Icc 0 T, γ t ∈ closedBall f_center r) →
      ∀ s ∈ Ico tStar (min T (tStar + δ')), HasDerivWithinAt γ (V s (γ s)) (Ici s) s :=
    fun γ h1 h2 h3 s hs ↦
      (hsolve γ h1 h2 h3 s (hsub_r (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (inter_mem_nhdsWithin (Ici s)
          (Iio_mem_nhds (lt_of_lt_of_le hs.2 (min_le_left _ _))))
          fun _ hu ↦ ⟨(hsub_r (Ico_subset_Icc_self hs)).2.1.trans hu.1, hu.2.le⟩)
  have h_right : ∀ t ∈ Icc tStar (min T (tStar + δ')), b t = a t := fun t ht ↦
    ODE_solution_unique_of_mem_Icc_right
      (fun s hs ↦ (hchart s ⟨⟨by linarith [(hsub_r (Ico_subset_Icc_self hs)).1.1],
        by linarith [(hsub_r (Ico_subset_Icc_self hs)).1.2]⟩,
        hJ_sub (hIcc_J (hsub_r (Ico_subset_Icc_self hs)).2)⟩).2)
      (hb_cont.mono fun _ h ↦ (hsub_r h).2) (hsol_r b hb_c1 hb_ode hb_near)
      (fun s hs ↦ hb_near s (hsub_r (Ico_subset_Icc_self hs)))
      (ha_cont.mono fun _ h ↦ (hsub_r h).2) (hsol_r a ha_c1 ha_ode ha_near)
      (fun s hs ↦ ha_near s (hsub_r (Ico_subset_Icc_self hs))) hba_eq ht
  have hsub_l : Icc (max 0 (tStar - δ')) tStar ⊆ Ioo (tStar - 2 * δ') (tStar + 2 * δ') ∩ Icc 0 T :=
    fun s hs ↦ ⟨⟨by linarith [hs.1, le_max_right (0 : ℝ) (tStar - δ')], by linarith [hs.2]⟩,
      ⟨(le_max_left _ _).trans hs.1, hs.2.trans htStar.2⟩⟩
  have hsol_l : ∀ γ, ContDiffOn ℝ 1 γ J →
      (∀ t ∈ J, homotopyMatrix k f p (γ t) t *ᵥ (derivWithin γ J t).ofLp +
        homotopyRhs k f p (γ t) t = 0) →
      (∀ t ∈ Ioo (tStar - 2 * δ') (tStar + 2 * δ') ∩ Icc 0 T, γ t ∈ closedBall f_center r) →
      ∀ s ∈ Ioc (max 0 (tStar - δ')) tStar, HasDerivWithinAt γ (V s (γ s)) (Iic s) s :=
    fun γ h1 h2 h3 s hs ↦
      (hsolve γ h1 h2 h3 s (hsub_l (Ioc_subset_Icc_self hs))).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (inter_mem_nhdsWithin (Iic s)
          (Ioi_mem_nhds (lt_of_le_of_lt (le_max_left _ _) hs.1)))
          fun _ hu ↦ ⟨hu.2.le, hu.1.trans (hsub_l (Ioc_subset_Icc_self hs)).2.2⟩)
  have h_left : ∀ t ∈ Icc (max 0 (tStar - δ')) tStar, b t = a t := fun t ht ↦
    ODE_solution_unique_of_mem_Icc_left
      (fun s hs ↦ (hchart s ⟨⟨by linarith [(hsub_l (Ioc_subset_Icc_self hs)).1.1],
        by linarith [(hsub_l (Ioc_subset_Icc_self hs)).1.2]⟩,
        hJ_sub (hIcc_J (hsub_l (Ioc_subset_Icc_self hs)).2)⟩).2)
      (hb_cont.mono fun _ h ↦ (hsub_l h).2) (hsol_l b hb_c1 hb_ode hb_near)
      (fun s hs ↦ hb_near s (hsub_l (Ioc_subset_Icc_self hs)))
      (ha_cont.mono fun _ h ↦ (hsub_l h).2) (hsol_l a ha_c1 ha_ode ha_near)
      (fun s hs ↦ ha_near s (hsub_l (Ioc_subset_Icc_self hs))) hba_eq ht
  refine Filter.mem_of_superset ((isOpen_Ioo.preimage continuous_subtype_val).mem_nhds
    (show tStar ∈ Ioo (tStar - δ') (tStar + δ') from ⟨by linarith, by linarith⟩)) ?_
  rintro ⟨t, ht_Icc⟩ ht_oo; rcases le_or_gt t tStar with hle | hgt
  · exact h_left t ⟨max_le ht_Icc.1 ht_oo.1.le, hle⟩
  · exact h_right t ⟨hgt.le, le_min ht_Icc.2 ht_oo.2.le⟩

/-- General trajectory existence and uniqueness theorem on any subinterval `J ⊆ Set.Icc 0 1`
containing `0` (in particular `Set.Ico 0 1` or `Set.Icc 0 1`), shared between linear and
concave-objective homotopies. -/
theorem existsUnique_optimal_path_on_interval {n : ℕ} {k : Fin n}
    {C : ℝ → Set (EuclideanSpace ℝ (Fin n))} {f p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {J : Set ℝ} (hJ0 : (0 : ℝ) ∈ J) (hJ_sub : J ⊆ Icc 0 1) (hJ_conv : Convex ℝ J)
    (hJ_nhd : ∀ t ∈ J, ∃ δ > 0, Icc (t - δ) (t + δ) ∩ Icc 0 1 ⊆ J)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, IsCompact (C t) ∧ Convex ℝ (C t) ∧ (interior (C t)).Nonempty)
    (hreg : IsRegularHomotopy C p)
    (hp_c3 : ContDiffOn ℝ 3 (Function.uncurry p) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hf_c3 : ContDiffOn ℝ 3 (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hf_conc : ∀ t ∈ Icc (0 : ℝ) 1, ConcaveOn ℝ (C t) (f t))
    (hfk : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin n), (∇ (f t) x).ofLp k ≠ 0)
    (hinv_stat : ∀ t ∈ J, ∀ x : EuclideanSpace ℝ (Fin n), IsStationaryPoint (f t) (p t) x →
      x ∈ frontier (C t) → x ∈ C t ∧ IsMaxOn (f t) (C t) x → IsUnit (homotopyMatrix k f p x t))
    (huniq_max : ∀ t ∈ J, ∃! x : EuclideanSpace ℝ (Fin n), x ∈ C t ∧ IsMaxOn (f t) (C t) x)
    {a₀ : EuclideanSpace ℝ (Fin n)} (ha₀ : a₀ ∈ C 0 ∧ IsMaxOn (f 0) (C 0) a₀) :
    ∃ a : ℝ → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ 1 a J ∧ a 0 = a₀ ∧
      (∀ t ∈ J, homotopyMatrix k f p (a t) t *ᵥ (derivWithin a J t).ofLp +
        homotopyRhs k f p (a t) t = 0) ∧
      (∀ t ∈ J, a t ∈ C t ∧ IsMaxOn (f t) (C t) (a t)) ∧
      (∀ b : ℝ → EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 b J → b 0 = a₀ →
        (∀ t ∈ J, homotopyMatrix k f p (b t) t *ᵥ (derivWithin b J t).ofLp +
          homotopyRhs k f p (b t) t = 0) → EqOn b a J) := by
  classical
  have hhom := (isSmoothDescriptionHomotopy_iff C p).mp ((isRegularHomotopy_iff C p).mp hreg).1
  have hreg_prop := ((isRegularHomotopy_iff C p).mp hreg).2
  have hp_c2 := hp_c3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hf_c2 := hf_c3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hf_grad_ne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ∇ (f t) x ≠ 0 := fun t ht x h0 ↦
    hfk t ht x (by simp [h0])
  have hf_t_c1 : ∀ t ∈ Icc (0 : ℝ) 1, ContDiff ℝ 1 (f t) := fun t ht ↦ contDiffOn_univ.mp
    ((hf_c3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn fun y _ ↦ ⟨ht, mem_univ y⟩)
  let a : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
    if ht : t ∈ J then Classical.choose (huniq_max t ht).exists else a₀
  have ha_spec : ∀ t ∈ J, a t ∈ C t ∧ IsMaxOn (f t) (C t) (a t) := fun t ht ↦ by
    simp only [a, ht, ↓reduceDIte]; exact Classical.choose_spec (huniq_max t ht).exists
  have ha_uniq : ∀ t ∈ J, ∀ y ∈ C t, IsMaxOn (f t) (C t) y → y = a t := fun t ht y hy hm ↦
    (huniq_max t ht).unique ⟨hy, hm⟩ (ha_spec t ht)
  have ha_zero : a 0 = a₀ := (ha_uniq 0 hJ0 a₀ ha₀.1 ha₀.2).symm
  have hK_c1 := contDiffOn_uncurry_homotopyMatrix k hf_c3 hp_c3
  have hm_c1 := contDiffOn_uncurry_homotopyRhs k hf_c3 hp_c3
  let V : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun t x ↦
    WithLp.toLp 2 (-(homotopyMatrix k f p x t)⁻¹ *ᵥ homotopyRhs k f p x t)
  have hlocal : ∀ tStar ∈ J, Nonempty (LocalHomotopyChart k f p V a J tStar) := by
    intro tStar htStar; have htStar01 : tStar ∈ Icc (0 : ℝ) 1 := hJ_sub htStar
    obtain ⟨δJ, hδJ_pos, hδJ_sub⟩ := hJ_nhd tStar htStar
    obtain ⟨hfirst_tStar, ha_front, lamStar, hlamStar_ne, hlamStar_eq⟩ := isMaxOn_concave_props
      (hC tStar htStar01).1 (hC tStar htStar01).2.1 (hC tStar htStar01).2.2
      (hhom.2 tStar htStar01) (hf_t_c1 tStar htStar01) (hf_grad_ne tStar htStar01 (a tStar))
      (ha_spec tStar htStar).1 (ha_spec tStar htStar).2
    have ha_stat : IsStationaryPoint (f tStar) (p tStar) (a tStar) :=
      (isStationaryPoint_iff (f tStar) (p tStar) (a tStar)).mpr
        ⟨(hhom.2 tStar htStar01).apply_eq_zero ha_front, lamStar, hlamStar_eq⟩
    have hK_det_ne : (homotopyMatrix k f p (a tStar) tStar).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
        (hinv_stat tStar htStar (a tStar) ha_stat ha_front (ha_spec tStar htStar)))
    obtain ⟨δ₁, r₁, hδ₁_pos, hr₁_pos, hdet_near⟩ := prod_ball_nhdsWithin_Icc_univ (xStar := a tStar)
      ((contDiffOn_matrix_det hK_c1).continuousOn (tStar, a tStar) ⟨htStar01, mem_univ _⟩)
      (isOpen_ne.mem_nhds hK_det_ne)
    let δ₀ : ℝ := min δJ (δ₁ / 2); have hδ₀_pos : 0 < δ₀ := lt_min hδJ_pos (half_pos hδ₁_pos)
    let tMin₀ : ℝ := max 0 (tStar - δ₀); let tMax₀ : ℝ := min 1 (tStar + δ₀)
    have hI₀_eq : Icc tMin₀ tMax₀ = Icc (tStar - δ₀) (tStar + δ₀) ∩ Icc 0 1 :=
      Icc_max_min_eq 0 1 tStar δ₀
    have ht_lt₀ : tMin₀ < tMax₀ := by
      dsimp [tMin₀, tMax₀]; simp only [max_lt_iff, lt_min_iff]
      exact ⟨⟨zero_lt_one, by linarith [htStar01.2]⟩, ⟨by linarith [htStar01.1], by linarith⟩⟩
    have htStar_I₀ : tStar ∈ Icc tMin₀ tMax₀ := by
      rw [hI₀_eq]; exact ⟨⟨by linarith, by linarith⟩, htStar01⟩
    have hdet_box : ∀ tx ∈ Icc tMin₀ tMax₀ ×ˢ ball (a tStar) r₁,
        (homotopyMatrix k f p tx.2 tx.1).det ≠ 0 := by
      rintro ⟨s, x⟩ ⟨hs, hx⟩; have hs' := hI₀_eq ▸ hs
      refine hdet_near s ⟨?_, hs'.2⟩ x hx
      rw [mem_ball, Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [hs'.1.2, min_le_right δJ (δ₁ / 2)],
        by linarith [hs'.1.1, min_le_right δJ (δ₁ / 2)]⟩
    have hV_c1 : ContDiffOn ℝ 1 (Function.uncurry V) (Icc tMin₀ tMax₀ ×ˢ ball (a tStar) r₁) := by
      have hbox_sub : Icc tMin₀ tMax₀ ×ˢ ball (a tStar) r₁ ⊆ Icc (0 : ℝ) 1 ×ˢ univ :=
        Set.prod_mono (by rw [hI₀_eq]; exact inter_subset_right) (subset_univ _)
      have hinv_c1 := contDiffOn_matrix_inv_entry (fun r c ↦ (hK_c1 r c).mono hbox_sub) hdet_box
      have hV_coord : ∀ i : Fin n, ContDiffOn ℝ 1 (fun z : ℝ × EuclideanSpace ℝ (Fin n) ↦
          (V z.1 z.2).ofLp i) (Icc tMin₀ tMax₀ ×ˢ ball (a tStar) r₁) := fun i ↦
        (ContDiffOn.sum (s := Finset.univ) fun j _ ↦
          (hinv_c1 i j).neg.mul ((hm_c1 j).mono hbox_sub)).congr fun ⟨s, x⟩ _ ↦ by
            simp only [V, Matrix.neg_apply, mulVec, dotProduct, Finset.sum_neg_distrib, neg_mul]
            rfl
      exact (ContDiffOn.sum (s := Finset.univ) fun i _ ↦
        (hV_coord i).smul (contDiffOn_const (c := EuclideanSpace.single i (1 : ℝ)))).congr
        fun ⟨s, x⟩ _ ↦ by
          ext j; simp only [Function.uncurry_apply_pair]
          exact (sum_single_ofLp (fun i ↦ (V s x).ofLp i) j).symm
    obtain ⟨cStar, hcStar⟩ := (hC tStar htStar01).2.2
    obtain ⟨δ_rad, hδ_rad_pos, hdil⟩ := regular_homotopy_radial_dilation hC hreg hp_c2 htStar01
      hcStar (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num)
    have hinner_neg : ⟪∇ (f tStar) (a tStar), cStar - a tStar⟫_ℝ < 0 :=
      lt_of_le_of_ne (hfirst_tStar cStar (interior_subset hcStar)) fun h0 ↦ by
        rw [hlamStar_eq, inner_smul_left, RCLike.conj_to_real] at h0
        exact inner_gradient_sub_interior_ne_zero (hC tStar htStar01).2.1 (hhom.2 tStar htStar01)
          ha_front hcStar (by
            rw [← neg_sub, inner_neg_right, (mul_eq_zero.mp h0).resolve_left hlamStar_ne, neg_zero])
    have hinner_cont : ContinuousOn (fun tx : ℝ × EuclideanSpace ℝ (Fin n) ↦
        ⟪∇ (f tx.1) tx.2, cStar - tx.2⟫_ℝ) (Icc (0 : ℝ) 1 ×ˢ univ) :=
      (continuousOn_finsetSum Finset.univ fun j _ ↦
        (contDiffOn_uncurry_gradient_coord (m := 1) hf_c2 j).continuousOn.mul
          ((coordCLM j).continuous.comp
            ((continuous_const (y := cStar)).sub continuous_snd)).continuousOn).congr
        fun ⟨s, x⟩ _ ↦ by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [coordCLM_apply, mul_comm]
    obtain ⟨δ₂, r₂, hδ₂_pos, hr₂_pos, hinner_near⟩ := prod_ball_nhdsWithin_Icc_univ
      (hinner_cont (tStar, a tStar) ⟨htStar01, mem_univ _⟩) (Iio_mem_nhds hinner_neg)
    obtain ⟨r, δ, L_K, α, hr_pos, hr_le, hcb_sub, hδ_pos, hδ_le, hLip, hα_init, hα_c1, hα_sol⟩ :=
      exists_local_contDiffOn_ode_solution isOpen_ball hV_c1 htStar_I₀
        (mem_ball_self hr₁_pos) (lt_min (half_pos hr₁_pos) (half_pos hr₂_pos))
        (lt_min hδ₀_pos (lt_min hδ_rad_pos (half_pos hδ₂_pos))) ht_lt₀
    let J_ε := Icc (tStar - δ) (tStar + δ) ∩ Icc 0 1
    have hδ_le₀ : δ ≤ δ₀ := hδ_le.trans (min_le_left _ _)
    have hJε_eq : J_ε = Icc (tStar - δ) (tStar + δ) ∩ Icc tMin₀ tMax₀ := by
      ext s; simp only [J_ε, mem_inter_iff, mem_Icc, tMin₀, tMax₀, max_le_iff, le_min_iff]
      exact ⟨fun ⟨⟨h1, h2⟩, h0, h1'⟩ ↦ ⟨⟨h1, h2⟩, ⟨h0, by linarith⟩, ⟨h1', by linarith⟩⟩,
        fun ⟨⟨h1, h2⟩, ⟨h0, _⟩, ⟨h1', _⟩⟩ ↦ ⟨⟨h1, h2⟩, h0, h1'⟩⟩
    have hJε_sub_J : J_ε ⊆ J := fun s hs ↦
      hδJ_sub ⟨⟨by linarith [hs.1.1, hδ_le₀, min_le_left δJ (δ₁ / 2)],
        by linarith [hs.1.2, hδ_le₀, min_le_left δJ (δ₁ / 2)]⟩, hs.2⟩
    rw [← hJε_eq] at hα_c1 hα_sol
    have hJε_conv : Convex ℝ J_ε := (convex_Icc _ _).inter (convex_Icc _ _)
    have hJε_Icc : J_ε = Icc (max 0 (tStar - δ)) (min 1 (tStar + δ)) :=
      (Icc_max_min_eq 0 1 tStar δ).symm
    have hlt_mm : max 0 (tStar - δ) < min 1 (tStar + δ) := by
      simp only [max_lt_iff, lt_min_iff]
      exact ⟨⟨zero_lt_one, by linarith [htStar01.2]⟩, ⟨by linarith [htStar01.1], by linarith⟩⟩
    have hdet_loc : ∀ t ∈ J_ε, ∀ x ∈ closedBall (a tStar) r,
        (homotopyMatrix k f p x t).det ≠ 0 := fun t ht x hx ↦
      hdet_box (t, x) ⟨by rw [hI₀_eq]; exact ⟨⟨by linarith [ht.1.1, hδ_le₀],
        by linarith [ht.1.2, hδ_le₀]⟩, ht.2⟩, hcb_sub hx⟩
    have hα_ode : ∀ t ∈ J_ε, homotopyMatrix k f p (α t) t *ᵥ (derivWithin α J_ε t).ofLp +
        homotopyRhs k f p (α t) t = 0 := fun t ht ↦ by
      have hderiv := (hα_sol t ht).2; rw [hJε_Icc] at hderiv ⊢
      rw [hderiv.derivWithin (uniqueDiffOn_Icc hlt_mm t (hJε_Icc ▸ ht))]; simp only [V]
      exact matrix_mulVec_neg_inv_add_eq_zero (hdet_loc t ht (α t) (hα_sol t ht).1) _
    have hα_p0 : ∀ t ∈ J_ε, p t (α t) = 0 := fun t ht ↦ by
      have hp_d0 : ∀ s ∈ J_ε, HasDerivWithinAt (fun τ ↦ p τ (α τ)) 0 J_ε s := fun s hs ↦ by
        have hchain := hasDerivWithinAt_along_curve
          (hp_c3.of_le (by norm_num)) inter_subset_right hα_c1 hs
        obtain ⟨h0, _⟩ := (homotopyMatrix_mulVec_add_eq_zero_iff k f p (α s)
          (derivWithin α J_ε s) s (homotopyRhs k f p (α s) s)).mp (hα_ode s hs)
        simp only [homotopyRhs_apply, dite_true] at h0; rwa [h0] at hchain
      rw [const_along_ray_ode hJε_conv hp_d0 ⟨⟨by linarith, by linarith⟩, htStar01⟩ ht, hα_init]
      exact (hhom.2 tStar htStar01).apply_eq_zero ha_front
    have hα_front : ∀ t ∈ J_ε, α t ∈ frontier (C t) :=
      hreg_prop tStar htStar01 δ hδ_pos α hα_c1 (hα_init ▸ ha_front) hα_p0
    have hα_stat : ∀ t ∈ J_ε, IsStationaryPoint (f t) (p t) (α t) :=
      isStationaryPoint_of_homotopy_ode hf_c2 hp_c2 inter_subset_right hJε_conv hα_c1
        ⟨⟨by linarith, by linarith⟩, htStar01⟩ (hα_init ▸ ha_stat)
        (fun t ht ↦ hfk t ht.2 (α t))
        (fun t ht ↦ (hhom.2 t ht.2).gradient_ne_zero (hα_front t ht)) hα_ode
    have hα_eq_a : EqOn α a J_ε := fun t ht ↦ by
      have hα_C : α t ∈ C t := (hC t ht.2).1.isClosed.closure_subset (hα_front t ht).1
      have hδ_rad_le : δ ≤ δ_rad := hδ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hcStar_t : cStar ∈ interior (C t) :=
        (hdil t ⟨⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩, ht.2⟩).1
      obtain ⟨_, lam, hlam⟩ := (isStationaryPoint_iff (f t) (p t) (α t)).mp (hα_stat t ht)
      have h_in_neg : ⟪∇ (f t) (α t), cStar - α t⟫_ℝ < 0 := by
        have ht_ball : t ∈ ball tStar δ₂ := by
          rw [mem_ball, Real.dist_eq, abs_sub_lt_iff]
          have hδ_le2 : δ ≤ δ₂ / 2 := hδ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
          exact ⟨by linarith [ht.1.2, half_lt_self hδ₂_pos],
            by linarith [ht.1.1, half_lt_self hδ₂_pos]⟩
        exact hinner_near t ⟨ht_ball, ht.2⟩ (α t) (mem_ball.mpr ((hα_sol t ht).1.trans_lt
          ((hr_le.trans (min_le_right _ _)).trans_lt (half_lt_self hr₂_pos))))
      refine ha_uniq t (hJε_sub_J ht) (α t) hα_C (isMaxOn_iff.mpr fun y hy ↦ ?_)
      have hfy_le : ⟪∇ (f t) (α t), y - α t⟫_ℝ ≤ 0 := by
        rw [hlam, inner_smul_left, RCLike.conj_to_real] at h_in_neg ⊢
        rcases supporting_sign_gradient_of_isSmoothDescription (hC t ht.2).2.1
          (hC t ht.2).1.isClosed ⟨cStar, hcStar_t⟩ (hhom.2 t ht.2) (hα_front t ht) with h | h
        · have hqc := (h cStar (interior_subset hcStar_t)).2 hcStar_t
          exact mul_nonpos_of_nonneg_of_nonpos (lt_of_not_ge fun hle ↦ by
            linarith [mul_nonneg_of_nonpos_of_nonpos hle hqc.le]).le (h y hy).1
        · have hqc := (h cStar (interior_subset hcStar_t)).2 hcStar_t
          exact mul_nonpos_of_nonpos_of_nonneg (lt_of_not_ge fun hge ↦ by
            linarith [mul_nonneg hge hqc.le]).le (h y hy).1
      linarith [concaveOn_le_inner_gradient (hf_t_c1 t ht.2) (hf_conc t ht.2) hα_C hy]
    have htStar_Jε : tStar ∈ J_ε := ⟨⟨by linarith, by linarith⟩, htStar01⟩
    have hJε_nhdsJ : J_ε ∈ 𝓝[J] tStar := mem_nhdsWithin.mpr
      ⟨Ioo (tStar - δ) (tStar + δ), isOpen_Ioo, ⟨by linarith, by linarith⟩,
        fun s ⟨hs1, hs2⟩ ↦ ⟨Ioo_subset_Icc_self hs1, hJ_sub hs2⟩⟩
    have hev_eq : a =ᶠ[𝓝[J] tStar] α :=
      Filter.eventuallyEq_of_mem hJε_nhdsJ fun s hs ↦ (hα_eq_a hs).symm
    have ha_hd_J : HasDerivWithinAt a (V tStar (a tStar)) J tStar := by
      rw [← hα_init]
      exact ((hα_sol tStar htStar_Jε).2.mono_of_mem_nhdsWithin hJε_nhdsJ).congr_of_eventuallyEq
        hev_eq hα_init.symm
    have hud_J : UniqueDiffWithinAt ℝ J tStar := by
      rw [hJε_Icc] at htStar_Jε hJε_sub_J
      exact (uniqueDiffOn_Icc hlt_mm tStar htStar_Jε).mono hJε_sub_J
    refine ⟨⟨δ, r, L_K, hδ_pos, hJε_sub_J, hr_pos, fun t ht ↦ ⟨hdet_loc t ht, hLip t ?_⟩,
      ((hα_c1 tStar htStar_Jε).mono_of_mem_nhdsWithin hJε_nhdsJ).congr_of_eventuallyEq
        hev_eq (hα_eq_a htStar_Jε).symm, ?_⟩⟩
    · have ht' : t ∈ J_ε := ht; exact (hJε_eq ▸ ht').2
    · rw [ha_hd_J.derivWithin hud_J]; simp only [V]
      exact matrix_mulVec_neg_inv_add_eq_zero hK_det_ne (homotopyRhs k f p (a tStar) tStar)
  let chart := fun t : J ↦ Classical.choice (hlocal t.1 t.2)
  have ha_c1 : ContDiffOn ℝ 1 a J := fun t ht ↦ (chart ⟨t, ht⟩).ha_cwa
  have ha_ode : ∀ t ∈ J, homotopyMatrix k f p (a t) t *ᵥ (derivWithin a J t).ofLp +
      homotopyRhs k f p (a t) t = 0 := fun t ht ↦ (chart ⟨t, ht⟩).ha_ode
  refine ⟨a, ha_c1, ha_zero, ha_ode, ha_spec, fun b hb_c1 hb0 hb_ode T hT ↦ ?_⟩
  rcases eq_or_lt_of_le (hJ_sub hT).1 with rfl | hT_pos
  · rw [hb0, ha_zero]
  · have hIcc_J : Icc (0 : ℝ) T ⊆ J := by
      have := hJ_conv.ordConnected.uIcc_subset hJ0 hT; rwa [uIcc_of_le hT_pos.le] at this
    have ha_cont := ha_c1.continuousOn.mono hIcc_J; have hb_cont := hb_c1.continuousOn.mono hIcc_J
    have : ConnectedSpace (Icc (0 : ℝ) T) :=
      Subtype.connectedSpace ⟨nonempty_Icc.mpr hT_pos.le, isPreconnected_Icc⟩
    let S_eq : Set (Icc (0 : ℝ) T) := {t | b t.1 = a t.1}
    have hS_univ : S_eq = univ := (isClopen_iff.mp ⟨isClosed_eq hb_cont.domRestrict
      ha_cont.domRestrict, isOpen_iff_mem_nhds.mpr fun ⟨tStar, htStar_Icc⟩ hba_eq ↦ by
        let ch := chart ⟨tStar, hIcc_J htStar_Icc⟩
        exact ode_local_unique_on_open (fun _ _ ↦ rfl) hIcc_J htStar_Icc (a tStar) ch.hε_pos
          ch.hr_pos ch.hchart hJ_sub ha_c1 hb_c1 ha_ode hb_ode ha_cont hb_cont rfl hba_eq⟩
      ).resolve_left (Set.nonempty_iff_ne_empty.mp
        ⟨⟨0, left_mem_Icc.mpr hT_pos.le⟩, hb0.trans ha_zero.symm⟩)
    exact (hS_univ ▸ (trivial : (⟨T, right_mem_Icc.mpr hT_pos.le⟩ : Icc (0 : ℝ) T) ∈ univ) :
      (⟨T, right_mem_Icc.mpr hT_pos.le⟩ : Icc (0 : ℝ) T) ∈ S_eq)

private lemma linear_homotopy_obligations {n : ℕ} {k : Fin n}
    {C : ℝ → Set (EuclideanSpace ℝ (Fin n))} {p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {J : Set ℝ} (hJ_sub : J ⊆ Icc 0 1)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, IsCompact (C t) ∧ Convex ℝ (C t) ∧ (interior (C t)).Nonempty)
    (hreg : IsRegularHomotopy C p)
    (hp_c3 : ContDiffOn ℝ 3 (Function.uncurry p) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hsqc : ∀ t ∈ J, ∀ x ∈ frontier (C t), IsStrictlyQuasiConcaveAt (p t) x)
    (f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hfk : (∇ (f : EuclideanSpace ℝ (Fin n) → ℝ) 0).ofLp k ≠ 0) :
    ContDiffOn ℝ 3 (Function.uncurry fun _ : ℝ ↦ (f : EuclideanSpace ℝ (Fin n) → ℝ))
      (Icc (0 : ℝ) 1 ×ˢ univ) ∧ (∀ t ∈ Icc (0 : ℝ) 1, ConcaveOn ℝ (C t) f) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin n),
      (∇ (f : EuclideanSpace ℝ (Fin n) → ℝ) x).ofLp k ≠ 0) ∧
    (∀ t ∈ J, ∀ x : EuclideanSpace ℝ (Fin n), IsStationaryPoint f (p t) x →
      x ∈ frontier (C t) → x ∈ C t ∧ IsMaxOn f (C t) x →
      IsUnit (homotopyMatrix k (fun _ ↦ f) p x t)) ∧
    (∀ t ∈ J, ∃! x : EuclideanSpace ℝ (Fin n), x ∈ C t ∧ IsMaxOn f (C t) x) := by
  have hhom := (isSmoothDescriptionHomotopy_iff C p).mp ((isRegularHomotopy_iff C p).mp hreg).1
  have hp_t_c2 : ∀ t ∈ J, ContDiff ℝ 2 (p t) := fun t ht ↦ contDiffOn_univ.mp
    (((hp_c3.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun y _ ↦ ⟨hJ_sub ht, mem_univ y⟩))
  have hf_grad_const : ∀ x : EuclideanSpace ℝ (Fin n),
      ∇ (f : EuclideanSpace ℝ (Fin n) → ℝ) x = ∇ (f : EuclideanSpace ℝ (Fin n) → ℝ) 0 := fun x ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective (by simp [gradient, f.fderiv])
  have hf_ne : f ≠ 0 := fun h0 ↦ hfk (by rw [h0]; simp [gradient])
  refine ⟨f.contDiff.contDiffOn.comp contDiffOn_snd fun _ _ ↦ mem_univ _,
    fun t ht ↦ f.toLinearMap.concaveOn (hC t ht).2.1,
    fun _ _ x ↦ by rw [hf_grad_const]; exact hfk, fun t ht x hstat hx_fr _ ↦ ?_,
    fun t ht ↦ existsUnique_isMaxOn_linear (hC t (hJ_sub ht)).1 (hC t (hJ_sub ht)).2.1
      (hC t (hJ_sub ht)).2.2 (hhom.2 t (hJ_sub ht)) (hp_t_c2 t ht) (hsqc t ht) hf_ne⟩
  rw [← linearHomotopyMatrix_def]
  exact isUnit_linearHomotopyMatrix (by rw [hf_grad_const]; exact hfk)
    (hp_t_c2 t ht).contDiffAt hstat (hsqc t ht x hx_fr)

/-- Existence and uniqueness of the optimal homotopy path on `[0, 1)` for a fixed linear objective
`f` when `p t` is strictly quasi-concave on `frontier (C t)` for all `t ∈ [0, 1)`. -/
theorem existsUnique_optimal_homotopy_path_Ico {n : ℕ} {k : Fin n}
    {C : ℝ → Set (EuclideanSpace ℝ (Fin n))} {p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, IsCompact (C t) ∧ Convex ℝ (C t) ∧ (interior (C t)).Nonempty)
    (hreg : IsRegularHomotopy C p)
    (hp_c3 : ContDiffOn ℝ 3 (Function.uncurry p) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hsqc : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x ∈ frontier (C t), IsStrictlyQuasiConcaveAt (p t) x)
    (f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hfk : (∇ (f : EuclideanSpace ℝ (Fin n) → ℝ) 0).ofLp k ≠ 0)
    {a₀ : EuclideanSpace ℝ (Fin n)} (ha₀ : a₀ ∈ C 0 ∧ IsMaxOn f (C 0) a₀) :
    ∃ a : ℝ → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ 1 a (Ico (0 : ℝ) 1) ∧ a 0 = a₀ ∧
      (∀ t ∈ Ico (0 : ℝ) 1, linearHomotopyMatrix k f p (a t) t *ᵥ
        (derivWithin a (Ico (0 : ℝ) 1) t).ofLp + linearHomotopyRhs k f p (a t) t = 0) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, a t ∈ C t ∧ IsMaxOn f (C t) (a t)) ∧
      (∀ b : ℝ → EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 b (Ico (0 : ℝ) 1) → b 0 = a₀ →
        (∀ t ∈ Ico (0 : ℝ) 1, linearHomotopyMatrix k f p (b t) t *ᵥ
          (derivWithin b (Ico (0 : ℝ) 1) t).ofLp + linearHomotopyRhs k f p (b t) t = 0) →
        EqOn b a (Ico (0 : ℝ) 1)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    linear_homotopy_obligations Ico_subset_Icc_self hC hreg hp_c3 hsqc f hfk
  simpa only [linearHomotopyMatrix_def, linearHomotopyRhs_def] using
    existsUnique_optimal_path_on_interval (left_mem_Ico.mpr zero_lt_one) Ico_subset_Icc_self
      (convex_Ico 0 1) (fun t ht ↦ ⟨(1 - t) / 2, half_pos (sub_pos.mpr ht.2),
        fun _ hs ↦ ⟨hs.2.1, by linarith [hs.1.2, ht.2]⟩⟩) hC hreg hp_c3 h1 h2 h3 h4 h5 ha₀

/-- Boundedness and cluster-point optimality at `t = 1` for the linear homotopy path on `[0, 1)`. -/
theorem clusterPt_optimal_homotopy_path_one {n : ℕ}
    {C : ℝ → Set (EuclideanSpace ℝ (Fin n))} {p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, IsCompact (C t) ∧ Convex ℝ (C t) ∧ (interior (C t)).Nonempty)
    (hreg : IsRegularHomotopy C p)
    (hp_c2 : ContDiffOn ℝ 2 (Function.uncurry p) (Icc (0 : ℝ) 1 ×ˢ univ))
    (f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) {a : ℝ → EuclideanSpace ℝ (Fin n)}
    (ha : ∀ t ∈ Ico (0 : ℝ) 1, a t ∈ C t ∧ IsMaxOn f (C t) (a t)) :
    Bornology.IsBounded (a '' Ico (0 : ℝ) 1) ∧
      (∃ a₁ ∈ C 1, MapClusterPt a₁ (𝓝[<] (1 : ℝ)) a) ∧
      (∀ a₁, MapClusterPt a₁ (𝓝[<] (1 : ℝ)) a → a₁ ∈ C 1 ∧ IsMaxOn f (C 1) a₁) :=
  let h := clusterPt_isMaxOn_one_of_regular_homotopy (f := fun _ ↦ f) hC hreg hp_c2
    (f.continuous.comp continuous_snd).continuousOn ha
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- Convergence of the optimal linear homotopy path as `t → 1⁻` when `C 1` has a unique
maximizer of `f`. -/
theorem tendsto_optimal_homotopy_path_one {n : ℕ}
    {C : ℝ → Set (EuclideanSpace ℝ (Fin n))} {p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, IsCompact (C t) ∧ Convex ℝ (C t) ∧ (interior (C t)).Nonempty)
    (hreg : IsRegularHomotopy C p)
    (hp_c2 : ContDiffOn ℝ 2 (Function.uncurry p) (Icc (0 : ℝ) 1 ×ˢ univ))
    (f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) {a : ℝ → EuclideanSpace ℝ (Fin n)}
    (ha : ∀ t ∈ Ico (0 : ℝ) 1, a t ∈ C t ∧ IsMaxOn f (C t) (a t))
    {a₁ : EuclideanSpace ℝ (Fin n)} (ha₁ : a₁ ∈ C 1 ∧ IsMaxOn f (C 1) a₁)
    (huniq : ∀ y ∈ C 1, IsMaxOn f (C 1) y → y = a₁) : Tendsto a (𝓝[<] (1 : ℝ)) (𝓝 a₁) :=
  (clusterPt_isMaxOn_one_of_regular_homotopy (f := fun _ ↦ f) hC hreg hp_c2
    (f.continuous.comp continuous_snd).continuousOn ha).2.2.2 a₁ ha₁.1 ha₁.2 huniq

/-- Global existence and uniqueness on the entire closed interval `[0, 1]` when `p t` is strictly
quasi-concave on `frontier (C t)` for all `t ∈ [0, 1]` (including `t = 1`). -/
theorem existsUnique_optimal_homotopy_path_Icc {n : ℕ} {k : Fin n}
    {C : ℝ → Set (EuclideanSpace ℝ (Fin n))} {p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, IsCompact (C t) ∧ Convex ℝ (C t) ∧ (interior (C t)).Nonempty)
    (hreg : IsRegularHomotopy C p)
    (hp_c3 : ContDiffOn ℝ 3 (Function.uncurry p) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hsqc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier (C t), IsStrictlyQuasiConcaveAt (p t) x)
    (f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hfk : (∇ (f : EuclideanSpace ℝ (Fin n) → ℝ) 0).ofLp k ≠ 0)
    {a₀ : EuclideanSpace ℝ (Fin n)} (ha₀ : a₀ ∈ C 0 ∧ IsMaxOn f (C 0) a₀) :
    ∃ a : ℝ → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ 1 a (Icc (0 : ℝ) 1) ∧ a 0 = a₀ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, linearHomotopyMatrix k f p (a t) t *ᵥ
        (derivWithin a (Icc (0 : ℝ) 1) t).ofLp + linearHomotopyRhs k f p (a t) t = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, a t ∈ C t ∧ IsMaxOn f (C t) (a t)) ∧
      (∀ b : ℝ → EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 b (Icc (0 : ℝ) 1) → b 0 = a₀ →
        (∀ t ∈ Icc (0 : ℝ) 1, linearHomotopyMatrix k f p (b t) t *ᵥ
          (derivWithin b (Icc (0 : ℝ) 1) t).ofLp + linearHomotopyRhs k f p (b t) t = 0) →
        EqOn b a (Icc (0 : ℝ) 1)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := linear_homotopy_obligations Subset.rfl hC hreg hp_c3 hsqc f hfk
  simpa only [linearHomotopyMatrix_def, linearHomotopyRhs_def] using
    existsUnique_optimal_path_on_interval (left_mem_Icc.mpr zero_le_one) Subset.rfl (convex_Icc 0 1)
      (fun _ _ ↦ ⟨1, zero_lt_one, inter_subset_right⟩) hC hreg hp_c3 h1 h2 h3 h4 h5 ha₀

end Papers.arxiv_2403_02095
