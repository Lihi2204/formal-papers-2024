module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volker Mehrmann, Emre Mengi, "Minimization
   of the Pseudospectral Abscissa of a Quadratic Matrix Polynomial", arXiv:2409.04297,
   https://arxiv.org/abs/2409.04297v3, DOI: https://doi.org/10.1137/24m1692071. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04297.VerticalHorizontalSearch
public import Mathlib.Analysis.InnerProductSpace.SingularValues

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Regular
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Criss-Cross Algorithm and Global Convergence for the Pseudospectral Abscissa

Formalizes Section 2.1 (`alg:criss-cross` and Global Convergence) of Mehrmann and Mengi
(`arXiv:2409.04297`), together with:
- Sufficient boundedness `ε * w_m < σ_min(M)` for $\Lambda_\epsilon(P)$ and nonemptiness of
  $\Lambda(P)$ when $\det(M) \neq 0$;
- Connected-component eigenvalue theorem: every bounded connected component of $\Lambda_\epsilon(P)$
  contains an eigenvalue of $P$;
- Maximal-connected-interval Algorithm 1 (`naiveCrissCrossStep`) and the $2 \times 2$
  counterexample $P(\lambda) = \mathrm{diag}((\lambda - i/2)(\lambda + 1),
  (\lambda + i/2)(\lambda + 1))$ stalling at $0 < 1/4 \le \alpha_\epsilon(P)$;
- Root-split Algorithm 1 (`rootSplitMidpoints`, `crissCrossStep`, `crissCrossSeq`) splitting the
  vertical slice at all boundary roots (`finite_vertSlice_boundary`), and its unconditional
  Global Convergence (`QuadraticMatrixPoly.tendsto_crissCrossSeq`).

## Main declarations

- `RectQuadraticMatrixPoly.isBounded_svPseudospectrum_of_lt_minSingularValue`
- `QuadraticMatrixPoly.exists_mem_eigenvalues_of_isBounded_connectedComponentIn`
- `naiveCrissCrossStep_counterexample_eq_zero`
- `RectQuadraticMatrixPoly.rootSplitMidpoints`
- `QuadraticMatrixPoly.tendsto_crissCrossSeq`

## Source correspondence

- `MehM24_SISC_rev2-arXiv.tex`, Section 2.1 (`alg:criss-cross`,
  Global Convergence).

## Formalization Notes

In `alg:criss-cross` line 4 (`eq:vs`), decomposing the vertical slice into maximal connected
closed intervals without splitting at interior boundary tangencies where $g(x, y) = 0$ can stall
strictly below $\alpha_\epsilon(P)$ (`naiveCrissCrossStep_counterexample_eq_zero`); splitting the
vertical slice at all boundary roots (`rootSplitMidpoints`, matching the prose vertical-search
extraction on lines 437–445) restores unconditional global convergence (`tendsto_crissCrossSeq`).
-/

@[expose] public section

noncomputable section

open Complex Matrix Filter Metric Set
open scoped BigOperators Matrix.Norms.L2Operator InnerProductSpace Topology

namespace Papers.arxiv_2409_04297

/-! ### Common norm and boundedness helpers -/

private lemma norm_real_add_mul_I (x y : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * I‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]

private lemma re_le_pseudospectralAbscissa {m n : ℕ} {P : RectQuadraticMatrixPoly m n}
    {w : PerturbWeights} {ε : ℝ} (hcomp : IsCompact (P.svPseudospectrum w ε))
    {z : ℂ} (hz : z ∈ P.svPseudospectrum w ε) : z.re ≤ P.pseudospectralAbscissa w ε :=
  le_csSup (hcomp.image Complex.continuous_re).bddAbove ⟨z, hz, rfl⟩

private lemma bddAbove_crissCrossSet {m n : ℕ} (P : RectQuadraticMatrixPoly m n)
    (w : PerturbWeights) (ε x : ℝ) (hbdd : Bornology.IsBounded (P.svPseudospectrum w ε))
    (M : ℝ → Set ℝ) :
    BddAbove (insert x { r : ℝ | ∃ mid ∈ M x, ∃ z ∈ P.horizSlice w ε mid, r = z.re }) := by
  obtain ⟨R, hR⟩ := hbdd.subset_ball 0
  refine ⟨max x R, fun r hr ↦ hr.elim (fun h0 ↦ h0 ▸ le_max_left x R) ?_⟩
  rintro ⟨_, _, z, hz, rfl⟩
  exact ((Complex.re_le_norm z).trans (mem_ball_zero_iff.mp (hR hz.1)).le).trans (le_max_right x R)

private lemma half_mem_ball_real {c r : ℝ} (hr : 0 < r) : c + r / 2 ∈ Metric.ball c r := by
  rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
  exact half_lt_self hr

private lemma sub_half_mem_ball_real {c r : ℝ} (hr : 0 < r) : c - r / 2 ∈ Metric.ball c r := by
  rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hr)]
  exact half_lt_self hr

/-! ### 1. Sufficient boundedness and nonemptiness of the spectrum -/

section BoundednessAndEigenvalues

/-- Quadratic upper bound `p_w(r) ≤ w_m r² + w_c r + w_k` for `r ≥ 0`. -/
theorem PerturbWeights.scalingFun_le_quadratic (w : PerturbWeights) {r : ℝ} (hr : 0 ≤ r) :
    w.scalingFun r ≤ w.wm * r ^ 2 + w.wc * r + w.wk := by
  rw [w.scalingFun_def]
  refine Real.sqrt_le_iff.mpr ⟨by positivity [w.wm_nonneg, w.wc_nonneg, w.wk_nonneg], ?_⟩
  rw [w.scalingSq_def]
  nlinarith [mul_nonneg w.wm_nonneg (sq_nonneg r), mul_nonneg w.wc_nonneg hr, w.wk_nonneg]

/-- Scaling a matrix scales its minimum singular value by `‖c‖`. -/
theorem minSingularValue_smul {m n : ℕ} (c : ℂ) (A : Matrix (Fin m) (Fin n) ℂ) :
    (c • A).minSingularValue = ‖c‖ * A.minSingularValue := by
  have hlin : (c • A).toEuclideanLin = c • A.toEuclideanLin := by ext v i; simp [PiLp.smul_apply]
  simp only [Matrix.minSingularValue_def, hlin, LinearMap.singularValues_smul, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul]

/-- If `0 ≤ ε` and `ε * w_m < σ_min(M)`, then $\Lambda_\epsilon(P)$ is bounded. -/
theorem RectQuadraticMatrixPoly.isBounded_svPseudospectrum_of_lt_minSingularValue {m n : ℕ}
    (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights) {ε : ℝ} (hε : 0 ≤ ε)
    (hlt : ε * w.wm < P.M.minSingularValue) :
    Bornology.IsBounded (P.svPseudospectrum w ε) := by
  set δ := P.M.minSingularValue - ε * w.wm; have hδ : 0 < δ := sub_pos.mpr hlt
  set C₀ := ‖P.C‖ + ε * w.wc + ‖P.K‖ + ε * w.wk
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := max 1 ((C₀ + 1) / δ))).subset
    fun z hz ↦ ?_
  rw [P.mem_svPseudospectrum_iff] at hz; rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; push Not at hgt
  have hz1 : 1 ≤ ‖z‖ := (le_max_left 1 _).trans hgt.le
  have hweyl := (abs_le.mp (abs_minSingularValue_sub_le (z ^ 2 • P.M) (P.eval z))).2
  have hnorm_diff : ‖z ^ 2 • P.M - P.eval z‖ ≤ ‖z‖ * ‖P.C‖ + ‖P.K‖ := by
    rw [show z ^ 2 • P.M - P.eval z = -(z • P.C + P.K) by rw [P.eval_def]; abel, norm_neg]
    exact (norm_add_le _ _).trans (add_le_add (by rw [norm_smul]) le_rfl)
  have hsmul : (z ^ 2 • P.M).minSingularValue = ‖z‖ ^ 2 * P.M.minSingularValue := by
    rw [minSingularValue_smul, norm_pow]
  have hquad := mul_le_mul_of_nonneg_left (w.scalingFun_le_quadratic (norm_nonneg z)) hε
  have hK_le : ‖P.K‖ + ε * w.wk ≤ (‖P.K‖ + ε * w.wk) * ‖z‖ :=
    le_mul_of_one_le_right (add_nonneg (norm_nonneg _) (mul_nonneg hε w.wk_nonneg)) hz1
  have hmul : δ * ‖z‖ * ‖z‖ ≤ C₀ * ‖z‖ := by
    have : δ * ‖z‖ * ‖z‖ = δ * ‖z‖ ^ 2 := by ring
    dsimp [δ, C₀] at *; linarith
  linarith [le_of_mul_le_mul_right hmul (lt_of_lt_of_le zero_lt_one hz1),
    (div_lt_iff₀' hδ).mp ((le_max_right _ _).trans_lt hgt)]

/-- Sufficient boundedness criterion for the perturbation pseudospectrum $\Lambda_\epsilon(P)$. -/
theorem QuadraticMatrixPoly.isBounded_pseudospectrum_of_lt_minSingularValue {n : ℕ} (hn : 0 < n)
    (P : QuadraticMatrixPoly n) (w : PerturbWeights) {ε : ℝ} (hε : 0 ≤ ε)
    (hlt : ε * w.wm < P.M.minSingularValue) :
    Bornology.IsBounded (P.pseudospectrum w ε) := by
  have heq : P.pseudospectrum w ε = P.svPseudospectrum w ε := by
    ext z; exact P.mem_pseudospectrum_iff_svPseudospectrum hn w hε z
  rw [heq]; exact P.isBounded_svPseudospectrum_of_lt_minSingularValue w hε hlt

private def evalPolyMat {n : ℕ} (P : QuadraticMatrixPoly n) :
    Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
  Matrix.of fun i j ↦
    Polynomial.C (P.M i j) * Polynomial.X ^ 2 +
      Polynomial.C (P.C i j) * Polynomial.X + Polynomial.C (P.K i j)

private theorem eval_det_evalPolyMat {n : ℕ} (P : QuadraticMatrixPoly n) (z : ℂ) :
    (evalPolyMat P).det.eval z = (P.eval z).det := by
  rw [show (evalPolyMat P).det.eval z = ((evalPolyMat P).map (Polynomial.eval z)).det from
    RingHom.map_det (Polynomial.evalRingHom z) (evalPolyMat P)]
  congr 1; ext i j
  simp only [evalPolyMat, Matrix.map_apply, Matrix.of_apply, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, P.eval_def,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

private theorem natDegree_and_coeff_prod_le_two {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial ℂ) (hf : ∀ i ∈ s, (f i).natDegree ≤ 2) :
    (∏ i ∈ s, f i).natDegree ≤ 2 * s.card ∧
      (∏ i ∈ s, f i).coeff (2 * s.card) = ∏ i ∈ s, (f i).coeff 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨hs_deg, hs_coeff⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_deg : (f a).natDegree ≤ 2 := hf a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine ⟨(Polynomial.natDegree_mul_le).trans (by omega), ?_⟩
    rw [show 2 * (s.card + 1) = 2 + 2 * s.card by omega,
      Polynomial.coeff_mul_add_eq_of_natDegree_le ha_deg hs_deg, hs_coeff]

/-- If `0 < n` and $\det(M) \neq 0$, then $P(\lambda)$ has at least one finite eigenvalue. -/
theorem QuadraticMatrixPoly.eigenvalues_nonempty_of_det_M_ne_zero {n : ℕ} (hn : 0 < n)
    (P : QuadraticMatrixPoly n) (hM : P.M.det ≠ 0) : P.eigenvalues.Nonempty := by
  let Q := (evalPolyMat P).det
  have hentry : ∀ i j : Fin n, ((evalPolyMat P) i j).natDegree ≤ 2 ∧
      ((evalPolyMat P) i j).coeff 2 = P.M i j := fun i j ↦ by
    have h2 : (Polynomial.C (P.M i j) * Polynomial.X ^ 2).natDegree ≤ 2 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have h1 : (Polynomial.C (P.C i j) * Polynomial.X).natDegree ≤ 2 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_le.trans (by decide))
    exact ⟨(Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_add_le _ _).trans (max_le h2 h1)) (by simp)),
      by simp [evalPolyMat, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]⟩
  have hcoeff : Q.coeff (2 * n) = P.M.det := by
    change (Polynomial.lcoeff ℂ (2 * n)) (evalPolyMat P).det = P.M.det
    rw [Matrix.det_apply, Matrix.det_apply, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Polynomial.lcoeff_apply, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul,
      Polynomial.coeff_intCast_mul]
    have hprod := natDegree_and_coeff_prod_le_two Finset.univ (fun i ↦ evalPolyMat P (σ i) i)
      fun i _ ↦ (hentry (σ i) i).1
    rw [show 2 * (Finset.univ : Finset (Fin n)).card = 2 * n by simp] at hprod
    rw [hprod.2]; congr 1; exact Finset.prod_congr rfl fun i _ ↦ (hentry (σ i) i).2
  have hdeg_pos : 0 < Q.degree := Polynomial.natDegree_pos_iff_degree_pos.mp
    (lt_of_lt_of_le (by omega) (Polynomial.le_natDegree_of_ne_zero (hcoeff ▸ hM)))
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root Q (ne_of_gt hdeg_pos)
  exact ⟨z, by rw [P.mem_eigenvalues_iff, ← eval_det_evalPolyMat]; exact hz⟩

end BoundednessAndEigenvalues

/-! ### 2. Bounded connected components meet the spectrum -/

section ConnectedComponentEigenvalues

private theorem isClosed_eigenvalues {n : ℕ} (P : QuadraticMatrixPoly n) :
    IsClosed P.eigenvalues :=
  isClosed_singleton.preimage P.continuous_eval.matrix_det

private theorem analyticOnNhd_det_perturb {n : ℕ} (P : QuadraticMatrixPoly n)
    (ΔM ΔC ΔK : Matrix (Fin n) (Fin n) ℂ) (w : PerturbWeights) (t : ℂ) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ (P.eval z +
      t • (((w.wm : ℂ) * z ^ 2) • ΔM + ((w.wc : ℂ) * z) • ΔC + (w.wk : ℂ) • ΔK)).det)
      Set.univ := fun z _ ↦ by
  have hentry : ∀ i j : Fin n, AnalyticAt ℂ (fun ζ : ℂ ↦ (P.eval ζ +
      t • (((w.wm : ℂ) * ζ ^ 2) • ΔM + ((w.wc : ℂ) * ζ) • ΔC + (w.wk : ℂ) • ΔK)) i j) z :=
    fun i j ↦ by simp only [P.eval_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
  rw [funext fun ζ ↦ Matrix.det_apply _]
  refine Finset.analyticAt_fun_sum _ fun σ _ ↦ ?_
  have heq : (fun ζ : ℂ ↦ Equiv.Perm.sign σ • ∏ i : Fin n, (P.eval ζ + t •
      (((w.wm : ℂ) * ζ ^ 2) • ΔM + ((w.wc : ℂ) * ζ) • ΔC + (w.wk : ℂ) • ΔK)) (σ i) i) =
      fun ζ ↦ (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, (P.eval ζ + t •
      (((w.wm : ℂ) * ζ ^ 2) • ΔM + ((w.wc : ℂ) * ζ) • ΔC + (w.wk : ℂ) • ΔK)) (σ i) i) := by
    ext ζ; rw [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ hentry (σ i) i)

private lemma clopen_enclosure_disjoint_eigenvalues {n : ℕ} (P : QuadraticMatrixPoly n)
    (w : PerturbWeights) (ε : ℝ) {z₀ : ℂ} (hz₀ : z₀ ∈ P.svPseudospectrum w ε)
    (hbdd : Bornology.IsBounded (connectedComponentIn (P.svPseudospectrum w ε) z₀))
    (hdisj : connectedComponentIn (P.svPseudospectrum w ε) z₀ ∩ P.eigenvalues = ∅) :
    ∃ U : Set ℂ, IsOpen U ∧ Bornology.IsBounded U ∧ z₀ ∈ U ∧
      Disjoint (frontier U) (P.svPseudospectrum w ε) ∧
      Disjoint (closure U) (P.eigenvalues) := by
  let S := P.svPseudospectrum w ε; let K := connectedComponentIn S z₀
  have hS_closed : IsClosed S := P.isClosed_svPseudospectrum w ε
  obtain ⟨R₀, hK_ball₀⟩ := hbdd.subset_ball z₀
  let R := max 1 R₀; have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_left 1 R₀)
  have hK_ball : K ⊆ Metric.ball z₀ R := hK_ball₀.trans (Metric.ball_subset_ball (le_max_right _ _))
  let X := S ∩ Metric.closedBall z₀ R
  have hK_sub_X : K ⊆ X := fun z hz ↦
    ⟨connectedComponentIn_subset S z₀ hz, ball_subset_closedBall (hK_ball hz)⟩
  let x₀ : ↥X := ⟨z₀, hz₀, mem_closedBall_self hR_pos.le⟩
  have hK_eq_img : (Subtype.val '' connectedComponent x₀) = K := by
    refine Set.Subset.antisymm ((isConnected_connectedComponent.isPreconnected.image Subtype.val
      continuous_subtype_val.continuousOn).subset_connectedComponentIn
      ⟨x₀, mem_connectedComponent, rfl⟩ fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2.1) fun z hz ↦ ?_
    have hpr : IsPreconnected ((Subtype.val : ↥X → ℂ) ⁻¹' K) :=
      Topology.IsInducing.subtypeVal.isPreconnected_image.mp (by
        rw [Set.image_preimage_eq_iff.mpr fun w hw ↦ ⟨⟨w, hK_sub_X hw⟩, rfl⟩]
        exact isPreconnected_connectedComponentIn)
    have hsub := hpr.subset_connectedComponentIn
      (show x₀ ∈ (Subtype.val : ↥X → ℂ) ⁻¹' K from mem_connectedComponentIn hz₀)
      (Set.subset_univ _)
    rw [connectedComponentIn_univ x₀] at hsub; exact ⟨⟨z, hK_sub_X hz⟩, hsub hz, rfl⟩
  let B := (S ∩ Metric.sphere z₀ R) ∪ (X ∩ P.eigenvalues)
  have hKB : Disjoint K B := Set.disjoint_left.mpr fun z hzK ↦ by
    rintro (⟨_, hsp⟩ | ⟨_, heig⟩)
    · exact (mem_ball_iff_norm.mp (hK_ball hzK)).ne (mem_sphere_iff_norm.mp hsp)
    · exact Set.notMem_empty z (hdisj ▸ ⟨hzK, heig⟩)
  have : CompactSpace ↥X :=
    isCompact_iff_compactSpace.mp ((isCompact_closedBall z₀ R).inter_left hS_closed)
  have hB_closed : IsClosed B := (hS_closed.inter isClosed_sphere).union
    ((hS_closed.inter isClosed_closedBall).inter (isClosed_eigenvalues P))
  have hcc_disj : Disjoint ((Subtype.val : ↥X → ℂ) ⁻¹' B) (connectedComponent x₀) :=
    Set.disjoint_left.mpr fun x hxB hxcc ↦ hKB.notMem_of_mem_left (hK_eq_img ▸ ⟨x, hxcc, rfl⟩) hxB
  rw [connectedComponent_eq_iInter_isClopen x₀] at hcc_disj
  obtain ⟨F, hF⟩ :=
    (hB_closed.preimage continuous_subtype_val).isCompact.elim_finite_subfamily_closed
      (fun C : {C : Set ↥X // IsClopen C ∧ x₀ ∈ C} ↦ C.1) (fun C ↦ C.2.1.isClosed)
      (by simpa only [Set.iInter_subtype] using hcc_disj)
  let K₁X : Set ↥X := ⋂ C ∈ F, C.1
  have hK₁X_clopen : IsClopen K₁X := isClopen_biInter_finset fun C _ ↦ C.2.1
  have hK_sub_K₁ : K ⊆ Subtype.val '' K₁X := hK_eq_img ▸ Set.image_mono
    (isPreconnected_connectedComponent.subset_isClopen hK₁X_clopen
      ⟨x₀, mem_connectedComponent, Set.mem_iInter₂.mpr fun C _ ↦ C.2.2⟩)
  let K₁ : Set ℂ := Subtype.val '' K₁X
  have hK₁_disj_B : Disjoint K₁ B := Set.disjoint_left.mpr fun _ ⟨x, hx, heq⟩ hxB ↦
    hF.notMem_of_mem_left (show (x : ℂ) ∈ B from heq.symm ▸ hxB) hx
  have hK₁_ball : K₁ ⊆ Metric.ball z₀ R := fun _ ⟨x, hx, heq⟩ ↦ heq ▸
    (mem_closedBall.mp x.2.2).lt_of_ne fun heq2 ↦
      hK₁_disj_B.notMem_of_mem_left ⟨x, hx, rfl⟩ (Or.inl ⟨x.2.1, mem_sphere.mpr heq2⟩)
  have hS_sdiff_closed : IsClosed (S \ K₁) := by
    have heq : S \ K₁ = (S ∩ (Metric.ball z₀ R)ᶜ) ∪ (Subtype.val '' (K₁Xᶜ)) := by
      ext z; constructor
      · rintro ⟨hzS, hzK₁⟩; by_cases hzb : z ∈ Metric.ball z₀ R
        · exact Or.inr ⟨⟨z, hzS, ball_subset_closedBall hzb⟩,
            fun hm ↦ hzK₁ (Set.mem_image_of_mem _ hm), rfl⟩
        · exact Or.inl ⟨hzS, hzb⟩
      · rintro (⟨hzS, hzb⟩ | ⟨x, hx, rfl⟩)
        · exact ⟨hzS, fun hzK₁ ↦ hzb (hK₁_ball hzK₁)⟩
        · exact ⟨x.2.1, fun ⟨y, hy, hyz⟩ ↦ hx (Subtype.ext hyz.symm ▸ hy)⟩
    rw [heq]; exact (hS_closed.inter isOpen_ball.isClosed_compl).union
      (hK₁X_clopen.compl.isClosed.isCompact.image continuous_subtype_val).isClosed
  have hK₁_C₂ : Disjoint K₁ ((S \ K₁) ∪ P.eigenvalues) := Set.disjoint_left.mpr fun z hzK₁ ↦ by
    rintro (hzS | hzEig)
    · exact hzS.2 hzK₁
    · rcases hzK₁ with ⟨x, hx, heq⟩
      exact hK₁_disj_B.notMem_of_mem_left ⟨x, hx, rfl⟩ (Or.inr ⟨x.2, heq ▸ hzEig⟩)
  obtain ⟨U₀, V₀, hU₀, hV₀, hK₁U₀, hC₂V₀, hUV₀⟩ := normal_separation
    (hK₁X_clopen.isClosed.isCompact.image continuous_subtype_val).isClosed
    (hS_sdiff_closed.union (isClosed_eigenvalues P)) hK₁_C₂
  let U := U₀ ∩ Metric.ball z₀ R
  have hU_open : IsOpen U := hU₀.inter isOpen_ball
  have hcl_sub : closure U ⊆ V₀ᶜ :=
    closure_minimal (inter_subset_left.trans hUV₀.subset_compl_right) hV₀.isClosed_compl
  refine ⟨U, hU_open, Metric.isBounded_ball.subset inter_subset_right,
    ⟨hK₁U₀ (hK_sub_K₁ (mem_connectedComponentIn hz₀)), mem_ball_self hR_pos⟩,
    Set.disjoint_left.mpr fun z hzfr hzS ↦ ?_,
    Set.disjoint_left.mpr fun z hzc hzEig ↦ hcl_sub hzc (hC₂V₀ (Or.inr hzEig))⟩
  by_cases hzK₁ : z ∈ K₁
  · exact (by simpa [hU_open.interior_eq] using hzfr.2 : z ∉ U) ⟨hK₁U₀ hzK₁, hK₁_ball hzK₁⟩
  · exact hcl_sub hzfr.1 (hC₂V₀ (Or.inl ⟨hzS, hzK₁⟩))

/-- Every bounded connected component of $\Lambda_\epsilon(P)$ ($n \ge 1, \epsilon \ge 0$)
contains at least one finite eigenvalue of $P$. -/
theorem QuadraticMatrixPoly.exists_mem_eigenvalues_of_isBounded_connectedComponentIn
    {n : ℕ} (hn : 0 < n) (P : QuadraticMatrixPoly n) (w : PerturbWeights) {ε : ℝ} (hε : 0 ≤ ε)
    {z₀ : ℂ} (hz₀ : z₀ ∈ P.svPseudospectrum w ε)
    (hbdd : Bornology.IsBounded (connectedComponentIn (P.svPseudospectrum w ε) z₀)) :
    (connectedComponentIn (P.svPseudospectrum w ε) z₀ ∩ P.eigenvalues).Nonempty := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · have hz₀' := hz₀; rw [P.mem_svPseudospectrum_iff, zero_mul] at hz₀'
    exact ⟨z₀, mem_connectedComponentIn hz₀, (P.mem_eigenvalues_iff z₀).mpr <|
      (minSingularValue_eq_zero_iff_det_eq_zero hn _).mp
        (le_antisymm hz₀' (P.eval z₀).minSingularValue_nonneg)⟩
  by_contra hdisj; rw [Set.not_nonempty_iff_eq_empty] at hdisj
  obtain ⟨U, hU_open, hU_bdd, hz₀_U, hfrU_disj_S, hclU_disj_eig⟩ :=
    clopen_enclosure_disjoint_eigenvalues P w ε hz₀ hbdd hdisj
  obtain ⟨ΔM, ΔC, ΔK, hnorm_Δ, hdet_Δ⟩ :=
    (P.mem_pseudospectrum_iff_svPseudospectrum hn w hε z₀).mpr hz₀
  let Q : ℝ → ℂ → ℂ := fun t z ↦
    (P.eval z + (t : ℂ) • (((w.wm : ℂ) * z ^ 2) • ΔM + ((w.wc : ℂ) * z) • ΔC +
      (w.wk : ℂ) • ΔK)).det
  have hQ_cont : Continuous (fun p : ℝ × ℂ ↦ Q p.1 p.2) :=
    Continuous.matrix_det (continuous_matrix fun i j ↦ by
      simp only [P.eval_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop)
  have hQ_fr_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ frontier U, Q t z ≠ 0 := fun t ht z hzfr hQz ↦ by
    have hsmul : horizBlock3 ((t : ℂ) • ΔM) ((t : ℂ) • ΔC) ((t : ℂ) • ΔK) =
        (t : ℂ) • horizBlock3 ΔM ΔC ΔK := by ext i ⟨b, j⟩; fin_cases b <;> rfl
    have hnorm_t : ‖horizBlock3 ((t : ℂ) • ΔM) ((t : ℂ) • ΔC) ((t : ℂ) • ΔK)‖ ≤ ε := by
      rw [hsmul, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hnorm_Δ
    have hdet_t : (P.eval z + ((w.wm : ℂ) * z ^ 2) • ((t : ℂ) • ΔM) +
        ((w.wc : ℂ) * z) • ((t : ℂ) • ΔC) + (w.wk : ℂ) • ((t : ℂ) • ΔK)).det = 0 := by
      convert hQz using 2; ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    exact hfrU_disj_S.notMem_of_mem_left hzfr
      ((P.mem_pseudospectrum_iff_svPseudospectrum hn w hε z).mp ⟨_, _, _, hnorm_t, hdet_t⟩)
  let T : Set (↥(Set.Icc (0 : ℝ) 1)) := { t | ∃ z ∈ U, Q t.1 z = 0 }
  have hT_ne : T.Nonempty := ⟨⟨1, zero_le_one, le_rfl⟩, z₀, hz₀_U, by
    convert hdet_Δ using 2; ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul]; ring⟩
  have hT_closed : IsClosed T := by
    have hcomp_prod :=
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hU_bdd.isCompact_closure).inter_right
        ((isClosed_singleton (x := (0 : ℂ))).preimage hQ_cont)
    have hpre : T = (Subtype.val : ↥(Set.Icc (0 : ℝ) 1) → ℝ) ⁻¹'
        (Prod.fst '' ((Set.Icc (0 : ℝ) 1 ×ˢ closure U) ∩ { p : ℝ × ℂ | Q p.1 p.2 = 0 })) := by
      ext ⟨t, ht⟩
      simp only [T, Set.mem_preimage, Set.mem_image, Set.mem_inter_iff, Set.mem_prod,
        Set.mem_ofPred_eq, Prod.exists]
      refine ⟨fun ⟨z, hzU, hQz⟩ ↦ ⟨t, z, ⟨⟨ht, subset_closure hzU⟩, hQz⟩, rfl⟩,
        fun ⟨t', z, ⟨⟨ht', hzc⟩, hQz⟩, hteq⟩ ↦ ?_⟩
      have hzc' : z ∈ U ∪ frontier U := closure_eq_self_union_frontier (s := U) ▸ hzc
      exact ⟨z, hzc'.elim id fun hzfr ↦ absurd hQz (hQ_fr_ne t' ht' z hzfr), hteq ▸ hQz⟩
    rw [hpre]; exact (hcomp_prod.image continuous_fst).isClosed.preimage continuous_subtype_val
  have hT_open : IsOpen T := by
    rw [isOpen_iff_mem_nhds]; rintro ⟨t₀, ht₀⟩ ⟨z₁, hz₁U, hQz₁⟩
    obtain ⟨Rᵤ, hRᵤ⟩ := hU_bdd.subset_ball z₁
    let V₁ := connectedComponentIn U z₁
    have hV₁_open : IsOpen V₁ := hU_open.connectedComponentIn
    have hV₁_ne_univ : V₁ ≠ Set.univ := fun huniv ↦ by
      have hbd := mem_ball_iff_norm.mp
        (hRᵤ (connectedComponentIn_subset U z₁ (huniv ▸ Set.mem_univ (z₁ + (Rᵤ + 1 : ℝ)))))
      have hRᵤ_pos : 0 < Rᵤ := pos_of_mem_ball (hRᵤ hz₁U)
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hbd
      linarith
    have hfrV₁_ne : (frontier V₁).Nonempty := by
      rw [Set.nonempty_iff_ne_empty, Ne, frontier_eq_empty_iff]
      exact not_or.mpr ⟨Set.Nonempty.ne_empty ⟨z₁, mem_connectedComponentIn hz₁U⟩, hV₁_ne_univ⟩
    have hfrV₁_sub : frontier V₁ ⊆ frontier U := fun w hw ↦ by
      refine ⟨closure_mono (connectedComponentIn_subset U z₁) hw.1, ?_⟩
      rw [hU_open.interior_eq]; intro hwU
      obtain ⟨u, huw, huz⟩ := _root_.mem_closure_iff.mp hw.1 (connectedComponentIn U w)
        hU_open.connectedComponentIn (mem_connectedComponentIn hwU)
      dsimp [V₁] at huz
      have hV_eq : connectedComponentIn U w = V₁ :=
        (connectedComponentIn_eq huw).trans (connectedComponentIn_eq huz).symm
      exact hw.2 (by rw [hV₁_open.interior_eq, ← hV_eq]; exact mem_connectedComponentIn hwU)
    obtain ⟨w₁, hw₁⟩ := hfrV₁_ne
    obtain ⟨w₂, hw₂_ne, hw₂V₁⟩ := _root_.mem_closure_iff.mp hw₁.1 _
      (isOpen_ne.preimage (hQ_cont.comp (continuous_const.prodMk continuous_id)))
      (hQ_fr_ne t₀ ht₀ w₁ (hfrV₁_sub hw₁))
    have hev : ∀ᶠ z in 𝓝[≠] z₁, Q t₀ z ≠ 0 := by
      rcases ((analyticOnNhd_det_perturb P ΔM ΔC ΔK w (t₀ : ℂ)) z₁
          (Set.mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
      · have han := (analyticOnNhd_det_perturb P ΔM ΔC ΔK w (t₀ : ℂ)).mono (Set.subset_univ V₁)
        exact absurd (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          isPreconnected_connectedComponentIn (mem_connectedComponentIn hz₁U) hzero hw₂V₁) hw₂_ne
      · exact hne
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
    obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.isOpen_iff.mp hV₁_open z₁ (mem_connectedComponentIn hz₁U)
    let r := min (r₁ / 2) (r₂ / 2)
    have hr_pos : 0 < r := lt_min (half_pos hr₁_pos) (half_pos hr₂_pos)
    have hcb_sub : Metric.closedBall z₁ r ⊆ V₁ :=
      (Metric.closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hr₂_pos))).trans hr₂
    have hs_ne : ∀ z ∈ Metric.sphere z₁ r, Q t₀ z ≠ 0 := fun z hz ↦
      hr₁ ((mem_sphere.mp hz).symm ▸ (min_le_left _ _).trans_lt (half_lt_self hr₁_pos))
        (ne_of_mem_sphere hz hr_pos.ne')
    obtain ⟨z_min, hz_min, hmin⟩ := (isCompact_sphere z₁ r).exists_isMinOn
      ⟨z₁ + (r : ℂ), by simp [mem_sphere_iff_norm, Complex.norm_real, abs_of_nonneg hr_pos.le]⟩
      (hQ_cont.comp (continuous_const.prodMk continuous_id)).norm.continuousOn
    set m := ‖Q t₀ z_min‖
    have hm_pos : 0 < m := norm_pos_iff.mpr (hs_ne z_min hz_min)
    have htube : ∀ᶠ t in 𝓝 t₀, ∀ z ∈ Metric.sphere z₁ r, ‖Q t z - Q t₀ z‖ < m :=
      (isCompact_sphere z₁ r).eventually_forall_of_forall_eventually fun z _ ↦
        ((hQ_cont.sub (hQ_cont.comp (continuous_const.prodMk continuous_snd))).continuousAt
          (x := (t₀, z))).norm.eventually_lt continuousAt_const (by simpa using hm_pos)
    obtain ⟨Vt, hVt_sub, hVt_open, ht₀_Vt⟩ := _root_.eventually_nhds_iff.mp htube
    rw [_root_.mem_nhds_iff]
    refine ⟨Subtype.val ⁻¹' Vt, fun ⟨t, _⟩ hmt ↦ ?_,
      hVt_open.preimage continuous_subtype_val, ht₀_Vt⟩
    obtain ⟨z', hz', hQz'⟩ := (TauCeti.rouche_exists_eq_zero_iff
      ((analyticOnNhd_det_perturb P ΔM ΔC ΔK w (t₀ : ℂ)).mono (Set.subset_univ _))
      ((analyticOnNhd_det_perturb P ΔM ΔC ΔK w (t : ℂ)).mono (Set.subset_univ _))
      fun z hz ↦ by
        have hlt := (hVt_sub t hmt z hz).trans_le (hmin hz)
        dsimp only [Function.comp_def] at hlt; rwa [norm_sub_rev] at hlt).mp
      ⟨z₁, mem_ball_self hr_pos, hQz₁⟩
    exact ⟨z', connectedComponentIn_subset U z₁ (hcb_sub (ball_subset_closedBall hz')), hQz'⟩
  have : PreconnectedSpace ↥(Set.Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨z, hzU, hQz0⟩ := (IsClopen.eq_univ ⟨hT_closed, hT_open⟩ hT_ne) ▸
    Set.mem_univ (⟨0, le_rfl, zero_le_one⟩ : ↥(Set.Icc (0 : ℝ) 1))
  exact hclU_disj_eig.notMem_of_mem_left (subset_closure hzU) (by simpa [Q] using hQz0)

end ConnectedComponentEigenvalues

/-! ### 3. Naive vs. root-split Algorithm 1 (`alg:criss-cross`) and $2 \times 2$ counterexample -/

section AlgorithmsAndCounterexample

/-- Midpoints of the maximal connected intervals of `P.vertSlice w ε x`. -/
def RectQuadraticMatrixPoly.naiveVertMidpoints {m n : ℕ} (P : RectQuadraticMatrixPoly m n)
    (w : PerturbWeights) (ε x : ℝ) : Set ℝ :=
  { mid : ℝ | ∃ y ∈ P.vertSlice w ε x,
    mid = (sInf (connectedComponentIn (P.vertSlice w ε x) y) +
      sSup (connectedComponentIn (P.vertSlice w ε x) y)) / 2 }

/-- One step of the naive maximal-connected-interval Algorithm 1. -/
def RectQuadraticMatrixPoly.naiveCrissCrossStep {m n : ℕ} (P : RectQuadraticMatrixPoly m n)
    (w : PerturbWeights) (ε x : ℝ) : ℝ :=
  sSup (insert x
    { r : ℝ | ∃ mid ∈ P.naiveVertMidpoints w ε x, ∃ z ∈ P.horizSlice w ε mid, r = z.re })

/-- Iterates of the naive maximal-connected-interval Algorithm 1 starting from `x₀`. -/
def RectQuadraticMatrixPoly.naiveCrissCrossSeq {m n : ℕ} (P : RectQuadraticMatrixPoly m n)
    (w : PerturbWeights) (ε x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | k + 1 => P.naiveCrissCrossStep w ε (P.naiveCrissCrossSeq w ε x₀ k)

/-- Boundary roots of `P.vertSlice w ε x`, where
$\sigma_{\min}(P(x + i y)) = \epsilon p_w(|x + i y|)$. -/
def RectQuadraticMatrixPoly.vertSliceBoundary {m n : ℕ} (P : RectQuadraticMatrixPoly m n)
    (w : PerturbWeights) (ε x : ℝ) : Set ℝ :=
  { y : ℝ | (P.eval ((x : ℂ) + (y : ℂ) * I)).minSingularValue =
    ε * w.scalingFun ‖(x : ℂ) + (y : ℂ) * I‖ }

/-- Repaired root-split vertical-interval midpoints (`alg:criss-cross`): splits `vertSlice` at all
boundary roots (`finite_vertSlice_boundary`) so every non-degenerate subinterval `(a, b)` has
midpoint `(a + b) / 2` strictly in the interior of `vertSlice`. -/
def RectQuadraticMatrixPoly.rootSplitMidpoints {m n : ℕ} (P : RectQuadraticMatrixPoly m n)
    (w : PerturbWeights) (ε x : ℝ) : Set ℝ :=
  { mid : ℝ | ∃ a b : ℝ, a < b ∧ a ∈ P.vertSliceBoundary w ε x ∧ b ∈ P.vertSliceBoundary w ε x ∧
    Set.Icc a b ⊆ P.vertSlice w ε x ∧ Disjoint (Set.Ioo a b) (P.vertSliceBoundary w ε x) ∧
    mid = (a + b) / 2 }

/-- Every root-split midpoint satisfies $\sigma_{\min}(P(x + i\,\mathrm{mid})) <
\epsilon p_w(|x + i\,\mathrm{mid}|)$. -/
theorem RectQuadraticMatrixPoly.gap_neg_of_mem_rootSplitMidpoints {m n : ℕ}
    {P : RectQuadraticMatrixPoly m n} {w : PerturbWeights} {ε x mid : ℝ}
    (hmid : mid ∈ P.rootSplitMidpoints w ε x) :
    P.pseudospectrumGap w ε ((x : ℂ) + (mid : ℂ) * I) < 0 := by
  obtain ⟨a, b, _, _, _, hIcc, hdisj, rfl⟩ := hmid
  have hm_Ioo : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  exact lt_of_le_of_ne
    ((P.mem_svPseudospectrum_iff_gap_nonpos w ε _).mp (hIcc (Ioo_subset_Icc_self hm_Ioo)))
    fun h0 ↦ hdisj.notMem_of_mem_left hm_Ioo (sub_eq_zero.mp h0)

/-- One iteration of the repaired root-split Algorithm 1 (`alg:criss-cross`). -/
def RectQuadraticMatrixPoly.crissCrossStep {m n : ℕ} (P : RectQuadraticMatrixPoly m n)
    (w : PerturbWeights) (ε x : ℝ) : ℝ :=
  sSup (insert x
    { r : ℝ | ∃ mid ∈ P.rootSplitMidpoints w ε x, ∃ z ∈ P.horizSlice w ε mid, r = z.re })

/-- Iterates $\{x^{(k)}\}$ of the repaired root-split Algorithm 1 (`alg:criss-cross`). -/
def RectQuadraticMatrixPoly.crissCrossSeq {m n : ℕ} (P : RectQuadraticMatrixPoly m n)
    (w : PerturbWeights) (ε x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | k + 1 => P.crissCrossStep w ε (P.crissCrossSeq w ε x₀ k)

/-- Under boundedness of $\Lambda_\epsilon(P)$, `x ≤ P.crissCrossStep w ε x`. -/
theorem RectQuadraticMatrixPoly.le_crissCrossStep {m n : ℕ} (P : RectQuadraticMatrixPoly m n)
    (w : PerturbWeights) (ε x : ℝ) (hbdd : Bornology.IsBounded (P.svPseudospectrum w ε)) :
    x ≤ P.crissCrossStep w ε x :=
  le_csSup (bddAbove_crissCrossSet P w ε x hbdd (P.rootSplitMidpoints w ε)) (Set.mem_insert _ _)

/-- Strict advance `x < P.crissCrossStep w ε x` when `rootSplitMidpoints` is nonempty. -/
theorem RectQuadraticMatrixPoly.lt_crissCrossStep_of_nonempty {m n : ℕ}
    (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights) (ε x : ℝ)
    (hbdd : Bornology.IsBounded (P.svPseudospectrum w ε))
    (hne : (P.rootSplitMidpoints w ε x).Nonempty) :
    x < P.crissCrossStep w ε x := by
  obtain ⟨mid, hmid⟩ := hne
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.eventually_nhds_iff.mp
    (((P.continuous_pseudospectrumGap w ε).comp
      (Complex.continuous_ofReal.add continuous_const)).continuousAt.eventually_lt
      continuousAt_const (P.gap_neg_of_mem_rootSplitMidpoints hmid))
  have hz_hor : ((x + δ / 2 : ℝ) : ℂ) + (mid : ℂ) * I ∈ P.horizSlice w ε mid :=
    ⟨(P.mem_svPseudospectrum_iff_gap_nonpos w ε _).mpr (hδ_lt (half_mem_ball_real hδ)).le, by simp⟩
  exact lt_of_lt_of_le (lt_add_of_pos_right x (half_pos hδ))
    (le_csSup (bddAbove_crissCrossSet P w ε x hbdd (P.rootSplitMidpoints w ε))
      (Set.mem_insert_of_mem _ ⟨mid, hmid, _, hz_hor, by simp⟩))

/-- `P.crissCrossStep w ε x ≤ α_ε(P)` whenever `x ≤ α_ε(P)` and $\Lambda_\epsilon(P)$ is
bounded. -/
theorem RectQuadraticMatrixPoly.crissCrossStep_le_pseudospectralAbscissa {m n : ℕ}
    (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights) (ε x : ℝ)
    (hbdd : Bornology.IsBounded (P.svPseudospectrum w ε))
    (hx : x ≤ P.pseudospectralAbscissa w ε) :
    P.crissCrossStep w ε x ≤ P.pseudospectralAbscissa w ε := by
  have hcomp := Metric.isCompact_iff_isClosed_bounded.mpr ⟨P.isClosed_svPseudospectrum w ε, hbdd⟩
  refine csSup_le ⟨x, Set.mem_insert _ _⟩ fun r hr ↦ hr.elim (fun h0 ↦ h0 ▸ hx) ?_
  rintro ⟨_, _, z, hz, rfl⟩; exact re_le_pseudospectralAbscissa hcomp hz.1

/-- Every `y` with `gap(x, y) < 0` inside a bounded vertical slice lies in a root-split open
subinterval `(a, b)` with `(a + b) / 2 ∈ rootSplitMidpoints`. -/
theorem RectQuadraticMatrixPoly.exists_rootSplit_mem_of_gap_neg {m n : ℕ}
    {P : RectQuadraticMatrixPoly m n} {w : PerturbWeights} {ε x y : ℝ}
    (hbdd : Bornology.IsBounded (P.svPseudospectrum w ε))
    (hy : P.pseudospectrumGap w ε ((x : ℂ) + (y : ℂ) * I) < 0) :
    ∃ a b : ℝ, a < y ∧ y < b ∧ a ∈ P.vertSliceBoundary w ε x ∧ b ∈ P.vertSliceBoundary w ε x ∧
      Set.Icc a b ⊆ P.vertSlice w ε x ∧ Disjoint (Set.Ioo a b) (P.vertSliceBoundary w ε x) := by
  let U : Set ℝ := { t : ℝ | P.pseudospectrumGap w ε ((x : ℂ) + (t : ℂ) * I) < 0 }
  have hU_open : IsOpen U := isOpen_Iio.preimage ((P.continuous_pseudospectrumGap w ε).comp
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
  have hU_sub : U ⊆ P.vertSlice w ε x := fun t ht ↦
    (P.mem_svPseudospectrum_iff_gap_nonpos w ε _).mpr ht.le
  let J := connectedComponentIn U y
  have hJ_bdd : Bornology.IsBounded J :=
    ((P.isBounded_vertSlice w ε x hbdd).subset hU_sub).subset (connectedComponentIn_subset U y)
  let a := sInf J; let b := sSup J
  have hJ_eq : J = Set.Ioo a b := by
    refine Set.Subset.antisymm (fun t ht ↦ ?_) (IsConnected.Ioo_csInf_csSup_subset
      ⟨⟨y, mem_connectedComponentIn hy⟩, isPreconnected_connectedComponentIn⟩
      hJ_bdd.bddBelow hJ_bdd.bddAbove)
    obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.mp hU_open.connectedComponentIn t ht
    exact ⟨lt_of_le_of_lt
        (csInf_le hJ_bdd.bddBelow (hrt (sub_half_mem_ball_real hr))) (by linarith),
      lt_of_lt_of_le (by linarith) (le_csSup hJ_bdd.bddAbove (hrt (half_mem_ball_real hr)))⟩
  have hy_Ioo : y ∈ Set.Ioo a b := hJ_eq ▸ mem_connectedComponentIn hy
  have hIoo_sub_U : Set.Ioo a b ⊆ U := hJ_eq ▸ connectedComponentIn_subset U y
  have hIcc_sub : Set.Icc a b ⊆ P.vertSlice w ε x := by
    rw [← closure_Ioo (hy_Ioo.1.trans hy_Ioo.2).ne]
    exact closure_minimal (hIoo_sub_U.trans hU_sub) (P.isClosed_vertSlice w ε x)
  have ha_not_U : a ∉ U := fun haU ↦ by
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds haU)
    have hm_ball : min y (a + δ / 2) ∈ Metric.ball a δ := by
      rw [Metric.mem_ball, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (le_min hy_Ioo.1.le (by linarith)))]
      linarith [min_le_right y (a + δ / 2)]
    have hm_J : min y (a + δ / 2) ∈ J :=
      hJ_eq ▸ ⟨lt_min hy_Ioo.1 (by linarith), lt_of_le_of_lt (min_le_left _ _) hy_Ioo.2⟩
    have hsub := (connectedComponentIn_eq hm_J) ▸
      (convex_ball a δ).isPreconnected.subset_connectedComponentIn hm_ball hδU
    exact (hJ_eq ▸ hsub (mem_ball_self hδ) : a ∈ Set.Ioo a b).1.false
  have hb_not_U : b ∉ U := fun hbU ↦ by
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds hbU)
    have hm_ball : max y (b - δ / 2) ∈ Metric.ball b δ := by
      rw [Metric.mem_ball, Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr (max_le hy_Ioo.2.le (by linarith)))]
      linarith [le_max_right y (b - δ / 2)]
    have hm_J : max y (b - δ / 2) ∈ J :=
      hJ_eq ▸ ⟨lt_of_lt_of_le hy_Ioo.1 (le_max_left _ _), max_lt hy_Ioo.2 (by linarith)⟩
    have hsub := (connectedComponentIn_eq hm_J) ▸
      (convex_ball b δ).isPreconnected.subset_connectedComponentIn hm_ball hδU
    exact (hJ_eq ▸ hsub (mem_ball_self hδ) : b ∈ Set.Ioo a b).2.false
  refine ⟨a, b, hy_Ioo.1, hy_Ioo.2, ?_, ?_, hIcc_sub, Set.disjoint_left.mpr fun t ht htb ↦ ?_⟩
  · exact sub_eq_zero.mp (le_antisymm ((P.mem_svPseudospectrum_iff_gap_nonpos w ε _).mp
      (hIcc_sub ⟨le_rfl, (hy_Ioo.1.trans hy_Ioo.2).le⟩)) (not_lt.mp ha_not_U))
  · exact sub_eq_zero.mp (le_antisymm ((P.mem_svPseudospectrum_iff_gap_nonpos w ε _).mp
      (hIcc_sub ⟨(hy_Ioo.1.trans hy_Ioo.2).le, le_rfl⟩)) (not_lt.mp hb_not_U))
  · exact (hIoo_sub_U ht).ne (sub_eq_zero.mpr htb)

private theorem minSingularValue_diagonal_two (d : Fin 2 → ℂ) :
    (Matrix.diagonal d).minSingularValue = min ‖d 0‖ ‖d 1‖ := by
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  have hlin : (Matrix.diagonal d).toEuclideanLin =
      Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal d) :=
    congrArg (fun f ↦ f (Matrix.diagonal d)) Matrix.toEuclideanLin_eq_toLin_orthonormal
  rw [Matrix.minSingularValue_def, hlin, Fintype.card_fin]
  by_cases h01 : ‖d 1‖ ≤ ‖d 0‖
  · have hanti : Antitone fun k : Fin 2 ↦ ‖d (Equiv.refl (Fin 2) k)‖ := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all
    rw [Matrix.singularValues_toLin_diagonal e d (Equiv.refl (Fin 2)) hanti ⟨1, by decide⟩]
    exact (min_eq_right h01).symm
  · have hanti : Antitone fun k : Fin 2 ↦ ‖d (Equiv.swap 0 1 k)‖ := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [le_of_not_ge h01]
    rw [Matrix.singularValues_toLin_diagonal e d (Equiv.swap 0 1) hanti ⟨1, by decide⟩]
    simp [min_eq_left (le_of_not_ge h01)]

/-- The $2 \times 2$ counterexample $P(\lambda) = \mathrm{diag}((\lambda - i/2)(\lambda + 1),
(\lambda + i/2)(\lambda + 1))$ from Section 2.1. -/
def counterexamplePoly : QuadraticMatrixPoly 2 where
  M := 1
  C := Matrix.diagonal ![1 - I / 2, 1 + I / 2]
  K := Matrix.diagonal ![-I / 2, I / 2]

/-- Unit perturbation weights `(1, 1, 1)` used in the $2 \times 2$ counterexample. -/
def counterexampleWeights : PerturbWeights where
  wm := 1; wc := 1; wk := 1
  wm_nonneg := zero_le_one; wc_nonneg := zero_le_one; wk_nonneg := zero_le_one

private theorem counterexamplePoly_eval (z : ℂ) :
    counterexamplePoly.eval z =
      Matrix.diagonal ![(z - I / 2) * (z + 1), (z + I / 2) * (z + 1)] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [counterexamplePoly, RectQuadraticMatrixPoly.eval_def] <;> ring

private theorem counterexampleWeights_scalingFun (x y : ℝ) :
    counterexampleWeights.scalingFun ‖(x : ℂ) + (y : ℂ) * I‖ =
      Real.sqrt ((x ^ 2 + y ^ 2) ^ 2 + (x ^ 2 + y ^ 2) + 1) := by
  rw [norm_real_add_mul_I, PerturbWeights.scalingFun_def, PerturbWeights.scalingSq_def,
    Real.sq_sqrt (by positivity)]
  simp only [counterexampleWeights, one_pow, one_mul]
  rw [show Real.sqrt (x ^ 2 + y ^ 2) ^ 4 = (Real.sqrt (x ^ 2 + y ^ 2) ^ 2) ^ 2 by ring,
    Real.sq_sqrt (by positivity)]

private theorem counterexamplePoly_minSingularValue (x y : ℝ) :
    (counterexamplePoly.eval ((x : ℂ) + (y : ℂ) * I)).minSingularValue =
      min (Real.sqrt (x ^ 2 + (y - 1 / 2) ^ 2)) (Real.sqrt (x ^ 2 + (y + 1 / 2) ^ 2)) *
        Real.sqrt ((x + 1) ^ 2 + y ^ 2) := by
  rw [counterexamplePoly_eval, minSingularValue_diagonal_two]
  have hfac : ∀ s : ℝ, ‖((x : ℂ) + (y : ℂ) * I + (s : ℂ) * I) * ((x : ℂ) + (y : ℂ) * I + 1)‖ =
      Real.sqrt (x ^ 2 + (y + s) ^ 2) * Real.sqrt ((x + 1) ^ 2 + y ^ 2) := fun s ↦ by
    rw [show ((x : ℂ) + (y : ℂ) * I + (s : ℂ) * I) = (x : ℂ) + ((y + s : ℝ) : ℂ) * I by
        push_cast; ring,
      show ((x : ℂ) + (y : ℂ) * I + 1) = ((x + 1 : ℝ) : ℂ) + (y : ℂ) * I by push_cast; ring,
      norm_mul, norm_real_add_mul_I, norm_real_add_mul_I]
  have h1 : ‖((x : ℂ) + (y : ℂ) * I - I / 2) * ((x : ℂ) + (y : ℂ) * I + 1)‖ =
      Real.sqrt (x ^ 2 + (y - 1 / 2) ^ 2) * Real.sqrt ((x + 1) ^ 2 + y ^ 2) := by
    rw [show (x : ℂ) + (y : ℂ) * I - I / 2 = (x : ℂ) + (y : ℂ) * I + ((-1 / 2 : ℝ) : ℂ) * I by
      push_cast; ring, hfac, show y + (-1 / 2 : ℝ) = y - 1 / 2 by ring]
  have h2 : ‖((x : ℂ) + (y : ℂ) * I + I / 2) * ((x : ℂ) + (y : ℂ) * I + 1)‖ =
      Real.sqrt (x ^ 2 + (y + 1 / 2) ^ 2) * Real.sqrt ((x + 1) ^ 2 + y ^ 2) := by
    rw [show (x : ℂ) + (y : ℂ) * I + I / 2 = (x : ℂ) + (y : ℂ) * I + ((1 / 2 : ℝ) : ℂ) * I by
      push_cast; ring, hfac]
  exact (congrArg₂ min h1 h2).trans (min_mul_of_nonneg _ _ (Real.sqrt_nonneg _)).symm

/-- `counterexamplePoly` has bounded $\epsilon$-pseudospectrum for $\epsilon = 1/2$ and
spectral abscissa $\alpha(P) = 0$. -/
theorem counterexamplePoly_bounded_and_spectralAbscissa :
    Bornology.IsBounded (counterexamplePoly.svPseudospectrum counterexampleWeights (1 / 2)) ∧
      counterexamplePoly.spectralAbscissa = 0 := by
  refine ⟨counterexamplePoly.isBounded_svPseudospectrum_of_lt_minSingularValue _ (by norm_num)
      ?_, ?_⟩
  · have hM : counterexamplePoly.M = Matrix.diagonal ![1, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [counterexamplePoly]
    rw [hM, minSingularValue_diagonal_two]; norm_num [counterexampleWeights]
  · have heig : counterexamplePoly.eigenvalues = {I / 2, -I / 2, -1} := by
      ext z; rw [counterexamplePoly.mem_eigenvalues_iff, counterexamplePoly_eval,
        Matrix.det_diagonal]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_eq_zero,
        sub_eq_zero, add_eq_zero_iff_eq_neg, neg_div, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [counterexamplePoly.spectralAbscissa_def, heig,
      show Complex.re '' ({I / 2, -I / 2, -1} : Set ℂ) = {0, -1} by ext x; simp [or_comm]]
    exact le_antisymm (csSup_le (by simp) fun x hx ↦ by rcases hx with rfl | rfl <;> norm_num)
      (le_csSup ⟨0, fun x hx ↦ by rcases hx with rfl | rfl <;> norm_num⟩ (by simp))

private theorem counterexample_q_strictAnti :
    StrictAnti (fun u : ℝ ↦ 1 - u + u ^ 2 - (3 / 4 : ℝ) * u ^ 3) := fun a b hab ↦ by
  have hpos : 0 < 3 * (a - 4 / 9) ^ 2 + 3 * (a - 4 / 9) * (b - 4 / 9) +
      3 * (b - 4 / 9) ^ 2 + 20 / 9 :=
    by nlinarith [sq_nonneg ((a - 4 / 9) + (b - 4 / 9) / 2), sq_nonneg (b - 4 / 9)]
  have hid : (1 - a + a ^ 2 - (3 / 4 : ℝ) * a ^ 3) - (1 - b + b ^ 2 - (3 / 4 : ℝ) * b ^ 3) =
      (b - a) / 4 * (3 * (a - 4 / 9) ^ 2 + 3 * (a - 4 / 9) * (b - 4 / 9) +
      3 * (b - 4 / 9) ^ 2 + 20 / 9) := by ring
  linarith [mul_pos (div_pos (sub_pos.mpr hab) (by norm_num : (0 : ℝ) < 4)) hpos]

private lemma counterexample_vertSlice_zero_eq :
    ∃ y₀ : ℝ, 1 < y₀ ∧
      counterexamplePoly.vertSlice counterexampleWeights (1 / 2) 0 = Set.Icc (-y₀) y₀ := by
  let q : ℝ → ℝ := fun u ↦ 1 - u + u ^ 2 - (3 / 4 : ℝ) * u ^ 3
  obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ := intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 2)
    (by fun_prop : ContinuousOn q (Set.Icc 1 2))
    (⟨by dsimp [q]; norm_num, by dsimp [q]; norm_num⟩ : (0 : ℝ) ∈ Set.Icc (q 2) (q 1))
  have hy₀_pos : 1 < y₀ := lt_of_le_of_ne hy₀_mem.1 fun h ↦ by
    rw [← h] at hy₀_eq; dsimp [q] at hy₀_eq; norm_num at hy₀_eq
  refine ⟨y₀, hy₀_pos, Set.ext fun y ↦ ?_⟩
  rw [counterexamplePoly.mem_vertSlice_iff, RectQuadraticMatrixPoly.mem_svPseudospectrum_iff,
    counterexamplePoly_minSingularValue 0 y, counterexampleWeights_scalingFun 0 y,
    Set.mem_Icc, ← abs_le]
  have hmin_rt : min (Real.sqrt (0 ^ 2 + (y - 1 / 2) ^ 2)) (Real.sqrt (0 ^ 2 + (y + 1 / 2) ^ 2)) =
      |(|y| - 1 / 2)| := by
    rw [zero_pow two_ne_zero, zero_add, zero_add, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]
    rcases le_or_gt 0 y with hy | hy
    · have hle : |y - 1 / 2| ≤ |y + 1 / 2| := sq_le_sq.mp (by nlinarith)
      rw [min_eq_left hle, abs_of_nonneg hy]
    · have hle : |y + 1 / 2| ≤ |y - 1 / 2| := sq_le_sq.mp (by nlinarith)
      rw [min_eq_right hle, abs_of_neg hy, show -y - 1 / 2 = -(y + 1 / 2) by ring, abs_neg]
  rw [hmin_rt, zero_pow two_ne_zero, zero_add, zero_add, one_pow, add_comm 1 (y ^ 2),
    ← sq_le_sq₀ (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)), mul_pow, mul_pow, sq_abs,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hsq_id : (1 / 2 : ℝ) ^ 2 * ((y ^ 2) ^ 2 + y ^ 2 + 1) - (|y| - 1 / 2) ^ 2 * (y ^ 2 + 1) =
      |y| * q |y| := by
    have hy4 : |y| ^ 4 = (y ^ 2) ^ 2 := by rw [← sq_abs y]; ring
    dsimp [q]; nlinarith [sq_abs y]
  rw [← sub_nonneg, hsq_id]
  rcases eq_or_lt_of_le (abs_nonneg y) with hy0 | hy_pos
  · rw [← hy0, zero_mul]; exact ⟨fun _ ↦ by linarith, fun _ ↦ le_rfl⟩
  · rw [mul_nonneg_iff_of_pos_left hy_pos, ← hy₀_eq]
    exact ⟨fun hle ↦ not_lt.mp fun hgt ↦ hle.not_gt (counterexample_q_strictAnti hgt),
      fun hle ↦ counterexample_q_strictAnti.antitone hle⟩

/-- On `counterexamplePoly` at $x^{(0)} = 0$, the naive maximal-connected-interval Algorithm 1
terminates immediately at `0 < 1/4 ≤ α_ε(P)`, whereas the root-split Algorithm 1 advances strictly
past `0`. -/
theorem naiveCrissCrossStep_counterexample_eq_zero :
    counterexamplePoly.naiveCrissCrossStep counterexampleWeights (1 / 2) 0 = 0 ∧
      1 / 4 ≤ counterexamplePoly.pseudospectralAbscissa counterexampleWeights (1 / 2) ∧
      0 < counterexamplePoly.crissCrossStep counterexampleWeights (1 / 2) 0 := by
  obtain ⟨y₀, hy₀_pos, hvert_eq⟩ := counterexample_vertSlice_zero_eq
  have hcc : ∀ y ∈ Set.Icc (-y₀) y₀,
      connectedComponentIn (Set.Icc (-y₀) y₀) y = Set.Icc (-y₀) y₀ := fun y hy ↦
    Set.Subset.antisymm (connectedComponentIn_subset _ _)
      (isPreconnected_Icc.subset_connectedComponentIn hy Set.Subset.rfl)
  have hnaive_mids :
      counterexamplePoly.naiveVertMidpoints counterexampleWeights (1 / 2) 0 = {0} := by
    ext mid; constructor
    · rintro ⟨y, hy, rfl⟩; rw [hvert_eq] at hy ⊢
      rw [hcc y hy, csInf_Icc (by linarith), csSup_Icc (by linarith)]; norm_num
    · rintro rfl; refine ⟨0, hvert_eq.symm ▸ ⟨by linarith, by linarith⟩, ?_⟩
      rw [hvert_eq, hcc 0 ⟨by linarith, by linarith⟩, csInf_Icc (by linarith),
        csSup_Icc (by linarith)]; norm_num
  have hhoriz0 : ∀ z ∈ counterexamplePoly.horizSlice counterexampleWeights (1 / 2) 0, z.re ≤ 0 := by
    intro z ⟨hz_sv, hz_im⟩; by_contra hx_pos; push Not at hx_pos
    rw [show z = (z.re : ℂ) + ((0 : ℝ) : ℂ) * I from Complex.ext (by simp) (by simpa using hz_im),
      counterexamplePoly.mem_svPseudospectrum_iff, counterexamplePoly_minSingularValue z.re 0,
      counterexampleWeights_scalingFun z.re 0] at hz_sv
    have hmin_eq : min (Real.sqrt (z.re ^ 2 + (0 - 1 / 2 : ℝ) ^ 2))
        (Real.sqrt (z.re ^ 2 + (0 + 1 / 2 : ℝ) ^ 2)) = Real.sqrt (z.re ^ 2 + 1 / 4) := by
      norm_num
    rw [hmin_eq, zero_pow two_ne_zero, add_zero, add_zero, Real.sqrt_sq (by linarith)] at hz_sv
    have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (by linarith)) hz_sv 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    nlinarith [sq_nonneg z.re, sq_pos_iff.mpr hx_pos.ne']
  have hnaive_zero :
      counterexamplePoly.naiveCrissCrossStep counterexampleWeights (1 / 2) 0 = 0 := by
    rw [RectQuadraticMatrixPoly.naiveCrissCrossStep]
    refine le_antisymm (csSup_le ⟨0, Set.mem_insert _ _⟩ fun r hr ↦ hr.elim le_of_eq ?_)
      (le_csSup (bddAbove_crissCrossSet _ _ _ _ counterexamplePoly_bounded_and_spectralAbscissa.1 _)
        (Set.mem_insert _ _))
    rintro ⟨m, hm, z, hz, rfl⟩
    rw [hnaive_mids, Set.mem_singleton_iff] at hm; subst hm; exact hhoriz0 z hz
  have hquarter : ((1 / 4 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * I ∈
      counterexamplePoly.svPseudospectrum counterexampleWeights (1 / 2) := by
    rw [counterexamplePoly.mem_svPseudospectrum_iff, counterexamplePoly_minSingularValue (1 / 4)
      (1 / 2), counterexampleWeights_scalingFun (1 / 4) (1 / 2),
      show ((1 / 4 : ℝ) ^ 2 + (1 / 2) ^ 2) ^ 2 + ((1 / 4) ^ 2 + (1 / 2) ^ 2) + 1 =
        (19 / 16) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)).trans ?_
    rw [← Real.sqrt_mul (by positivity), Real.sqrt_le_iff]; constructor <;> norm_num
  have hquarter_le :
      1 / 4 ≤ counterexamplePoly.pseudospectralAbscissa counterexampleWeights (1 / 2) := by
    simpa using re_le_pseudospectralAbscissa (Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨counterexamplePoly.isClosed_svPseudospectrum _ _,
        counterexamplePoly_bounded_and_spectralAbscissa.1⟩) hquarter
  have hmid_step : 0 < counterexamplePoly.crissCrossStep counterexampleWeights (1 / 2) 0 := by
    have hgap_neg : counterexamplePoly.pseudospectrumGap counterexampleWeights (1 / 2)
        (((0 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * I) < 0 := by
      have h1_mem : (1 : ℝ) ∈ counterexamplePoly.vertSlice counterexampleWeights (1 / 2) 0 := by
        rw [hvert_eq]; exact ⟨by linarith, hy₀_pos.le⟩
      have h1_ne : counterexamplePoly.pseudospectrumGap counterexampleWeights (1 / 2)
          (((0 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * I) ≠ 0 := fun h0 ↦ by
        rw [counterexamplePoly.pseudospectrumGap_def, counterexamplePoly_minSingularValue 0 1,
          counterexampleWeights_scalingFun 0 1] at h0
        have hmin1 : min (Real.sqrt (0 ^ 2 + (1 - 1 / 2 : ℝ) ^ 2))
            (Real.sqrt (0 ^ 2 + (1 + 1 / 2 : ℝ) ^ 2)) = 1 / 2 := by
          rw [min_eq_left (Real.sqrt_le_sqrt (by norm_num)),
            show (0 : ℝ) ^ 2 + (1 - 1 / 2) ^ 2 = (1 / 2) ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
        have hlt1 : (1 / 2 : ℝ) * Real.sqrt ((0 + 1 : ℝ) ^ 2 + 1 ^ 2) <
            1 / 2 * Real.sqrt ((0 ^ 2 + 1 ^ 2) ^ 2 + (0 ^ 2 + 1 ^ 2) + 1) :=
          mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)) (by norm_num)
        rw [hmin1] at h0; exact hlt1.ne (sub_eq_zero.mp h0)
      exact lt_of_le_of_ne
        ((counterexamplePoly.mem_svPseudospectrum_iff_gap_nonpos _ _ _).mp h1_mem) h1_ne
    obtain ⟨a, b, _, _, ha, hb, hIcc, hdisj⟩ := counterexamplePoly.exists_rootSplit_mem_of_gap_neg
      counterexamplePoly_bounded_and_spectralAbscissa.1 hgap_neg
    exact counterexamplePoly.lt_crissCrossStep_of_nonempty counterexampleWeights (1 / 2) 0
      counterexamplePoly_bounded_and_spectralAbscissa.1
      ⟨(a + b) / 2, a, b, by linarith, ha, hb, hIcc, hdisj, rfl⟩
  exact ⟨hnaive_zero, hquarter_le, hmid_step⟩

end AlgorithmsAndCounterexample

/-! ### 4. Global convergence of the root-split Algorithm 1 -/

section GlobalConvergence

private lemma vertLine_rational_interpolant {n : ℕ} (hn : 0 < n) (P : QuadraticMatrixPoly n)
    (w : PerturbWeights) {ε : ℝ} (hε : 0 < ε) {zStar : ℂ}
    (hzStar_bd : (P.eval zStar).minSingularValue = ε * w.scalingFun ‖zStar‖)
    (hσ_pos : 0 < (P.eval zStar).minSingularValue) (hpw_pos : 0 < w.scalingFun ‖zStar‖)
    (hdetStar : (P.eval zStar).det ≠ 0) :
    ∃ N : Polynomial ℂ,
      N.eval zStar / (evalPolyMat P).det.eval zStar = -1 ∧
      ∀ z : ℂ, (P.eval z).det ≠ 0 →
        (P.eval z).minSingularValue * ‖N.eval z / (evalPolyMat P).det.eval z‖ ≤
          ε * w.scalingFun ‖z‖ := by
  obtain ⟨u, v, hu_norm, hv_norm, hAv, _⟩ :=
    exists_unit_singularVectors_minSingularValue hn le_rfl (P.eval zStar)
  set σStar := (P.eval zStar).minSingularValue; set pStar := w.scalingFun ‖zStar‖
  let D : Polynomial ℂ := (evalPolyMat P).det
  let qPoly : Polynomial ℂ := Polynomial.C (-((σStar / pStar ^ 2 : ℝ) : ℂ)) *
    (Polynomial.C ((w.wm : ℂ) ^ 2 * star zStar ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C ((w.wc : ℂ) ^ 2 * star zStar) * Polynomial.X + Polynomial.C ((w.wk : ℂ) ^ 2))
  let N : Polynomial ℂ := qPoly * ∑ i : Fin n, ∑ j : Fin n,
    Polynomial.C (star (v.ofLp i) * u.ofLp j) * (evalPolyMat P).adjugate i j
  have hq_norm : ∀ z : ℂ, ‖qPoly.eval z‖ ≤ ε * w.scalingFun ‖z‖ := fun z ↦ by
    have hcs : ((w.wm ^ 2 * ‖zStar‖ ^ 2 * ‖z‖ ^ 2 + w.wc ^ 2 * ‖zStar‖ * ‖z‖ + w.wk ^ 2) : ℝ) ^ 2 ≤
        (pStar * w.scalingFun ‖z‖) ^ 2 := by
      rw [mul_pow, w.scalingFun_sq, w.scalingFun_sq, PerturbWeights.scalingSq_def,
        PerturbWeights.scalingSq_def]
      nlinarith [sq_nonneg (w.wm * ‖zStar‖ ^ 2 * (w.wc * ‖z‖) - w.wc * ‖zStar‖ * (w.wm * ‖z‖ ^ 2)),
        sq_nonneg (w.wm * ‖zStar‖ ^ 2 * w.wk - w.wk * (w.wm * ‖z‖ ^ 2)),
        sq_nonneg (w.wc * ‖zStar‖ * w.wk - w.wk * (w.wc * ‖z‖))]
    have h1 : ‖(w.wm : ℂ) ^ 2 * star zStar ^ 2 * z ^ 2‖ = w.wm ^ 2 * ‖zStar‖ ^ 2 * ‖z‖ ^ 2 := by
      simp [Complex.norm_real, Real.norm_of_nonneg w.wm_nonneg]
    have h2 : ‖(w.wc : ℂ) ^ 2 * star zStar * z‖ = w.wc ^ 2 * ‖zStar‖ * ‖z‖ := by
      simp [Complex.norm_real, Real.norm_of_nonneg w.wc_nonneg]
    have h3 : ‖((w.wk : ℂ) ^ 2)‖ = w.wk ^ 2 := by
      simp [Complex.norm_real, Real.norm_of_nonneg w.wk_nonneg]
    have htri : ‖(w.wm : ℂ) ^ 2 * star zStar ^ 2 * z ^ 2 + (w.wc : ℂ) ^ 2 * star zStar * z +
        (w.wk : ℂ) ^ 2‖ ≤ pStar * w.scalingFun ‖z‖ :=
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add h1.le h2.le)) h3.le)).trans ((sq_le_sq₀
        (by positivity) (mul_nonneg hpw_pos.le (w.scalingFun_nonneg ‖z‖))).mp hcs)
    rw [show qPoly.eval z = -((σStar / pStar ^ 2 : ℝ) : ℂ) *
        ((w.wm : ℂ) ^ 2 * star zStar ^ 2 * z ^ 2 + (w.wc : ℂ) ^ 2 * star zStar * z +
        (w.wk : ℂ) ^ 2) by simp [qPoly],
      norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hσ_pos.le (sq_nonneg _))]
    calc σStar / pStar ^ 2 * ‖_‖ ≤ σStar / pStar ^ 2 * (pStar * w.scalingFun ‖z‖) :=
          mul_le_mul_of_nonneg_left htri (div_nonneg hσ_pos.le (sq_nonneg _))
      _ = ε * w.scalingFun ‖z‖ := by rw [hzStar_bd]; field_simp [hpw_pos.ne']
  have hND_eq : ∀ z : ℂ, (P.eval z).det ≠ 0 →
      N.eval z / D.eval z = qPoly.eval z * ⟪v, (P.eval z)⁻¹.toEuclideanLin u⟫_ℂ := fun z hdet ↦ by
    have hA_eq : (evalPolyMat P).map (Polynomial.eval z) = P.eval z := by
      ext i j; simp only [evalPolyMat, Matrix.map_apply, Matrix.of_apply, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, P.eval_def,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hadj : (evalPolyMat P).adjugate.map (Polynomial.eval z) = (P.eval z).adjugate := by
      rw [← hA_eq]; exact RingHom.map_adjugate (Polynomial.evalRingHom z) (evalPolyMat P)
    have hadj_ij (i j : Fin n) :
        ((evalPolyMat P).adjugate i j).eval z = (P.eval z).adjugate i j :=
      congr_arg (fun M ↦ M i j) hadj
    have hsum : (∑ i : Fin n, ∑ j : Fin n, star (v.ofLp i) * u.ofLp j * (P.eval z).adjugate i j) =
        (P.eval z).det * ⟪v, (P.eval z)⁻¹.toEuclideanLin u⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [Matrix.inv_def (P.eval z), Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hid : (P.eval z).det * ((P.eval z).det⁻¹ * (P.eval z).adjugate i j) =
          (P.eval z).adjugate i j := by rw [← mul_assoc, mul_inv_cancel₀ hdet, one_mul]
      calc star (v.ofLp i) * u.ofLp j * (P.eval z).adjugate i j
          = star (v.ofLp i) * ((P.eval z).det * ((P.eval z).det⁻¹ * (P.eval z).adjugate i j) *
            u.ofLp j) := by rw [hid]; ring
        _ = (P.eval z).det * (((P.eval z).det⁻¹ * (P.eval z).adjugate i j * u.ofLp j) *
            star (v.ofLp i)) := by ring
    simp only [N, Polynomial.eval_mul, Polynomial.eval_finsetSum, Polynomial.eval_C]
    simp_rw [hadj_ij]; rw [hsum, eval_det_evalPolyMat P z]; field_simp [hdet]
  refine ⟨N, ?_, fun z hdet ↦ ?_⟩
  · rw [hND_eq zStar hdetStar]
    have hzz : star zStar * zStar = ((‖zStar‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, ← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hp2 : (w.wm : ℂ) ^ 2 * star zStar ^ 2 * zStar ^ 2 + (w.wc : ℂ) ^ 2 * star zStar * zStar +
        (w.wk : ℂ) ^ 2 = ((pStar ^ 2 : ℝ) : ℂ) := by
      rw [w.scalingFun_sq, PerturbWeights.scalingSq_def]
      calc (w.wm : ℂ) ^ 2 * star zStar ^ 2 * zStar ^ 2 + (w.wc : ℂ) ^ 2 * star zStar * zStar +
            (w.wk : ℂ) ^ 2
          = (w.wm : ℂ) ^ 2 * (star zStar * zStar) ^ 2 +
            (w.wc : ℂ) ^ 2 * (star zStar * zStar) + (w.wk : ℂ) ^ 2 := by ring
        _ = ((w.wm ^ 2 * ‖zStar‖ ^ 4 + w.wc ^ 2 * ‖zStar‖ ^ 2 + w.wk ^ 2 : ℝ) : ℂ) := by
            rw [hzz]; push_cast; ring
    have hq_star : qPoly.eval zStar = -(σStar : ℂ) := by
      simp only [qPoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [hp2]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hpw_pos.ne']
    have hinv_u : (P.eval zStar)⁻¹.toEuclideanLin u = ((σStar⁻¹ : ℝ) : ℂ) • v := by
      have h1 : (P.eval zStar)⁻¹.toEuclideanLin ((P.eval zStar).toEuclideanLin v) = v := by
        apply WithLp.ofLp_injective 2
        change (P.eval zStar)⁻¹ *ᵥ ((P.eval zStar) *ᵥ v.ofLp) = v.ofLp
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetStar),
          Matrix.one_mulVec]
      rw [hAv, map_smul] at h1
      calc (P.eval zStar)⁻¹.toEuclideanLin u
          = ((σStar⁻¹ : ℝ) : ℂ) • ((σStar : ℂ) • (P.eval zStar)⁻¹.toEuclideanLin u) := by
            rw [smul_smul]; push_cast
            rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hσ_pos.ne'), one_smul]
        _ = ((σStar⁻¹ : ℝ) : ℂ) • v := by rw [h1]
    have hvv : ⟪v, v⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hv_norm]
    rw [hq_star, hinv_u, inner_smul_right, hvv, mul_one]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hσ_pos.ne']
  · rw [hND_eq z hdet, norm_mul]
    have hcs : ‖⟪v, (P.eval z)⁻¹.toEuclideanLin u⟫_ℂ‖ ≤ ‖(P.eval z)⁻¹.toEuclideanLin u‖ := by
      simpa [hv_norm] using norm_inner_le_norm v ((P.eval z)⁻¹.toEuclideanLin u)
    have hAu : (P.eval z).toEuclideanLin ((P.eval z)⁻¹.toEuclideanLin u) = u := by
      apply WithLp.ofLp_injective 2
      change (P.eval z) *ᵥ ((P.eval z)⁻¹ *ᵥ u.ofLp) = u.ofLp
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec]
    have hmin_le : (P.eval z).minSingularValue * ‖(P.eval z)⁻¹.toEuclideanLin u‖ ≤ 1 := by
      simpa [hAu, hu_norm] using
        (P.eval z).minSingularValue_mul_norm_le ((P.eval z)⁻¹.toEuclideanLin u)
    calc (P.eval z).minSingularValue * (‖qPoly.eval z‖ * ‖⟪v, (P.eval z)⁻¹.toEuclideanLin u⟫_ℂ‖)
        = ‖qPoly.eval z‖ * ((P.eval z).minSingularValue *
            ‖⟪v, (P.eval z)⁻¹.toEuclideanLin u⟫_ℂ‖) := by ring
      _ ≤ (ε * w.scalingFun ‖z‖) * 1 := mul_le_mul (hq_norm z)
          ((mul_le_mul_of_nonneg_left hcs (P.eval z).minSingularValue_nonneg).trans hmin_le)
          (mul_nonneg (P.eval z).minSingularValue_nonneg (norm_nonneg _))
          (mul_nonneg hε.le (w.scalingFun_nonneg _))
      _ = ε * w.scalingFun ‖z‖ := mul_one _

private lemma cancelled_rational_interpolant (N D : Polynomial ℂ) (hN_ne : N ≠ 0) (hD_ne : D ≠ 0)
    (x : ℝ) (hD_gt : ∀ z : ℂ, x < z.re → D.eval z ≠ 0)
    (hline : ∀ y : ℝ, (x ≠ 0 ∨ y ≠ 0) →
      D.eval ((x : ℂ) + (y : ℂ) * I) ≠ 0 ∧
      ‖N.eval ((x : ℂ) + (y : ℂ) * I) / D.eval ((x : ℂ) + (y : ℂ) * I)‖ ≤ 1) :
    ∃ f₁ : ℂ → ℂ,
      (∀ z : ℂ, x ≤ z.re → DifferentiableAt ℂ f₁ z) ∧
      (∀ y : ℝ, ‖f₁ ((x : ℂ) + (y : ℂ) * I)‖ ≤ 1) ∧
      (∀ z : ℂ, z ≠ 0 → f₁ z = N.eval z / D.eval z) ∧
      (∀ zStar : ℂ, x < zStar.re → N.eval zStar / D.eval zStar = -1 → ‖f₁ zStar‖ = 1) := by
  let k := min (N.rootMultiplicity 0) (D.rootMultiplicity 0)
  obtain ⟨N₁, hN₁⟩ : Polynomial.X ^ k ∣ N :=
    (pow_dvd_pow Polynomial.X (min_le_left _ _)).trans
      (by simpa using Polynomial.pow_rootMultiplicity_dvd N 0)
  obtain ⟨D₁, hD₁⟩ : Polynomial.X ^ k ∣ D :=
    (pow_dvd_pow Polynomial.X (min_le_right _ _)).trans
      (by simpa using Polynomial.pow_rootMultiplicity_dvd D 0)
  have hnot_both0 : ¬ (N₁.eval 0 = 0 ∧ D₁.eval 0 = 0) := by
    rintro ⟨hN0, hD0⟩
    obtain ⟨N₂, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hN0
    obtain ⟨D₂, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hD0
    have h1 : k + 1 ≤ N.rootMultiplicity 0 := (Polynomial.le_rootMultiplicity_iff hN_ne).mpr
      ⟨N₂, by rw [hN₁]; simp [pow_succ]; ring⟩
    have h2 : k + 1 ≤ D.rootMultiplicity 0 := (Polynomial.le_rootMultiplicity_iff hD_ne).mpr
      ⟨D₂, by rw [hD₁]; simp [pow_succ]; ring⟩
    omega
  have hND₁_eq : ∀ z : ℂ, z ≠ 0 → N₁.eval z / D₁.eval z = N.eval z / D.eval z := fun z hz ↦ by
    rw [hN₁, hD₁, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      mul_div_mul_left _ _ (pow_ne_zero k hz)]
  have hD₁_ge : ∀ z : ℂ, x ≤ z.re → D₁.eval z ≠ 0 := fun z hz ↦ by
    rcases lt_or_eq_of_le hz with hlt | heq
    · have hDne := hD_gt z hlt; rw [hD₁, Polynomial.eval_mul] at hDne
      exact right_ne_zero_of_mul hDne
    · by_cases hz0 : z = 0
      · subst hz0; intro hD₁0
        have hx0 : x = 0 := by simpa using heq
        have hN₁0 : N₁.eval 0 ≠ 0 := fun h ↦ hnot_both0 ⟨h, hD₁0⟩
        obtain ⟨δ₁, hδ₁, hN₁_b⟩ := Metric.continuousAt_iff.mp
          (N₁.continuous.comp (Complex.continuous_ofReal.mul continuous_const)).continuousAt
          (‖N₁.eval 0‖ / 2) (half_pos (norm_pos_iff.mpr hN₁0))
        obtain ⟨δ₂, hδ₂, hD₁_b⟩ := Metric.continuousAt_iff.mp
          (D₁.continuous.comp (Complex.continuous_ofReal.mul continuous_const)).continuousAt
          (‖N₁.eval 0‖ / 4) (div_pos (norm_pos_iff.mpr hN₁0) (by norm_num))
        let y := min δ₁ δ₂ / 2; have hy_pos : 0 < y := half_pos (lt_min hδ₁ hδ₂)
        have hlt_d1 : dist y 0 < δ₁ := by
          simpa [Real.dist_eq, abs_of_pos hy_pos] using
            (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_left _ _)
        have hlt_d2 : dist y 0 < δ₂ := by
          simpa [Real.dist_eq, abs_of_pos hy_pos] using
            (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_right _ _)
        have hN_low : ‖N₁.eval 0‖ / 2 ≤ ‖N₁.eval ((y : ℂ) * I)‖ := by
          have hd : dist (N₁.eval ((y : ℂ) * I)) (N₁.eval 0) < ‖N₁.eval 0‖ / 2 := by
            simpa using hN₁_b hlt_d1
          rw [dist_comm, Complex.dist_eq] at hd
          linarith [norm_sub_norm_le (N₁.eval 0) (N₁.eval ((y : ℂ) * I))]
        have hD_high : ‖D₁.eval ((y : ℂ) * I)‖ < ‖N₁.eval 0‖ / 4 := by
          simpa [Complex.dist_eq, hD₁0] using hD₁_b hlt_d2
        have hD_ne0 : D₁.eval ((y : ℂ) * I) ≠ 0 := by
          have hline0 := (hline y (Or.inr hy_pos.ne')).1
          rw [hx0, Complex.ofReal_zero, zero_add, hD₁, Polynomial.eval_mul] at hline0
          exact right_ne_zero_of_mul hline0
        have hle1 : ‖N₁.eval ((y : ℂ) * I) / D₁.eval ((y : ℂ) * I)‖ ≤ 1 := by
          have hbd := (hline y (Or.inr hy_pos.ne')).2
          rwa [hx0, Complex.ofReal_zero, zero_add,
            ← hND₁_eq _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hy_pos.ne') I_ne_zero)] at hbd
        rw [norm_div, div_le_one (norm_pos_iff.mpr hD_ne0)] at hle1
        linarith [norm_pos_iff.mpr hN₁0]
      · have hzeq : z = (x : ℂ) + (z.im : ℂ) * I :=
          Complex.ext (by simpa using heq.symm) (by simp)
        have hxy : x ≠ 0 ∨ z.im ≠ 0 := by
          by_contra hboth; push Not at hboth
          exact hz0 (Complex.ext (by simp [← heq, hboth.1]) hboth.2)
        have hDne := (hline z.im hxy).1
        rw [← hzeq, hD₁, Polynomial.eval_mul] at hDne; exact right_ne_zero_of_mul hDne
  let f₁ : ℂ → ℂ := fun z ↦ N₁.eval z / D₁.eval z
  have hf₁_diff : ∀ z : ℂ, x ≤ z.re → DifferentiableAt ℂ f₁ z := fun z hz ↦
    N₁.differentiableAt.div D₁.differentiableAt (hD₁_ge z hz)
  refine ⟨f₁, hf₁_diff, fun y ↦ ?_, hND₁_eq, fun zStar hgt hND_star ↦ ?_⟩
  · by_cases hxy : x ≠ 0 ∨ y ≠ 0
    · have hz0 : (x : ℂ) + (y : ℂ) * I ≠ 0 := fun h0 ↦ hxy.elim
        (fun hx0 ↦ hx0 (by simpa using congrArg Complex.re h0))
        (fun hy0 ↦ hy0 (by simpa using congrArg Complex.im h0))
      rw [show f₁ ((x : ℂ) + (y : ℂ) * I) = N.eval _ / D.eval _ from hND₁_eq _ hz0]
      exact (hline y hxy).2
    · push Not at hxy; rcases hxy with ⟨rfl, rfl⟩
      have hcont : ContinuousAt (fun t : ℝ ↦ ‖f₁ ((t : ℂ) * I)‖) 0 :=
        (((hf₁_diff (0 : ℂ) (by simp)).continuousAt.comp_of_eq
          (Complex.continuous_ofReal.mul continuous_const).continuousAt (by simp)).norm)
      have hev_le : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), ‖f₁ ((t : ℂ) * I)‖ ≤ 1 := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have h0 := (hline t (Or.inr ht)).2
        rwa [Complex.ofReal_zero, zero_add,
          ← hND₁_eq _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) I_ne_zero)] at h0
      simpa using le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev_le
  · by_cases hz0 : zStar = 0
    · have hk0 : k = 0 := by simp [k, Polynomial.rootMultiplicity_eq_zero (hz0 ▸ hD_gt zStar hgt)]
      simp [f₁, show N₁ = N by simpa [hk0] using hN₁.symm,
        show D₁ = D by simpa [hk0] using hD₁.symm, hND_star]
    · rw [show f₁ zStar = N₁.eval zStar / D₁.eval zStar from rfl, hND₁_eq zStar hz0,
        hND_star, norm_neg, norm_one]

/-- Whenever `α(P) ≤ x < α_ε(P)`, the vertical line `Re(z) = x` intersects the interior of
$\Lambda_\epsilon(P)$ (`gap < 0`). -/
theorem QuadraticMatrixPoly.exists_gap_neg_on_vertLine_of_lt_pseudospectralAbscissa {n : ℕ}
    (hn : 0 < n) (P : QuadraticMatrixPoly n) (w : PerturbWeights) {ε : ℝ} (hε : 0 < ε)
    (hbdd : Bornology.IsBounded (P.svPseudospectrum w ε)) (hne_eig : P.eigenvalues.Nonempty)
    {x : ℝ} (hx_ge : P.spectralAbscissa ≤ x) (hx_lt : x < P.pseudospectralAbscissa w ε) :
    ∃ y : ℝ, P.pseudospectrumGap w ε ((x : ℂ) + (y : ℂ) * I) < 0 := by
  by_contra hall; push Not at hall
  have hS_ne : (P.svPseudospectrum w ε).Nonempty :=
    hne_eig.mono (P.eigenvalues_subset_svPseudospectrum hn w hε.le)
  obtain ⟨zStar, _, hzStar_re, hzStar_bd⟩ := P.exists_rightmost_mem_svPseudospectrum hS_ne hbdd
  have hzStar_gt : x < zStar.re := hzStar_re ▸ hx_lt
  have hre_bdd : BddAbove (Complex.re '' P.eigenvalues) := by
    obtain ⟨R₀, hR₀⟩ := hbdd.subset_ball 0
    exact ⟨R₀, fun _ ⟨z, hz, hzr⟩ ↦ hzr ▸ (Complex.re_le_norm z).trans
      (mem_ball_zero_iff.mp (hR₀ (P.eigenvalues_subset_svPseudospectrum hn w hε.le hz))).le⟩
  have hdet_gt_ne : ∀ z : ℂ, x < z.re → (P.eval z).det ≠ 0 := fun z hz hdet0 ↦
    hz.not_ge ((le_csSup hre_bdd ⟨z, hdet0, rfl⟩).trans hx_ge)
  have hσStar_pos : 0 < (P.eval zStar).minSingularValue :=
    lt_of_le_of_ne (P.eval zStar).minSingularValue_nonneg (fun h0 ↦
      hdet_gt_ne zStar hzStar_gt ((minSingularValue_eq_zero_iff_det_eq_zero hn _).mp h0.symm))
  have hpwStar_pos : 0 < w.scalingFun ‖zStar‖ := by
    by_contra h0
    rw [le_antisymm (not_lt.mp h0) (w.scalingFun_nonneg _), mul_zero] at hzStar_bd
    exact hσStar_pos.ne' hzStar_bd
  obtain ⟨N, hND_star, hND_bound⟩ := vertLine_rational_interpolant hn P w hε hzStar_bd
    hσStar_pos hpwStar_pos (hdet_gt_ne zStar hzStar_gt)
  let D := (evalPolyMat P).det
  have hN_ne : N ≠ 0 := fun h0 ↦ by simp [h0] at hND_star
  have hD_ne : D ≠ 0 := fun h0 ↦ by simp [D, h0] at hND_star
  have hpw_vert : ∀ y : ℝ, (x ≠ 0 ∨ y ≠ 0) →
      0 < w.scalingFun ‖(x : ℂ) + (y : ℂ) * I‖ := fun y hxy ↦ by
    have hnz : 0 < ‖(x : ℂ) + (y : ℂ) * I‖ := norm_pos_iff.mpr fun h0 ↦ hxy.elim
      (fun hx0 ↦ hx0 (by simpa using congrArg Complex.re h0))
      (fun hy0 ↦ hy0 (by simpa using congrArg Complex.im h0))
    by_cases hwm : 0 < w.wm ∨ 0 < w.wc
    · rw [w.scalingFun_pos_iff, ne_eq, ← sq_eq_zero_iff, w.scalingFun_sq, w.scalingSq_def]
      rcases hwm with hm | hc <;> positivity
    · push Not at hwm
      have hm0 := le_antisymm hwm.1 w.wm_nonneg; have hc0 := le_antisymm hwm.2 w.wc_nonneg
      have hk0 : w.wk ≠ 0 := fun hk0 ↦ hpwStar_pos.ne' (by
        simp [PerturbWeights.scalingFun_def, PerturbWeights.scalingSq_def, hm0, hc0, hk0])
      rw [PerturbWeights.scalingFun_def, PerturbWeights.scalingSq_def, hm0, hc0]
      simpa [Real.sqrt_sq w.wk_nonneg] using lt_of_le_of_ne w.wk_nonneg hk0.symm
  have hline_bound : ∀ y : ℝ, (x ≠ 0 ∨ y ≠ 0) →
      D.eval ((x : ℂ) + (y : ℂ) * I) ≠ 0 ∧
      ‖N.eval ((x : ℂ) + (y : ℂ) * I) / D.eval ((x : ℂ) + (y : ℂ) * I)‖ ≤ 1 := fun y hxy ↦ by
    have hgap_nn := hall y; rw [P.pseudospectrumGap_def] at hgap_nn
    have hσ_pos : 0 < (P.eval ((x : ℂ) + (y : ℂ) * I)).minSingularValue :=
      lt_of_lt_of_le (mul_pos hε (hpw_vert y hxy)) (by linarith)
    have hdet : (P.eval ((x : ℂ) + (y : ℂ) * I)).det ≠ 0 := fun h0 ↦
      hσ_pos.ne' ((minSingularValue_eq_zero_iff_det_eq_zero hn _).mpr h0)
    have h1 := hND_bound _ hdet
    exact ⟨(eval_det_evalPolyMat P _).symm ▸ hdet, le_of_mul_le_mul_left (by linarith) hσ_pos⟩
  obtain ⟨f₁, hf₁_diff, hf₁_line, hf₁_eq, hf₁_star⟩ := cancelled_rational_interpolant N D hN_ne
    hD_ne x (fun z hz ↦ (eval_det_evalPolyMat P z).symm ▸ hdet_gt_ne z hz) hline_bound
  obtain ⟨R₀, hR₀⟩ := hbdd.subset_ball 0
  let R₁ := max R₀ (|x| + 1); let R := max (R₁ + 2) (‖zStar‖ + 1)
  let Ω : Set ℂ := { z : ℂ | x < z.re } ∩ Metric.ball 0 R
  have hΩ_open : IsOpen Ω := (isOpen_Ioi.preimage Complex.continuous_re).inter isOpen_ball
  have hΩ_cl : closure Ω ⊆ { ζ : ℂ | x ≤ ζ.re } :=
    closure_minimal (fun _ hz ↦ (hz.1.le : _ ∈ Complex.re ⁻¹' Set.Ici x))
      (isClosed_Ici.preimage Complex.continuous_re)
  have hΩ_dc : DiffContOnCl ℂ f₁ Ω := ⟨fun z hz ↦ (hf₁_diff z hz.1.le).differentiableWithinAt,
    fun z hz ↦ (hf₁_diff z (hΩ_cl hz)).continuousAt.continuousWithinAt⟩
  have hle_all : ∀ z : ℂ, x < z.re → (P.eval z).minSingularValue * ‖f₁ z‖ ≤ ε * w.scalingFun ‖z‖ :=
    fun z hre_gt ↦ by
      by_cases hz0 : z = 0
      · subst hz0
        have hcontL : ContinuousAt (fun ζ : ℂ ↦ (P.eval ζ).minSingularValue * ‖f₁ ζ‖) 0 :=
          (continuous_minSingularValue.comp P.continuous_eval).continuousAt.mul
            (hf₁_diff 0 hre_gt.le).continuousAt.norm
        have hcontR : ContinuousAt (fun ζ : ℂ ↦ ε * w.scalingFun ‖ζ‖) 0 :=
          continuousAt_const.mul (w.continuous_scalingFun.comp continuous_norm).continuousAt
        refine le_of_tendsto_of_tendsto
          (hcontL.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ)))
          (hcontR.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))) ?_
        filter_upwards [nhdsWithin_le_nhds ((isOpen_Ioi.preimage Complex.continuous_re).mem_nhds
          hre_gt), self_mem_nhdsWithin] with ζ hζ_re hζ0
        have hle := hND_bound ζ (hdet_gt_ne ζ hζ_re)
        rwa [← hf₁_eq ζ hζ0] at hle
      · have hle := hND_bound z (hdet_gt_ne z hre_gt)
        rwa [← hf₁_eq z hz0] at hle
  have hbd_out : ∀ z : ℂ, x < z.re → z ∉ P.svPseudospectrum w ε → ‖f₁ z‖ < 1 :=
    fun z hre_gt hz_out ↦ by
      have hgap : ε * w.scalingFun ‖z‖ < (P.eval z).minSingularValue := by
        simpa [P.mem_svPseudospectrum_iff] using hz_out
      exact lt_of_mul_lt_mul_left
        (by simpa only [mul_one] using (hle_all z hre_gt).trans_lt hgap)
        (P.eval z).minSingularValue_nonneg
  have hfrΩ_le : ∀ z ∈ frontier Ω, ‖f₁ z‖ ≤ 1 := fun z hzfr ↦ by
    have hnotΩ : z ∉ Ω := by simpa [hΩ_open.interior_eq] using hzfr.2
    have hnorm_le : ‖z‖ ≤ R := by
      simpa [mem_closedBall, dist_zero_right] using
        closure_minimal (inter_subset_right.trans ball_subset_closedBall)
          (isClosed_closedBall (x := (0 : ℂ)) (ε := R)) hzfr.1
    rcases eq_or_lt_of_le (show x ≤ z.re from hΩ_cl hzfr.1) with hre_eq | hre_gt
    · have hzeq : z = (x : ℂ) + (z.im : ℂ) * I := Complex.ext (by simp [hre_eq]) (by simp)
      exact hzeq ▸ hf₁_line z.im
    · have hnr : ‖z‖ = R := hnorm_le.antisymm (not_lt.mp fun hlt ↦ hnotΩ ⟨hre_gt, by simpa⟩)
      exact (hbd_out z hre_gt fun hzS ↦ by
        have := mem_ball_zero_iff.mp (hR₀ hzS)
        linarith [le_max_left R₀ (|x| + 1), le_max_left (R₁ + 2) (‖zStar‖ + 1)]).le
  have hΩ_le : ∀ z ∈ Ω, ‖f₁ z‖ ≤ 1 := fun z hz ↦ Complex.norm_le_of_forall_mem_frontier_norm_le
    (Metric.isBounded_ball.subset inter_subset_right) hΩ_dc hfrΩ_le (subset_closure hz)
  have hf₁_star_1 : ‖f₁ zStar‖ = 1 := hf₁_star zStar hzStar_gt hND_star
  have hzStar_Ω : zStar ∈ Ω :=
    ⟨hzStar_gt, mem_ball_zero_iff.mpr ((lt_add_one _).trans_le (le_max_right _ _))⟩
  have hconv_half : Convex ℝ { z : ℂ | x < z.re } :=
    (convex_Ioi x).linear_preimage Complex.reLm
  have hconst := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
    (hconv_half.inter (convex_ball 0 R)).isPreconnected hΩ_open
    hΩ_dc.differentiableOn hzStar_Ω (fun z hz ↦ (hΩ_le z hz).trans hf₁_star_1.ge)
  let z_out : ℂ := ((R₁ + 1 : ℝ) : ℂ)
  have hz_out_gt : x < z_out.re := by
    have : |x| + 1 ≤ R₁ := le_max_right _ _
    simp [z_out]; linarith [abs_nonneg x, le_abs_self x]
  have hz_out_norm : ‖z_out‖ = R₁ + 1 := by
    dsimp [z_out]
    rw [Complex.norm_real, Real.norm_of_nonneg (by
      linarith [le_max_right R₀ (|x| + 1), abs_nonneg x] : 0 ≤ R₁ + 1)]
  have hz_out_Ω : z_out ∈ Ω := ⟨hz_out_gt, mem_ball_zero_iff.mpr <| by
    rw [hz_out_norm]; linarith [le_max_left (R₁ + 2) (‖zStar‖ + 1)]⟩
  have hz_out_not_S : z_out ∉ P.svPseudospectrum w ε := fun hzS ↦ by
    have := mem_ball_zero_iff.mp (hR₀ hzS)
    rw [hz_out_norm] at this; linarith [le_max_left R₀ (|x| + 1)]
  have h1 := hconst hz_out_Ω; dsimp at h1
  linarith [hbd_out z_out hz_out_gt hz_out_not_S, h1, hf₁_star_1]

/-- **Global Convergence** (`alg:criss-cross`): starting from any
$x_0 \in [\alpha(P), \alpha_\epsilon(P)]$, the root-split criss-cross iterates $x^{(k)}$ are
monotonically non-decreasing and converge to $\alpha_\epsilon(P)$. -/
theorem QuadraticMatrixPoly.tendsto_crissCrossSeq {n : ℕ} (hn : 0 < n) (P : QuadraticMatrixPoly n)
    (w : PerturbWeights) {ε : ℝ} (hε : 0 < ε)
    (hbdd : Bornology.IsBounded (P.svPseudospectrum w ε)) (hne_eig : P.eigenvalues.Nonempty)
    {x₀ : ℝ} (hx₀_ge : P.spectralAbscissa ≤ x₀) (hx₀_le : x₀ ≤ P.pseudospectralAbscissa w ε) :
    Monotone (P.crissCrossSeq w ε x₀) ∧
      Filter.Tendsto (P.crissCrossSeq w ε x₀) Filter.atTop (𝓝 (P.pseudospectralAbscissa w ε)) := by
  let x := P.crissCrossSeq w ε x₀; let α := P.pseudospectralAbscissa w ε
  have hx_mono : Monotone x := monotone_nat_of_le_succ fun k ↦ P.le_crissCrossStep w ε (x k) hbdd
  have hx_le : ∀ k, x k ≤ α := fun k ↦ by
    induction k with
    | zero => exact hx₀_le
    | succ k ih => exact P.crissCrossStep_le_pseudospectralAbscissa w ε (x k) hbdd ih
  have hx_tend : Tendsto x atTop (𝓝 (⨆ k, x k)) :=
    tendsto_atTop_ciSup hx_mono ⟨α, Set.forall_mem_range.mpr hx_le⟩
  refine ⟨hx_mono, ?_⟩
  set xStar := ⨆ k, x k
  have hxStar_ge : x₀ ≤ xStar := le_ciSup ⟨α, Set.forall_mem_range.mpr hx_le⟩ 0
  have hxStar_le : xStar ≤ α := ciSup_le hx_le
  rcases hxStar_le.lt_or_eq with hlt | heq
  · exfalso
    obtain ⟨y₀, hy₀⟩ := P.exists_gap_neg_on_vertLine_of_lt_pseudospectralAbscissa hn w hε hbdd
      hne_eig (hx₀_ge.trans hxStar_ge) hlt
    by_cases hhit : ∃ k, x k = xStar
    · obtain ⟨k, hk⟩ := hhit
      obtain ⟨a, b, _, _, ha, hb, hIcc, hdisj⟩ := P.exists_rootSplit_mem_of_gap_neg hbdd hy₀
      have hst := P.lt_crissCrossStep_of_nonempty w ε xStar hbdd
        ⟨(a + b) / 2, a, b, by linarith, ha, hb, hIcc, hdisj, rfl⟩
      have hsucc : x (k + 1) = P.crissCrossStep w ε xStar := by
        simp [x, RectQuadraticMatrixPoly.crissCrossSeq, hk]
      linarith [hst, le_ciSup ⟨α, Set.forall_mem_range.mpr hx_le⟩ (k + 1)]
    · push Not at hhit
      have hlt_all : ∀ k, x k < xStar := fun k ↦ lt_of_le_of_ne
        (le_ciSup ⟨α, Set.forall_mem_range.mpr hx_le⟩ k) (hhit k)
      obtain ⟨δ₀, hδ₀, hδ₀_lt⟩ := Metric.eventually_nhds_iff.mp
        (((P.continuous_pseudospectrumGap w ε).comp
          (continuous_const.add
            (Complex.continuous_ofReal.mul continuous_const))).continuousAt.eventually_lt
          continuousAt_const hy₀)
      let I₀ := Set.Icc (y₀ - δ₀ / 2) (y₀ + δ₀ / 2)
      have hI₀_neg : ∀ y ∈ I₀, P.pseudospectrumGap w ε ((xStar : ℂ) + (y : ℂ) * I) < 0 :=
        fun y hy ↦ hδ₀_lt (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
      have hcont_xy : Continuous fun p : ℝ × ℝ ↦
          P.pseudospectrumGap w ε ((p.1 : ℂ) + (p.2 : ℂ) * I) :=
        (P.continuous_pseudospectrumGap w ε).comp
          ((Complex.continuous_ofReal.comp continuous_fst).add
            ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
      have htube : ∀ᶠ ξ : ℝ in 𝓝 xStar,
          ∀ y ∈ I₀, P.pseudospectrumGap w ε ((ξ : ℂ) + (y : ℂ) * I) < 0 :=
        (isCompact_Icc (a := y₀ - δ₀ / 2) (b := y₀ + δ₀ / 2)).eventually_forall_of_forall_eventually
          (P := fun (ξ y : ℝ) ↦ P.pseudospectrumGap w ε ((ξ : ℂ) + (y : ℂ) * I) < 0)
          fun y hy ↦ (hcont_xy.continuousAt (x := (xStar, y))).eventually_lt continuousAt_const
            (hI₀_neg y hy)
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hx_tend.eventually htube)
      have hsplit : ∀ k : ℕ, ∃ a b : ℝ, a ≤ y₀ - δ₀ / 2 ∧ y₀ + δ₀ / 2 ≤ b ∧
          a ∈ P.vertSliceBoundary w ε (x (K + k)) ∧ b ∈ P.vertSliceBoundary w ε (x (K + k)) ∧
          Set.Icc a b ⊆ P.vertSlice w ε (x (K + k)) ∧
          Disjoint (Set.Ioo a b) (P.vertSliceBoundary w ε (x (K + k))) := fun k ↦ by
        obtain ⟨a, b, hay, hyb, ha, hb, hIcc, hdisj⟩ := P.exists_rootSplit_mem_of_gap_neg hbdd
          (hK (K + k) (Nat.le_add_right K k) y₀ ⟨by linarith, by linarith⟩)
        refine ⟨a, b, ?_, ?_, ha, hb, hIcc, hdisj⟩
        · by_contra hgt; push Not at hgt
          exact (hK (K + k) (Nat.le_add_right K k) a ⟨hgt.le, by linarith⟩).ne (sub_eq_zero.mpr ha)
        · by_contra hlt2; push Not at hlt2
          exact (hK (K + k) (Nat.le_add_right K k) b ⟨by linarith, hlt2.le⟩).ne (sub_eq_zero.mpr hb)
      choose a b ha_le hb_ge ha_bd hb_bd hIcc_ab hdisj_ab using hsplit
      obtain ⟨R, hR⟩ := hbdd.subset_ball 0
      have abs_le_norm_vert : ∀ {ξ η : ℝ},
          (ξ : ℂ) + (η : ℂ) * I ∈ Metric.ball 0 R → |η| ≤ R := fun {ξ η} hball ↦ by
        calc |η| = ‖((ξ : ℂ) + (η : ℂ) * I).im‖ := by simp
          _ ≤ ‖(ξ : ℂ) + (η : ℂ) * I‖ := Complex.abs_im_le_norm _
          _ ≤ R := (mem_ball_zero_iff.mp hball).le
      have hbdd_ab : ∀ k : ℕ, (a k, b k) ∈ Set.Icc (-R) (y₀ - δ₀ / 2) ×ˢ Set.Icc (y₀ + δ₀ / 2) R :=
        fun k ↦ ⟨⟨neg_le.mp (neg_le_abs _ |>.trans (abs_le_norm_vert (hR (hIcc_ab k ⟨le_rfl,
          by linarith [ha_le k, hb_ge k]⟩)))), ha_le k⟩,
          ⟨hb_ge k, (le_abs_self _).trans (abs_le_norm_vert (hR (hIcc_ab k
            ⟨by linarith [ha_le k, hb_ge k], le_rfl⟩)))⟩⟩
      obtain ⟨⟨aStar, bStar⟩, hab_mem, φ, hφ_mono, hφ_tend⟩ :=
        (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hbdd_ab
      let mStar := (aStar + bStar) / 2
      have ha_lt_m : aStar < mStar := by
        dsimp [mStar]; linarith [hab_mem.1.2, hab_mem.2.1, half_pos hδ₀]
      have hm_lt_b : mStar < bStar := by
        dsimp [mStar]; linarith [hab_mem.1.2, hab_mem.2.1, half_pos hδ₀]
      have hy_le : ∀ y ∈ Set.Ioo aStar bStar,
          P.pseudospectrumGap w ε ((xStar : ℂ) + (y : ℂ) * I) ≤ 0 := fun y hy ↦ by
        have ha_t := (continuous_fst.continuousAt.tendsto.comp hφ_tend).eventually
          (Iio_mem_nhds hy.1)
        have hb_t := (continuous_snd.continuousAt.tendsto.comp hφ_tend).eventually
          (Ioi_mem_nhds hy.2)
        have hle_ev : ∀ᶠ j in atTop,
            P.pseudospectrumGap w ε ((x (φ j + K) : ℂ) + (y : ℂ) * I) ≤ 0 := by
          filter_upwards [ha_t, hb_t] with j hja hjb; rw [add_comm (φ j) K]
          exact (P.mem_svPseudospectrum_iff_gap_nonpos w ε _).mp (hIcc_ab (φ j) ⟨hja.le, hjb.le⟩)
        exact le_of_tendsto ((hcont_xy.continuousAt (x := (xStar, y))).tendsto.comp
          ((hx_tend.comp (tendsto_add_atTop_nat K |>.comp hφ_mono.tendsto_atTop)).prodMk_nhds
            tendsto_const_nhds)) hle_ev
      have hm_tend : Tendsto (fun j ↦ (a (φ j) + b (φ j)) / 2) atTop (𝓝 mStar) :=
        ((continuous_fst.continuousAt.tendsto.comp hφ_tend).add
          (continuous_snd.continuousAt.tendsto.comp hφ_tend)).div_const 2
      obtain ⟨j, hj⟩ := (hm_tend.eventually (isOpen_Ioo.mem_nhds ⟨ha_lt_m, hm_lt_b⟩)).exists
      let mj := (a (φ j) + b (φ j)) / 2
      have hmj_mid : mj ∈ P.rootSplitMidpoints w ε (x (K + φ j)) :=
        ⟨a (φ j), b (φ j), by linarith [ha_le (φ j), hb_ge (φ j)], ha_bd (φ j), hb_bd (φ j),
          hIcc_ab (φ j), hdisj_ab (φ j), rfl⟩
      have hz_hor : (xStar : ℂ) + (mj : ℂ) * I ∈ P.horizSlice w ε mj :=
        ⟨(P.mem_svPseudospectrum_iff_gap_nonpos w ε _).mpr (hy_le mj hj), by simp⟩
      exact (hlt_all (K + φ j + 1)).not_ge (le_csSup
        (bddAbove_crissCrossSet P w ε (x (K + φ j)) hbdd (P.rootSplitMidpoints w ε))
        (Set.mem_insert_of_mem _ ⟨mj, hmj_mid, _, hz_hor, by simp⟩))
  · simpa [heq] using hx_tend

end GlobalConvergence

end Papers.arxiv_2409_04297
