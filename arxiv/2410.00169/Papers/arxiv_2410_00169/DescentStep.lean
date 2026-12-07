module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rossen Nenov, Daniel Haider, Peter Balazs,
   "(Almost) Smooth Sailing: Towards Numerical Stability of Neural Networks Through
   Differentiable Regularization of the Condition Number", arXiv:2410.00169 (v1),
   https://arxiv.org/abs/2410.00169. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00169.ConditionNumber
public import PaperLib.Analysis.Matrix.UnitarilyInvariantCalculus

import PaperLib.Analysis.Matrix.PrincipalPivot.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Condition-Number Descent Step, Regularized Optimization, and Joint Witnesses

Formalization of Theorem 3.2 (proof in Appendix C, using the positive-rank singular-value
characterization `minPosSingularValue_eq_singularValuesVec_rank_sub_one`), the rank-1
counterexample to the unamended theorem statement, Section 4 regularized objectives (Equations
(4.1) and (4.3)), Appendix D Tikhonov regularization analysis, and `2 × 3` rectangular witnesses
for Nenov, Haider, and Balazs (`arXiv:2410.00169v1`), proved under standard Lean axioms.
-/

open scoped Matrix Matrix.Norms.Frobenius
open Filter Topology

public section
namespace Papers.arxiv_2410_00169

section GradientAndDescentFormulas
variable {m n : Type*} [Fintype m] [Fintype n]

private lemma hasGradientAt_of_frobeniusDualCLM {F : Matrix m n ℝ → ℝ} {G X : Matrix m n ℝ}
    (hfd : HasFDerivAt F (Matrix.frobeniusDualCLM G) X) : HasGradientAt F G X :=
  hasGradientAt_iff_hasFDerivAt.2 <| @HasFDerivAt.of_isLittleO ℝ _ (Matrix m n ℝ) _
    Matrix.frobeniusInnerProductSpace.toNormedSpace ℝ _ _ F
    (InnerProductSpace.toDual ℝ (Matrix m n ℝ) G) X hfd.isLittleO

private lemma frobenius_inner_mul_right {p : Type*} [Fintype p]
    (A : Matrix m p ℝ) (H : Matrix m n ℝ) (X : Matrix n p ℝ) :
    inner ℝ A (H * X) = inner ℝ (A * Xᵀ) H := by
  simp only [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (X * Aᵀ) H, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm (H * X) Aᵀ, ← Matrix.mul_assoc]

private lemma hasFDerivAt_frobenius_mul_sub_sq {p : Type*} [Fintype p]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (W : Matrix m n ℝ) :
    HasFDerivAt (fun Z : Matrix m n ℝ ↦ ‖Z * X - Y‖ ^ 2)
      (Matrix.frobeniusDualCLM ((2 : ℝ) • ((W * X - Y) * Xᵀ))) W := by
  let e := Matrix.toEuclideanFrobCLE m n
  let dG := InnerProductSpace.toDual ℝ _ (e ((2 : ℝ) • ((W * X - Y) * Xᵀ)))
  have hg : HasFDerivAt ((fun Z : Matrix m n ℝ ↦ ‖Z * X - Y‖ ^ 2) ∘ e.symm) dG (e W) := by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [Metric.ball_mem_nhds (e W) (show 0 < c / (‖X‖ ^ 2 + 1) by positivity)]
      with v hv
    have hid : ‖e.symm v * X - Y‖ ^ 2 - ‖e.symm (e W) * X - Y‖ ^ 2 - dG (v - e W) =
        ‖(e.symm v - W) * X‖ ^ 2 := by
      rw [show dG (v - e W) = inner ℝ (e ((2 : ℝ) • ((W * X - Y) * Xᵀ))) (v - e W) from rfl,
        show v - e W = e (e.symm v - W) by rw [map_sub, e.apply_symm_apply],
        Matrix.inner_toEuclideanFrobCLE, Matrix.frobenius_inner_smul_left, conj_trivial,
        ← frobenius_inner_mul_right, e.symm_apply_apply,
        show e.symm v * X - Y = (W * X - Y) + (e.symm v - W) * X by rw [Matrix.sub_mul]; abel,
        norm_add_sq_real]; ring
    have hbd : ‖(e.symm v - W) * X‖ ^ 2 ≤ ‖v - e W‖ ^ 2 * ‖X‖ ^ 2 := by
      rw [← mul_pow, show ‖v - e W‖ = ‖e.symm v - W‖ by
        rw [← Matrix.norm_toEuclideanFrobCLE, map_sub, e.apply_symm_apply]]
      exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.frobenius_norm_mul _ X) 2
    dsimp only [Function.comp_apply]; rw [hid, Real.norm_of_nonneg (sq_nonneg _)]
    rw [Metric.mem_ball, dist_eq_norm] at hv
    nlinarith [(le_div_iff₀ (show 0 < ‖X‖ ^ 2 + 1 by positivity)).1 hv.le, norm_nonneg (v - e W)]
  exact ((hg.comp W e.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun _ ↦
    Matrix.inner_toEuclideanFrobCLE _ _)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

private lemma diagRect_sub (x y : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n)))) :
    Matrix.diagRect m n (x - y) = Matrix.diagRect m n x - Matrix.diagRect m n y := by
  rw [sub_eq_add_neg, Matrix.diagRect_add, ← neg_one_smul ℝ y, Matrix.diagRect_smul, neg_one_smul]
  rfl

private lemma orthogonalGroup_transpose {k : Type*} [Fintype k] [DecidableEq k]
    (V : Matrix.orthogonalGroup k ℝ) : (V : Matrix k k ℝ)ᵀ ∈ Matrix.orthogonalGroup k ℝ :=
  (Matrix.mem_orthogonalGroup_iff k ℝ).2 <| by
    rw [Matrix.transpose_transpose]; exact (Matrix.mem_orthogonalGroup_iff' k ℝ).mp V.2

/-- **Theorem 3.1**: Fréchet derivative of `condRegularizer` in SVD diagonal
coordinates under a unique top singular value. -/
theorem hasFDerivAt_condRegularizer_svd_diagRect [DecidableEq m] [DecidableEq n] {S : Matrix m n ℝ}
    (hν : 0 < min (Fintype.card m) (Fintype.card n))
    (huniq : ∀ i : Fin (min (Fintype.card m) (Fintype.card n)),
      i ≠ ⟨0, hν⟩ → S.singularValuesVec i < S.singularValuesVec ⟨0, hν⟩)
    {U : Matrix.orthogonalGroup m ℝ} {V : Matrix.orthogonalGroup n ℝ}
    (hS : S = (U : Matrix m m ℝ) * Matrix.diagRect m n S.singularValuesVec * (V : Matrix n n ℝ)ᵀ) :
    HasFDerivAt (condRegularizer : Matrix m n ℝ → ℝ) (Matrix.frobeniusDualCLM
      ((U : Matrix m m ℝ) * Matrix.diagRect m n (S.singularValuesVec ⟨0, hν⟩ •
        EuclideanSpace.single ⟨0, hν⟩ 1 -
        ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)⁻¹ • S.singularValuesVec) *
        (V : Matrix n n ℝ)ᵀ)) S := by
  let ν := min (Fintype.card m) (Fintype.card n); let : NeZero ν := ⟨hν.ne'⟩
  let i₀ : Fin ν := ⟨0, hν⟩; let x₀ := S.singularValuesVec
  let f (x : EuclideanSpace ℝ (Fin ν)) : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty fun i ↦ (1 / 2 : ℝ) * x i ^ 2
  have hconv : ConvexOn ℝ Set.univ f := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦
    Finset.sup'_le _ _ fun i _ ↦ (by
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x i - y i)),
        show a * x i ^ 2 + b * y i ^ 2 - (a * x i + b * y i) ^ 2 = a * b * (x i - y i) ^ 2 by
          rw [← one_mul (a * x i ^ 2 + b * y i ^ 2), ← hab]; ring] :
      (1 / 2 : ℝ) * (a * x i + b * y i) ^ 2 ≤ a * ((1 / 2 : ℝ) * x i ^ 2) +
        b * ((1 / 2 : ℝ) * y i ^ 2)).trans <| add_le_add
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ (1 / 2 : ℝ) * x j ^ 2) (by simp)) ha)
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ (1 / 2 : ℝ) * y j ^ 2) (by simp)) hb)⟩
  let proj j := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin ν)) (EuclideanSpace.single j 1)
  have hproj j x : proj j x = x j :=
    by simp [proj, real_inner_comm, EuclideanSpace.inner_single_right]
  have heq : f =ᶠ[𝓝 x₀] fun x ↦ (1 / 2 : ℝ) * (proj i₀ x * proj i₀ x) := by
    have hev i : ∀ᶠ x in 𝓝 x₀, (1 / 2 : ℝ) * x i ^ 2 ≤ (1 / 2 : ℝ) * x i₀ ^ 2 :=
      if hi : i = i₀ then hi ▸ Eventually.of_forall fun _ ↦ le_rfl else
        have hsq : x₀ i ^ 2 < x₀ i₀ ^ 2 :=
          by nlinarith [Matrix.singularValuesVec_nonneg S i, huniq i hi]
        ((((proj i).continuous.congr (hproj i)).pow 2).continuousAt.eventually_lt
          (((proj i₀).continuous.congr (hproj i₀)).pow 2).continuousAt hsq).mono fun x hx ↦ by
            change x i ^ 2 < x i₀ ^ 2 at hx; nlinarith
    filter_upwards [eventually_all.2 hev] with x hx; rw [hproj i₀ x, ← sq]
    exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ hx i)
      (Finset.le_sup' (fun i ↦ (1 / 2 : ℝ) * x i ^ 2) (by simp))
  have hgrad_f : HasGradientAt f (x₀ i₀ • EuclideanSpace.single i₀ 1) x₀ :=
    (hasGradientAt_iff_hasFDerivAt.2 <| (((proj i₀).hasFDerivAt.mul
      (proj i₀).hasFDerivAt).const_mul (1 / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
        simp only [smul_apply, add_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
          real_inner_smul_left]
        rw [show inner ℝ (EuclideanSpace.single i₀ (1 : ℝ)) v = proj i₀ v from rfl, hproj i₀ x₀]
        ring)).congr_of_eventuallyEq heq
  have hfd_top := Matrix.hasFDerivAt_comp_singularValuesVec
    (Matrix.isAbsolutelySymmetric_sup'_half_sq (q := ν)) hconv hgrad_f.differentiableAt hS
  rw [hgrad_f.gradient] at hfd_top
  have hnf : HasFDerivAt (fun Z : Matrix m n ℝ ↦ ‖Z‖ ^ 2) (Matrix.frobeniusDualCLM ((2 : ℝ) • S))
      S := by classical simpa using hasFDerivAt_frobenius_mul_sub_sq (1 : Matrix n n ℝ) 0 S
  have hfd_frob : HasFDerivAt (fun Z : Matrix m n ℝ ↦ (1 / (2 * (ν : ℝ))) * ‖Z‖ ^ 2)
      (Matrix.frobeniusDualCLM ((ν : ℝ)⁻¹ • S)) S :=
    (hnf.const_mul (1 / (2 * (ν : ℝ)))).congr_fderiv (ContinuousLinearMap.ext fun H ↦ by
      change (1 / (2 * (ν : ℝ))) * Matrix.frobeniusDualCLM ((2 : ℝ) • S) H =
        Matrix.frobeniusDualCLM ((ν : ℝ)⁻¹ • S) H
      simp only [Matrix.frobeniusDualCLM_apply, Matrix.frobenius_inner_smul_left, conj_trivial]
      field_simp [Nat.cast_ne_zero.2 hν.ne'])
  rw [show (condRegularizer : Matrix m n ℝ → ℝ) =
      fun Z ↦ f Z.singularValuesVec - (1 / (2 * (ν : ℝ))) * ‖Z‖ ^ 2 from funext fun Z ↦ by
    have h2 := two_mul_condRegularizer_eq Z hν
    rw [← frobenius_norm_sq_eq_sum_singularValuesVec_sq] at h2
    have hsup : f Z.singularValuesVec = (1 / 2 : ℝ) * Z.singularValuesVec i₀ ^ 2 := le_antisymm
      (Finset.sup'_le _ _ fun i _ ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (Matrix.singularValuesVec_nonneg Z i) (Matrix.singularValuesVec_antitone Z (Nat.zero_le _))
        2) (by norm_num)) (Finset.le_sup' (fun i ↦ (1 / 2 : ℝ) * Z.singularValuesVec i ^ 2)
          (by simp))
    rw [hsup, show (1 / (2 * (ν : ℝ))) = (1 / 2 : ℝ) * (ν : ℝ)⁻¹ by ring]; linarith]
  refine (hfd_top.sub hfd_frob).congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  change Matrix.frobeniusDualCLM _ H - Matrix.frobeniusDualCLM _ H = Matrix.frobeniusDualCLM _ H
  simp only [Matrix.frobeniusDualCLM_apply]
  rw [← inner_sub_left, show (ν : ℝ)⁻¹ • S = (U : Matrix m m ℝ) * Matrix.diagRect m n
    ((ν : ℝ)⁻¹ • S.singularValuesVec) * (V : Matrix n n ℝ)ᵀ by
      rw [Matrix.diagRect_smul, Matrix.mul_smul, Matrix.smul_mul, ← hS],
    ← Matrix.sub_mul, ← Matrix.mul_sub, ← diagRect_sub]

theorem differentiableAt_condRegularizer_svd_diagRect [DecidableEq n] {S : Matrix m n ℝ}
    (hν : 0 < min (Fintype.card m) (Fintype.card n))
    (huniq : ∀ i : Fin (min (Fintype.card m) (Fintype.card n)),
      i ≠ ⟨0, hν⟩ → S.singularValuesVec i < S.singularValuesVec ⟨0, hν⟩) :
    DifferentiableAt ℝ (condRegularizer : Matrix m n ℝ → ℝ) S := by
  classical obtain ⟨_, _, hS⟩ := Matrix.exists_svd_diagRect S
  exact (@hasFDerivAt_condRegularizer_svd_diagRect m n _ _ (Classical.decEq m) _ S hν huniq _ _
    hS).differentiableAt

theorem hasGradientAt_condRegularizer_svd_diagRect [DecidableEq m] [DecidableEq n]
    {S : Matrix m n ℝ} (hν : 0 < min (Fintype.card m) (Fintype.card n))
    (huniq : ∀ i : Fin (min (Fintype.card m) (Fintype.card n)),
      i ≠ ⟨0, hν⟩ → S.singularValuesVec i < S.singularValuesVec ⟨0, hν⟩)
    {U : Matrix.orthogonalGroup m ℝ} {V : Matrix.orthogonalGroup n ℝ}
    (hS : S = (U : Matrix m m ℝ) * Matrix.diagRect m n S.singularValuesVec * (V : Matrix n n ℝ)ᵀ) :
    HasGradientAt (condRegularizer : Matrix m n ℝ → ℝ) ((U : Matrix m m ℝ) * Matrix.diagRect m n
        (S.singularValuesVec ⟨0, hν⟩ • EuclideanSpace.single ⟨0, hν⟩ 1 -
          ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)⁻¹ • S.singularValuesVec) *
      (V : Matrix n n ℝ)ᵀ) S :=
  hasGradientAt_of_frobeniusDualCLM (hasFDerivAt_condRegularizer_svd_diagRect hν huniq hS)

theorem gradient_condRegularizer_svd_diagRect [DecidableEq m] [DecidableEq n] {S : Matrix m n ℝ}
    (hν : 0 < min (Fintype.card m) (Fintype.card n))
    (huniq : ∀ i : Fin (min (Fintype.card m) (Fintype.card n)),
      i ≠ ⟨0, hν⟩ → S.singularValuesVec i < S.singularValuesVec ⟨0, hν⟩)
    {U : Matrix.orthogonalGroup m ℝ} {V : Matrix.orthogonalGroup n ℝ}
    (hS : S = (U : Matrix m m ℝ) * Matrix.diagRect m n S.singularValuesVec * (V : Matrix n n ℝ)ᵀ) :
    gradient (condRegularizer : Matrix m n ℝ → ℝ) S = (U : Matrix m m ℝ) * Matrix.diagRect m n
        (S.singularValuesVec ⟨0, hν⟩ • EuclideanSpace.single ⟨0, hν⟩ 1 -
          ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)⁻¹ • S.singularValuesVec) *
      (V : Matrix n n ℝ)ᵀ :=
  (hasGradientAt_condRegularizer_svd_diagRect hν huniq hS).gradient

/-- Singular-value diagonal entries `σ'` of `S - λ ∇r(S)`. -/
noncomputable def descentDiagVec [DecidableEq n] (lam : ℝ) (S : Matrix m n ℝ)
    (hν : 0 < min (Fintype.card m) (Fintype.card n)) :
    EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n))) :=
  WithLp.toLp 2 fun i ↦ if i = ⟨0, hν⟩ then
    (1 + lam * (((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)⁻¹ - 1)) *
      S.singularValuesVec ⟨0, hν⟩
  else (1 + lam * ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)⁻¹) * S.singularValuesVec i

@[simp] theorem descentDiagVec_apply_zero [DecidableEq n] (lam : ℝ) (S : Matrix m n ℝ)
    (hν : 0 < min (Fintype.card m) (Fintype.card n)) : descentDiagVec lam S hν ⟨0, hν⟩ =
      (1 + lam * (((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)⁻¹ - 1)) *
        S.singularValuesVec ⟨0, hν⟩ := by simp [descentDiagVec]

theorem descentDiagVec_apply_ne [DecidableEq n] (lam : ℝ) (S : Matrix m n ℝ)
    (hν : 0 < min (Fintype.card m) (Fintype.card n))
    {i : Fin (min (Fintype.card m) (Fintype.card n))} (hi : i ≠ ⟨0, hν⟩) :
    descentDiagVec lam S hν i = (1 + lam * ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)⁻¹) *
      S.singularValuesVec i := by simp [descentDiagVec, hi]

/-- Gradient descent step `S' = S - λ ∇r(S)` on `condRegularizer`. -/
noncomputable def condRegDescentStep [DecidableEq n] (lam : ℝ) (S : Matrix m n ℝ) : Matrix m n ℝ :=
  S - lam • gradient (condRegularizer : Matrix m n ℝ → ℝ) S

/-- **SVD diagonal representation of the descent step**. -/
theorem condRegDescentStep_svd_diagRect [DecidableEq m] [DecidableEq n] (lam : ℝ) {S : Matrix m n ℝ}
    (hν : 0 < min (Fintype.card m) (Fintype.card n))
    (huniq : ∀ i : Fin (min (Fintype.card m) (Fintype.card n)),
      i ≠ ⟨0, hν⟩ → S.singularValuesVec i < S.singularValuesVec ⟨0, hν⟩)
    {U : Matrix.orthogonalGroup m ℝ} {V : Matrix.orthogonalGroup n ℝ}
    (hS : S = (U : Matrix m m ℝ) * Matrix.diagRect m n S.singularValuesVec * (V : Matrix n n ℝ)ᵀ) :
    condRegDescentStep lam S =
      (U : Matrix m m ℝ) * Matrix.diagRect m n (descentDiagVec lam S hν) * (V : Matrix n n ℝ)ᵀ := by
  rw [condRegDescentStep, gradient_condRegularizer_svd_diagRect hν huniq hS]
  conv_lhs => lhs; rw [hS]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagRect_smul, ← Matrix.sub_mul,
    ← Matrix.mul_sub, ← diagRect_sub, show S.singularValuesVec - lam • (S.singularValuesVec
      ⟨0, hν⟩ • EuclideanSpace.single ⟨0, hν⟩ 1 - ((min (Fintype.card m) (Fintype.card n) : ℕ) :
        ℝ)⁻¹ • S.singularValuesVec) = descentDiagVec lam S hν by
      ext i; by_cases hi : i = ⟨0, hν⟩ <;> [subst hi; skip] <;>
        [simp [descentDiagVec_apply_zero]; simp [descentDiagVec_apply_ne _ _ _ hi, hi]] <;> ring]
end GradientAndDescentFormulas

section RankSpectrumAndDescent
variable {m n : Type*} [Fintype m] [Fintype n]

theorem singularValuesVec_pos_iff_lt_rank [DecidableEq n] (S : Matrix m n ℝ)
    (i : Fin (min (Fintype.card m) (Fintype.card n))) :
    0 < S.singularValuesVec i ↔ (i : ℕ) < S.rank := by
  rw [Matrix.singularValuesVec_apply, LinearMap.singularValues_pos_iff_lt_finrank_range,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin]

theorem singularValuesVec_eq_zero_iff_rank_le [DecidableEq n] (S : Matrix m n ℝ)
    (i : Fin (min (Fintype.card m) (Fintype.card n))) :
    S.singularValuesVec i = 0 ↔ S.rank ≤ (i : ℕ) := by
  rw [← not_lt, ← singularValuesVec_pos_iff_lt_rank S i]
  exact ⟨fun h hp ↦ hp.ne' h,
    fun h ↦ le_antisymm (not_lt.1 h) (Matrix.singularValuesVec_nonneg S i)⟩

theorem minPosSingularValue_eq_singularValuesVec_rank_sub_one [DecidableEq n] {S : Matrix m n ℝ}
    (_hr : 0 < S.rank) : S.minPosSingularValue = S.singularValuesVec
      ⟨S.rank - 1, lt_of_lt_of_le (Nat.sub_lt _hr Nat.one_pos) (rank_le_min_card S)⟩ := by
  rw [Matrix.minPosSingularValue_def]; rfl

/-- **Scale invariance of `matCondNumber`**: `\kappa(c W) = \kappa(W)` for `c ≠ 0`. -/
theorem matCondNumber_smul [DecidableEq m] [DecidableEq n] {c : ℝ} (hc : c ≠ 0)
    (W : Matrix m n ℝ) : matCondNumber (c • W) = matCondNumber W := by
  by_cases hν : min (Fintype.card m) (Fintype.card n) = 0
  · have hW0 : W = 0 := Matrix.ext fun i j ↦ (Nat.min_eq_zero_iff.1 hν).elim
      (fun hm ↦ ((Fintype.card_eq_zero_iff.1 hm).false i).elim)
      (fun hn ↦ ((Fintype.card_eq_zero_iff.1 hn).false j).elim)
    rw [hW0, smul_zero]
  have hmc : ∀ S : Matrix m n ℝ, matCondNumber S = ‖S.toEuclideanLin.toContinuousLinearMap‖ *
      ‖S.pinv.toEuclideanLin.toContinuousLinearMap‖ := fun S ↦ by
    rw [matCondNumber_eq_div S (Nat.pos_of_ne_zero hν),
      opNorm_toEuclideanLin_eq_singularValuesVec_zero S (Nat.pos_of_ne_zero hν),
      opNorm_pinv_eq_inv_minPosSingularValue, div_eq_mul_inv]
  have hclm : ∀ (a : ℝ) (A : Matrix m n ℝ),
      (a • A).toEuclideanLin.toContinuousLinearMap = a • A.toEuclideanLin.toContinuousLinearMap :=
    fun a A ↦ ContinuousLinearMap.ext fun _ ↦ by ext; simp
  have hclm' : ∀ (a : ℝ) (A : Matrix n m ℝ),
      (a • A).toEuclideanLin.toContinuousLinearMap = a • A.toEuclideanLin.toContinuousLinearMap :=
    fun a A ↦ ContinuousLinearMap.ext fun _ ↦ by ext; simp
  rw [hmc, hmc, Matrix.pinv_smul c W, hclm, hclm', norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_mul_mul_comm, ← abs_mul, mul_inv_cancel₀ hc, abs_one, one_mul]

/-- Every rank-1 matrix has generalized condition number `1`. -/
theorem matCondNumber_eq_one_of_rank_eq_one [DecidableEq m] [DecidableEq n] {S : Matrix m n ℝ}
    (hr : S.rank = 1) : matCondNumber S = 1 := by
  have hν : 0 < min (Fintype.card m) (Fintype.card n) := by have := rank_le_min_card S; omega
  rw [matCondNumber_eq_div S hν, minPosSingularValue_eq_singularValuesVec_rank_sub_one (by omega),
    show (⟨S.rank - 1, lt_of_lt_of_le (Nat.sub_lt (by omega) Nat.one_pos) (rank_le_min_card S)⟩ :
      Fin _) = ⟨0, hν⟩ from Fin.ext (by dsimp; omega),
    div_self ((singularValuesVec_pos_iff_lt_rank S ⟨0, hν⟩).2 (by dsimp; omega)).ne']

/-- Equivalence between `1 < \kappa(S)` and `2 \le S.rank` under a unique top singular value. -/
theorem one_lt_matCondNumber_iff_two_le_rank_of_unique_max [DecidableEq m] [DecidableEq n]
    {S : Matrix m n ℝ} (hν : 0 < min (Fintype.card m) (Fintype.card n))
    (huniq : ∀ i : Fin (min (Fintype.card m) (Fintype.card n)),
      i ≠ ⟨0, hν⟩ → S.singularValuesVec i < S.singularValuesVec ⟨0, hν⟩) :
    1 < matCondNumber S ↔ 2 ≤ S.rank := by
  refine ⟨fun hκ ↦ ?_, fun hr2 ↦ ?_⟩
  · have hrpos := rank_pos_of_ne_zero (S := S) fun h ↦ by rw [h, matCondNumber_zero] at hκ; linarith
    by_contra hlt; rw [matCondNumber_eq_one_of_rank_eq_one (by omega)] at hκ; exact lt_irrefl 1 hκ
  · rw [matCondNumber_eq_div S hν, minPosSingularValue_eq_singularValuesVec_rank_sub_one (by omega),
      one_lt_div ((singularValuesVec_pos_iff_lt_rank S _).2 (by dsimp; omega))]
    exact huniq _ fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega

private lemma descent_scale_ratio_eq {lam νR : ℝ} (hd : 1 + lam * νR⁻¹ ≠ 0) :
    (1 + lam * (νR⁻¹ - 1)) / (1 + lam * νR⁻¹) = 1 - lam / (1 + lam * νR⁻¹) := by
  rw [div_eq_iff hd, sub_mul, one_mul, div_mul_cancel₀ _ hd]; ring

private lemma descent_ratio_le_iff {lam νR a b : ℝ} (hb : 0 < b) (hd : 0 < 1 + lam * νR⁻¹) :
    a / b ≤ 1 - lam / (1 + lam * νR⁻¹) ↔ (1 + lam * νR⁻¹) * a ≤ (1 + lam * (νR⁻¹ - 1)) * b := by
  rw [← descent_scale_ratio_eq hd.ne', div_le_div_iff₀ hb hd, mul_comm a]

private lemma descentDiagVec_le_one_of_ne_zero [DecidableEq n] {lam : ℝ} {S : Matrix m n ℝ}
    (hν : 0 < min (Fintype.card m) (Fintype.card n)) (hrank : 2 ≤ S.rank)
    (hc₁ : 0 ≤ 1 + lam * ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)⁻¹)
    {j : Fin (min (Fintype.card m) (Fintype.card n))} (hj : j ≠ ⟨0, hν⟩) :
    descentDiagVec lam S hν j ≤
      descentDiagVec lam S hν ⟨1, lt_of_lt_of_le (by omega) (rank_le_min_card S)⟩ := by
  rw [descentDiagVec_apply_ne _ _ _ hj, descentDiagVec_apply_ne _ _ _ (by simp [Fin.ext_iff])]
  exact mul_le_mul_of_nonneg_left (Matrix.singularValuesVec_antitone S
    (Fin.le_def.2 (Nat.one_le_iff_ne_zero.2 fun h ↦ hj (Fin.ext h)))) hc₁

private lemma condRegDescentStep_spectral_apply [DecidableEq m] [DecidableEq n] {S : Matrix m n ℝ}
    (hν : 0 < min (Fintype.card m) (Fintype.card n)) (hrank : 2 ≤ S.rank)
    (huniq : ∀ i : Fin (min (Fintype.card m) (Fintype.card n)),
      i ≠ ⟨0, hν⟩ → S.singularValuesVec i < S.singularValuesVec ⟨0, hν⟩) {lam : ℝ}
    (hc₀_pos : 0 < 1 + lam * (((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)⁻¹ - 1))
    {iMax : Fin (min (Fintype.card m) (Fintype.card n))}
    (hiMax_pos : 0 < descentDiagVec lam S hν iMax)
    (hiMax : ∀ j, descentDiagVec lam S hν j ≤ descentDiagVec lam S hν iMax)
    (hc₁_pos : 0 < 1 + lam * ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)⁻¹)
    (hbot : (1 + lam * ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)⁻¹) * S.singularValuesVec
        ⟨S.rank - 1, lt_of_lt_of_le (Nat.sub_lt (by omega) Nat.one_pos) (rank_le_min_card S)⟩ ≤
      (1 + lam * (((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)⁻¹ - 1)) *
        S.singularValuesVec ⟨0, hν⟩) :
    (condRegDescentStep lam S).rank = S.rank ∧
      matCondNumber (condRegDescentStep lam S) = (descentDiagVec lam S hν iMax /
        ((1 + lam * ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)⁻¹) *
          S.singularValuesVec ⟨0, hν⟩)) * matCondNumber S := by
  let q := min (Fintype.card m) (Fintype.card n); have hk_le : S.rank ≤ q := rank_le_min_card S
  let i₀ : Fin q := ⟨0, hν⟩
  let ik : Fin q := ⟨S.rank - 1, lt_of_lt_of_le (Nat.sub_lt (by omega) Nat.one_pos) hk_le⟩
  have hik_ne : ik ≠ i₀ := fun h ↦ by have := congrArg Fin.val h; dsimp [ik, i₀] at this; omega
  have hσₖ_pos : 0 < S.singularValuesVec ik :=
    (singularValuesVec_pos_iff_lt_rank S ik).2 (by dsimp [ik]; omega)
  have hσ₀_pos : 0 < S.singularValuesVec i₀ :=
    lt_of_lt_of_le hσₖ_pos (Matrix.singularValuesVec_antitone S (Nat.zero_le _))
  obtain ⟨U, V, hS⟩ := Matrix.exists_svd_diagRect S
  let M := condRegDescentStep lam S; let y := descentDiagVec lam S hν
  have hy_nn j : 0 ≤ y j := if hj : j = i₀ then hj ▸ (by
      rw [descentDiagVec_apply_zero]; exact mul_nonneg hc₀_pos.le hσ₀_pos.le)
    else by rw [descentDiagVec_apply_ne _ _ _ hj]
            exact mul_nonneg hc₁_pos.le (Matrix.singularValuesVec_nonneg S j)
  obtain ⟨τ, hτ⟩ := Matrix.exists_perm_singularValuesVec_diagRect (m := m) (n := n) y
  have hM_perm i : M.singularValuesVec i = y (τ i) := by
    rw [show M = (U : Matrix m m ℝ) * Matrix.diagRect m n y * (V : Matrix n n ℝ)ᵀ from
        condRegDescentStep_svd_diagRect lam hν huniq hS,
      Matrix.singularValuesVec_orthogonal_mul U _ ⟨_, orthogonalGroup_transpose V⟩,
      hτ i, abs_of_nonneg (hy_nn _)]
  have htop : M.singularValuesVec i₀ = y iMax := le_antisymm (hM_perm i₀ ▸ hiMax _)
    ((by rw [hM_perm, τ.apply_symm_apply] : y iMax = M.singularValuesVec (τ.symm iMax)).trans_le
      (Matrix.singularValuesVec_antitone M (Nat.zero_le _)))
  have hM0 : M ≠ 0 :=
    fun h0 ↦ hiMax_pos.ne' (by simpa [h0, Matrix.singularValuesVec_zero] using htop.symm)
  have hk_pos j : 0 < y j ↔ (j : ℕ) < S.rank := if hj : j = i₀ then hj ▸ (by
      rw [descentDiagVec_apply_zero]; exact ⟨fun _ ↦ by dsimp [i₀]; omega, fun _ ↦ mul_pos
        hc₀_pos hσ₀_pos⟩)
    else by rw [descentDiagVec_apply_ne _ _ _ hj, ← singularValuesVec_pos_iff_lt_rank S j,
      mul_pos_iff_of_pos_left hc₁_pos]
  have hrank' : M.rank = S.rank := by
    rw [← min_eq_right (rank_le_min_card M), ← Fin.card_filter_val_lt,
      show (Finset.univ.filter fun i : Fin q ↦ (i : ℕ) < M.rank) =
        Finset.univ.filter fun i : Fin q ↦ 0 < M.singularValuesVec i from Finset.ext fun i ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            singularValuesVec_pos_iff_lt_rank],
      Finset.card_bij (fun i _ ↦ τ i) (fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (hk_pos _).1 (hM_perm i ▸ (Finset.mem_filter.1 hi).2)⟩) (fun _ _ _ _ h ↦ τ.injective h)
      (fun j hj ↦ ⟨τ.symm j, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        rw [hM_perm, τ.apply_symm_apply]; exact (hk_pos j).2 (Finset.mem_filter.1 hj).2⟩,
        τ.apply_symm_apply j⟩), Fin.card_filter_val_lt, min_eq_right hk_le]
  have hmin : M.minPosSingularValue = y ik := by
    have hleast := Matrix.isLeast_minPosSingularValue hM0
    refine le_antisymm (hleast.2 ⟨⟨(τ.symm ik).1, by
      change M.singularValuesVec (τ.symm ik) = y ik; rw [hM_perm, τ.apply_symm_apply]⟩,
      by rw [descentDiagVec_apply_ne _ _ _ hik_ne]; exact mul_pos hc₁_pos hσₖ_pos⟩) ?_
    obtain ⟨⟨j, hj⟩, hjpos⟩ := hleast.1
    have hj_lt : j < q := Nat.lt_of_not_ge fun hge ↦ hjpos.ne' <| hj ▸
      (LinearMap.singularValues_eq_zero_iff_le_finrank_range _).2 (by
        rw [← Matrix.rank_eq_finrank_range_toEuclideanLin]; exact (rank_le_min_card M).trans hge)
    have hmin_eq : M.minPosSingularValue = y (τ ⟨j, hj_lt⟩) := hj ▸ hM_perm ⟨j, hj_lt⟩
    rw [hmin_eq, descentDiagVec_apply_ne _ _ _ hik_ne]; by_cases hj' : τ ⟨j, hj_lt⟩ = i₀
    · rw [hj', descentDiagVec_apply_zero]; exact hbot
    · have hj_rk := (singularValuesVec_pos_iff_lt_rank S _).1 <| (mul_pos_iff_of_pos_left hc₁_pos).1
        (by have := hmin_eq ▸ Matrix.minPosSingularValue_pos_iff.2 hM0
            rwa [descentDiagVec_apply_ne _ _ _ hj'] at this)
      rw [descentDiagVec_apply_ne _ _ _ hj']
      exact mul_le_mul_of_nonneg_left (Matrix.singularValuesVec_antitone S
        (by change (τ ⟨j, hj_lt⟩ : ℕ) ≤ S.rank - 1; omega)) hc₁_pos.le
  refine ⟨hrank', ?_⟩
  rw [matCondNumber_eq_div M hν, htop, hmin, descentDiagVec_apply_ne _ _ _ hik_ne,
    matCondNumber_eq_div S hν, minPosSingularValue_eq_singularValuesVec_rank_sub_one (by omega)]
  change y iMax / ((1 + lam * (q : ℝ)⁻¹) * S.singularValuesVec ik) =
    (y iMax / ((1 + lam * (q : ℝ)⁻¹) * S.singularValuesVec i₀)) *
      (S.singularValuesVec i₀ / S.singularValuesVec ik)
  field_simp [hc₁_pos.ne', hσ₀_pos.ne', hσₖ_pos.ne']

/-- **Appendix C.4, Case 1**. -/
theorem condRegDescentStep_rank_and_matCondNumber_case1 [DecidableEq m] [DecidableEq n]
    {S : Matrix m n ℝ} (hν : 0 < min (Fintype.card m) (Fintype.card n)) (hrank : 2 ≤ S.rank)
    (huniq : ∀ i : Fin (min (Fintype.card m) (Fintype.card n)),
      i ≠ ⟨0, hν⟩ → S.singularValuesVec i < S.singularValuesVec ⟨0, hν⟩) {lam : ℝ} (hlam : 0 < lam)
    (hcase1 : S.singularValuesVec ⟨1, lt_of_lt_of_le (by omega) (rank_le_min_card S)⟩ /
        S.singularValuesVec ⟨0, hν⟩ ≤
      1 - lam / (1 + lam * ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)⁻¹)) :
    (condRegDescentStep lam S).rank = S.rank ∧
      matCondNumber (condRegDescentStep lam S) =
        (1 - lam / (1 + lam * ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)⁻¹)) *
          matCondNumber S ∧
      matCondNumber (condRegDescentStep lam S) < matCondNumber S := by
  let q := min (Fintype.card m) (Fintype.card n); let νR : ℝ := (q : ℝ)
  let i₀ : Fin q := ⟨0, hν⟩; let i₁ : Fin q := ⟨1, lt_of_lt_of_le (by omega) (rank_le_min_card S)⟩
  have hσ₁_pos : 0 < S.singularValuesVec i₁ :=
    (singularValuesVec_pos_iff_lt_rank S i₁).2 (by dsimp [i₁]; omega)
  have hσ₀_pos : 0 < S.singularValuesVec i₀ := lt_trans hσ₁_pos (huniq i₁ (by simp [Fin.ext_iff]))
  have hc₁_pos : 0 < 1 + lam * νR⁻¹ := add_pos_of_pos_of_nonneg zero_lt_one (by positivity)
  have htop_ge := (descent_ratio_le_iff hσ₀_pos hc₁_pos).1 hcase1
  have hc₀_pos : 0 < 1 + lam * (νR⁻¹ - 1) :=
    (mul_pos_iff_of_pos_right hσ₀_pos).1 (lt_of_lt_of_le (mul_pos hc₁_pos hσ₁_pos) htop_ge)
  have hiMax j : descentDiagVec lam S hν j ≤ descentDiagVec lam S hν i₀ :=
    if hj : j = i₀ then hj ▸ le_rfl else (descentDiagVec_le_one_of_ne_zero hν hrank hc₁_pos.le
      hj).trans (by rw [descentDiagVec_apply_ne _ _ _ (by simp [Fin.ext_iff]),
        descentDiagVec_apply_zero]; exact htop_ge)
  obtain ⟨hrank', hκ'⟩ := condRegDescentStep_spectral_apply hν hrank huniq hc₀_pos
    (by rw [descentDiagVec_apply_zero]; exact mul_pos hc₀_pos hσ₀_pos) hiMax hc₁_pos
    ((mul_le_mul_of_nonneg_left (Matrix.singularValuesVec_antitone S (Fin.le_def.2
      (by dsimp [i₁]; omega))) hc₁_pos.le).trans htop_ge)
  rw [descentDiagVec_apply_zero, mul_div_mul_right _ _ hσ₀_pos.ne',
    descent_scale_ratio_eq hc₁_pos.ne'] at hκ'
  have hS0 : S ≠ 0 := fun h ↦ by simp [h] at hrank
  exact ⟨hrank', hκ', by nlinarith [div_pos hlam hc₁_pos, one_le_matCondNumber hS0]⟩

/-- **Appendix C.4, Case 2**. -/
theorem condRegDescentStep_rank_and_matCondNumber_case2 [DecidableEq m] [DecidableEq n]
    {S : Matrix m n ℝ} (hν : 0 < min (Fintype.card m) (Fintype.card n)) (hrank : 2 ≤ S.rank)
    (huniq : ∀ i : Fin (min (Fintype.card m) (Fintype.card n)),
      i ≠ ⟨0, hν⟩ → S.singularValuesVec i < S.singularValuesVec ⟨0, hν⟩) {lam : ℝ} (_hlam : 0 < lam)
    (hcase2_top : 1 - lam / (1 + lam * ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)⁻¹) ≤
      S.singularValuesVec ⟨1, lt_of_lt_of_le (by omega) (rank_le_min_card S)⟩ /
        S.singularValuesVec ⟨0, hν⟩)
    (hcase2_bot : (matCondNumber S)⁻¹ ≤
      1 - lam / (1 + lam * ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)⁻¹)) :
    (condRegDescentStep lam S).rank = S.rank ∧
      matCondNumber (condRegDescentStep lam S) =
        (S.singularValuesVec ⟨1, lt_of_lt_of_le (by omega) (rank_le_min_card S)⟩ /
          S.singularValuesVec ⟨0, hν⟩) * matCondNumber S ∧
      matCondNumber (condRegDescentStep lam S) < matCondNumber S := by
  let q := min (Fintype.card m) (Fintype.card n); let νR : ℝ := (q : ℝ)
  let i₀ : Fin q := ⟨0, hν⟩; let i₁ : Fin q := ⟨1, lt_of_lt_of_le (by omega) (rank_le_min_card S)⟩
  let ik : Fin q :=
    ⟨S.rank - 1, lt_of_lt_of_le (Nat.sub_lt (by omega) Nat.one_pos) (rank_le_min_card S)⟩
  have hi₁_ne : i₁ ≠ i₀ := by simp [i₁, i₀, Fin.ext_iff]
  have hσₖ_pos : 0 < S.singularValuesVec ik :=
    (singularValuesVec_pos_iff_lt_rank S ik).2 (by dsimp [ik]; omega)
  have hσ₁_lt : S.singularValuesVec i₁ < S.singularValuesVec i₀ := huniq i₁ hi₁_ne
  have hσ₀_pos : 0 < S.singularValuesVec i₀ :=
    lt_trans ((singularValuesVec_pos_iff_lt_rank S i₁).2 (by dsimp [i₁]; omega)) hσ₁_lt
  have hc₁_pos : 0 < 1 + lam * νR⁻¹ := add_pos_of_pos_of_nonneg zero_lt_one (by positivity)
  have htop_le : (1 + lam * (νR⁻¹ - 1)) * S.singularValuesVec i₀ ≤
      (1 + lam * νR⁻¹) * S.singularValuesVec i₁ := by
    rw [← descent_scale_ratio_eq hc₁_pos.ne', div_le_div_iff₀ hc₁_pos hσ₀_pos,
      mul_comm (S.singularValuesVec i₁)] at hcase2_top; exact hcase2_top
  rw [matCondNumber_eq_div S hν, minPosSingularValue_eq_singularValuesVec_rank_sub_one (by omega),
    inv_div] at hcase2_bot
  have hbot_le := (descent_ratio_le_iff hσ₀_pos hc₁_pos).1 hcase2_bot
  have hc₀_pos : 0 < 1 + lam * (νR⁻¹ - 1) :=
    (mul_pos_iff_of_pos_right hσ₀_pos).1 (lt_of_lt_of_le (mul_pos hc₁_pos hσₖ_pos) hbot_le)
  have hiMax j : descentDiagVec lam S hν j ≤ descentDiagVec lam S hν i₁ := if hj : j = i₀ then
    hj ▸ by rw [descentDiagVec_apply_zero, descentDiagVec_apply_ne _ _ _ hi₁_ne]; exact htop_le
    else descentDiagVec_le_one_of_ne_zero hν hrank hc₁_pos.le hj
  obtain ⟨hrank', hκ'⟩ := condRegDescentStep_spectral_apply hν hrank huniq hc₀_pos
    (by rw [descentDiagVec_apply_ne _ _ _ hi₁_ne]
        exact mul_pos hc₁_pos ((singularValuesVec_pos_iff_lt_rank S i₁).2 (by dsimp [i₁]; omega)))
    hiMax hc₁_pos hbot_le
  have hκ_eq : matCondNumber (condRegDescentStep lam S) =
      (S.singularValuesVec i₁ / S.singularValuesVec i₀) * matCondNumber S := by
    rw [hκ', descentDiagVec_apply_ne _ _ _ hi₁_ne]
    change ((1 + lam * νR⁻¹) * S.singularValuesVec i₁) /
      ((1 + lam * νR⁻¹) * S.singularValuesVec i₀) * matCondNumber S = _
    rw [mul_div_mul_left _ _ hc₁_pos.ne']
  have hS0 : S ≠ 0 := fun h ↦ by simp [h] at hrank
  exact ⟨hrank', hκ_eq, by nlinarith [(div_lt_one hσ₀_pos).2 hσ₁_lt, one_le_matCondNumber hS0]⟩

/-- **Repaired Theorem 3.2**. -/
theorem exists_step_matCondNumber_lt_of_unique_max [DecidableEq m] [DecidableEq n]
    {S : Matrix m n ℝ} (hν : 0 < min (Fintype.card m) (Fintype.card n)) (hrank : 2 ≤ S.rank)
    (huniq : ∀ i : Fin (min (Fintype.card m) (Fintype.card n)),
      i ≠ ⟨0, hν⟩ → S.singularValuesVec i < S.singularValuesVec ⟨0, hν⟩) :
    ∃ L ∈ Set.Ioc (0 : ℝ) 1, ∀ lam ∈ Set.Ioc 0 L,
      matCondNumber (condRegDescentStep lam S) < matCondNumber S := by
  let q := min (Fintype.card m) (Fintype.card n); let νR : ℝ := (q : ℝ)
  have hνR1 : (1 : ℝ) < νR := by
    change (1 : ℝ) < (q : ℝ); exact_mod_cast (by have := rank_le_min_card S; omega : 1 < q)
  let i₁ : Fin q := ⟨1, lt_of_lt_of_le (by omega) (rank_le_min_card S)⟩
  let σ₀ := S.singularValuesVec ⟨0, hν⟩; let σ₁ := S.singularValuesVec i₁
  have hσ₁_lt : σ₁ < σ₀ := huniq i₁ (by simp [i₁, Fin.ext_iff])
  have hσ₀_pos : 0 < σ₀ := lt_of_le_of_lt (Matrix.singularValuesVec_nonneg S i₁) hσ₁_lt
  let den := (1 - νR⁻¹) * σ₀ + νR⁻¹ * σ₁
  have hden_pos : 0 < den := add_pos_of_pos_of_nonneg
    (mul_pos (sub_pos.2 (inv_lt_one_of_one_lt₀ hνR1)) hσ₀_pos)
    (mul_nonneg (inv_pos.2 (lt_trans zero_lt_one hνR1)).le (Matrix.singularValuesVec_nonneg S i₁))
  refine ⟨min 1 ((σ₀ - σ₁) / den),
    ⟨lt_min zero_lt_one (div_pos (sub_pos.2 hσ₁_lt) hden_pos), min_le_left _ _⟩,
    fun lam ⟨hlam_pos, hlam_le⟩ ↦
      (condRegDescentStep_rank_and_matCondNumber_case1 hν hrank huniq hlam_pos ?_).2.2⟩
  rw [descent_ratio_le_iff hσ₀_pos (by positivity)]
  have hmul : lam * den ≤ σ₀ - σ₁ := (le_div_iff₀ hden_pos).1 (hlam_le.trans (min_le_right _ _))
  dsimp [den] at hmul; linarith

/-- Condition-number formulation of the repaired Theorem 3.2. -/
theorem exists_step_matCondNumber_lt_of_one_lt_cond [DecidableEq m] [DecidableEq n]
    {S : Matrix m n ℝ} (hν : 0 < min (Fintype.card m) (Fintype.card n)) (hκ : 1 < matCondNumber S)
    (huniq : ∀ i : Fin (min (Fintype.card m) (Fintype.card n)),
      i ≠ ⟨0, hν⟩ → S.singularValuesVec i < S.singularValuesVec ⟨0, hν⟩) :
    ∃ L ∈ Set.Ioc (0 : ℝ) 1, ∀ lam ∈ Set.Ioc 0 L,
      matCondNumber (condRegDescentStep lam S) < matCondNumber S :=
  exists_step_matCondNumber_lt_of_unique_max hν
    ((one_lt_matCondNumber_iff_two_le_rank_of_unique_max hν huniq).1 hκ) huniq
end RankSpectrumAndDescent

section RegularizedOptimizationObjectives
variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

/-- **Section 4.1 Regularized Matrix Least Squares objective** (Equation (4.1)). -/
noncomputable def regLeastSquaresLoss [DecidableEq n] (X : Matrix n p ℝ) (Y : Matrix m p ℝ)
    (lam : ℝ) (W : Matrix m n ℝ) : ℝ := ‖W * X - Y‖ ^ 2 + lam * condRegularizer W

theorem regLeastSquaresLoss_nonneg [DecidableEq n] (X : Matrix n p ℝ) (Y : Matrix m p ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (W : Matrix m n ℝ) : 0 ≤ regLeastSquaresLoss X Y lam W :=
  add_nonneg (sq_nonneg _) (mul_nonneg hlam (condRegularizer_nonneg W))

/-- Fréchet derivative of `regLeastSquaresLoss X Y lam`. -/
theorem hasFDerivAt_regLeastSquaresLoss [DecidableEq n] (X : Matrix n p ℝ) (Y : Matrix m p ℝ)
    (lam : ℝ) {W : Matrix m n ℝ} (hν : 0 < min (Fintype.card m) (Fintype.card n))
    (huniq : ∀ i : Fin (min (Fintype.card m) (Fintype.card n)),
      i ≠ ⟨0, hν⟩ → W.singularValuesVec i < W.singularValuesVec ⟨0, hν⟩) :
    HasFDerivAt (regLeastSquaresLoss X Y lam) (Matrix.frobeniusDualCLM ((2 : ℝ) •
      ((W * X - Y) * Xᵀ) + lam • gradient (condRegularizer : Matrix m n ℝ → ℝ) W)) W := by
  classical obtain ⟨_, _, hW⟩ := Matrix.exists_svd_diagRect W
  have hreg := @hasFDerivAt_condRegularizer_svd_diagRect m n _ _ (Classical.decEq m) _ W hν huniq
    _ _ hW
  rw [← @gradient_condRegularizer_svd_diagRect m n _ _ (Classical.decEq m) _ W hν huniq _ _ hW]
    at hreg
  refine ((hasFDerivAt_frobenius_mul_sub_sq X Y W).add (hreg.const_mul lam)).congr_fderiv
    (ContinuousLinearMap.ext fun H ↦ ?_)
  change Matrix.frobeniusDualCLM _ H + lam * Matrix.frobeniusDualCLM _ H =
    Matrix.frobeniusDualCLM _ H
  simp only [Matrix.frobeniusDualCLM_apply, inner_add_left, Matrix.frobenius_inner_smul_left,
    conj_trivial]

/-- **Section 4.1 Gradient of Regularized Matrix Least Squares**. -/
theorem gradient_regLeastSquaresLoss [DecidableEq n] (X : Matrix n p ℝ) (Y : Matrix m p ℝ)
    (lam : ℝ) {W : Matrix m n ℝ} (hν : 0 < min (Fintype.card m) (Fintype.card n))
    (huniq : ∀ i : Fin (min (Fintype.card m) (Fintype.card n)),
      i ≠ ⟨0, hν⟩ → W.singularValuesVec i < W.singularValuesVec ⟨0, hν⟩) :
    gradient (regLeastSquaresLoss X Y lam) W =
      (2 : ℝ) • ((W * X - Y) * Xᵀ) + lam • gradient (condRegularizer : Matrix m n ℝ → ℝ) W :=
  (hasGradientAt_of_frobeniusDualCLM (hasFDerivAt_regLeastSquaresLoss X Y lam hν huniq)).gradient

/-- **Appendix D Tikhonov-regularized least squares objective**. -/
noncomputable def tikhonovLeastSquaresLoss (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (lam : ℝ)
    (W : Matrix m n ℝ) : ℝ := ‖W * X - Y‖ ^ 2 + lam * ‖W‖ ^ 2

/-- Gradient of the half-squared Frobenius penalty `W ↦ (1 / 2) ‖W‖_F^2` is `W`. -/
theorem gradient_half_frobenius_norm_sq (W : Matrix m n ℝ) :
    gradient (fun Z : Matrix m n ℝ ↦ (1 / 2 : ℝ) * ‖Z‖ ^ 2) W = W := by
  have hnf : HasFDerivAt (fun Z : Matrix m n ℝ ↦ ‖Z‖ ^ 2) (Matrix.frobeniusDualCLM ((2 : ℝ) • W))
      W := by classical simpa using hasFDerivAt_frobenius_mul_sub_sq (1 : Matrix n n ℝ) 0 W
  refine (hasGradientAt_of_frobeniusDualCLM ((hnf.const_mul (1 / 2 : ℝ)).congr_fderiv
    (ContinuousLinearMap.ext fun H ↦ ?_))).gradient
  change (1 / 2 : ℝ) * Matrix.frobeniusDualCLM ((2 : ℝ) • W) H = Matrix.frobeniusDualCLM W H
  simp only [Matrix.frobeniusDualCLM_apply, Matrix.frobenius_inner_smul_left, conj_trivial]; ring

/-- **Appendix D Contrast**: gradient descent on `(1/2)‖W‖_F^2` leaves `\kappa(W)` invariant for
`λ ≠ 1`. -/
theorem matCondNumber_tikhonovDescentStep [DecidableEq m] [DecidableEq n] {lam : ℝ}
    (hlam : lam ≠ 1) (W : Matrix m n ℝ) :
    matCondNumber (W - lam • gradient (fun Z : Matrix m n ℝ ↦ (1 / 2 : ℝ) * ‖Z‖ ^ 2) W) =
      matCondNumber W := by
  rw [gradient_half_frobenius_norm_sq W,
    show W - lam • W = (1 - lam) • W by rw [sub_smul, one_smul]]
  exact matCondNumber_smul (sub_ne_zero.2 hlam.symm) W

/-- Exact quadratic expansion of `tikhonovLeastSquaresLoss` around `W`. -/
theorem tikhonovLeastSquaresLoss_add_eq (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (lam : ℝ)
    (W H : Matrix m n ℝ) :
    tikhonovLeastSquaresLoss X Y lam (W + H) = tikhonovLeastSquaresLoss X Y lam W +
      2 * Matrix.frobeniusInnerBilin m n ((W * X - Y) * Xᵀ + lam • W) H +
      (‖H * X‖ ^ 2 + lam * ‖H‖ ^ 2) := by
  simp only [tikhonovLeastSquaresLoss, Matrix.add_mul, Matrix.frobeniusInnerBilin_apply]
  rw [show (W * X + H * X) - Y = (W * X - Y) + H * X by abel, norm_add_sq_real, norm_add_sq_real,
    frobenius_inner_mul_right]
  simp only [inner_add_left, Matrix.frobenius_inner_smul_left, conj_trivial]; ring

omit [Fintype m] in
private lemma tikhonov_grad_eq [DecidableEq n] (X : Matrix n p ℝ) (Y : Matrix m p ℝ)
    (lam : ℝ) (W : Matrix m n ℝ) :
    (W * X - Y) * Xᵀ + lam • W = W * (X * Xᵀ + lam • (1 : Matrix n n ℝ)) - Y * Xᵀ := by
  rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc]; abel

/-- **Appendix D Normal equation characterization for Tikhonov least squares** (`0 < λ`). -/
theorem isMinOn_tikhonovLeastSquaresLoss_iff_normalEq [DecidableEq n]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) {lam : ℝ} (hlam : 0 < lam) (W : Matrix m n ℝ) :
    (∀ W' : Matrix m n ℝ,
      tikhonovLeastSquaresLoss X Y lam W ≤ tikhonovLeastSquaresLoss X Y lam W') ↔
      W * (X * Xᵀ + lam • (1 : Matrix n n ℝ)) = Y * Xᵀ := by
  refine ⟨fun hmin ↦ ?_, fun heq W' ↦ ?_⟩
  · by_contra hne; let G := (W * X - Y) * Xᵀ + lam • W
    have hG : G ≠ 0 := fun hz ↦ hne <| sub_eq_zero.1 <| by rw [← tikhonov_grad_eq]; exact hz
    have hG2 : 0 < ‖G‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hG)
    let den := ‖G * X‖ ^ 2 + lam * ‖G‖ ^ 2
    have hden : 0 < den := by linarith [mul_pos hlam hG2, sq_nonneg ‖G * X‖]
    have hstep := hmin (W + (-(‖G‖ ^ 2 / den)) • G)
    rw [tikhonovLeastSquaresLoss_add_eq, Matrix.frobeniusInnerBilin_apply, real_inner_comm,
      Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, Matrix.smul_mul,
      norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs] at hstep
    have hneg : 2 * (-(‖G‖ ^ 2 / den) * ‖G‖ ^ 2) +
        ((-(‖G‖ ^ 2 / den)) ^ 2 * ‖G * X‖ ^ 2 + lam * ((-(‖G‖ ^ 2 / den)) ^ 2 * ‖G‖ ^ 2)) =
        -((‖G‖ ^ 2) ^ 2 / den) := by dsimp [den]; field_simp [hden.ne']; ring
    linarith [div_pos (sq_pos_of_pos hG2) hden]
  · rw [show W' = W + (W' - W) by abel, tikhonovLeastSquaresLoss_add_eq, tikhonov_grad_eq, heq,
      sub_self, map_zero, LinearMap.zero_apply, mul_zero, add_zero]
    linarith [sq_nonneg ‖(W' - W) * X‖, mul_nonneg hlam.le (sq_nonneg ‖W' - W‖)]

/-- Strict uniqueness of the Tikhonov least-squares minimizer when `0 < λ`. -/
theorem strict_min_tikhonovLeastSquaresLoss_of_normalEq [DecidableEq n]
    {X : Matrix n p ℝ} {Y : Matrix m p ℝ} {lam : ℝ} (hlam : 0 < lam) {W W' : Matrix m n ℝ}
    (heq : W * (X * Xᵀ + lam • (1 : Matrix n n ℝ)) = Y * Xᵀ) (hne : W' ≠ W) :
    tikhonovLeastSquaresLoss X Y lam W < tikhonovLeastSquaresLoss X Y lam W' := by
  rw [show W' = W + (W' - W) by abel, tikhonovLeastSquaresLoss_add_eq,
    show (W * X - Y) * Xᵀ + lam • W = 0 by rw [tikhonov_grad_eq, heq, sub_self],
    map_zero, LinearMap.zero_apply, mul_zero, add_zero]
  linarith [mul_pos hlam (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne))),
    sq_nonneg ‖(W' - W) * X‖]

/-- **Section 4.2 Multi-layer regularized objective**. -/
noncomputable def multiLayerRegLoss {L : Type*} [Fintype L] {m n : L → Type*}
    [∀ l, Fintype (m l)] [∀ l, Fintype (n l)] [∀ l, DecidableEq (n l)]
    (dataLoss : ℝ) (alpha : L → ℝ) (W : ∀ l, Matrix (m l) (n l) ℝ) : ℝ :=
  dataLoss + ∑ l : L, alpha l * condRegularizer (W l)

theorem dataLoss_le_multiLayerRegLoss {L : Type*} [Fintype L] {m n : L → Type*}
    [∀ l, Fintype (m l)] [∀ l, Fintype (n l)] [∀ l, DecidableEq (n l)] (dataLoss : ℝ)
    {alpha : L → ℝ} (halpha : ∀ l, 0 ≤ alpha l) (W : ∀ l, Matrix (m l) (n l) ℝ) :
    dataLoss ≤ multiLayerRegLoss dataLoss alpha W :=
  le_add_of_nonneg_right <| Finset.sum_nonneg fun l _ ↦
    mul_nonneg (halpha l) (condRegularizer_nonneg _)

theorem multiLayerRegLoss_eq_dataLoss_iff {L : Type*} [Fintype L] {m n : L → Type*}
    [∀ l, Fintype (m l)] [∀ l, Fintype (n l)] [∀ l, DecidableEq (m l)] [∀ l, DecidableEq (n l)]
    (dataLoss : ℝ) {alpha : L → ℝ} (halpha : ∀ l, 0 ≤ alpha l)
    {W : ∀ l, Matrix (m l) (n l) ℝ} (hW : ∀ l, W l ≠ 0) :
    multiLayerRegLoss dataLoss alpha W = dataLoss ↔ ∀ l, 0 < alpha l →
      (W l).rank = min (Fintype.card (m l)) (Fintype.card (n l)) ∧ matCondNumber (W l) = 1 := by
  rw [multiLayerRegLoss, add_eq_left, Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
    mul_nonneg (halpha l) (condRegularizer_nonneg (W l))]
  exact ⟨fun h l hl ↦ (condRegularizer_eq_zero_iff (hW l)).1
      ((mul_eq_zero.1 (h l (Finset.mem_univ l))).resolve_left hl.ne'),
    fun h l _ ↦ (eq_or_lt_of_le (halpha l)).elim (fun ha ↦ by rw [← ha, zero_mul]) fun ha ↦ by
      rw [(condRegularizer_eq_zero_iff (hW l)).2 (h l ha), mul_zero]⟩

section Autoencoder
variable {inp h1 h2 : Type*} [Fintype inp] [Fintype h1] [Fintype h2]
  [DecidableEq inp] [DecidableEq h1] [DecidableEq h2]

/-- **Section 4.3 Two-layer autoencoder regularized objective** (Equation (4.3)). -/
noncomputable def autoencoderRegLoss (dataLoss lam1 lam2 : ℝ) (E1 : Matrix h1 inp ℝ)
    (E2 : Matrix h2 h1 ℝ) (D2 : Matrix h1 h2 ℝ) (D1 : Matrix inp h1 ℝ) : ℝ :=
  dataLoss + lam1 * (condRegularizer E1 + condRegularizer D1) +
    lam2 * (condRegularizer E2 + condRegularizer D2)

/-- Literal display expression from Equation (4.3) (`r(E_2) + r(E_2)` typo in
`D_2`). -/
noncomputable def autoencoderRegLossLiteral (dataLoss lam1 lam2 : ℝ) (E1 : Matrix h1 inp ℝ)
    (E2 : Matrix h2 h1 ℝ) (D1 : Matrix inp h1 ℝ) : ℝ :=
  dataLoss + lam1 * (condRegularizer E1 + condRegularizer D1) +
    lam2 * (condRegularizer E2 + condRegularizer E2)

theorem autoencoderRegLoss_literal_typo_diff (dataLoss lam1 lam2 : ℝ) (E1 : Matrix h1 inp ℝ)
    (E2 : Matrix h2 h1 ℝ) (D2 : Matrix h1 h2 ℝ) (D1 : Matrix inp h1 ℝ) :
    autoencoderRegLossLiteral dataLoss lam1 lam2 E1 E2 D1 -
      autoencoderRegLoss dataLoss lam1 lam2 E1 E2 D2 D1 =
      lam2 * (condRegularizer E2 - condRegularizer D2) := by
  simp only [autoencoderRegLossLiteral, autoencoderRegLoss]; ring

theorem dataLoss_le_autoencoderRegLoss (dataLoss : ℝ) {lam1 lam2 : ℝ} (h1pos : 0 ≤ lam1)
    (h2pos : 0 ≤ lam2) (E1 : Matrix h1 inp ℝ) (E2 : Matrix h2 h1 ℝ) (D2 : Matrix h1 h2 ℝ)
    (D1 : Matrix inp h1 ℝ) : dataLoss ≤ autoencoderRegLoss dataLoss lam1 lam2 E1 E2 D2 D1 := by
  rw [autoencoderRegLoss]
  linarith [mul_nonneg h1pos (add_nonneg (condRegularizer_nonneg E1) (condRegularizer_nonneg D1)),
    mul_nonneg h2pos (add_nonneg (condRegularizer_nonneg E2) (condRegularizer_nonneg D2))]

theorem autoencoderRegLoss_eq_dataLoss_iff (dataLoss : ℝ) {lam1 lam2 : ℝ} (h1pos : 0 < lam1)
    (h2pos : 0 < lam2) {E1 : Matrix h1 inp ℝ} {E2 : Matrix h2 h1 ℝ} {D2 : Matrix h1 h2 ℝ}
    {D1 : Matrix inp h1 ℝ} (hE1 : E1 ≠ 0) (hE2 : E2 ≠ 0) (hD2 : D2 ≠ 0) (hD1 : D1 ≠ 0) :
    autoencoderRegLoss dataLoss lam1 lam2 E1 E2 D2 D1 = dataLoss ↔
      (E1.rank = min (Fintype.card h1) (Fintype.card inp) ∧ matCondNumber E1 = 1) ∧
      (E2.rank = min (Fintype.card h2) (Fintype.card h1) ∧ matCondNumber E2 = 1) ∧
      (D2.rank = min (Fintype.card h1) (Fintype.card h2) ∧ matCondNumber D2 = 1) ∧
      (D1.rank = min (Fintype.card inp) (Fintype.card h1) ∧ matCondNumber D1 = 1) := by
  rw [autoencoderRegLoss, add_assoc, add_eq_left,
    add_eq_zero_iff_of_nonneg (mul_nonneg h1pos.le (add_nonneg (condRegularizer_nonneg E1)
      (condRegularizer_nonneg D1))) (mul_nonneg h2pos.le (add_nonneg (condRegularizer_nonneg E2)
      (condRegularizer_nonneg D2))),
    mul_eq_zero, mul_eq_zero, or_iff_right h1pos.ne', or_iff_right h2pos.ne',
    add_eq_zero_iff_of_nonneg (condRegularizer_nonneg E1) (condRegularizer_nonneg D1),
    add_eq_zero_iff_of_nonneg (condRegularizer_nonneg E2) (condRegularizer_nonneg D2),
    condRegularizer_eq_zero_iff hE1, condRegularizer_eq_zero_iff hD1,
    condRegularizer_eq_zero_iff hE2, condRegularizer_eq_zero_iff hD2]; tauto
end Autoencoder
end RegularizedOptimizationObjectives

section CounterexampleAndWitnesses
private noncomputable def finDiagOrthogonal (m' : ℕ) : Matrix.orthogonalGroup (Fin m') ℝ :=
  ⟨(1 : Matrix (Fin m') (Fin m') ℝ).submatrix
      ((Fintype.equivFin (Fin m')).trans (finCongr (Fintype.card_fin m'))).symm (Equiv.refl _),
    by rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_submatrix, Matrix.transpose_one,
      Matrix.submatrix_mul_equiv, Matrix.mul_one, Matrix.submatrix_one_equiv]⟩

private noncomputable def fin2DiagMat (n' : ℕ) (a b : ℝ) : Matrix (Fin 2) (Fin n') ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then if (i : ℕ) = 0 then a else b else 0

private noncomputable def fin2DiagVec (n' : ℕ) (a b : ℝ) :
    EuclideanSpace ℝ (Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin n')))) :=
  WithLp.toLp 2 fun i ↦ if (i : ℕ) = 0 then a else b

private lemma svd_fin2_diag {n' : ℕ} {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    fin2DiagMat n' a b = (finDiagOrthogonal 2 : Matrix (Fin 2) (Fin 2) ℝ) *
        Matrix.diagRect (Fin 2) (Fin n') (fin2DiagVec n' a b) *
        (finDiagOrthogonal n' : Matrix (Fin n') (Fin n') ℝ)ᵀ ∧
      (fin2DiagMat n' a b).singularValuesVec = fin2DiagVec n' a b := by
  have hM : (finDiagOrthogonal 2 : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagRect (Fin 2) (Fin n')
      (fin2DiagVec n' a b) * (finDiagOrthogonal n' : Matrix (Fin n') (Fin n') ℝ)ᵀ =
      fin2DiagMat n' a b := by
    change (1 : Matrix _ _ _).submatrix _ (Equiv.refl _) * _ *
      ((1 : Matrix _ _ _).submatrix _ (Equiv.refl _))ᵀ = fin2DiagMat n' a b
    rw [Matrix.transpose_submatrix, Matrix.transpose_one, Matrix.one_submatrix_mul,
      Matrix.mul_submatrix_one]; ext i j; simp [Matrix.diagRect_apply, fin2DiagMat, fin2DiagVec]
  refine ⟨hM.symm, ?_⟩
  rw [← hM, Matrix.singularValuesVec_orthogonal_mul (finDiagOrthogonal 2) _
    ⟨_, orthogonalGroup_transpose (finDiagOrthogonal n')⟩]
  refine Matrix.singularValuesVec_diagRect_of_nonneg_antitone (fun i ↦ by
    by_cases hi : (i : ℕ) = 0 <;> simp [fin2DiagVec, hi] <;> linarith) fun i j hij ↦ by
    by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0 <;> simp [fin2DiagVec, hi, hj, hba]
    have := Fin.le_def.1 hij; omega

private lemma fin2Diag_joint {n' : ℕ} (hn' : 2 ≤ n') {a b : ℝ} (hb : 0 < b) (hba : b ≤ a)
    (M : Matrix (Fin 2) (Fin n') ℝ) (hM : M = fin2DiagMat n' a b) :
    M = (finDiagOrthogonal 2 : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagRect (Fin 2) (Fin n')
        (fin2DiagVec n' a b) * (finDiagOrthogonal n' : Matrix (Fin n') (Fin n') ℝ)ᵀ ∧
      M ≠ 0 ∧ M.singularValuesVec = fin2DiagVec n' a b ∧ M.rank = 2 ∧
      M.minPosSingularValue = b ∧ matCondNumber M = a / b := by
  subst hM
  have hν : 0 < min (Fintype.card (Fin 2)) (Fintype.card (Fin n')) := by simp; omega
  obtain ⟨hdiag, hsv⟩ := svd_fin2_diag (n' := n') hb.le hba
  have hne0 : fin2DiagMat n' a b ≠ 0 := fun h0 ↦ by
    have hz := congrArg (fun v ↦ v ⟨0, hν⟩) (congrArg Matrix.singularValuesVec h0)
    rw [Matrix.singularValuesVec_zero, hsv] at hz
    linarith [show a = 0 by simpa [fin2DiagVec] using hz]
  have hrank : (fin2DiagMat n' a b).rank = 2 := le_antisymm
    (by have := rank_le_min_card (fin2DiagMat n' a b); simp at this; omega) <| by
      have hlt := (singularValuesVec_pos_iff_lt_rank (fin2DiagMat n' a b) ⟨1, by simp; omega⟩).1
        (by rw [hsv]; simpa [fin2DiagVec] using hb); dsimp at hlt; omega
  have hmin : (fin2DiagMat n' a b).minPosSingularValue = b := by
    rw [minPosSingularValue_eq_singularValuesVec_rank_sub_one (by omega),
      show (⟨(fin2DiagMat n' a b).rank - 1, lt_of_lt_of_le (Nat.sub_lt (by omega) Nat.one_pos)
        (rank_le_min_card (fin2DiagMat n' a b))⟩ : Fin _) = ⟨1, by simp; omega⟩ from
          Fin.ext (by simp [hrank]), hsv]; simp [fin2DiagVec]
  exact ⟨hdiag, hne0, hsv, hrank, hmin,
    by rw [matCondNumber_eq_div _ hν, hmin, hsv]; simp [fin2DiagVec]⟩

/-- **Rank-1 counterexample to unamended Theorem 3.2**:
`exMatA = diag(1, 0)` has a unique largest singular value (`σ_1 = 0 < 1 = σ_0`), yet every step
`condRegDescentStep lam exMatA` with `lam ∈ (0, 1]` preserves `\kappa(exMatA) = 1`. -/
theorem not_descent_on_exMatA :
    exMatA ≠ 0 ∧
    DifferentiableAt ℝ (condRegularizer : Matrix (Fin 2) (Fin 2) ℝ → ℝ) exMatA ∧
    (∀ i : Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 2))),
      i ≠ ⟨0, by decide⟩ → exMatA.singularValuesVec i < exMatA.singularValuesVec ⟨0, by decide⟩) ∧
    ¬ ∃ L ∈ Set.Ioc (0 : ℝ) 1, ∀ lam ∈ Set.Ioc 0 L,
      matCondNumber (condRegDescentStep lam exMatA) < matCondNumber exMatA := by
  have hν : 0 < min (Fintype.card (Fin 2)) (Fintype.card (Fin 2)) := by decide
  obtain ⟨hdiag, hsv⟩ := svd_fin2_diag (n' := 2) (a := 1) (b := 0) le_rfl zero_le_one
  have hex : exMatA = fin2DiagMat 2 1 0 := by
    rw [show exMatA = Matrix.diagonal ![1, 0] by simpa using exMatA_add_smul_exMatE 0]
    ext i j; fin_cases i <;> fin_cases j <;> simp [fin2DiagMat]
  rw [← hex] at hdiag hsv
  have hne0 : exMatA ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0
    rw [hex] at h00; simp [fin2DiagMat] at h00
  have huniq : ∀ i : Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 2))), i ≠ ⟨0, by decide⟩ →
      exMatA.singularValuesVec i < exMatA.singularValuesVec ⟨0, by decide⟩ :=
    fun i hi ↦ by fin_cases i <;> [exact absurd rfl hi; (rw [hsv]; simp [fin2DiagVec])]
  refine ⟨hne0, differentiableAt_condRegularizer_svd_diagRect hν huniq, huniq,
    fun ⟨L, ⟨hL0, hL1⟩, hdec⟩ ↦ ?_⟩
  have hvec : descentDiagVec L exMatA hν = (1 - L / 2) • fin2DiagVec 2 1 0 := by
    ext i; fin_cases i <;> [rw [descentDiagVec_apply_zero, hsv];
      rw [descentDiagVec_apply_ne _ _ _ (by simp [Fin.ext_iff]), hsv]] <;>
      simp [fin2DiagVec]; ring
  have hlt := hdec L ⟨hL0, le_rfl⟩
  rw [condRegDescentStep_svd_diagRect L hν huniq (by rw [hsv]; exact hdiag), hvec,
    Matrix.diagRect_smul, Matrix.mul_smul, Matrix.smul_mul, ← hdiag,
    matCondNumber_smul (by linarith : (1 - L / 2 : ℝ) ≠ 0)] at hlt
  exact lt_irrefl _ hlt

/-- Concrete `2 × 3` rectangular witness `!![3, 0, 0; 0, 1, 0]` with singular values `3 > 1 > 0`. -/
def witnessRectMat : Matrix (Fin 2) (Fin 3) ℝ := !![3, 0, 0; 0, 1, 0]

/-- Joint verification of spectral, approximation, differentiability, and strict descent properties
on the `2 × 3` rectangular witness `witnessRectMat`. -/
theorem witnessRectMat_joint_properties :
    witnessRectMat.singularValuesVec = WithLp.toLp 2 ![3, 1] ∧
    witnessRectMat.rank = 2 ∧ matCondNumber witnessRectMat = 3 ∧
    condRegularizer witnessRectMat = 2 ∧ 0 < condRegularizer witnessRectMat ∧
    matCondNumber witnessRectMat ≤ Real.exp (2 * 1 * 2) ∧
    DifferentiableAt ℝ (condRegularizer : Matrix (Fin 2) (Fin 3) ℝ → ℝ) witnessRectMat ∧
    (∃ L ∈ Set.Ioc (0 : ℝ) 1, ∀ lam ∈ Set.Ioc 0 L,
      matCondNumber (condRegDescentStep lam witnessRectMat) < matCondNumber witnessRectMat) ∧
    condRegDescentStep (1 / 2) witnessRectMat = !![9 / 4, 0, 0; 0, 5 / 4, 0] ∧
    matCondNumber (condRegDescentStep (1 / 2) witnessRectMat) = 9 / 5 ∧
    matCondNumber (condRegDescentStep (1 / 2) witnessRectMat) < matCondNumber witnessRectMat := by
  have hν : 0 < min (Fintype.card (Fin 2)) (Fintype.card (Fin 3)) := by decide
  obtain ⟨hdiag, _, hsv0, hrank, hmin, hκ0⟩ := fin2Diag_joint (by decide) zero_lt_one
    (by norm_num : (1 : ℝ) ≤ 3) witnessRectMat
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [witnessRectMat, fin2DiagMat])
  have hκ : matCondNumber witnessRectMat = 3 := by linarith
  have hr : condRegularizer witnessRectMat = 2 := by
    have h2 := two_mul_condRegularizer_eq witnessRectMat hν
    rw [hsv0, Finset.sum_fin_eq_sum_range] at h2
    simp only [Fintype.card_fin, fin2DiagVec, ↓reduceIte] at h2
    norm_num [Finset.sum_range_succ] at h2; linarith
  have huniq : ∀ i : Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 3))), i ≠ ⟨0, hν⟩ →
      witnessRectMat.singularValuesVec i < witnessRectMat.singularValuesVec ⟨0, hν⟩ :=
    fun i hi ↦ by fin_cases i <;> [exact absurd rfl hi; (rw [hsv0]; simp [fin2DiagVec])]
  have hstep_half : condRegDescentStep (1 / 2) witnessRectMat = !![9 / 4, 0, 0; 0, 5 / 4, 0] := by
    have hvec : descentDiagVec (1 / 2) witnessRectMat hν = fin2DiagVec 3 (9 / 4) (5 / 4) := by
      ext i; fin_cases i <;> [rw [descentDiagVec_apply_zero, hsv0];
        rw [descentDiagVec_apply_ne _ _ _ (by simp [Fin.ext_iff]), hsv0]] <;>
        simp [fin2DiagVec] <;> norm_num
    obtain ⟨hdiag', _⟩ := svd_fin2_diag (n' := 3) (by norm_num : (0 : ℝ) ≤ 5 / 4)
      (by norm_num : (5 / 4 : ℝ) ≤ 9 / 4)
    rw [condRegDescentStep_svd_diagRect (1 / 2) hν huniq (by rw [hsv0]; exact hdiag), hvec,
      ← hdiag']; ext i j; fin_cases i <;> fin_cases j <;> simp [fin2DiagMat]
  have hκ_half : matCondNumber (condRegDescentStep (1 / 2) witnessRectMat) = 9 / 5 := by
    rw [(condRegDescentStep_rank_and_matCondNumber_case1 hν (by omega) huniq
      (by norm_num : (0 : ℝ) < 1 / 2)
      (by rw [hsv0]; simp [fin2DiagVec]; norm_num)).2.1, hκ]; norm_num
  exact ⟨hsv0.trans (by ext i; fin_cases i <;> simp [fin2DiagVec] <;> rfl), hrank, hκ, hr,
    by linarith, by simpa [hmin, hr] using matCondNumber_le_exp_condRegularizer witnessRectMat,
    differentiableAt_condRegularizer_svd_diagRect hν huniq,
    exists_step_matCondNumber_lt_of_unique_max hν (by omega) huniq,
    hstep_half, hκ_half, by linarith⟩

/-- Concrete `2 × 3` full-rank well-conditioned witness `!![2, 0, 0; 0, 2, 0]`. -/
def witnessOptRectMat : Matrix (Fin 2) (Fin 3) ℝ := !![2, 0, 0; 0, 2, 0]

/-- Joint verification that `witnessOptRectMat` is nonzero, full-rank (`rank = 2`),
optimally conditioned (`κ = 1`), and achieves `r = 0`. -/
theorem witnessOptRectMat_joint_properties :
    witnessOptRectMat ≠ 0 ∧ witnessOptRectMat.singularValuesVec = WithLp.toLp 2 ![2, 2] ∧
    witnessOptRectMat.rank = 2 ∧ matCondNumber witnessOptRectMat = 1 ∧
    condRegularizer witnessOptRectMat = 0 := by
  obtain ⟨_, hne0, hsv0, hrank, _, hκ0⟩ := fin2Diag_joint (by decide) zero_lt_two le_rfl
    witnessOptRectMat (by ext i j; fin_cases i <;> fin_cases j <;> simp [witnessOptRectMat,
      fin2DiagMat])
  exact ⟨hne0, hsv0.trans (by ext i; fin_cases i <;> simp [fin2DiagVec] <;> rfl), hrank,
    by simp [hκ0], (condRegularizer_eq_zero_iff hne0).2 ⟨hrank, by simp [hκ0]⟩⟩
end CounterexampleAndWitnesses
end Papers.arxiv_2410_00169
end
