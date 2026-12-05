module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcong Li, Yixiao Huang, M. Emrullah
   Ildiz, Ankit Singh Rawat, Samet Oymak, "Mechanics of Next Token Prediction with
   Self-Attention", arXiv:2403.08081 (v1), https://arxiv.org/abs/2403.08081. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2403_08081.Setup
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Log-Loss Gradient, Smoothness, Convexity, and Subspace Strict Convexity
Explicit gradient formula, active- and cyclic-subspace containment, global gradient Lipschitz
smoothness, and global convexity together with strict convexity on the active and cyclic subspaces
for single-layer self-attention under logarithmic loss (`arXiv:2403.08081v1`), proved under
standard Lean axioms.
## Main declarations
- `sampleScore_pos_of_exists_tokens_eq_label`, `logLoss_sampleScore_eq`,
  `hasGradientAt_logLoss_sampleScore`, `hasGradientAt_logErmRisk`, `gradient_logErmRisk`,
  `hasFDerivAt_logErmRisk`: closed-form log-loss decomposition and gradient of `logErmRisk`.
- `gradient_logErmRisk_mem_activeSubspace`,
  `starProjection_orthogonal_activeSubspace_gradient_logErmRisk`,
  `norm_starProjection_orthogonal_activeSubspace_gradient_logErmRisk`,
  `activeSubspace_eq_cyclicSubspace_of_forall_not_strictPriority`,
  `gradient_logErmRisk_mem_cyclicSubspace_of_forall_not_strictPriority`,
  `starProjection_orthogonal_cyclicSubspace_gradient_logErmRisk`: active- and cyclic-subspace
  containment of the empirical log-loss gradient.
- `lipConst`, `lipConst_def`, `lipConst_nonneg`, `lipConst_pos`,
  `lipschitz_gradient_logErmRisk`, `hasLipschitzGrad_logErmRisk`: smoothness constant
  $L = 2 M^4 \sqrt{T_{\max}}$ and coordinate-free $L$-smoothness of `logErmRisk`.
- `convexOn_comp_linearEquiv`, `strictConvexOn_comp_linearEquiv`,
  `strictConvexOn_univ_comp_linearEquiv`: preservation of convexity and strict convexity under
  linear equivalences.
- `embedSpanSubspace`, `ermRisk_starProjection_embedSpanSubspace`,
  `logErmRisk_starProjection_embedSpanSubspace`, `convexOn_logErmRisk`,
  `strictConvexOn_activeSubspace_logErmRisk`: projection invariance onto the embedding span,
  global convexity of `logErmRisk`, and strict convexity on `activeSubspace`.
- `vecMatEquiv`, `convexOn_logErmRisk_comp_vecMatEquiv_symm`,
  `strictConvexOn_activeSubspace_logErmRisk_comp_vecMatEquiv_symm`: vectorized identity-embedding
  convexity and strict convexity on the image of `activeSubspace`.
- `strictConvexOn_cyclicSubspace_logErmRisk`,
  `convexOn_and_strictConvexOn_cyclicSubspace_logErmRisk`: global convexity of `logErmRisk` and
  strict convexity on `cyclicSubspace`.
## Source correspondence
- `arXiv:2403.08081v1`, App. B.1 (`supp/gd_proof.tex`): `logLoss_sampleScore_eq`,
  `hasGradientAt_logErmRisk`, `gradient_logErmRisk`, `lipConst`, `lipschitz_gradient_logErmRisk`,
  `hasLipschitzGrad_logErmRisk`.
- `arXiv:2403.08081v1`, App. B.2 (`supp/gd_proof.tex`, supporting subspace lemma):
  `gradient_logErmRisk_mem_activeSubspace`,
  `norm_starProjection_orthogonal_activeSubspace_gradient_logErmRisk`,
  `convexOn_comp_linearEquiv`, `strictConvexOn_comp_linearEquiv`,
  `logErmRisk_starProjection_embedSpanSubspace`, `convexOn_logErmRisk`,
  `strictConvexOn_activeSubspace_logErmRisk`, `vecMatEquiv`,
  `convexOn_logErmRisk_comp_vecMatEquiv_symm`,
  `strictConvexOn_activeSubspace_logErmRisk_comp_vecMatEquiv_symm`.
- `arXiv:2403.08081v1`, Sec. 3 (`sec/global_gd.tex`):
  `strictConvexOn_cyclicSubspace_logErmRisk`,
  `convexOn_and_strictConvexOn_cyclicSubspace_logErmRisk`.
## Formalization Notes
None.
-/
@[expose] public section
namespace Papers.arxiv_2403_08081
open Finset Function Matrix Metric Relation Set Topology WithLp
open scoped BigOperators Gradient InnerProductSpace Matrix.Norms.Frobenius NNReal

/-! ### 1. Log-loss gradient formula and active/cyclic subspace containment -/
section GradientAndSubspace
private lemma vecMulVec_sub_left {d : ℕ} (u v w : Fin d → ℝ) :
    Matrix.vecMulVec u w - Matrix.vecMulVec v w = Matrix.vecMulVec (u - v) w := by
  ext a b; simp [Matrix.vecMulVec_apply, sub_mul]

private lemma sum_attnProb_smul_vecMulVec_sub {K d : ℕ} (E : Matrix (Fin K) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (s : Sample K) :
    (∑ t : Fin s.len, attnProb E W s t • Matrix.vecMulVec (E (s.tokens t)) (E s.lastToken)) -
        Matrix.vecMulVec (E s.label) (E s.lastToken) =
      ∑ t ∈ Finset.univ.filter (fun t : Fin s.len ↦ s.tokens t ≠ s.label),
        attnProb E W s t • tokenPairMat E (s.tokens t) s.label s.lastToken := by
  have h1 : Matrix.vecMulVec (E s.label) (E s.lastToken) =
      ∑ t : Fin s.len, attnProb E W s t • Matrix.vecMulVec (E s.label) (E s.lastToken) := by
    rw [← Finset.sum_smul, sum_attnProb, one_smul]
  conv_lhs => rw [h1, ← Finset.sum_sub_distrib]
  have h2 : (∑ t : Fin s.len, (attnProb E W s t • Matrix.vecMulVec (E (s.tokens t)) (E s.lastToken)
        - attnProb E W s t • Matrix.vecMulVec (E s.label) (E s.lastToken))) =
      ∑ t : Fin s.len, attnProb E W s t • tokenPairMat E (s.tokens t) s.label s.lastToken :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [← smul_sub, vecMulVec_sub_left, tokenPairMat_def]
  rw [h2, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  split_ifs with hne
  · rfl
  · push Not at hne; simp [hne]

/-- Under an aligned prediction head, any sample containing its ground-truth label token has
strictly positive prediction score. -/
theorem sampleScore_pos_of_exists_tokens_eq_label {K d : ℕ} {E : Matrix (Fin K) (Fin d) ℝ}
    {c : Fin K → Fin d → ℝ} {s : Sample K} (hc : IsAlignedHead E c)
    (hs : ∃ t, s.tokens t = s.label) (W : Matrix (Fin d) (Fin d) ℝ) :
    0 < sampleScore E c W s := by
  obtain ⟨t₀, ht₀⟩ := hs; rw [hc.sampleScore_eq_sum_filter]
  exact Finset.sum_pos (fun t _ ↦ attnProb_pos E W s t)
    ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ t₀, ht₀⟩⟩

/-- Under an aligned prediction head, the per-sample logarithmic loss on any realizable sample
decomposes into a constant multiplicity term, a linear target-logit term, and the `logSumExp` of
all token logits. -/
theorem logLoss_sampleScore_eq {K d : ℕ} {E : Matrix (Fin K) (Fin d) ℝ}
    {c : Fin K → Fin d → ℝ} {s : Sample K} (hc : IsAlignedHead E c)
    (hs : ∃ t, s.tokens t = s.label) (W : Matrix (Fin d) (Fin d) ℝ) :
    logLoss (sampleScore E c W s) =
      -Real.log ((Finset.univ.filter (fun t : Fin s.len ↦ s.tokens t = s.label)).card : ℝ) -
        dotProduct (E s.label) (W.mulVec (E s.lastToken)) +
        (Finset.univ : Finset (Fin s.len)).logSumExp (attnLogits E W s) := by
  set O := Finset.univ.filter (fun t : Fin s.len ↦ s.tokens t = s.label)
  set Z := ∑ t' : Fin s.len, Real.exp (attnLogits E W s t')
  obtain ⟨t₀, ht₀⟩ := hs
  have hOne : O.Nonempty := ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ t₀, ht₀⟩⟩
  have hOpos : (0 : ℝ) < (O.card : ℝ) := Nat.cast_pos.mpr hOne.card_pos
  have hZpos : 0 < Z := Finset.sum_exp_pos s.univ_nonempty (attnLogits E W s)
  have hscore : sampleScore E c W s =
      (O.card : ℝ) * Real.exp (dotProduct (E s.label) (W.mulVec (E s.lastToken))) / Z := by
    rw [hc.sampleScore_eq_sum_filter]
    have hcongr : ∑ t ∈ O, attnProb E W s t =
        ∑ _t ∈ O, Real.exp (dotProduct (E s.label) (W.mulVec (E s.lastToken))) / Z :=
      Finset.sum_congr rfl fun t ht ↦ by rw [attnProb_apply, attnLogits_def, (mem_filter.mp ht).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
  rw [logLoss_def, hscore, Real.log_div (mul_pos hOpos (Real.exp_pos _)).ne' hZpos.ne',
    Real.log_mul hOpos.ne' (Real.exp_pos _).ne', Real.log_exp, Finset.logSumExp_def]
  ring

private lemma hasFDerivAt_attnLogits {K d : ℕ} (E : Matrix (Fin K) (Fin d) ℝ) (s : Sample K)
    (t : Fin s.len) (W : Matrix (Fin d) (Fin d) ℝ) :
    HasFDerivAt (fun W' : Matrix (Fin d) (Fin d) ℝ ↦ attnLogits E W' s t)
      (innerSL ℝ (Matrix.vecMulVec (E (s.tokens t)) (E s.lastToken))) W := by
  have heq : (fun W' : Matrix (Fin d) (Fin d) ℝ ↦ attnLogits E W' s t) =
      innerSL ℝ (Matrix.vecMulVec (E (s.tokens t)) (E s.lastToken)) := by
    ext W'; simp [attnLogits_def]
  rw [heq]; exact (innerSL ℝ (Matrix.vecMulVec (E (s.tokens t)) (E s.lastToken))).hasFDerivAt

private lemma hasFDerivAt_logSumExp_attnLogits {K d : ℕ} (E : Matrix (Fin K) (Fin d) ℝ)
    (s : Sample K) (W : Matrix (Fin d) (Fin d) ℝ) :
    HasFDerivAt (fun W' : Matrix (Fin d) (Fin d) ℝ ↦
      (Finset.univ : Finset (Fin s.len)).logSumExp (attnLogits E W' s))
      (innerSL ℝ (∑ t : Fin s.len,
        attnProb E W s t • Matrix.vecMulVec (E (s.tokens t)) (E s.lastToken))) W := by
  set Z := ∑ t : Fin s.len, Real.exp (attnLogits E W s t)
  have hZpos : 0 < Z := Finset.sum_exp_pos s.univ_nonempty (attnLogits E W s)
  have hsum := HasFDerivAt.fun_sum fun t (_ : t ∈ Finset.univ) ↦
    (hasFDerivAt_attnLogits E s t W).exp
  have hlog : HasFDerivAt
      (fun W' : Matrix (Fin d) (Fin d) ℝ ↦
        Real.log (∑ t : Fin s.len, Real.exp (attnLogits E W' s t)))
      (Z⁻¹ • ∑ t : Fin s.len, Real.exp (attnLogits E W s t) •
        innerSL ℝ (Matrix.vecMulVec (E (s.tokens t)) (E s.lastToken))) W := by
    simpa [div_eq_inv_mul] using hsum.log hZpos.ne'
  have hfun : (fun W' : Matrix (Fin d) (Fin d) ℝ ↦
      (Finset.univ : Finset (Fin s.len)).logSumExp (attnLogits E W' s)) =
      fun W' ↦ Real.log (∑ t : Fin s.len, Real.exp (attnLogits E W' s t)) :=
    funext fun _ ↦ Finset.logSumExp_def _ _
  rw [hfun]; refine hlog.congr_fderiv ?_; ext V
  simp only [smul_apply, sum_apply, innerSL_apply_apply, smul_eq_mul, Finset.mul_sum, sum_inner,
    real_inner_smul_left]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [attnProb_apply, div_eq_inv_mul]; ring

/-- Gradient formula for the per-sample logarithmic loss on a realizable sample under an aligned
prediction head. -/
theorem hasGradientAt_logLoss_sampleScore {K d : ℕ} {E : Matrix (Fin K) (Fin d) ℝ}
    {c : Fin K → Fin d → ℝ} {s : Sample K} (hc : IsAlignedHead E c)
    (hs : ∃ t, s.tokens t = s.label) (W : Matrix (Fin d) (Fin d) ℝ) :
    HasGradientAt (fun W' ↦ logLoss (sampleScore E c W' s))
      (∑ t ∈ Finset.univ.filter (fun t : Fin s.len ↦ s.tokens t ≠ s.label),
        attnProb E W s t • tokenPairMat E (s.tokens t) s.label s.lastToken) W := by
  rw [hasGradientAt_iff_hasFDerivAt]
  set c₀ := -Real.log ((Finset.univ.filter (fun t : Fin s.len ↦ s.tokens t = s.label)).card : ℝ)
  set M₀ := Matrix.vecMulVec (E s.label) (E s.lastToken)
  have hfun : (fun W' : Matrix (Fin d) (Fin d) ℝ ↦ logLoss (sampleScore E c W' s)) =
      fun W' ↦ (c₀ + -innerSL ℝ M₀ W') +
        (Finset.univ : Finset (Fin s.len)).logSumExp (attnLogits E W' s) := by
    ext W'; rw [logLoss_sampleScore_eq hc hs W', innerSL_apply_apply, inner_vecMulVec_left]; ring
  rw [hfun]
  have hlin : HasFDerivAt (fun W' : Matrix (Fin d) (Fin d) ℝ ↦ c₀ + -innerSL ℝ M₀ W')
      (-innerSL ℝ M₀) W := (innerSL ℝ M₀).hasFDerivAt.neg.const_add c₀
  refine (hlin.add (hasFDerivAt_logSumExp_attnLogits E s W)).congr_fderiv ?_; ext V
  change -⟪M₀, V⟫_ℝ +
      ⟪∑ t : Fin s.len, attnProb E W s t • Matrix.vecMulVec (E (s.tokens t)) (E s.lastToken),
        V⟫_ℝ = (InnerProductSpace.toDual ℝ (Matrix (Fin d) (Fin d) ℝ)) _ V
  rw [InnerProductSpace.toDual_apply_apply, ← sum_attnProb_smul_vecMulVec_sub E W s,
    inner_sub_left]
  dsimp only [M₀]; ring

/-- Gradient formula for the empirical log-loss risk `logErmRisk E c D` under an aligned prediction
head and realizable dataset. -/
theorem hasGradientAt_logErmRisk {n K d : ℕ} {E : Matrix (Fin K) (Fin d) ℝ}
    {c : Fin K → Fin d → ℝ} {D : Dataset n K} (hc : IsAlignedHead E c) (hD : IsRealizable D)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    HasGradientAt (logErmRisk E c D)
      ((n : ℝ)⁻¹ • ∑ i : Fin n,
        ∑ t ∈ Finset.univ.filter (fun t : Fin (D i).len ↦ (D i).tokens t ≠ (D i).label),
          attnProb E W (D i) t •
            tokenPairMat E ((D i).tokens t) (D i).label (D i).lastToken) W := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    (hasGradientAt_logLoss_sampleScore hc (hD i) W).hasFDerivAt
  refine (hsum.const_smul (n : ℝ)⁻¹).congr_fderiv ?_; ext V
  simp only [smul_apply, sum_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
    Finset.mul_sum, sum_inner, real_inner_smul_left]

/-- Closed-form expression for `gradient (logErmRisk E c D) W` as a softmax-weighted average of
token-difference outer products over non-label positions. -/
theorem gradient_logErmRisk {n K d : ℕ} {E : Matrix (Fin K) (Fin d) ℝ}
    {c : Fin K → Fin d → ℝ} {D : Dataset n K} (hc : IsAlignedHead E c) (hD : IsRealizable D)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    gradient (logErmRisk E c D) W =
      (n : ℝ)⁻¹ • ∑ i : Fin n,
        ∑ t ∈ Finset.univ.filter (fun t : Fin (D i).len ↦ (D i).tokens t ≠ (D i).label),
          attnProb E W (D i) t • tokenPairMat E ((D i).tokens t) (D i).label (D i).lastToken :=
  (hasGradientAt_logErmRisk hc hD W).gradient

/-- Fréchet derivative of `logErmRisk E c D` represented via the Frobenius inner product with
`gradient (logErmRisk E c D) W`. -/
theorem hasFDerivAt_logErmRisk {n K d : ℕ} {E : Matrix (Fin K) (Fin d) ℝ}
    {c : Fin K → Fin d → ℝ} {D : Dataset n K} (hc : IsAlignedHead E c) (hD : IsRealizable D)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    HasFDerivAt (logErmRisk E c D) (innerSL ℝ (gradient (logErmRisk E c D) W)) W := by
  rw [gradient_logErmRisk hc hD W]
  exact (hasGradientAt_logErmRisk hc hD W).hasFDerivAt.congr_fderiv (by ext V; rfl)

/-- Under an aligned prediction head, `gradient (logErmRisk E c D) W` lies in `activeSubspace E D`
for every weight matrix `W`. -/
theorem gradient_logErmRisk_mem_activeSubspace {n K d : ℕ} {E : Matrix (Fin K) (Fin d) ℝ}
    {c : Fin K → Fin d → ℝ} {D : Dataset n K} (hc : IsAlignedHead E c)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    gradient (logErmRisk E c D) W ∈ activeSubspace E D := by
  classical
  let gSample (i : Fin n) : Matrix (Fin d) (Fin d) ℝ :=
    if ∃ t, (D i).tokens t = (D i).label then
      ∑ t ∈ Finset.univ.filter (fun t : Fin (D i).len ↦ (D i).tokens t ≠ (D i).label),
        attnProb E W (D i) t • tokenPairMat E ((D i).tokens t) (D i).label (D i).lastToken
    else 0
  have hg_grad (i : Fin n) :
      HasGradientAt (fun W' : Matrix (Fin d) (Fin d) ℝ ↦ logLoss (sampleScore E c W' (D i)))
        (gSample i) W := by
    dsimp only [gSample]; split_ifs with hr
    · exact hasGradientAt_logLoss_sampleScore hc hr W
    · push Not at hr
      have hc0 : (fun W' : Matrix (Fin d) (Fin d) ℝ ↦ logLoss (sampleScore E c W' (D i))) =
          fun _ ↦ logLoss 0 :=
        funext fun W' ↦ by rw [sampleScore_eq_zero_of_forall_tokens_ne hc W' hr]
      rw [hc0]; exact hasGradientAt_const W (logLoss 0)
  have hg_mem (i : Fin n) : gSample i ∈ activeSubspace E D := by
    dsimp only [gSample]; split_ifs with hr
    · refine Submodule.sum_mem _ fun t ht ↦ Submodule.smul_mem _ _ ?_
      have hadj : (tpg D (D i).lastToken).Adj (D i).label ((D i).tokens t) :=
        ⟨(Finset.mem_filter.mp ht).2.symm, i, rfl, rfl, t, rfl⟩
      rw [tokenPairMat_swap E (D i).label ((D i).tokens t) (D i).lastToken]
      exact (activeSubspace E D).neg_mem (tokenPairMat_mem_activeSubspace E hadj)
    · exact Submodule.zero_mem _
  have htot : HasGradientAt (logErmRisk E c D) ((n : ℝ)⁻¹ • ∑ i : Fin n, gSample i) W := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ (hg_grad i).hasFDerivAt
    refine (hsum.const_smul (n : ℝ)⁻¹).congr_fderiv ?_; ext V
    simp only [smul_apply, sum_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
      Finset.mul_sum, sum_inner, real_inner_smul_left]
  rw [htot.gradient]; exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ hg_mem i)

/-- Orthogonal projection of `gradient (logErmRisk E c D) W` onto `(activeSubspace E D)ᗮ`
vanishes identically under an aligned prediction head. -/
theorem starProjection_orthogonal_activeSubspace_gradient_logErmRisk {n K d : ℕ}
    {E : Matrix (Fin K) (Fin d) ℝ} {c : Fin K → Fin d → ℝ} {D : Dataset n K}
    (hc : IsAlignedHead E c) (W : Matrix (Fin d) (Fin d) ℝ) :
    (activeSubspace E D)ᗮ.starProjection (gradient (logErmRisk E c D) W) = 0 := by
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_eq_self_iff.mpr
    (gradient_logErmRisk_mem_activeSubspace hc W), sub_self]

/-- Frobenius norm of the `(activeSubspace E D)ᗮ` projection of `gradient (logErmRisk E c D) W`
equals zero under an aligned prediction head. -/
theorem norm_starProjection_orthogonal_activeSubspace_gradient_logErmRisk {n K d : ℕ}
    {E : Matrix (Fin K) (Fin d) ℝ} {c : Fin K → Fin d → ℝ} {D : Dataset n K}
    (hc : IsAlignedHead E c) (W : Matrix (Fin d) (Fin d) ℝ) :
    ‖(activeSubspace E D)ᗮ.starProjection (gradient (logErmRisk E c D) W)‖ = 0 := by
  rw [starProjection_orthogonal_activeSubspace_gradient_logErmRisk hc W, norm_zero]

/-- When no token-priority graph contains a strict-priority edge, `activeSubspace E D` coincides
with `cyclicSubspace E D`. -/
theorem activeSubspace_eq_cyclicSubspace_of_forall_not_strictPriority {n K d : ℕ}
    (E : Matrix (Fin K) (Fin d) ℝ) {D : Dataset n K}
    (hno : ∀ k i j : Fin K, ¬ StrictPriority D k i j) :
    activeSubspace E D = cyclicSubspace E D := by
  refine le_antisymm ?_ (cyclicSubspace_le_activeSubspace E D)
  rw [activeSubspace_def, Submodule.span_le]; rintro _ ⟨k, i, j, hadj, rfl⟩
  rcases sameSCC_or_strictPriority_of_adj hadj with hscc | hsp
  exacts [tokenPairMat_mem_cyclicSubspace E hscc, (hno k i j hsp).elim]

/-- When no strict-priority relation occurs in `D`, `gradient (logErmRisk E c D) W` lies in
`cyclicSubspace E D` for every `W`. -/
theorem gradient_logErmRisk_mem_cyclicSubspace_of_forall_not_strictPriority {n K d : ℕ}
    {E : Matrix (Fin K) (Fin d) ℝ} {c : Fin K → Fin d → ℝ} {D : Dataset n K}
    (hc : IsAlignedHead E c) (hno : ∀ k i j : Fin K, ¬ StrictPriority D k i j)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    gradient (logErmRisk E c D) W ∈ cyclicSubspace E D := by
  rw [← activeSubspace_eq_cyclicSubspace_of_forall_not_strictPriority E hno]
  exact gradient_logErmRisk_mem_activeSubspace hc W

/-- When no strict-priority relation occurs in `D`, the `(cyclicSubspace E D)ᗮ` projection of
`gradient (logErmRisk E c D) W` vanishes identically. -/
theorem starProjection_orthogonal_cyclicSubspace_gradient_logErmRisk {n K d : ℕ}
    {E : Matrix (Fin K) (Fin d) ℝ} {c : Fin K → Fin d → ℝ} {D : Dataset n K}
    (hc : IsAlignedHead E c) (hno : ∀ k i j : Fin K, ¬ StrictPriority D k i j)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    (cyclicSubspace E D)ᗮ.starProjection (gradient (logErmRisk E c D) W) = 0 := by
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_eq_self_iff.mpr
    (gradient_logErmRisk_mem_cyclicSubspace_of_forall_not_strictPriority hc hno W), sub_self]

/-- When `graphSVMSol E D = 0` under an aligned prediction head, the `(cyclicSubspace E D)ᗮ`
projection of `gradient (logErmRisk E c D) W` vanishes identically. -/
theorem starProjection_orthogonal_cyclicSubspace_gradient_logErmRisk_of_graphSVMSol_eq_zero
    {n K d : ℕ} {E : Matrix (Fin K) (Fin d) ℝ} {c : Fin K → Fin d → ℝ} {D : Dataset n K}
    (hc : IsAlignedHead E c) (h0 : graphSVMSol E D = 0) (W : Matrix (Fin d) (Fin d) ℝ) :
    (cyclicSubspace E D)ᗮ.starProjection (gradient (logErmRisk E c D) W) = 0 :=
  starProjection_orthogonal_cyclicSubspace_gradient_logErmRisk hc
    ((graphSVMSol_eq_zero_iff (hc.exists_isGraphSVMFeasible D)).mp h0) W
end GradientAndSubspace

/-! ### 2. Global gradient Lipschitz smoothness of `logErmRisk` -/
section Smoothness
/-- Gradient Lipschitz smoothness constant $L = 2 M^4 \sqrt{T_{\max}}$ for `logErmRisk`. -/
noncomputable def lipConst {n K d : ℕ} (E : Matrix (Fin K) (Fin d) ℝ) (D : Dataset n K) : ℝ :=
  2 * maxEmbedNorm E ^ 4 * Real.sqrt (maxSeqLen D)

/-- Defining formula for `lipConst`. -/
theorem lipConst_def {n K d : ℕ} (E : Matrix (Fin K) (Fin d) ℝ) (D : Dataset n K) :
    lipConst E D = 2 * maxEmbedNorm E ^ 4 * Real.sqrt (maxSeqLen D) := rfl

/-- Nonnegativity of the smoothness constant `lipConst E D`. -/
theorem lipConst_nonneg {n K d : ℕ} (E : Matrix (Fin K) (Fin d) ℝ) (D : Dataset n K) :
    0 ≤ lipConst E D := by rw [lipConst_def]; positivity

/-- Strict positivity of `lipConst E D` on any nonempty dataset under an aligned head. -/
theorem lipConst_pos {n K d : ℕ} {E : Matrix (Fin K) (Fin d) ℝ} {c : Fin K → Fin d → ℝ}
    {D : Dataset n K} (hc : IsAlignedHead E c) (hn : 0 < n) : 0 < lipConst E D := by
  let k₀ : Fin K := (D ⟨0, hn⟩).label
  have hEk₀ : E k₀ ≠ 0 := fun h0 ↦ by have hdot := hc k₀ k₀; simp [h0] at hdot
  have hM : 0 < maxEmbedNorm E :=
    (norm_pos_iff.mpr ((toLp_eq_zero 2).not.mpr hEk₀)).trans_le (norm_toLp_le_maxEmbedNorm E k₀)
  have hT : 0 < Real.sqrt (maxSeqLen D) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (maxSeqLen_pos hn D))
  rw [lipConst_def]; positivity

private lemma weighted_var_le_sq {ι : Type*} (s : Finset ι) {p u : ι → ℝ}
    (hp0 : ∀ t ∈ s, 0 ≤ p t) (hp1 : ∑ t ∈ s, p t = 1) {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ t ∈ s, |u t| ≤ B) :
    Real.sqrt (∑ t ∈ s, (Real.sqrt (p t) * |u t - ∑ t' ∈ s, p t' * u t'|) ^ 2) ≤ B := by
  set uBar := ∑ t' ∈ s, p t' * u t'
  have hrew : ∑ t ∈ s, (Real.sqrt (p t) * |u t - uBar|) ^ 2 =
      (∑ t ∈ s, p t * u t ^ 2) - uBar ^ 2 := by
    have hpt : ∑ t ∈ s, (Real.sqrt (p t) * |u t - uBar|) ^ 2 =
        ∑ t ∈ s, (p t * u t ^ 2 - 2 * uBar * (p t * u t) + uBar ^ 2 * p t) :=
      Finset.sum_congr rfl fun t ht ↦ by rw [mul_pow, Real.sq_sqrt (hp0 t ht), sq_abs]; ring
    rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hp1]
    change (∑ t ∈ s, p t * u t ^ 2) - 2 * uBar * uBar + uBar ^ 2 * 1 = _; ring
  have hle : ∑ t ∈ s, (Real.sqrt (p t) * |u t - uBar|) ^ 2 ≤ B ^ 2 := by
    rw [hrew]
    have hsum : ∑ t ∈ s, p t * u t ^ 2 ≤ ∑ t ∈ s, p t * B ^ 2 :=
      Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left
        (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu t ht) 2) (hp0 t ht)
    rw [← Finset.sum_mul, hp1, one_mul] at hsum; nlinarith [sq_nonneg uBar]
  exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq hB)

private lemma abs_weighted_cov_le {ι : Type*} (s : Finset ι) {p v δ : ι → ℝ}
    (hp0 : ∀ t ∈ s, 0 ≤ p t) (hp1 : ∑ t ∈ s, p t = 1) {Bv Bδ : ℝ} (hBv : 0 ≤ Bv)
    (hBδ : 0 ≤ Bδ) (hv : ∀ t ∈ s, |v t| ≤ Bv) (hδ : ∀ t ∈ s, |δ t| ≤ Bδ) :
    |(∑ t ∈ s, p t * v t * δ t) - (∑ t ∈ s, p t * v t) * (∑ t ∈ s, p t * δ t)| ≤ Bv * Bδ := by
  set vBar := ∑ t ∈ s, p t * v t; set δBar := ∑ t ∈ s, p t * δ t
  have hcov : (∑ t ∈ s, p t * v t * δ t) - vBar * δBar =
      ∑ t ∈ s, p t * (v t - vBar) * (δ t - δBar) := by
    have hexp : ∑ t ∈ s, p t * (v t - vBar) * (δ t - δBar) =
        ∑ t ∈ s, (p t * v t * δ t - δBar * (p t * v t) - vBar * (p t * δ t) + vBar * δBar * p t) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hp1]
    change _ = (∑ t ∈ s, p t * v t * δ t) - δBar * vBar - vBar * δBar + vBar * δBar * 1; ring
  rw [hcov]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∑ t ∈ s, |p t * (v t - vBar) * (δ t - δBar)| =
      ∑ t ∈ s, (Real.sqrt (p t) * |v t - vBar|) * (Real.sqrt (p t) * |δ t - δBar|) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hp0 t ht)]
    calc p t * |v t - vBar| * |δ t - δBar|
        = (Real.sqrt (p t) * Real.sqrt (p t)) * |v t - vBar| * |δ t - δBar| := by
            rw [Real.mul_self_sqrt (hp0 t ht)]
      _ = (Real.sqrt (p t) * |v t - vBar|) * (Real.sqrt (p t) * |δ t - δBar|) := by ring
  rw [hterm]
  exact (Real.sum_mul_le_sqrt_mul_sqrt s _ _).trans
    (mul_le_mul (weighted_var_le_sq s hp0 hp1 hBv hv) (weighted_var_le_sq s hp0 hp1 hBδ hδ)
      (Real.sqrt_nonneg _) hBv)

private lemma norm_sample_grad_sub_le {K d : ℕ} (E : Matrix (Fin K) (Fin d) ℝ) (s : Sample K)
    (W₁ W₂ : Matrix (Fin d) (Fin d) ℝ) :
    ‖(∑ t ∈ Finset.univ.filter (fun t : Fin s.len ↦ s.tokens t ≠ s.label),
        attnProb E W₁ s t • tokenPairMat E (s.tokens t) s.label s.lastToken) -
      (∑ t ∈ Finset.univ.filter (fun t : Fin s.len ↦ s.tokens t ≠ s.label),
        attnProb E W₂ s t • tokenPairMat E (s.tokens t) s.label s.lastToken)‖ ≤
      maxEmbedNorm E ^ 4 * ‖W₁ - W₂‖ := by
  let H (W : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
    ∑ t : Fin s.len, attnProb E W s t • Matrix.vecMulVec (E (s.tokens t)) (E s.lastToken)
  have hGH :
      (∑ t ∈ Finset.univ.filter (fun t : Fin s.len ↦ s.tokens t ≠ s.label),
          attnProb E W₁ s t • tokenPairMat E (s.tokens t) s.label s.lastToken) -
        (∑ t ∈ Finset.univ.filter (fun t : Fin s.len ↦ s.tokens t ≠ s.label),
          attnProb E W₂ s t • tokenPairMat E (s.tokens t) s.label s.lastToken) = H W₁ - H W₂ := by
    rw [← sum_attnProb_smul_vecMulVec_sub, ← sum_attnProb_smul_vecMulVec_sub]; abel
  rw [hGH]; set V := H W₁ - H W₂; set Δ := W₁ - W₂
  let w₀ (t : Fin s.len) : ℝ := dotProduct (E (s.tokens t)) (W₂.mulVec (E s.lastToken))
  let v (t : Fin s.len) : ℝ := dotProduct (E (s.tokens t)) (V.mulVec (E s.lastToken))
  let δ (t : Fin s.len) : ℝ := dotProduct (E (s.tokens t)) (Δ.mulVec (E s.lastToken))
  let φ (r : ℝ) : ℝ := ⟪V, H (W₂ + r • Δ)⟫_ℝ
  let φ' (r : ℝ) : ℝ :=
    (∑ t : Fin s.len, attnProb E (W₂ + r • Δ) s t * v t * δ t) -
      (∑ t : Fin s.len, attnProb E (W₂ + r • Δ) s t * v t) *
        (∑ t : Fin s.len, attnProb E (W₂ + r • Δ) s t * δ t)
  have hlog (r : ℝ) (t : Fin s.len) : attnLogits E (W₂ + r • Δ) s t = w₀ t + r * δ t := by
    simp only [attnLogits_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, w₀, δ]
  have hφ_eq (r : ℝ) : φ r =
      (∑ t : Fin s.len, Real.exp (w₀ t + r * δ t) * v t) /
        (∑ t : Fin s.len, Real.exp (w₀ t + r * δ t)) := by
    simp only [φ, H, inner_sum, inner_smul_right, inner_vecMulVec_right, attnProb_apply, hlog, v]
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ div_mul_eq_mul_div _ _ _
  have hderiv (r : ℝ) : HasDerivAt φ (φ' r) r := by
    set Z := ∑ t : Fin s.len, Real.exp (w₀ t + r * δ t)
    set A := ∑ t : Fin s.len, Real.exp (w₀ t + r * δ t) * δ t * v t
    set B := ∑ t : Fin s.len, Real.exp (w₀ t + r * δ t) * v t
    set C := ∑ t : Fin s.len, Real.exp (w₀ t + r * δ t) * δ t
    have hZpos : 0 < Z := by
      simpa only [Z, ← hlog r] using
        Finset.sum_exp_pos s.univ_nonempty (attnLogits E (W₂ + r • Δ) s)
    have hexp (t : Fin s.len) : HasDerivAt (fun r' : ℝ ↦ Real.exp (w₀ t + r' * δ t))
        (Real.exp (w₀ t + r * δ t) * δ t) r := by
      have hlin : HasDerivAt (fun r' : ℝ ↦ w₀ t + r' * δ t) (δ t) r := by
        simpa using ((hasDerivAt_id r).mul_const (δ t)).const_add (w₀ t)
      exact hlin.exp
    have hdiv : HasDerivAt
        (fun r' : ℝ ↦ (∑ t : Fin s.len, Real.exp (w₀ t + r' * δ t) * v t) /
          (∑ t : Fin s.len, Real.exp (w₀ t + r' * δ t)))
        ((A * Z - B * C) / Z ^ 2) r :=
      (HasDerivAt.fun_sum fun t _ ↦ (hexp t).mul_const (v t)).div
        (HasDerivAt.fun_sum fun t _ ↦ hexp t) hZpos.ne'
    rw [funext hφ_eq]; refine hdiv.congr_deriv ?_
    have h1 : ∑ t : Fin s.len, attnProb E (W₂ + r • Δ) s t * v t * δ t = A / Z := by
      rw [show A = ∑ t : Fin s.len, Real.exp (w₀ t + r * δ t) * v t * δ t from
        Finset.sum_congr rfl fun _ _ ↦ by ring, Finset.sum_div]
      exact Finset.sum_congr rfl fun t _ ↦ by
        simp only [attnProb_apply, hlog, Z, div_mul_eq_mul_div]
    have h2 : ∑ t : Fin s.len, attnProb E (W₂ + r • Δ) s t * v t = B / Z := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun t _ ↦ by
        simp only [attnProb_apply, hlog, Z, div_mul_eq_mul_div]
    have h3 : ∑ t : Fin s.len, attnProb E (W₂ + r • Δ) s t * δ t = C / Z := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun t _ ↦ by
        simp only [attnProb_apply, hlog, Z, div_mul_eq_mul_div]
    dsimp only [φ']; rw [h1, h2, h3]; field_simp [hZpos.ne']
  have hbound (r : ℝ) : ‖φ' r‖ ≤ maxEmbedNorm E ^ 4 * ‖V‖ * ‖Δ‖ := by
    rw [Real.norm_eq_abs]
    exact (abs_weighted_cov_le Finset.univ (fun t _ ↦ attnProb_nonneg E (W₂ + r • Δ) s t)
      (sum_attnProb E (W₂ + r • Δ) s) (by positivity) (by positivity)
      (fun t _ ↦ abs_dotProduct_mulVec_le E V (s.tokens t) s.lastToken)
      (fun t _ ↦ abs_dotProduct_mulVec_le E Δ (s.tokens t) s.lastToken)).trans_eq (by ring)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.Icc (0 : ℝ) 1) (fun r _ ↦ (hderiv r).hasDerivWithinAt) (fun r _ ↦ hbound r)
    (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hφ10 : φ 1 - φ 0 = ‖V‖ ^ 2 := by
    simp only [φ, one_smul, zero_smul, add_zero, add_sub_cancel, ← inner_sub_right,
      real_inner_self_eq_norm_sq, V, Δ]
  rw [hφ10, sub_zero, norm_one, mul_one, Real.norm_of_nonneg (sq_nonneg _)] at hmvt
  by_cases hV : ‖V‖ = 0
  · rw [hV]; positivity
  · exact le_of_mul_le_mul_left (by nlinarith) (lt_of_le_of_ne (norm_nonneg V) (Ne.symm hV))

/-- Global Lipschitz continuity of `gradient (logErmRisk E c D)` with constant `lipConst E D`
under an aligned prediction head and realizable dataset. -/
theorem lipschitz_gradient_logErmRisk {n K d : ℕ} {E : Matrix (Fin K) (Fin d) ℝ}
    {c : Fin K → Fin d → ℝ} {D : Dataset n K} (hc : IsAlignedHead E c) (hD : IsRealizable D)
    (W₁ W₂ : Matrix (Fin d) (Fin d) ℝ) :
    ‖gradient (logErmRisk E c D) W₁ - gradient (logErmRisk E c D) W₂‖ ≤
      lipConst E D * ‖W₁ - W₂‖ := by
  rw [gradient_logErmRisk hc hD W₁, gradient_logErmRisk hc hD W₂, ← smul_sub,
    ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, _root_.inv_zero, zero_mul]
    exact mul_nonneg (lipConst_nonneg E D) (norm_nonneg _)
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsum := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      norm_sample_grad_sub_le E (D i) W₁ W₂)
    have havg := (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne'] :
        (n : ℝ)⁻¹ * ∑ _i : Fin n, maxEmbedNorm E ^ 4 * ‖W₁ - W₂‖ = maxEmbedNorm E ^ 4 * ‖W₁ - W₂‖)
    have hT : (1 : ℝ) ≤ 2 * Real.sqrt (maxSeqLen D) := by
      have h1 : (1 : ℝ) ≤ (maxSeqLen D : ℝ) := by exact_mod_cast maxSeqLen_pos hn D
      linarith [show (1 : ℝ) ≤ Real.sqrt (maxSeqLen D) by simpa using Real.sqrt_le_sqrt h1]
    have hL : maxEmbedNorm E ^ 4 ≤ lipConst E D := by
      rw [lipConst_def]
      linarith [mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ maxEmbedNorm E ^ 4)]
    exact havg.trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))

/-- Coordinate-free `lipConst E D`-smoothness (`TauCeti.HasLipschitzGrad`) of `logErmRisk E c D`
under an aligned prediction head and realizable dataset. -/
theorem hasLipschitzGrad_logErmRisk {n K d : ℕ} {E : Matrix (Fin K) (Fin d) ℝ}
    {c : Fin K → Fin d → ℝ} {D : Dataset n K} (hc : IsAlignedHead E c) (hD : IsRealizable D) :
    TauCeti.HasLipschitzGrad (lipConst E D) (logErmRisk E c D) (gradient (logErmRisk E c D)) :=
  ⟨lipConst_nonneg E D, hasFDerivAt_logErmRisk hc hD, lipschitz_gradient_logErmRisk hc hD⟩
end Smoothness

/-! ### 3. Convexity and strict convexity on active and cyclic subspaces -/
section Convexity
/-- Precomposing a globally convex function with a linear equivalence preserves global convexity. -/
theorem convexOn_comp_linearEquiv {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (T : X ≃ₗ[ℝ] Y) {f : Y → ℝ}
    (hf : ConvexOn ℝ Set.univ f) : ConvexOn ℝ Set.univ (f ∘ T) :=
  hf.comp_linearMap T.toLinearMap

/-- Precomposing a function strictly convex on `S` with a linear equivalence `T` yields a function
strictly convex on `T ⁻¹' S`. -/
theorem strictConvexOn_comp_linearEquiv {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (T : X ≃ₗ[ℝ] Y) {S : Set Y} {f : Y → ℝ}
    (hf : StrictConvexOn ℝ S f) : StrictConvexOn ℝ (T ⁻¹' S) (f ∘ T) := by
  refine ⟨hf.1.linear_preimage T.toLinearMap, fun x₁ hx₁ x₂ hx₂ hne a b ha hb hab ↦ ?_⟩
  simp only [Function.comp_apply, map_add, map_smul]
  exact hf.2 hx₁ hx₂ (T.injective.ne hne) ha hb hab

/-- Precomposing a globally strictly convex function with a linear equivalence preserves global
strict convexity. -/
theorem strictConvexOn_univ_comp_linearEquiv {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (T : X ≃ₗ[ℝ] Y) {f : Y → ℝ}
    (hf : StrictConvexOn ℝ Set.univ f) : StrictConvexOn ℝ Set.univ (f ∘ T) :=
  strictConvexOn_comp_linearEquiv T hf

/-- Equality in Jensen's inequality for `Finset.logSumExp` at a strict convex combination implies
that `f - g` is constant across `s`. -/
theorem eq_sub_of_logSumExp_combo_eq {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f g : ι → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (heq : s.logSumExp (a • f + b • g) = a * s.logSumExp f + b * s.logSumExp g)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) : f i - g i = f j - g j := by
  set h := a • f + b • g; set p := s.softmax h
  have hp : s.IsSimplexWeightOn p := Finset.isSimplexWeightOn_softmax hs h
  have hEf := Finset.sum_mul_sub_sum_mul_log_le_logSumExp hp f
  have hEg := Finset.sum_mul_sub_sum_mul_log_le_logSumExp hp g
  have hEh := (Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff hp h).mpr fun _ _ ↦ rfl
  have hcombo : a * (∑ k ∈ s, p k * f k - ∑ k ∈ s, p k * Real.log (p k)) +
      b * (∑ k ∈ s, p k * g k - ∑ k ∈ s, p k * Real.log (p k)) =
      ∑ k ∈ s, p k * h k - ∑ k ∈ s, p k * Real.log (p k) := by
    have hlin : a * ∑ k ∈ s, p k * f k + b * ∑ k ∈ s, p k * g k = ∑ k ∈ s, p k * h k := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hent : (a + b) * ∑ k ∈ s, p k * Real.log (p k) = ∑ k ∈ s, p k * Real.log (p k) := by
      rw [hab, one_mul]
    linarith
  have hpf := (Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff hp f).mp (by nlinarith)
  have hpg := (Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff hp g).mp (by nlinarith)
  have hlog_i : f i - s.logSumExp f = g i - s.logSumExp g := by
    rw [← Finset.log_softmax hs f i, ← Finset.log_softmax hs g i, ← hpf i hi, ← hpg i hi]
  have hlog_j : f j - s.logSumExp f = g j - s.logSumExp g := by
    rw [← Finset.log_softmax hs f j, ← Finset.log_softmax hs g j, ← hpf j hj, ← hpg j hj]
  linarith

/-- Subspace $\mathcal{S}_K \subseteq \mathbb{R}^{d \times d}$ spanned by all outer products
$e_i e_j^\top$ of vocabulary embeddings. -/
def embedSpanSubspace {K d : ℕ} (E : Matrix (Fin K) (Fin d) ℝ) :
    Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) :=
  Submodule.span ℝ {M | ∃ i j : Fin K, M = Matrix.vecMulVec (E i) (E j)}

/-- Defining formula for `embedSpanSubspace`. -/
theorem embedSpanSubspace_def {K d : ℕ} (E : Matrix (Fin K) (Fin d) ℝ) :
    embedSpanSubspace E =
      Submodule.span ℝ {M | ∃ i j : Fin K, M = Matrix.vecMulVec (E i) (E j)} := rfl

/-- The active edge subspace `activeSubspace E D` is contained in `embedSpanSubspace E`. -/
theorem activeSubspace_le_embedSpanSubspace {n K d : ℕ} (E : Matrix (Fin K) (Fin d) ℝ)
    (D : Dataset n K) : activeSubspace E D ≤ embedSpanSubspace E := by
  rw [activeSubspace_def, Submodule.span_le]; rintro _ ⟨k, i, j, _, rfl⟩
  rw [tokenPairMat_def, ← vecMulVec_sub_left]
  exact Submodule.sub_mem _ (Submodule.subset_span ⟨i, k, rfl⟩)
    (Submodule.subset_span ⟨j, k, rfl⟩)

/-- Orthogonal projection onto `embedSpanSubspace E` leaves `ermRisk E c ℓ D` invariant. -/
theorem ermRisk_starProjection_embedSpanSubspace {n K d : ℕ} (E : Matrix (Fin K) (Fin d) ℝ)
    (c : Fin K → Fin d → ℝ) (ℓ : ℝ → ℝ) (D : Dataset n K) (W : Matrix (Fin d) (Fin d) ℝ) :
    ermRisk E c ℓ D ((embedSpanSubspace E).starProjection W) = ermRisk E c ℓ D W := by
  set P := (embedSpanSubspace E).starProjection W
  have horth : W - P ∈ (embedSpanSubspace E)ᗮ := Submodule.sub_starProjection_mem_orthogonal W
  have hlogits (s : Sample K) : attnLogits E P s = attnLogits E W s := by
    ext t
    have h0 := (Submodule.mem_orthogonal _ _).mp horth _
      (Submodule.subset_span ⟨s.tokens t, s.lastToken, rfl⟩)
    rw [inner_sub_right, inner_vecMulVec_left, inner_vecMulVec_left, sub_eq_zero] at h0
    simp only [attnLogits_def, h0]
  simp only [ermRisk_def, sampleScore_def, attnOut_def, attnProb_def, hlogits]

/-- Orthogonal projection onto `embedSpanSubspace E` leaves `logErmRisk E c D` invariant. -/
theorem logErmRisk_starProjection_embedSpanSubspace {n K d : ℕ} (E : Matrix (Fin K) (Fin d) ℝ)
    (c : Fin K → Fin d → ℝ) (D : Dataset n K) (W : Matrix (Fin d) (Fin d) ℝ) :
    logErmRisk E c D ((embedSpanSubspace E).starProjection W) = logErmRisk E c D W :=
  ermRisk_starProjection_embedSpanSubspace E c logLoss D W

private lemma logLoss_sampleScore_combo_sub {K d : ℕ} {E : Matrix (Fin K) (Fin d) ℝ}
    {c : Fin K → Fin d → ℝ} {s : Sample K} (hc : IsAlignedHead E c)
    (hs : ∃ t, s.tokens t = s.label) (W₁ W₂ : Matrix (Fin d) (Fin d) ℝ) {a b : ℝ}
    (hab : a + b = 1) :
    a * logLoss (sampleScore E c W₁ s) + b * logLoss (sampleScore E c W₂ s) -
        logLoss (sampleScore E c (a • W₁ + b • W₂) s) =
      a * (Finset.univ : Finset (Fin s.len)).logSumExp (attnLogits E W₁ s) +
        b * (Finset.univ : Finset (Fin s.len)).logSumExp (attnLogits E W₂ s) -
        (Finset.univ : Finset (Fin s.len)).logSumExp
          (a • attnLogits E W₁ s + b • attnLogits E W₂ s) := by
  rw [logLoss_sampleScore_eq hc hs (a • W₁ + b • W₂), logLoss_sampleScore_eq hc hs W₁,
    logLoss_sampleScore_eq hc hs W₂]
  have hlog_lin : attnLogits E (a • W₁ + b • W₂) s =
      a • attnLogits E W₁ s + b • attnLogits E W₂ s := by
    ext t; simp [attnLogits_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul]
  have hlbl_lin : dotProduct (E s.label) ((a • W₁ + b • W₂).mulVec (E s.lastToken)) =
      a * dotProduct (E s.label) (W₁.mulVec (E s.lastToken)) +
        b * dotProduct (E s.label) (W₂.mulVec (E s.lastToken)) := by
    simp [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
  have hc₀ : a * Real.log ((Finset.univ.filter (fun t : Fin s.len ↦ s.tokens t = s.label)).card : ℝ)
      + b * Real.log ((Finset.univ.filter (fun t : Fin s.len ↦ s.tokens t = s.label)).card : ℝ) =
      Real.log ((Finset.univ.filter (fun t : Fin s.len ↦ s.tokens t = s.label)).card : ℝ) := by
    rw [← add_mul, hab, one_mul]
  rw [hlog_lin, hlbl_lin]; linarith

private lemma convexOn_logLoss_sampleScore {K d : ℕ} {E : Matrix (Fin K) (Fin d) ℝ}
    {c : Fin K → Fin d → ℝ} {s : Sample K} (hc : IsAlignedHead E c)
    (hs : ∃ t, s.tokens t = s.label) :
    ConvexOn ℝ Set.univ (fun W : Matrix (Fin d) (Fin d) ℝ ↦ logLoss (sampleScore E c W s)) := by
  refine ⟨convex_univ, fun W₁ _ W₂ _ a b ha hb hab ↦ ?_⟩
  have hlse := (Finset.convexOn_univ_logSumExp s.univ_nonempty).2
    (Set.mem_univ (attnLogits E W₁ s)) (Set.mem_univ (attnLogits E W₂ s)) ha hb hab
  dsimp only; simp only [smul_eq_mul] at hlse ⊢
  linarith [logLoss_sampleScore_combo_sub hc hs W₁ W₂ hab]

/-- Global convexity of `logErmRisk E c D` on `Matrix (Fin d) (Fin d) ℝ` under an aligned
prediction head and realizable dataset. -/
theorem convexOn_logErmRisk {n K d : ℕ} {E : Matrix (Fin K) (Fin d) ℝ}
    {c : Fin K → Fin d → ℝ} {D : Dataset n K} (hc : IsAlignedHead E c) (hD : IsRealizable D) :
    ConvexOn ℝ Set.univ (logErmRisk E c D) := by
  refine ⟨convex_univ, fun W₁ _ W₂ _ a b ha hb hab ↦ ?_⟩
  simp only [ermRisk_def, smul_eq_mul]
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, logLoss (sampleScore E c (a • W₁ + b • W₂) (D i))
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (a * logLoss (sampleScore E c W₁ (D i)) +
          b * logLoss (sampleScore E c W₂ (D i))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          (convexOn_logLoss_sampleScore hc (hD i)).2 (Set.mem_univ W₁) (Set.mem_univ W₂)
            ha hb hab) (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = a * ((n : ℝ)⁻¹ * ∑ i : Fin n, logLoss (sampleScore E c W₁ (D i))) +
          b * ((n : ℝ)⁻¹ * ∑ i : Fin n, logLoss (sampleScore E c W₂ (D i))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

/-- Strict convexity of `logErmRisk E c D` on `activeSubspace E D` under an aligned prediction
head and realizable dataset. -/
theorem strictConvexOn_activeSubspace_logErmRisk {n K d : ℕ} {E : Matrix (Fin K) (Fin d) ℝ}
    {c : Fin K → Fin d → ℝ} {D : Dataset n K} (hc : IsAlignedHead E c) (hD : IsRealizable D) :
    StrictConvexOn ℝ (activeSubspace E D : Set (Matrix (Fin d) (Fin d) ℝ))
      (logErmRisk E c D) := by
  refine ⟨(activeSubspace E D).convex, fun W₁ hW₁ W₂ hW₂ hne a b ha hb hab ↦ ?_⟩
  have hle := (convexOn_logErmRisk hc hD).2 (Set.mem_univ W₁) (Set.mem_univ W₂) ha.le hb.le hab
  refine lt_of_le_of_ne hle fun heq ↦ hne ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hbot : activeSubspace E D = ⊥ := by
      rw [activeSubspace_def, Submodule.span_eq_bot]
      rintro _ ⟨_, _, _, ⟨_, i, _⟩, rfl⟩; exact Fin.elim0 i
    have h1 : W₁ ∈ (⊥ : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) := hbot ▸ hW₁
    have h2 : W₂ ∈ (⊥ : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) := hbot ▸ hW₂
    rw [Submodule.mem_bot] at h1 h2; exact h1.trans h2.symm
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    simp only [ermRisk_def, smul_eq_mul] at heq
    have hsum_eq : ∑ i : Fin n, logLoss (sampleScore E c (a • W₁ + b • W₂) (D i)) =
        ∑ i : Fin n, (a * logLoss (sampleScore E c W₁ (D i)) +
          b * logLoss (sampleScore E c W₂ (D i))) := by
      have hrhs : a * ((n : ℝ)⁻¹ * ∑ i : Fin n, logLoss (sampleScore E c W₁ (D i))) +
          b * ((n : ℝ)⁻¹ * ∑ i : Fin n, logLoss (sampleScore E c W₂ (D i))) =
          (n : ℝ)⁻¹ * ∑ i : Fin n, (a * logLoss (sampleScore E c W₁ (D i)) +
            b * logLoss (sampleScore E c W₂ (D i))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
      exact mul_left_cancel₀ (inv_ne_zero hn_pos.ne') (heq.trans hrhs)
    have hterm_eq : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        logLoss (sampleScore E c (a • W₁ + b • W₂) (D i)) =
          a * logLoss (sampleScore E c W₁ (D i)) + b * logLoss (sampleScore E c W₂ (D i)) :=
      (Finset.sum_eq_sum_iff_of_le fun i _ ↦ (convexOn_logLoss_sampleScore hc (hD i)).2
        (Set.mem_univ W₁) (Set.mem_univ W₂) ha.le hb.le hab).mp hsum_eq
    have horth : W₁ - W₂ ∈ (activeSubspace E D)ᗮ := by
      have hspan : activeSubspace E D ≤ (ℝ ∙ (W₁ - W₂))ᗮ := by
        rw [activeSubspace_def, Submodule.span_le]
        rintro _ ⟨k, y, x, ⟨_, i, rfl, rfl, t₂, rfl⟩, rfl⟩
        obtain ⟨t₁, ht₁⟩ := hD i
        have hi := hterm_eq i (Finset.mem_univ i)
        have hsub := logLoss_sampleScore_combo_sub hc (hD i) W₁ W₂ hab
        have hlse_eq :
            (Finset.univ : Finset (Fin (D i).len)).logSumExp
                (a • attnLogits E W₁ (D i) + b • attnLogits E W₂ (D i)) =
              a * (Finset.univ : Finset (Fin (D i).len)).logSumExp (attnLogits E W₁ (D i)) +
                b * (Finset.univ : Finset (Fin (D i).len)).logSumExp (attnLogits E W₂ (D i)) := by
          linarith
        have hdiff := eq_sub_of_logSumExp_combo_eq (D i).univ_nonempty ha hb hab hlse_eq
          (Finset.mem_univ t₁) (Finset.mem_univ t₂)
        rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left,
          inner_tokenPairMat_left, ← ht₁, Matrix.sub_mulVec, dotProduct_sub, sub_dotProduct,
          sub_dotProduct]
        simp only [attnLogits_def] at hdiff; linarith
      exact fun M hM ↦ Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hspan hM)
    exact sub_eq_zero.mp (inner_self_eq_zero.mp
      ((Submodule.mem_orthogonal _ _).mp horth (W₁ - W₂) ((activeSubspace E D).sub_mem hW₁ hW₂)))

/-- Row-major vectorization linear equivalence `Matrix (Fin d) (Fin d) ℝ ≃ₗ[ℝ] (Fin (d * d) → ℝ)`
sending `W` to `p ↦ W (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2`. -/
def vecMatEquiv (d : ℕ) : Matrix (Fin d) (Fin d) ℝ ≃ₗ[ℝ] (Fin (d * d) → ℝ) where
  toFun W p := W (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  invFun v := Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv W := by ext i j; dsimp only [Matrix.of_apply]; rw [Equiv.symm_apply_apply]
  right_inv v := by ext p; dsimp only [Matrix.of_apply]; rw [Prod.mk.eta, Equiv.apply_symm_apply]

/-- Entry formula `vecMatEquiv d W (finProdFinEquiv (i, j)) = W i j`. -/
@[simp, grind =]
theorem vecMatEquiv_apply_finProdFinEquiv (d : ℕ) (W : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    vecMatEquiv d W (finProdFinEquiv (i, j)) = W i j := by
  change W (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = W i j
  rw [Equiv.symm_apply_apply]

/-- Inverse entry formula `(vecMatEquiv d).symm v i j = v (finProdFinEquiv (i, j))`. -/
@[simp, grind =]
theorem vecMatEquiv_symm_apply (d : ℕ) (v : Fin (d * d) → ℝ) (i j : Fin d) :
    (vecMatEquiv d).symm v i j = v (finProdFinEquiv (i, j)) := rfl

/-- Under identity embeddings, `vecMatEquiv d W (finProdFinEquiv (i, j))` equals the bilinear form
$e_i^\top W e_j$. -/
theorem vecMatEquiv_apply_finProdFinEquiv_eq_dotProduct (d : ℕ) (W : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) :
    vecMatEquiv d W (finProdFinEquiv (i, j)) =
      dotProduct ((1 : Matrix (Fin d) (Fin d) ℝ) i)
        (W.mulVec ((1 : Matrix (Fin d) (Fin d) ℝ) j)) := by
  simp [Matrix.mulVec, dotProduct, Matrix.one_apply]

/-- Global convexity of the vectorized empirical log-loss risk
`logErmRisk 1 c D ∘ (vecMatEquiv d).symm` under identity embeddings and realizability. -/
theorem convexOn_logErmRisk_comp_vecMatEquiv_symm {n d : ℕ} {c : Fin d → Fin d → ℝ}
    {D : Dataset n d} (hc : IsAlignedHead (1 : Matrix (Fin d) (Fin d) ℝ) c)
    (hD : IsRealizable D) :
    ConvexOn ℝ Set.univ
      (logErmRisk (1 : Matrix (Fin d) (Fin d) ℝ) c D ∘ (vecMatEquiv d).symm) :=
  convexOn_comp_linearEquiv (vecMatEquiv d).symm (convexOn_logErmRisk hc hD)

/-- Strict convexity of the vectorized empirical log-loss risk
`logErmRisk 1 c D ∘ (vecMatEquiv d).symm` on the `vecMatEquiv d` image of `activeSubspace 1 D`. -/
theorem strictConvexOn_activeSubspace_logErmRisk_comp_vecMatEquiv_symm {n d : ℕ}
    {c : Fin d → Fin d → ℝ} {D : Dataset n d}
    (hc : IsAlignedHead (1 : Matrix (Fin d) (Fin d) ℝ) c) (hD : IsRealizable D) :
    StrictConvexOn ℝ
      (vecMatEquiv d ''
        (activeSubspace (1 : Matrix (Fin d) (Fin d) ℝ) D : Set (Matrix (Fin d) (Fin d) ℝ)))
      (logErmRisk (1 : Matrix (Fin d) (Fin d) ℝ) c D ∘ (vecMatEquiv d).symm) := by
  have himg : vecMatEquiv d ''
      (activeSubspace (1 : Matrix (Fin d) (Fin d) ℝ) D : Set (Matrix (Fin d) (Fin d) ℝ)) =
      (vecMatEquiv d).symm ⁻¹'
        (activeSubspace (1 : Matrix (Fin d) (Fin d) ℝ) D : Set (Matrix (Fin d) (Fin d) ℝ)) := by
    ext v
    exact ⟨by rintro ⟨W, hW, rfl⟩; simpa using hW,
      fun hv ↦ ⟨(vecMatEquiv d).symm v, hv, (vecMatEquiv d).apply_symm_apply v⟩⟩
  rw [himg]
  exact strictConvexOn_comp_linearEquiv (vecMatEquiv d).symm
    (strictConvexOn_activeSubspace_logErmRisk hc hD)

/-- Strict convexity of `logErmRisk E c D` on `cyclicSubspace E D` under an aligned prediction
head and realizable dataset. -/
theorem strictConvexOn_cyclicSubspace_logErmRisk {n K d : ℕ} {E : Matrix (Fin K) (Fin d) ℝ}
    {c : Fin K → Fin d → ℝ} {D : Dataset n K} (hc : IsAlignedHead E c) (hD : IsRealizable D) :
    StrictConvexOn ℝ (cyclicSubspace E D : Set (Matrix (Fin d) (Fin d) ℝ))
      (logErmRisk E c D) :=
  (strictConvexOn_activeSubspace_logErmRisk hc hD).subset
    (cyclicSubspace_le_activeSubspace E D) (cyclicSubspace E D).convex

/-- Combined global convexity on `Set.univ` and strict convexity on `cyclicSubspace E D` for
`logErmRisk E c D` under an aligned prediction head and realizable dataset. -/
theorem convexOn_and_strictConvexOn_cyclicSubspace_logErmRisk {n K d : ℕ}
    {E : Matrix (Fin K) (Fin d) ℝ} {c : Fin K → Fin d → ℝ} {D : Dataset n K}
    (hc : IsAlignedHead E c) (hD : IsRealizable D) :
    ConvexOn ℝ Set.univ (logErmRisk E c D) ∧
      StrictConvexOn ℝ (cyclicSubspace E D : Set (Matrix (Fin d) (Fin d) ℝ))
        (logErmRisk E c D) :=
  ⟨convexOn_logErmRisk hc hD, strictConvexOn_cyclicSubspace_logErmRisk hc hD⟩
end Convexity
end Papers.arxiv_2403_08081
