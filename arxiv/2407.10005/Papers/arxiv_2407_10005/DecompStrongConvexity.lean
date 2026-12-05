module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcong Li, Ankit Singh Rawat, Samet
   Oymak, "Fine-grained Analysis of In-context Linear Estimation: Data, Architecture, and
   Beyond", arXiv:2407.10005 (v1), https://arxiv.org/abs/2407.10005. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10005.GramSpectralBounds

/-!
# Decomposition Criteria for Strong Convexity of PGD Risk

Formalizes Lemma 2 of Section 2 (`sec/setup.tex`) and Appendix A (`app/simplified.tex`):

* `pgdRisk_strongConvexOn_of_noise_decomp`: **Lemma 2, Claim 1**: if
  $\sigma > 0$, $(\xi_i)_{i=1}^n$ are zero-mean uncorrelated variance-$\sigma^2$ noise variables
  independent of $(x_1, x_2, X_1, X_2, \beta)$, $\xi_{\mathrm{query}}$ and the baseline signal
  terms are square-integrable, and $(x_1, X_1)$ have full-rank covariance and are mutually
  independent of each other and $(x_2, X_2)$, then `pgdRisk` is strongly convex.
* `pgdRisk_strongConvexOn_of_signal_decomp`: **Lemma 2, Claim 2**: if
  $(\xi_i)_{i=1}^n$ are zero-mean square-integrable noise variables independent of $(X, x, \beta)$,
  $\xi_{\mathrm{query}}$ is square-integrable, and $(x_1, \beta_1, X_1)$ have full-rank
  covariance, eighth-moment integrability, and are mutually independent of each other and
  $(x_2, \beta_2, X_2)$, then `pgdRisk` is strongly convex.
* `pgdRisk_strongConvexOn_of_decomp`: **Lemma 2**, combined disjunction.

## Main declarations

* `Papers.arxiv_2407_10005.pgdRisk_strongConvexOn_of_noise_decomp`,
  `Papers.arxiv_2407_10005.pgdRisk_strongConvexOn_of_signal_decomp`,
  `Papers.arxiv_2407_10005.pgdRisk_strongConvexOn_of_decomp`.

## Source correspondence

* `sec/setup.tex`: `\label{lemma cvx 2}`.
* `app/simplified.tex`: Proof of Lemma 2.

## Formalization Notes

None (in `app/simplified.tex`, the proof of Claim 2 passes through an auxiliary splitting
$X^\top X = A + B$ omitting cross-terms pointwise, whereas directly splitting $x = x_1' + x_2'$,
$\beta = \beta_1' + \beta_2'$, and $X^\top X = \Sigma_X + (X^\top X - \Sigma_X)$ establishes
Lemma 2 without modification).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2407_10005

section DecompositionLemma2

variable {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}

private lemma integral_sub_integral_eq_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : Integrable f P) :
    ∫ ω, (f ω - ∫ ω', f ω' ∂P) ∂P = 0 := by
  rw [integral_sub hf (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]

private lemma dot_mul_transpose_mulVec_eq_sum {n d : ℕ} (x : Fin d → ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (ξ : Fin n → ℝ) :
    x ⬝ᵥ (W * Xᵀ).mulVec ξ = ∑ i : Fin n, ξ i * (x ⬝ᵥ W.mulVec (X i)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
  have hL : (∑ k : Fin d, x k * ∑ i : Fin n, (∑ l : Fin d, W k l * X i l) * ξ i) =
      ∑ k : Fin d, ∑ i : Fin n, ∑ l : Fin d, ξ i * (x k * W k l * X i l) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hR : (∑ i : Fin n, ξ i * ∑ k : Fin d, x k * ∑ l : Fin d, W k l * X i l) =
      ∑ i : Fin n, ∑ k : Fin d, ∑ l : Fin d, ξ i * (x k * W k l * X i l) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hL, hR]; exact Finset.sum_comm

private lemma strongConvexOn_pgdRisk_of_quad_ge {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_sig_base : MemLp (fun ω ↦ x ω ⬝ᵥ β ω) 2 P)
    (h_ξq : MemLp ξ_query 2 P)
    (h_ξ_mem : ∀ i : Fin n, MemLp (fun ω ↦ ξ ω i) 2 P)
    (h_ξ_zero : ∀ i : Fin n, ∫ ω, ξ ω i ∂P = 0)
    (h_ξ_ind : IndepFun ξ (fun ω ↦ (X ω, x ω, β ω)) P)
    (h_L1 : ∀ W : Matrix (Fin d) (Fin d) ℝ,
      MemLp (fun ω ↦ x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)) 2 P)
    (h_L2_meas : ∀ (W : Matrix (Fin d) (Fin d) ℝ) (i : Fin n),
      ∃ g : (Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ)) → ℝ,
        Measurable g ∧ (fun ω ↦ x ω ⬝ᵥ W.mulVec (X ω i)) = g ∘ (fun ω ↦ (X ω, x ω, β ω)))
    (h_L2_row_mem : ∀ (W : Matrix (Fin d) (Fin d) ℝ) (i : Fin n),
      MemLp (fun ω ↦ x ω ⬝ᵥ W.mulVec (X ω i)) 2 P)
    (h_L2 : ∀ W : Matrix (Fin d) (Fin d) ℝ,
      MemLp (fun ω ↦ x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)) 2 P)
    (h_L1_meas : ∀ W : Matrix (Fin d) (Fin d) ℝ,
      ∃ g : (Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ)) → ℝ,
        Measurable g ∧
          (fun ω ↦ x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)) =
            g ∘ (fun ω ↦ (X ω, x ω, β ω)))
    {m : ℝ} (hquad : ∀ W : Matrix (Fin d) (Fin d) ℝ, (m / 2) * ‖W‖ ^ 2 ≤ pgdQuadObj P X x β ξ W) :
    StrongConvexOn (Set.univ : Set (Matrix (Fin d) (Fin d) ℝ)) m
      (pgdRisk P X x β ξ ξ_query) := by
  let y : Ω → ℝ := fun ω ↦ linearQueryLabel (x ω) (β ω) (ξ_query ω)
  let L₁ (W : Matrix (Fin d) (Fin d) ℝ) (ω : Ω) : ℝ :=
    x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)
  let L₂ (W : Matrix (Fin d) (Fin d) ℝ) (ω : Ω) : ℝ :=
    x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)
  let L (W : Matrix (Fin d) (Fin d) ℝ) (ω : Ω) : ℝ := L₁ W ω + L₂ W ω
  have hy_mem : MemLp y 2 P := by
    rw [show y = fun ω ↦ x ω ⬝ᵥ β ω + ξ_query ω from funext fun ω ↦ linearQueryLabel_def ..]
    exact h_sig_base.add h_ξq
  have hL_mem (W : Matrix (Fin d) (Fin d) ℝ) : MemLp (L W) 2 P := (h_L1 W).add (h_L2 W)
  have hpgd_eq (W : Matrix (Fin d) (Fin d) ℝ) (ω : Ω) :
      pgdPred W (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω) = L W ω := by
    rw [pgdPred_def, linearDemoLabels_def, Matrix.mulVec_add, dotProduct_add]
    simp only [L, L₁, L₂, Matrix.mulVec_mulVec]
  have hcross (W : Matrix (Fin d) (Fin d) ℝ) : ∫ ω, L₂ W ω * L₁ W ω ∂P = 0 := by
    rw [show (fun ω ↦ L₂ W ω * L₁ W ω) =
        fun ω ↦ (∑ i : Fin n, ξ ω i * (x ω ⬝ᵥ W.mulVec (X ω i))) * L₁ W ω from
      funext fun ω ↦ by rw [show L₂ W ω = _ from dot_mul_transpose_mulVec_eq_sum ..]]
    exact integral_sum_mul_zero_mean_indep h_ξ_ind h_ξ_mem h_ξ_zero (h_L2_meas W)
      (h_L2_row_mem W) (h_L1_meas W) (h_L1 W)
  have hL_sq_eq (W : Matrix (Fin d) (Fin d) ℝ) :
      ∫ ω, (L W ω) ^ 2 ∂P = pgdQuadObj P X x β ξ W := by
    have h12 : Integrable (fun ω ↦ (L₁ W ω) ^ 2 + (L₂ W ω) ^ 2) P :=
      (h_L1 W).integrable_sq.add (h_L2 W).integrable_sq
    have h3 : Integrable (fun ω ↦ 2 * (L₂ W ω * L₁ W ω)) P :=
      ((h_L2 W).integrable_mul (h_L1 W)).const_mul 2
    rw [show (fun ω ↦ (L W ω) ^ 2) =
        fun ω ↦ ((L₁ W ω) ^ 2 + (L₂ W ω) ^ 2) + 2 * (L₂ W ω * L₁ W ω) from
      funext fun ω ↦ by dsimp [L]; ring,
      integral_add h12 h3, integral_add (h_L1 W).integrable_sq (h_L2 W).integrable_sq,
      integral_const_mul, hcross W, mul_zero, add_zero, pgdQuadObj_def]
  refine ⟨convex_univ, fun U _ V _ a b ha hb hab ↦ ?_⟩
  have hL_lin (ω : Ω) : L (a • U + b • V) ω = a * L U ω + b * L V ω := by
    simp only [L, L₁, L₂, Matrix.add_mul, Matrix.smul_mul, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  have hL_sub (ω : Ω) : L U ω - L V ω = L (U - V) ω := by
    simp only [L, L₁, L₂, Matrix.sub_mul, Matrix.sub_mulVec, dotProduct_sub]
    ring
  have hpt (ω : Ω) :
      a * (y ω - L U ω) ^ 2 + b * (y ω - L V ω) ^ 2 -
          (y ω - L (a • U + b • V) ω) ^ 2 =
        a * b * (L (U - V) ω) ^ 2 := by
    rw [hL_lin ω, ← hL_sub ω]
    obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
    ring
  have hint_U : Integrable (fun ω ↦ (y ω - L U ω) ^ 2) P := (hy_mem.sub (hL_mem U)).integrable_sq
  have hint_V : Integrable (fun ω ↦ (y ω - L V ω) ^ 2) P := (hy_mem.sub (hL_mem V)).integrable_sq
  have hint_ab : Integrable (fun ω ↦ (y ω - L (a • U + b • V) ω) ^ 2) P :=
    (hy_mem.sub (hL_mem (a • U + b • V))).integrable_sq
  have hpar :
      a * pgdRisk P X x β ξ ξ_query U + b * pgdRisk P X x β ξ ξ_query V -
          pgdRisk P X x β ξ ξ_query (a • U + b • V) =
        a * b * pgdQuadObj P X x β ξ (U - V) := by
    simp only [pgdRisk_def, hpgd_eq]
    change a * (∫ ω, (y ω - L U ω) ^ 2 ∂P) + b * (∫ ω, (y ω - L V ω) ^ 2 ∂P) -
        (∫ ω, (y ω - L (a • U + b • V) ω) ^ 2 ∂P) = _
    rw [← integral_const_mul a, ← integral_const_mul b,
      ← integral_add (by exact hint_U.const_mul a) (by exact hint_V.const_mul b),
      ← integral_sub (by exact (hint_U.const_mul a).add (hint_V.const_mul b)) (by exact hint_ab)]
    have heq : (fun ω ↦ (a * (y ω - L U ω) ^ 2 + b * (y ω - L V ω) ^ 2) -
          (y ω - L (a • U + b • V) ω) ^ 2) =
        fun ω ↦ a * b * (L (U - V) ω) ^ 2 := funext hpt
    rw [heq, integral_const_mul, hL_sq_eq (U - V)]
  have hmul := mul_le_mul_of_nonneg_left (hquad (U - V)) (mul_nonneg ha hb)
  simp only [smul_eq_mul]
  linarith

private lemma measurable_row_dot_mulVec {d n : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) :
    Measurable (fun q : Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ) ↦
      q.2.1 ⬝ᵥ W.mulVec (q.1 i)) := by
  let Q := Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ)
  have hX := measurable_matrix_entry (measurable_fst : Measurable fun q : Q ↦ q.1)
  have hx (k : Fin d) : Measurable (fun q : Q ↦ q.2.1 k) :=
    (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
  rw [show (fun q : Q ↦ q.2.1 ⬝ᵥ W.mulVec (q.1 i)) =
      fun q : Q ↦ ∑ k : Fin d, q.2.1 k * ∑ l : Fin d, W k l * q.1 i l from rfl]
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    (hx k).mul (Finset.measurable_sum Finset.univ fun l _ ↦ measurable_const.mul (hX i l))

private lemma measurable_quad_gram_mulVec {d n : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (fun q : Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ) ↦
      q.2.1 ⬝ᵥ (W * q.1ᵀ * q.1).mulVec q.2.2) := by
  let Q := Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ)
  have hX := measurable_matrix_entry (measurable_fst : Measurable fun q : Q ↦ q.1)
  have hx (k : Fin d) : Measurable (fun q : Q ↦ q.2.1 k) :=
    (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
  have hβ (p : Fin d) : Measurable (fun q : Q ↦ q.2.2 p) :=
    (measurable_pi_apply p).comp (measurable_snd.comp measurable_snd)
  rw [show (fun q : Q ↦ q.2.1 ⬝ᵥ (W * q.1ᵀ * q.1).mulVec q.2.2) =
      fun q : Q ↦ ∑ k : Fin d, q.2.1 k *
        ∑ p : Fin d, (∑ i : Fin n, (∑ l : Fin d, W k l * q.1 i l) * q.1 i p) * q.2.2 p from rfl]
  refine Finset.measurable_sum Finset.univ fun k _ ↦
    (hx k).mul (Finset.measurable_sum Finset.univ fun p _ ↦ ?_)
  refine (Finset.measurable_sum Finset.univ fun i _ ↦
    (Finset.measurable_sum Finset.univ fun l _ ↦
      measurable_const.mul (hX i l)).mul (hX i p)).mul (hβ p)

/-! ### 1. Lemma 2, Claim 1 (Noise decomposition) -/

private lemma integral_noise_quad_eq {P : Measure Ω} {α : Type*}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {R : Ω → α} [MeasurableSpace α] {σ : ℝ}
    (W : Matrix (Fin d) (Fin d) ℝ)
    (hξ_cov : ∀ i j : Fin n, ∫ ω, ξ ω i * ξ ω j ∂P = if i = j then σ ^ 2 else 0)
    (hξ_ind : IndepFun ξ R P)
    (hξ_mem : ∀ i : Fin n, MemLp (fun ω ↦ ξ ω i) 2 P)
    (hc_mem : ∀ i : Fin n, MemLp (fun ω ↦ x ω ⬝ᵥ W.mulVec (X ω i)) 2 P)
    (hc_meas : ∀ i : Fin n, ∃ g : α → ℝ,
      Measurable g ∧ (fun ω ↦ x ω ⬝ᵥ W.mulVec (X ω i)) = g ∘ R) :
    ∫ ω, (x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)) ^ 2 ∂P =
      σ ^ 2 * ∑ i : Fin n, ∫ ω, (x ω ⬝ᵥ W.mulVec (X ω i)) ^ 2 ∂P := by
  let c : Fin n → Ω → ℝ := fun i ω ↦ x ω ⬝ᵥ W.mulVec (X ω i)
  have hsq : (fun ω ↦ (x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)) ^ 2) =
      fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, (ξ ω i * ξ ω j) * (c i ω * c j ω) := by
    ext ω
    have hlin : x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω) = ∑ i : Fin n, ξ ω i * c i ω := by
      have hL : x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω) =
          ∑ k : Fin d, ∑ l : Fin d, ∑ i : Fin n, ξ ω i * (x ω k * W k l * X ω i l) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
          Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hR : ∑ i : Fin n, ξ ω i * c i ω =
          ∑ i : Fin n, ∑ k : Fin d, ∑ l : Fin d, ξ ω i * (x ω k * W k l * X ω i l) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [c, dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hL, hR]
      calc (∑ k : Fin d, ∑ l : Fin d, ∑ i : Fin n, ξ ω i * (x ω k * W k l * X ω i l))
          = ∑ k : Fin d, ∑ i : Fin n, ∑ l : Fin d, ξ ω i * (x ω k * W k l * X ω i l) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i : Fin n, ∑ k : Fin d, ∑ l : Fin d, ξ ω i * (x ω k * W k l * X ω i l) :=
              Finset.sum_comm
    rw [hlin, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hind_ij (i j : Fin n) :
      IndepFun (fun ω ↦ ξ ω i * ξ ω j) (fun ω ↦ c i ω * c j ω) P := by
    obtain ⟨gi, hgi_m, hgi⟩ := hc_meas i; obtain ⟨gj, hgj_m, hgj⟩ := hc_meas j
    rw [show (fun ω ↦ c i ω * c j ω) = (fun r ↦ gi r * gj r) ∘ R from
      funext fun ω ↦ by simp only [c]; rw [congrFun hgi ω, congrFun hgj ω]; rfl]
    exact hξ_ind.comp ((measurable_pi_apply i).mul (measurable_pi_apply j)) (hgi_m.mul hgj_m)
  have hint_ij (i j : Fin n) :
      Integrable (fun ω ↦ (ξ ω i * ξ ω j) * (c i ω * c j ω)) P :=
    (hind_ij i j).integrable_mul ((hξ_mem i).integrable_mul (hξ_mem j))
      ((hc_mem i).integrable_mul (hc_mem j))
  have hterm (i j : Fin n) :
      ∫ ω, (ξ ω i * ξ ω j) * (c i ω * c j ω) ∂P =
        (if i = j then σ ^ 2 else 0) * ∫ ω, c i ω * c j ω ∂P := by
    rw [(hind_ij i j).integral_fun_mul_eq_mul_integral
        ((hξ_mem i).aestronglyMeasurable.mul (hξ_mem j).aestronglyMeasurable)
        ((hc_mem i).aestronglyMeasurable.mul (hc_mem j).aestronglyMeasurable), hξ_cov i j]
  rw [hsq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
  have hsum :
      ∑ i : Fin n, ∫ ω, ∑ j : Fin n, (ξ ω i * ξ ω j) * (c i ω * c j ω) ∂P =
        ∑ i : Fin n, σ ^ 2 * ∫ ω, (c i ω) ^ 2 ∂P := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint_ij i j]
    simp_rw [hterm i]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm])
      (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)]
    simp [sq]
  rw [hsum, Finset.mul_sum]

private lemma integral_sq_row_decomp_noise_ge {P : Measure Ω} [IsProbabilityMeasure P]
    {X X₁ X₂ : Ω → Matrix (Fin n) (Fin d) ℝ} {x x₁ x₂ : Ω → Fin d → ℝ}
    (hx : ∀ ω, x ω = x₁ ω + x₂ ω)
    (hX : ∀ ω, X ω = X₁ ω + X₂ ω)
    (hx₁_ind : IndepFun x₁ (fun ω ↦ (X₁ ω, x₂ ω, X₂ ω)) P)
    (hX₁_ind : IndepFun X₁ (fun ω ↦ (x₂ ω, X₂ ω)) P)
    (hx₁_mem : ∀ k : Fin d, MemLp (fun ω ↦ x₁ ω k) 4 P)
    (hx₂_mem : ∀ k : Fin d, MemLp (fun ω ↦ x₂ ω k) 4 P)
    (hX₁_mem : ∀ (i : Fin n) (k : Fin d), MemLp (fun ω ↦ X₁ ω i k) 4 P)
    (hX₂_mem : ∀ (i : Fin n) (k : Fin d), MemLp (fun ω ↦ X₂ ω i k) 4 P)
    (W : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) :
    ∫ ω, ((fun k ↦ x₁ ω k - ∫ ω', x₁ ω' k ∂P) ⬝ᵥ
        W.mulVec (fun k ↦ X₁ ω i k - ∫ ω', X₁ ω' i k ∂P)) ^ 2 ∂P ≤
      ∫ ω, (x ω ⬝ᵥ W.mulVec (X ω i)) ^ 2 ∂P := by
  let μx : Fin d → ℝ := fun k ↦ ∫ ω', x₁ ω' k ∂P
  let μX : Fin d → ℝ := fun k ↦ ∫ ω', X₁ ω' i k ∂P
  let x₁' : Ω → Fin d → ℝ := fun ω k ↦ x₁ ω k - μx k
  let x₂' : Ω → Fin d → ℝ := fun ω k ↦ x₂ ω k + μx k
  let X₁i' : Ω → Fin d → ℝ := fun ω k ↦ X₁ ω i k - μX k
  let X₂i' : Ω → Fin d → ℝ := fun ω k ↦ X₂ ω i k + μX k
  have hx₁_2 : ∀ k, MemLp (fun ω ↦ x₁ ω k) 2 P := fun k ↦ (hx₁_mem k).mono_exponent (by norm_num)
  have hX₁_2 : ∀ k, MemLp (fun ω ↦ X₁ ω i k) 2 P :=
    fun k ↦ (hX₁_mem i k).mono_exponent (by norm_num)
  have hX₂_2 : ∀ k, MemLp (fun ω ↦ X₂ ω i k) 2 P :=
    fun k ↦ (hX₂_mem i k).mono_exponent (by norm_num)
  have hx₁'_mem4 (k : Fin d) : MemLp (fun ω ↦ x₁' ω k) 4 P := (hx₁_mem k).sub (memLp_const _)
  have hx₂'_mem4 (k : Fin d) : MemLp (fun ω ↦ x₂' ω k) 4 P := (hx₂_mem k).add (memLp_const _)
  have hX₁'_mem4 (k : Fin d) : MemLp (fun ω ↦ X₁i' ω k) 4 P := (hX₁_mem i k).sub (memLp_const _)
  have hX₂'_mem4 (k : Fin d) : MemLp (fun ω ↦ X₂i' ω k) 4 P := (hX₂_mem i k).add (memLp_const _)
  have hX₁_swap : IndepFun X₁ (fun ω ↦ (x₁ ω, x₂ ω, X₂ ω)) P :=
    indepFun_swap_left
      (aemeasurable_pi_iff.mpr fun k ↦ (hx₁_mem k).aestronglyMeasurable.aemeasurable)
      (aemeasurable_pi_iff.mpr fun j ↦ aemeasurable_pi_iff.mpr fun k ↦
        (hX₁_mem j k).aestronglyMeasurable.aemeasurable)
      ((aemeasurable_pi_iff.mpr fun k ↦ (hx₂_mem k).aestronglyMeasurable.aemeasurable).prodMk
        (aemeasurable_pi_iff.mpr fun j ↦ aemeasurable_pi_iff.mpr fun k ↦
          (hX₂_mem j k).aestronglyMeasurable.aemeasurable)) hx₁_ind hX₁_ind
  have h1 : ∫ ω, (x₁' ω ⬝ᵥ W.mulVec (X ω i)) ^ 2 ∂P ≤
      ∫ ω, (x ω ⬝ᵥ W.mulVec (X ω i)) ^ 2 ∂P := by
    let Q := Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × Matrix (Fin n) (Fin d) ℝ
    let f₁ : (Fin d → ℝ) → (Fin d → ℝ) := fun z k ↦ z k - μx k
    let f₂ : Q → Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ) :=
      fun q ↦ (W, fun k ↦ q.2.1 k + μx k, fun k ↦ q.1 i k + q.2.2 i k)
    have hf₁ : Measurable f₁ :=
      Measurable.of_eval fun k ↦ (measurable_pi_apply k).sub measurable_const
    have hf₂ : Measurable f₂ := by
      have hm1 := measurable_matrix_entry (measurable_fst : Measurable fun q : Q ↦ q.1)
      have hm2 := measurable_matrix_entry
        (measurable_snd.comp measurable_snd : Measurable fun q : Q ↦ q.2.2)
      refine measurable_const.prodMk ((Measurable.of_eval fun k ↦
        ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)).add
          measurable_const).prodMk (Measurable.of_eval fun k ↦ (hm1 i k).add (hm2 i k)))
    have hind1 : IndepFun x₁' (fun ω ↦ (W, x₂' ω, X ω i)) P := by
      have heq2 : (fun ω ↦ (W, x₂' ω, X ω i)) = f₂ ∘ fun ω ↦ (X₁ ω, x₂ ω, X₂ ω) :=
        funext fun ω ↦ Prod.ext rfl (Prod.ext rfl (funext fun k ↦ by simp [f₂, hX ω]))
      rw [show x₁' = f₁ ∘ x₁ from rfl, heq2]; exact hx₁_ind.comp hf₁ hf₂
    have hmem2 : MemLp (fun ω ↦ x₂' ω ⬝ᵥ W.mulVec (X ω i)) 2 P := by
      rw [show (fun ω ↦ x₂' ω ⬝ᵥ W.mulVec (X ω i)) =
          fun ω ↦ (x₂' ω + 0) ⬝ᵥ W.mulVec (X₁ ω i + X₂ ω i) from
        funext fun ω ↦ by simp only [add_zero, hX ω]; rfl]
      exact memLp_two_dot_mulVec_add hx₂'_mem4 (fun _ ↦ MemLp.zero) (hX₁_mem i) (hX₂_mem i) W
    refine integral_quad_split_left (u₁ := x₁') (u₂ := x₂')
      (fun ω ↦ funext fun k ↦ by simp [hx ω, x₁', x₂'])
      (fun k ↦ (hx₁'_mem4 k).mono_exponent (by norm_num))
      (fun k ↦ integral_sub_integral_eq_zero ((hx₁_2 k).integrable one_le_two))
      hind1 (fun k ↦ ?_) hmem2
    rw [show (fun ω ↦ W.mulVec (X ω i) k) =
        fun ω ↦ ∑ l : Fin d, W k l * (X₁ ω i l + X₂ ω i l) from
      funext fun ω ↦ by simp [Matrix.mulVec, dotProduct, hX ω]]
    exact memLp_finsetSum Finset.univ fun l _ ↦ ((hX₁_2 l).add (hX₂_2 l)).const_mul _
  have h2 : ∫ ω, (x₁' ω ⬝ᵥ W.mulVec (X₁i' ω)) ^ 2 ∂P ≤
      ∫ ω, (x₁' ω ⬝ᵥ W.mulVec (X ω i)) ^ 2 ∂P := by
    have hflip (u v : Fin d → ℝ) : u ⬝ᵥ W.mulVec v = v ⬝ᵥ Wᵀ.mulVec u := by
      rw [dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose]
    simp_rw [hflip (x₁' _)]
    let Q' := (Fin d → ℝ) × (Fin d → ℝ) × Matrix (Fin n) (Fin d) ℝ
    let g₁ : Matrix (Fin n) (Fin d) ℝ → (Fin d → ℝ) := fun M k ↦ M i k - μX k
    let g₂ : Q' → Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ) :=
      fun q ↦ (Wᵀ, fun k ↦ q.2.2 i k + μX k, fun k ↦ q.1 k - μx k)
    have hg₁ : Measurable g₁ :=
      Measurable.of_eval fun k ↦
        ((measurable_matrix_entry (measurable_id : Measurable fun M : Matrix (Fin n) (Fin d) ℝ ↦ M)
          i k).sub measurable_const)
    have hg₂ : Measurable g₂ := by
      have hm2 := measurable_matrix_entry
        (measurable_snd.comp measurable_snd : Measurable fun q : Q' ↦ q.2.2)
      refine measurable_const.prodMk ((Measurable.of_eval fun k ↦ (hm2 i k).add
        measurable_const).prodMk (Measurable.of_eval fun k ↦
          ((measurable_pi_apply k).comp measurable_fst).sub measurable_const))
    have hmem2 : MemLp (fun ω ↦ X₂i' ω ⬝ᵥ Wᵀ.mulVec (x₁' ω)) 2 P := by
      rw [show (fun ω ↦ X₂i' ω ⬝ᵥ Wᵀ.mulVec (x₁' ω)) =
          fun ω ↦ (X₂i' ω + 0) ⬝ᵥ Wᵀ.mulVec (x₁' ω + 0) from
        funext fun ω ↦ by simp only [add_zero]]
      exact memLp_two_dot_mulVec_add hX₂'_mem4 (fun _ ↦ MemLp.zero)
        hx₁'_mem4 (fun _ ↦ MemLp.zero) Wᵀ
    refine integral_quad_split_left (u₁ := X₁i') (u₂ := X₂i')
      (fun ω ↦ funext fun k ↦ by simp [hX ω, X₁i', X₂i'])
      (fun k ↦ (hX₁'_mem4 k).mono_exponent (by norm_num))
      (fun k ↦ integral_sub_integral_eq_zero ((hX₁_2 k).integrable one_le_two))
      (hX₁_swap.comp hg₁ hg₂) (fun k ↦ ?_) hmem2
    rw [show (fun ω ↦ Wᵀ.mulVec (x₁' ω) k) = fun ω ↦ ∑ l : Fin d, W l k * x₁' ω l from
      funext fun ω ↦ by simp [Matrix.mulVec, dotProduct]]
    exact memLp_finsetSum Finset.univ fun l _ ↦
      ((hx₁'_mem4 l).mono_exponent (by norm_num)).const_mul _
  simpa only [x₁', X₁i', μx, μX] using h2.trans h1

/-- Suppose `0 < n`, label noise `ξ` is zero-mean, uncorrelated with variance `σ² > 0`,
square-integrable, and independent of `(x₁, x₂, X₁, X₂, β)`, and query noise `ξ_query` and
the baseline signal terms `x ⬝ᵥ β` and `x ⬝ᵥ (W * Xᵀ * X) *ᵥ β` are square-integrable. If
`x = x₁ + x₂` and `X = X₁ + X₂` where `x₁, X₁, (x₂, X₂)` are mutually independent,
fourth-moment integrable, and `x₁, X₁` have positive-definite covariances, then `pgdRisk` is
strongly convex on `Set.univ`. -/
theorem pgdRisk_strongConvexOn_of_noise_decomp {P : Measure Ω} [IsProbabilityMeasure P]
    {X X₁ X₂ : Ω → Matrix (Fin n) (Fin d) ℝ} {x x₁ x₂ β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ} {σ : ℝ}
    (hn : 0 < n)
    (hσ : 0 < σ)
    (hξ_mem : ∀ i : Fin n, MemLp (fun ω ↦ ξ ω i) 2 P)
    (hξ_zero : ∀ i : Fin n, ∫ ω, ξ ω i ∂P = 0)
    (hξ_cov : ∀ i j : Fin n, ∫ ω, ξ ω i * ξ ω j ∂P = if i = j then σ ^ 2 else 0)
    (hξ_dec : IndepFun ξ (fun ω ↦ (x₁ ω, x₂ ω, X₁ ω, X₂ ω, β ω)) P)
    (hξq_mem : MemLp ξ_query 2 P)
    (hsig_base_mem : MemLp (fun ω ↦ x ω ⬝ᵥ β ω) 2 P)
    (hL1_mem : ∀ W : Matrix (Fin d) (Fin d) ℝ,
      MemLp (fun ω ↦ x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)) 2 P)
    (hx : ∀ ω, x ω = x₁ ω + x₂ ω)
    (hX : ∀ ω, X ω = X₁ ω + X₂ ω)
    (hx₁_ind : IndepFun x₁ (fun ω ↦ (X₁ ω, x₂ ω, X₂ ω)) P)
    (hX₁_ind : IndepFun X₁ (fun ω ↦ (x₂ ω, X₂ ω)) P)
    (hx₁_mem : ∀ k : Fin d, MemLp (fun ω ↦ x₁ ω k) 4 P)
    (hx₂_mem : ∀ k : Fin d, MemLp (fun ω ↦ x₂ ω k) 4 P)
    (hX₁_mem : ∀ (i : Fin n) (k : Fin d), MemLp (fun ω ↦ X₁ ω i k) 4 P)
    (hX₂_mem : ∀ (i : Fin n) (k : Fin d), MemLp (fun ω ↦ X₂ ω i k) 4 P)
    (hcov_x₁ : (TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 (x₁ ω))).PosDef)
    (hcov_X₁ : (TauCeti.covMatrix
      (P.map fun ω ↦ WithLp.toLp 2 (fun p : Fin n × Fin d ↦ X₁ ω p.1 p.2))).PosDef) :
    ∃ m > 0, StrongConvexOn (Set.univ : Set (Matrix (Fin d) (Fin d) ℝ)) m
      (pgdRisk P X x β ξ ξ_query) := by
  by_cases hd : 0 < d
  · have hx₁_2 : ∀ k, MemLp (fun ω ↦ x₁ ω k) 2 P := fun k ↦ (hx₁_mem k).mono_exponent (by norm_num)
    have hX₁_2 : ∀ i k, MemLp (fun ω ↦ X₁ ω i k) 2 P :=
      fun i k ↦ (hX₁_mem i k).mono_exponent (by norm_num)
    have hGram_pd := posDef_rowCenteredGramMatrix_of_stacked hn hX₁_2 hcov_X₁
    let Sx₁ := TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 (x₁ ω))
    let SX₁ := rowCenteredGramMatrix P X₁
    let lx₁ := hcov_x₁.isHermitian.eigenvaluesInc ⟨0, by simp [hd]⟩
    let lX₁ := hGram_pd.isHermitian.eigenvaluesInc ⟨0, by simp [hd]⟩
    let m : ℝ := 2 * σ ^ 2 * lx₁ * lX₁
    have hm_pos : 0 < m := by
      have h1 := posDef_eigenvaluesInc_zero_pos hd hcov_x₁
      have h2 := posDef_eigenvaluesInc_zero_pos hd hGram_pd
      dsimp [m]; positivity
    let Q := (Fin d → ℝ) × (Fin d → ℝ) × Matrix (Fin n) (Fin d) ℝ ×
      Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ)
    let fdec : Q → Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ) :=
      fun q ↦ (q.2.2.1 + q.2.2.2.1, q.1 + q.2.1, q.2.2.2.2)
    have hfdec : Measurable fdec := by
      have hX1 := measurable_matrix_entry
        (measurable_fst.comp (measurable_snd.comp measurable_snd) : Measurable fun q : Q ↦ q.2.2.1)
      have hX2 := measurable_matrix_entry
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)) :
          Measurable fun q : Q ↦ q.2.2.2.1)
      have hX_sum : Measurable fun q : Q ↦ q.2.2.1 + q.2.2.2.1 :=
        Measurable.of_eval fun i ↦ Measurable.of_eval fun k ↦ (hX1 i k).add (hX2 i k)
      have hx_sum : Measurable fun q : Q ↦ q.1 + q.2.1 :=
        Measurable.of_eval fun k ↦
          ((measurable_pi_apply k).comp measurable_fst).add
            ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))
      have hβ_proj : Measurable fun q : Q ↦ q.2.2.2.2 :=
        measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
      exact hX_sum.prodMk (hx_sum.prodMk hβ_proj)
    have hξ_ind_triple : IndepFun ξ (fun ω ↦ (X ω, x ω, β ω)) P := by
      have heq : (fun ω ↦ (X ω, x ω, β ω)) =
          fdec ∘ fun ω ↦ (x₁ ω, x₂ ω, X₁ ω, X₂ ω, β ω) :=
        funext fun ω ↦ Prod.ext (hX ω) (Prod.ext (hx ω) rfl)
      rw [heq]; exact hξ_dec.comp measurable_id hfdec
    have h_row_mem (W : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) :
        MemLp (fun ω ↦ x ω ⬝ᵥ W.mulVec (X ω i)) 2 P := by
      rw [show (fun ω ↦ x ω ⬝ᵥ W.mulVec (X ω i)) =
          fun ω ↦ (x₁ ω + x₂ ω) ⬝ᵥ W.mulVec (X₁ ω i + X₂ ω i) from
        funext fun ω ↦ by simp only [hx ω, hX ω]; rfl]
      exact memLp_two_dot_mulVec_add hx₁_mem hx₂_mem (hX₁_mem i) (hX₂_mem i) W
    have h_L2_mem (W : Matrix (Fin d) (Fin d) ℝ) :
        MemLp (fun ω ↦ x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)) 2 P := by
      rw [show (fun ω ↦ x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)) =
          fun ω ↦ ∑ i : Fin n, ξ ω i * (x ω ⬝ᵥ W.mulVec (X ω i)) from
        funext fun ω ↦ dot_mul_transpose_mulVec_eq_sum ..]
      refine memLp_finsetSum Finset.univ fun i _ ↦ ?_
      exact memLp_two_mul_of_indepFun (hξ_mem i) (h_row_mem W i)
        (hξ_ind_triple.comp (measurable_pi_apply i) (measurable_row_dot_mulVec W i))
    refine ⟨m, hm_pos, strongConvexOn_pgdRisk_of_quad_ge hsig_base_mem hξq_mem hξ_mem hξ_zero
      hξ_ind_triple hL1_mem (fun W i ↦ ⟨_, measurable_row_dot_mulVec W i, rfl⟩)
      h_row_mem h_L2_mem (fun W ↦ ⟨_, measurable_quad_gram_mulVec W, rfl⟩) fun W ↦ ?_⟩
    have hnoise_eq :
        ∫ ω, (x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)) ^ 2 ∂P =
          σ ^ 2 * ∑ i : Fin n, ∫ ω, (x ω ⬝ᵥ W.mulVec (X ω i)) ^ 2 ∂P :=
      integral_noise_quad_eq W hξ_cov hξ_ind_triple hξ_mem (h_row_mem W)
        (fun i ↦ ⟨_, measurable_row_dot_mulVec W i, rfl⟩)
    have hx₁_X₁ : IndepFun x₁ X₁ P := hx₁_ind.comp measurable_id measurable_fst
    have hsum_trace :
        ∑ i : Fin n, ∫ ω, ((fun k ↦ x₁ ω k - ∫ ω', x₁ ω' k ∂P) ⬝ᵥ
            W.mulVec (fun k ↦ X₁ ω i k - ∫ ω', X₁ ω' i k ∂P)) ^ 2 ∂P =
          (Sx₁ * W * SX₁ * Wᵀ).trace := by
      have hrow_tr (i : Fin n) :
          ∫ ω, ((fun k ↦ x₁ ω k - ∫ ω', x₁ ω' k ∂P) ⬝ᵥ
              W.mulVec (fun k ↦ X₁ ω i k - ∫ ω', X₁ ω' i k ∂P)) ^ 2 ∂P =
            (Sx₁ * W * TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 (X₁ ω i)) * Wᵀ).trace := by
        dsimp only [Sx₁]
        exact integral_dot_mulVec_sq_indep hx₁_2 (fun k ↦ hX₁_2 i k) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
          (hx₁_X₁.comp measurable_id (measurable_pi_apply i)) W
      simp_rw [hrow_tr]
      have hsum_mat :
          ∑ i : Fin n, Sx₁ * W * TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 (X₁ ω i)) * Wᵀ =
            Sx₁ * W * SX₁ * Wᵀ := by
        simp_rw [Matrix.mul_assoc, ← Matrix.mul_sum, ← Matrix.sum_mul]; rfl
      rw [← hsum_mat, Matrix.trace_sum]
    have hrow_le (i : Fin n) :=
      integral_sq_row_decomp_noise_ge hx hX hx₁_ind hX₁_ind hx₁_mem hx₂_mem hX₁_mem hX₂_mem W i
    have hlow_tr := trace_mul_mul_transpose_ge hd hcov_x₁ hGram_pd W
    calc (m / 2) * ‖W‖ ^ 2 = σ ^ 2 * (lx₁ * lX₁ * ‖W‖ ^ 2) := by dsimp [m]; ring
      _ ≤ σ ^ 2 * ∑ i : Fin n, ∫ ω, (x ω ⬝ᵥ W.mulVec (X ω i)) ^ 2 ∂P :=
          mul_le_mul_of_nonneg_left
            ((hsum_trace ▸ hlow_tr).trans (Finset.sum_le_sum fun i _ ↦ hrow_le i)) (sq_nonneg σ)
      _ = ∫ ω, (x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)) ^ 2 ∂P := hnoise_eq.symm
      _ ≤ pgdQuadObj P X x β ξ W := by
          rw [pgdQuadObj_def]; exact le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _)
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hd0; exact ⟨1, zero_lt_one, strongConvexOn_pgdRisk_fin_zero⟩

/-! ### 2. Lemma 2, Claim 2 (Signal decomposition) -/

private lemma posDef_expected_gram {P : Measure Ω} [IsProbabilityMeasure P]
    (hn : 0 < n) {X X₁ X₂ : Ω → Matrix (Fin n) (Fin d) ℝ}
    {x₂ β₂ : Ω → Fin d → ℝ}
    (hX : ∀ ω, X ω = X₁ ω + X₂ ω)
    (hX₁_ind : IndepFun X₁ (fun ω ↦ (x₂ ω, β₂ ω, X₂ ω)) P)
    (hX₁_mem : ∀ (i : Fin n) (k : Fin d), MemLp (fun ω ↦ X₁ ω i k) 4 P)
    (hX₂_mem : ∀ (i : Fin n) (k : Fin d), MemLp (fun ω ↦ X₂ ω i k) 4 P)
    (hcov_X₁ : (TauCeti.covMatrix
      (P.map fun ω ↦ WithLp.toLp 2 (fun p : Fin n × Fin d ↦ X₁ ω p.1 p.2))).PosDef) :
    (Matrix.of fun a b : Fin d ↦ ∫ ω, ((X ω)ᵀ * X ω) a b ∂P).PosDef := by
  let SX : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a b ↦ ∫ ω, ((X ω)ᵀ * X ω) a b ∂P
  have hX₁_2 : ∀ i k, MemLp (fun ω ↦ X₁ ω i k) 2 P :=
    fun i k ↦ (hX₁_mem i k).mono_exponent (by norm_num)
  have hX₂_2 : ∀ i k, MemLp (fun ω ↦ X₂ ω i k) 2 P :=
    fun i k ↦ (hX₂_mem i k).mono_exponent (by norm_num)
  have hXtX_2 (a b : Fin d) : MemLp (fun ω ↦ ((X ω)ᵀ * X ω) a b) 2 P := by
    rw [show (fun ω ↦ ((X ω)ᵀ * X ω) a b) =
        fun ω ↦ ∑ i : Fin n, (X₁ ω i a + X₂ ω i a) * (X₁ ω i b + X₂ ω i b) from
      funext fun ω ↦ by simp [Matrix.mul_apply, Matrix.transpose_apply, hX ω]]
    exact memLp_finsetSum Finset.univ fun i _ ↦
      ((hX₁_mem i a).add (hX₂_mem i a)).fun_mul ((hX₁_mem i b).add (hX₂_mem i b)) (r := 2)
        (hpqr := holderTriple_four_four_two)
  have hSX_symm : SX.IsSymm := by
    ext a b; simp only [Matrix.transpose_apply, SX, Matrix.of_apply]; congr 1 with ω
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hGram_pd := posDef_rowCenteredGramMatrix_of_stacked hn hX₁_2 hcov_X₁
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hSX_symm fun v hv ↦ ?_
  let μX : Fin n → Fin d → ℝ := fun i k ↦ ∫ ω', X₁ ω' i k ∂P
  let X₁' : Ω → Matrix (Fin n) (Fin d) ℝ := fun ω ↦ Matrix.of fun i k ↦ X₁ ω i k - μX i k
  let X₂' : Ω → Matrix (Fin n) (Fin d) ℝ := fun ω ↦ Matrix.of fun i k ↦ X₂ ω i k + μX i k
  have hrow_le (i : Fin n) :
      v ⬝ᵥ (TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 (X₁ ω i))).mulVec v ≤
        ∫ ω, (X ω i ⬝ᵥ v) ^ 2 ∂P := by
    have hv_cov :
        v ⬝ᵥ (TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 (X₁ ω i))).mulVec v =
          ∫ ω, (X₁' ω i ⬝ᵥ v) ^ 2 ∂P := by
      have hexp1 : (fun ω ↦ (X₁' ω i ⬝ᵥ v) ^ 2) =
          fun ω ↦ ∑ a : Fin d, ∑ b : Fin d, (v a * v b) * (X₁' ω i a * X₁' ω i b) := by
        ext ω; rw [dotProduct, sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hX₁'2 (k : Fin d) : MemLp (fun ω ↦ X₁' ω i k) 2 P := (hX₁_2 i k).sub (memLp_const _)
      have hint_ab (a b : Fin d) :
          Integrable (fun ω ↦ (v a * v b) * (X₁' ω i a * X₁' ω i b)) P :=
        ((hX₁'2 a).integrable_mul (hX₁'2 b)).const_mul (v a * v b)
      rw [hexp1, integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint_ab a b]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_finsetSum _ fun b _ ↦ hint_ab a b]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hc :
          ∫ ω, X₁' ω i a * X₁' ω i b ∂P =
            TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 (X₁ ω i)) a b :=
        integral_centered_mul_eq_covMatrix (hX₁_2 i) (u' := fun ω k ↦ X₁' ω i k)
          (fun ω k ↦ by simp [X₁', μX]) a b
      rw [integral_const_mul, hc]
      ring
    rw [hv_cov]
    let Q := (Fin d → ℝ) × (Fin d → ℝ) × Matrix (Fin n) (Fin d) ℝ
    let f₁ : Matrix (Fin n) (Fin d) ℝ → (Fin d → ℝ) := fun M k ↦ M i k - μX i k
    let f₂ : Q → Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ) :=
      fun q ↦ (1, fun k ↦ q.2.2 i k + μX i k, v)
    have hf₁ : Measurable f₁ := Measurable.of_eval fun k ↦
      (measurable_matrix_entry (measurable_id : Measurable fun M : Matrix (Fin n) (Fin d) ℝ ↦ M)
        i k).sub measurable_const
    have hf₂ : Measurable f₂ := by
      have hm2 := measurable_matrix_entry
        (measurable_snd.comp measurable_snd : Measurable fun q : Q ↦ q.2.2)
      exact measurable_const.prodMk ((Measurable.of_eval fun k ↦ (hm2 i k).add
        measurable_const).prodMk measurable_const)
    have hind_i : IndepFun (fun ω ↦ X₁' ω i)
        (fun ω ↦ ((1 : Matrix (Fin d) (Fin d) ℝ), X₂' ω i, v)) P :=
      hX₁_ind.comp hf₁ hf₂
    have hmem2 : MemLp (fun ω ↦ X₂' ω i ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec v) 2 P := by
      simp only [Matrix.one_mulVec]
      rw [show (fun ω ↦ X₂' ω i ⬝ᵥ v) = fun ω ↦ ∑ k : Fin d, v k * (X₂ ω i k + μX i k) from
        funext fun ω ↦ by simp [dotProduct, X₂', mul_comm]]
      exact memLp_finsetSum Finset.univ fun k _ ↦
        ((hX₂_2 i k).add (memLp_const _)).const_mul _
    simpa only [Matrix.one_mulVec] using
      integral_quad_split_left (u₁ := fun ω ↦ X₁' ω i) (u₂ := fun ω ↦ X₂' ω i)
        (fun ω ↦ funext fun k ↦ by simp [hX ω, X₁', X₂'])
        (fun k ↦ (hX₁_2 i k).sub (memLp_const _))
        (fun k ↦ integral_sub_integral_eq_zero ((hX₁_2 i k).integrable one_le_two))
        hind_i (fun k ↦ by simpa using memLp_const (v k)) hmem2
  have hSX_dot : v ⬝ᵥ SX.mulVec v = ∑ i : Fin n, ∫ ω, (X ω i ⬝ᵥ v) ^ 2 ∂P := by
    have hexp : v ⬝ᵥ SX.mulVec v =
        ∑ a : Fin d, ∑ b : Fin d, ∫ ω, (v a * v b) * ((X ω)ᵀ * X ω) a b ∂P := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, SX, Matrix.of_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [integral_const_mul]; ring
    have heq_int :
        (fun ω ↦ ∑ a : Fin d, ∑ b : Fin d, (v a * v b) * ((X ω)ᵀ * X ω) a b) =
          fun ω ↦ ∑ i : Fin n, (X ω i ⬝ᵥ v) ^ 2 := by
      ext ω
      have hL : ∑ a : Fin d, ∑ b : Fin d, (v a * v b) * ((X ω)ᵀ * X ω) a b =
          ∑ i : Fin n, ∑ a : Fin d, ∑ b : Fin d, (v a * v b) * (X ω i a * X ω i b) := by
        simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
        have h1 (a : Fin d) : (∑ b : Fin d, ∑ i : Fin n, v a * v b * (X ω i a * X ω i b)) =
            ∑ i : Fin n, ∑ b : Fin d, v a * v b * (X ω i a * X ω i b) := Finset.sum_comm
        simp_rw [h1]; exact Finset.sum_comm
      rw [hL]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [dotProduct, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hint_vb (a b : Fin d) : Integrable (fun ω ↦ (v a * v b) * ((X ω)ᵀ * X ω) a b) P :=
      ((hXtX_2 a b).integrable one_le_two).const_mul (v a * v b)
    have hstep_b (a : Fin d) :
        ∑ b : Fin d, ∫ ω, (v a * v b) * ((X ω)ᵀ * X ω) a b ∂P =
          ∫ ω, ∑ b : Fin d, (v a * v b) * ((X ω)ᵀ * X ω) a b ∂P :=
      (integral_finsetSum _ fun b _ ↦ hint_vb a b).symm
    rw [hexp]
    simp_rw [hstep_b]
    rw [← integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint_vb a b,
      heq_int, integral_finsetSum _ fun i _ ↦ ?_]
    have hpt (ω : Ω) : X ω i ⬝ᵥ v = ∑ k : Fin d, v k * (X₁ ω i k + X₂ ω i k) := by
      simp [dotProduct, hX ω, mul_comm]
    simp_rw [hpt]
    exact (memLp_finsetSum Finset.univ fun k _ ↦
      ((hX₁_2 i k).add (hX₂_2 i k)).const_mul _).integrable_sq
  have hle_gram : v ⬝ᵥ (rowCenteredGramMatrix P X₁).mulVec v ≤ v ⬝ᵥ SX.mulVec v := by
    rw [rowCenteredGramMatrix_def, Matrix.sum_mulVec, dotProduct_sum, hSX_dot]
    exact Finset.sum_le_sum fun i _ ↦ hrow_le i
  exact (hGram_pd.dotProduct_mulVec_pos hv).trans_le hle_gram

private lemma measurable_gram_add (W : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (fun q : (Fin d → ℝ) × Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ) ×
        Matrix (Fin n) (Fin d) ℝ ↦
      Matrix.of fun k p : Fin d ↦ ∑ l : Fin d, ∑ i : Fin n,
        W k l * (q.2.1 i l + q.2.2.2.2 i l) * (q.2.1 i p + q.2.2.2.2 i p)) := by
  let Q := (Fin d → ℝ) × Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ) ×
    Matrix (Fin n) (Fin d) ℝ
  have hX1 := measurable_matrix_entry
    (measurable_fst.comp measurable_snd : Measurable fun q : Q ↦ q.2.1)
  have hX2 := measurable_matrix_entry
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)) :
      Measurable fun q : Q ↦ q.2.2.2.2)
  refine Measurable.of_eval fun k ↦ Measurable.of_eval fun p ↦ ?_
  change Measurable fun q : Q ↦
    ∑ l : Fin d, ∑ i : Fin n, W k l * (q.2.1 i l + q.2.2.2.2 i l) * (q.2.1 i p + q.2.2.2.2 i p)
  exact Finset.measurable_sum Finset.univ fun l _ ↦ Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_const.mul ((hX1 i l).add (hX2 i l))).mul ((hX1 i p).add (hX2 i p))

private lemma integral_sq_signal_decomp_step1 {P : Measure Ω} [IsProbabilityMeasure P]
    {X X₁ X₂ : Ω → Matrix (Fin n) (Fin d) ℝ} {x x₁ x₂ β β₁ β₂ : Ω → Fin d → ℝ}
    (hx : ∀ ω, x ω = x₁ ω + x₂ ω) (hβ : ∀ ω, β ω = β₁ ω + β₂ ω)
    (hX : ∀ ω, X ω = X₁ ω + X₂ ω)
    (hx₁_ind : IndepFun x₁ (fun ω ↦ (β₁ ω, X₁ ω, x₂ ω, β₂ ω, X₂ ω)) P)
    (hx₁_mem : ∀ k : Fin d, MemLp (fun ω ↦ x₁ ω k) 8 P)
    (hx₂_mem : ∀ k : Fin d, MemLp (fun ω ↦ x₂ ω k) 8 P)
    (hβ_mem8 : ∀ k : Fin d, MemLp (fun ω ↦ β ω k) 8 P)
    (hX_mem8 : ∀ (i : Fin n) (k : Fin d), MemLp (fun ω ↦ X ω i k) 8 P)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    ∫ ω, ((fun k ↦ x₁ ω k - ∫ ω', x₁ ω' k ∂P) ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)) ^ 2 ∂P ≤
      ∫ ω, (x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)) ^ 2 ∂P := by
  let μx : Fin d → ℝ := fun k ↦ ∫ ω', x₁ ω' k ∂P
  let x₁' : Ω → Fin d → ℝ := fun ω k ↦ x₁ ω k - μx k
  let x₂' : Ω → Fin d → ℝ := fun ω k ↦ x₂ ω k + μx k
  have hx₁_2 : ∀ k, MemLp (fun ω ↦ x₁ ω k) 2 P := fun k ↦ (hx₁_mem k).mono_exponent (by norm_num)
  let Q₁ := (Fin d → ℝ) × Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ) ×
    Matrix (Fin n) (Fin d) ℝ
  have hm_gram := measurable_gram_add (n := n) W
  have heq_gram (ω : Ω) : (Matrix.of fun k p : Fin d ↦ ∑ l : Fin d, ∑ i : Fin n,
      W k l * (X₁ ω i l + X₂ ω i l) * (X₁ ω i p + X₂ ω i p)) = W * (X ω)ᵀ * X ω := by
    ext k p; simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, hX ω,
      Matrix.add_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  let f₁ : (Fin d → ℝ) → (Fin d → ℝ) := fun z k ↦ z k - μx k
  let f₂ : Q₁ → Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ) :=
    fun q ↦ (Matrix.of fun k p ↦ ∑ l : Fin d, ∑ i : Fin n,
      W k l * (q.2.1 i l + q.2.2.2.2 i l) * (q.2.1 i p + q.2.2.2.2 i p),
      fun k ↦ q.2.2.1 k + μx k, fun p ↦ q.1 p + q.2.2.2.1 p)
  have hf₁ : Measurable f₁ :=
    Measurable.of_eval fun k ↦ (measurable_pi_apply k).sub measurable_const
  have hf₂ : Measurable f₂ := hm_gram.prodMk
    ((Measurable.of_eval fun k ↦ ((measurable_pi_apply k).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))).add measurable_const).prodMk
    (Measurable.of_eval fun p ↦ ((measurable_pi_apply p).comp measurable_fst).add
      ((measurable_pi_apply p).comp (measurable_fst.comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd))))))
  have h_ind_pack : IndepFun x₁' (fun ω ↦ (W * (X ω)ᵀ * X ω, x₂' ω, β ω)) P := by
    have heq2 : (fun ω ↦ (W * (X ω)ᵀ * X ω, x₂' ω, β ω)) =
        f₂ ∘ fun ω ↦ (β₁ ω, X₁ ω, x₂ ω, β₂ ω, X₂ ω) :=
      funext fun ω ↦ Prod.ext (heq_gram ω).symm
        (Prod.ext rfl (funext fun p ↦ by simp [f₂, hβ ω]))
    rw [show x₁' = f₁ ∘ x₁ from rfl, heq2]; exact hx₁_ind.comp hf₁ hf₂
  refine integral_quad_split_left (u₁ := x₁') (u₂ := x₂')
    (fun ω ↦ funext fun k ↦ by simp [hx ω, x₁', x₂'])
    (fun k ↦ ((hx₁_mem k).sub (memLp_const _)).mono_exponent (by norm_num))
    (fun k ↦ integral_sub_integral_eq_zero ((hx₁_2 k).integrable one_le_two))
    h_ind_pack (fun k ↦ ?_)
    (memLp_two_quad_gram_mul hX_mem8 (fun k ↦ (hx₂_mem k).add (memLp_const _)) hβ_mem8 W)
  have heq : (fun ω ↦ (W * (X ω)ᵀ * X ω).mulVec (β ω) k) =
      fun ω ↦ ∑ l : Fin d, ∑ i : Fin n, ∑ p : Fin d, W k l * (X ω i l * X ω i p * β ω p) := by
    ext ω
    simp only [Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
    have h1 : (∑ p : Fin d, (∑ i : Fin n, (∑ l : Fin d, W k l * X ω i l) * X ω i p) *
        β ω p) = ∑ p : Fin d, ∑ i : Fin n, ∑ l : Fin d,
          W k l * (X ω i l * X ω i p * β ω p) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    have h2 : (∑ p : Fin d, ∑ i : Fin n, ∑ l : Fin d,
        W k l * (X ω i l * X ω i p * β ω p)) =
        ∑ p : Fin d, ∑ l : Fin d, ∑ i : Fin n,
          W k l * (X ω i l * X ω i p * β ω p) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [h1, h2, Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
  rw [heq]
  exact memLp_finsetSum Finset.univ fun l _ ↦ memLp_finsetSum Finset.univ fun i _ ↦
    memLp_finsetSum Finset.univ fun p _ ↦
      (memLp_two_three_mul (hX_mem8 i l) (hX_mem8 i p) (hβ_mem8 p)).const_mul _

private lemma integral_sq_signal_decomp_step2 {P : Measure Ω} [IsProbabilityMeasure P]
    {X X₁ X₂ : Ω → Matrix (Fin n) (Fin d) ℝ} {x₁ x₂ β β₁ β₂ : Ω → Fin d → ℝ}
    (hβ : ∀ ω, β ω = β₁ ω + β₂ ω) (hX : ∀ ω, X ω = X₁ ω + X₂ ω)
    (hβ₁_swap : IndepFun β₁ (fun ω ↦ (x₁ ω, X₁ ω, x₂ ω, β₂ ω, X₂ ω)) P)
    (hx₁_mem : ∀ k : Fin d, MemLp (fun ω ↦ x₁ ω k) 8 P)
    (hβ₁_mem : ∀ k : Fin d, MemLp (fun ω ↦ β₁ ω k) 8 P)
    (hβ₂_mem : ∀ k : Fin d, MemLp (fun ω ↦ β₂ ω k) 8 P)
    (hX_mem8 : ∀ (i : Fin n) (k : Fin d), MemLp (fun ω ↦ X ω i k) 8 P)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    ∫ ω, ((fun k ↦ x₁ ω k - ∫ ω', x₁ ω' k ∂P) ⬝ᵥ
        (W * (X ω)ᵀ * X ω).mulVec (fun k ↦ β₁ ω k - ∫ ω', β₁ ω' k ∂P)) ^ 2 ∂P ≤
      ∫ ω, ((fun k ↦ x₁ ω k - ∫ ω', x₁ ω' k ∂P) ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)) ^ 2 ∂P := by
  let μx : Fin d → ℝ := fun k ↦ ∫ ω', x₁ ω' k ∂P
  let μβ : Fin d → ℝ := fun k ↦ ∫ ω', β₁ ω' k ∂P
  let x₁' : Ω → Fin d → ℝ := fun ω k ↦ x₁ ω k - μx k
  let β₁' : Ω → Fin d → ℝ := fun ω k ↦ β₁ ω k - μβ k
  let β₂' : Ω → Fin d → ℝ := fun ω k ↦ β₂ ω k + μβ k
  have hx₁'_mem8 (k : Fin d) : MemLp (fun ω ↦ x₁' ω k) 8 P := (hx₁_mem k).sub (memLp_const _)
  have hβ₁_2 : ∀ k, MemLp (fun ω ↦ β₁ ω k) 2 P := fun k ↦ (hβ₁_mem k).mono_exponent (by norm_num)
  have hflip (ω : Ω) (v : Fin d → ℝ) :
      x₁' ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec v = v ⬝ᵥ (W * (X ω)ᵀ * X ω)ᵀ.mulVec (x₁' ω) := by
    rw [dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose]
  change ∫ ω, (x₁' ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β₁' ω)) ^ 2 ∂P ≤
    ∫ ω, (x₁' ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)) ^ 2 ∂P
  simp_rw [hflip]
  let Q₁ := (Fin d → ℝ) × Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ) ×
    Matrix (Fin n) (Fin d) ℝ
  have hm_gram := measurable_gram_add (n := n) W
  have heq_gram (ω : Ω) : (Matrix.of fun k p : Fin d ↦ ∑ l : Fin d, ∑ i : Fin n,
      W k l * (X₁ ω i l + X₂ ω i l) * (X₁ ω i p + X₂ ω i p)) = W * (X ω)ᵀ * X ω := by
    ext k p; simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, hX ω,
      Matrix.add_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hm_gramT : Measurable (fun q : Q₁ ↦
      (Matrix.of fun k p : Fin d ↦ ∑ l : Fin d, ∑ i : Fin n,
        W k l * (q.2.1 i l + q.2.2.2.2 i l) * (q.2.1 i p + q.2.2.2.2 i p))ᵀ) := by
    refine Measurable.of_eval fun p ↦ Measurable.of_eval fun k ↦ ?_
    change Measurable fun q : Q₁ ↦
      (Matrix.of fun k' p' : Fin d ↦ ∑ l : Fin d, ∑ i : Fin n,
        W k' l * (q.2.1 i l + q.2.2.2.2 i l) * (q.2.1 i p' + q.2.2.2.2 i p')) k p
    exact measurable_matrix_entry hm_gram k p
  let g₁ : (Fin d → ℝ) → (Fin d → ℝ) := fun z k ↦ z k - μβ k
  let g₂ : Q₁ → Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ) := fun q ↦
    ((Matrix.of fun k p ↦ ∑ l : Fin d, ∑ i : Fin n,
        W k l * (q.2.1 i l + q.2.2.2.2 i l) * (q.2.1 i p + q.2.2.2.2 i p))ᵀ,
      fun p ↦ q.2.2.2.1 p + μβ p, fun k ↦ q.1 k - μx k)
  have hg₁ : Measurable g₁ :=
    Measurable.of_eval fun k ↦ (measurable_pi_apply k).sub measurable_const
  have hg₂ : Measurable g₂ := hm_gramT.prodMk
    ((Measurable.of_eval fun p ↦ ((measurable_pi_apply p).comp (measurable_fst.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))).add measurable_const).prodMk
    (Measurable.of_eval fun k ↦ ((measurable_pi_apply k).comp measurable_fst).sub
      measurable_const))
  have h_ind_pack : IndepFun β₁' (fun ω ↦ ((W * (X ω)ᵀ * X ω)ᵀ, β₂' ω, x₁' ω)) P := by
    have heq2 : (fun ω ↦ ((W * (X ω)ᵀ * X ω)ᵀ, β₂' ω, x₁' ω)) =
        g₂ ∘ fun ω ↦ (x₁ ω, X₁ ω, x₂ ω, β₂ ω, X₂ ω) :=
      funext fun ω ↦ Prod.ext (congrArg Matrix.transpose (heq_gram ω).symm) rfl
    rw [show β₁' = g₁ ∘ β₁ from rfl, heq2]; exact hβ₁_swap.comp hg₁ hg₂
  refine integral_quad_split_left (u₁ := β₁') (u₂ := β₂')
    (fun ω ↦ funext fun k ↦ by simp [hβ ω, β₁', β₂'])
    (fun k ↦ ((hβ₁_mem k).sub (memLp_const _)).mono_exponent (by norm_num))
    (fun k ↦ integral_sub_integral_eq_zero ((hβ₁_2 k).integrable one_le_two))
    h_ind_pack (fun p ↦ ?_) ?_
  · have heq : (fun ω ↦ (W * (X ω)ᵀ * X ω)ᵀ.mulVec (x₁' ω) p) =
        fun ω ↦ ∑ k : Fin d, ∑ l : Fin d, ∑ i : Fin n,
          W k l * (x₁' ω k * X ω i l * X ω i p) := by
      ext ω
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_mul]
      have h1 : (∑ i : Fin n, (∑ l : Fin d, W k l * X ω i l) * X ω i p * x₁' ω k) =
          ∑ i : Fin n, ∑ l : Fin d, W k l * (x₁' ω k * X ω i l * X ω i p) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [h1]; exact Finset.sum_comm
    rw [heq]
    exact memLp_finsetSum Finset.univ fun k _ ↦ memLp_finsetSum Finset.univ fun l _ ↦
      memLp_finsetSum Finset.univ fun i _ ↦
        (memLp_two_three_mul (hx₁'_mem8 k) (hX_mem8 i l) (hX_mem8 i p)).const_mul _
  · simp_rw [← hflip]
    exact memLp_two_quad_gram_mul hX_mem8 hx₁'_mem8 (fun k ↦ (hβ₂_mem k).add (memLp_const _)) W

private lemma integral_sq_signal_decomp_ge {P : Measure Ω} [IsProbabilityMeasure P]
    {X X₁ X₂ : Ω → Matrix (Fin n) (Fin d) ℝ} {x x₁ x₂ β β₁ β₂ : Ω → Fin d → ℝ}
    (hx : ∀ ω, x ω = x₁ ω + x₂ ω) (hβ : ∀ ω, β ω = β₁ ω + β₂ ω)
    (hX : ∀ ω, X ω = X₁ ω + X₂ ω)
    (hx₁_ind : IndepFun x₁ (fun ω ↦ (β₁ ω, X₁ ω, x₂ ω, β₂ ω, X₂ ω)) P)
    (hβ₁_ind : IndepFun β₁ (fun ω ↦ (X₁ ω, x₂ ω, β₂ ω, X₂ ω)) P)
    (hx₁_mem : ∀ k : Fin d, MemLp (fun ω ↦ x₁ ω k) 8 P)
    (hx₂_mem : ∀ k : Fin d, MemLp (fun ω ↦ x₂ ω k) 8 P)
    (hβ₁_mem : ∀ k : Fin d, MemLp (fun ω ↦ β₁ ω k) 8 P)
    (hβ₂_mem : ∀ k : Fin d, MemLp (fun ω ↦ β₂ ω k) 8 P)
    (hX₁_mem : ∀ (i : Fin n) (k : Fin d), MemLp (fun ω ↦ X₁ ω i k) 8 P)
    (hX₂_mem : ∀ (i : Fin n) (k : Fin d), MemLp (fun ω ↦ X₂ ω i k) 8 P)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    ∫ ω, ((fun k ↦ x₁ ω k - ∫ ω', x₁ ω' k ∂P) ⬝ᵥ
        (W * (X ω)ᵀ * X ω).mulVec (fun k ↦ β₁ ω k - ∫ ω', β₁ ω' k ∂P)) ^ 2 ∂P ≤
      ∫ ω, (x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)) ^ 2 ∂P := by
  have hX_mem8 (i : Fin n) (k : Fin d) : MemLp (fun ω ↦ X ω i k) 8 P := by
    rw [show (fun ω ↦ X ω i k) = fun ω ↦ X₁ ω i k + X₂ ω i k from funext fun ω ↦ by simp [hX ω]]
    exact (hX₁_mem i k).add (hX₂_mem i k)
  have hβ_mem8 (k : Fin d) : MemLp (fun ω ↦ β ω k) 8 P := by
    rw [show (fun ω ↦ β ω k) = fun ω ↦ β₁ ω k + β₂ ω k from funext fun ω ↦ by simp [hβ ω]]
    exact (hβ₁_mem k).add (hβ₂_mem k)
  have hβ₁_swap := indepFun_swap_left
    (aemeasurable_pi_iff.mpr fun k ↦ (hx₁_mem k).aestronglyMeasurable.aemeasurable)
    (aemeasurable_pi_iff.mpr fun k ↦ (hβ₁_mem k).aestronglyMeasurable.aemeasurable)
    ((aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun k ↦
      (hX₁_mem i k).aestronglyMeasurable.aemeasurable).prodMk
    ((aemeasurable_pi_iff.mpr fun k ↦ (hx₂_mem k).aestronglyMeasurable.aemeasurable).prodMk
    ((aemeasurable_pi_iff.mpr fun k ↦ (hβ₂_mem k).aestronglyMeasurable.aemeasurable).prodMk
    (aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun k ↦
      (hX₂_mem i k).aestronglyMeasurable.aemeasurable)))) hx₁_ind hβ₁_ind
  exact (integral_sq_signal_decomp_step2 hβ hX hβ₁_swap hx₁_mem hβ₁_mem hβ₂_mem hX_mem8 W).trans
    (integral_sq_signal_decomp_step1 hx hβ hX hx₁_ind hx₁_mem hx₂_mem hβ_mem8 hX_mem8 W)

private lemma integral_quad_gram_split_ge {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x₁' β₁' : Ω → Fin d → ℝ}
    (hx₁'_mem8 : ∀ k : Fin d, MemLp (fun ω ↦ x₁' ω k) 8 P)
    (hβ₁'_mem8 : ∀ k : Fin d, MemLp (fun ω ↦ β₁' ω k) 8 P)
    (hX_mem8 : ∀ (i : Fin n) (k : Fin d), MemLp (fun ω ↦ X ω i k) 8 P)
    (hX_ind : IndepFun X (fun ω ↦ (x₁' ω, β₁' ω)) P)
    (hx₁'_β₁' : IndepFun x₁' β₁' P)
    (SX : Matrix (Fin d) (Fin d) ℝ)
    (hSX_eq : ∀ a b : Fin d, SX a b = ∫ ω, ((X ω)ᵀ * X ω) a b ∂P)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    ∫ ω, (x₁' ω ⬝ᵥ (W * SX).mulVec (β₁' ω)) ^ 2 ∂P ≤
      ∫ ω, (x₁' ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β₁' ω)) ^ 2 ∂P := by
  have hx₁'_mem2 (k : Fin d) : MemLp (fun ω ↦ x₁' ω k) 2 P :=
    (hx₁'_mem8 k).mono_exponent (by norm_num)
  have hβ₁'_mem2 (k : Fin d) : MemLp (fun ω ↦ β₁' ω k) 2 P :=
    (hβ₁'_mem8 k).mono_exponent (by norm_num)
  have hXtX_mem2 (a b : Fin d) : MemLp (fun ω ↦ ((X ω)ᵀ * X ω) a b) 2 P := by
    rw [show (fun ω ↦ ((X ω)ᵀ * X ω) a b) = fun ω ↦ ∑ i : Fin n, X ω i a * X ω i b from
      funext fun ω ↦ by simp [Matrix.mul_apply, Matrix.transpose_apply]]
    have hmem4 : MemLp (fun ω ↦ ∑ i : Fin n, X ω i a * X ω i b) 4 P :=
      memLp_finsetSum Finset.univ fun i _ ↦
        (hX_mem8 i a).fun_mul (hX_mem8 i b) (r := 4) (hpqr := holderTriple_eight_eight_four)
    exact hmem4.mono_exponent (by norm_num)
  let h1 : Ω → ℝ := fun ω ↦ x₁' ω ⬝ᵥ (W * SX).mulVec (β₁' ω)
  let h2 : Ω → ℝ := fun ω ↦ x₁' ω ⬝ᵥ (W * ((X ω)ᵀ * X ω - SX)).mulVec (β₁' ω)
  have hh1_mem : MemLp h1 2 P := memLp_two_dot_mulVec_of_indepFun hx₁'_mem2 hβ₁'_mem2 hx₁'_β₁' _
  have hh2_mem : MemLp h2 2 P := by
    rw [show h2 = fun ω ↦ x₁' ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β₁' ω) - h1 ω from
      funext fun ω ↦ by
        simp only [h2, h1, Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mulVec, dotProduct_sub]]
    exact (memLp_two_quad_gram_mul hX_mem8 hx₁'_mem8 hβ₁'_mem8 W).sub hh1_mem
  let Z : Ω → Fin d × Fin d → ℝ := fun ω p ↦ ((X ω)ᵀ * X ω) p.1 p.2 - SX p.1 p.2
  let c_Z (p : Fin d × Fin d) (ω : Ω) : ℝ := ((Wᵀ).mulVec (x₁' ω) p.1) * β₁' ω p.2
  have hZ_ind : IndepFun Z (fun ω ↦ (x₁' ω, β₁' ω)) P := by
    let fZ : Matrix (Fin n) (Fin d) ℝ → Fin d × Fin d → ℝ :=
      fun M p ↦ (∑ i : Fin n, M i p.1 * M i p.2) - SX p.1 p.2
    have hm_entry := measurable_matrix_entry
      (measurable_id : Measurable fun M : Matrix (Fin n) (Fin d) ℝ ↦ M)
    have hfZ : Measurable fZ := Measurable.of_eval fun p : Fin d × Fin d ↦
      (Finset.measurable_sum Finset.univ fun i _ ↦
        (hm_entry i p.1).mul (hm_entry i p.2)).sub measurable_const
    rw [show Z = fZ ∘ X from funext fun ω ↦ funext fun p ↦ by
      simp [Z, fZ, Matrix.mul_apply, Matrix.transpose_apply]]
    exact hX_ind.comp hfZ measurable_id
  have hc_Z_mem (p : Fin d × Fin d) : MemLp (c_Z p) 2 P := by
    rw [show c_Z p = fun ω ↦ ∑ k : Fin d, W k p.1 * (x₁' ω k * β₁' ω p.2) from
      funext fun ω ↦ by simp only [c_Z, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact memLp_finsetSum Finset.univ fun k _ ↦
      (memLp_two_mul_of_indepFun (hx₁'_mem2 k) (hβ₁'_mem2 p.2)
        (hx₁'_β₁'.comp (measurable_pi_apply k) (measurable_pi_apply p.2))).const_mul _
  have hh2_sum (ω : Ω) : h2 ω = ∑ p : Fin d × Fin d, Z ω p * c_Z p ω := by
    have hL : h2 ω = ∑ k : Fin d, ∑ p₂ : Fin d, ∑ p₁ : Fin d,
        W k p₁ * x₁' ω k * Z ω (p₁, p₂) * β₁' ω p₂ := by
      simp only [h2, Z, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.sub_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₂ _ ↦ ?_; simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun p₁ _ ↦ by ring
    have hR : ∑ p : Fin d × Fin d, Z ω p * c_Z p ω =
        ∑ p₁ : Fin d, ∑ p₂ : Fin d, ∑ k : Fin d,
          W k p₁ * x₁' ω k * Z ω (p₁, p₂) * β₁' ω p₂ := by
      simp only [c_Z, Fintype.sum_prod_type, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hL, hR]
    have hsw :
        (∑ k : Fin d, ∑ p₂ : Fin d, ∑ p₁ : Fin d,
          W k p₁ * x₁' ω k * Z ω (p₁, p₂) * β₁' ω p₂) =
        ∑ k : Fin d, ∑ p₁ : Fin d, ∑ p₂ : Fin d,
          W k p₁ * x₁' ω k * Z ω (p₁, p₂) * β₁' ω p₂ :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hsw, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_comm
  have hcross : ∫ ω, h1 ω * h2 ω ∂P = 0 := by
    rw [show (fun ω ↦ h1 ω * h2 ω) = fun ω ↦ (∑ p : Fin d × Fin d, Z ω p * c_Z p ω) * h1 ω from
      funext fun ω ↦ by rw [hh2_sum ω, mul_comm]]
    refine integral_sum_mul_zero_mean_indep hZ_ind
      (fun p ↦ (hXtX_mem2 p.1 p.2).sub (memLp_const _))
      (fun p ↦ by
        dsimp only [Z]
        rw [hSX_eq p.1 p.2]
        exact integral_sub_integral_eq_zero ((hXtX_mem2 p.1 p.2).integrable one_le_two))
      (fun p ↦ ⟨fun q ↦ (∑ k : Fin d, W k p.1 * q.1 k) * q.2 p.2,
        (Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul
          ((measurable_pi_apply k).comp measurable_fst)).mul
          ((measurable_pi_apply p.2).comp measurable_snd),
        funext fun ω ↦ by simp [c_Z, Matrix.mulVec, dotProduct]⟩)
      hc_Z_mem
      ⟨fun q ↦ q.1 ⬝ᵥ (W * SX).mulVec q.2, by
        rw [show (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ q.1 ⬝ᵥ (W * SX).mulVec q.2) =
            fun q ↦ ∑ k : Fin d, q.1 k * ∑ p₂ : Fin d, (W * SX) k p₂ * q.2 p₂ from rfl]
        exact Finset.measurable_sum Finset.univ fun k _ ↦
          ((measurable_pi_apply k).comp measurable_fst).mul
            (Finset.measurable_sum Finset.univ fun p₂ _ ↦ measurable_const.mul
              ((measurable_pi_apply p₂).comp measurable_snd)),
        rfl⟩ hh1_mem
  rw [show (fun ω ↦ (x₁' ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β₁' ω)) ^ 2) =
      fun ω ↦ (h1 ω + h2 ω) ^ 2 from funext fun ω ↦ by
    simp only [h1, h2, Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mulVec, dotProduct_sub]; ring]
  exact integral_sq_le_integral_add_sq hh1_mem hh2_mem hcross

/-- Suppose `0 < n`, label noise `ξ` is zero-mean, square-integrable, and independent of
`(X, x, β)`, query noise `ξ_query` is square-integrable, and `x = x₁ + x₂`, `β = β₁ + β₂`,
`X = X₁ + X₂` where `x₁, β₁, X₁, (x₂, β₂, X₂)` are mutually independent, eighth-moment
integrable, and `x₁, β₁, X₁` have positive-definite covariances. Then `pgdRisk` is strongly convex
on `Set.univ`. -/
theorem pgdRisk_strongConvexOn_of_signal_decomp {P : Measure Ω} [IsProbabilityMeasure P]
    {X X₁ X₂ : Ω → Matrix (Fin n) (Fin d) ℝ} {x x₁ x₂ β β₁ β₂ : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (hn : 0 < n)
    (hξ_mem : ∀ i : Fin n, MemLp (fun ω ↦ ξ ω i) 2 P)
    (hξ_zero : ∀ i : Fin n, ∫ ω, ξ ω i ∂P = 0)
    (hξ_ind : IndepFun ξ (fun ω ↦ (X ω, x ω, β ω)) P)
    (hξq_mem : MemLp ξ_query 2 P)
    (hx : ∀ ω, x ω = x₁ ω + x₂ ω)
    (hβ : ∀ ω, β ω = β₁ ω + β₂ ω)
    (hX : ∀ ω, X ω = X₁ ω + X₂ ω)
    (hx₁_ind : IndepFun x₁ (fun ω ↦ (β₁ ω, X₁ ω, x₂ ω, β₂ ω, X₂ ω)) P)
    (hβ₁_ind : IndepFun β₁ (fun ω ↦ (X₁ ω, x₂ ω, β₂ ω, X₂ ω)) P)
    (hX₁_ind : IndepFun X₁ (fun ω ↦ (x₂ ω, β₂ ω, X₂ ω)) P)
    (hx₁_mem : ∀ k : Fin d, MemLp (fun ω ↦ x₁ ω k) 8 P)
    (hx₂_mem : ∀ k : Fin d, MemLp (fun ω ↦ x₂ ω k) 8 P)
    (hβ₁_mem : ∀ k : Fin d, MemLp (fun ω ↦ β₁ ω k) 8 P)
    (hβ₂_mem : ∀ k : Fin d, MemLp (fun ω ↦ β₂ ω k) 8 P)
    (hX₁_mem : ∀ (i : Fin n) (k : Fin d), MemLp (fun ω ↦ X₁ ω i k) 8 P)
    (hX₂_mem : ∀ (i : Fin n) (k : Fin d), MemLp (fun ω ↦ X₂ ω i k) 8 P)
    (hcov_x₁ : (TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 (x₁ ω))).PosDef)
    (hcov_β₁ : (TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 (β₁ ω))).PosDef)
    (hcov_X₁ : (TauCeti.covMatrix
      (P.map fun ω ↦ WithLp.toLp 2 (fun p : Fin n × Fin d ↦ X₁ ω p.1 p.2))).PosDef) :
    ∃ m > 0, StrongConvexOn (Set.univ : Set (Matrix (Fin d) (Fin d) ℝ)) m
      (pgdRisk P X x β ξ ξ_query) := by
  by_cases hd : 0 < d
  · have hx₁_2 : ∀ k, MemLp (fun ω ↦ x₁ ω k) 2 P := fun k ↦ (hx₁_mem k).mono_exponent (by norm_num)
    have hβ₁_2 : ∀ k, MemLp (fun ω ↦ β₁ ω k) 2 P := fun k ↦ (hβ₁_mem k).mono_exponent (by norm_num)
    have hx_mem8 (k : Fin d) : MemLp (fun ω ↦ x ω k) 8 P := by
      rw [show (fun ω ↦ x ω k) = fun ω ↦ x₁ ω k + x₂ ω k from funext fun ω ↦ by simp [hx ω]]
      exact (hx₁_mem k).add (hx₂_mem k)
    have hβ_mem8 (k : Fin d) : MemLp (fun ω ↦ β ω k) 8 P := by
      rw [show (fun ω ↦ β ω k) = fun ω ↦ β₁ ω k + β₂ ω k from funext fun ω ↦ by simp [hβ ω]]
      exact (hβ₁_mem k).add (hβ₂_mem k)
    have hX_mem8 (i : Fin n) (k : Fin d) : MemLp (fun ω ↦ X ω i k) 8 P := by
      rw [show (fun ω ↦ X ω i k) = fun ω ↦ X₁ ω i k + X₂ ω i k from funext fun ω ↦ by simp [hX ω]]
      exact (hX₁_mem i k).add (hX₂_mem i k)
    have hsig_base_mem : MemLp (fun ω ↦ x ω ⬝ᵥ β ω) 2 P := by
      rw [show (fun ω ↦ x ω ⬝ᵥ β ω) = fun ω ↦ ∑ k : Fin d, x ω k * β ω k from rfl]
      exact memLp_finsetSum Finset.univ fun k _ ↦
        (hx_mem8 k).fun_mul (hβ_mem8 k) (r := 4) (hpqr := holderTriple_eight_eight_four)
          |>.mono_exponent (by norm_num)
    have hL1_mem (W : Matrix (Fin d) (Fin d) ℝ) :
        MemLp (fun ω ↦ x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)) 2 P :=
      memLp_two_quad_gram_mul hX_mem8 hx_mem8 hβ_mem8 W
    have h_row_mem (W : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) :
        MemLp (fun ω ↦ x ω ⬝ᵥ W.mulVec (X ω i)) 2 P := by
      rw [show (fun ω ↦ x ω ⬝ᵥ W.mulVec (X ω i)) =
          fun ω ↦ (x₁ ω + x₂ ω) ⬝ᵥ W.mulVec (X₁ ω i + X₂ ω i) from
        funext fun ω ↦ by simp only [hx ω, hX ω]; rfl]
      exact memLp_two_dot_mulVec_add
        (fun k ↦ (hx₁_mem k).mono_exponent (by norm_num))
        (fun k ↦ (hx₂_mem k).mono_exponent (by norm_num))
        (fun k ↦ (hX₁_mem i k).mono_exponent (by norm_num))
        (fun k ↦ (hX₂_mem i k).mono_exponent (by norm_num)) W
    have h_L2_mem (W : Matrix (Fin d) (Fin d) ℝ) :
        MemLp (fun ω ↦ x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)) 2 P := by
      rw [show (fun ω ↦ x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)) =
          fun ω ↦ ∑ i : Fin n, ξ ω i * (x ω ⬝ᵥ W.mulVec (X ω i)) from
        funext fun ω ↦ dot_mul_transpose_mulVec_eq_sum ..]
      refine memLp_finsetSum Finset.univ fun i _ ↦ ?_
      exact memLp_two_mul_of_indepFun (hξ_mem i) (h_row_mem W i)
        (hξ_ind.comp (measurable_pi_apply i) (measurable_row_dot_mulVec W i))
    let SX : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a b ↦ ∫ ω, ((X ω)ᵀ * X ω) a b ∂P
    have hSX_symm : SX.IsSymm := by
      ext a b; simp only [Matrix.transpose_apply, SX, Matrix.of_apply]; congr 1 with ω
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hSX_pd : SX.PosDef := posDef_expected_gram hn hX hX₁_ind
      (fun i k ↦ (hX₁_mem i k).mono_exponent (by norm_num))
      (fun i k ↦ (hX₂_mem i k).mono_exponent (by norm_num)) hcov_X₁
    let lx₁ := hcov_x₁.isHermitian.eigenvaluesInc ⟨0, by simp [hd]⟩
    let lSX := hSX_pd.isHermitian.eigenvaluesInc ⟨0, by simp [hd]⟩
    let lβ₁ := hcov_β₁.isHermitian.eigenvaluesInc ⟨0, by simp [hd]⟩
    let m : ℝ := 2 * lx₁ * lSX ^ 2 * lβ₁
    have hm_pos : 0 < m := by
      have h1 := posDef_eigenvaluesInc_zero_pos hd hcov_x₁
      have h2 := posDef_eigenvaluesInc_zero_pos hd hSX_pd
      have h3 := posDef_eigenvaluesInc_zero_pos hd hcov_β₁
      dsimp [m]; positivity
    refine ⟨m, hm_pos, strongConvexOn_pgdRisk_of_quad_ge hsig_base_mem hξq_mem hξ_mem hξ_zero
      hξ_ind hL1_mem (fun W i ↦ ⟨_, measurable_row_dot_mulVec W i, rfl⟩)
      h_row_mem h_L2_mem (fun W ↦ ⟨_, measurable_quad_gram_mulVec W, rfl⟩) fun W ↦ ?_⟩
    let μx : Fin d → ℝ := fun k ↦ ∫ ω', x₁ ω' k ∂P
    let μβ : Fin d → ℝ := fun k ↦ ∫ ω', β₁ ω' k ∂P
    let x₁' : Ω → Fin d → ℝ := fun ω k ↦ x₁ ω k - μx k
    let β₁' : Ω → Fin d → ℝ := fun ω k ↦ β₁ ω k - μβ k
    have hx₁β₁_ind := indepFun_pair_of_indepFun
      (aemeasurable_pi_iff.mpr fun k ↦ (hx₁_mem k).aestronglyMeasurable.aemeasurable)
      (aemeasurable_pi_iff.mpr fun k ↦ (hβ₁_mem k).aestronglyMeasurable.aemeasurable)
      ((aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun k ↦
        (hX₁_mem i k).aestronglyMeasurable.aemeasurable).prodMk
      ((aemeasurable_pi_iff.mpr fun k ↦ (hx₂_mem k).aestronglyMeasurable.aemeasurable).prodMk
      ((aemeasurable_pi_iff.mpr fun k ↦ (hβ₂_mem k).aestronglyMeasurable.aemeasurable).prodMk
      (aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun k ↦
        (hX₂_mem i k).aestronglyMeasurable.aemeasurable)))) hx₁_ind hβ₁_ind
    have hx₁_β₁ : IndepFun x₁ β₁ P := hx₁_ind.comp measurable_id measurable_fst
    have hx₁'_β₁' : IndepFun x₁' β₁' P := by
      let fx : (Fin d → ℝ) → (Fin d → ℝ) := fun z k ↦ z k - μx k
      let fβ : (Fin d → ℝ) → (Fin d → ℝ) := fun z k ↦ z k - μβ k
      exact hx₁_β₁.comp
        (Measurable.of_eval fun k ↦ (measurable_pi_apply k).sub measurable_const : Measurable fx)
        (Measurable.of_eval fun k ↦ (measurable_pi_apply k).sub measurable_const : Measurable fβ)
    have hX_ind_pair : IndepFun X (fun ω ↦ (x₁' ω, β₁' ω)) P := by
      let R := Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ) × Matrix (Fin n) (Fin d) ℝ
      let fX : R → Matrix (Fin n) (Fin d) ℝ := fun r ↦ r.1 + r.2.2.2
      let fpair : (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ) :=
        fun q ↦ (fun k ↦ q.1 k - μx k, fun k ↦ q.2 k - μβ k)
      have hr1 : Measurable fun r : R ↦ r.1 := measurable_fst
      have hr4 : Measurable fun r : R ↦ r.2.2.2 :=
        measurable_snd.comp (measurable_snd.comp measurable_snd)
      have hfX : Measurable fX := Measurable.of_eval fun i ↦ Measurable.of_eval fun k ↦
        (measurable_matrix_entry hr1 i k).add (measurable_matrix_entry hr4 i k)
      have hfpair : Measurable fpair :=
        (Measurable.of_eval fun k ↦
          ((measurable_pi_apply k).comp measurable_fst).sub measurable_const).prodMk
        (Measurable.of_eval fun k ↦
          ((measurable_pi_apply k).comp measurable_snd).sub measurable_const)
      have heqX : X = fX ∘ fun ω ↦ (X₁ ω, x₂ ω, β₂ ω, X₂ ω) :=
        funext fun ω ↦ (hX ω)
      rw [heqX]
      exact hx₁β₁_ind.symm.comp hfX hfpair
    have hstep12 := integral_sq_signal_decomp_ge hx hβ hX hx₁_ind hβ₁_ind
      hx₁_mem hx₂_mem hβ₁_mem hβ₂_mem hX₁_mem hX₂_mem W
    have hstep3 := integral_quad_gram_split_ge (fun k ↦ (hx₁_mem k).sub (memLp_const _))
      (fun k ↦ (hβ₁_mem k).sub (memLp_const _)) hX_mem8 hX_ind_pair hx₁'_β₁' SX
      (fun _ _ ↦ rfl) W
    have h_exact_tr :
        ∫ ω, (x₁' ω ⬝ᵥ (W * SX).mulVec (β₁' ω)) ^ 2 ∂P =
          (TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 (x₁ ω)) * W * SX *
            TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 (β₁ ω)) * SX * Wᵀ).trace := by
      have hdot := integral_dot_mulVec_sq_indep hx₁_2 hβ₁_2 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        hx₁_β₁ (W * SX)
      rw [hdot, Matrix.transpose_mul, hSX_symm.eq]; simp only [Matrix.mul_assoc]
    have hlow_tr := trace_mul_mul_mul_mul_transpose_ge hd hcov_x₁ hSX_pd hcov_β₁ W
    calc (m / 2) * ‖W‖ ^ 2 = lx₁ * lSX ^ 2 * lβ₁ * ‖W‖ ^ 2 := by dsimp [m]; ring
      _ ≤ ∫ ω, (x₁' ω ⬝ᵥ (W * SX).mulVec (β₁' ω)) ^ 2 ∂P := h_exact_tr ▸ hlow_tr
      _ ≤ ∫ ω, (x₁' ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β₁' ω)) ^ 2 ∂P := hstep3
      _ ≤ ∫ ω, (x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)) ^ 2 ∂P := hstep12
      _ ≤ pgdQuadObj P X x β ξ W := by
          rw [pgdQuadObj_def]; exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hd0; exact ⟨1, zero_lt_one, strongConvexOn_pgdRisk_fin_zero⟩

/-- Combined decomposition criterion for strong convexity of `pgdRisk` via either noisy full-rank
`(x₁, X₁)` decomposition (`σ > 0`) or full-rank `(x₁, β₁, X₁)` signal decomposition, under
zero-mean square-integrable demonstration noise independent of the data. -/
theorem pgdRisk_strongConvexOn_of_decomp {P : Measure Ω} [IsProbabilityMeasure P]
    {X X₁ X₂ : Ω → Matrix (Fin n) (Fin d) ℝ} {x x₁ x₂ β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (hn : 0 < n)
    (hξ_mem : ∀ i : Fin n, MemLp (fun ω ↦ ξ ω i) 2 P)
    (hξ_zero : ∀ i : Fin n, ∫ ω, ξ ω i ∂P = 0)
    (hξq_mem : MemLp ξ_query 2 P)
    (h_cases :
      (∃ σ > 0,
        (∀ i j : Fin n, ∫ ω, ξ ω i * ξ ω j ∂P = if i = j then σ ^ 2 else 0) ∧
        IndepFun ξ (fun ω ↦ (x₁ ω, x₂ ω, X₁ ω, X₂ ω, β ω)) P ∧
        MemLp (fun ω ↦ x ω ⬝ᵥ β ω) 2 P ∧
        (∀ W : Matrix (Fin d) (Fin d) ℝ,
          MemLp (fun ω ↦ x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)) 2 P) ∧
        (∀ ω, x ω = x₁ ω + x₂ ω) ∧
        (∀ ω, X ω = X₁ ω + X₂ ω) ∧
        IndepFun x₁ (fun ω ↦ (X₁ ω, x₂ ω, X₂ ω)) P ∧
        IndepFun X₁ (fun ω ↦ (x₂ ω, X₂ ω)) P ∧
        (∀ k : Fin d, MemLp (fun ω ↦ x₁ ω k) 4 P) ∧
        (∀ k : Fin d, MemLp (fun ω ↦ x₂ ω k) 4 P) ∧
        (∀ (i : Fin n) (k : Fin d), MemLp (fun ω ↦ X₁ ω i k) 4 P) ∧
        (∀ (i : Fin n) (k : Fin d), MemLp (fun ω ↦ X₂ ω i k) 4 P) ∧
        (TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 (x₁ ω))).PosDef ∧
        (TauCeti.covMatrix
          (P.map fun ω ↦ WithLp.toLp 2 (fun p : Fin n × Fin d ↦ X₁ ω p.1 p.2))).PosDef) ∨
      (∃ β₁ β₂ : Ω → Fin d → ℝ,
        IndepFun ξ (fun ω ↦ (X ω, x ω, β ω)) P ∧
        (∀ ω, x ω = x₁ ω + x₂ ω) ∧
        (∀ ω, β ω = β₁ ω + β₂ ω) ∧
        (∀ ω, X ω = X₁ ω + X₂ ω) ∧
        IndepFun x₁ (fun ω ↦ (β₁ ω, X₁ ω, x₂ ω, β₂ ω, X₂ ω)) P ∧
        IndepFun β₁ (fun ω ↦ (X₁ ω, x₂ ω, β₂ ω, X₂ ω)) P ∧
        IndepFun X₁ (fun ω ↦ (x₂ ω, β₂ ω, X₂ ω)) P ∧
        (∀ k : Fin d, MemLp (fun ω ↦ x₁ ω k) 8 P) ∧
        (∀ k : Fin d, MemLp (fun ω ↦ x₂ ω k) 8 P) ∧
        (∀ k : Fin d, MemLp (fun ω ↦ β₁ ω k) 8 P) ∧
        (∀ k : Fin d, MemLp (fun ω ↦ β₂ ω k) 8 P) ∧
        (∀ (i : Fin n) (k : Fin d), MemLp (fun ω ↦ X₁ ω i k) 8 P) ∧
        (∀ (i : Fin n) (k : Fin d), MemLp (fun ω ↦ X₂ ω i k) 8 P) ∧
        (TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 (x₁ ω))).PosDef ∧
        (TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 (β₁ ω))).PosDef ∧
        (TauCeti.covMatrix
          (P.map fun ω ↦ WithLp.toLp 2 (fun p : Fin n × Fin d ↦ X₁ ω p.1 p.2))).PosDef)) :
    ∃ m > 0, StrongConvexOn (Set.univ : Set (Matrix (Fin d) (Fin d) ℝ)) m
      (pgdRisk P X x β ξ ξ_query) := by
  rcases h_cases with
      ⟨σ, hσ, hξ_cov, hξ_dec, hsb, hL1, hx, hX, hx₁_ind, hX₁_ind,
        hx₁_m, hx₂_m, hX₁_m, hX₂_m, hcx, hcX⟩ |
      ⟨β₁, β₂, hξ_ind, hx, hβ, hX, hx₁_ind, hβ₁_ind, hX₁_ind, hx₁_m, hx₂_m, hβ₁_m, hβ₂_m,
        hX₁_m, hX₂_m, hcx, hcβ, hcX⟩
  · exact pgdRisk_strongConvexOn_of_noise_decomp hn hσ hξ_mem hξ_zero hξ_cov hξ_dec
      hξq_mem hsb hL1 hx hX hx₁_ind hX₁_ind hx₁_m hx₂_m hX₁_m hX₂_m hcx hcX
  · exact pgdRisk_strongConvexOn_of_signal_decomp hn hξ_mem hξ_zero hξ_ind hξq_mem
      hx hβ hX hx₁_ind hβ₁_ind hX₁_ind hx₁_m hx₂_m hβ₁_m hβ₂_m hX₁_m hX₂_m hcx hcβ hcX

end DecompositionLemma2

end Papers.arxiv_2407_10005
