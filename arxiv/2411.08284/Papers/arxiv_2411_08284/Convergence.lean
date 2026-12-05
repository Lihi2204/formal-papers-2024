module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong-Feng Sun, Yun-Bin Zhao, Jin-Chuan
   Zhou, Zheng-Hai Huang, "Dynamic thresholding algorithm with memory for linear inverse
   problems", arXiv:2411.08284, https://arxiv.org/abs/2411.08284, DOI:
   https://doi.org/10.1088/1361-6420/ad9d73. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08284.Algorithms

/-!
# DTAM Error Bound and Convergence Analysis

Formalization of the support-orthogonality relations, memory-sum search-direction bounds
(Lemma 3.2), single-step projection-and-thresholding error estimate, main convergence error bound
(Theorem 3.5), noiseless sparse recovery rate specialization (Remark 3.6), and column-normalized
Gaussian coherence sample-complexity condition (Remark 3.8) for the Dynamic Thresholding
Algorithm with Memory (DTAM) from Zhong-Feng Sun, Yun-Bin Zhao, Jin-Chuan Zhou, and Zheng-Hai
Huang, *Dynamic Thresholding Algorithm with Memory for Linear Inverse Problems*
(`arXiv:2411.08284`).

## Main declarations

* **Iterate-gradient orthogonality and RIP residual bounds**:
  `IsDTAMSeq.restrict_lsNegGrad_support_eq_zero`,
  `IsDTAMSeq.restrict_support_lsNegGrad_eq_zero`,
  `IsDTAMSeq.norm_restrict_lsNegGrad_le_of_disjoint`,
  `sub_add_lsNegGrad_eq`, `norm_restrict_sub_add_lsNegGrad_le`.
* **Memory-sum search-direction bounds (Lemma 3.2 and complement bound)**:
  `dtamMemorySum`, `dtamMemorySum_def`, `dtamMemorySum_nonneg`, `dtamIterUpdate`,
  `dtamIterUpdate_def`, `dtam_restrict_support_sub_zero_le`, `dtam_restrict_support_sub_le`,
  `dtam_restrict_sdiff_support_le`.
* **Single-step error recurrence and main error bound (Theorem 3.5)**:
  `dtam_step_norm_sub_le`, `dtam_error_bound`, `dtam_error_bound_genMean`.
* **Noiseless sparse convergence and Gaussian coherence RIP (Remarks 3.6 and 3.8)**:
  `dtam_sparse_noiseless_bound`, `dtam_sparse_noiseless_bound_zero_beta`,
  `dtam_gaussian_coherence_rip`.

## Source correspondence

Anchored to `SZZH_IOP_2024aXr.tex`:
* Eq. (3.11): `IsDTAMSeq.restrict_lsNegGrad_support_eq_zero`,
  `IsDTAMSeq.restrict_support_lsNegGrad_eq_zero`.
* Eqs. (3.19)–(3.20): `sub_add_lsNegGrad_eq`,
  `norm_restrict_sub_add_lsNegGrad_le`.
* Lemma 3.2: `dtamMemorySum`,
  `dtam_restrict_support_sub_zero_le`, `dtam_restrict_support_sub_le`.
* Theorem 3.5:
  `dtam_step_norm_sub_le`, `dtam_restrict_sdiff_support_le`, `dtam_error_bound`,
  `dtam_error_bound_genMean`.
* Remark 3.6: `dtam_sparse_noiseless_bound`,
  `dtam_sparse_noiseless_bound_zero_beta`.
* Remark 3.8: `dtam_gaussian_coherence_rip`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_08284

open _root_.Papers.arxiv_2411_08284.EuclideanSpace
open _root_.Papers.arxiv_2411_08284.Matrix
open _root_.Papers.arxiv_2411_08284.Convex
open _root_.Papers.arxiv_2411_08284.Optimization
open scoped _root_.Matrix

private lemma restrict_sum {n : ℕ} {ι : Type*} (Ω : Finset (Fin n)) (s : Finset ι)
    (g : ι → EuclideanSpace ℝ (Fin n)) : restrict Ω (∑ j ∈ s, g j) = ∑ j ∈ s, restrict Ω (g j) := by
  classical
  refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha, restrict_add, ih]

/-! ### 1. Orthogonality of Iterates and Negative Gradients, and RIP Residual Bounds -/
section OrthogonalityAndResidual

/-- For any DTAM sequence, the negative gradient $\hat{r}^j = A^\top (y - A x^j)$ vanishes on
$\mathrm{supp}(x^j)$. -/
theorem IsDTAMSeq.restrict_lsNegGrad_support_eq_zero {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {y : EuclideanSpace ℝ (Fin m)}
    {f : EuclideanSpace ℝ (Fin k) → ℝ} {γ β : ℝ}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hseq : IsDTAMSeq A y k f γ β xSeq) (j : ℕ) :
    restrict (support (xSeq j)) (lsNegGrad A y (xSeq j)) = 0 := by
  rw [isDTAMSeq_iff] at hseq
  cases j with
  | zero => simp [hseq.1]
  | succ p =>
    have hstep := hseq.2 p
    rw [isDTAMStep_iff] at hstep
    have horth : ∀ {Ω : Finset (Fin n)}, IsSupportLSMinimizer A y Ω (xSeq (p + 1)) →
        restrict (support (xSeq (p + 1))) (lsNegGrad A y (xSeq (p + 1))) = 0 := by
      intro Ω hls
      have hsub : support (xSeq (p + 1)) ⊆ Ω := (isSupportLSMinimizer_iff.mp hls).1
      have h0 := restrict_lsNegGrad_eq_zero_of_isSupportLSMinimizer hls
      rw [← Finset.inter_eq_left.mpr hsub, ← restrict_restrict, h0, restrict_zero]
    rcases hstep with ⟨_, hls⟩ | ⟨_, _, _, hls⟩
    · exact horth hls
    · exact horth hls

/-- Equivalently, each DTAM iterate $x^j$ vanishes on $\mathrm{supp}(\hat{r}^j)$. -/
theorem IsDTAMSeq.restrict_support_lsNegGrad_eq_zero {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {y : EuclideanSpace ℝ (Fin m)}
    {f : EuclideanSpace ℝ (Fin k) → ℝ} {γ β : ℝ}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hseq : IsDTAMSeq A y k f γ β xSeq) (j : ℕ) :
    restrict (support (lsNegGrad A y (xSeq j))) (xSeq j) = 0 := by
  rw [restrict_eq_zero_iff]
  intro i hi
  by_contra hne
  exact (mem_support_iff.mp hi) (restrict_eq_zero_iff.mp
    (hseq.restrict_lsNegGrad_support_eq_zero j) i (mem_support_iff.mpr hne))

/-- Whenever $W$ is disjoint from $S$, the support-complementarity between $x^j$ and $\hat{r}^j$
gives $\|\hat{r}^j_W\|_2 \le \|(x^j - x_S + \hat{r}^j)_W\|_2$. -/
theorem IsDTAMSeq.norm_restrict_lsNegGrad_le_of_disjoint {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {y : EuclideanSpace ℝ (Fin m)}
    {f : EuclideanSpace ℝ (Fin k) → ℝ} {γ β : ℝ}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hseq : IsDTAMSeq A y k f γ β xSeq)
    (x : EuclideanSpace ℝ (Fin n)) (S : Finset (Fin n)) {W : Finset (Fin n)}
    (hWS : Disjoint W S) (j : ℕ) :
    ‖restrict W (lsNegGrad A y (xSeq j))‖ ≤
      ‖restrict W (xSeq j - restrict S x + lsNegGrad A y (xSeq j))‖ := by
  let R := support (lsNegGrad A y (xSeq j))
  have hR_eq : restrict W (lsNegGrad A y (xSeq j)) =
      restrict (R ∩ W) (lsNegGrad A y (xSeq j)) := by
    rw [Finset.inter_comm R W, ← restrict_restrict,
      restrict_eq_self_of_support_subset Finset.Subset.rfl]
  have hJ_eq : restrict (R ∩ W) (lsNegGrad A y (xSeq j)) =
      restrict (R ∩ W) (xSeq j - restrict S x + lsNegGrad A y (xSeq j)) := by
    ext i
    simp only [restrict_apply, Finset.mem_inter, PiLp.add_apply, PiLp.sub_apply]
    by_cases hi : i ∈ R ∧ i ∈ W
    · have hxi : xSeq j i = 0 :=
        restrict_eq_zero_iff.mp (hseq.restrict_support_lsNegGrad_eq_zero j) i hi.1
      simp [hi, hxi, Finset.disjoint_left.mp hWS hi.2]
    · simp [hi]
  rw [hR_eq, hJ_eq]
  exact norm_restrict_mono Finset.inter_subset_right _

/-- Algebraic residual identity
$u - x_S + A^\top(y - A u) = (I - A^\top A)(u - x_S) + A^\top \nu'$ for $y = A x + \nu$ and
$\nu' = \nu + A x_{\overline{S}}$. -/
theorem sub_add_lsNegGrad_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {y ν : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    (hy : y = A.toEuclideanLin x + ν) (S : Finset (Fin n)) (u : EuclideanSpace ℝ (Fin n)) :
    u - restrict S x + lsNegGrad A y u =
      ((u - restrict S x) - Aᵀ.toEuclideanLin (A.toEuclideanLin (u - restrict S x))) +
        Aᵀ.toEuclideanLin (ν + A.toEuclideanLin (restrict Sᶜ x)) := by
  have hAx : A.toEuclideanLin x =
      A.toEuclideanLin (restrict S x) + A.toEuclideanLin (restrict Sᶜ x) := by
    conv_lhs => rw [← restrict_add_restrict_compl S x]
    exact map_add _ _ _
  have hres : y - A.toEuclideanLin u =
      (ν + A.toEuclideanLin (restrict Sᶜ x)) - A.toEuclideanLin (u - restrict S x) := by
    rw [hy, hAx, map_sub]; abel
  rw [lsNegGrad_def, hres, map_sub]; abel

/-- Restricted-isometry perturbation bound
$\|(u - x_S + \hat{r}(u))_W\|_2 \le \delta_{s_1}(A) \|u - x_S\|_2 +
\sqrt{1 + \delta_{s_2}(A)} \|\nu'\|_2$ when $|W \cup \mathrm{supp}(u - x_S)| \le s_1$ and
$|W| \le s_2$. -/
theorem norm_restrict_sub_add_lsNegGrad_le {m n s₁ s₂ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {y ν : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    (hy : y = A.toEuclideanLin x + ν) (S : Finset (Fin n))
    {u : EuclideanSpace ℝ (Fin n)} {W : Finset (Fin n)}
    (hW1 : (W ∪ support (u - restrict S x)).card ≤ s₁) (hW2 : W.card ≤ s₂) :
    ‖restrict W (u - restrict S x + lsNegGrad A y u)‖ ≤
      ric A s₁ * ‖u - restrict S x‖ +
        Real.sqrt (1 + ric A s₂) * ‖ν + A.toEuclideanLin (restrict Sᶜ x)‖ := by
  rw [sub_add_lsNegGrad_eq A hy S u, restrict_add]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_restrict_id_sub_gram_le A hW1) (norm_restrict_transpose_le A hW2 _))

private lemma norm_restrict_union_topMag_sub_add_lsNegGrad_le {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {y ν : EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hy : y = A.toEuclideanLin x + ν)
    {f : EuclideanSpace ℝ (Fin k) → ℝ} {γ β : ℝ}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hseq : IsDTAMSeq A y k f γ β xSeq)
    (r : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    let S := topMagIndices k x
    ‖restrict (topMagIndices k r ∪ S) (xSeq j - restrict S x + lsNegGrad A y (xSeq j))‖ ≤
      ric A (3 * k) * ‖xSeq j - restrict S x‖ +
        Real.sqrt (1 + ric A (2 * k)) * ‖ν + A.toEuclideanLin (restrict Sᶜ x)‖ := by
  dsimp only
  set S := topMagIndices k x
  set W := topMagIndices k r ∪ S
  have hW2 : W.card ≤ 2 * k :=
    (Finset.card_union_le _ _).trans
      (by linarith [card_topMagIndices_le k r, card_topMagIndices_le k x])
  have hW1 : (W ∪ support (xSeq j - restrict S x)).card ≤ 3 * k := by
    have hsub : W ∪ support (xSeq j - restrict S x) ⊆ W ∪ support (xSeq j) := fun i hi ↦ by
      rcases Finset.mem_union.mp hi with hiW | hidiff
      · exact Finset.mem_union_left _ hiW
      · rcases Finset.mem_union.mp (support_sub_subset (xSeq j) (restrict S x) hidiff) with
          hix | hixS
        · exact Finset.mem_union_right _ hix
        · rw [support_restrict] at hixS
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mp hixS).2)
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (by linarith [hseq.card_support_le j]))
  exact norm_restrict_sub_add_lsNegGrad_le A hy S hW1 hW2

private lemma norm_restrict_candidate_sdiff_sub_add_lsNegGrad_le {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {y ν : EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hy : y = A.toEuclideanLin x + ν)
    {f : EuclideanSpace ℝ (Fin k) → ℝ} {γ β : ℝ}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hseq : IsDTAMSeq A y k f γ β xSeq) (p : ℕ) :
    let S := topMagIndices k x
    let V := dtamCandidateSupport k f γ (xSeq p) (dtamSearchDir A y β xSeq p)
    ‖restrict (V \ S) (xSeq p - restrict S x + lsNegGrad A y (xSeq p))‖ ≤
      ric A (3 * k) * ‖xSeq p - restrict S x‖ +
        Real.sqrt (1 + ric A (2 * k)) * ‖ν + A.toEuclideanLin (restrict Sᶜ x)‖ := by
  dsimp only
  set S := topMagIndices k x
  set V := dtamCandidateSupport k f γ (xSeq p) (dtamSearchDir A y β xSeq p)
  have hV_card : V.card ≤ 2 * k := card_dtamCandidateSupport_le f γ (hseq.card_support_le p)
  have hW2 : (V \ S).card ≤ 2 * k := (Finset.card_le_card Finset.sdiff_subset).trans hV_card
  have hW1 : ((V \ S) ∪ support (xSeq p - restrict S x)).card ≤ 3 * k := by
    have hsub : (V \ S) ∪ support (xSeq p - restrict S x) ⊆ V ∪ S := fun i hi ↦ by
      rcases Finset.mem_union.mp hi with hiVS | hidiff
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp hiVS).1
      · rcases Finset.mem_union.mp (support_sub_subset (xSeq p) (restrict S x) hidiff) with
          hix | hixS
        · dsimp only [V]
          rw [dtamCandidateSupport_def]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ hix)
        · rw [support_restrict] at hixS
          exact Finset.mem_union_right _ (Finset.mem_inter.mp hixS).2
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (by linarith [card_topMagIndices_le k x]))
  exact norm_restrict_sub_add_lsNegGrad_le A hy S hW1 hW2

private lemma norm_restrict_dynTop_sdiff_sub_add_lsNegGrad_le {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {y ν : EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hy : y = A.toEuclideanLin x + ν)
    {f : EuclideanSpace ℝ (Fin k) → ℝ} {γ β : ℝ}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hseq : IsDTAMSeq A y k f γ β xSeq)
    (r : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    let S := topMagIndices k x
    let Ωq := topMagIndices (dtamDynamicIndex f γ r) r
    ‖restrict (Ωq \ S) (xSeq j - restrict S x + lsNegGrad A y (xSeq j))‖ ≤
      ric A (3 * k) * ‖xSeq j - restrict S x‖ +
        Real.sqrt (1 + ric A (2 * k)) * ‖ν + A.toEuclideanLin (restrict Sᶜ x)‖ := by
  dsimp only
  set S := topMagIndices k x
  set Ωq := topMagIndices (dtamDynamicIndex f γ r) r
  have hΩq_card : Ωq.card ≤ k :=
    (card_topMagIndices_le _ r).trans (dtamDynamicIndex_le f γ r)
  have hW2 : (Ωq \ S).card ≤ 2 * k :=
    (Finset.card_le_card Finset.sdiff_subset).trans (by omega)
  have hW1 : ((Ωq \ S) ∪ support (xSeq j - restrict S x)).card ≤ 3 * k := by
    have hsub : (Ωq \ S) ∪ support (xSeq j - restrict S x) ⊆ (Ωq ∪ S) ∪ support (xSeq j) :=
      fun i hi ↦ by
        rcases Finset.mem_union.mp hi with hiΩ | hidiff
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mp hiΩ).1)
        · rcases Finset.mem_union.mp (support_sub_subset (xSeq j) (restrict S x) hidiff) with
            hix | hixS
          · exact Finset.mem_union_right _ hix
          · rw [support_restrict] at hixS
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mp hixS).2)
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans
        (by linarith [Finset.card_union_le Ωq S, card_topMagIndices_le k x,
          hseq.card_support_le j]))
  exact norm_restrict_sub_add_lsNegGrad_le A hy S hW1 hW2

end OrthogonalityAndResidual

/-! ### 2. Memory-Sum Search-Direction Bounds (Lemma 3.2 and Complement Bound) -/

section MemorySumBounds

/-- Discounted historical error sum $Q_i = \sum_{j=0}^i \beta^{i - j} \|x^j - x_S\|_2$
appearing in the DTAM error analysis. -/
noncomputable def dtamMemorySum {n : ℕ} (β : ℝ)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (xS : EuclideanSpace ℝ (Fin n)) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (i + 1), β ^ (i - j) * ‖xSeq j - xS‖

/-- Explicit formula for `dtamMemorySum`. -/
theorem dtamMemorySum_def {n : ℕ} (β : ℝ)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (xS : EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    dtamMemorySum β xSeq xS i =
      ∑ j ∈ Finset.range (i + 1), β ^ (i - j) * ‖xSeq j - xS‖ := by
  simp [dtamMemorySum]

/-- Nonnegativity of `dtamMemorySum` when $\beta \ge 0$. -/
theorem dtamMemorySum_nonneg {n : ℕ} {β : ℝ} (hβ0 : 0 ≤ β)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (xS : EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    0 ≤ dtamMemorySum β xSeq xS i := by
  rw [dtamMemorySum_def]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hβ0 _) (norm_nonneg _)

private lemma sum_pow_le_inv_one_sub {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (p : ℕ) :
    (∑ j ∈ Finset.range (p + 1), β ^ (p - j)) ≤ 1 / (1 - β) := by
  have h := sum_beta_pow_mul_rho_pow_le (β := β) (ρ := (1 + β) / 2) (E₀ := 0) (E_noise := 1)
    (err := fun _ ↦ 1) (i := p) hβ0 (by linarith) (by linarith) le_rfl zero_le_one
    (fun _ _ ↦ by simp)
  simpa using h

/-- Single-step DTAM search update $u^p = x^p + (r^p)_{\Omega_q}$ before weight relaxation
(Eq. (2.8) `\label{SDir}`). -/
noncomputable def dtamIterUpdate {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin k) → ℝ) (γ β : ℝ)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (p : ℕ) : EuclideanSpace ℝ (Fin n) :=
  let r := dtamSearchDir A y β xSeq p
  xSeq p + restrict (topMagIndices (dtamDynamicIndex f γ r) r) r

/-- Explicit formula for `dtamIterUpdate`. -/
theorem dtamIterUpdate_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin k) → ℝ) (γ β : ℝ)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (p : ℕ) :
    dtamIterUpdate A y f γ β xSeq p =
      let r := dtamSearchDir A y β xSeq p
      xSeq p + restrict (topMagIndices (dtamDynamicIndex f γ r) r) r := by
  simp [dtamIterUpdate]

private lemma dtam_restrict_support_sub_aux {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {y ν : EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hy : y = A.toEuclideanLin x + ν)
    {f : EuclideanSpace ℝ (Fin k) → ℝ} {γ g β : ℝ}
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hf : SatisfiesSelectionRatioBound (n := n) f γ g)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hseq : IsDTAMSeq A y k f γ β xSeq) (p : ℕ) :
    let S := topMagIndices k x
    ‖restrict S (dtamIterUpdate A y f γ β xSeq p - restrict S x)‖ ≤
      dtamC1 (ric A (3 * k)) g * dtamMemorySum β xSeq (restrict S x) p +
        (∑ j ∈ Finset.range p, β ^ (p - j) * ‖xSeq j - restrict S x‖) +
        dtamC2 (ric A (2 * k)) g / (1 - β) * ‖ν + A.toEuclideanLin (restrict Sᶜ x)‖ := by
  dsimp only
  rw [dtamIterUpdate_def]
  dsimp only
  set S := topMagIndices k x
  set xS := restrict S x
  set ν' := ν + A.toEuclideanLin (restrict Sᶜ x)
  set r := dtamSearchDir A y β xSeq p
  set q := dtamDynamicIndex f γ r
  set Ωk := topMagIndices k r
  set Ωq := topMagIndices q r
  set u := xSeq p + restrict Ωq r
  have hΩq_sub : Ωq ⊆ Ωk := topMagIndices_mono (dtamDynamicIndex_le f γ r) r
  have hu_decomp : restrict S (u - xS) =
      restrict S (xSeq p - xS + r) - restrict (S \ Ωq) r := by
    ext i
    simp only [u, restrict_apply, PiLp.sub_apply, PiLp.add_apply, Finset.mem_sdiff]
    by_cases hiS : i ∈ S <;> by_cases hiq : i ∈ Ωq <;>
      simp only [hiS, hiq, and_self, and_true, and_false, not_true_eq_false,
        not_false_eq_true, ↓reduceIte, sub_zero, sub_self, add_zero] <;> ring
  have hstep1 : ‖restrict S (u - xS)‖ ≤
      ‖restrict S (xSeq p - xS + r)‖ + ‖restrict (S \ Ωq) r‖ := by
    rw [hu_decomp]; exact norm_sub_le _ _
  have hxp_expand : xSeq p - xS + r =
      (∑ j ∈ Finset.range (p + 1),
        β ^ (p - j) • (xSeq j - xS + lsNegGrad A y (xSeq j))) -
      ∑ j ∈ Finset.range p, β ^ (p - j) • (xSeq j - xS) := by
    have hsplit : (∑ j ∈ Finset.range (p + 1), β ^ (p - j) • (xSeq j - xS)) =
        (∑ j ∈ Finset.range p, β ^ (p - j) • (xSeq j - xS)) + (xSeq p - xS) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_smul]
    rw [show xSeq p - xS + r =
        (∑ j ∈ Finset.range (p + 1), β ^ (p - j) • (xSeq j - xS)) + r -
          ∑ j ∈ Finset.range p, β ^ (p - j) • (xSeq j - xS) by rw [hsplit]; abel]
    dsimp only [r]
    rw [dtamSearchDir_def, ← Finset.sum_add_distrib]
    simp only [smul_add]
  have htermA : ‖restrict S (xSeq p - xS + r)‖ ≤
      (∑ j ∈ Finset.range (p + 1),
        β ^ (p - j) * ‖restrict S (xSeq j - xS + lsNegGrad A y (xSeq j))‖) +
      ∑ j ∈ Finset.range p, β ^ (p - j) * ‖xSeq j - xS‖ := by
    rw [hxp_expand, restrict_sub, restrict_sum, restrict_sum]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [restrict_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hβ0 _)]
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [restrict_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hβ0 _)]
      exact mul_le_mul_of_nonneg_left (norm_restrict_le S _) (pow_nonneg hβ0 _)
  have htermB : ‖restrict (S \ Ωq) r‖ ≤
      ‖restrict (Ωk \ S) r‖ + ‖restrict (Ωk \ Ωq) r‖ := by
    have hsub : S \ Ωq ⊆ (S \ Ωk) ∪ (Ωk \ Ωq) := fun i hi ↦ by
      rcases Finset.mem_sdiff.mp hi with ⟨hiS, hiq⟩
      by_cases hik : i ∈ Ωk
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hik, hiq⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hiS, hik⟩)
    have hunion_le : ‖restrict ((S \ Ωk) ∪ (Ωk \ Ωq)) r‖ ≤
        ‖restrict (S \ Ωk) r‖ + ‖restrict (Ωk \ Ωq) r‖ := by
      have heq : restrict ((S \ Ωk) ∪ (Ωk \ Ωq)) r =
          restrict (S \ Ωk) r + restrict (Ωk \ Ωq) r := by
        ext i
        simp only [restrict_apply, Finset.mem_union, Finset.mem_sdiff, PiLp.add_apply]
        by_cases hiS : i ∈ S <;> by_cases hik : i ∈ Ωk <;> by_cases hiq : i ∈ Ωq <;>
          simp [hiS, hik, hiq]
      rw [heq]; exact norm_add_le _ _
    exact (norm_restrict_mono hsub r).trans (hunion_le.trans
      (add_le_add (norm_restrict_sdiff_topMagIndices_le (card_topMagIndices_le k x) r) le_rfl))
  have hΩk_sdiff_S : ‖restrict (Ωk \ S) r‖ ≤
      ∑ j ∈ Finset.range (p + 1),
        β ^ (p - j) * ‖restrict (Ωk \ S) (xSeq j - xS + lsNegGrad A y (xSeq j))‖ := by
    dsimp only [r]
    rw [dtamSearchDir_def, restrict_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [restrict_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hβ0 _)]
    exact mul_le_mul_of_nonneg_left
      (hseq.norm_restrict_lsNegGrad_le_of_disjoint x S disjoint_sdiff_self_left j)
      (pow_nonneg hβ0 _)
  have hpair_sum :
      (∑ j ∈ Finset.range (p + 1),
        β ^ (p - j) * ‖restrict S (xSeq j - xS + lsNegGrad A y (xSeq j))‖) +
      (∑ j ∈ Finset.range (p + 1),
        β ^ (p - j) * ‖restrict (Ωk \ S) (xSeq j - xS + lsNegGrad A y (xSeq j))‖) ≤
      Real.sqrt 2 * ∑ j ∈ Finset.range (p + 1),
        β ^ (p - j) * ‖restrict (Ωk ∪ S) (xSeq j - xS + lsNegGrad A y (xSeq j))‖ := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    set v := xSeq j - xS + lsNegGrad A y (xSeq j)
    have hpy : ‖restrict (Ωk \ S) v‖ ^ 2 + ‖restrict S v‖ ^ 2 = ‖restrict (Ωk ∪ S) v‖ ^ 2 := by
      have h := (norm_sq_restrict_union_disjoint
        (disjoint_sdiff_self_left : Disjoint (Ωk \ S) S) v).symm
      rwa [Finset.sdiff_union_self_eq_union] at h
    have hcs := add_mul_le_sqrt_add_sq_mul 1 1 (norm_nonneg (restrict (Ωk ∪ S) v)) hpy
    rw [one_mul, one_mul, (by norm_num : (1 : ℝ) ^ 2 + 1 ^ 2 = 2)] at hcs
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith : ‖restrict S v‖ + ‖restrict (Ωk \ S) v‖ ≤ Real.sqrt 2 * ‖restrict (Ωk ∪ S) v‖)
      (pow_nonneg hβ0 (p - j))
    linarith
  have hΩk_sdiff_Ωq : ‖restrict (Ωk \ Ωq) r‖ ≤ Real.sqrt (1 - g ^ 2) * ‖restrict Ωk r‖ := by
    have hpy : ‖restrict (Ωk \ Ωq) r‖ ^ 2 + ‖restrict Ωq r‖ ^ 2 = ‖restrict Ωk r‖ ^ 2 := by
      have h := (norm_sq_restrict_union_disjoint
        (disjoint_sdiff_self_left : Disjoint (Ωk \ Ωq) Ωq) r).symm
      rwa [Finset.sdiff_union_self_eq_union, Finset.union_eq_left.mpr hΩq_sub] at h
    have hsel : g * ‖restrict Ωk r‖ ≤ ‖restrict Ωq r‖ := (satisfiesSelectionRatioBound_iff.mp hf) r
    have hsq_sel : (g * ‖restrict Ωk r‖) ^ 2 ≤ ‖restrict Ωq r‖ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hg0 (norm_nonneg _)) hsel 2
    have hsqrt := Real.sqrt_le_sqrt (by nlinarith : ‖restrict (Ωk \ Ωq) r‖ ^ 2 ≤
      (1 - g ^ 2) * ‖restrict Ωk r‖ ^ 2)
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by nlinarith),
      Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hΩk_bound : ‖restrict Ωk r‖ ≤
      (∑ j ∈ Finset.range (p + 1),
        β ^ (p - j) * ‖restrict (Ωk ∪ S) (xSeq j - xS + lsNegGrad A y (xSeq j))‖) +
      dtamMemorySum β xSeq xS p := by
    have hr_decomp : r =
        (∑ j ∈ Finset.range (p + 1),
          β ^ (p - j) • (xSeq j - xS + lsNegGrad A y (xSeq j))) -
        ∑ j ∈ Finset.range (p + 1), β ^ (p - j) • (xSeq j - xS) := by
      dsimp only [r]
      rw [dtamSearchDir_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_add]; abel
    rw [hr_decomp, restrict_sub, restrict_sum, restrict_sum, dtamMemorySum_def]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [restrict_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hβ0 _)]
      exact mul_le_mul_of_nonneg_left
        (norm_restrict_mono Finset.subset_union_left _) (pow_nonneg hβ0 _)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [restrict_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hβ0 _)]
      exact mul_le_mul_of_nonneg_left (norm_restrict_le Ωk _) (pow_nonneg hβ0 _)
  have hrip_sum :
      (∑ j ∈ Finset.range (p + 1),
        β ^ (p - j) * ‖restrict (Ωk ∪ S) (xSeq j - xS + lsNegGrad A y (xSeq j))‖) ≤
      ric A (3 * k) * dtamMemorySum β xSeq xS p +
        Real.sqrt (1 + ric A (2 * k)) / (1 - β) * ‖ν'‖ := by
    have h1 : (∑ j ∈ Finset.range (p + 1),
        β ^ (p - j) * ‖restrict (Ωk ∪ S) (xSeq j - xS + lsNegGrad A y (xSeq j))‖) ≤
        ∑ j ∈ Finset.range (p + 1),
          β ^ (p - j) * (ric A (3 * k) * ‖xSeq j - xS‖ +
            Real.sqrt (1 + ric A (2 * k)) * ‖ν'‖) :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (norm_restrict_union_topMag_sub_add_lsNegGrad_le hy hseq r j) (pow_nonneg hβ0 _)
    have h2 : (∑ j ∈ Finset.range (p + 1),
        β ^ (p - j) * (ric A (3 * k) * ‖xSeq j - xS‖ +
          Real.sqrt (1 + ric A (2 * k)) * ‖ν'‖)) =
        ric A (3 * k) * dtamMemorySum β xSeq xS p +
          (∑ j ∈ Finset.range (p + 1), β ^ (p - j)) *
            (Real.sqrt (1 + ric A (2 * k)) * ‖ν'‖) := by
      rw [dtamMemorySum_def, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hmul := mul_le_mul_of_nonneg_right (sum_pow_le_inv_one_sub hβ0 hβ1 p)
      (mul_nonneg (Real.sqrt_nonneg (1 + ric A (2 * k))) (norm_nonneg ν'))
    linarith [show 1 / (1 - β) * (Real.sqrt (1 + ric A (2 * k)) * ‖ν'‖) =
      Real.sqrt (1 + ric A (2 * k)) / (1 - β) * ‖ν'‖ by ring]
  have hsqrt_nn : 0 ≤ Real.sqrt (1 - g ^ 2) := Real.sqrt_nonneg _
  have hmul_g := mul_le_mul_of_nonneg_left hΩk_bound hsqrt_nn
  rw [mul_add] at hmul_g
  have hmul_outer :=
    mul_le_mul_of_nonneg_left hrip_sum (add_nonneg (Real.sqrt_nonneg (2 : ℝ)) hsqrt_nn)
  rw [add_mul] at hmul_outer
  rw [dtamC1_def, dtamC2_def]
  have hid :
      (Real.sqrt 2 + Real.sqrt (1 - g ^ 2)) *
          (ric A (3 * k) * dtamMemorySum β xSeq xS p +
            Real.sqrt (1 + ric A (2 * k)) / (1 - β) * ‖ν'‖) +
        Real.sqrt (1 - g ^ 2) * dtamMemorySum β xSeq xS p =
      (Real.sqrt 2 * ric A (3 * k) + Real.sqrt (1 - g ^ 2) * (1 + ric A (3 * k))) *
          dtamMemorySum β xSeq xS p +
        Real.sqrt (1 + ric A (2 * k)) * (Real.sqrt 2 + Real.sqrt (1 - g ^ 2)) / (1 - β) *
          ‖ν'‖ := by ring
  linarith [hstep1, htermA, htermB, hΩk_sdiff_S, hpair_sum, hΩk_sdiff_Ωq, hmul_g, hmul_outer, hid]

/-- Initial-step ($p = 0$) specialization of Lemma 3.2, where the
previous-step memory sum $Q_{p-1}$ does not appear. -/
theorem dtam_restrict_support_sub_zero_le {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {y ν : EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hy : y = A.toEuclideanLin x + ν)
    {f : EuclideanSpace ℝ (Fin k) → ℝ} {γ g β : ℝ}
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hf : SatisfiesSelectionRatioBound (n := n) f γ g)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hseq : IsDTAMSeq A y k f γ β xSeq) :
    let S := topMagIndices k x
    ‖restrict S (dtamIterUpdate A y f γ β xSeq 0 - restrict S x)‖ ≤
      dtamC1 (ric A (3 * k)) g * dtamMemorySum β xSeq (restrict S x) 0 +
        dtamC2 (ric A (2 * k)) g / (1 - β) * ‖ν + A.toEuclideanLin (restrict Sᶜ x)‖ := by
  simpa using dtam_restrict_support_sub_aux hy hg0 hg1 hf hβ0 hβ1 hseq 0

/-- Lemma 3.2: for $p \ge 1$,
$\|(u^p - x_S)_S\|_2 \le C_1 Q_p + \beta Q_{p-1} + \frac{C_2}{1 - \beta} \|\nu'\|_2$. -/
theorem dtam_restrict_support_sub_le {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {y ν : EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hy : y = A.toEuclideanLin x + ν)
    {f : EuclideanSpace ℝ (Fin k) → ℝ} {γ g β : ℝ}
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hf : SatisfiesSelectionRatioBound (n := n) f γ g)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hseq : IsDTAMSeq A y k f γ β xSeq)
    {p : ℕ} (hp : 1 ≤ p) :
    let S := topMagIndices k x
    ‖restrict S (dtamIterUpdate A y f γ β xSeq p - restrict S x)‖ ≤
      dtamC1 (ric A (3 * k)) g * dtamMemorySum β xSeq (restrict S x) p +
        β * dtamMemorySum β xSeq (restrict S x) (p - 1) +
        dtamC2 (ric A (2 * k)) g / (1 - β) * ‖ν + A.toEuclideanLin (restrict Sᶜ x)‖ := by
  have h := dtam_restrict_support_sub_aux hy hg0 hg1 hf hβ0 hβ1 hseq p
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hp)
  have hshift :
      (∑ j ∈ Finset.range (m + 1),
        β ^ (m + 1 - j) * ‖xSeq j - restrict (topMagIndices k x) x‖) =
        β * dtamMemorySum β xSeq (restrict (topMagIndices k x) x) m := by
    rw [dtamMemorySum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Nat.succ_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), pow_succ']; ring
  simp only [Nat.succ_sub_one, hshift] at h ⊢
  exact h

/-- Candidate-support complement bound (Eq. (3.32) `\label{up-x-CS}`): for every $p \ge 0$,
$\|(u^p - x_S)_{V^p \setminus S}\|_2 \le \delta_{3k} Q_p + \frac{\sqrt{1 + \delta_{2k}}}{1 - \beta}
\|\nu'\|_2$. -/
theorem dtam_restrict_sdiff_support_le {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {y ν : EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hy : y = A.toEuclideanLin x + ν)
    {f : EuclideanSpace ℝ (Fin k) → ℝ} {γ β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hseq : IsDTAMSeq A y k f γ β xSeq) (p : ℕ) :
    let S := topMagIndices k x
    let V := dtamCandidateSupport k f γ (xSeq p) (dtamSearchDir A y β xSeq p)
    ‖restrict (V \ S) (dtamIterUpdate A y f γ β xSeq p - restrict S x)‖ ≤
      ric A (3 * k) * dtamMemorySum β xSeq (restrict S x) p +
        Real.sqrt (1 + ric A (2 * k)) / (1 - β) *
          ‖ν + A.toEuclideanLin (restrict Sᶜ x)‖ := by
  dsimp only
  rw [dtamIterUpdate_def]
  dsimp only
  set S := topMagIndices k x
  set xS := restrict S x
  set ν' := ν + A.toEuclideanLin (restrict Sᶜ x)
  set r := dtamSearchDir A y β xSeq p
  set q := dtamDynamicIndex f γ r
  set Ωq := topMagIndices q r
  set u := xSeq p + restrict Ωq r
  set V := dtamCandidateSupport k f γ (xSeq p) r
  have hV_eq : V = support (xSeq p) ∪ Ωq := dtamCandidateSupport_def k f γ (xSeq p) r
  have hΩq_sub_V : Ωq ⊆ V := by rw [hV_eq]; exact Finset.subset_union_right
  have hr_split : r = lsNegGrad A y (xSeq p) +
      ∑ j ∈ Finset.range p, β ^ (p - j) • lsNegGrad A y (xSeq j) := by
    dsimp only [r]
    rw [dtamSearchDir_def, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_smul, add_comm]
  have hhead_eq : restrict (V \ S) (xSeq p + restrict Ωq (lsNegGrad A y (xSeq p))) =
      restrict (V \ S) (xSeq p - xS + lsNegGrad A y (xSeq p)) := by
    ext i
    simp only [restrict_apply, Finset.mem_sdiff, PiLp.add_apply, PiLp.sub_apply]
    by_cases hi : i ∈ V ∧ i ∉ S
    · have hxSi : xS i = 0 := by simp [xS, restrict_apply, hi.2]
      by_cases hiq : i ∈ Ωq
      · simp [hi, hxSi, hiq]
      · have hiv : i ∈ support (xSeq p) ∪ Ωq := hV_eq ▸ hi.1
        have hix : i ∈ support (xSeq p) := (Finset.mem_union.mp hiv).resolve_right hiq
        have hri : lsNegGrad A y (xSeq p) i = 0 :=
          restrict_eq_zero_iff.mp (hseq.restrict_lsNegGrad_support_eq_zero p) i hix
        simp [hi, hxSi, hiq, hri]
    · simp [hi]
  have htail_eq : ∀ j : ℕ,
      restrict (V \ S) (restrict Ωq (lsNegGrad A y (xSeq j))) =
        restrict (Ωq \ S) (lsNegGrad A y (xSeq j)) := by
    intro j; rw [restrict_restrict]; congr 1; ext i
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun ⟨⟨_, hiS⟩, hiq⟩ ↦ ⟨hiq, hiS⟩, fun ⟨hiq, hiS⟩ ↦ ⟨⟨hΩq_sub_V hiq, hiS⟩, hiq⟩⟩
  have hu_decomp : restrict (V \ S) (u - xS) =
      restrict (V \ S) (xSeq p - xS + lsNegGrad A y (xSeq p)) +
      ∑ j ∈ Finset.range p, β ^ (p - j) • restrict (Ωq \ S) (lsNegGrad A y (xSeq j)) := by
    have hsub_xS : restrict (V \ S) (u - xS) = restrict (V \ S) u := by
      ext i
      simp only [restrict_apply, Finset.mem_sdiff, PiLp.sub_apply]
      by_cases hi : i ∈ V ∧ i ∉ S
      · simp [hi, xS, restrict_apply]
      · simp [hi]
    rw [hsub_xS]
    dsimp only [u]
    rw [hr_split, restrict_add, restrict_add, restrict_add, ← add_assoc, ← restrict_add,
      hhead_eq, restrict_sum Ωq, restrict_sum (V \ S)]
    refine congr_arg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [restrict_smul, restrict_smul, htail_eq j]
  have hnorm_le : ‖restrict (V \ S) (u - xS)‖ ≤
      ‖restrict (V \ S) (xSeq p - xS + lsNegGrad A y (xSeq p))‖ +
      ∑ j ∈ Finset.range p,
        β ^ (p - j) * ‖restrict (Ωq \ S) (xSeq j - xS + lsNegGrad A y (xSeq j))‖ := by
    rw [hu_decomp]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hβ0 _)]
    exact mul_le_mul_of_nonneg_left
      (hseq.norm_restrict_lsNegGrad_le_of_disjoint x S disjoint_sdiff_self_left j)
      (pow_nonneg hβ0 _)
  have hrip_p := norm_restrict_candidate_sdiff_sub_add_lsNegGrad_le hy hseq p
  have hrip_tail : (∑ j ∈ Finset.range p,
      β ^ (p - j) * ‖restrict (Ωq \ S) (xSeq j - xS + lsNegGrad A y (xSeq j))‖) ≤
      ∑ j ∈ Finset.range p,
        β ^ (p - j) * (ric A (3 * k) * ‖xSeq j - xS‖ +
          Real.sqrt (1 + ric A (2 * k)) * ‖ν'‖) :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (norm_restrict_dynTop_sdiff_sub_add_lsNegGrad_le hy hseq r j) (pow_nonneg hβ0 _)
  have hsum_comb :
      (ric A (3 * k) * ‖xSeq p - xS‖ + Real.sqrt (1 + ric A (2 * k)) * ‖ν'‖) +
      (∑ j ∈ Finset.range p,
        β ^ (p - j) * (ric A (3 * k) * ‖xSeq j - xS‖ +
          Real.sqrt (1 + ric A (2 * k)) * ‖ν'‖)) =
      ric A (3 * k) * dtamMemorySum β xSeq xS p +
        (∑ j ∈ Finset.range (p + 1), β ^ (p - j)) *
          (Real.sqrt (1 + ric A (2 * k)) * ‖ν'‖) := by
    have hmerge : (∑ j ∈ Finset.range (p + 1),
        β ^ (p - j) * (ric A (3 * k) * ‖xSeq j - xS‖ +
          Real.sqrt (1 + ric A (2 * k)) * ‖ν'‖)) =
        (∑ j ∈ Finset.range p,
          β ^ (p - j) * (ric A (3 * k) * ‖xSeq j - xS‖ +
            Real.sqrt (1 + ric A (2 * k)) * ‖ν'‖)) +
        (ric A (3 * k) * ‖xSeq p - xS‖ + Real.sqrt (1 + ric A (2 * k)) * ‖ν'‖) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    rw [add_comm, ← hmerge, dtamMemorySum_def, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hgeom : (∑ j ∈ Finset.range (p + 1), β ^ (p - j)) *
      (Real.sqrt (1 + ric A (2 * k)) * ‖ν'‖) ≤
      Real.sqrt (1 + ric A (2 * k)) / (1 - β) * ‖ν'‖ := by
    have hmul := mul_le_mul_of_nonneg_right (sum_pow_le_inv_one_sub hβ0 hβ1 p)
      (mul_nonneg (Real.sqrt_nonneg (1 + ric A (2 * k))) (norm_nonneg ν'))
    linarith [show 1 / (1 - β) * (Real.sqrt (1 + ric A (2 * k)) * ‖ν'‖) =
      Real.sqrt (1 + ric A (2 * k)) / (1 - β) * ‖ν'‖ by ring]
  linarith [hnorm_le, hrip_p, hrip_tail, hsum_comb, hgeom]

end MemorySumBounds

/-! ### 3. Single-Step Projection-and-Thresholding Error Bound (Theorem 3.5, Part II) -/

section SingleStepBound

private lemma exists_subset_candidate_topMag {n k : ℕ} {V : Finset (Fin n)}
    (hkn : k ≤ n) (hkV : k < V.card) {u w : EuclideanSpace ℝ (Fin n)} (huV : support u ⊆ V) :
    ∃ S' : Finset (Fin n), S' ⊆ V ∧ S'.card = k ∧
      hardThresholdVec k (hadamard u w) = restrict S' (hadamard u w) ∧
      ‖restrict (topMagIndices k (hadamard u w)) (hadamard u w)‖ ≤
        ‖restrict S' (hadamard u w)‖ := by
  let L := topMagIndices k (hadamard u w)
  have hL_card : L.card = k := card_topMagIndices_eq_of_le hkn (hadamard u w)
  have hLV_le : (L ∩ V).card ≤ k := (Finset.card_le_card Finset.inter_subset_left).trans hL_card.le
  obtain ⟨T, hTV, hT_card⟩ :=
    Finset.exists_subset_card_eq (show k - (L ∩ V).card ≤ (V \ L).card by
      have h1 := Finset.card_sdiff_add_card_inter V L; rw [Finset.inter_comm V L] at h1; omega)
  let S' := (L ∩ V) ∪ T
  have hdisj : Disjoint (L ∩ V) T := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_sdiff.mp (hTV h2)).2 (Finset.mem_inter.mp h1).1
  have hS'_sub : S' ⊆ V :=
    Finset.union_subset Finset.inter_subset_right (hTV.trans Finset.sdiff_subset)
  have hS'_card : S'.card = k := by
    dsimp only [S']; rw [Finset.card_union_of_disjoint hdisj, hT_card]; omega
  have huw_V : support (hadamard u w) ⊆ V := (support_hadamard_subset_left u w).trans huV
  have hHT_eq : hardThresholdVec k (hadamard u w) = restrict S' (hadamard u w) := by
    rw [hardThresholdVec_def]; ext i; simp only [restrict_apply]
    change (if i ∈ L then (hadamard u w) i else 0) = if i ∈ S' then (hadamard u w) i else 0
    by_cases hiV : i ∈ V
    · by_cases hiL : i ∈ L
      · have hiS' : i ∈ S' := Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hiL, hiV⟩)
        simp only [hiL, hiS', ↓reduceIte]
      · by_cases hiS' : i ∈ S'
        · have hi0 : hadamard u w i = 0 := by
            by_contra hne
            have hlt : (support (hadamard u w)).card < k := by
              by_contra hge
              rw [not_lt] at hge
              have hsub : L ⊆ support (hadamard u w) :=
                topMagIndices_subset_support_of_le_card_support hge
              have hLV_eq : L ∩ V = L := Finset.inter_eq_left.mpr (hsub.trans huw_V)
              have hLS'_sub : L ⊆ S' := by rw [← hLV_eq]; exact Finset.subset_union_left
              have hLS'_eq : L = S' :=
                Finset.eq_of_subset_of_card_le hLS'_sub (by rw [hL_card, hS'_card])
              exact hiL (hLS'_eq ▸ hiS')
            have hval := congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i)
              (hardThresholdVec_eq_self_of_card_support_le hlt.le)
            simp only [hardThresholdVec_apply] at hval
            change (if i ∈ L then (hadamard u w) i else 0) = (hadamard u w) i at hval
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hiL] at hval; exact hne hval.symm
          simp only [hi0, ite_self]
        · simp only [hiL, hiS', ↓reduceIte]
    · have hi0 : hadamard u w i = 0 := by
        by_contra hne; exact hiV (huw_V (mem_support_iff.mpr hne))
      simp only [hi0, ite_self]
  refine ⟨S', hS'_sub, hS'_card, hHT_eq, ?_⟩
  rw [← hardThresholdVec_def, hHT_eq]

private lemma norm_sub_hardThresholdVec_le_of_eq_restrict {n k : ℕ}
    (u h : EuclideanSpace ℝ (Fin n)) {S S' : Finset (Fin n)}
    (hS_supp : support h ⊆ S) (hS_card : S.card ≤ k)
    (hHT : hardThresholdVec k u = restrict S' u)
    (hdom : ‖restrict (topMagIndices k u) u‖ ≤ ‖restrict S' u‖) :
    ‖h - hardThresholdVec k u‖ ≤
      ‖restrict (S ∪ S') (u - h)‖ + ‖restrict (S' \ S) (u - h)‖ := by
  let H := hardThresholdVec k u
  have hS'_supp : support H ⊆ S' := by
    rw [show H = restrict S' u from hHT, support_restrict]; exact Finset.inter_subset_right
  have hdisj : Disjoint S' (S \ S') := disjoint_sdiff_self_right
  have hunion : S' ∪ (S \ S') = S ∪ S' := by
    rw [Finset.union_sdiff_self_eq_union, Finset.union_comm]
  have hdiff_supp : support (h - H) ⊆ S' ∪ (S \ S') := by
    rw [hunion]; exact (support_sub_subset h H).trans (Finset.union_subset_union hS_supp hS'_supp)
  have hH_on_S' : restrict S' H = restrict S' u := by
    rw [show H = restrict S' u from hHT, restrict_idem]
  have hH_off_S' : restrict (S \ S') H = 0 := restrict_eq_zero_iff.mpr fun i hi ↦ by
    by_contra hne; exact (Finset.mem_sdiff.mp hi).2 (hS'_supp (mem_support_iff.mpr hne))
  have hh_off_S : restrict (S' \ S) h = 0 := restrict_eq_zero_iff.mpr fun i hi ↦ by
    by_contra hne; exact (Finset.mem_sdiff.mp hi).2 (hS_supp (mem_support_iff.mpr hne))
  have hu_sdiff_le : ‖restrict (S \ S') u‖ ≤ ‖restrict (S' \ S) (u - h)‖ := by
    have hle_sq : ‖restrict S u‖ ^ 2 ≤ ‖restrict S' u‖ ^ 2 :=
      (norm_sq_restrict_le_topMagIndices hS_card u).trans (pow_le_pow_left₀ (norm_nonneg _) hdom 2)
    have h₁ := norm_sq_restrict_union_disjoint (Finset.disjoint_sdiff_inter S S') u
    have h₂ := norm_sq_restrict_union_disjoint (Finset.disjoint_sdiff_inter S' S) u
    rw [Finset.sdiff_union_inter] at h₁ h₂; rw [Finset.inter_comm S' S] at h₂
    rw [restrict_sub, hh_off_S, sub_zero]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  have hh_sdiff_le : ‖restrict (S \ S') h‖ ≤
      ‖restrict (S \ S') (u - h)‖ + ‖restrict (S' \ S) (u - h)‖ := by
    rw [show restrict (S \ S') h = restrict (S \ S') u - restrict (S \ S') (u - h) by
      rw [← restrict_sub, sub_sub_cancel]]
    exact (norm_sub_le _ _).trans (by linarith [hu_sdiff_le])
  let a := ‖restrict S' (u - h)‖; let b := ‖restrict (S \ S') (u - h)‖
  let c := ‖restrict (S' \ S) (u - h)‖; let d := ‖restrict (S ∪ S') (u - h)‖
  have hab_eq_d : a ^ 2 + b ^ 2 = d ^ 2 := by
    have hpy := norm_sq_restrict_union_disjoint hdisj (u - h); rw [hunion] at hpy; exact hpy.symm
  have hb_le_d : b ≤ d :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg a])
  have hlhs_sq : ‖h - H‖ ^ 2 = a ^ 2 + ‖restrict (S \ S') h‖ ^ 2 := by
    rw [← restrict_eq_self_of_support_subset hdiff_supp,
      norm_sq_restrict_union_disjoint hdisj (h - H)]
    have h1 : restrict S' (h - H) = -restrict S' (u - h) := by
      rw [restrict_sub, hH_on_S', ← restrict_sub, ← restrict_neg, neg_sub]
    have h2 : restrict (S \ S') (h - H) = restrict (S \ S') h := by
      rw [restrict_sub, hH_off_S', sub_zero]
    dsimp only [a]; rw [h1, norm_neg, h2]
  change ‖h - H‖ ≤ d + c
  refine (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  calc ‖h - H‖ ^ 2 = a ^ 2 + ‖restrict (S \ S') h‖ ^ 2 := hlhs_sq
    _ ≤ a ^ 2 + (b + c) ^ 2 := add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hh_sdiff_le 2)
    _ = d ^ 2 + 2 * b * c + c ^ 2 := by rw [← hab_eq_d]; ring
    _ ≤ d ^ 2 + 2 * d * c + c ^ 2 := by nlinarith [norm_nonneg (restrict (S' \ S) (u - h))]
    _ = (d + c) ^ 2 := by ring

private lemma dtam_weight_min_le {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {y ν : EuclideanSpace ℝ (Fin m)}
    {x u w : EuclideanSpace ℝ (Fin n)} {V S' : Finset (Fin n)}
    (S : Finset (Fin n)) (hS_card : S.card ≤ k)
    (hy : y = A.toEuclideanLin x + ν) (huV : support u ⊆ V)
    (hS'_sub : S' ⊆ V) (hS'_card : S'.card = k)
    (hw : IsDTAMWeightMinimizer A y u V k w) :
    let xS := restrict S x
    let ν' := ν + A.toEuclideanLin (restrict Sᶜ x)
    ‖y - A.toEuclideanLin (hadamard u w)‖ ≤
      Real.sqrt (1 + ric A (2 * k)) *
        (‖restrict S (xS - u)‖ + ‖restrict (S' \ S) (xS - u)‖) + ‖ν'‖ := by
  dsimp only
  set xS := restrict S x
  set ν' := ν + A.toEuclideanLin (restrict Sᶜ x)
  have hy_xS : y = A.toEuclideanLin xS + ν' := by
    have hAx : A.toEuclideanLin x = A.toEuclideanLin xS + A.toEuclideanLin (restrict Sᶜ x) := by
      conv_lhs => rw [← restrict_add_restrict_compl S x]
      exact map_add _ _ _
    rw [hy, hAx]; dsimp only [ν']; abel
  have hS'_sub_union : S' ⊆ (V ∩ S) ∪ (S' \ S) := fun i hi ↦ by
    by_cases hiS : i ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hS'_sub hi, hiS⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, hiS⟩)
  have hdisj_VS : Disjoint (V ∩ S) (S' \ S) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hT_bound : k - (V ∩ S).card ≤ (S' \ S).card := by
    have hcard_le : k ≤ (V ∩ S).card + (S' \ S).card := by
      rw [← hS'_card, ← Finset.card_union_of_disjoint hdisj_VS]
      exact Finset.card_le_card hS'_sub_union
    exact Nat.sub_le_iff_le_add'.mpr hcard_le
  obtain ⟨T, hTS', hT_card⟩ := Finset.exists_subset_card_eq hT_bound
  let Ωhat := (V ∩ S) ∪ T
  have hdisj_T : Disjoint (V ∩ S) T := hdisj_VS.mono_right hTS'
  have hΩhat_sub : Ωhat ⊆ V :=
    Finset.union_subset Finset.inter_subset_left (hTS'.trans (Finset.sdiff_subset.trans hS'_sub))
  have hVS_le : (V ∩ S).card ≤ k :=
    (Finset.card_le_card Finset.inter_subset_right).trans hS_card
  have hΩhat_card : Ωhat.card = k := by
    dsimp only [Ωhat]; rw [Finset.card_union_of_disjoint hdisj_T, hT_card]; omega
  let wHat := indVec Ωhat
  have hy_opt : ‖y - A.toEuclideanLin (hadamard u w)‖ ≤
      ‖y - A.toEuclideanLin (hadamard u wHat)‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((isDTAMWeightMinimizer_iff.mp hw).2 wHat
        (indVec_mem_dtamSubspaceSimplex hΩhat_sub hΩhat_card))
  have hxS_uwHat : xS - hadamard u wHat = restrict S (xS - u) + restrict T (xS - u) := by
    ext i
    simp only [wHat, hadamard_indVec, Ωhat, restrict_apply, Finset.mem_union, Finset.mem_inter,
      PiLp.add_apply, PiLp.sub_apply]
    by_cases hiS : i ∈ S
    · have hiT : i ∉ T := fun h ↦ (Finset.mem_sdiff.mp (hTS' h)).2 hiS
      by_cases hiV : i ∈ V
      · simp [hiS, hiT, hiV, xS, restrict_apply]
      · have hui : u i = 0 := by by_contra hne; exact hiV (huV (mem_support_iff.mpr hne))
        simp [hiS, hiT, hiV, xS, restrict_apply, hui]
    · by_cases hiT : i ∈ T <;> simp [hiS, hiT, xS, restrict_apply]
  have hsupp_uwHat : (support (xS - hadamard u wHat)).card ≤ 2 * k := by
    have hsub : support (xS - hadamard u wHat) ⊆ S ∪ Ωhat :=
      (support_sub_subset xS (hadamard u wHat)).trans (Finset.union_subset_union
        ((support_restrict (Ω := S) (u := x)).le.trans Finset.inter_subset_right)
        (by dsimp only [wHat]; rw [hadamard_indVec]
            exact (support_restrict (Ω := Ωhat) (u := u)).le.trans Finset.inter_subset_right))
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  have hy_uwHat_le : ‖y - A.toEuclideanLin (hadamard u wHat)‖ ≤
      Real.sqrt (1 + ric A (2 * k)) *
        (‖restrict S (xS - u)‖ + ‖restrict (S' \ S) (xS - u)‖) + ‖ν'‖ := by
    have h1 : y - A.toEuclideanLin (hadamard u wHat) =
        A.toEuclideanLin (xS - hadamard u wHat) + ν' := by rw [hy_xS, map_sub]; abel
    have h2 : ‖xS - hadamard u wHat‖ ≤
        ‖restrict S (xS - u)‖ + ‖restrict (S' \ S) (xS - u)‖ := by
      rw [hxS_uwHat]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_restrict_mono hTS' _))
    calc ‖y - A.toEuclideanLin (hadamard u wHat)‖
        = ‖A.toEuclideanLin (xS - hadamard u wHat) + ν'‖ := by rw [h1]
      _ ≤ ‖A.toEuclideanLin (xS - hadamard u wHat)‖ + ‖ν'‖ := norm_add_le _ _
      _ ≤ Real.sqrt (1 + ric A (2 * k)) * ‖xS - hadamard u wHat‖ + ‖ν'‖ :=
          add_le_add (norm_toEuclideanLin_le_sqrt_one_add_ric A hsupp_uwHat) le_rfl
      _ ≤ Real.sqrt (1 + ric A (2 * k)) *
            (‖restrict S (xS - u)‖ + ‖restrict (S' \ S) (xS - u)‖) + ‖ν'‖ :=
          add_le_add (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)) le_rfl
  exact hy_opt.trans hy_uwHat_le

private lemma dtam_orthog_coeffs_combine {δ₁ δ₂ Δ₁ Δ₂ Δ ΔS νNorm : ℝ}
    (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ < 1) (hΔ : 0 ≤ Δ)
    (hpy : Δ₁ ^ 2 + Δ₂ ^ 2 = Δ ^ 2)
    {H_err err : ℝ}
    (hH_le : H_err ≤ Real.sqrt ((1 + δ₂) / (1 - δ₂)) * Δ₁ +
      (Real.sqrt ((1 + δ₂) / (1 - δ₂)) + 1) * Δ₂ +
      Real.sqrt ((1 + δ₂) / (1 - δ₂)) * ΔS + 2 / Real.sqrt (1 - δ₂) * νNorm)
    (herr_le : err ≤ 1 / Real.sqrt (1 - δ₂ ^ 2) * H_err +
      Real.sqrt (1 + δ₁) / (1 - δ₂) * νNorm) :
    err ≤ 1 / (1 - δ₂) * (Real.sqrt ((5 + δ₂) / (1 + δ₂)) * Δ + ΔS) +
      1 / (1 - δ₂) * (2 / Real.sqrt (1 + δ₂) + Real.sqrt (1 + δ₁)) * νNorm := by
  have hsub2 : 0 < 1 - δ₂ := sub_pos.mpr hδ₂1
  have hadd2 : 0 < 1 + δ₂ := by linarith
  have h1 : Real.sqrt (1 - δ₂) ≠ 0 := (Real.sqrt_pos.mpr hsub2).ne'
  have h2 : Real.sqrt (1 + δ₂) ≠ 0 := (Real.sqrt_pos.mpr hadd2).ne'
  have horth := dtam_orthog_split_le hδ₂0 hδ₂1 hΔ hpy
  have hH_le2 : H_err ≤ Real.sqrt ((5 + δ₂) / (1 - δ₂)) * Δ +
      Real.sqrt ((1 + δ₂) / (1 - δ₂)) * ΔS + 2 / Real.sqrt (1 - δ₂) * νNorm := by
    linarith [hH_le, horth]
  have hsq12 : Real.sqrt (1 - δ₂ ^ 2) = Real.sqrt (1 - δ₂) * Real.sqrt (1 + δ₂) := by
    rw [show 1 - δ₂ ^ 2 = (1 - δ₂) * (1 + δ₂) by ring, Real.sqrt_mul hsub2.le]
  have hprod_sqrt : 1 / Real.sqrt (1 - δ₂ ^ 2) * Real.sqrt ((5 + δ₂) / (1 - δ₂)) =
      1 / (1 - δ₂) * Real.sqrt ((5 + δ₂) / (1 + δ₂)) := by
    rw [Real.sqrt_div (by linarith), Real.sqrt_div (by linarith), hsq12]
    field_simp [hsub2.ne', h1, h2]; rw [Real.sq_sqrt hsub2.le]
  have hprod_a : 1 / Real.sqrt (1 - δ₂ ^ 2) * Real.sqrt ((1 + δ₂) / (1 - δ₂)) =
      1 / (1 - δ₂) := by
    rw [Real.sqrt_div (by linarith), hsq12]
    field_simp [hsub2.ne', h1, h2]; rw [Real.sq_sqrt hsub2.le]
  have hprod_2 : 1 / Real.sqrt (1 - δ₂ ^ 2) * (2 / Real.sqrt (1 - δ₂)) =
      1 / (1 - δ₂) * (2 / Real.sqrt (1 + δ₂)) := by
    rw [hsq12]; field_simp [hsub2.ne', h1, h2]; rw [Real.sq_sqrt hsub2.le]
  have hfinal :
      1 / Real.sqrt (1 - δ₂ ^ 2) * (Real.sqrt ((5 + δ₂) / (1 - δ₂)) * Δ +
        Real.sqrt ((1 + δ₂) / (1 - δ₂)) * ΔS + 2 / Real.sqrt (1 - δ₂) * νNorm) +
      Real.sqrt (1 + δ₁) / (1 - δ₂) * νNorm =
      1 / (1 - δ₂) * (Real.sqrt ((5 + δ₂) / (1 + δ₂)) * Δ + ΔS) +
      1 / (1 - δ₂) * (2 / Real.sqrt (1 + δ₂) + Real.sqrt (1 + δ₁)) * νNorm := by
    linear_combination Δ * hprod_sqrt + ΔS * hprod_a + νNorm * hprod_2
  calc err
      ≤ 1 / Real.sqrt (1 - δ₂ ^ 2) * H_err + Real.sqrt (1 + δ₁) / (1 - δ₂) * νNorm := herr_le
    _ ≤ 1 / Real.sqrt (1 - δ₂ ^ 2) * (Real.sqrt ((5 + δ₂) / (1 - δ₂)) * Δ +
          Real.sqrt ((1 + δ₂) / (1 - δ₂)) * ΔS + 2 / Real.sqrt (1 - δ₂) * νNorm) +
        Real.sqrt (1 + δ₁) / (1 - δ₂) * νNorm :=
      add_le_add (mul_le_mul_of_nonneg_left hH_le2 (one_div_nonneg.mpr (Real.sqrt_nonneg _))) le_rfl
    _ = 1 / (1 - δ₂) * (Real.sqrt ((5 + δ₂) / (1 + δ₂)) * Δ + ΔS) +
        1 / (1 - δ₂) * (2 / Real.sqrt (1 + δ₂) + Real.sqrt (1 + δ₁)) * νNorm := hfinal

private lemma dtam_hardThresh_combine_real {δ₂ H_err u_SS' u_S'S t1 t2 t3 t4 : ℝ}
    (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ < 1) (hHT : H_err ≤ u_SS' + u_S'S) (hS'S : u_S'S ≤ t3)
    (hSS' : Real.sqrt (1 - δ₂) * u_SS' ≤
      Real.sqrt (1 + δ₂) * t1 + Real.sqrt (1 + δ₂) * (t2 + t3) + 2 * t4) :
    let a := Real.sqrt ((1 + δ₂) / (1 - δ₂))
    H_err ≤ a * t1 + (a + 1) * t3 + a * t2 + 2 / Real.sqrt (1 - δ₂) * t4 := by
  dsimp only
  have hsub2 : 0 < 1 - δ₂ := sub_pos.mpr hδ₂1
  have hsqrt : 0 < Real.sqrt (1 - δ₂) := Real.sqrt_pos.mpr hsub2
  have ha_eq : Real.sqrt (1 + δ₂) / Real.sqrt (1 - δ₂) = Real.sqrt ((1 + δ₂) / (1 - δ₂)) :=
    (Real.sqrt_div (by linarith) (1 - δ₂)).symm
  have hdiv := (div_le_div_iff_of_pos_right hsqrt).mpr hSS'
  rw [mul_div_cancel_left₀ _ hsqrt.ne'] at hdiv
  have hrhs : (Real.sqrt (1 + δ₂) * t1 + Real.sqrt (1 + δ₂) * (t2 + t3) + 2 * t4) /
        Real.sqrt (1 - δ₂) =
      Real.sqrt ((1 + δ₂) / (1 - δ₂)) * t1 + Real.sqrt ((1 + δ₂) / (1 - δ₂)) * (t2 + t3) +
        2 / Real.sqrt (1 - δ₂) * t4 := by
    rw [← ha_eq]; ring
  rw [hrhs] at hdiv
  linarith

private lemma dtam_step_uw_restrict_le {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {y ν : EuclideanSpace ℝ (Fin m)}
    {x u : EuclideanSpace ℝ (Fin n)} (w : EuclideanSpace ℝ (Fin n)) {V : Finset (Fin n)}
    (S S' : Finset (Fin n)) (hS_card : S.card ≤ k) (hS'_card : S'.card ≤ k)
    (hy : y = A.toEuclideanLin x + ν) (hV_card : V.card ≤ 2 * k) (huV : support u ⊆ V)
    (hrip : ric A (2 * k) < 1) :
    let xS := restrict S x
    let ν' := ν + A.toEuclideanLin (restrict Sᶜ x)
    let δ₂ := ric A (2 * k)
    Real.sqrt (1 - δ₂) * ‖restrict (S ∪ S') (xS - hadamard u w)‖ ≤
      ‖y - A.toEuclideanLin (hadamard u w)‖ +
        Real.sqrt (1 + δ₂) * ‖restrict (V \ (S ∪ S')) (xS - hadamard u w)‖ + ‖ν'‖ := by
  dsimp only
  set xS := restrict S x; set ν' := ν + A.toEuclideanLin (restrict Sᶜ x)
  set δ₂ := ric A (2 * k)
  have hy_xS : y = A.toEuclideanLin xS + ν' := by
    have hAx : A.toEuclideanLin x = A.toEuclideanLin xS + A.toEuclideanLin (restrict Sᶜ x) := by
      conv_lhs => rw [← restrict_add_restrict_compl S x]
      exact map_add _ _ _
    rw [hy, hAx]; dsimp only [ν']; abel
  have huw_V : support (hadamard u w) ⊆ V := (support_hadamard_subset_left u w).trans huV
  have hdecomp_uw : xS - hadamard u w =
      restrict (S ∪ S') (xS - hadamard u w) + restrict (V \ (S ∪ S')) (xS - hadamard u w) := by
    ext i
    simp only [restrict_apply, Finset.mem_sdiff, PiLp.add_apply, PiLp.sub_apply]
    by_cases hi : i ∈ S ∪ S'
    · simp only [hi, not_true_eq_false, and_false, ↓reduceIte, add_zero]
    · by_cases hiV : i ∈ V
      · simp only [hi, hiV, not_false_eq_true, and_self, ↓reduceIte, zero_add]
      · have hiS : i ∉ S := fun h ↦ hi (Finset.mem_union_left _ h)
        have huwi : hadamard u w i = 0 := by
          by_contra hne; exact hiV (huw_V (mem_support_iff.mpr hne))
        have hxSi : xS i = 0 := by simp only [xS, restrict_apply, hiS, ↓reduceIte]
        simp only [hi, hiV, false_and, ↓reduceIte, hxSi, huwi, sub_self, add_zero]
  have hcard_SS' : (S ∪ S').card ≤ 2 * k := (Finset.card_union_le _ _).trans (by omega)
  have hcard_Vsdiff : (V \ (S ∪ S')).card ≤ 2 * k :=
    (Finset.card_le_card Finset.sdiff_subset).trans hV_card
  have hrip_low := sqrt_one_sub_ric_mul_norm_le hrip.le
    ((Finset.card_le_card (support_restrict (Ω := S ∪ S') (u := xS - hadamard u w)).le).trans
      ((Finset.card_le_card Finset.inter_subset_right).trans hcard_SS'))
  have hrip_high := norm_toEuclideanLin_le_sqrt_one_add_ric A
    ((Finset.card_le_card (support_restrict (Ω := V \ (S ∪ S')) (u := xS - hadamard u w)).le).trans
      ((Finset.card_le_card Finset.inter_subset_right).trans hcard_Vsdiff))
  have hmap : A.toEuclideanLin (xS - hadamard u w) =
      A.toEuclideanLin (restrict (S ∪ S') (xS - hadamard u w)) +
        A.toEuclideanLin (restrict (V \ (S ∪ S')) (xS - hadamard u w)) := by
    rw [← map_add]; exact congrArg A.toEuclideanLin hdecomp_uw
  have h1 : A.toEuclideanLin (restrict (S ∪ S') (xS - hadamard u w)) =
      (y - A.toEuclideanLin (hadamard u w)) -
        A.toEuclideanLin (restrict (V \ (S ∪ S')) (xS - hadamard u w)) - ν' := by
    rw [hy_xS, add_sub_right_comm, ← map_sub, hmap]; abel
  have h2 : ‖A.toEuclideanLin (restrict (S ∪ S') (xS - hadamard u w))‖ ≤
      ‖y - A.toEuclideanLin (hadamard u w)‖ +
        ‖A.toEuclideanLin (restrict (V \ (S ∪ S')) (xS - hadamard u w))‖ + ‖ν'‖ := by
    rw [h1]; exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  calc Real.sqrt (1 - δ₂) * ‖restrict (S ∪ S') (xS - hadamard u w)‖
      ≤ ‖A.toEuclideanLin (restrict (S ∪ S') (xS - hadamard u w))‖ := hrip_low
    _ ≤ ‖y - A.toEuclideanLin (hadamard u w)‖ +
          ‖A.toEuclideanLin (restrict (V \ (S ∪ S')) (xS - hadamard u w))‖ + ‖ν'‖ := h2
    _ ≤ ‖y - A.toEuclideanLin (hadamard u w)‖ +
          Real.sqrt (1 + δ₂) * ‖restrict (V \ (S ∪ S')) (xS - hadamard u w)‖ + ‖ν'‖ :=
        add_le_add (add_le_add le_rfl hrip_high) le_rfl

private lemma norm_restrict_sub_hadamard_le_of_disjoint {n : ℕ}
    {S W : Finset (Fin n)} (hdisj : Disjoint W S)
    (x u w : EuclideanSpace ℝ (Fin n)) (hw : ∀ i : Fin n, 0 ≤ w i ∧ w i ≤ 1) :
    ‖restrict W (restrict S x - hadamard u w)‖ ≤ ‖restrict W (restrict S x - u)‖ := by
  have heq : restrict W (restrict S x - hadamard u w) =
      restrict W (hadamard (restrict S x - u) w) := by
    ext i
    simp only [restrict_apply, PiLp.sub_apply, hadamard_apply]
    by_cases hiW : i ∈ W
    · have hiS : i ∉ S := Finset.disjoint_left.mp hdisj hiW
      simp only [hiW, hiS, ↓reduceIte, zero_sub, neg_mul]
    · simp only [hiW, ↓reduceIte]
  rw [heq]; exact norm_restrict_hadamard_le_of_unit_bounds _ _ hw

private lemma dtam_step_hardThresh_scalar {δ₂ H_err u_SS' u_S'S y_err r_V r_S r_S' ν_norm : ℝ}
    (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ < 1) (hHT : H_err ≤ u_SS' + u_S'S)
    (hsub : Real.sqrt (1 - δ₂) * u_SS' ≤ y_err + Real.sqrt (1 + δ₂) * r_V + ν_norm)
    (hopt : y_err ≤ Real.sqrt (1 + δ₂) * (r_S + r_S') + ν_norm) (hS'S : u_S'S ≤ r_S') :
    H_err ≤
      Real.sqrt ((1 + δ₂) / (1 - δ₂)) * r_V +
      (Real.sqrt ((1 + δ₂) / (1 - δ₂)) + 1) * r_S' +
      Real.sqrt ((1 + δ₂) / (1 - δ₂)) * r_S + 2 / Real.sqrt (1 - δ₂) * ν_norm :=
  dtam_hardThresh_combine_real hδ₂0 hδ₂1 hHT hS'S (by linarith [hsub, hopt])

private lemma dtam_step_hardThresh_sub_le {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {y ν : EuclideanSpace ℝ (Fin m)}
    {x u w : EuclideanSpace ℝ (Fin n)} {V : Finset (Fin n)}
    (S S' : Finset (Fin n)) (hS_card : S.card ≤ k) (hS'_sub : S' ⊆ V) (hS'_card : S'.card = k)
    (hy : y = A.toEuclideanLin x + ν) (hV_card : V.card ≤ 2 * k) (huV : support u ⊆ V)
    (hrip : ric A (2 * k) < 1) (hw : IsDTAMWeightMinimizer A y u V k w)
    (hHT_eq : hardThresholdVec k (hadamard u w) = restrict S' (hadamard u w))
    (hdom : ‖restrict (topMagIndices k (hadamard u w)) (hadamard u w)‖ ≤
      ‖restrict S' (hadamard u w)‖) :
    ‖restrict S x - hardThresholdVec k (hadamard u w)‖ ≤
      Real.sqrt ((1 + ric A (2 * k)) / (1 - ric A (2 * k))) *
        ‖restrict (V \ (S ∪ S')) (restrict S x - u)‖ +
      (Real.sqrt ((1 + ric A (2 * k)) / (1 - ric A (2 * k))) + 1) *
        ‖restrict (S' \ S) (restrict S x - u)‖ +
      Real.sqrt ((1 + ric A (2 * k)) / (1 - ric A (2 * k))) *
        ‖restrict S (restrict S x - u)‖ +
      2 / Real.sqrt (1 - ric A (2 * k)) * ‖ν + A.toEuclideanLin (restrict Sᶜ x)‖ := by
  have hHT_le := norm_sub_hardThresholdVec_le_of_eq_restrict (hadamard u w) (restrict S x)
    ((support_restrict (Ω := S) (u := x)).le.trans Finset.inter_subset_right)
    hS_card hHT_eq hdom
  have hrev_SS' : ‖restrict (S ∪ S') (hadamard u w - restrict S x)‖ =
      ‖restrict (S ∪ S') (restrict S x - hadamard u w)‖ := by
    rw [← norm_neg, ← restrict_neg, neg_sub]
  rw [hrev_SS'] at hHT_le
  have hy_sub_uw_ge := dtam_step_uw_restrict_le w S S' hS_card hS'_card.le hy hV_card huV hrip
  dsimp only at hy_sub_uw_ge
  have hw_box := (mem_dtamSubspaceSimplex_iff.mp (isDTAMWeightMinimizer_iff.mp hw).1).2.2
  have hhad_sdiff1 : ‖restrict (V \ (S ∪ S')) (restrict S x - hadamard u w)‖ ≤
      ‖restrict (V \ (S ∪ S')) (restrict S x - u)‖ :=
    norm_restrict_sub_hadamard_le_of_disjoint
      (Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_left _ h2)) x u w hw_box
  have hhad_sdiff2 : ‖restrict (S' \ S) (hadamard u w - restrict S x)‖ ≤
      ‖restrict (S' \ S) (restrict S x - u)‖ := by
    rw [← norm_neg, ← restrict_neg, neg_sub]
    exact norm_restrict_sub_hadamard_le_of_disjoint disjoint_sdiff_self_left x u w hw_box
  have hy_opt := dtam_weight_min_le S hS_card hy huV hS'_sub hS'_card hw
  dsimp only at hy_opt
  have hy_sub' : Real.sqrt (1 - ric A (2 * k)) *
        ‖restrict (S ∪ S') (restrict S x - hadamard u w)‖ ≤
      ‖y - A.toEuclideanLin (hadamard u w)‖ +
        Real.sqrt (1 + ric A (2 * k)) * ‖restrict (V \ (S ∪ S')) (restrict S x - u)‖ +
        ‖ν + A.toEuclideanLin (restrict Sᶜ x)‖ :=
    hy_sub_uw_ge.trans (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hhad_sdiff1 (Real.sqrt_nonneg _))) le_rfl)
  exact dtam_step_hardThresh_scalar (ric_nonneg A (2 * k)) hrip hHT_le hy_sub' hy_opt hhad_sdiff2

private lemma dtam_step_norm_sub_case1_aux {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {y ν : EuclideanSpace ℝ (Fin m)}
    {x u w xNext : EuclideanSpace ℝ (Fin n)} {V : Finset (Fin n)}
    (S L : Finset (Fin n)) (hS_card : S.card ≤ k)
    (hHT_sub_L : support (hardThresholdVec k (hadamard u w)) ⊆ L)
    (hy : y = A.toEuclideanLin x + ν) (hkn : k ≤ n) (hkV : k < V.card)
    (hV_card : V.card ≤ 2 * k) (huV : support u ⊆ V)
    (hrip : ric A (2 * k) < 1) (hw : IsDTAMWeightMinimizer A y u V k w)
    (hpurs : ‖xNext - restrict S x‖ ≤
      1 / Real.sqrt (1 - ric A (2 * k) ^ 2) * ‖restrict Lᶜ (restrict S x)‖ +
      Real.sqrt (1 + ric A k) / (1 - ric A (2 * k)) *
        ‖ν + A.toEuclideanLin (restrict Sᶜ x)‖) :
    let xS := restrict S x; let ν' := ν + A.toEuclideanLin (restrict Sᶜ x)
    ‖xNext - xS‖ ≤
      1 / (1 - ric A (2 * k)) *
        (Real.sqrt ((5 + ric A (2 * k)) / (1 + ric A (2 * k))) *
          ‖restrict (V \ S) (u - xS)‖ + ‖restrict S (u - xS)‖) +
      1 / (1 - ric A (2 * k)) *
        (2 / Real.sqrt (1 + ric A (2 * k)) + Real.sqrt (1 + ric A k)) * ‖ν'‖ := by
  dsimp only
  have hcompl_le : ‖restrict Lᶜ (restrict S x)‖ ≤
      ‖restrict S x - hardThresholdVec k (hadamard u w)‖ := by
    have h0 : restrict Lᶜ (hardThresholdVec k (hadamard u w)) = 0 :=
      restrict_eq_zero_iff.mpr fun i hi ↦ by
        by_contra hne; exact (Finset.mem_compl.mp hi) (hHT_sub_L (mem_support_iff.mpr hne))
    have heq : restrict Lᶜ (restrict S x) =
        restrict Lᶜ (restrict S x - hardThresholdVec k (hadamard u w)) := by
      rw [restrict_sub, h0, sub_zero]
    rw [heq]; exact norm_restrict_le _ _
  have hxNext_le : ‖xNext - restrict S x‖ ≤
      1 / Real.sqrt (1 - ric A (2 * k) ^ 2) *
        ‖restrict S x - hardThresholdVec k (hadamard u w)‖ +
      Real.sqrt (1 + ric A k) / (1 - ric A (2 * k)) *
        ‖ν + A.toEuclideanLin (restrict Sᶜ x)‖ :=
    hpurs.trans (add_le_add
      (mul_le_mul_of_nonneg_left hcompl_le (one_div_nonneg.mpr (Real.sqrt_nonneg _))) le_rfl)
  obtain ⟨S', hS'_sub, hS'_card, hHT_eq, hdom⟩ := exists_subset_candidate_topMag hkn hkV huV
  have hH_bound := dtam_step_hardThresh_sub_le S S' hS_card hS'_sub hS'_card hy hV_card huV
    hrip hw hHT_eq hdom
  have hpy_V : ‖restrict (V \ (S ∪ S')) (restrict S x - u)‖ ^ 2 +
      ‖restrict (S' \ S) (restrict S x - u)‖ ^ 2 =
      ‖restrict (V \ S) (u - restrict S x)‖ ^ 2 := by
    have hunion_V : (V \ (S ∪ S')) ∪ (S' \ S) = V \ S := by
      ext i; simp only [Finset.mem_union, Finset.mem_sdiff]
      exact ⟨fun h ↦ h.elim (fun ⟨hiV, hi⟩ ↦ ⟨hiV, fun hiS ↦ hi (Or.inl hiS)⟩)
        (fun ⟨hiS', hiS⟩ ↦ ⟨hS'_sub hiS', hiS⟩),
        fun ⟨hiV, hiS⟩ ↦ by
          by_cases hiS' : i ∈ S'
          · exact Or.inr ⟨hiS', hiS⟩
          · exact Or.inl ⟨hiV, fun h ↦ h.elim hiS hiS'⟩⟩
    have hdisj_V : Disjoint (V \ (S ∪ S')) (S' \ S) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp h2).1)
    have h := norm_sq_restrict_union_disjoint hdisj_V (restrict S x - u)
    rw [hunion_V] at h
    have hrev : ‖restrict (V \ S) (restrict S x - u)‖ = ‖restrict (V \ S) (u - restrict S x)‖ := by
      rw [← norm_neg, ← restrict_neg, neg_sub]
    rw [hrev] at h; exact h.symm
  have hnorm_rev2 : ‖restrict S (restrict S x - u)‖ = ‖restrict S (u - restrict S x)‖ := by
    rw [← norm_neg, ← restrict_neg, neg_sub]
  rw [hnorm_rev2] at hH_bound
  exact dtam_orthog_coeffs_combine (δ₁ := ric A k) (δ₂ := ric A (2 * k))
    (Δ₁ := ‖restrict (V \ (S ∪ S')) (restrict S x - u)‖)
    (Δ₂ := ‖restrict (S' \ S) (restrict S x - u)‖) (Δ := ‖restrict (V \ S) (u - restrict S x)‖)
    (ΔS := ‖restrict S (u - restrict S x)‖) (νNorm := ‖ν + A.toEuclideanLin (restrict Sᶜ x)‖)
    (H_err := ‖restrict S x - hardThresholdVec k (hadamard u w)‖) (err := ‖xNext - restrict S x‖)
    (ric_nonneg A (2 * k)) hrip (norm_nonneg _) hpy_V hH_bound hxNext_le

private lemma dtam_step_norm_sub_case2 {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {y ν : EuclideanSpace ℝ (Fin m)}
    {x u xNext : EuclideanSpace ℝ (Fin n)} {V : Finset (Fin n)}
    (hy : y = A.toEuclideanLin x + ν) (hV_le : V.card ≤ k) (huV : support u ⊆ V)
    (hrip : ric A (2 * k) < 1) (hls : IsSupportLSMinimizer A y V xNext) :
    let S := topMagIndices k x
    let xS := restrict S x
    let ν' := ν + A.toEuclideanLin (restrict Sᶜ x)
    ‖xNext - xS‖ ≤
      1 / (1 - ric A (2 * k)) *
        (Real.sqrt ((5 + ric A (2 * k)) / (1 + ric A (2 * k))) *
          ‖restrict (V \ S) (u - xS)‖ + ‖restrict S (u - xS)‖) +
      1 / (1 - ric A (2 * k)) *
        (2 / Real.sqrt (1 + ric A (2 * k)) + Real.sqrt (1 + ric A k)) * ‖ν'‖ := by
  dsimp only
  set S := topMagIndices k x; set xS := restrict S x
  set ν' := ν + A.toEuclideanLin (restrict Sᶜ x); set δ₂ := ric A (2 * k)
  have hδ₂0 : 0 ≤ δ₂ := ric_nonneg A (2 * k)
  have hsub2 : 0 < 1 - δ₂ := sub_pos.mpr hrip
  have h1δ₂2 : 0 < 1 - δ₂ ^ 2 := by nlinarith
  have hpurs := hls.norm_sub_restrict_topMagIndices_le hy hV_le hrip
  have hcompl_le : ‖restrict Vᶜ xS‖ ≤ ‖restrict S (u - xS)‖ := by
    have heq : restrict Vᶜ xS = -restrict (S \ V) (u - xS) := by
      ext i
      simp only [restrict_apply, Finset.mem_compl, Finset.mem_sdiff, PiLp.neg_apply, PiLp.sub_apply]
      by_cases hiV : i ∈ V <;> by_cases hiS : i ∈ S
      · simp only [hiV, hiS, not_true_eq_false, true_and, ↓reduceIte, neg_zero]
      · simp only [hiV, hiS, not_true_eq_false, false_and, ↓reduceIte, neg_zero]
      · have hui : u i = 0 := by by_contra hne; exact hiV (huV (mem_support_iff.mpr hne))
        simp only [hiV, hiS, not_false_eq_true, and_self, ↓reduceIte, hui, zero_sub, neg_neg]
      · have hxSi : xS i = 0 := by simp only [xS, restrict_apply, hiS, ↓reduceIte]
        simp only [hiV, hiS, hxSi, not_false_eq_true, false_and, ↓reduceIte, neg_zero]
    rw [heq, norm_neg]; exact norm_restrict_mono Finset.sdiff_subset _
  have hcoeff1 : 1 / Real.sqrt (1 - δ₂ ^ 2) ≤ 1 / (1 - δ₂) := by
    have hle : 1 - δ₂ ≤ Real.sqrt (1 - δ₂ ^ 2) := by
      rw [← Real.sqrt_sq hsub2.le]; exact Real.sqrt_le_sqrt (by nlinarith)
    exact one_div_le_one_div_of_le hsub2 hle
  have hnonneg1 : 0 ≤ 1 / (1 - δ₂) *
      (Real.sqrt ((5 + δ₂) / (1 + δ₂)) * ‖restrict (V \ S) (u - xS)‖) := by positivity
  have hnonneg2 : 0 ≤ 1 / (1 - δ₂) * (2 / Real.sqrt (1 + δ₂)) * ‖ν'‖ := by
    have : 0 < Real.sqrt (1 + δ₂) := Real.sqrt_pos.mpr (by linarith); positivity
  have h1 : 1 / Real.sqrt (1 - δ₂ ^ 2) * ‖restrict Vᶜ xS‖ ≤ 1 / (1 - δ₂) * ‖restrict S (u - xS)‖ :=
    (mul_le_mul_of_nonneg_left hcompl_le (one_div_nonneg.mpr (Real.sqrt_nonneg _))).trans
      (mul_le_mul_of_nonneg_right hcoeff1 (norm_nonneg _))
  have hid :
      1 / (1 - δ₂) * (Real.sqrt ((5 + δ₂) / (1 + δ₂)) * ‖restrict (V \ S) (u - xS)‖ +
        ‖restrict S (u - xS)‖) +
      1 / (1 - δ₂) * (2 / Real.sqrt (1 + δ₂) + Real.sqrt (1 + ric A k)) * ‖ν'‖ =
      1 / (1 - δ₂) * (Real.sqrt ((5 + δ₂) / (1 + δ₂)) * ‖restrict (V \ S) (u - xS)‖) +
      1 / (1 - δ₂) * ‖restrict S (u - xS)‖ +
      1 / (1 - δ₂) * (2 / Real.sqrt (1 + δ₂)) * ‖ν'‖ +
      Real.sqrt (1 + ric A k) / (1 - δ₂) * ‖ν'‖ := by ring
  linarith [hpurs, h1, hnonneg1, hnonneg2, hid]

/-- Single-step DTAM projection-and-thresholding error bound (Eq. (3.29) `\label{xp1-x-1}`):
under $\delta_{2k}(A) < 1$ and $k \le n$, every DTAM step satisfies
$\|x^{p+1} - x_S\|_2 \le \frac{1}{1 - \delta_{2k}}\bigl(\sqrt{\frac{5 + \delta_{2k}}
{1 + \delta_{2k}}}\|(u^p - x_S)_{V^p \setminus S}\|_2 + \|(u^p - x_S)_S\|_2\bigr) +
\frac{1}{1 - \delta_{2k}}\bigl(\frac{2}{\sqrt{1 + \delta_{2k}}} + \sqrt{1 + \delta_k}\bigr)
\|\nu'\|_2$. -/
theorem dtam_step_norm_sub_le {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {y ν : EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hy : y = A.toEuclideanLin x + ν)
    (hkn : k ≤ n) (hrip : ric A (2 * k) < 1)
    {f : EuclideanSpace ℝ (Fin k) → ℝ} {γ β : ℝ}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hseq : IsDTAMSeq A y k f γ β xSeq) (p : ℕ) :
    let S := topMagIndices k x
    let V := dtamCandidateSupport k f γ (xSeq p) (dtamSearchDir A y β xSeq p)
    ‖xSeq (p + 1) - restrict S x‖ ≤
      1 / (1 - ric A (2 * k)) *
        (Real.sqrt ((5 + ric A (2 * k)) / (1 + ric A (2 * k))) *
          ‖restrict (V \ S) (dtamIterUpdate A y f γ β xSeq p - restrict S x)‖ +
          ‖restrict S (dtamIterUpdate A y f γ β xSeq p - restrict S x)‖) +
      1 / (1 - ric A (2 * k)) *
        (2 / Real.sqrt (1 + ric A (2 * k)) + Real.sqrt (1 + ric A k)) *
          ‖ν + A.toEuclideanLin (restrict Sᶜ x)‖ := by
  dsimp only
  rw [dtamIterUpdate_def]
  dsimp only
  set r := dtamSearchDir A y β xSeq p
  set q := dtamDynamicIndex f γ r
  set u := xSeq p + restrict (topMagIndices q r) r
  set V := dtamCandidateSupport k f γ (xSeq p) r
  have hV_eq : V = support (xSeq p) ∪ topMagIndices q r :=
    dtamCandidateSupport_def k f γ (xSeq p) r
  have huV : support u ⊆ V := by
    rw [hV_eq]; exact (support_add_subset _ _).trans (Finset.union_subset_union_right
      ((support_restrict (Ω := topMagIndices q r) (u := r)).le.trans Finset.inter_subset_right))
  have hstep := (isDTAMSeq_iff.mp hseq).2 p
  rw [isDTAMStep_iff] at hstep; dsimp only at hstep; rw [← hV_eq] at hstep
  rcases hstep with ⟨hV_le, hls⟩ | ⟨hkV, w, hw, hls⟩
  · exact dtam_step_norm_sub_case2 hy hV_le huV hrip hls
  · exact dtam_step_norm_sub_case1_aux (topMagIndices k x) (topMagIndices k (hadamard u w))
      (card_topMagIndices_le k x) (support_hardThresholdVec_subset k (hadamard u w))
      hy hkn hkV (card_dtamCandidateSupport_le f γ (hseq.card_support_le p)) huV hrip hw
      (hls.norm_sub_restrict_topMagIndices_le hy (card_topMagIndices_le k (hadamard u w)) hrip)

end SingleStepBound

/-! ### 4. Main Convergence Error Bound and Corollaries (Theorem 3.5, Remarks 3.6 and 3.8) -/
section MainTheoremAndRemarks

/-- Theorem 3.5: under a dynamic index rule satisfying
$\|r_{\Omega_q}\|_2 \ge g \|r_{\Omega_k}\|_2$ ($0 < g \le 1$), restricted-isometry condition
$\delta_{3k}(A) < \delta(g)$, and forgetting factor
$0 \le \beta < \frac{2\tilde{\varrho}}{\delta_{2k} +
\sqrt{\delta_{2k}^2 + 4\tilde{\varrho}(1 - \delta_{2k})}} - \tilde{\varrho}$,
every DTAM iterate sequence satisfies
$\|x^p - x_S\|_2 \le \varrho^p \|x^0 - x_S\|_2 + \frac{C_\beta}{1 - \varrho} \|\nu'\|_2$
for all $p \ge 0$. -/
theorem dtam_error_bound {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {y ν : EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hy : y = A.toEuclideanLin x + ν)
    (hkn : k ≤ n)
    {f : EuclideanSpace ℝ (Fin k) → ℝ} {γ g β : ℝ}
    (hg_pos : 0 < g) (hg_le : g ≤ 1)
    (hf : SatisfiesSelectionRatioBound (n := n) f γ g)
    (hrip : ric A (3 * k) < dtamDelta g)
    (hβ0 : 0 ≤ β)
    (hβ_lt : β < dtamBetaBound (ric A (2 * k))
      (dtamRhoTilde (ric A (2 * k)) (ric A (3 * k)) g))
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hseq : IsDTAMSeq A y k f γ β xSeq)
    (p : ℕ) :
    let S := topMagIndices k x
    let xS := restrict S x
    let ν' := ν + A.toEuclideanLin (restrict Sᶜ x)
    let ρTilde := dtamRhoTilde (ric A (2 * k)) (ric A (3 * k)) g
    let ρ := dtamRho (ric A (2 * k)) ρTilde β
    let Cβ := dtamNoiseConst (ric A k) (ric A (2 * k)) g β
    ‖xSeq p - xS‖ ≤ ρ ^ p * ‖xSeq 0 - xS‖ + Cβ / (1 - ρ) * ‖ν'‖ := by
  dsimp only
  set S := topMagIndices k x
  set xS := restrict S x
  set ν' := ν + A.toEuclideanLin (restrict Sᶜ x)
  set δ₁ := ric A k; set δ₂ := ric A (2 * k); set δ₃ := ric A (3 * k)
  set ρTilde := dtamRhoTilde δ₂ δ₃ g; set ρ := dtamRho δ₂ ρTilde β
  set Cβ := dtamNoiseConst δ₁ δ₂ g β
  have hδ₁0 : 0 ≤ δ₁ := ric_nonneg A k
  have hδ₂0 : 0 ≤ δ₂ := ric_nonneg A (2 * k)
  have hδ₁₂ : δ₁ ≤ δ₂ := ric_mono A (by omega)
  have hδ₂₃ : δ₂ ≤ δ₃ := ric_mono A (by omega)
  have hδ₃1 : δ₃ < 1 := hrip.trans (dtamDelta_lt_one hg_pos hg_le)
  have hδ₂1 : δ₂ < 1 := lt_of_le_of_lt hδ₂₃ hδ₃1
  have hsub2 : 0 < 1 - δ₂ := sub_pos.mpr hδ₂1
  have hρTilde0 : 0 ≤ ρTilde := dtamRhoTilde_nonneg g hδ₂1 (hδ₂0.trans hδ₂₃)
  have hρTilde_pos : 0 < ρTilde := pos_of_lt_dtamBetaBound hρTilde0 hβ0 hβ_lt
  have hβρ : β < ρ := lt_dtamRho hδ₂1 hρTilde0 hβ0 hβ_lt
  have hρ0 : 0 ≤ ρ := (lt_of_le_of_lt hβ0 hβρ).le
  have hρ1 : ρ < 1 := dtamRho_lt_one hδ₂0 hδ₂1 hρTilde0 hβ0 hβ_lt
  have hβ1 : β < 1 := hβρ.trans hρ1
  have hCβ_pos : 0 < Cβ := dtamNoiseConst_pos g hδ₁0 hδ₂0 hδ₂1 hβ1
  have hEn_nn : 0 ≤ Cβ / (1 - ρ) * ‖ν'‖ :=
    mul_nonneg (div_nonneg hCβ_pos.le (sub_pos.mpr hρ1).le) (norm_nonneg _)
  have honce : ∀ m : ℕ, ‖xSeq (m + 1) - xS‖ ≤ ρTilde * dtamMemorySum β xSeq xS m +
      β / (1 - δ₂) * dtamMemorySum β xSeq xS (m - 1) + Cβ * ‖ν'‖ := by
    intro m
    have hstep := dtam_step_norm_sub_le hy hkn hδ₂1 hseq m
    have hsdiff := dtam_restrict_sdiff_support_le hy hβ0 hβ1 hseq m
    have hS_bound : ‖restrict S (dtamIterUpdate A y f γ β xSeq m - xS)‖ ≤
        dtamC1 δ₃ g * dtamMemorySum β xSeq xS m +
          β * dtamMemorySum β xSeq xS (m - 1) +
          dtamC2 δ₂ g / (1 - β) * ‖ν'‖ := by
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · have h0 := dtam_restrict_support_sub_zero_le hy hg_pos.le hg_le hf hβ0 hβ1 hseq
        have hmem_nn : 0 ≤ β * dtamMemorySum β xSeq xS (0 - 1) :=
          mul_nonneg hβ0 (dtamMemorySum_nonneg hβ0 xSeq xS _)
        exact h0.trans (by
          rw [add_assoc (dtamC1 δ₃ g * dtamMemorySum β xSeq xS 0)]
          exact add_le_add le_rfl (le_add_of_nonneg_of_le hmem_nn le_rfl))
      · exact dtam_restrict_support_sub_le hy hg_pos.le hg_le hf hβ0 hβ1 hseq hm_pos
    have hmul_V := mul_le_mul_of_nonneg_left hsdiff (Real.sqrt_nonneg ((5 + δ₂) / (1 + δ₂)))
    have hsq5 : Real.sqrt ((5 + δ₂) / (1 + δ₂)) * Real.sqrt (1 + δ₂) = Real.sqrt (5 + δ₂) := by
      rw [Real.sqrt_div (by linarith)]
      exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr (by linarith)).ne'
    have halg :
        1 / (1 - δ₂) * (Real.sqrt ((5 + δ₂) / (1 + δ₂)) *
          (δ₃ * dtamMemorySum β xSeq xS m + Real.sqrt (1 + δ₂) / (1 - β) * ‖ν'‖) +
          (dtamC1 δ₃ g * dtamMemorySum β xSeq xS m + β * dtamMemorySum β xSeq xS (m - 1) +
            dtamC2 δ₂ g / (1 - β) * ‖ν'‖)) +
        1 / (1 - δ₂) * (2 / Real.sqrt (1 + δ₂) + Real.sqrt (1 + δ₁)) * ‖ν'‖ =
        ρTilde * dtamMemorySum β xSeq xS m +
          β / (1 - δ₂) * dtamMemorySum β xSeq xS (m - 1) + Cβ * ‖ν'‖ := by
      dsimp only [ρTilde, Cβ]; rw [dtamRhoTilde_def, dtamNoiseConst_def]
      linear_combination (1 / (1 - δ₂) / (1 - β) * ‖ν'‖) * hsq5
    have hmul_outer :=
      mul_le_mul_of_nonneg_left (add_le_add hmul_V hS_bound) (one_div_nonneg.mpr hsub2.le)
    exact hstep.trans ((add_le_add hmul_outer le_rfl).trans_eq halg)
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    cases p with
    | zero => simp only [pow_zero, one_mul]; exact le_add_of_nonneg_right hEn_nn
    | succ m =>
      have hQm : dtamMemorySum β xSeq xS m ≤
          ρ ^ (m + 1) / (ρ - β) * ‖xSeq 0 - xS‖ + (Cβ / (1 - ρ) * ‖ν'‖) / (1 - β) :=
        sum_beta_pow_mul_rho_pow_le hβ0 hβρ hρ1 (norm_nonneg _) hEn_nn
          (fun j hj ↦ ih j (Nat.lt_succ_of_le hj))
      have hQm1 : dtamMemorySum β xSeq xS (m - 1) ≤
          ρ ^ m / (ρ - β) * ‖xSeq 0 - xS‖ + (Cβ / (1 - ρ) * ‖ν'‖) / (1 - β) := by
        have h := sum_beta_pow_mul_rho_pow_le (i := m - 1) hβ0 hβρ hρ1 (norm_nonneg _) hEn_nn
          (fun j hj ↦ ih j (Nat.lt_succ_of_le (hj.trans (Nat.sub_le m 1))))
        rw [← dtamMemorySum_def] at h
        have hdiv_le : ρ ^ (m - 1 + 1) / (ρ - β) * ‖xSeq 0 - xS‖ ≤
            ρ ^ m / (ρ - β) * ‖xSeq 0 - xS‖ :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (pow_le_pow_of_le_one hρ0 hρ1.le (by omega)) (sub_pos.mpr hβρ).le) (norm_nonneg _)
        exact h.trans (add_le_add hdiv_le le_rfl)
      have hsig_coeff : 1 / (ρ - β) * (ρ * ρTilde + β / (1 - δ₂)) ≤ ρ :=
        dtam_signal_coeff_le hδ₂1 hρTilde_pos hβ0
      have hnoise_coeff : (ρTilde + β / (1 - δ₂)) / (1 - β) + 1 - ρ ≤ 1 :=
        dtam_noise_coeff_le hδ₂1 hρTilde_pos hβ0 hρ1
      have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ1
      have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
      have hmul_Qm := mul_le_mul_of_nonneg_left hQm hρTilde_pos.le
      have hmul_Qm1 := mul_le_mul_of_nonneg_left hQm1 (div_nonneg hβ0 hsub2.le)
      have hsig_step : ρTilde * (ρ ^ (m + 1) / (ρ - β) * ‖xSeq 0 - xS‖) +
          β / (1 - δ₂) * (ρ ^ m / (ρ - β) * ‖xSeq 0 - xS‖) ≤ ρ ^ (m + 1) * ‖xSeq 0 - xS‖ := by
        have hrew : ρTilde * (ρ ^ (m + 1) / (ρ - β) * ‖xSeq 0 - xS‖) +
            β / (1 - δ₂) * (ρ ^ m / (ρ - β) * ‖xSeq 0 - xS‖) =
            (1 / (ρ - β) * (ρ * ρTilde + β / (1 - δ₂))) * (ρ ^ m * ‖xSeq 0 - xS‖) := by
          rw [pow_succ']; ring
        rw [hrew, pow_succ']
        exact (mul_le_mul_of_nonneg_right hsig_coeff
          (mul_nonneg (pow_nonneg hρ0 m) (norm_nonneg (xSeq 0 - xS)))).trans_eq
          (mul_assoc _ _ _).symm
      have hnoise_step : ρTilde * ((Cβ / (1 - ρ) * ‖ν'‖) / (1 - β)) +
          β / (1 - δ₂) * ((Cβ / (1 - ρ) * ‖ν'‖) / (1 - β)) + Cβ * ‖ν'‖ ≤
          Cβ / (1 - ρ) * ‖ν'‖ := by
        have hrew : ρTilde * ((Cβ / (1 - ρ) * ‖ν'‖) / (1 - β)) +
            β / (1 - δ₂) * ((Cβ / (1 - ρ) * ‖ν'‖) / (1 - β)) + Cβ * ‖ν'‖ =
            ((ρTilde + β / (1 - δ₂)) / (1 - β) + 1 - ρ) * (Cβ / (1 - ρ) * ‖ν'‖) := by
          field_simp [h1β_pos.ne', h1ρ_pos.ne']; ring
        rw [hrew]; exact (mul_le_mul_of_nonneg_right hnoise_coeff hEn_nn).trans_eq (one_mul _)
      have hsum_step : ρTilde * (ρ ^ (m + 1) / (ρ - β) * ‖xSeq 0 - xS‖ +
          (Cβ / (1 - ρ) * ‖ν'‖) / (1 - β)) + β / (1 - δ₂) *
          (ρ ^ m / (ρ - β) * ‖xSeq 0 - xS‖ + (Cβ / (1 - ρ) * ‖ν'‖) / (1 - β)) + Cβ * ‖ν'‖ ≤
          ρ ^ (m + 1) * ‖xSeq 0 - xS‖ + Cβ / (1 - ρ) * ‖ν'‖ := by linarith [hsig_step, hnoise_step]
      exact (honce m).trans ((add_le_add (add_le_add hmul_Qm hmul_Qm1) le_rfl).trans hsum_step)

/-- Specialization of Theorem 3.5 to any centered generalized mean
$f(z) = \Gamma_\theta(z) - \Gamma_\theta(0)$ satisfying Lemma 2.5 with selection ratio
$g(\gamma) = \mathrm{dtamSelectionRatio}(f, \gamma)$. -/
theorem dtam_error_bound_genMean {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {y ν : EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hy : y = A.toEuclideanLin x + ν)
    (hk : 1 ≤ k) (hkn : k ≤ n)
    {Λ : Set ℝ} (hΛ_open : IsOpen Λ) (hΛ_conv : Convex ℝ Λ) (hΛ_Icc : Set.Icc (0 : ℝ) 1 ⊆ Λ)
    {θ : Fin k → ℝ} (hθ : ∀ i : Fin k, 0 < θ i)
    {Ψ : ℝ → ℝ} (hΨ_mono : StrictMonoOn Ψ Λ) (hΨ_diff : ContDiffOn ℝ 2 Ψ Λ)
    (hΨ_conv : ConvexOn ℝ Λ Ψ)
    {φ : Fin k → ℝ → ℝ} (hφ_mono : ∀ i : Fin k, StrictMonoOn (φ i) Λ)
    (hφ_diff : ∀ i : Fin k, ContDiffOn ℝ 2 (φ i) Λ)
    (hφ_conv : ∀ i : Fin k, StrictConvexOn ℝ Λ (φ i))
    (hτ : ∃ τ : ℝ, ∃ τVec : Fin k → ℝ, (∀ i, 0 < τVec i) ∧ (∀ i, τVec i ≤ τ) ∧
      (∀ i, ∀ t ∈ Λ, (deriv (φ i) t) ^ 2 ≤ τVec i * φ i t * deriv (deriv (φ i)) t) ∧
      (∀ t ∈ Λ, τ * Ψ t * deriv (deriv Ψ) t ≤ (deriv Ψ t) ^ 2))
    (hrange : ∀ z ∈ boxDomain Λ k, (∑ i : Fin k, θ i * φ i (z i)) ∈ Ψ '' Λ)
    {γ β : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hrip : ric A (3 * k) < dtamDelta (dtamSelectionRatio (centeredGenMean Λ θ Ψ φ) γ))
    (hβ0 : 0 ≤ β)
    (hβ_lt : β < dtamBetaBound (ric A (2 * k))
      (dtamRhoTilde (ric A (2 * k)) (ric A (3 * k))
        (dtamSelectionRatio (centeredGenMean Λ θ Ψ φ) γ)))
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hseq : IsDTAMSeq A y k (centeredGenMean Λ θ Ψ φ) γ β xSeq)
    (p : ℕ) :
    let f := centeredGenMean Λ θ Ψ φ
    let g := dtamSelectionRatio f γ
    let S := topMagIndices k x
    let xS := restrict S x
    let ν' := ν + A.toEuclideanLin (restrict Sᶜ x)
    let ρTilde := dtamRhoTilde (ric A (2 * k)) (ric A (3 * k)) g
    let ρ := dtamRho (ric A (2 * k)) ρTilde β
    let Cβ := dtamNoiseConst (ric A k) (ric A (2 * k)) g β
    ‖xSeq p - xS‖ ≤ ρ ^ p * ‖xSeq 0 - xS‖ + Cβ / (1 - ρ) * ‖ν'‖ :=
  dtam_error_bound hy hkn
    (dtamSelectionRatio_pos hk hΛ_open hΛ_conv hΛ_Icc hθ hΨ_mono hΨ_diff hΨ_conv
      hφ_mono hφ_diff hφ_conv hrange hγ0)
    (dtamSelectionRatio_le_one hk hΛ_open hΛ_conv hΛ_Icc hθ hΨ_mono hΨ_diff hΨ_conv
      hφ_mono hφ_diff hφ_conv hτ hrange hγ0 hγ1)
    (satisfiesSelectionRatioBound_centeredGenMean hk hkn hΛ_open hΛ_conv hΛ_Icc hθ hΨ_mono
      hΨ_diff hΨ_conv hφ_mono hφ_diff hφ_conv hτ hrange hγ0 hγ1)
    hrip hβ0 hβ_lt hseq p

/-- Remark 3.6: for a $k$-sparse signal ($|\mathrm{supp}(x)| \le k$) and
noiseless measurements ($\nu = 0$), $\nu' = 0$ and $x_S = x$, so DTAM converges linearly with
$\|x^p - x\|_2 \le \varrho^p \|x^0 - x\|_2$. -/
theorem dtam_sparse_noiseless_bound {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {y : EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hy : y = A.toEuclideanLin x)
    (hx : (support x).card ≤ k) (hkn : k ≤ n)
    {f : EuclideanSpace ℝ (Fin k) → ℝ} {γ g β : ℝ}
    (hg_pos : 0 < g) (hg_le : g ≤ 1)
    (hf : SatisfiesSelectionRatioBound (n := n) f γ g)
    (hrip : ric A (3 * k) < dtamDelta g)
    (hβ0 : 0 ≤ β)
    (hβ_lt : β < dtamBetaBound (ric A (2 * k))
      (dtamRhoTilde (ric A (2 * k)) (ric A (3 * k)) g))
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hseq : IsDTAMSeq A y k f γ β xSeq)
    (p : ℕ) :
    let ρTilde := dtamRhoTilde (ric A (2 * k)) (ric A (3 * k)) g
    let ρ := dtamRho (ric A (2 * k)) ρTilde β
    ‖xSeq p - x‖ ≤ ρ ^ p * ‖xSeq 0 - x‖ := by
  dsimp only
  have hy0 : y = A.toEuclideanLin x + 0 := by simpa using hy
  have hxS : restrict (topMagIndices k x) x = x :=
    restrict_topMagIndices_eq_self_of_card_support_le hx
  have hcompl0 : restrict (topMagIndices k x)ᶜ x = 0 := by
    have h := restrict_add_restrict_compl (topMagIndices k x) x
    rw [hxS] at h
    exact add_left_cancel (h.trans (add_zero x).symm)
  have h := dtam_error_bound hy0 hkn hg_pos hg_le hf hrip hβ0 hβ_lt hseq p
  dsimp only at h
  rw [hxS, hcompl0, map_zero, add_zero, norm_zero, mul_zero, add_zero] at h
  exact h

/-- Remark 3.6: at $\beta = 0$ (memoryless specialization), $\varrho$
reduces to $\tilde{\varrho}$, giving $\|x^p - x\|_2 \le \tilde{\varrho}^p \|x^0 - x\|_2$ when
$|\mathrm{supp}(x)| \le k$, $\nu = 0$, and $0 < \tilde{\varrho}$. -/
theorem dtam_sparse_noiseless_bound_zero_beta {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {y : EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hy : y = A.toEuclideanLin x)
    (hx : (support x).card ≤ k) (hkn : k ≤ n)
    {f : EuclideanSpace ℝ (Fin k) → ℝ} {γ g : ℝ}
    (hg_pos : 0 < g) (hg_le : g ≤ 1)
    (hf : SatisfiesSelectionRatioBound (n := n) f γ g)
    (hrip : ric A (3 * k) < dtamDelta g)
    (hρ_pos : 0 < dtamRhoTilde (ric A (2 * k)) (ric A (3 * k)) g)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hseq : IsDTAMSeq A y k f γ 0 xSeq)
    (p : ℕ) :
    ‖xSeq p - x‖ ≤ dtamRhoTilde (ric A (2 * k)) (ric A (3 * k)) g ^ p * ‖xSeq 0 - x‖ := by
  have hδ₂0 : 0 ≤ ric A (2 * k) := ric_nonneg A (2 * k)
  have hδ₂₃ : ric A (2 * k) ≤ ric A (3 * k) := ric_mono A (by omega)
  have hbb_pos : 0 < dtamBetaBound (ric A (2 * k))
      (dtamRhoTilde (ric A (2 * k)) (ric A (3 * k)) g) :=
    dtamBetaBound_dtamRhoTilde_pos hg_pos hg_le hδ₂0 hδ₂₃ hrip hρ_pos
  have h := dtam_sparse_noiseless_bound hy hx hkn hg_pos hg_le hf hrip le_rfl hbb_pos hseq p
  dsimp only at h
  rwa [dtamRho_zero_right] at h

/-- Remark 3.8: if $n \ge 2$, $k \ge 1$, $0 < g \le 1$, $A$ has
$\ell_2$-normalized columns, $m > m_{\min}(k, n, \delta(g))$, and
$\mu(A) \le \frac{\sqrt{15 \log n}}{\sqrt{m} - \sqrt{12 \log n}}$, then
$\sqrt{m} - \sqrt{12 \log n} > 0$ and $\delta_{3k}(A) < \delta(g)$. -/
theorem dtam_gaussian_coherence_rip {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hA : HasUnitCols A) {g : ℝ} (hg_pos : 0 < g) (hg_le : g ≤ 1)
    (hm : dtamSampleThreshold k n (dtamDelta g) < (m : ℝ))
    (hμ : A.mutualCoherence ≤
      Real.sqrt (15 * Real.log (n : ℝ)) /
        (Real.sqrt (m : ℝ) - Real.sqrt (12 * Real.log (n : ℝ)))) :
    0 < Real.sqrt (m : ℝ) - Real.sqrt (12 * Real.log (n : ℝ)) ∧
      ric A (3 * k) < dtamDelta g := by
  have hδ_pos : 0 < dtamDelta g := dtamDelta_pos hg_pos hg_le
  obtain ⟨hden_pos, hcoh_lt⟩ := dtamSampleThreshold_coherence_lt hn hk hδ_pos hm hμ
  refine ⟨hden_pos, ?_⟩
  have hric := ric_le_mul_mutualCoherence (by omega : 1 ≤ 3 * k) hn hA
  have hcast : (((3 * k : ℕ) : ℝ) - 1) = 3 * (k : ℝ) - 1 := by push_cast; ring
  rw [hcast] at hric
  exact hric.trans_lt hcoh_lt

end MainTheoremAndRemarks

end Papers.arxiv_2411_08284
