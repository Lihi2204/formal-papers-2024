module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiji Yang, Wanyi Chen, Huan Zhang, Yitian
   Xu, Lei Shi, Jianhua Zhao, "A Safe Screening Rule with Bi-level Optimization of $\nu$ Support
   Vector Machine", arXiv:2403.01769 (v1), https://arxiv.org/abs/2403.01769v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01769.SRBOAlgorithm

/-!
# Dual Coordinate Descent Method (DCDM) for $\nu$-SVM and Reduced SRBO-$\nu$-SVM

This module formalizes Algorithm 2 (`DCDM for \nu-SVM and SRBO-\nu-SVM`) of Zhiji Yang et al.,
*A Safe Screening Rule with Bi-level Optimization of $\nu$ Support Vector Machine*
(`arXiv:2403.01769v1`):

1. **Coordinate feasible bounds**: `dcdmCoordLower` and `dcdmCoordUpper`, and enclosure
   `dcdmCoordLower ν α i ≤ α i ≤ dcdmCoordUpper ι` for any dual feasible vector $\alpha$.
2. **Coordinate gradient, projected gradient, and update step**: `dcdmCoordGrad`,
   `dcdmProjectedGrad`, the $\epsilon$-thresholded projected gradient `dcdmProjectedGradEps`, and
   the exact projected 1D coordinate step `dcdmCoordStep`.
3. **Feasibility invariance**: `isNuSVMDualFeasible_dcdmCoordStep` showing that every single
   coordinate step preserves dual feasibility $\alpha \in \mathcal{A}_\nu$.
4. **1D quadratic subproblem optimality and monotone objective descent**:
   `quadForm_update_single_eq`, `dcdmCoordStep_isMinOn_coordLine`, `nuSVMDualObj_dcdmCoordStep_le`,
   and strict descent `nuSVMDualObj_dcdmCoordStep_lt` whenever $Q_{ii} > 0$, $L_i < U_i$, and the
   projected gradient is nonzero.
5. **Coordinate fixed-point and global optimality characterization**:
   `dcdmCoordStep_eq_self_iff_projectedGrad_eq_zero`, `isNuSVMDualOpt_imp_forall_dcdmCoordStep_eq`,
   `isNuSVMDualOpt_iff_forall_dcdmCoordStep_eq`, and the boundary counterexample
   `exists_dcdm_fixedPoint_not_dualOpt_at_sum_eq_nu` showing necessity of $\nu < \sum_i \alpha_i$.
6. **General linear-term & reduced SRBO-$\nu$-SVM DCDM** (Section 3.4 / Algorithm 2):
   feasibility invariance, 1D optimality, monotone/strict descent, and fixed-point optimality
   equivalence for $F_{\mathrm{reduced}}(\alpha_S) = \frac{1}{2}\alpha_S^\top Q_{S,S}\alpha_S +
   f^\top \alpha_S$ over $\bar{\mathcal{A}}_{\nu_1}$.
-/

public section

open Matrix
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2403_01769

section CoordinateBounds

variable {ι : Type*}

/-- Lower feasible bound $\max(0, \nu - \sum_{k \ne i} \alpha_k)$ for coordinate $i$ when all
other coordinates $\alpha_k$ ($k \ne i$) are held fixed. -/
noncomputable def dcdmCoordLower [Fintype ι] [DecidableEq ι] (ν : ℝ) (α : ι → ℝ) (i : ι) : ℝ :=
  max 0 (ν - ∑ k ∈ Finset.univ.erase i, α k)

lemma dcdmCoordLower_def [Fintype ι] [DecidableEq ι] (ν : ℝ) (α : ι → ℝ) (i : ι) :
    dcdmCoordLower ν α i = max 0 (ν - ∑ k ∈ Finset.univ.erase i, α k) := by rfl

/-- Upper feasible box bound $1 / |\iota|$ for each coordinate $\alpha_i$. -/
noncomputable def dcdmCoordUpper (ι : Type*) [Fintype ι] : ℝ :=
  1 / (Fintype.card ι : ℝ)

lemma dcdmCoordUpper_def (ι : Type*) [Fintype ι] :
    dcdmCoordUpper ι = 1 / (Fintype.card ι : ℝ) := by rfl

/-- For any dual feasible vector $\alpha$, the coordinate lower bound satisfies
$L_i(\alpha) \le \alpha_i$. -/
theorem dcdmCoordLower_le_apply [Fintype ι] [DecidableEq ι] {ν : ℝ} {α : ι → ℝ}
    (hα : IsNuSVMDualFeasible ν α) (i : ι) :
    dcdmCoordLower ν α i ≤ α i := by
  rw [dcdmCoordLower_def]
  refine max_le (hα.2 i).1 ?_
  have hsum : ∑ k ∈ Finset.univ.erase i, α k + α i = ∑ k : ι, α k :=
    Finset.sum_erase_add Finset.univ α (Finset.mem_univ i)
  linarith [hα.1]

/-- For any dual feasible vector $\alpha$, each coordinate satisfies
$\alpha_i \le U(\iota) = 1 / |\iota|$. -/
theorem apply_le_dcdmCoordUpper [Fintype ι] {ν : ℝ} {α : ι → ℝ}
    (hα : IsNuSVMDualFeasible ν α) (i : ι) :
    α i ≤ dcdmCoordUpper ι :=
  (hα.2 i).2

/-- For any dual feasible vector $\alpha$, the 1D coordinate interval is nonempty:
$L_i(\alpha) \le U(\iota)$. -/
theorem dcdmCoordLower_le_dcdmCoordUpper [Fintype ι] [DecidableEq ι] {ν : ℝ} {α : ι → ℝ}
    (hα : IsNuSVMDualFeasible ν α) (i : ι) :
    dcdmCoordLower ν α i ≤ dcdmCoordUpper ι :=
  (dcdmCoordLower_le_apply hα i).trans (apply_le_dcdmCoordUpper hα i)

/-- Updating a single coordinate $i$ of a dual feasible vector $\alpha$ to any value
$t \in [L_i(\alpha), U(\iota)]$ preserves dual feasibility. -/
theorem isNuSVMDualFeasible_update_of_mem_Icc [Fintype ι] [DecidableEq ι] {ν : ℝ} {α : ι → ℝ}
    (hα : IsNuSVMDualFeasible ν α) {i : ι} {t : ℝ}
    (ht : t ∈ Set.Icc (dcdmCoordLower ν α i) (dcdmCoordUpper ι)) :
    IsNuSVMDualFeasible ν (Function.update α i t) := by
  rw [dcdmCoordLower_def, dcdmCoordUpper_def] at ht
  refine ⟨?_, fun k ↦ ?_⟩
  · have hsum_upd :
        ∑ k : ι, Function.update α i t k = ∑ k ∈ Finset.univ.erase i, α k + t := by
      rw [← Finset.sum_erase_add Finset.univ (Function.update α i t) (Finset.mem_univ i),
        Function.update_self]
      refine congrArg (· + t) (Finset.sum_congr rfl fun k hk ↦ ?_)
      exact Function.update_of_ne (Finset.ne_of_mem_erase hk) t α
    have hlow : ν - ∑ k ∈ Finset.univ.erase i, α k ≤ t :=
      (le_max_right _ _).trans ht.1
    linarith
  · by_cases hki : k = i
    · subst hki
      rw [Function.update_self]
      exact ⟨(le_max_left _ _).trans ht.1, ht.2⟩
    · rw [Function.update_of_ne hki]
      exact hα.2 k

/-- When $\iota$ is nonempty and $\nu < \sum_k \alpha_k$, the coordinate interval
$[L_i(\alpha), U(\iota)]$ has strictly positive length $L_i(\alpha) < U(\iota)$ for every $i$. -/
theorem dcdmCoordLower_lt_dcdmCoordUpper_of_sum_gt [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ν : ℝ} {α : ι → ℝ} (hα : IsNuSVMDualFeasible ν α) (hsum : ν < ∑ k : ι, α k) (i : ι) :
    dcdmCoordLower ν α i < dcdmCoordUpper ι := by
  rw [dcdmCoordLower_def, dcdmCoordUpper_def]
  have hcard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hU_pos : 0 < 1 / (Fintype.card ι : ℝ) := by positivity
  have herase : ∑ k ∈ Finset.univ.erase i, α k + α i = ∑ k : ι, α k :=
    Finset.sum_erase_add Finset.univ α (Finset.mem_univ i)
  have hlt_ai : ν - ∑ k ∈ Finset.univ.erase i, α k < α i := by linarith
  exact max_lt hU_pos (hlt_ai.trans_le (hα.2 i).2)

end CoordinateBounds

section GradientAndStep

variable {X H ι : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Coordinate partial derivative $G_i(\alpha) = (Q \alpha)_i$ of the dual quadratic objective
$F(\alpha) = \frac{1}{2} \alpha^\top Q \alpha$. -/
def dcdmCoordGrad [Fintype ι] (Q : Matrix ι ι ℝ) (α : ι → ℝ) (i : ι) : ℝ :=
  (Q *ᵥ α) i

lemma dcdmCoordGrad_def [Fintype ι] (Q : Matrix ι ι ℝ) (α : ι → ℝ) (i : ι) :
    dcdmCoordGrad Q α i = (Q *ᵥ α) i := by rfl

/-- For the $\nu$-SVM Gram matrix, the coordinate gradient equals
$y_i \langle w(\alpha), \Phi(x_i) \rangle_H$. -/
theorem dcdmCoordGrad_nuSVMGramMatrix_eq [Fintype ι] (Φ : X → H) (x : ι → X) (y : ι → ℝ)
    (α : ι → ℝ) (i : ι) :
    dcdmCoordGrad (nuSVMGramMatrix Φ x y) α i =
      y i * ⟪nuSVMPrimalWeight Φ x y α, Φ (x i)⟫_ℝ :=
  nuSVMGramMatrix_mulVec_apply Φ x y α i

/-- Exact projected coordinate gradient $G'_i(\alpha)$ onto the feasible box interval
$[L_i(\alpha), U(\iota)]$: $\min(G_i, 0)$ at the lower boundary, $\max(G_i, 0)$ at the upper
boundary (above the lower boundary), and $G_i$ strictly inside. -/
noncomputable def dcdmProjectedGrad [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (ν : ℝ) (α : ι → ℝ) (i : ι) : ℝ :=
  if α i ≤ dcdmCoordLower ν α i then
    min (dcdmCoordGrad Q α i) 0
  else if dcdmCoordUpper ι ≤ α i then
    max (dcdmCoordGrad Q α i) 0
  else
    dcdmCoordGrad Q α i

lemma dcdmProjectedGrad_def [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (ν : ℝ) (α : ι → ℝ) (i : ι) :
    dcdmProjectedGrad Q ν α i =
      if α i ≤ dcdmCoordLower ν α i then
        min (dcdmCoordGrad Q α i) 0
      else if dcdmCoordUpper ι ≤ α i then
        max (dcdmCoordGrad Q α i) 0
      else
        dcdmCoordGrad Q α i := by rfl

private lemma dcdmProjectedGrad_of_le_lower [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (ν : ℝ) (α : ι → ℝ) {i : ι}
    (h : α i ≤ dcdmCoordLower ν α i) :
    dcdmProjectedGrad Q ν α i = min (dcdmCoordGrad Q α i) 0 := by
  rw [dcdmProjectedGrad_def]
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

private lemma dcdmProjectedGrad_of_upper_le [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (ν : ℝ) (α : ι → ℝ) {i : ι}
    (h1 : ¬ (α i ≤ dcdmCoordLower ν α i)) (h2 : dcdmCoordUpper ι ≤ α i) :
    dcdmProjectedGrad Q ν α i = max (dcdmCoordGrad Q α i) 0 := by
  rw [dcdmProjectedGrad_def, ite_eq_right_iff.mpr fun h ↦ absurd h h1]
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd h2 hnot

private lemma dcdmProjectedGrad_of_interior [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (ν : ℝ) (α : ι → ℝ) {i : ι}
    (h1 : ¬ (α i ≤ dcdmCoordLower ν α i)) (h2 : ¬ (dcdmCoordUpper ι ≤ α i)) :
    dcdmProjectedGrad Q ν α i = dcdmCoordGrad Q α i := by
  rw [dcdmProjectedGrad_def, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    ite_eq_right_iff.mpr fun h ↦ absurd h h2]

/-- Thresholded projected coordinate gradient $G'_i(\alpha; \epsilon)$ using tolerance $\epsilon$
to detect active lower or upper coordinate bounds. -/
noncomputable def dcdmProjectedGradEps [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (ν ε : ℝ) (α : ι → ℝ) (i : ι) : ℝ :=
  if α i - dcdmCoordLower ν α i < ε then
    min (dcdmCoordGrad Q α i) 0
  else if dcdmCoordUpper ι - α i < ε then
    max (dcdmCoordGrad Q α i) 0
  else
    dcdmCoordGrad Q α i

lemma dcdmProjectedGradEps_def [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (ν ε : ℝ) (α : ι → ℝ) (i : ι) :
    dcdmProjectedGradEps Q ν ε α i =
      if α i - dcdmCoordLower ν α i < ε then
        min (dcdmCoordGrad Q α i) 0
      else if dcdmCoordUpper ι - α i < ε then
        max (dcdmCoordGrad Q α i) 0
      else
        dcdmCoordGrad Q α i := by rfl

/-- At $\epsilon = 0$ and away from the two boundary endpoints, `dcdmProjectedGradEps` agrees
with `dcdmProjectedGrad`. -/
theorem dcdmProjectedGradEps_zero_eq_of_ne [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (ν : ℝ) (α : ι → ℝ) (i : ι)
    (hlo : α i ≠ dcdmCoordLower ν α i) (hhi : α i ≠ dcdmCoordUpper ι) :
    dcdmProjectedGradEps Q ν 0 α i = dcdmProjectedGrad Q ν α i := by
  rw [dcdmProjectedGradEps_def, dcdmProjectedGrad_def]
  by_cases h1 : α i < dcdmCoordLower ν α i
  · have h1' : α i - dcdmCoordLower ν α i < 0 := sub_lt_zero.mpr h1
    have h1'' : α i ≤ dcdmCoordLower ν α i := h1.le
    simp [h1', h1'']
  · have h1' : ¬ (α i - dcdmCoordLower ν α i < 0) := by linarith
    have h1'' : ¬ (α i ≤ dcdmCoordLower ν α i) := by
      intro hle
      exact hlo (le_antisymm hle (not_lt.mp h1))
    by_cases h2 : dcdmCoordUpper ι < α i
    · have h2' : dcdmCoordUpper ι - α i < 0 := sub_lt_zero.mpr h2
      have h2'' : dcdmCoordUpper ι ≤ α i := h2.le
      simp [h1', h1'', h2', h2'']
    · have h2' : ¬ (dcdmCoordUpper ι - α i < 0) := by linarith
      have h2'' : ¬ (dcdmCoordUpper ι ≤ α i) := by
        intro hle
        exact hhi (le_antisymm (not_lt.mp h2) hle)
      simp [h1', h1'', h2', h2'']

/-- Whenever $\alpha_i$ lies at distance at least $\epsilon > 0$ from both endpoints
$L_i(\alpha)$ and $U(\iota)$, both `dcdmProjectedGradEps` and `dcdmProjectedGrad` equal the
unprojected coordinate gradient $G_i(\alpha)$. -/
theorem dcdmProjectedGradEps_eq_dcdmProjectedGrad_of_pos_margin [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) {ν ε : ℝ} (hε : 0 < ε) {α : ι → ℝ} {i : ι}
    (hlo : dcdmCoordLower ν α i + ε ≤ α i) (hhi : α i + ε ≤ dcdmCoordUpper ι) :
    dcdmProjectedGradEps Q ν ε α i = dcdmProjectedGrad Q ν α i := by
  rw [dcdmProjectedGradEps_def, dcdmProjectedGrad_def]
  have h1 : ¬ (α i - dcdmCoordLower ν α i < ε) := by linarith
  have h2 : ¬ (dcdmCoordUpper ι - α i < ε) := by linarith
  have h3 : ¬ (α i ≤ dcdmCoordLower ν α i) := by linarith
  have h4 : ¬ (dcdmCoordUpper ι ≤ α i) := by linarith
  simp [h1, h2, h3, h4]

/-- Single-coordinate DCDM update step clamping $\alpha_i - G'_i(\alpha) / Q_{ii}$ to the
feasible interval $[L_i(\alpha), U(\iota)]$ when $Q_{ii} > 0$, and leaving $\alpha$ unchanged
otherwise. -/
noncomputable def dcdmCoordStep [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (ν : ℝ) (i : ι) (α : ι → ℝ) : ι → ℝ :=
  Function.update α i <|
    if 0 < Q i i then
      min (dcdmCoordUpper ι)
        (max (α i - dcdmProjectedGrad Q ν α i / Q i i) (dcdmCoordLower ν α i))
    else
      α i

lemma dcdmCoordStep_def [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (ν : ℝ) (i : ι) (α : ι → ℝ) :
    dcdmCoordStep Q ν i α =
      Function.update α i
        (if 0 < Q i i then
          min (dcdmCoordUpper ι)
            (max (α i - dcdmProjectedGrad Q ν α i / Q i i) (dcdmCoordLower ν α i))
        else
          α i) := by rfl

@[simp] lemma dcdmCoordStep_apply_self [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (ν : ℝ) (i : ι) (α : ι → ℝ) :
    dcdmCoordStep Q ν i α i =
      if 0 < Q i i then
        min (dcdmCoordUpper ι)
          (max (α i - dcdmProjectedGrad Q ν α i / Q i i) (dcdmCoordLower ν α i))
      else
        α i :=
  Function.update_self i _ α

@[simp] lemma dcdmCoordStep_apply_of_ne [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (ν : ℝ) {i k : ι} (hki : k ≠ i) (α : ι → ℝ) :
    dcdmCoordStep Q ν i α k = α k :=
  Function.update_of_ne hki _ α

private lemma dcdmCoordStep_apply_self_of_pos [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (ν : ℝ) (α : ι → ℝ) {i : ι} (hQii : 0 < Q i i) :
    dcdmCoordStep Q ν i α i =
      min (dcdmCoordUpper ι)
        (max (α i - dcdmProjectedGrad Q ν α i / Q i i) (dcdmCoordLower ν α i)) := by
  rw [dcdmCoordStep_apply_self]
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hQii hnot

private lemma dcdmCoordStep_eq_update [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (ν : ℝ) (i : ι) (α : ι → ℝ) :
    dcdmCoordStep Q ν i α = Function.update α i (dcdmCoordStep Q ν i α i) := by
  rw [dcdmCoordStep_apply_self, dcdmCoordStep_def]

/-- Dual feasibility invariance: one coordinate step of DCDM preserves
`IsNuSVMDualFeasible ν α`. -/
theorem isNuSVMDualFeasible_dcdmCoordStep [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) {ν : ℝ} {α : ι → ℝ} (hα : IsNuSVMDualFeasible ν α) (i : ι) :
    IsNuSVMDualFeasible ν (dcdmCoordStep Q ν i α) := by
  rw [dcdmCoordStep_def]
  split_ifs with hQii
  · refine isNuSVMDualFeasible_update_of_mem_Icc hα ⟨?_, min_le_left _ _⟩
    exact le_min (dcdmCoordLower_le_dcdmCoordUpper hα i) (le_max_right _ _)
  · rwa [Function.update_eq_self]

end GradientAndStep

section SubproblemAndDescent

variable {X H ι : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma update_eq_add_single [DecidableEq ι] (α : ι → ℝ) (i : ι) (t : ℝ) :
    Function.update α i t = α + Pi.single i (t - α i) := by
  ext k
  by_cases hki : k = i
  · subst hki
    simp
  · simp [hki]

private lemma single_dotProduct_mulVec [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (α : ι → ℝ) (i : ι) (c : ℝ) :
    Pi.single i c ⬝ᵥ (Q *ᵥ α) = (Q *ᵥ α) i * c := by
  simp only [dotProduct]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro k _ hki
    simp [Pi.single_eq_of_ne hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma dotProduct_mulVec_single_of_isSymm [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (α : ι → ℝ) (i : ι) (c : ℝ) :
    α ⬝ᵥ (Q *ᵥ Pi.single i c) = (Q *ᵥ α) i * c := by
  calc α ⬝ᵥ (Q *ᵥ Pi.single i c)
      = (α ᵥ* Q) ⬝ᵥ Pi.single i c := dotProduct_mulVec α Q (Pi.single i c)
    _ = (Qᵀ *ᵥ α) ⬝ᵥ Pi.single i c := by rw [mulVec_transpose]
    _ = (Q *ᵥ α) ⬝ᵥ Pi.single i c := by rw [hQ.eq]
    _ = Pi.single i c ⬝ᵥ (Q *ᵥ α) := dotProduct_comm _ _
    _ = (Q *ᵥ α) i * c := single_dotProduct_mulVec Q α i c

private lemma single_dotProduct_mulVec_single [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (i : ι) (c : ℝ) :
    Pi.single i c ⬝ᵥ (Q *ᵥ Pi.single i c) = Q i i * c ^ 2 := by
  simp only [dotProduct, mulVec]
  rw [Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same]
    rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same]
      ring
    · intro k _ hki
      simp [Pi.single_eq_of_ne hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · intro k _ hki
    simp [Pi.single_eq_of_ne hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Exact 1D quadratic expansion along coordinate $i$ for any symmetric matrix $Q$:
$$\frac{1}{2} (\alpha + (t - \alpha_i) e_i)^\top Q (\alpha + (t - \alpha_i) e_i)
= \frac{1}{2} \alpha^\top Q \alpha + (Q \alpha)_i (t - \alpha_i)
  + \frac{1}{2} Q_{ii} (t - \alpha_i)^2.$$ -/
theorem quadForm_update_single_eq [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (α : ι → ℝ) (i : ι) (t : ℝ) :
    (1 / 2 : ℝ) * ((Function.update α i t) ⬝ᵥ (Q *ᵥ Function.update α i t)) =
      (1 / 2 : ℝ) * (α ⬝ᵥ (Q *ᵥ α)) + (Q *ᵥ α) i * (t - α i) +
        (1 / 2 : ℝ) * Q i i * (t - α i) ^ 2 := by
  rw [update_eq_add_single]
  set δ : ι → ℝ := Pi.single i (t - α i)
  have hbilin :
      (α + δ) ⬝ᵥ (Q *ᵥ (α + δ)) =
        α ⬝ᵥ (Q *ᵥ α) + α ⬝ᵥ (Q *ᵥ δ) + δ ⬝ᵥ (Q *ᵥ α) + δ ⬝ᵥ (Q *ᵥ δ) := by
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
    ring
  rw [hbilin]
  have h1 : α ⬝ᵥ (Q *ᵥ δ) = (Q *ᵥ α) i * (t - α i) :=
    dotProduct_mulVec_single_of_isSymm hQ α i (t - α i)
  have h2 : δ ⬝ᵥ (Q *ᵥ α) = (Q *ᵥ α) i * (t - α i) :=
    single_dotProduct_mulVec Q α i (t - α i)
  have h3 : δ ⬝ᵥ (Q *ᵥ δ) = Q i i * (t - α i) ^ 2 :=
    single_dotProduct_mulVec_single Q i (t - α i)
  rw [h1, h2, h3]
  ring

private lemma dcdm_variational_ineq_pos [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) {ν : ℝ} {α : ι → ℝ} (hα : IsNuSVMDualFeasible ν α)
    {i : ι} (hQii : 0 < Q i i) {t : ℝ}
    (ht : t ∈ Set.Icc (dcdmCoordLower ν α i) (dcdmCoordUpper ι)) :
    0 ≤ (dcdmCoordGrad Q α i + Q i i * (dcdmCoordStep Q ν i α i - α i)) *
      (t - dcdmCoordStep Q ν i α i) := by
  set L := dcdmCoordLower ν α i
  set U := dcdmCoordUpper ι
  set G := dcdmCoordGrad Q α i
  set G' := dcdmProjectedGrad Q ν α i
  set u := α i - G' / Q i i
  have hL_le : L ≤ α i := dcdmCoordLower_le_apply hα i
  have hU_ge : α i ≤ U := apply_le_dcdmCoordUpper hα i
  rw [dcdmCoordStep_apply_self_of_pos Q ν α hQii]
  change 0 ≤ (G + Q i i * (min U (max u L) - α i)) * (t - min U (max u L))
  have hu_eq : G + Q i i * (u - α i) = G - G' := by
    dsimp [u]
    field_simp [hQii.ne']
    ring
  by_cases h1 : α i ≤ L
  · have hai_L : α i = L := le_antisymm h1 hL_le
    have hG' : G' = min G 0 := dcdmProjectedGrad_of_le_lower Q ν α h1
    by_cases hG : G ≤ 0
    · have hG'G : G' = G := by rw [hG', min_eq_left hG]
      have hu_ge_L : L ≤ u := by
        have hdiv : G' / Q i i ≤ 0 := div_nonpos_of_nonpos_of_nonneg (hG'G ▸ hG) hQii.le
        dsimp [u]
        linarith
      have hmax : max u L = u := max_eq_left hu_ge_L
      rw [hmax]
      by_cases huU : u ≤ U
      · rw [min_eq_right huU, hu_eq, hG'G, sub_self, zero_mul]
      · have hU_lt_u : U < u := lt_of_not_ge huU
        rw [min_eq_left hU_lt_u.le]
        have hslope : G + Q i i * (U - α i) ≤ 0 := by nlinarith [hu_eq, hG'G]
        have hdiff : t - U ≤ 0 := sub_nonpos.mpr ht.2
        exact mul_nonneg_of_nonpos_of_nonpos hslope hdiff
    · have hG_pos : 0 < G := lt_of_not_ge hG
      have hG'0 : G' = 0 := by rw [hG', min_eq_right hG_pos.le]
      have hu_eq_L : u = L := by
        dsimp [u]
        rw [hG'0, zero_div, sub_zero, hai_L]
      rw [hu_eq_L, max_self, min_eq_right (hai_L ▸ hU_ge)]
      have hslope : 0 ≤ G + Q i i * (L - α i) := by rw [hai_L]; linarith
      have hdiff : 0 ≤ t - L := sub_nonneg.mpr ht.1
      exact mul_nonneg hslope hdiff
  · by_cases h2 : U ≤ α i
    · have hai_U : α i = U := le_antisymm hU_ge h2
      have hG' : G' = max G 0 := dcdmProjectedGrad_of_upper_le Q ν α h1 h2
      by_cases hG : 0 ≤ G
      · have hG'G : G' = G := by rw [hG', max_eq_left hG]
        have hu_le_U : u ≤ U := by
          have hdiv : 0 ≤ G' / Q i i := div_nonneg (hG'G ▸ hG) hQii.le
          dsimp [u]
          linarith
        by_cases hLu : L ≤ u
        · rw [max_eq_left hLu, min_eq_right hu_le_U, hu_eq, hG'G, sub_self, zero_mul]
        · have hu_lt_L : u < L := lt_of_not_ge hLu
          rw [max_eq_right hu_lt_L.le, min_eq_right (hL_le.trans hU_ge)]
          have hslope : 0 ≤ G + Q i i * (L - α i) := by nlinarith [hu_eq, hG'G]
          have hdiff : 0 ≤ t - L := sub_nonneg.mpr ht.1
          exact mul_nonneg hslope hdiff
      · have hG_neg : G < 0 := lt_of_not_ge hG
        have hG'0 : G' = 0 := by rw [hG', max_eq_right hG_neg.le]
        have hu_eq_U : u = U := by
          dsimp [u]
          rw [hG'0, zero_div, sub_zero, hai_U]
        rw [hu_eq_U, max_eq_left (hai_U ▸ hL_le), min_self]
        have hslope : G + Q i i * (U - α i) ≤ 0 := by rw [hai_U]; linarith
        have hdiff : t - U ≤ 0 := sub_nonpos.mpr ht.2
        exact mul_nonneg_of_nonpos_of_nonpos hslope hdiff
    · have hG'G : G' = G := dcdmProjectedGrad_of_interior Q ν α h1 h2
      by_cases hLu : L ≤ u
      · rw [max_eq_left hLu]
        by_cases huU : u ≤ U
        · rw [min_eq_right huU, hu_eq, hG'G, sub_self, zero_mul]
        · have hU_lt_u : U < u := lt_of_not_ge huU
          rw [min_eq_left hU_lt_u.le]
          have hslope : G + Q i i * (U - α i) ≤ 0 := by nlinarith [hu_eq, hG'G]
          have hdiff : t - U ≤ 0 := sub_nonpos.mpr ht.2
          exact mul_nonneg_of_nonpos_of_nonpos hslope hdiff
      · have hu_lt_L : u < L := lt_of_not_ge hLu
        rw [max_eq_right hu_lt_L.le, min_eq_right (hL_le.trans hU_ge)]
        have hslope : 0 ≤ G + Q i i * (L - α i) := by nlinarith [hu_eq, hG'G]
        have hdiff : 0 ≤ t - L := sub_nonneg.mpr ht.1
        exact mul_nonneg hslope hdiff

/-- Exact 1D subproblem optimality: for any symmetric matrix $Q$ with $Q_{ii} > 0$ and any dual
feasible $\alpha$, the DCDM coordinate update $t^* = \mathrm{dcdmCoordStep}(Q, \nu, i, \alpha)_i$
minimizes $t \mapsto \frac{1}{2} (\mathrm{update}(\alpha, i, t))^\top Q
(\mathrm{update}(\alpha, i, t))$ over the feasible coordinate interval
$[L_i(\alpha), U(\iota)]$. -/
theorem dcdmCoordStep_isMinOn_coordLine [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) {ν : ℝ} {α : ι → ℝ} (hα : IsNuSVMDualFeasible ν α)
    {i : ι} (hQii : 0 < Q i i) :
    IsMinOn
      (fun t ↦ (1 / 2 : ℝ) * ((Function.update α i t) ⬝ᵥ (Q *ᵥ Function.update α i t)))
      (Set.Icc (dcdmCoordLower ν α i) (dcdmCoordUpper ι))
      (dcdmCoordStep Q ν i α i) := by
  rw [isMinOn_iff]
  intro t ht
  set tStar := dcdmCoordStep Q ν i α i
  have hft := quadForm_update_single_eq hQ α i t
  have hftStar := quadForm_update_single_eq hQ α i tStar
  have hdiff :
      (1 / 2 : ℝ) * ((Function.update α i t) ⬝ᵥ (Q *ᵥ Function.update α i t)) -
        (1 / 2 : ℝ) * ((Function.update α i tStar) ⬝ᵥ (Q *ᵥ Function.update α i tStar)) =
      (dcdmCoordGrad Q α i + Q i i * (tStar - α i)) * (t - tStar) +
        (1 / 2 : ℝ) * Q i i * (t - tStar) ^ 2 := by
    rw [hft, hftStar, dcdmCoordGrad_def]
    ring
  have hvi :
      0 ≤ (dcdmCoordGrad Q α i + Q i i * (tStar - α i)) * (t - tStar) :=
    dcdm_variational_ineq_pos Q hα hQii ht
  have hquad : 0 ≤ (1 / 2 : ℝ) * Q i i * (t - tStar) ^ 2 := by positivity
  linarith

private lemma nuSVMGramMatrix_diag_nonneg (Φ : X → H) (x : ι → X) (y : ι → ℝ) (i : ι) :
    0 ≤ (nuSVMGramMatrix Φ x y) i i := by
  rw [nuSVMGramMatrix_def, Matrix.of_apply]
  exact real_inner_self_nonneg

private lemma nuSVMGramMatrix_mulVec_apply_eq_zero_of_diag_eq_zero [Fintype ι]
    (Φ : X → H) (x : ι → X) (y : ι → ℝ) (α : ι → ℝ) {i : ι}
    (hdiag : (nuSVMGramMatrix Φ x y) i i = 0) :
    ((nuSVMGramMatrix Φ x y) *ᵥ α) i = 0 := by
  rw [nuSVMGramMatrix_def, Matrix.of_apply, real_inner_self_eq_norm_sq] at hdiag
  have hnorm0 : ‖signedFeature Φ x y i‖ = 0 := by
    nlinarith [norm_nonneg (signedFeature Φ x y i)]
  rw [nuSVMGramMatrix_mulVec_apply]
  have hyPhi : ‖y i • Φ (x i)‖ = 0 := by simpa [signedFeature_def] using hnorm0
  rw [norm_smul, Real.norm_eq_abs, mul_eq_zero, abs_eq_zero] at hyPhi
  rcases hyPhi with hy0 | hPhi0
  · simp [hy0]
  · have habs := abs_real_inner_le_norm (nuSVMPrimalWeight Φ x y α) (Φ (x i))
    rw [hPhi0, mul_zero, abs_nonpos_iff] at habs
    simp [habs]

/-- Unconditional 1D subproblem optimality for the $\nu$-SVM Gram matrix
$Q = \mathrm{nuSVMGramMatrix}(\Phi, x, y)$, valid even when $Q_{ii} = 0$. -/
theorem dcdmCoordStep_isMinOn_coordLine_gram [Fintype ι] [DecidableEq ι]
    (Φ : X → H) (x : ι → X) (y : ι → ℝ) {ν : ℝ} {α : ι → ℝ}
    (hα : IsNuSVMDualFeasible ν α) (i : ι) :
    IsMinOn
      (fun t ↦ (1 / 2 : ℝ) *
        ((Function.update α i t) ⬝ᵥ ((nuSVMGramMatrix Φ x y) *ᵥ Function.update α i t)))
      (Set.Icc (dcdmCoordLower ν α i) (dcdmCoordUpper ι))
      (dcdmCoordStep (nuSVMGramMatrix Φ x y) ν i α i) := by
  rcases eq_or_lt_of_le (nuSVMGramMatrix_diag_nonneg Φ x y i) with h0 | hpos
  · rw [isMinOn_iff]
    intro t _
    have hG0 := nuSVMGramMatrix_mulVec_apply_eq_zero_of_diag_eq_zero Φ x y α h0.symm
    have hft := quadForm_update_single_eq (nuSVMGramMatrix_isSymm Φ x y) α i t
    have hftStar := quadForm_update_single_eq (nuSVMGramMatrix_isSymm Φ x y) α i
      (dcdmCoordStep (nuSVMGramMatrix Φ x y) ν i α i)
    rw [hft, hftStar, hG0, ← h0]
    ring_nf
    exact le_rfl
  · exact dcdmCoordStep_isMinOn_coordLine (nuSVMGramMatrix_isSymm Φ x y) hα hpos

/-- Monotone descent of the $\nu$-SVM dual objective under a DCDM coordinate step:
$F(\mathrm{dcdmCoordStep}(Q, \nu, i, \alpha)) \le F(\alpha)$. -/
theorem nuSVMDualObj_dcdmCoordStep_le [Fintype ι] [DecidableEq ι]
    (Φ : X → H) (x : ι → X) (y : ι → ℝ) {ν : ℝ} {α : ι → ℝ}
    (hα : IsNuSVMDualFeasible ν α) (i : ι) :
    nuSVMDualObj Φ x y (dcdmCoordStep (nuSVMGramMatrix Φ x y) ν i α) ≤
      nuSVMDualObj Φ x y α := by
  have hai_mem : α i ∈ Set.Icc (dcdmCoordLower ν α i) (dcdmCoordUpper ι) :=
    ⟨dcdmCoordLower_le_apply hα i, apply_le_dcdmCoordUpper hα i⟩
  have hmin := isMinOn_iff.mp (dcdmCoordStep_isMinOn_coordLine_gram Φ x y hα i) (α i) hai_mem
  rw [nuSVMDualObj_def, nuSVMDualObj_def,
    dcdmCoordStep_eq_update (nuSVMGramMatrix Φ x y) ν i α]
  simpa only [Function.update_eq_self] using hmin

/-- Strict descent of the $\nu$-SVM dual objective under a DCDM coordinate step whenever
$Q_{ii} > 0$, the coordinate interval is nondegenerate ($L_i(\alpha) < U(\iota)$), and the
projected coordinate gradient is nonzero ($G'_i(\alpha) \ne 0$). -/
theorem nuSVMDualObj_dcdmCoordStep_lt [Fintype ι] [DecidableEq ι]
    (Φ : X → H) (x : ι → X) (y : ι → ℝ) {ν : ℝ} {α : ι → ℝ}
    (hα : IsNuSVMDualFeasible ν α) {i : ι}
    (hQii : 0 < (nuSVMGramMatrix Φ x y) i i)
    (hLU : dcdmCoordLower ν α i < dcdmCoordUpper ι)
    (hG' : dcdmProjectedGrad (nuSVMGramMatrix Φ x y) ν α i ≠ 0) :
    nuSVMDualObj Φ x y (dcdmCoordStep (nuSVMGramMatrix Φ x y) ν i α) <
      nuSVMDualObj Φ x y α := by
  set Q := nuSVMGramMatrix Φ x y
  set tStar := dcdmCoordStep Q ν i α i
  have hai_mem : α i ∈ Set.Icc (dcdmCoordLower ν α i) (dcdmCoordUpper ι) :=
    ⟨dcdmCoordLower_le_apply hα i, apply_le_dcdmCoordUpper hα i⟩
  have hne : tStar ≠ α i := by
    dsimp [tStar]
    rw [dcdmCoordStep_apply_self_of_pos Q ν α hQii]
    set L := dcdmCoordLower ν α i
    set U := dcdmCoordUpper ι
    set G := dcdmCoordGrad Q α i
    set G' := dcdmProjectedGrad Q ν α i
    by_cases h1 : α i ≤ L
    · have hai_L : α i = L := le_antisymm h1 (dcdmCoordLower_le_apply hα i)
      have hG'_def : G' = min G 0 := dcdmProjectedGrad_of_le_lower Q ν α h1
      have hG'_neg : G' < 0 := lt_of_le_of_ne (hG'_def ▸ min_le_right _ _) hG'
      have hdiv_neg : G' / Q i i < 0 := div_neg_of_neg_of_pos hG'_neg hQii
      have hgt : L < min U (max (α i - G' / Q i i) L) :=
        lt_min hLU (lt_max_of_lt_left (by linarith))
      rw [hai_L] at hgt ⊢
      exact hgt.ne'
    · by_cases h2 : U ≤ α i
      · have hai_U : α i = U := le_antisymm (apply_le_dcdmCoordUpper hα i) h2
        have hG'_def : G' = max G 0 := dcdmProjectedGrad_of_upper_le Q ν α h1 h2
        have hG'_pos : 0 < G' := lt_of_le_of_ne (hG'_def ▸ le_max_right _ _) (Ne.symm hG')
        have hdiv_pos : 0 < G' / Q i i := div_pos hG'_pos hQii
        have hlt : min U (max (α i - G' / Q i i) L) < U :=
          min_lt_of_right_lt (max_lt (by linarith) hLU)
        rw [hai_U] at hlt ⊢
        exact hlt.ne
      · have hG'_def : G' = G := dcdmProjectedGrad_of_interior Q ν α h1 h2
        have hL_lt : L < α i := lt_of_not_ge h1
        have hU_gt : α i < U := lt_of_not_ge h2
        rcases lt_trichotomy G' 0 with hG'_neg | hG'_0 | hG'_pos
        · have hdiv_neg : G' / Q i i < 0 := div_neg_of_neg_of_pos hG'_neg hQii
          have hgt : α i < min U (max (α i - G' / Q i i) L) :=
            lt_min hU_gt (lt_max_of_lt_left (by linarith))
          exact hgt.ne'
        · exact absurd hG'_0 hG'
        · have hdiv_pos : 0 < G' / Q i i := div_pos hG'_pos hQii
          have hlt : min U (max (α i - G' / Q i i) L) < α i :=
            min_lt_of_right_lt (max_lt (by linarith) hL_lt)
          exact hlt.ne
  have hstep_upd : dcdmCoordStep Q ν i α = Function.update α i tStar :=
    dcdmCoordStep_eq_update Q ν i α
  have hft := quadForm_update_single_eq (nuSVMGramMatrix_isSymm Φ x y) α i (α i)
  have hftStar := quadForm_update_single_eq (nuSVMGramMatrix_isSymm Φ x y) α i tStar
  have hdiff :
      nuSVMDualObj Φ x y α - nuSVMDualObj Φ x y (dcdmCoordStep Q ν i α) =
        (dcdmCoordGrad Q α i + Q i i * (tStar - α i)) * (α i - tStar) +
          (1 / 2 : ℝ) * Q i i * (α i - tStar) ^ 2 := by
    rw [nuSVMDualObj_def, nuSVMDualObj_def, hstep_upd]
    have hself :
        (1 / 2 : ℝ) * ((Function.update α i (α i)) ⬝ᵥ (Q *ᵥ Function.update α i (α i))) =
          (1 / 2 : ℝ) * (α ⬝ᵥ (Q *ᵥ α)) := by
      rw [Function.update_eq_self]
    rw [← hself, hft, hftStar, dcdmCoordGrad_def]
    ring
  have hvi :
      0 ≤ (dcdmCoordGrad Q α i + Q i i * (tStar - α i)) * (α i - tStar) :=
    dcdm_variational_ineq_pos Q hα hQii hai_mem
  have hsq : 0 < (1 / 2 : ℝ) * Q i i * (α i - tStar) ^ 2 := by
    have hne' : α i - tStar ≠ 0 := sub_ne_zero.mpr hne.symm
    positivity
  linarith

end SubproblemAndDescent

section FixedPointAndOptimality

variable {X H ι : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Coordinate fixed-point equivalence: when $Q_{ii} > 0$, $\alpha$ is dual feasible, and
$L_i(\alpha) < U(\iota)$, a DCDM step on coordinate $i$ leaves $\alpha$ unchanged if and only if
the projected coordinate gradient vanishes ($G'_i(\alpha) = 0$). -/
theorem dcdmCoordStep_eq_self_iff_projectedGrad_eq_zero [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) {ν : ℝ} {α : ι → ℝ} (hα : IsNuSVMDualFeasible ν α)
    {i : ι} (hQii : 0 < Q i i) (hLU : dcdmCoordLower ν α i < dcdmCoordUpper ι) :
    dcdmCoordStep Q ν i α = α ↔ dcdmProjectedGrad Q ν α i = 0 := by
  constructor
  · intro hstep
    by_contra hG'
    have hself : dcdmCoordStep Q ν i α i = α i := congrFun hstep i
    rw [dcdmCoordStep_apply_self_of_pos Q ν α hQii] at hself
    set L := dcdmCoordLower ν α i
    set U := dcdmCoordUpper ι
    set G := dcdmCoordGrad Q α i
    set G' := dcdmProjectedGrad Q ν α i
    by_cases h1 : α i ≤ L
    · have hai_L : α i = L := le_antisymm h1 (dcdmCoordLower_le_apply hα i)
      have hG'_def : G' = min G 0 := dcdmProjectedGrad_of_le_lower Q ν α h1
      have hG'_neg : G' < 0 := lt_of_le_of_ne (hG'_def ▸ min_le_right _ _) hG'
      have hdiv_neg : G' / Q i i < 0 := div_neg_of_neg_of_pos hG'_neg hQii
      have hgt : L < min U (max (α i - G' / Q i i) L) :=
        lt_min hLU (lt_max_of_lt_left (by linarith))
      linarith
    · by_cases h2 : U ≤ α i
      · have hai_U : α i = U := le_antisymm (apply_le_dcdmCoordUpper hα i) h2
        have hG'_def : G' = max G 0 := dcdmProjectedGrad_of_upper_le Q ν α h1 h2
        have hG'_pos : 0 < G' := lt_of_le_of_ne (hG'_def ▸ le_max_right _ _) (Ne.symm hG')
        have hdiv_pos : 0 < G' / Q i i := div_pos hG'_pos hQii
        have hlt : min U (max (α i - G' / Q i i) L) < U :=
          min_lt_of_right_lt (max_lt (by linarith) hLU)
        linarith
      · have hG'_def : G' = G := dcdmProjectedGrad_of_interior Q ν α h1 h2
        have hL_lt : L < α i := lt_of_not_ge h1
        have hU_gt : α i < U := lt_of_not_ge h2
        rcases lt_trichotomy G' 0 with hG'_neg | hG'_0 | hG'_pos
        · have hdiv_neg : G' / Q i i < 0 := div_neg_of_neg_of_pos hG'_neg hQii
          have hgt : α i < min U (max (α i - G' / Q i i) L) :=
            lt_min hU_gt (lt_max_of_lt_left (by linarith))
          linarith
        · exact hG' hG'_0
        · have hdiv_pos : 0 < G' / Q i i := div_pos hG'_pos hQii
          have hlt : min U (max (α i - G' / Q i i) L) < α i :=
            min_lt_of_right_lt (max_lt (by linarith) hL_lt)
          linarith
  · intro hG'
    have hstep_self : dcdmCoordStep Q ν i α i = α i := by
      rw [dcdmCoordStep_apply_self_of_pos Q ν α hQii, hG', zero_div, sub_zero]
      have hmax : max (α i) (dcdmCoordLower ν α i) = α i :=
        max_eq_left (dcdmCoordLower_le_apply hα i)
      rw [hmax, min_eq_right (apply_le_dcdmCoordUpper hα i)]
    rw [dcdmCoordStep_eq_update Q ν i α, hstep_self, Function.update_eq_self]

/-- Every global dual optimal solution $\alpha^* \in \arg\min_{\alpha \in \mathcal{A}_\nu}
F(\alpha)$ is a coordinate-wise fixed point of `dcdmCoordStep`. -/
theorem isNuSVMDualOpt_imp_forall_dcdmCoordStep_eq [Fintype ι] [DecidableEq ι]
    {Φ : X → H} {x : ι → X} {y : ι → ℝ} {ν : ℝ} {α : ι → ℝ}
    (hQ : ∀ i, 0 < (nuSVMGramMatrix Φ x y) i i)
    (hopt : IsNuSVMDualOpt Φ x y ν α) (i : ι) :
    dcdmCoordStep (nuSVMGramMatrix Φ x y) ν i α = α := by
  set Q := nuSVMGramMatrix Φ x y
  set tStar := dcdmCoordStep Q ν i α i
  have hfeas_step : IsNuSVMDualFeasible ν (dcdmCoordStep Q ν i α) :=
    isNuSVMDualFeasible_dcdmCoordStep Q hopt.1 i
  have hopt_le : nuSVMDualObj Φ x y α ≤ nuSVMDualObj Φ x y (dcdmCoordStep Q ν i α) :=
    hopt.2 _ hfeas_step
  have hai_mem : α i ∈ Set.Icc (dcdmCoordLower ν α i) (dcdmCoordUpper ι) :=
    ⟨dcdmCoordLower_le_apply hopt.1 i, apply_le_dcdmCoordUpper hopt.1 i⟩
  have hstep_upd : dcdmCoordStep Q ν i α = Function.update α i tStar :=
    dcdmCoordStep_eq_update Q ν i α
  have hft := quadForm_update_single_eq (nuSVMGramMatrix_isSymm Φ x y) α i (α i)
  have hftStar := quadForm_update_single_eq (nuSVMGramMatrix_isSymm Φ x y) α i tStar
  have hdiff :
      nuSVMDualObj Φ x y α - nuSVMDualObj Φ x y (dcdmCoordStep Q ν i α) =
        (dcdmCoordGrad Q α i + Q i i * (tStar - α i)) * (α i - tStar) +
          (1 / 2 : ℝ) * Q i i * (α i - tStar) ^ 2 := by
    rw [nuSVMDualObj_def, nuSVMDualObj_def, hstep_upd]
    have hself :
        (1 / 2 : ℝ) * ((Function.update α i (α i)) ⬝ᵥ (Q *ᵥ Function.update α i (α i))) =
          (1 / 2 : ℝ) * (α ⬝ᵥ (Q *ᵥ α)) := by
      rw [Function.update_eq_self]
    rw [← hself, hft, hftStar, dcdmCoordGrad_def]
    ring
  have hvi :
      0 ≤ (dcdmCoordGrad Q α i + Q i i * (tStar - α i)) * (α i - tStar) :=
    dcdm_variational_ineq_pos Q hopt.1 (hQ i) hai_mem
  have hsq_le : (1 / 2 : ℝ) * Q i i * (α i - tStar) ^ 2 ≤ 0 := by linarith
  have hsq_ge : 0 ≤ (1 / 2 : ℝ) * Q i i * (α i - tStar) ^ 2 := by
    have hQii := hQ i
    positivity
  have hsq_zero : (1 / 2 : ℝ) * Q i i * (α i - tStar) ^ 2 = 0 := le_antisymm hsq_le hsq_ge
  have hQii_ne : (1 / 2 : ℝ) * Q i i ≠ 0 := by
    have hQii := hQ i
    positivity
  have hdiff_zero : α i - tStar = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq_zero).resolve_left hQii_ne)
  have htStar_eq : tStar = α i := (sub_eq_zero.mp hdiff_zero).symm
  rw [hstep_upd, htStar_eq, Function.update_eq_self]

/-- Global dual optimality characterization: when $Q_{ii} > 0$ for all $i$, $\alpha$ is dual
feasible with strictly positive sum slack $\nu < \sum_i \alpha_i$, global dual optimality
`IsNuSVMDualOpt Φ x y ν α` is equivalent to $\alpha$ being a fixed point of every coordinate step
`dcdmCoordStep (nuSVMGramMatrix Φ x y) ν i`. -/
theorem isNuSVMDualOpt_iff_forall_dcdmCoordStep_eq [Fintype ι] [DecidableEq ι]
    {Φ : X → H} {x : ι → X} {y : ι → ℝ} {ν : ℝ} {α : ι → ℝ}
    (hQ : ∀ i, 0 < (nuSVMGramMatrix Φ x y) i i)
    (hα : IsNuSVMDualFeasible ν α) (hsum : ν < ∑ i : ι, α i) :
    IsNuSVMDualOpt Φ x y ν α ↔
      ∀ i, dcdmCoordStep (nuSVMGramMatrix Φ x y) ν i α = α := by
  refine ⟨fun hopt ↦ isNuSVMDualOpt_imp_forall_dcdmCoordStep_eq hQ hopt, fun hstep ↦ ⟨hα, ?_⟩⟩
  rcases isEmpty_or_nonempty ι with hempty | hne
  · intro β _
    have hβα : β = α := Subsingleton.elim β α
    rw [hβα]
  · intro β hβ
    set Q := nuSVMGramMatrix Φ x y
    have hterm_nonneg : ∀ i : ι, 0 ≤ (Q *ᵥ α) i * (β i - α i) := by
      intro i
      have hLU := dcdmCoordLower_lt_dcdmCoordUpper_of_sum_gt hα hsum i
      have hG'0 : dcdmProjectedGrad Q ν α i = 0 :=
        (dcdmCoordStep_eq_self_iff_projectedGrad_eq_zero Q hα (hQ i) hLU).mp (hstep i)
      have herase : ∑ k ∈ Finset.univ.erase i, α k + α i = ∑ k : ι, α k :=
        Finset.sum_erase_add Finset.univ α (Finset.mem_univ i)
      have hlt_ai : ν - ∑ k ∈ Finset.univ.erase i, α k < α i := by linarith
      rcases eq_or_lt_of_le (hα.2 i).1 with hai0 | hai_pos
      · have hL0 : dcdmCoordLower ν α i = 0 := by
          rw [dcdmCoordLower_def]
          exact max_eq_left (by linarith)
        have hleL : α i ≤ dcdmCoordLower ν α i := by linarith
        have hmin0 : min (dcdmCoordGrad Q α i) 0 = 0 := by
          rwa [dcdmProjectedGrad_of_le_lower Q ν α hleL] at hG'0
        have hG_ge : 0 ≤ (Q *ᵥ α) i := min_eq_right_iff.mp hmin0
        have hdiff_ge : 0 ≤ β i - α i := by linarith [(hβ.2 i).1]
        exact mul_nonneg hG_ge hdiff_ge
      · have hL_lt : dcdmCoordLower ν α i < α i := by
          rw [dcdmCoordLower_def]
          exact max_lt hai_pos hlt_ai
        have hnot1 : ¬ (α i ≤ dcdmCoordLower ν α i) := not_le.mpr hL_lt
        rcases eq_or_lt_of_le (hα.2 i).2 with haiU | hai_ltU
        · have hgeU : dcdmCoordUpper ι ≤ α i := by
            rw [dcdmCoordUpper_def]
            exact haiU.ge
          have hmax0 : max (dcdmCoordGrad Q α i) 0 = 0 := by
            rwa [dcdmProjectedGrad_of_upper_le Q ν α hnot1 hgeU] at hG'0
          have hG_le : (Q *ᵥ α) i ≤ 0 := max_eq_right_iff.mp hmax0
          have hdiff_le : β i - α i ≤ 0 := by linarith [(hβ.2 i).2]
          exact mul_nonneg_of_nonpos_of_nonpos hG_le hdiff_le
        · have hnot2 : ¬ (dcdmCoordUpper ι ≤ α i) := by
            rw [dcdmCoordUpper_def]
            exact not_le.mpr hai_ltU
          have hG0 : (Q *ᵥ α) i = 0 := by
            rwa [dcdmProjectedGrad_of_interior Q ν α hnot1 hnot2] at hG'0
          rw [hG0, zero_mul]
    have hlin : 0 ≤ (Q *ᵥ α) ⬝ᵥ (β - α) := by
      simp only [dotProduct, Pi.sub_apply]
      exact Finset.sum_nonneg fun i _ ↦ hterm_nonneg i
    have hQsymm : Q.IsSymm := nuSVMGramMatrix_isSymm Φ x y
    have hconv :
        nuSVMDualObj Φ x y β - nuSVMDualObj Φ x y α =
          (Q *ᵥ α) ⬝ᵥ (β - α) + (1 / 2 : ℝ) * ‖nuSVMPrimalWeight Φ x y (β - α)‖ ^ 2 := by
      rw [nuSVMDualObj_def, nuSVMDualObj_def]
      have hαβ : α ⬝ᵥ (Q *ᵥ β) = (Q *ᵥ α) ⬝ᵥ β := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hQsymm.eq, dotProduct_comm]
      have hsub_bilin :
          (β - α) ⬝ᵥ (Q *ᵥ (β - α)) =
            β ⬝ᵥ (Q *ᵥ β) - (Q *ᵥ α) ⬝ᵥ β - (Q *ᵥ α) ⬝ᵥ β + α ⬝ᵥ (Q *ᵥ α) := by
        rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hαβ,
          dotProduct_comm β (Q *ᵥ α)]
        ring
      have hsub_lin : (Q *ᵥ α) ⬝ᵥ (β - α) = (Q *ᵥ α) ⬝ᵥ β - α ⬝ᵥ (Q *ᵥ α) := by
        rw [dotProduct_sub, dotProduct_comm (Q *ᵥ α) α]
      have hnorm :
          (β - α) ⬝ᵥ (Q *ᵥ (β - α)) = ‖nuSVMPrimalWeight Φ x y (β - α)‖ ^ 2 := by
        rw [dotProduct_nuSVMGramMatrix_mulVec, real_inner_self_eq_norm_sq]
      rw [← hnorm, hsub_bilin, hsub_lin]
      ring
    have hnorm_nn : 0 ≤ (1 / 2 : ℝ) * ‖nuSVMPrimalWeight Φ x y (β - α)‖ ^ 2 := by positivity
    linarith

end FixedPointAndOptimality

section SumSlackCounterexample

/-- Necessity of the strict sum-slack condition $\nu < \sum_i \alpha_i$ in
`isNuSVMDualOpt_iff_forall_dcdmCoordStep_eq`: on $\iota = \mathrm{Fin}\ 2$, $H = \mathbb{R}$,
$\Phi = \mathrm{id}$, $x = (2, 1)$, $y = (1, 1)$, and $\nu = 1/2$, we have $Q_{ii} > 0$ for all
$i$, and $\alpha = (1/2, 0)$ is dual feasible with $\sum_i \alpha_i = \nu$ and is a fixed point of
every single-coordinate DCDM step `dcdmCoordStep`, yet $\alpha$ is not dual optimal since
$\alpha^* = (0, 1/2)$ attains strictly smaller dual objective ($1/8 < 1/2$). -/
theorem exists_dcdm_fixedPoint_not_dualOpt_at_sum_eq_nu :
    ∃ (Φ : ℝ → ℝ) (x : Fin 2 → ℝ) (y : Fin 2 → ℝ) (ν : ℝ) (α : Fin 2 → ℝ),
      (∀ i, 0 < (nuSVMGramMatrix Φ x y) i i) ∧
      IsNuSVMDualFeasible ν α ∧
      ∑ i : Fin 2, α i = ν ∧
      (∀ i, dcdmCoordStep (nuSVMGramMatrix Φ x y) ν i α = α) ∧
      ¬ IsNuSVMDualOpt Φ x y ν α := by
  refine ⟨(@id ℝ), (![2, 1] : Fin 2 → ℝ), (![1, 1] : Fin 2 → ℝ), 1 / 2,
    (![1 / 2, 0] : Fin 2 → ℝ), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [nuSVMGramMatrix_apply]
  · refine ⟨by simp [Fin.sum_univ_two], fun i ↦ ?_⟩
    fin_cases i <;> norm_num
  · simp [Fin.sum_univ_two]
  · intro i
    have hstep : dcdmCoordStep (nuSVMGramMatrix (@id ℝ) (![2, 1] : Fin 2 → ℝ)
        (![1, 1] : Fin 2 → ℝ)) (1 / 2) i (![1 / 2, 0] : Fin 2 → ℝ) i =
        (![1 / 2, 0] : Fin 2 → ℝ) i := by
      fin_cases i <;>
        simp [dcdmCoordStep_apply_self, dcdmProjectedGrad_def, dcdmCoordLower_def,
          dcdmCoordUpper_def, dcdmCoordGrad_def, nuSVMGramMatrix_apply, Fin.sum_univ_two,
          Matrix.mulVec, dotProduct]
    ext j
    by_cases hj : j = i
    · subst hj; exact hstep
    · simp [dcdmCoordStep_apply_of_ne _ _ hj]
  · intro hopt
    have hfeas' : IsNuSVMDualFeasible (1 / 2 : ℝ) (![0, 1 / 2] : Fin 2 → ℝ) :=
      ⟨by simp [Fin.sum_univ_two], fun i ↦ by fin_cases i <;> norm_num⟩
    have hle := hopt.2 (![0, 1 / 2] : Fin 2 → ℝ) hfeas'
    have h1 : nuSVMDualObj (@id ℝ) (![2, 1] : Fin 2 → ℝ) (![1, 1] : Fin 2 → ℝ)
        (![1 / 2, 0] : Fin 2 → ℝ) = 1 / 2 := by
      simp [nuSVMDualObj_eq_half_norm_sq, nuSVMPrimalWeight_def, signedFeature_def,
        Fin.sum_univ_two]
    have h2 : nuSVMDualObj (@id ℝ) (![2, 1] : Fin 2 → ℝ) (![1, 1] : Fin 2 → ℝ)
        (![0, 1 / 2] : Fin 2 → ℝ) = 1 / 8 := by
      simp [nuSVMDualObj_eq_half_norm_sq, nuSVMPrimalWeight_def, signedFeature_def,
        Fin.sum_univ_two]; norm_num
    linarith

end SumSlackCounterexample

section GeneralAndReducedDCDM

variable {κ : Type*}

/-- Feasibility predicate for box- and sum-constrained quadratic programming:
$\bar{\nu} \le \sum_i \alpha_i$ and $0 \le \alpha_i \le U$ for all $i \in \kappa$. -/
def IsDCDMGeneralFeasible [Fintype κ] (νBar U : ℝ) (α : κ → ℝ) : Prop :=
  νBar ≤ ∑ i : κ, α i ∧ ∀ i : κ, 0 ≤ α i ∧ α i ≤ U

/-- Quadratic-plus-linear objective $\frac{1}{2} \alpha^\top Q \alpha + f^\top \alpha$. -/
noncomputable def dcdmGeneralObj [Fintype κ] (Q : Matrix κ κ ℝ) (f α : κ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (α ⬝ᵥ (Q *ᵥ α)) + f ⬝ᵥ α

lemma dcdmGeneralObj_def [Fintype κ] (Q : Matrix κ κ ℝ) (f α : κ → ℝ) :
    dcdmGeneralObj Q f α = (1 / 2 : ℝ) * (α ⬝ᵥ (Q *ᵥ α)) + f ⬝ᵥ α := by rfl

/-- Global optimality for the general quadratic-plus-linear program over
`IsDCDMGeneralFeasible νBar U`. -/
def IsDCDMGeneralOpt [Fintype κ] (Q : Matrix κ κ ℝ) (f : κ → ℝ)
    (νBar U : ℝ) (αStar : κ → ℝ) : Prop :=
  IsDCDMGeneralFeasible νBar U αStar ∧
    ∀ α, IsDCDMGeneralFeasible νBar U α → dcdmGeneralObj Q f αStar ≤ dcdmGeneralObj Q f α

/-- Coordinate lower bound $\max(0, \bar{\nu} - \sum_{k \ne i} \alpha_k)$ for general DCDM. -/
noncomputable def dcdmGeneralCoordLower [Fintype κ] [DecidableEq κ]
    (νBar : ℝ) (α : κ → ℝ) (i : κ) : ℝ :=
  max 0 (νBar - ∑ k ∈ Finset.univ.erase i, α k)

lemma dcdmGeneralCoordLower_def [Fintype κ] [DecidableEq κ]
    (νBar : ℝ) (α : κ → ℝ) (i : κ) :
    dcdmGeneralCoordLower νBar α i = max 0 (νBar - ∑ k ∈ Finset.univ.erase i, α k) := by rfl

theorem dcdmGeneralCoordLower_le_apply [Fintype κ] [DecidableEq κ]
    {νBar U : ℝ} {α : κ → ℝ} (hα : IsDCDMGeneralFeasible νBar U α) (i : κ) :
    dcdmGeneralCoordLower νBar α i ≤ α i := by
  have herase : ∑ k ∈ Finset.univ.erase i, α k + α i = ∑ k : κ, α k :=
    Finset.sum_erase_add Finset.univ α (Finset.mem_univ i)
  refine max_le (hα.2 i).1 ?_
  linarith [hα.1]

theorem dcdmGeneralCoordLower_le_upper [Fintype κ] [DecidableEq κ]
    {νBar U : ℝ} {α : κ → ℝ} (hα : IsDCDMGeneralFeasible νBar U α) (i : κ) :
    dcdmGeneralCoordLower νBar α i ≤ U :=
  (dcdmGeneralCoordLower_le_apply hα i).trans (hα.2 i).2

theorem isDCDMGeneralFeasible_update_of_mem_Icc [Fintype κ] [DecidableEq κ]
    {νBar U : ℝ} {α : κ → ℝ} (hα : IsDCDMGeneralFeasible νBar U α) {i : κ} {t : ℝ}
    (ht : t ∈ Set.Icc (dcdmGeneralCoordLower νBar α i) U) :
    IsDCDMGeneralFeasible νBar U (Function.update α i t) := by
  refine ⟨?_, fun k ↦ ?_⟩
  · have hsum :
        ∑ k : κ, Function.update α i t k = ∑ k ∈ Finset.univ.erase i, α k + t := by
      rw [← Finset.sum_erase_add Finset.univ (Function.update α i t) (Finset.mem_univ i),
        Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      exact Function.update_of_ne (Finset.ne_of_mem_erase hk) t α
    have hlow : νBar - ∑ k ∈ Finset.univ.erase i, α k ≤ t :=
      (le_max_right 0 _).trans ht.1
    linarith
  · by_cases hki : k = i
    · subst hki
      rw [Function.update_self]
      exact ⟨(le_max_left 0 _).trans ht.1, ht.2⟩
    · rw [Function.update_of_ne hki]
      exact hα.2 k

theorem dcdmGeneralCoordLower_lt_upper_of_sum_gt [Fintype κ] [DecidableEq κ]
    {νBar U : ℝ} (hU : 0 < U) {α : κ → ℝ} (hα : IsDCDMGeneralFeasible νBar U α)
    (hsum : νBar < ∑ k : κ, α k) (i : κ) :
    dcdmGeneralCoordLower νBar α i < U := by
  have herase : ∑ k ∈ Finset.univ.erase i, α k + α i = ∑ k : κ, α k :=
    Finset.sum_erase_add Finset.univ α (Finset.mem_univ i)
  exact max_lt hU (by linarith [(hα.2 i).2])

/-- Coordinate partial derivative $G_i(\alpha) = (Q \alpha)_i + f_i$ for general DCDM. -/
def dcdmGeneralCoordGrad [Fintype κ] (Q : Matrix κ κ ℝ) (f α : κ → ℝ) (i : κ) : ℝ :=
  (Q *ᵥ α) i + f i

lemma dcdmGeneralCoordGrad_def [Fintype κ] (Q : Matrix κ κ ℝ) (f α : κ → ℝ) (i : κ) :
    dcdmGeneralCoordGrad Q f α i = (Q *ᵥ α) i + f i := by rfl

/-- Projected coordinate gradient for general box- and sum-constrained DCDM. -/
noncomputable def dcdmGeneralProjectedGrad [Fintype κ] [DecidableEq κ]
    (Q : Matrix κ κ ℝ) (f : κ → ℝ) (νBar U : ℝ) (α : κ → ℝ) (i : κ) : ℝ :=
  if α i ≤ dcdmGeneralCoordLower νBar α i then
    min (dcdmGeneralCoordGrad Q f α i) 0
  else if U ≤ α i then
    max (dcdmGeneralCoordGrad Q f α i) 0
  else
    dcdmGeneralCoordGrad Q f α i

lemma dcdmGeneralProjectedGrad_def [Fintype κ] [DecidableEq κ]
    (Q : Matrix κ κ ℝ) (f : κ → ℝ) (νBar U : ℝ) (α : κ → ℝ) (i : κ) :
    dcdmGeneralProjectedGrad Q f νBar U α i =
      if α i ≤ dcdmGeneralCoordLower νBar α i then
        min (dcdmGeneralCoordGrad Q f α i) 0
      else if U ≤ α i then
        max (dcdmGeneralCoordGrad Q f α i) 0
      else
        dcdmGeneralCoordGrad Q f α i := by rfl

private lemma dcdmGeneralProjectedGrad_of_le_lower [Fintype κ] [DecidableEq κ]
    (Q : Matrix κ κ ℝ) (f : κ → ℝ) (νBar U : ℝ) (α : κ → ℝ) {i : κ}
    (h : α i ≤ dcdmGeneralCoordLower νBar α i) :
    dcdmGeneralProjectedGrad Q f νBar U α i = min (dcdmGeneralCoordGrad Q f α i) 0 := by
  simp [dcdmGeneralProjectedGrad_def, h]

private lemma dcdmGeneralProjectedGrad_of_upper_le [Fintype κ] [DecidableEq κ]
    (Q : Matrix κ κ ℝ) (f : κ → ℝ) (νBar U : ℝ) (α : κ → ℝ) {i : κ}
    (h1 : ¬ (α i ≤ dcdmGeneralCoordLower νBar α i)) (h2 : U ≤ α i) :
    dcdmGeneralProjectedGrad Q f νBar U α i = max (dcdmGeneralCoordGrad Q f α i) 0 := by
  simp [dcdmGeneralProjectedGrad_def, h1, h2]

private lemma dcdmGeneralProjectedGrad_of_interior [Fintype κ] [DecidableEq κ]
    (Q : Matrix κ κ ℝ) (f : κ → ℝ) (νBar U : ℝ) (α : κ → ℝ) {i : κ}
    (h1 : ¬ (α i ≤ dcdmGeneralCoordLower νBar α i)) (h2 : ¬ (U ≤ α i)) :
    dcdmGeneralProjectedGrad Q f νBar U α i = dcdmGeneralCoordGrad Q f α i := by
  simp [dcdmGeneralProjectedGrad_def, h1, h2]

/-- Single-coordinate DCDM update step for general quadratic-plus-linear objectives
$\frac{1}{2}\alpha^\top Q \alpha + f^\top \alpha$ over `IsDCDMGeneralFeasible νBar U`. -/
noncomputable def dcdmGeneralCoordStep [Fintype κ] [DecidableEq κ]
    (Q : Matrix κ κ ℝ) (f : κ → ℝ) (νBar U : ℝ) (i : κ) (α : κ → ℝ) : κ → ℝ :=
  Function.update α i <|
    if 0 < Q i i then
      min U (max (α i - dcdmGeneralProjectedGrad Q f νBar U α i / Q i i)
        (dcdmGeneralCoordLower νBar α i))
    else
      α i

lemma dcdmGeneralCoordStep_def [Fintype κ] [DecidableEq κ]
    (Q : Matrix κ κ ℝ) (f : κ → ℝ) (νBar U : ℝ) (i : κ) (α : κ → ℝ) :
    dcdmGeneralCoordStep Q f νBar U i α = Function.update α i (if 0 < Q i i then
      min U (max (α i - dcdmGeneralProjectedGrad Q f νBar U α i / Q i i)
        (dcdmGeneralCoordLower νBar α i)) else α i) := by rfl

@[simp] lemma dcdmGeneralCoordStep_apply_self [Fintype κ] [DecidableEq κ]
    (Q : Matrix κ κ ℝ) (f : κ → ℝ) (νBar U : ℝ) (i : κ) (α : κ → ℝ) :
    dcdmGeneralCoordStep Q f νBar U i α i = if 0 < Q i i then
      min U (max (α i - dcdmGeneralProjectedGrad Q f νBar U α i / Q i i)
        (dcdmGeneralCoordLower νBar α i)) else α i := Function.update_self i _ α

@[simp] lemma dcdmGeneralCoordStep_apply_of_ne [Fintype κ] [DecidableEq κ]
    (Q : Matrix κ κ ℝ) (f : κ → ℝ) (νBar U : ℝ) {i k : κ} (hki : k ≠ i) (α : κ → ℝ) :
    dcdmGeneralCoordStep Q f νBar U i α k = α k := Function.update_of_ne hki _ α

private lemma dcdmGeneralCoordStep_apply_self_of_pos [Fintype κ] [DecidableEq κ]
    (Q : Matrix κ κ ℝ) (f : κ → ℝ) (νBar U : ℝ) (α : κ → ℝ) {i : κ} (hQii : 0 < Q i i) :
    dcdmGeneralCoordStep Q f νBar U i α i = min U
      (max (α i - dcdmGeneralProjectedGrad Q f νBar U α i / Q i i)
        (dcdmGeneralCoordLower νBar α i)) := by simp [dcdmGeneralCoordStep_apply_self, hQii]

private lemma dcdmGeneralCoordStep_eq_update [Fintype κ] [DecidableEq κ]
    (Q : Matrix κ κ ℝ) (f : κ → ℝ) (νBar U : ℝ) (i : κ) (α : κ → ℝ) :
    dcdmGeneralCoordStep Q f νBar U i α =
      Function.update α i (dcdmGeneralCoordStep Q f νBar U i α i) := by
  rw [dcdmGeneralCoordStep_apply_self, dcdmGeneralCoordStep_def]

/-- Feasibility invariance for general DCDM coordinate steps. -/
theorem isDCDMGeneralFeasible_dcdmGeneralCoordStep [Fintype κ] [DecidableEq κ]
    (Q : Matrix κ κ ℝ) (f : κ → ℝ) {νBar U : ℝ} {α : κ → ℝ}
    (hα : IsDCDMGeneralFeasible νBar U α) (i : κ) :
    IsDCDMGeneralFeasible νBar U (dcdmGeneralCoordStep Q f νBar U i α) := by
  rw [dcdmGeneralCoordStep_def]; split_ifs
  · exact isDCDMGeneralFeasible_update_of_mem_Icc hα
      ⟨le_min (dcdmGeneralCoordLower_le_upper hα i) (le_max_right _ _), min_le_left _ _⟩
  · simpa [Function.update_eq_self] using hα

/-- Exact 1D expansion of $\frac{1}{2}\alpha^\top Q \alpha + f^\top \alpha$ along coordinate $i$.
-/
theorem dcdmGeneralObj_update_single_eq [Fintype κ] [DecidableEq κ]
    {Q : Matrix κ κ ℝ} (hQ : Q.IsSymm) (f α : κ → ℝ) (i : κ) (t : ℝ) :
    dcdmGeneralObj Q f (Function.update α i t) = dcdmGeneralObj Q f α +
      dcdmGeneralCoordGrad Q f α i * (t - α i) + (1 / 2 : ℝ) * Q i i * (t - α i) ^ 2 := by
  have hquad := quadForm_update_single_eq hQ α i t
  have hlin : f ⬝ᵥ Function.update α i t = f ⬝ᵥ α + f i * (t - α i) := by
    rw [update_eq_add_single, dotProduct_add, dotProduct_single]
  rw [dcdmGeneralObj_def, dcdmGeneralObj_def, dcdmGeneralCoordGrad_def, hquad, hlin]; ring

private lemma dcdmGeneral_variational_ineq_pos [Fintype κ] [DecidableEq κ]
    (Q : Matrix κ κ ℝ) (f : κ → ℝ) {νBar U : ℝ} {α : κ → ℝ}
    (hα : IsDCDMGeneralFeasible νBar U α) {i : κ} (hQii : 0 < Q i i) {t : ℝ}
    (ht : t ∈ Set.Icc (dcdmGeneralCoordLower νBar α i) U) :
    0 ≤ (dcdmGeneralCoordGrad Q f α i + Q i i * (dcdmGeneralCoordStep Q f νBar U i α i - α i)) *
      (t - dcdmGeneralCoordStep Q f νBar U i α i) := by
  set L := dcdmGeneralCoordLower νBar α i
  set G := dcdmGeneralCoordGrad Q f α i
  set G' := dcdmGeneralProjectedGrad Q f νBar U α i
  set u := α i - G' / Q i i
  have hL_le : L ≤ α i := dcdmGeneralCoordLower_le_apply hα i
  have hU_ge : α i ≤ U := (hα.2 i).2
  rw [dcdmGeneralCoordStep_apply_self_of_pos Q f νBar U α hQii]
  change 0 ≤ (G + Q i i * (min U (max u L) - α i)) * (t - min U (max u L))
  have hu_eq : G + Q i i * (u - α i) = G - G' := by dsimp [u]; field_simp [hQii.ne']; ring
  by_cases h1 : α i ≤ L
  · have hai_L : α i = L := le_antisymm h1 hL_le
    have hG' := dcdmGeneralProjectedGrad_of_le_lower Q f νBar U α h1
    by_cases hG : G ≤ 0
    · have hG'G : G' = G := hG'.trans (min_eq_left hG)
      have hu_ge_L : L ≤ u := by
        have : G' / Q i i ≤ 0 := div_nonpos_of_nonpos_of_nonneg (hG'G ▸ hG) hQii.le
        dsimp [u]; linarith
      rw [max_eq_left hu_ge_L]
      by_cases huU : u ≤ U
      · rw [min_eq_right huU, hu_eq, hG'G, sub_self, zero_mul]
      · rw [min_eq_left (not_le.mp huU).le]
        exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith [hu_eq, hG'G]) (sub_nonpos.mpr ht.2)
    · have hG'0 : G' = 0 := hG'.trans (min_eq_right (not_le.mp hG).le)
      have hu_eq_L : u = L := by dsimp [u]; rw [hG'0, zero_div, sub_zero, hai_L]
      rw [hu_eq_L, max_self, min_eq_right (hai_L ▸ hU_ge)]
      exact mul_nonneg (by rw [hai_L]; linarith [not_le.mp hG]) (sub_nonneg.mpr ht.1)
  · by_cases h2 : U ≤ α i
    · have hai_U : α i = U := le_antisymm hU_ge h2
      have hG' := dcdmGeneralProjectedGrad_of_upper_le Q f νBar U α h1 h2
      by_cases hG : 0 ≤ G
      · have hG'G : G' = G := hG'.trans (max_eq_left hG)
        have hu_le_U : u ≤ U := by
          have : 0 ≤ G' / Q i i := div_nonneg (hG'G ▸ hG) hQii.le
          dsimp [u]; linarith
        by_cases hLu : L ≤ u
        · rw [max_eq_left hLu, min_eq_right hu_le_U, hu_eq, hG'G, sub_self, zero_mul]
        · rw [max_eq_right (not_le.mp hLu).le, min_eq_right (hL_le.trans hU_ge)]
          exact mul_nonneg (by nlinarith [hu_eq, hG'G]) (sub_nonneg.mpr ht.1)
      · have hG'0 : G' = 0 := hG'.trans (max_eq_right (not_le.mp hG).le)
        have hu_eq_U : u = U := by dsimp [u]; rw [hG'0, zero_div, sub_zero, hai_U]
        rw [hu_eq_U, max_eq_left (hai_U ▸ hL_le), min_self]
        exact mul_nonneg_of_nonpos_of_nonpos (by rw [hai_U]; linarith [not_le.mp hG])
          (sub_nonpos.mpr ht.2)
    · have hG'G : G' = G := dcdmGeneralProjectedGrad_of_interior Q f νBar U α h1 h2
      by_cases hLu : L ≤ u
      · rw [max_eq_left hLu]
        by_cases huU : u ≤ U
        · rw [min_eq_right huU, hu_eq, hG'G, sub_self, zero_mul]
        · rw [min_eq_left (not_le.mp huU).le]
          exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith [hu_eq, hG'G]) (sub_nonpos.mpr ht.2)
      · rw [max_eq_right (not_le.mp hLu).le, min_eq_right (hL_le.trans hU_ge)]
        exact mul_nonneg (by nlinarith [hu_eq, hG'G]) (sub_nonneg.mpr ht.1)

/-- Exact 1D subproblem optimality for general quadratic-plus-linear DCDM. -/
theorem dcdmGeneralCoordStep_isMinOn_coordLine [Fintype κ] [DecidableEq κ]
    {Q : Matrix κ κ ℝ} (hQ : Q.IsSymm) (f : κ → ℝ) {νBar U : ℝ} {α : κ → ℝ}
    (hα : IsDCDMGeneralFeasible νBar U α) {i : κ} (hQii : 0 < Q i i) :
    IsMinOn (fun t ↦ dcdmGeneralObj Q f (Function.update α i t))
      (Set.Icc (dcdmGeneralCoordLower νBar α i) U)
      (dcdmGeneralCoordStep Q f νBar U i α i) := by
  intro t ht
  change dcdmGeneralObj Q f (Function.update α i (dcdmGeneralCoordStep Q f νBar U i α i)) ≤
    dcdmGeneralObj Q f (Function.update α i t)
  set tStar := dcdmGeneralCoordStep Q f νBar U i α i
  have h1 := dcdmGeneralObj_update_single_eq hQ f α i tStar
  have h2 := dcdmGeneralObj_update_single_eq hQ f α i t
  have hdiff :
      dcdmGeneralObj Q f (Function.update α i t) -
          dcdmGeneralObj Q f (Function.update α i tStar) =
        (dcdmGeneralCoordGrad Q f α i + Q i i * (tStar - α i)) * (t - tStar) +
          (1 / 2 : ℝ) * Q i i * (t - tStar) ^ 2 := by
    rw [h1, h2]; ring
  have hvi := dcdmGeneral_variational_ineq_pos Q f hα hQii ht
  have hsq : 0 ≤ (1 / 2 : ℝ) * Q i i * (t - tStar) ^ 2 := by positivity
  linarith

/-- Monotone descent for general quadratic-plus-linear DCDM whenever $Q$ is symmetric and
$Q_{ii} \ge 0$. -/
theorem dcdmGeneralObj_dcdmGeneralCoordStep_le [Fintype κ] [DecidableEq κ]
    {Q : Matrix κ κ ℝ} (hQ : Q.IsSymm) (f : κ → ℝ) {νBar U : ℝ} {α : κ → ℝ}
    (hα : IsDCDMGeneralFeasible νBar U α) (i : κ) (hQii_nn : 0 ≤ Q i i) :
    dcdmGeneralObj Q f (dcdmGeneralCoordStep Q f νBar U i α) ≤ dcdmGeneralObj Q f α := by
  rcases eq_or_lt_of_le hQii_nn with hQ0 | hQpos
  · simp [dcdmGeneralCoordStep_def, ← hQ0]
  · have hmin := dcdmGeneralCoordStep_isMinOn_coordLine hQ f hα hQpos
    have hle := hmin ⟨dcdmGeneralCoordLower_le_apply hα i, (hα.2 i).2⟩
    change dcdmGeneralObj Q f (Function.update α i (dcdmGeneralCoordStep Q f νBar U i α i)) ≤
      dcdmGeneralObj Q f (Function.update α i (α i)) at hle
    rwa [Function.update_eq_self, ← dcdmGeneralCoordStep_eq_update] at hle

private lemma dcdmGeneralCoordStep_apply_self_ne_of_projectedGrad_ne [Fintype κ] [DecidableEq κ]
    (Q : Matrix κ κ ℝ) (f : κ → ℝ) {νBar U : ℝ} {α : κ → ℝ}
    (hα : IsDCDMGeneralFeasible νBar U α) {i : κ} (hQii : 0 < Q i i)
    (hLU : dcdmGeneralCoordLower νBar α i < U)
    (hG' : dcdmGeneralProjectedGrad Q f νBar U α i ≠ 0) :
    dcdmGeneralCoordStep Q f νBar U i α i ≠ α i := by
  rw [dcdmGeneralCoordStep_apply_self_of_pos Q f νBar U α hQii]
  set L := dcdmGeneralCoordLower νBar α i
  set G := dcdmGeneralCoordGrad Q f α i
  set G' := dcdmGeneralProjectedGrad Q f νBar U α i
  by_cases h1 : α i ≤ L
  · have hai_L : α i = L := le_antisymm h1 (dcdmGeneralCoordLower_le_apply hα i)
    have hG'_le : G' ≤ 0 :=
      (dcdmGeneralProjectedGrad_of_le_lower Q f νBar U α h1).trans_le (min_le_right _ _)
    have hG'_neg : G' < 0 := lt_of_le_of_ne hG'_le hG'
    have hdiv_neg : G' / Q i i < 0 := div_neg_of_neg_of_pos hG'_neg hQii
    have hgt : L < min U (max (α i - G' / Q i i) L) := lt_min hLU (lt_max_of_lt_left (by linarith))
    rw [hai_L] at hgt ⊢; exact hgt.ne'
  · by_cases h2 : U ≤ α i
    · have hai_U : α i = U := le_antisymm (hα.2 i).2 h2
      have hG'_ge : 0 ≤ G' :=
        (le_max_right _ _).trans_eq (dcdmGeneralProjectedGrad_of_upper_le Q f νBar U α h1 h2).symm
      have hG'_pos : 0 < G' := lt_of_le_of_ne hG'_ge (Ne.symm hG')
      have hdiv_pos : 0 < G' / Q i i := div_pos hG'_pos hQii
      have hlt : min U (max (α i - G' / Q i i) L) < U :=
        min_lt_of_right_lt (max_lt (by linarith) hLU)
      rw [hai_U] at hlt ⊢; exact hlt.ne
    · have hL_lt : L < α i := lt_of_not_ge h1
      have hU_gt : α i < U := lt_of_not_ge h2
      rcases lt_trichotomy G' 0 with hG'_neg | hG'_0 | hG'_pos
      · have hdiv_neg : G' / Q i i < 0 := div_neg_of_neg_of_pos hG'_neg hQii
        exact (lt_min hU_gt (lt_max_of_lt_left (by linarith))).ne'
      · exact absurd hG'_0 hG'
      · have hdiv_pos : 0 < G' / Q i i := div_pos hG'_pos hQii
        exact (min_lt_of_right_lt (max_lt (by linarith) hL_lt)).ne

/-- Strict descent for general quadratic-plus-linear DCDM whenever $Q_{ii} > 0$,
$L_i < U$, and the projected gradient is nonzero. -/
theorem dcdmGeneralObj_dcdmGeneralCoordStep_lt [Fintype κ] [DecidableEq κ]
    {Q : Matrix κ κ ℝ} (hQ : Q.IsSymm) (f : κ → ℝ) {νBar U : ℝ} {α : κ → ℝ}
    (hα : IsDCDMGeneralFeasible νBar U α) {i : κ} (hQii : 0 < Q i i)
    (hLU : dcdmGeneralCoordLower νBar α i < U)
    (hG' : dcdmGeneralProjectedGrad Q f νBar U α i ≠ 0) :
    dcdmGeneralObj Q f (dcdmGeneralCoordStep Q f νBar U i α) < dcdmGeneralObj Q f α := by
  set tStar := dcdmGeneralCoordStep Q f νBar U i α i
  have hne : tStar ≠ α i :=
    dcdmGeneralCoordStep_apply_self_ne_of_projectedGrad_ne Q f hα hQii hLU hG'
  have hstep_upd := dcdmGeneralCoordStep_eq_update Q f νBar U i α
  have hftStar := dcdmGeneralObj_update_single_eq hQ f α i tStar
  have hdiff :
      dcdmGeneralObj Q f α - dcdmGeneralObj Q f (dcdmGeneralCoordStep Q f νBar U i α) =
        (dcdmGeneralCoordGrad Q f α i + Q i i * (tStar - α i)) * (α i - tStar) +
          (1 / 2 : ℝ) * Q i i * (α i - tStar) ^ 2 := by
    rw [hstep_upd, hftStar]; ring
  have hvi := dcdmGeneral_variational_ineq_pos Q f hα hQii
    ⟨dcdmGeneralCoordLower_le_apply hα i, (hα.2 i).2⟩
  have hsq : 0 < (1 / 2 : ℝ) * Q i i * (α i - tStar) ^ 2 := by
    have hne' : α i - tStar ≠ 0 := sub_ne_zero.mpr hne.symm
    positivity
  linarith

/-- Coordinate fixed-point equivalence for general quadratic-plus-linear DCDM. -/
theorem dcdmGeneralCoordStep_eq_self_iff_projectedGrad_eq_zero [Fintype κ] [DecidableEq κ]
    (Q : Matrix κ κ ℝ) (f : κ → ℝ) {νBar U : ℝ} {α : κ → ℝ}
    (hα : IsDCDMGeneralFeasible νBar U α) {i : κ} (hQii : 0 < Q i i)
    (hLU : dcdmGeneralCoordLower νBar α i < U) :
    dcdmGeneralCoordStep Q f νBar U i α = α ↔
      dcdmGeneralProjectedGrad Q f νBar U α i = 0 := by
  constructor
  · intro hstep
    by_contra hG'
    exact dcdmGeneralCoordStep_apply_self_ne_of_projectedGrad_ne Q f hα hQii hLU hG'
      (congrFun hstep i)
  · intro hG'
    have hstep_self : dcdmGeneralCoordStep Q f νBar U i α i = α i := by
      rw [dcdmGeneralCoordStep_apply_self_of_pos Q f νBar U α hQii, hG', zero_div, sub_zero,
        max_eq_left (dcdmGeneralCoordLower_le_apply hα i), min_eq_right (hα.2 i).2]
    rw [dcdmGeneralCoordStep_eq_update Q f νBar U i α, hstep_self, Function.update_eq_self]

/-- Every global minimizer of the general quadratic-plus-linear program is a coordinate fixed
point of `dcdmGeneralCoordStep`. -/
theorem isDCDMGeneralOpt_imp_forall_dcdmGeneralCoordStep_eq [Fintype κ] [DecidableEq κ]
    {Q : Matrix κ κ ℝ} (hQsymm : Q.IsSymm) (f : κ → ℝ) {νBar U : ℝ} {α : κ → ℝ}
    (hQ : ∀ i, 0 < Q i i) (hopt : IsDCDMGeneralOpt Q f νBar U α) (i : κ) :
    dcdmGeneralCoordStep Q f νBar U i α = α := by
  set tStar := dcdmGeneralCoordStep Q f νBar U i α i
  have hfeas_step := isDCDMGeneralFeasible_dcdmGeneralCoordStep Q f hopt.1 i
  have hopt_le := hopt.2 _ hfeas_step
  have hai_mem : α i ∈ Set.Icc (dcdmGeneralCoordLower νBar α i) U :=
    ⟨dcdmGeneralCoordLower_le_apply hopt.1 i, (hopt.1.2 i).2⟩
  have hstep_upd := dcdmGeneralCoordStep_eq_update Q f νBar U i α
  have hftStar := dcdmGeneralObj_update_single_eq hQsymm f α i tStar
  have hdiff :
      dcdmGeneralObj Q f α - dcdmGeneralObj Q f (dcdmGeneralCoordStep Q f νBar U i α) =
        (dcdmGeneralCoordGrad Q f α i + Q i i * (tStar - α i)) * (α i - tStar) +
          (1 / 2 : ℝ) * Q i i * (α i - tStar) ^ 2 := by
    rw [hstep_upd, hftStar]; ring
  have hvi := dcdmGeneral_variational_ineq_pos Q f hopt.1 (hQ i) hai_mem
  have hQii := hQ i
  have hsq_le : (1 / 2 : ℝ) * Q i i * (α i - tStar) ^ 2 ≤ 0 := by linarith
  have hsq_ge : 0 ≤ (1 / 2 : ℝ) * Q i i * (α i - tStar) ^ 2 := by positivity
  have hsq_zero := le_antisymm hsq_le hsq_ge
  have hQii_ne : (1 / 2 : ℝ) * Q i i ≠ 0 := by positivity
  have htStar_eq : dcdmGeneralCoordStep Q f νBar U i α i = α i :=
    (sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq_zero).resolve_left hQii_ne))).symm
  rw [hstep_upd, htStar_eq, Function.update_eq_self]

/-- Global optimality characterization for general quadratic-plus-linear DCDM under positive
diagonal, positive semidefiniteness, positive box width, and strict sum slack
$\bar{\nu} < \sum_i \alpha_i$. -/
theorem isDCDMGeneralOpt_iff_forall_dcdmGeneralCoordStep_eq [Fintype κ] [DecidableEq κ]
    {Q : Matrix κ κ ℝ} (hQsymm : Q.IsSymm)
    (hQpsd : ∀ v : κ → ℝ, 0 ≤ v ⬝ᵥ (Q *ᵥ v))
    (f : κ → ℝ) {νBar U : ℝ} (hU : 0 < U) {α : κ → ℝ}
    (hQ : ∀ i, 0 < Q i i)
    (hα : IsDCDMGeneralFeasible νBar U α) (hsum : νBar < ∑ i : κ, α i) :
    IsDCDMGeneralOpt Q f νBar U α ↔
      ∀ i, dcdmGeneralCoordStep Q f νBar U i α = α := by
  refine ⟨fun hopt ↦ isDCDMGeneralOpt_imp_forall_dcdmGeneralCoordStep_eq hQsymm f hQ hopt,
    fun hstep ↦ ⟨hα, fun β hβ ↦ ?_⟩⟩
  have hterm_nonneg : ∀ i : κ, 0 ≤ dcdmGeneralCoordGrad Q f α i * (β i - α i) := by
    intro i
    have hLU := dcdmGeneralCoordLower_lt_upper_of_sum_gt hU hα hsum i
    have hG'0 :=
      (dcdmGeneralCoordStep_eq_self_iff_projectedGrad_eq_zero Q f hα (hQ i) hLU).mp (hstep i)
    have herase := Finset.sum_erase_add Finset.univ α (Finset.mem_univ i)
    have hlt_ai : νBar - ∑ k ∈ Finset.univ.erase i, α k < α i := by linarith
    rcases eq_or_lt_of_le (hα.2 i).1 with hai0 | hai_pos
    · have hL0 : dcdmGeneralCoordLower νBar α i = 0 :=
        (dcdmGeneralCoordLower_def _ _ _).trans (max_eq_left (by linarith))
      have hmin0 : min (dcdmGeneralCoordGrad Q f α i) 0 = 0 := by
        rwa [dcdmGeneralProjectedGrad_of_le_lower Q f νBar U α (by linarith)] at hG'0
      exact mul_nonneg (min_eq_right_iff.mp hmin0) (by linarith [(hβ.2 i).1])
    · have hL_lt : dcdmGeneralCoordLower νBar α i < α i :=
        (dcdmGeneralCoordLower_def _ _ _).trans_lt (max_lt hai_pos hlt_ai)
      have hnot1 : ¬ (α i ≤ dcdmGeneralCoordLower νBar α i) := not_le.mpr hL_lt
      rcases eq_or_lt_of_le (hα.2 i).2 with haiU | hai_ltU
      · have hmax0 : max (dcdmGeneralCoordGrad Q f α i) 0 = 0 := by
          rwa [dcdmGeneralProjectedGrad_of_upper_le Q f νBar U α hnot1 haiU.ge] at hG'0
        exact mul_nonneg_of_nonpos_of_nonpos (max_eq_right_iff.mp hmax0) (by linarith [(hβ.2 i).2])
      · have hG0 : dcdmGeneralCoordGrad Q f α i = 0 := by
          rwa [dcdmGeneralProjectedGrad_of_interior Q f νBar U α hnot1 (not_le.mpr hai_ltU)] at hG'0
        rw [hG0, zero_mul]
  have hlin : 0 ≤ (Q *ᵥ α + f) ⬝ᵥ (β - α) := by
    simp only [dotProduct, Pi.add_apply, Pi.sub_apply]
    exact Finset.sum_nonneg fun i _ ↦ hterm_nonneg i
  have hαβ : α ⬝ᵥ (Q *ᵥ β) = (Q *ᵥ α) ⬝ᵥ β := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hQsymm.eq, dotProduct_comm]
  have hconv :
      dcdmGeneralObj Q f β - dcdmGeneralObj Q f α =
        (Q *ᵥ α + f) ⬝ᵥ (β - α) + (1 / 2 : ℝ) * ((β - α) ⬝ᵥ (Q *ᵥ (β - α))) := by
    rw [dcdmGeneralObj_def, dcdmGeneralObj_def]
    have h1 : (β - α) ⬝ᵥ (Q *ᵥ (β - α)) =
        β ⬝ᵥ (Q *ᵥ β) - (Q *ᵥ α) ⬝ᵥ β - (Q *ᵥ α) ⬝ᵥ β + α ⬝ᵥ (Q *ᵥ α) := by
      rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hαβ,
        dotProduct_comm β (Q *ᵥ α)]; ring
    have h2 : (Q *ᵥ α + f) ⬝ᵥ (β - α) =
        (Q *ᵥ α) ⬝ᵥ β - α ⬝ᵥ (Q *ᵥ α) + f ⬝ᵥ β - f ⬝ᵥ α := by
      rw [add_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (Q *ᵥ α) α]; ring
    rw [h1, h2]; ring
  have hpsd_nn := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (hQpsd (β - α))
  linarith

section ReducedSRBODCDM

variable {X H ι : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Active-set submatrix $Q_{S,S}$ for the reduced SRBO-$\nu$-SVM QPP (Section 3.4). -/
noncomputable def srboActiveGram (Φ : X → H) (x : ι → X) (y : ι → ℝ)
    (D : Finset ι) : Matrix {i : ι // i ∉ D} {i : ι // i ∉ D} ℝ :=
  Matrix.of fun s₁ s₂ ↦ nuSVMGramMatrix Φ x y s₁.1 s₂.1

/-- Linear coupling vector $f = Q_{S,D} \alpha_D$ for the reduced SRBO-$\nu$-SVM QPP
(Section 3.4). -/
noncomputable def srboActiveLinear (Φ : X → H) (x : ι → X) (y : ι → ℝ)
    (D : Finset ι) (αD : ι → ℝ) (s : {i : ι // i ∉ D}) : ℝ :=
  ∑ j ∈ D, nuSVMGramMatrix Φ x y s.1 j * αD j

/-- Shifted sum threshold $\bar{\nu} = \nu_1 - \sum_{i \in D} \alpha_D(i)$ for the reduced QPP
(Section 3.4). -/
def srboActiveNuBar (D : Finset ι) (αD : ι → ℝ) (ν₁ : ℝ) : ℝ :=
  ν₁ - ∑ i ∈ D, αD i

lemma srboActiveGram_isSymm (Φ : X → H) (x : ι → X) (y : ι → ℝ) (D : Finset ι) :
    (srboActiveGram Φ x y D).IsSymm := by
  ext s₁ s₂
  simp only [srboActiveGram, Matrix.transpose_apply, Matrix.of_apply]
  simpa using (congrFun (congrFun (nuSVMGramMatrix_isSymm Φ x y).eq s₂.1) s₁.1).symm

lemma srboActiveGram_posSemidef [Fintype ι] [DecidableEq ι]
    (Φ : X → H) (x : ι → X) (y : ι → ℝ) (D : Finset ι) (v : {i : ι // i ∉ D} → ℝ) :
    0 ≤ v ⬝ᵥ ((srboActiveGram Φ x y D) *ᵥ v) := by
  let vFull : ι → ℝ := srboCombineAlpha D 0 v
  have hsplit : ∀ f : ι → ℝ, ∑ i : ι, f i =
      (∑ i ∈ D, f i) + ∑ s : {i : ι // i ∉ D}, f s.1 := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ D) f]
    congr 1
    · exact Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
    · exact Finset.sum_subtype (Finset.univ.filter fun i ↦ ¬ i ∈ D) (by intro i; simp) f
  have hquad : v ⬝ᵥ ((srboActiveGram Φ x y D) *ᵥ v) =
      vFull ⬝ᵥ ((nuSVMGramMatrix Φ x y) *ᵥ vFull) := by
    symm
    simp only [dotProduct, Matrix.mulVec]
    rw [hsplit, Finset.sum_eq_zero (fun i hi ↦ by simp [vFull, srboCombineAlpha_of_mem hi]),
      zero_add]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [vFull, srboCombineAlpha_of_notMem s.2]
    congr 1
    rw [hsplit, Finset.sum_eq_zero (fun j hj ↦ by simp [srboCombineAlpha_of_mem hj]),
      zero_add]
    exact Finset.sum_congr rfl fun t _ ↦ by simp [srboCombineAlpha_of_notMem t.2, srboActiveGram]
  rw [hquad, dotProduct_nuSVMGramMatrix_mulVec, real_inner_self_eq_norm_sq]
  exact sq_nonneg _

lemma isSRBOReducedDualFeasible_iff_general [Fintype ι] [DecidableEq ι]
    (D : Finset ι) (αD : ι → ℝ) (ν₁ : ℝ) (αS : {i : ι // i ∉ D} → ℝ) :
    IsSRBOReducedDualFeasible D αD ν₁ αS ↔
      IsDCDMGeneralFeasible (srboActiveNuBar D αD ν₁) (dcdmCoordUpper ι) αS := by rfl

lemma srboReducedDualObj_eq_dcdmGeneralObj [Fintype ι] [DecidableEq ι]
    (Φ : X → H) (x : ι → X) (y : ι → ℝ)
    (D : Finset ι) (αD : ι → ℝ) (αS : {i : ι // i ∉ D} → ℝ) :
    srboReducedDualObj Φ x y D αD αS =
      dcdmGeneralObj (srboActiveGram Φ x y D) (srboActiveLinear Φ x y D αD) αS := by
  change (1 / 2 : ℝ) * ∑ s₁, ∑ s₂, αS s₁ * nuSVMGramMatrix Φ x y s₁.1 s₂.1 * αS s₂ +
      ∑ s, (∑ j ∈ D, nuSVMGramMatrix Φ x y s.1 j * αD j) * αS s = _
  simp only [dcdmGeneralObj_def, dotProduct, Matrix.mulVec, srboActiveGram, srboActiveLinear,
    Matrix.of_apply, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦ by ring

lemma isSRBOReducedDualOpt_iff_general [Fintype ι] [DecidableEq ι]
    (Φ : X → H) (x : ι → X) (y : ι → ℝ)
    (D : Finset ι) (αD : ι → ℝ) (ν₁ : ℝ) (αS : {i : ι // i ∉ D} → ℝ) :
    IsSRBOReducedDualOpt Φ x y D αD ν₁ αS ↔
      IsDCDMGeneralOpt (srboActiveGram Φ x y D) (srboActiveLinear Φ x y D αD)
        (srboActiveNuBar D αD ν₁) (dcdmCoordUpper ι) αS := by
  change (IsSRBOReducedDualFeasible D αD ν₁ αS ∧
      ∀ αS', IsSRBOReducedDualFeasible D αD ν₁ αS' →
        srboReducedDualObj Φ x y D αD αS ≤ srboReducedDualObj Φ x y D αD αS') ↔ _
  simp only [IsDCDMGeneralOpt, isSRBOReducedDualFeasible_iff_general,
    srboReducedDualObj_eq_dcdmGeneralObj]

/-- DCDM coordinate step for the reduced SRBO-$\nu$-SVM QPP (Section 3.4) carrying the linear term
$f^\top \alpha_S$ ($f = Q_{S,D} \alpha_D$), shifted sum threshold $\nu_1 - \sum_{i \in D} \alpha_D$,
and box upper bound $1/l$. -/
noncomputable def dcdmReducedCoordStep [Fintype ι] [DecidableEq ι]
    (Φ : X → H) (x : ι → X) (y : ι → ℝ)
    (D : Finset ι) (αD : ι → ℝ) (ν₁ : ℝ)
    (s : {i : ι // i ∉ D}) (αS : {i : ι // i ∉ D} → ℝ) : {i : ι // i ∉ D} → ℝ :=
  dcdmGeneralCoordStep (srboActiveGram Φ x y D) (srboActiveLinear Φ x y D αD)
    (srboActiveNuBar D αD ν₁) (dcdmCoordUpper ι) s αS

/-- Feasibility invariance for reduced SRBO-$\nu$-SVM DCDM (Algorithm 2). -/
theorem isSRBOReducedDualFeasible_dcdmReducedCoordStep [Fintype ι] [DecidableEq ι]
    (Φ : X → H) (x : ι → X) (y : ι → ℝ) {D : Finset ι} {αD : ι → ℝ} {ν₁ : ℝ}
    {αS : {i : ι // i ∉ D} → ℝ} (hαS : IsSRBOReducedDualFeasible D αD ν₁ αS)
    (s : {i : ι // i ∉ D}) :
    IsSRBOReducedDualFeasible D αD ν₁ (dcdmReducedCoordStep Φ x y D αD ν₁ s αS) :=
  (isSRBOReducedDualFeasible_iff_general D αD ν₁ _).mpr
    (isDCDMGeneralFeasible_dcdmGeneralCoordStep _ _
      ((isSRBOReducedDualFeasible_iff_general D αD ν₁ _).mp hαS) s)

/-- Unconditional monotone descent of the reduced SRBO-$\nu$-SVM dual objective
`srboReducedDualObj` under a reduced DCDM coordinate step. -/
theorem srboReducedDualObj_dcdmReducedCoordStep_le [Fintype ι] [DecidableEq ι]
    (Φ : X → H) (x : ι → X) (y : ι → ℝ) {D : Finset ι} {αD : ι → ℝ} {ν₁ : ℝ}
    {αS : {i : ι // i ∉ D} → ℝ} (hαS : IsSRBOReducedDualFeasible D αD ν₁ αS)
    (s : {i : ι // i ∉ D}) :
    srboReducedDualObj Φ x y D αD (dcdmReducedCoordStep Φ x y D αD ν₁ s αS) ≤
      srboReducedDualObj Φ x y D αD αS := by
  rw [srboReducedDualObj_eq_dcdmGeneralObj, srboReducedDualObj_eq_dcdmGeneralObj]
  refine dcdmGeneralObj_dcdmGeneralCoordStep_le (srboActiveGram_isSymm Φ x y D) _
    ((isSRBOReducedDualFeasible_iff_general D αD ν₁ _).mp hαS) s ?_
  rw [srboActiveGram, Matrix.of_apply, nuSVMGramMatrix_apply, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg (y s.1 * ‖Φ (x s.1)‖), mul_comm (y s.1) (‖Φ (x s.1)‖ ^ 2)]

/-- Strict descent of `srboReducedDualObj` under a reduced DCDM coordinate step. -/
theorem srboReducedDualObj_dcdmReducedCoordStep_lt [Fintype ι] [DecidableEq ι]
    (Φ : X → H) (x : ι → X) (y : ι → ℝ) {D : Finset ι} {αD : ι → ℝ} {ν₁ : ℝ}
    {αS : {i : ι // i ∉ D} → ℝ} (hαS : IsSRBOReducedDualFeasible D αD ν₁ αS)
    {s : {i : ι // i ∉ D}} (hQss : 0 < (nuSVMGramMatrix Φ x y) s.1 s.1)
    (hLU : dcdmGeneralCoordLower (srboActiveNuBar D αD ν₁) αS s < dcdmCoordUpper ι)
    (hG' : dcdmGeneralProjectedGrad (srboActiveGram Φ x y D) (srboActiveLinear Φ x y D αD)
      (srboActiveNuBar D αD ν₁) (dcdmCoordUpper ι) αS s ≠ 0) :
    srboReducedDualObj Φ x y D αD (dcdmReducedCoordStep Φ x y D αD ν₁ s αS) <
      srboReducedDualObj Φ x y D αD αS := by
  rw [srboReducedDualObj_eq_dcdmGeneralObj, srboReducedDualObj_eq_dcdmGeneralObj]
  exact dcdmGeneralObj_dcdmGeneralCoordStep_lt (srboActiveGram_isSymm Φ x y D) _
    ((isSRBOReducedDualFeasible_iff_general D αD ν₁ _).mp hαS) hQss hLU hG'

/-- Every global optimum of the reduced SRBO-$\nu$-SVM QPP (Section 3.4) is a coordinate fixed point
of `dcdmReducedCoordStep`. -/
theorem isSRBOReducedDualOpt_imp_forall_dcdmReducedCoordStep_eq [Fintype ι] [DecidableEq ι]
    {Φ : X → H} {x : ι → X} {y : ι → ℝ} {D : Finset ι} {αD : ι → ℝ} {ν₁ : ℝ}
    {αS : {i : ι // i ∉ D} → ℝ}
    (hQ : ∀ s : {i : ι // i ∉ D}, 0 < (nuSVMGramMatrix Φ x y) s.1 s.1)
    (hopt : IsSRBOReducedDualOpt Φ x y D αD ν₁ αS) (s : {i : ι // i ∉ D}) :
    dcdmReducedCoordStep Φ x y D αD ν₁ s αS = αS :=
  isDCDMGeneralOpt_imp_forall_dcdmGeneralCoordStep_eq (srboActiveGram_isSymm Φ x y D) _
    hQ ((isSRBOReducedDualOpt_iff_general Φ x y D αD ν₁ αS).mp hopt) s

/-- Global optimality characterization for the reduced SRBO-$\nu$-SVM QPP (Section 3.4) under
positive diagonal and strict active sum slack $\nu_1 - \sum_{i \in D} \alpha_D(i) < \sum_{s \in S}
\alpha_S(s)$. -/
theorem isSRBOReducedDualOpt_iff_forall_dcdmReducedCoordStep_eq [Fintype ι] [DecidableEq ι]
    [Nonempty ι]
    {Φ : X → H} {x : ι → X} {y : ι → ℝ} {D : Finset ι} {αD : ι → ℝ} {ν₁ : ℝ}
    {αS : {i : ι // i ∉ D} → ℝ}
    (hQ : ∀ s : {i : ι // i ∉ D}, 0 < (nuSVMGramMatrix Φ x y) s.1 s.1)
    (hαS : IsSRBOReducedDualFeasible D αD ν₁ αS)
    (hsum : ν₁ - ∑ i ∈ D, αD i < ∑ s : {i : ι // i ∉ D}, αS s) :
    IsSRBOReducedDualOpt Φ x y D αD ν₁ αS ↔
      ∀ s : {i : ι // i ∉ D}, dcdmReducedCoordStep Φ x y D αD ν₁ s αS = αS := by
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  have hU : 0 < dcdmCoordUpper ι := by rw [dcdmCoordUpper_def]; positivity
  rw [isSRBOReducedDualOpt_iff_general]
  exact isDCDMGeneralOpt_iff_forall_dcdmGeneralCoordStep_eq (srboActiveGram_isSymm Φ x y D)
    (srboActiveGram_posSemidef Φ x y D) _ hU hQ
    ((isSRBOReducedDualFeasible_iff_general D αD ν₁ _).mp hαS) hsum

end ReducedSRBODCDM

end GeneralAndReducedDCDM

end Papers.arxiv_2403_01769
