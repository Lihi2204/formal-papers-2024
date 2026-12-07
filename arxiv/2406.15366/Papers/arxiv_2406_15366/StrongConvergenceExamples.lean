module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasile Berinde, Khairul Saleh, "New
   averaged type algorithms for solving split common fixed-point problem for demicontractive
   mappings", arXiv:2406.15366 (v1), https://arxiv.org/abs/2406.15366. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2406_15366.StrongConvergence

/-!
# Strong-Convergence Counterexamples and $\ell^2(\mathbb{N}, \mathbb{R})$ Witness

This module accompanies `Papers/arxiv_2406_15366/StrongConvergence.lean` for Vasile Berinde and
Khairul Saleh, *"New averaged type algorithms for solving split common fixed-point problem for
demicontractive mappings"*, `arXiv:2406.15366v1`, under standard Lean axioms:

- **Statement-discrepancy counterexamples**: constructs concrete real witnesses demonstrating the
  necessity of $\lambda < 1 / \|A^\dagger\|^2$ rather than $1 / \|A^\dagger\|$ when
  $\|A^\dagger\| > 1$, the lower bound $\alpha_p \ge \beta$ (respectively $\alpha_p \ge \alpha_F$),
  the upper bound $a_i, b_j \in (0, 1 - \beta)$ in the finite-family iteration, and the scaling
  factor $a$ before $G$ in the common fixed-point specialization.
- **Infinite-dimensional intended-domain witness**: instantiates `avgSplitStrongSeq` and its
  strong-convergence theorem on $H_1 = H_2 = \ell^2(\mathbb{N}, \mathbb{R})$ with a closed ball
  domain $D = \overline{B}(0, 1)$, non-trivial $A = \frac{1}{2}\mathrm{id}$, and $\frac{1}{3}$-
  demicontractive non-quasi-nonexpansive operators $F(u) = -2 u$ and $G(w) = -2 w$.

## Main declarations

- `counterexample_thm3_2_lambda_inv_norm`
- `counterexample_thm3_2_alpha_le_beta`
- `counterexample_thm3_3_unconstrained_a_b`
- `counterexample_thm3_3_empty_omega`
- `counterexample_cor3_1_missing_a_on_G`
- `lp_two_avgSplitStrongSeq_witness`

## Source correspondence

Anchored to `main.tex` (`arXiv:2406.15366v1`, lines 297--444):
- Theorem 3.2 (line 309) and Theorem 3.4 (line 440):
  `counterexample_thm3_2_lambda_inv_norm`, `counterexample_thm3_2_alpha_le_beta`, and
  `lp_two_avgSplitStrongSeq_witness`.
- Theorem 3.3 (lines 384 and 389--401):
  `counterexample_thm3_3_unconstrained_a_b`, `counterexample_thm3_3_empty_omega`.
- Corollary 3.1 (line 419): `counterexample_cor3_1_missing_a_on_G`.
-/

public section

open Bornology Filter Metric Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology lp

namespace Papers.arxiv_2406_15366

/-! ### Statement-Discrepancy Counterexamples -/

section Counterexamples

private lemma convexProjection_univ_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x : H) :
    convexProjection Set.univ x = x :=
  (convexProjection_eq_iff_inner_le_zero Set.univ_nonempty isClosed_univ convex_univ x x).mpr
    ⟨Set.mem_univ x, fun _ _ ↦ by simp⟩

private lemma convexProjection_empty_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x : H) :
    convexProjection (∅ : Set H) x = 0 := by
  classical
  rw [convexProjection_def, dite_eq_right]
  intro h
  exact absurd h.1.some_mem (Set.notMem_empty _)

private lemma isDemiclosed_real_continuous (f : ℝ → ℝ) (hf : Continuous f) :
    IsDemiclosedAtOn Set.univ f 0 :=
  (isDemiclosedOn_of_properSpace isClosed_univ hf.continuousOn).isDemiclosedAtOn 0

private lemma isDemicontractiveOn_real_two_sub :
    IsDemicontractiveOn Set.univ (1 / 10 : ℝ) (fun u : ℝ ↦ 2 - u) := by
  rw [isDemicontractiveOn_iff]
  refine ⟨⟨1, Set.mem_univ 1, by simp [Function.IsFixedPt]; norm_num⟩, by norm_num,
    fun u _ v hv ↦ ?_⟩
  have hv1 : v = 1 := by have h : 2 - v = v := hv.2; linarith
  subst hv1; simp only [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg (u - 1)]

private lemma isDemicontractiveOn_real_eight_sub :
    IsDemicontractiveOn Set.univ (1 / 10 : ℝ) (fun w : ℝ ↦ 8 - w) := by
  rw [isDemicontractiveOn_iff]
  refine ⟨⟨4, Set.mem_univ 4, by simp [Function.IsFixedPt]; norm_num⟩, by norm_num,
    fun w _ v hv ↦ ?_⟩
  have hv4 : v = 4 := by have h : 8 - v = v := hv.2; linarith
  subst hv4; simp only [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg (w - 4)]

private lemma isDemicontractiveOn_real_three_sub_two_mul :
    IsDemicontractiveOn Set.univ (1 / 3 : ℝ) (fun u : ℝ ↦ 3 - 2 * u) := by
  rw [isDemicontractiveOn_iff]
  refine ⟨⟨1, Set.mem_univ 1, by simp [Function.IsFixedPt]; norm_num⟩, by norm_num,
    fun u _ v hv ↦ ?_⟩
  have hv1 : v = 1 := by have h : 3 - 2 * v = v := hv.2; linarith
  subst hv1; simp only [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg (u - 1)]

private lemma isDemicontractiveOn_id_real (β : ℝ) (hβ : β < 1) :
    IsDemicontractiveOn Set.univ β (fun w : ℝ ↦ w) := by
  rw [isDemicontractiveOn_iff]
  refine ⟨⟨0, Set.mem_univ 0, rfl⟩, hβ, fun w _ v hv ↦ ?_⟩
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero, le_refl]

private lemma hybridStrongPair_isClosed_convex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (zStep F : H → H) (α : ℕ → ℝ) (u₀ : H) :
    ∀ m : ℕ, IsClosed (hybridStrongPair Set.univ zStep F α u₀ m).2 ∧
      Convex ℝ (hybridStrongPair Set.univ zStep F α u₀ m).2 := by
  intro m
  induction m with
  | zero => rw [hybridStrongPair_zero]; exact ⟨isClosed_univ, convex_univ⟩
  | succ j ih =>
      rw [hybridStrongPair_succ]
      exact avgSplitStrongNextSet_isClosed_and_convex ih.1 ih.2 _ _ _

private lemma hybridStrongPair_seq_le_of_set_one_subset_Iic (zStep F : ℝ → ℝ) (α : ℕ → ℝ)
    (u₀ bnd : ℝ) (hbnd0 : 0 ≤ bnd)
    (h1 : (hybridStrongPair Set.univ zStep F α u₀ 1).2 ⊆ Set.Iic bnd) :
    ∀ p ≥ 1, (hybridStrongPair Set.univ zStep F α u₀ p).1 ≤ bnd := by
  intro p hp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hp)
  have hsub : ∀ m, (hybridStrongPair Set.univ zStep F α u₀ (m + 1)).2 ⊆ Set.Iic bnd := by
    intro m
    induction m with
    | zero => exact h1
    | succ j ih =>
        rw [hybridStrongPair_succ]
        exact Subset.trans (fun _ h ↦ h.1) ih
  set Dk1 := (hybridStrongPair Set.univ zStep F α u₀ (k + 1)).2
  by_cases hne : Dk1.Nonempty
  · have hcc := hybridStrongPair_isClosed_convex zStep F α u₀ (k + 1)
    have hmem := convexProjection_mem hne hcc.1 hcc.2 u₀
    rw [hybridStrongPair_succ]
    exact hsub k hmem
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hybridStrongPair_succ]
    change convexProjection Dk1 u₀ ≤ bnd
    rw [hne, convexProjection_empty_eq_zero]
    exact hbnd0

/-- Concrete counterexample on $H_1 = H_2 = \mathbb{R}$ showing that $\lambda \in (0, 1 /
\|A^\dagger\|)$ is insufficient when $\|A^\dagger\| > 1$: for $A = 4\,\mathrm{id}_{\mathbb{R}}$,
$F(u) = 2 - u$, $G(w) = 8 - w$, $\beta = \frac{1}{10}$, $b = \frac{1}{2} \in (0, 1 - \beta)$,
$\lambda = \frac{1}{5} \in (0, 1 / \|A^\dagger\|)$, $\eta = \frac{3}{4}$, $\alpha_p = \frac{1}{5}
\in (\beta, \eta)$, and $u_0 = 2 \in D = \mathbb{R}$, the unique split common fixed point is $1$,
yet $D_1 = \emptyset$ and `avgSplitStrongSeq` remains at $0 \ne 1$. -/
theorem counterexample_thm3_2_lambda_inv_norm :
    let D : Set ℝ := Set.univ
    let E : Set ℝ := Set.univ
    let A : ℝ →L[ℝ] ℝ := (4 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let F : ℝ → ℝ := fun u ↦ 2 - u
    let G : ℝ → ℝ := fun w ↦ 8 - w
    let β : ℝ := 1 / 10
    let b : ℝ := 1 / 2
    let lam : ℝ := 1 / 5
    let η : ℝ := 3 / 4
    let α : ℕ → ℝ := fun _ ↦ 1 / 5
    let u₀ : ℝ := 2
    A ≠ 0 ∧ Set.MapsTo A D E ∧ IsDemicontractiveOn D β F ∧ IsDemicontractiveOn E β G ∧
      IsDemiclosedAtOn D (fun u ↦ F u - u) 0 ∧ IsDemiclosedAtOn E (fun w ↦ G w - w) 0 ∧
      splitCommonFixedPointsOn D E A F G = {1} ∧
      (splitCommonFixedPointsOn D E A F G).Nonempty ∧
      b ∈ Set.Ioo 0 (1 - β) ∧ lam ∈ Set.Ioo 0 (1 / ‖ContinuousLinearMap.adjoint A‖) ∧
      η ∈ Set.Ioo (0 : ℝ) 1 ∧ (∀ p, α p ∈ Set.Ioo β η) ∧ u₀ ∈ D ∧
      avgSplitStrongSet D A F G lam b α u₀ 1 = ∅ ∧
      ¬ ∃ uStar ∈ splitCommonFixedPointsOn D E A F G,
        Tendsto (avgSplitStrongSeq D A F G lam b α u₀) atTop (𝓝 uStar) := by
  let D : Set ℝ := Set.univ; let E : Set ℝ := Set.univ
  let A : ℝ →L[ℝ] ℝ := (4 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let F : ℝ → ℝ := fun u ↦ 2 - u; let G : ℝ → ℝ := fun w ↦ 8 - w
  let β : ℝ := 1 / 10; let b : ℝ := 1 / 2; let lam : ℝ := 1 / 5; let η : ℝ := 3 / 4
  let α : ℕ → ℝ := fun _ ↦ 1 / 5; let u₀ : ℝ := 2
  have hnorm_adj : ‖ContinuousLinearMap.adjoint A‖ = 4 := by
    rw [LinearIsometryEquiv.norm_map]; dsimp [A]
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]; norm_num
  have hA_ne : A ≠ 0 := by
    intro h0; have hn : ‖ContinuousLinearMap.adjoint A‖ = 0 := by rw [h0, map_zero, norm_zero]
    rw [hnorm_adj] at hn; norm_num at hn
  have hΓ : splitCommonFixedPointsOn D E A F G = {1} := by
    ext u
    simp only [mem_splitCommonFixedPointsOn_iff, mem_fixedPointsOn_iff, Function.IsFixedPt,
      Set.mem_singleton_iff, A, F, G, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    constructor
    · rintro ⟨⟨_, h1⟩, _⟩; linarith
    · rintro rfl; exact ⟨⟨Set.mem_univ _, by norm_num⟩, ⟨Set.mem_univ _, by norm_num⟩⟩
  have hz0 : avgSplitStrongZSeq D A F G lam b α u₀ 0 = -6 / 5 := by
    rw [avgSplitStrongZSeq_apply, avgSplitStrongSeq_zero, convexProjection_univ_eq]
    have hadj : ContinuousLinearMap.adjoint A = (4 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
      dsimp [A]; rw [map_smul, ContinuousLinearMap.adjoint_id]
    rw [hadj]
    simp only [A, G, lam, b, u₀, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    norm_num
  have hy0 : avgSplitStrongYSeq D A F G lam b α u₀ 0 = 58 / 25 := by
    rw [avgSplitStrongYSeq_apply, hz0]; simp only [F, α, smul_eq_mul]; norm_num
  have hD1 : avgSplitStrongSet D A F G lam b α u₀ 1 = ∅ := by
    ext u
    simp only [avgSplitStrongSet_succ, avgSplitStrongSet_zero, avgSplitStrongSeq_zero, hz0, hy0,
      Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq, Real.norm_eq_abs, not_and]
    intro _ h1 h2
    rw [← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs] at h1 h2
    linarith
  have hseq_zero : ∀ p ≥ 1, avgSplitStrongSeq D A F G lam b α u₀ p = 0 := fun p hp ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hp)
    have hDk1 : avgSplitStrongSet D A F G lam b α u₀ (k + 1) = ∅ := by
      induction k with
      | zero => exact hD1
      | succ m ih => rw [avgSplitStrongSet_succ, ih (Nat.succ_pos m)]; ext u; simp
    rw [avgSplitStrongSeq_succ, hDk1, convexProjection_empty_eq_zero]
  have hnot_conv : ¬ ∃ uStar ∈ splitCommonFixedPointsOn D E A F G,
      Tendsto (avgSplitStrongSeq D A F G lam b α u₀) atTop (𝓝 uStar) := by
    rintro ⟨uStar, huStar, hu_tend⟩
    rw [hΓ, Set.mem_singleton_iff] at huStar; subst huStar
    have h0 : Tendsto (avgSplitStrongSeq D A F G lam b α u₀) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' ((Filter.eventually_atTop.mpr ⟨1, hseq_zero⟩).mono fun _ h ↦ h.symm)
    exact absurd (tendsto_nhds_unique hu_tend h0) (by norm_num)
  exact ⟨hA_ne, Set.mapsTo_univ _ _, isDemicontractiveOn_real_two_sub,
    isDemicontractiveOn_real_eight_sub, isDemiclosed_real_continuous _ (by fun_prop),
    isDemiclosed_real_continuous _ (by fun_prop), hΓ, hΓ ▸ Set.singleton_nonempty 1,
    by norm_num [b, β], by rw [hnorm_adj]; norm_num [lam], by norm_num [η],
    fun _ ↦ by norm_num [α, β, η], Set.mem_univ u₀, hD1, hnot_conv⟩

/-- Concrete counterexample on $H_1 = H_2 = \mathbb{R}$ showing that $\alpha_p \in (0, \eta)$
without the lower bound $\alpha_p \ge \beta$ can fail even when $\lambda \in (0, 1 /
\|A^\dagger\|^2)$: for $A = \mathrm{id}_{\mathbb{R}}$, $F(u) = 3 - 2 u$, $G(w) = w$,
$\beta = \frac{1}{3}$, $b = \frac{1}{2}$, $\lambda = \frac{1}{2}$, $\eta = \frac{1}{2}$,
$\alpha_p = \frac{1}{6} \in (0, \eta)$, and $u_0 = 2$, the unique split common fixed point is $1$,
yet $D_1 = (-\infty, \frac{3}{4}]$ omits $1$ and $u_p \le \frac{3}{4}$ for all $p \ge 1$. -/
theorem counterexample_thm3_2_alpha_le_beta :
    let D : Set ℝ := Set.univ
    let E : Set ℝ := Set.univ
    let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let F : ℝ → ℝ := fun u ↦ 3 - 2 * u
    let G : ℝ → ℝ := fun w ↦ w
    let β : ℝ := 1 / 3
    let b : ℝ := 1 / 2
    let lam : ℝ := 1 / 2
    let η : ℝ := 1 / 2
    let α : ℕ → ℝ := fun _ ↦ 1 / 6
    let u₀ : ℝ := 2
    A ≠ 0 ∧ Set.MapsTo A D E ∧ IsDemicontractiveOn D β F ∧ IsDemicontractiveOn E β G ∧
      IsDemiclosedAtOn D (fun u ↦ F u - u) 0 ∧ IsDemiclosedAtOn E (fun w ↦ G w - w) 0 ∧
      splitCommonFixedPointsOn D E A F G = {1} ∧
      (splitCommonFixedPointsOn D E A F G).Nonempty ∧
      b ∈ Set.Ioo 0 (1 - β) ∧ lam ∈ Set.Ioo 0 (1 / ‖ContinuousLinearMap.adjoint A‖ ^ 2) ∧
      η ∈ Set.Ioo (0 : ℝ) 1 ∧ (∀ p, α p ∈ Set.Ioo 0 η) ∧ u₀ ∈ D ∧
      avgSplitStrongSet D A F G lam b α u₀ 1 = Set.Iic (3 / 4 : ℝ) ∧
      (1 : ℝ) ∉ avgSplitStrongSet D A F G lam b α u₀ 1 ∧
      ¬ ∃ uStar ∈ splitCommonFixedPointsOn D E A F G,
        Tendsto (avgSplitStrongSeq D A F G lam b α u₀) atTop (𝓝 uStar) := by
  let D : Set ℝ := Set.univ; let E : Set ℝ := Set.univ
  let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let F : ℝ → ℝ := fun u ↦ 3 - 2 * u; let G : ℝ → ℝ := fun w ↦ w
  let β : ℝ := 1 / 3; let b : ℝ := 1 / 2; let lam : ℝ := 1 / 2; let η : ℝ := 1 / 2
  let α : ℕ → ℝ := fun _ ↦ 1 / 6; let u₀ : ℝ := 2
  have hnorm_adj : ‖ContinuousLinearMap.adjoint A‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact ContinuousLinearMap.norm_id
  have hA_ne : A ≠ 0 := by
    intro h0; have hn : ‖ContinuousLinearMap.adjoint A‖ = 0 := by rw [h0, map_zero, norm_zero]
    rw [hnorm_adj] at hn; norm_num at hn
  have hΓ : splitCommonFixedPointsOn D E A F G = {1} := by
    ext u
    simp only [mem_splitCommonFixedPointsOn_iff, mem_fixedPointsOn_iff,
      Function.IsFixedPt, Set.mem_singleton_iff, A, F, G, ContinuousLinearMap.id_apply]
    constructor
    · rintro ⟨⟨_, h1⟩, _⟩; linarith
    · rintro rfl; exact ⟨⟨Set.mem_univ _, by norm_num⟩, ⟨Set.mem_univ _, trivial⟩⟩
  have hz0 : avgSplitStrongZSeq D A F G lam b α u₀ 0 = 2 := by
    rw [avgSplitStrongZSeq_apply, avgSplitStrongSeq_zero, convexProjection_univ_eq]
    simp [A, G, u₀]
  have hy0 : avgSplitStrongYSeq D A F G lam b α u₀ 0 = -1 / 2 := by
    rw [avgSplitStrongYSeq_apply, hz0]; simp only [F, α, smul_eq_mul]; norm_num
  have hD1 : avgSplitStrongSet D A F G lam b α u₀ 1 = Set.Iic (3 / 4 : ℝ) := by
    ext u
    simp only [avgSplitStrongSet_succ, avgSplitStrongSet_zero, avgSplitStrongSeq_zero, hz0, hy0,
      Set.mem_Iic, Set.mem_ofPred_eq, Real.norm_eq_abs, u₀]
    constructor
    · rintro ⟨_, h1, _⟩
      rw [← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs] at h1; linarith
    · intro hu
      refine ⟨Set.mem_univ _, ?_, le_rfl⟩
      rw [← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]; linarith
  have hu_le : ∀ p ≥ 1, avgSplitStrongSeq D A F G lam b α u₀ p ≤ 3 / 4 :=
    hybridStrongPair_seq_le_of_set_one_subset_Iic _ _ _ _ _ (by norm_num) hD1.subset
  have hnot_conv : ¬ ∃ uStar ∈ splitCommonFixedPointsOn D E A F G,
      Tendsto (avgSplitStrongSeq D A F G lam b α u₀) atTop (𝓝 uStar) := by
    rintro ⟨uStar, huStar, hu_tend⟩
    rw [hΓ, Set.mem_singleton_iff] at huStar; subst huStar
    have hlim_le : (1 : ℝ) ≤ 3 / 4 := le_of_tendsto hu_tend (Filter.eventually_atTop.mpr ⟨1, hu_le⟩)
    norm_num at hlim_le
  exact ⟨hA_ne, Set.mapsTo_univ _ _, isDemicontractiveOn_real_three_sub_two_mul,
    isDemicontractiveOn_id_real β (by norm_num [β]),
    isDemiclosed_real_continuous _ (by fun_prop), isDemiclosed_real_continuous _ (by fun_prop),
    hΓ, hΓ ▸ Set.singleton_nonempty 1, by norm_num [b, β], by rw [hnorm_adj]; norm_num [lam],
    by norm_num [η], fun _ ↦ by norm_num [α, η], Set.mem_univ u₀, hD1,
    by rw [hD1, Set.mem_Iic]; norm_num, hnot_conv⟩

/-- Concrete counterexample on $H_1 = H_2 = \mathbb{R}$ showing that choosing $a_i, b_j \in (0, 1)$
without the upper bound $1 - \beta$ breaks convergence in `familySplitStrongSeq`: for $n = k = 2$,
$A = \mathrm{id}_{\mathbb{R}}$, $F_i(u) = 3 - 2 u$, $G_j(w) = w$, $\beta = \frac{1}{3}$,
$a_i = \vartheta_i = \frac{9}{10} \in (0, 1)$, $b_j = \varphi_j = \frac{1}{2}$,
$c_i = d_j = \frac{1}{2}$, $\lambda = \frac{1}{2}$, $\eta = \frac{1}{2}$, $\alpha_p =
\frac{1}{10}$, and $u_0 = 2$, the unique point of $\Omega$ is $1$, yet $1 \notin D_1$ and
`familySplitStrongSeq` cannot converge to $1$. -/
theorem counterexample_thm3_3_unconstrained_a_b :
    let D : Set ℝ := Set.univ
    let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let F : Fin 2 → ℝ → ℝ := fun _ u ↦ 3 - 2 * u
    let G : Fin 2 → ℝ → ℝ := fun _ w ↦ w
    let β : ℝ := 1 / 3
    let c : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let d : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let a : Fin 2 → ℝ := ![9 / 10, 9 / 10]
    let b : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let ϑ : Fin 2 → ℝ := ![9 / 10, 9 / 10]
    let φ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let lam : ℝ := 1 / 2
    let η : ℝ := 1 / 2
    let α : ℕ → ℝ := fun _ ↦ 1 / 10
    let u₀ : ℝ := 2
    (∀ i, IsDemicontractiveOn D β (F i)) ∧ (∀ j, IsDemicontractiveOn Set.univ β (G j)) ∧
      (⋂ i, fixedPointsOn D (F i)).Nonempty ∧ (⋂ j, Function.fixedPoints (G j)).Nonempty ∧
      (∀ i, IsDemiclosedAtOn D (fun u ↦ F i u - u) 0) ∧
      (∀ j, IsDemiclosedAtOn Set.univ (fun w ↦ G j w - w) 0) ∧
      familySplitCommonFixedPointsOn D Set.univ A F G = {1} ∧
      (familySplitCommonFixedPointsOn D Set.univ A F G).Nonempty ∧
      (∀ i, c i ∈ Set.Ioo (0 : ℝ) 1) ∧ ∑ i, c i = 1 ∧ (∀ i, ϑ i ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ i, a i ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ j, d j ∈ Set.Ioo (0 : ℝ) 1) ∧ ∑ j, d j = 1 ∧ (∀ j, φ j ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ j, b j ∈ Set.Ioo (0 : ℝ) 1) ∧
      lam ∈ Set.Ioo 0 (1 / ‖ContinuousLinearMap.adjoint A‖ ^ 2) ∧
      η ∈ Set.Ioo (0 : ℝ) 1 ∧ (∀ p, α p ∈ Set.Ioo 0 η) ∧ u₀ ∈ D ∧
      (1 : ℝ) ∉ familySplitStrongSet D A c ϑ a F d φ b G lam α u₀ 1 ∧
      ¬ ∃ uStar ∈ familySplitCommonFixedPointsOn D Set.univ A F G,
        Tendsto (familySplitStrongSeq D A c ϑ a F d φ b G lam α u₀) atTop (𝓝 uStar) := by
  let D : Set ℝ := Set.univ; let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let F : Fin 2 → ℝ → ℝ := fun _ u ↦ 3 - 2 * u; let G : Fin 2 → ℝ → ℝ := fun _ w ↦ w
  let β : ℝ := 1 / 3; let c : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let d : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let a : Fin 2 → ℝ := ![9 / 10, 9 / 10]; let b : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let ϑ : Fin 2 → ℝ := ![9 / 10, 9 / 10]; let φ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let lam : ℝ := 1 / 2; let η : ℝ := 1 / 2; let α : ℕ → ℝ := fun _ ↦ 1 / 10; let u₀ : ℝ := 2
  have hΩ : familySplitCommonFixedPointsOn D Set.univ A F G = {1} := by
    ext u
    simp only [mem_familySplitCommonFixedPointsOn_iff, Set.mem_iInter, mem_fixedPointsOn_iff,
      Function.IsFixedPt, Set.mem_singleton_iff, Fin.forall_fin_two, A, F, G,
      ContinuousLinearMap.id_apply]
    constructor
    · rintro ⟨⟨⟨_, h1⟩, _⟩, _⟩; linarith
    · rintro rfl
      exact ⟨⟨⟨Set.mem_univ _, by norm_num⟩, ⟨Set.mem_univ _, by norm_num⟩⟩,
        ⟨Set.mem_univ _, trivial⟩, ⟨Set.mem_univ _, trivial⟩⟩
  have hz0 : familySplitStrongZSeq D A c ϑ a F d φ b G lam α u₀ 0 = 2 := by
    rw [familySplitStrongZSeq_apply, familySplitStrongSeq_zero, convexProjection_univ_eq]
    simp only [convexCombKrasnoselskiiAvg_apply, Fin.sum_univ_two, krasnoselskiiAvg_apply,
      ContinuousLinearMap.id_apply, A, G, smul_eq_mul, d, φ, b, u₀]
    norm_num
  have hy0 : familySplitStrongYSeq D A c ϑ a F d φ b G lam α u₀ 0 = -187 / 1000 := by
    rw [familySplitStrongYSeq_apply, hz0]
    simp only [convexCombKrasnoselskiiAvg_apply, Fin.sum_univ_two, krasnoselskiiAvg_apply,
      F, c, ϑ, a, α, smul_eq_mul]
    norm_num
  have hD1 : familySplitStrongSet D A c ϑ a F d φ b G lam α u₀ 1 = Set.Iic (1813 / 2000 : ℝ) := by
    ext u
    simp only [familySplitStrongSet_succ, familySplitStrongSet_zero, familySplitStrongSeq_zero,
      hz0, hy0, Set.mem_Iic, Set.mem_ofPred_eq, Real.norm_eq_abs, u₀]
    constructor
    · rintro ⟨_, h1, _⟩
      rw [← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs] at h1; linarith
    · intro hu
      refine ⟨Set.mem_univ _, ?_, le_rfl⟩
      rw [← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]; linarith
  have hu_le : ∀ p ≥ 1, familySplitStrongSeq D A c ϑ a F d φ b G lam α u₀ p ≤ 1813 / 2000 :=
    hybridStrongPair_seq_le_of_set_one_subset_Iic _ _ _ _ _ (by norm_num) hD1.subset
  have hnot_conv : ¬ ∃ uStar ∈ familySplitCommonFixedPointsOn D Set.univ A F G,
      Tendsto (familySplitStrongSeq D A c ϑ a F d φ b G lam α u₀) atTop (𝓝 uStar) := by
    rintro ⟨uStar, huStar, hu_tend⟩
    rw [hΩ, Set.mem_singleton_iff] at huStar; subst huStar
    have hlim_le : (1 : ℝ) ≤ 1813 / 2000 :=
      le_of_tendsto hu_tend (Filter.eventually_atTop.mpr ⟨1, hu_le⟩)
    norm_num at hlim_le
  refine ⟨fun _ ↦ isDemicontractiveOn_real_three_sub_two_mul,
    fun _ ↦ isDemicontractiveOn_id_real β (by norm_num [β]),
    ⟨1, Set.mem_iInter.mpr fun _ ↦ ⟨Set.mem_univ 1, by simp [Function.IsFixedPt]; norm_num⟩⟩,
    ⟨0, Set.mem_iInter.mpr fun _ ↦ rfl⟩,
    fun _ ↦ isDemiclosed_real_continuous _ (by fun_prop),
    fun _ ↦ isDemiclosed_real_continuous _ (by fun_prop),
    hΩ, hΩ ▸ Set.singleton_nonempty 1,
    fun i ↦ by fin_cases i <;> norm_num [c], by rw [Fin.sum_univ_two]; norm_num [c],
    fun i ↦ by fin_cases i <;> norm_num [ϑ], fun i ↦ by fin_cases i <;> norm_num [a],
    fun j ↦ by fin_cases j <;> norm_num [d], by rw [Fin.sum_univ_two]; norm_num [d],
    fun j ↦ by fin_cases j <;> norm_num [φ], fun j ↦ by fin_cases j <;> norm_num [b],
    by rw [LinearIsometryEquiv.norm_map, ContinuousLinearMap.norm_id]; norm_num [lam],
    by norm_num [η], fun _ ↦ by norm_num [α, η], Set.mem_univ u₀,
    by rw [hD1, Set.mem_Iic]; norm_num, hnot_conv⟩

/-- Concrete counterexample on $H = \mathbb{R}$ showing that omitting the factor $a$ before $G$ in
$z_p = P_D((1 - \lambda) u_p + \lambda ((1 - a) u_p + G u_p))$ fails even when starting at the
unique common fixed point $u_0 = 1$: for $D = \mathbb{R}$, $F(u) = G(u) = 1$, $\beta =
\frac{1}{2}$, $a = \frac{1}{4}$, $\lambda = \frac{1}{2}$, $\eta = \frac{3}{4}$, and $\alpha_p =
\frac{5}{8} \in (\beta, \eta)$, one has $1 \notin D_1$ and `corSplitStrongSeq` cannot converge
to $1$. -/
theorem counterexample_cor3_1_missing_a_on_G :
    let D : Set ℝ := Set.univ
    let F : ℝ → ℝ := fun _ ↦ 1
    let G : ℝ → ℝ := fun _ ↦ 1
    let β : ℝ := 1 / 2
    let a : ℝ := 1 / 4
    let lam : ℝ := 1 / 2
    let η : ℝ := 3 / 4
    let α : ℕ → ℝ := fun _ ↦ 5 / 8
    let u₀ : ℝ := 1
    IsDemicontractiveOn D β F ∧ IsDemicontractiveOn Set.univ β G ∧
      IsDemiclosedAtOn D (fun u ↦ F u - u) 0 ∧ IsDemiclosedAtOn Set.univ (fun w ↦ G w - w) 0 ∧
      fixedPointsOn D F ∩ Function.fixedPoints G = {1} ∧
      (fixedPointsOn D F ∩ Function.fixedPoints G).Nonempty ∧
      a ∈ Set.Ioo 0 (1 - β) ∧ lam ∈ Set.Ioo (0 : ℝ) 1 ∧ η ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ p, α p ∈ Set.Ioo β η) ∧ u₀ ∈ D ∧
      (1 : ℝ) ∉ corSplitStrongSet D F G lam a α u₀ 1 ∧
      ¬ ∃ uStar ∈ fixedPointsOn D F ∩ Function.fixedPoints G,
        Tendsto (corSplitStrongSeq D F G lam a α u₀) atTop (𝓝 uStar) := by
  let D : Set ℝ := Set.univ; let F : ℝ → ℝ := fun _ ↦ 1; let G : ℝ → ℝ := fun _ ↦ 1
  let β : ℝ := 1 / 2; let a : ℝ := 1 / 4; let lam : ℝ := 1 / 2; let η : ℝ := 3 / 4
  let α : ℕ → ℝ := fun _ ↦ 5 / 8; let u₀ : ℝ := 1
  have hF : IsDemicontractiveOn D β F := by
    rw [isDemicontractiveOn_iff]
    refine ⟨⟨1, Set.mem_univ 1, rfl⟩, by norm_num [β], fun u _ v hv ↦ ?_⟩
    have hv1 : v = 1 := hv.2.symm; subst hv1
    simp only [F, β, Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg (u - 1)]
  have hFix : fixedPointsOn D F ∩ Function.fixedPoints G = {1} := by
    ext u
    simp only [Set.mem_inter_iff, mem_fixedPointsOn_iff,
      Function.mem_fixedPoints, Function.IsFixedPt, Set.mem_singleton_iff, F, G]
    constructor
    · rintro ⟨⟨_, h1⟩, _⟩; exact h1.symm
    · rintro rfl; exact ⟨⟨Set.mem_univ _, rfl⟩, rfl⟩
  have hz0 : corSplitStrongZSeq D F G lam a α u₀ 0 = 11 / 8 := by
    rw [corSplitStrongZSeq_apply, corSplitStrongSeq_zero, convexProjection_univ_eq]
    simp only [G, lam, a, u₀, smul_eq_mul]; norm_num
  have hy0 : corSplitStrongYSeq D F G lam a α u₀ 0 = 79 / 64 := by
    rw [corSplitStrongYSeq_apply, hz0]; simp only [F, α, smul_eq_mul]; norm_num
  have hD1 : corSplitStrongSet D F G lam a α u₀ 1 = Set.Icc (19 / 16 : ℝ) (167 / 128 : ℝ) := by
    ext u
    simp only [corSplitStrongSet_succ, corSplitStrongSet_zero, corSplitStrongSeq_zero, hz0, hy0,
      Set.mem_Icc, Set.mem_ofPred_eq, Real.norm_eq_abs, u₀]
    constructor
    · rintro ⟨_, h1, h2⟩
      rw [← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs] at h1 h2
      constructor <;> linarith
    · rintro ⟨hu1, hu2⟩
      refine ⟨Set.mem_univ _, ?_, ?_⟩
      · rw [← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]; linarith
      · rw [← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]; linarith
  have hD_sub : ∀ p ≥ 1, corSplitStrongSet D F G lam a α u₀ p ⊆ Set.Ici (19 / 16 : ℝ) := by
    intro p hp
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hp)
    induction k with
    | zero => rw [hD1]; exact Set.Icc_subset_Ici_self
    | succ m ih => exact Subset.trans (fun _ h ↦ h.1) (ih (Nat.succ_pos m))
  have hu_ge : ∀ p ≥ 1, 19 / 16 ≤ corSplitStrongSeq D F G lam a α u₀ p ∨
      corSplitStrongSeq D F G lam a α u₀ p = 0 := by
    intro p hp
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hp)
    set Dk1 := corSplitStrongSet D F G lam a α u₀ (k + 1)
    by_cases hne : Dk1.Nonempty
    · have hcc := hybridStrongPair_isClosed_convex
        (fun u ↦ convexProjection D ((1 - lam) • u + lam • ((1 - a) • u + G u))) F α u₀ (k + 1)
      exact Or.inl (hD_sub (k + 1) hp (convexProjection_mem hne hcc.1 hcc.2 u₀))
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      right
      rw [corSplitStrongSeq_succ]
      change convexProjection Dk1 u₀ = 0
      rw [hne, convexProjection_empty_eq_zero]
  have hnot_conv : ¬ ∃ uStar ∈ fixedPointsOn D F ∩ Function.fixedPoints G,
      Tendsto (corSplitStrongSeq D F G lam a α u₀) atTop (𝓝 uStar) := by
    rintro ⟨uStar, huStar, hu_tend⟩
    rw [hFix, Set.mem_singleton_iff] at huStar; subst huStar
    have hball := Filter.eventually_atTop.mp
      (hu_tend (Metric.ball_mem_nhds (1 : ℝ) (by norm_num : (0 : ℝ) < 3 / 16)))
    obtain ⟨N, hN⟩ := hball
    have hp_ball := hN (max N 1) (le_max_left N 1)
    rw [Metric.mem_ball, Real.dist_eq] at hp_ball
    rcases hu_ge (max N 1) (le_max_right N 1) with hge | hz
    · linarith [(abs_lt.mp hp_ball).2]
    · rw [hz] at hp_ball; norm_num at hp_ball
  exact ⟨hF, hF, isDemiclosed_real_continuous _ (by fun_prop),
    isDemiclosed_real_continuous _ (by fun_prop), hFix, hFix ▸ Set.singleton_nonempty 1,
    by norm_num [a, β], by norm_num [lam], by norm_num [η], fun _ ↦ by norm_num [α, β, η],
    Set.mem_univ u₀, by rw [hD1, Set.mem_Icc]; norm_num, hnot_conv⟩

/-- Concrete counterexample on $H_1 = H_2 = \mathbb{R}$, $n = k = 2$ showing that $\Omega \ne
\emptyset$ cannot be omitted in the finite-family strong-convergence theorem even when both
$\bigcap_i (D \cap \mathrm{Fix}(F_i))$ and $\bigcap_j \mathrm{Fix}(G_j)$ are nonempty: for
$A = \mathrm{id}_{\mathbb{R}}$, $F_i = 0$, and $G_j = 1$, every local hypothesis holds yet
$\Omega = \emptyset$. -/
theorem counterexample_thm3_3_empty_omega :
    let D : Set ℝ := Set.univ
    let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let F : Fin 2 → ℝ → ℝ := fun _ _ ↦ 0
    let G : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1
    let β : ℝ := 1 / 2
    let c : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let d : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let a : Fin 2 → ℝ := ![1 / 4, 1 / 4]
    let b : Fin 2 → ℝ := ![1 / 4, 1 / 4]
    let ϑ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let φ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let lam : ℝ := 1 / 2
    let η : ℝ := 3 / 4
    let α : ℕ → ℝ := fun _ ↦ 1 / 2
    let u₀ : ℝ := 0
    (∀ i, IsDemicontractiveOn D β (F i)) ∧ (∀ j, IsDemicontractiveOn Set.univ β (G j)) ∧
      (⋂ i, fixedPointsOn D (F i)).Nonempty ∧ (⋂ j, Function.fixedPoints (G j)).Nonempty ∧
      (∀ i, IsDemiclosedAtOn D (fun u ↦ F i u - u) 0) ∧
      (∀ j, IsDemiclosedAtOn Set.univ (fun w ↦ G j w - w) 0) ∧
      (∀ i, c i ∈ Set.Ioo (0 : ℝ) 1) ∧ ∑ i, c i = 1 ∧ (∀ i, ϑ i ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ i, a i ∈ Set.Ioo 0 (1 - β)) ∧
      (∀ j, d j ∈ Set.Ioo (0 : ℝ) 1) ∧ ∑ j, d j = 1 ∧ (∀ j, φ j ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ j, b j ∈ Set.Ioo 0 (1 - β)) ∧
      lam ∈ Set.Ioo 0 (1 / ‖ContinuousLinearMap.adjoint A‖ ^ 2) ∧
      η ∈ Set.Ioo (0 : ℝ) 1 ∧ (∀ p, α p ∈ Set.Ioo 0 η) ∧ u₀ ∈ D ∧
      familySplitCommonFixedPointsOn D Set.univ A F G = ∅ ∧
      ¬ ∃ uStar ∈ familySplitCommonFixedPointsOn D Set.univ A F G,
        Tendsto (familySplitStrongSeq D A c ϑ a F d φ b G lam α u₀) atTop (𝓝 uStar) := by
  let D : Set ℝ := Set.univ; let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let F : Fin 2 → ℝ → ℝ := fun _ _ ↦ 0; let G : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1
  let β : ℝ := 1 / 2; let c : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let d : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let a : Fin 2 → ℝ := ![1 / 4, 1 / 4]; let b : Fin 2 → ℝ := ![1 / 4, 1 / 4]
  let ϑ : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let φ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let lam : ℝ := 1 / 2; let η : ℝ := 3 / 4; let α : ℕ → ℝ := fun _ ↦ 1 / 2; let u₀ : ℝ := 0
  have hF : IsDemicontractiveOn D β (fun _ : ℝ ↦ (0 : ℝ)) := isDemicontractiveOn_iff.mpr
    ⟨⟨0, Set.mem_univ 0, rfl⟩, by norm_num [β], fun u _ v hv ↦ by
      have hv0 : v = 0 := hv.2.symm; subst hv0; simp only [β]; norm_num; positivity⟩
  have hG : IsDemicontractiveOn Set.univ β (fun _ : ℝ ↦ (1 : ℝ)) := isDemicontractiveOn_iff.mpr
    ⟨⟨1, Set.mem_univ 1, rfl⟩, by norm_num [β], fun w _ v hv ↦ by
      have hv1 : v = 1 := hv.2.symm; subst hv1; simp only [β]; norm_num; positivity⟩
  have hΩ_empty : familySplitCommonFixedPointsOn D Set.univ A F G = ∅ := by
    ext u
    simp only [mem_familySplitCommonFixedPointsOn_iff, Set.mem_iInter, mem_fixedPointsOn_iff,
      Function.IsFixedPt, Fin.forall_fin_two, Set.mem_empty_iff_false, iff_false, A, F, G,
      ContinuousLinearMap.id_apply]
    rintro ⟨⟨⟨_, h0⟩, _⟩, ⟨_, h1⟩, _⟩; linarith
  refine ⟨fun _ ↦ hF, fun _ ↦ hG,
    ⟨0, Set.mem_iInter.mpr fun _ ↦ ⟨Set.mem_univ 0, rfl⟩⟩,
    ⟨1, Set.mem_iInter.mpr fun _ ↦ rfl⟩,
    fun _ ↦ isDemiclosed_real_continuous _ (by fun_prop),
    fun _ ↦ isDemiclosed_real_continuous _ (by fun_prop),
    fun i ↦ by fin_cases i <;> norm_num [c], by rw [Fin.sum_univ_two]; norm_num [c],
    fun i ↦ by fin_cases i <;> norm_num [ϑ], fun i ↦ by fin_cases i <;> norm_num [a, β],
    fun j ↦ by fin_cases j <;> norm_num [d], by rw [Fin.sum_univ_two]; norm_num [d],
    fun j ↦ by fin_cases j <;> norm_num [φ], fun j ↦ by fin_cases j <;> norm_num [b, β],
    by rw [LinearIsometryEquiv.norm_map, ContinuousLinearMap.norm_id]; norm_num [lam],
    by norm_num [η], fun _ ↦ by norm_num [α, η], Set.mem_univ u₀, hΩ_empty, ?_⟩
  rintro ⟨_, huΩ, _⟩
  rw [hΩ_empty] at huΩ
  exact huΩ

end Counterexamples

/-! ### Infinite-Dimensional Intended-Domain Witness on $\ell^2(\mathbb{N}, \mathbb{R})$ -/

section InfiniteDimensionalWitness

private lemma neg_two_smul_demicontractive_and_demiclosed_on
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {S : Set H} (h0 : (0 : H) ∈ S) :
    IsDemicontractiveOn S (1 / 3) (fun u : H ↦ (-2 : ℝ) • u) ∧
      IsDemiclosedAtOn S (fun u : H ↦ (-2 : ℝ) • u - u) 0 := by
  have hFix : fixedPointsOn S (fun u : H ↦ (-2 : ℝ) • u) = {0} := by
    ext u
    simp only [mem_fixedPointsOn_iff, Function.IsFixedPt, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, h⟩
      have h3 : (-3 : ℝ) • u = 0 := by
        calc (-3 : ℝ) • u = (-2 : ℝ) • u - (1 : ℝ) • u := by rw [← sub_smul]; norm_num
          _ = u - u := by rw [h, one_smul]
          _ = 0 := sub_self u
      exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
    · rintro rfl; exact ⟨h0, by simp⟩
  refine ⟨?_, ?_⟩
  · rw [isDemicontractiveOn_iff, hFix]
    refine ⟨Set.singleton_nonempty 0, by norm_num, fun u _ v hv ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hv; subst hv
    have hdiff : u - (-2 : ℝ) • u = (3 : ℝ) • u := by
      calc u - (-2 : ℝ) • u = (1 : ℝ) • u - (-2 : ℝ) • u := by rw [one_smul]
        _ = (3 : ℝ) • u := by rw [← sub_smul]; norm_num
    rw [sub_zero, sub_zero, hdiff, norm_smul, norm_smul]
    have hn2 : ‖(-2 : ℝ)‖ = 2 := by norm_num
    have hn3 : ‖(3 : ℝ)‖ = 3 := by norm_num
    rw [hn2, hn3]
    linarith [sq_nonneg ‖u‖]
  · rw [isDemiclosedAtOn_iff]
    intro u x _ hu_weak hu_sub
    have heq : (fun n ↦ (-2 : ℝ) • u n - u n) = fun n ↦ (-3 : ℝ) • u n := by
      ext n
      calc (-2 : ℝ) • u n - u n = (-2 : ℝ) • u n - (1 : ℝ) • u n := by rw [one_smul]
        _ = (-3 : ℝ) • u n := by rw [← sub_smul]; norm_num
    rw [heq] at hu_sub
    have hu_norm0 : Tendsto u atTop (𝓝 0) := by
      have h := hu_sub.const_smul (-3 : ℝ)⁻¹
      simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (-3 : ℝ) ≠ 0), one_smul,
        smul_zero] using h
    have hu_weak0 : Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H 0)) :=
      ((toWeakSpaceCLM ℝ H).continuous.tendsto 0).comp hu_norm0
    have hx0 : x = 0 := (toWeakSpace ℝ H).injective (tendsto_nhds_unique hu_weak hu_weak0)
    subst hx0
    exact ⟨h0, by simp⟩

/-- Non-degenerate infinite-dimensional intended-domain witness on $H_1 = H_2 =
\ell^2(\mathbb{N}, \mathbb{R})$ with $D = \overline{B}(0, 1)$, $E = \ell^2(\mathbb{N},
\mathbb{R})$, $A = \frac{1}{2} \mathrm{id}$, $F(u) = -2 u$, $G(w) = -2 w$, $\beta = \frac{1}{3}$,
$b = \frac{1}{3}$, $\lambda = 1$, $\eta = \frac{2}{3}$, $\alpha_p = \frac{1}{2}$, and initial
point $u_0 = e_0 \ne 0 \in D$: both $F$ and $G$ are $\frac{1}{3}$-demicontractive with $F - I$ and
$G - I$ demiclosed at $0$ yet $F$ is not quasi-nonexpansive on $D$, and `avgSplitStrongSeq`
converges strongly to the unique split common fixed point $u^* \in \Gamma$. -/
theorem lp_two_avgSplitStrongSeq_witness :
    let D : Set (lp (fun _ : ℕ ↦ ℝ) 2) := Metric.closedBall 0 1
    let E : Set (lp (fun _ : ℕ ↦ ℝ) 2) := Set.univ
    let A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
      (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
    let F : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 := fun u ↦ (-2 : ℝ) • u
    let G : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 := fun w ↦ (-2 : ℝ) • w
    let β : ℝ := 1 / 3
    let b : ℝ := 1 / 3
    let lam : ℝ := 1
    let η : ℝ := 2 / 3
    let α : ℕ → ℝ := fun _ ↦ 1 / 2
    let u₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧ A ≠ 0 ∧
      ‖ContinuousLinearMap.adjoint A‖ = 1 / 2 ∧
      IsClosed D ∧ Convex ℝ D ∧ Set.MapsTo A D E ∧ u₀ ∈ D ∧ u₀ ≠ 0 ∧
      IsDemicontractiveOn D β F ∧ ¬ IsQuasiNonexpansiveOn D F ∧
      IsDemicontractiveOn E β G ∧ ¬ IsQuasiNonexpansiveOn E G ∧
      IsDemiclosedAtOn D (fun u ↦ F u - u) 0 ∧ IsDemiclosedAtOn E (fun w ↦ G w - w) 0 ∧
      (splitCommonFixedPointsOn D E A F G).Nonempty ∧
      b ∈ Set.Ioo 0 (1 - β) ∧
      lam ∈ Set.Ioo 0 (1 / ‖ContinuousLinearMap.adjoint A‖ ^ 2) ∧
      η < 1 ∧ (∀ p, α p ∈ Set.Ioo β η) ∧
      ∃ uStar ∈ splitCommonFixedPointsOn D E A F G,
        Tendsto (avgSplitStrongSeq D A F G lam b α u₀) atTop (𝓝 uStar) ∧
        Tendsto (fun p ↦ A (avgSplitStrongSeq D A F G lam b α u₀ p)) atTop (𝓝 (A uStar)) ∧
        A uStar ∈ fixedPointsOn E G := by
  let D : Set (lp (fun _ : ℕ ↦ ℝ) 2) := Metric.closedBall 0 1
  let E : Set (lp (fun _ : ℕ ↦ ℝ) 2) := Set.univ
  let A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
  let F : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 := fun u ↦ (-2 : ℝ) • u
  let G : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 := fun w ↦ (-2 : ℝ) • w
  let β : ℝ := 1 / 3; let b : ℝ := 1 / 3; let lam : ℝ := 1; let η : ℝ := 2 / 3
  let α : ℕ → ℝ := fun _ ↦ 1 / 2; let u₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have hu₀_norm : ‖u₀‖ = 1 := by
    change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)‖ = 1
    rw [lp.norm_single two_pos, norm_one]
  have hu₀_mem : u₀ ∈ D := by dsimp [D]; rw [Metric.mem_closedBall, dist_zero_right, hu₀_norm]
  have hu₀_ne : u₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₀_norm]; norm_num)
  have hnt : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨⟨u₀, 0, hu₀_ne⟩⟩
  have hnot_fin : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
    intro hfin
    have hli : LinearIndependent ℝ
        (fun n : ℕ ↦ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ))) := by
      refine linearIndependent_iff'.mpr fun s c hsum i hi ↦ ?_
      have h0 : (∑ j ∈ s, c j • (lp.single (E := fun _ : ℕ ↦ ℝ) 2 j (1 : ℝ))) i = 0 := by
        rw [hsum]; rfl
      simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        lp.single_apply, Pi.single_apply, mul_ite, mul_one, mul_zero] at h0
      simpa [hi] using h0
    exact (Infinite.not_finite (α := ℕ)) hli.finite
  have hadj_norm : ‖ContinuousLinearMap.adjoint A‖ = 1 / 2 := by
    rw [LinearIsometryEquiv.norm_map]; dsimp [A]
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]; norm_num
  have hA_ne : A ≠ 0 := by
    intro h0; have hn : ‖ContinuousLinearMap.adjoint A‖ = 0 := by rw [h0, map_zero, norm_zero]
    rw [hadj_norm] at hn; norm_num at hn
  have h0D : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ D := Metric.mem_closedBall_self zero_le_one
  obtain ⟨hF, hF_demi⟩ := neg_two_smul_demicontractive_and_demiclosed_on h0D
  obtain ⟨hG, hG_demi⟩ := neg_two_smul_demicontractive_and_demiclosed_on
    (Set.mem_univ (0 : lp (fun _ : ℕ ↦ ℝ) 2))
  have hnot_qneF : ¬ IsQuasiNonexpansiveOn D F := fun hqne ↦ by
    have h0_mem : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ fixedPointsOn D F :=
      ⟨h0D, show (-2 : ℝ) • (0 : lp (fun _ : ℕ ↦ ℝ) 2) = 0 by simp⟩
    have hle := (isQuasiNonexpansiveOn_iff.mp hqne).2 hu₀_mem h0_mem
    dsimp [F] at hle; rw [sub_zero, sub_zero, norm_smul, hu₀_norm] at hle; norm_num at hle
  have hnot_qneG : ¬ IsQuasiNonexpansiveOn E G := fun hqne ↦ by
    have h0_mem : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ fixedPointsOn E G :=
      ⟨Set.mem_univ 0, show (-2 : ℝ) • (0 : lp (fun _ : ℕ ↦ ℝ) 2) = 0 by simp⟩
    have hle := (isQuasiNonexpansiveOn_iff.mp hqne).2 (Set.mem_univ u₀) h0_mem
    dsimp [G] at hle; rw [sub_zero, sub_zero, norm_smul, hu₀_norm] at hle; norm_num at hle
  have hΓ : (splitCommonFixedPointsOn D E A F G).Nonempty :=
    ⟨0, ⟨h0D, show (-2 : ℝ) • (0 : lp (fun _ : ℕ ↦ ℝ) 2) = 0 by simp⟩,
      ⟨Set.mem_univ (A 0), show G (A 0) = A 0 by simp [A, G]⟩⟩
  have hlam : lam ∈ Set.Ioo 0 (1 / ‖ContinuousLinearMap.adjoint A‖ ^ 2) := by
    rw [hadj_norm]; norm_num [lam]
  have hb : b ∈ Set.Ioo 0 (1 - β) := by norm_num [b, β]
  have hη : η < 1 := by norm_num [η]
  have hα : ∀ p, α p ∈ Set.Ioo β η := fun _ ↦ by norm_num [α, β, η]
  exact ⟨hnot_fin, hA_ne, hadj_norm, Metric.isClosed_closedBall, convex_closedBall 0 1,
    Set.mapsTo_univ A D, hu₀_mem, hu₀_ne, hF, hnot_qneF, hG, hnot_qneG, hF_demi, hG_demi,
    hΓ, hb, hlam, hη, hα, avgSplitStrongSeq_strong_convergence_of_ne_zero
      Metric.isClosed_closedBall (convex_closedBall 0 1) hA_ne (Set.mapsTo_univ A D) hF hG
      hF_demi hG_demi hΓ hlam hb hη (fun p ↦ Set.Ioo_subset_Ico_self (hα p)) hu₀_mem⟩

end InfiniteDimensionalWitness

end Papers.arxiv_2406_15366
