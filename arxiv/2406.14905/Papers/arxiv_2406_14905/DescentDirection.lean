module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morteza Maleknia, Majid Soleimani-damaneh,
   "An effective subgradient algorithm via Mifflin's line search for nonsmooth nonconvex
   multiobjective optimization", arXiv:2406.14905, https://arxiv.org/abs/2406.14905. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14905.Substationarity

/-!
# Multiobjective Steepest-Descent Directions, Backtracking, and Working-Set Enrichment

Multiobjective descent directions, Clarke and Goldstein steepest-descent subproblems, necessary
Clarke substationarity of Pareto-efficient points, the Limited Backtracking Line Search (`LBLS`)
dichotomy, and working-set enrichment on $\mathbb{R}^n$ under standard Lean axioms.

## Main declarations

- `IsDescentDirection`, `normalizedSearchDir`, `clarkeSubdiffHull`, `goldsteinSubdiffHull`,
  `isDescentDirection_normalizedSearchDir_of_min_clarkeSubdiffHull`,
  `isClarkeSubstationary_of_isLocallyWeaklyEfficient`, `isClarkeSubstationary_of_isEfficient`.
- `SuffDecrease`, `insufficientIndexSet`, `lblsTrialSteps`, `lbls`, `lbls_dichotomy`,
  `convexHull_ssubset_convexHull_insert`, `notMem_approxHull_of_inner_normalizedSearchDir_ge`,
  `notMem_convexHull_of_inner_normalizedSearchDir_ge`.

## Source correspondence

Anchored to `Paper4.tex` (`arXiv:2406.14905`): lines 130–132 and
Section 3 (`\eqref{dscent-direction}`–`\eqref{Criterion1}`, Lemma 3.1, `LBLS`, Lemma 3.2,
lines 149–295).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_14905

open Filter Set VariationalAnalysis
open scoped Topology InnerProductSpace

/-! ### Multiobjective Descent Directions and Normalized Search Directions -/

/-- A vector $d \in \mathbb{R}^n$ is a multiobjective *descent direction* for $\{f_i\}_{i=1}^p$
at $x \in \mathbb{R}^n$ if $f_i(x + t d) - f_i(x) < 0$ for all small $t > 0$ and all $i$. -/
def IsDescentDirection {n p : ℕ} (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ z > (0 : ℝ), ∀ t ∈ Set.Ioo (0 : ℝ) z, ∀ i, f i (x + t • d) - f i x < 0
/-- Definitional unfolding of `IsDescentDirection`. -/
theorem isDescentDirection_def {n p : ℕ} (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) : IsDescentDirection f x d =
      (∃ z > (0 : ℝ), ∀ t ∈ Set.Ioo (0 : ℝ) z, ∀ i, f i (x + t • d) - f i x < 0) := by rfl
/-- Logical characterization of `IsDescentDirection`. -/
@[simp, grind =] theorem isDescentDirection_iff {n p : ℕ}
    {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {x d : EuclideanSpace ℝ (Fin n)} :
    IsDescentDirection f x d ↔
      ∃ z > (0 : ℝ), ∀ t ∈ Set.Ioo (0 : ℝ) z, ∀ i, f i (x + t • d) - f i x < 0 := Iff.rfl

/-- Normalized steepest-descent direction $d = -\xi^* / \|\xi^*\|$ for $\xi^* \in \mathbb{R}^n$. -/
noncomputable def normalizedSearchDir {n : ℕ} (ξStar : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := -(‖ξStar‖⁻¹) • ξStar
/-- Definitional unfolding of `normalizedSearchDir`. -/
theorem normalizedSearchDir_def {n : ℕ} (ξStar : EuclideanSpace ℝ (Fin n)) :
    normalizedSearchDir ξStar = -(‖ξStar‖⁻¹) • ξStar := by rfl
/-- At the zero vector, `normalizedSearchDir` evaluates to `0`. -/
@[simp] theorem normalizedSearchDir_zero {n : ℕ} :
    normalizedSearchDir (0 : EuclideanSpace ℝ (Fin n)) = 0 := by simp [normalizedSearchDir_def]
/-- For nonzero $\xi^* \in \mathbb{R}^n$, `normalizedSearchDir ξStar` has unit Euclidean norm. -/
@[simp] theorem norm_normalizedSearchDir {n : ℕ} {ξStar : EuclideanSpace ℝ (Fin n)}
    (h : ξStar ≠ 0) : ‖normalizedSearchDir ξStar‖ = 1 := by
  rw [normalizedSearchDir_def, norm_smul, norm_neg, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
/-- Inner product with `normalizedSearchDir ξStar` on the right. -/
theorem inner_normalizedSearchDir_right {n : ℕ} (ξ ξStar : EuclideanSpace ℝ (Fin n)) :
    ⟪ξ, normalizedSearchDir ξStar⟫_ℝ = -‖ξStar‖⁻¹ * ⟪ξ, ξStar⟫_ℝ := by
  rw [normalizedSearchDir_def, inner_smul_right, neg_mul]
/-- Inner product with `normalizedSearchDir ξStar` on the left. -/
theorem inner_normalizedSearchDir_left {n : ℕ} (ξStar ξ : EuclideanSpace ℝ (Fin n)) :
    ⟪normalizedSearchDir ξStar, ξ⟫_ℝ = -‖ξStar‖⁻¹ * ⟪ξStar, ξ⟫_ℝ := by
  rw [normalizedSearchDir_def, inner_smul_left, RCLike.conj_to_real, neg_mul]
/-- Equivalence between $\langle \xi, d \rangle \ge -c \|\xi^*\|$ and
$\langle \xi, \xi^* \rangle \le c \|\xi^*\|^2$ for $\xi^* \neq 0$. -/
theorem neg_mul_norm_le_inner_normalizedSearchDir_iff {n : ℕ} {ξ ξStar : EuclideanSpace ℝ (Fin n)}
    (h : ξStar ≠ 0) {c : ℝ} :
    -c * ‖ξStar‖ ≤ ⟪ξ, normalizedSearchDir ξStar⟫_ℝ ↔ ⟪ξ, ξStar⟫_ℝ ≤ c * ‖ξStar‖ ^ 2 := by
  have hpos : 0 < ‖ξStar‖ := norm_pos_iff.2 h
  rw [inner_normalizedSearchDir_right]; refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · have h1 : -‖ξStar‖⁻¹ * ⟪ξ, ξStar⟫_ℝ * ‖ξStar‖ = -⟪ξ, ξStar⟫_ℝ := by field_simp [hpos.ne']
    nlinarith [mul_le_mul_of_nonneg_right hle hpos.le]
  · have h1 : ‖ξStar‖⁻¹ * (c * ‖ξStar‖ ^ 2) = c * ‖ξStar‖ := by field_simp [hpos.ne']
    linarith [mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hpos.le)]

/-! ### Compactness of Finite-Union Convex Hulls and Clarke Steepest Descent -/

private lemma neg_mem_convexNormalCone_of_min_norm {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hconv : Convex ℝ S) {ξStar : EuclideanSpace ℝ (Fin n)} (hmem : ξStar ∈ S)
    (hmin : ∀ ξ ∈ S, ‖ξStar‖ ≤ ‖ξ‖) : -ξStar ∈ convexNormalCone S ξStar := by
  rw [mem_convexNormalCone_iff]; refine ⟨hmem, fun y hy ↦ ?_⟩
  by_contra hgt; push Not at hgt
  rw [inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at hgt
  have hdiff_pos : 0 < ‖y - ξStar‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.2 fun hEq ↦ by
    rw [hEq, real_inner_self_eq_norm_sq] at hgt; linarith)
  let t : ℝ := min (1 / 2) ((‖ξStar‖ ^ 2 - ⟪ξStar, y⟫_ℝ) / ‖y - ξStar‖ ^ 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (by linarith) hdiff_pos)
  have hcomb_mem : ξStar + t • (y - ξStar) ∈ S := by
    have ht_lt : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have heq : ξStar + t • (y - ξStar) = (1 - t) • ξStar + t • y := by
      rw [sub_smul, one_smul, smul_sub]; abel
    exact heq ▸ hconv hmem hy (by linarith) ht_pos.le (by ring)
  have hnorm_le : ‖ξStar‖ ^ 2 ≤ ‖ξStar + t • (y - ξStar)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hmin _ hcomb_mem) 2
  have hexpand : ‖ξStar + t • (y - ξStar)‖ ^ 2 =
      ‖ξStar‖ ^ 2 + 2 * t * (⟪ξStar, y⟫_ℝ - ‖ξStar‖ ^ 2) + t ^ 2 * ‖y - ξStar‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le, inner_smul_right,
      inner_sub_right, real_inner_self_eq_norm_sq]; ring
  have ht_bound : t * ‖y - ξStar‖ ^ 2 ≤ ‖ξStar‖ ^ 2 - ⟪ξStar, y⟫_ℝ :=
    (le_div_iff₀ hdiff_pos).1 (min_le_right _ _); nlinarith

/-- The convex hull of a finite union of convex compact subsets of $\mathbb{R}^n$ is compact. -/
theorem isCompact_convexHull_iUnion_of_convex {n p : ℕ}
    {C : Fin p → Set (EuclideanSpace ℝ (Fin n))} (hconv : ∀ i, Convex ℝ (C i))
    (hcomp : ∀ i, IsCompact (C i)) : IsCompact (convexHull ℝ (⋃ i : Fin p, C i)) := by
  classical
  let I := {i : Fin p // (C i).Nonempty}; let q := Fintype.card I
  let e : I ≃ Fin q := Fintype.equivFin I
  let C' : Fin q → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦ C (e.symm k).1
  have hu : (⋃ i : Fin p, C i) = ⋃ k : Fin q, C' k := by
    ext v; simp only [C', mem_iUnion]
    exact ⟨fun ⟨i, hv⟩ ↦ ⟨e ⟨i, ⟨v, hv⟩⟩, by simpa using hv⟩, fun ⟨k, hv⟩ ↦ ⟨(e.symm k).1, hv⟩⟩
  rw [hu]; rcases Nat.eq_zero_or_pos q with hq0 | hq_pos
  · have : IsEmpty (Fin q) := by rw [hq0]; infer_instance
    simp [Set.iUnion_of_empty]
  · let Δ : Set (Fin q → ℝ) := (⋂ k : Fin q, {w | 0 ≤ w k}) ∩ {w | ∑ k, w k = 1}
    have hsum_cont : Continuous (fun w : Fin q → ℝ ↦ ∑ k : Fin q, w k) :=
      Finset.induction_on Finset.univ (by simpa using continuous_const) fun k s hk ih ↦ by
        simp only [Finset.sum_insert hk]; exact continuous_add.comp ((continuous_apply k).prodMk ih)
    have hΔ_closed : IsClosed Δ :=
      (isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k)).inter
        (isClosed_eq hsum_cont continuous_const)
    have hΔ_comp : IsCompact Δ := by
      refine (isCompact_univ_pi fun _ : Fin q ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)
        ).of_isClosed_subset hΔ_closed fun w hw k _ ↦ ?_
      have hw_nonneg : ∀ j, 0 ≤ w j := Set.mem_iInter.1 hw.1
      exact ⟨hw_nonneg k,
        (Finset.single_le_sum (fun j _ ↦ hw_nonneg j) (Finset.mem_univ k)).trans_eq hw.2⟩
    have hprod_comp : IsCompact (Δ ×ˢ Set.pi Set.univ C') :=
      hΔ_comp.prod (isCompact_univ_pi fun k ↦ hcomp (e.symm k).1)
    have hcont : Continuous (fun z : (Fin q → ℝ) × (Fin q → EuclideanSpace ℝ (Fin n)) ↦
        ∑ k : Fin q, z.1 k • z.2 k) :=
      Finset.induction_on Finset.univ (by simpa using continuous_const) fun k s hk ih ↦ by
        simp only [Finset.sum_insert hk]
        exact continuous_add.comp ((continuous_smul.comp (((continuous_apply k).comp
          continuous_fst).prodMk ((continuous_apply k).comp continuous_snd))).prodMk ih)
    have himg : (fun z : (Fin q → ℝ) × (Fin q → EuclideanSpace ℝ (Fin n)) ↦
        ∑ k : Fin q, z.1 k • z.2 k) '' (Δ ×ˢ Set.pi Set.univ C') =
        convexHull ℝ (⋃ k : Fin q, C' k) := by
      ext v; rw [mem_convexHull_iUnion_of_convex hq_pos (fun k ↦ hconv (e.symm k).1)
        (fun k ↦ (e.symm k).2)]
      simp only [Δ, mem_image, mem_prod, mem_inter_iff, mem_iInter, Set.mem_ofPred_eq,
        mem_univ_pi, Prod.exists]
      exact ⟨fun ⟨w, ξ, ⟨⟨hw, hsum⟩, hξ⟩, hv⟩ ↦ ⟨w, ξ, hw, hsum, hξ, hv⟩,
        fun ⟨w, ξ, hw, hsum, hξ, hv⟩ ↦ ⟨w, ξ, ⟨⟨hw, hsum⟩, hξ⟩, hv⟩⟩
    exact himg ▸ hprod_comp.image hcont

/-- Joint Clarke subdifferential convex hull $\mathrm{conv}(\bigcup_{i=1}^p \partial f_i(x))$. -/
noncomputable def clarkeSubdiffHull {n p : ℕ} (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  convexHull ℝ (⋃ i : Fin p, clarkeGradSubdiff (f i) x)
/-- Definitional unfolding of `clarkeSubdiffHull`. -/
theorem clarkeSubdiffHull_def {n p : ℕ} (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    clarkeSubdiffHull f x = convexHull ℝ (⋃ i : Fin p, clarkeGradSubdiff (f i) x) := by rfl
/-- `IsClarkeSubstationary f x` holds iff $0 \in \mathrm{clarkeSubdiffHull}(f, x)$. -/
theorem isClarkeSubstationary_iff_zero_mem_clarkeSubdiffHull {n p : ℕ}
    {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    IsClarkeSubstationary f x ↔ (0 : EuclideanSpace ℝ (Fin n)) ∈ clarkeSubdiffHull f x := by
  rw [isClarkeSubstationary_iff, clarkeSubdiffHull_def]
/-- Each Clarke subdifferential $\partial f_i(x)$ is contained in `clarkeSubdiffHull f x`. -/
theorem clarkeGradSubdiff_subset_clarkeSubdiffHull {n p : ℕ}
    (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin p) :
    clarkeGradSubdiff (f i) x ⊆ clarkeSubdiffHull f x := by
  rw [clarkeSubdiffHull_def]; exact fun _ hξ ↦ subset_convexHull ℝ _ (mem_iUnion.2 ⟨i, hξ⟩)
/-- `clarkeSubdiffHull f x` is convex. -/
theorem convex_clarkeSubdiffHull {n p : ℕ} (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Convex ℝ (clarkeSubdiffHull f x) := by
  rw [clarkeSubdiffHull_def]; exact convex_convexHull ℝ _
/-- For locally Lipschitz objectives, `clarkeSubdiffHull f x` is compact. -/
theorem isCompact_clarkeSubdiffHull {n p : ℕ} {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ i, LocallyLipschitz (f i)) (x : EuclideanSpace ℝ (Fin n)) :
    IsCompact (clarkeSubdiffHull f x) := by
  rw [clarkeSubdiffHull_def]; exact isCompact_convexHull_iUnion_of_convex
    (fun i ↦ convex_clarkeGradSubdiff (f i) x) fun i ↦ isCompact_clarkeGradSubdiff (hf i) x
/-- For locally Lipschitz objectives, `clarkeSubdiffHull f x` is closed. -/
theorem isClosed_clarkeSubdiffHull {n p : ℕ} {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ i, LocallyLipschitz (f i)) (x : EuclideanSpace ℝ (Fin n)) :
    IsClosed (clarkeSubdiffHull f x) := (isCompact_clarkeSubdiffHull hf x).isClosed
/-- For $p > 0$ and locally Lipschitz objectives, `clarkeSubdiffHull f x` is nonempty. -/
theorem nonempty_clarkeSubdiffHull {n p : ℕ} (hp : 0 < p)
    {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ i, LocallyLipschitz (f i))
    (x : EuclideanSpace ℝ (Fin n)) : (clarkeSubdiffHull f x).Nonempty :=
  (locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (hf ⟨0, hp⟩) x).nonempty_clarkeGradSubdiff
    |>.mono (clarkeGradSubdiff_subset_clarkeSubdiffHull f x ⟨0, hp⟩)
/-- For $p > 0$ and locally Lipschitz objectives, the metric projection of $0$ onto
`clarkeSubdiffHull f x` lies in `clarkeSubdiffHull f x` and minimizes the norm on it. -/
theorem metricProj_zero_mem_and_norm_le_clarkeSubdiffHull {n p : ℕ} (hp : 0 < p)
    {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ i, LocallyLipschitz (f i))
    (x : EuclideanSpace ℝ (Fin n)) :
    Optimization.metricProj (clarkeSubdiffHull f x) 0 ∈ clarkeSubdiffHull f x ∧
      ∀ ξ ∈ clarkeSubdiffHull f x, ‖Optimization.metricProj (clarkeSubdiffHull f x) 0‖ ≤ ‖ξ‖ := by
  set ξStar := Optimization.metricProj (clarkeSubdiffHull f x) 0
  have hne := nonempty_clarkeSubdiffHull hp hf x
  have hcl := isClosed_clarkeSubdiffHull hf x; have hcv := convex_clarkeSubdiffHull f x
  refine ⟨Optimization.metricProj_mem hne hcl hcv 0, fun ξ hξ ↦ ?_⟩
  rcases eq_or_ne ξStar 0 with h0 | h0; · simp [h0]
  · have hpos : 0 < ‖ξStar‖ := norm_pos_iff.2 h0
    have h1 := Optimization.inner_sub_metricProj_le_zero hne hcl hcv 0 hξ
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h1
    nlinarith [real_inner_le_norm ξStar ξ]

/-- Normal-cone optimality $-\xi^* \in \mathcal{N}(\mathrm{clarkeSubdiffHull}(f, x), \xi^*)$ for
any norm minimizer $\xi^*$ on `clarkeSubdiffHull f x`. -/
theorem neg_mem_convexNormalCone_clarkeSubdiffHull {n p : ℕ}
    {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {x ξStar : EuclideanSpace ℝ (Fin n)}
    (hmem : ξStar ∈ clarkeSubdiffHull f x) (hmin : ∀ ξ ∈ clarkeSubdiffHull f x, ‖ξStar‖ ≤ ‖ξ‖) :
    -ξStar ∈ convexNormalCone (clarkeSubdiffHull f x) ξStar :=
  neg_mem_convexNormalCone_of_min_norm (convex_clarkeSubdiffHull f x) hmem hmin
/-- Variational inequality $\langle \xi, \xi^* \rangle \ge \|\xi^*\|^2$ for every
$\xi \in \mathrm{clarkeSubdiffHull}(f, x)$ when $\xi^*$ minimizes the norm. -/
theorem norm_sq_le_inner_of_min_clarkeSubdiffHull {n p : ℕ}
    {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {x ξStar ξ : EuclideanSpace ℝ (Fin n)}
    (hmem : ξStar ∈ clarkeSubdiffHull f x) (hmin : ∀ η ∈ clarkeSubdiffHull f x, ‖ξStar‖ ≤ ‖η‖)
    (hξ : ξ ∈ clarkeSubdiffHull f x) : ‖ξStar‖ ^ 2 ≤ ⟪ξ, ξStar⟫_ℝ := by
  have h := (mem_convexNormalCone_iff.1
    (neg_mem_convexNormalCone_clarkeSubdiffHull hmem hmin)).2 ξ hξ
  rw [inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm] at h; linarith
/-- For locally Lipschitz objectives and any norm minimizer $\xi^*$ on `clarkeSubdiffHull f x`,
every Clarke directional derivative along $d = -\xi^* / \|\xi^*\|$ is at most $-\|\xi^*\|$. -/
theorem clarkeDirDeriv_normalizedSearchDir_le_neg_norm {n p : ℕ}
    {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ i, LocallyLipschitz (f i))
    {x ξStar : EuclideanSpace ℝ (Fin n)} (hmem : ξStar ∈ clarkeSubdiffHull f x)
    (hmin : ∀ ξ ∈ clarkeSubdiffHull f x, ‖ξStar‖ ≤ ‖ξ‖) (i : Fin p) :
    (clarkeDirDeriv (f i) x (normalizedSearchDir ξStar)).toReal ≤ -‖ξStar‖ := by
  obtain ⟨⟨ξ₀, hξ₀, heq⟩, _⟩ :=
    isGreatest_inner_clarkeGradSubdiff (hf i) x (normalizedSearchDir ξStar)
  dsimp only at heq; rw [← heq, inner_normalizedSearchDir_right]
  rcases eq_or_ne ξStar 0 with rfl | hne; · simp
  · have hpos : 0 < ‖ξStar‖ := norm_pos_iff.2 hne
    have hsq := norm_sq_le_inner_of_min_clarkeSubdiffHull hmem hmin
      (clarkeGradSubdiff_subset_clarkeSubdiffHull f x i hξ₀)
    have hmul := mul_le_mul_of_nonneg_left hsq (inv_nonneg.2 hpos.le)
    have hsimp : ‖ξStar‖⁻¹ * ‖ξStar‖ ^ 2 = ‖ξStar‖ := by field_simp [hpos.ne']
    linarith

/-- If $\xi^* \neq 0$ minimizes the norm over $\mathrm{conv}(\bigcup_{i=1}^p \partial f_i(x))$ for
locally Lipschitz objectives, then $\bar d = -\xi^* / \|\xi^*\|$ is a descent direction at $x$. -/
theorem isDescentDirection_normalizedSearchDir_of_min_clarkeSubdiffHull {n p : ℕ}
    {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ i, LocallyLipschitz (f i))
    {x ξStar : EuclideanSpace ℝ (Fin n)} (hmem : ξStar ∈ clarkeSubdiffHull f x)
    (hne : ξStar ≠ 0) (hmin : ∀ ξ ∈ clarkeSubdiffHull f x, ‖ξStar‖ ≤ ‖ξ‖) :
    IsDescentDirection f x (normalizedSearchDir ξStar) := by
  have hp : 0 < p :=
    Nat.pos_of_ne_zero fun hp0 ↦ by subst hp0; simp [clarkeSubdiffHull_def] at hmem
  set d := normalizedSearchDir ξStar
  have hnorm_pos : 0 < ‖ξStar‖ := norm_pos_iff.2 hne
  have hex_i : ∀ i : Fin p, ∃ z > (0 : ℝ),
      ∀ t ∈ Set.Ioo (0 : ℝ) z, f i (x + t • d) - f i x < 0 := fun i ↦ by
    obtain ⟨K, hK⟩ := locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (hf i) x
    have hd_le := clarkeDirDeriv_normalizedSearchDir_le_neg_norm hf hmem hmin i
    have hlt : Filter.limsup (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
          (((f i (q.1 + q.2 • d) - f i q.1) / q.2 : ℝ) : EReal))
        (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) < ((0 : ℝ) : EReal) := by
      rw [← clarkeDirDeriv_def, ← hK.coe_toReal_clarkeDirDeriv d]
      exact EReal.coe_lt_coe_iff.2 (by linarith)
    obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.1 (eventually_lt_of_limsup_lt hlt)
    obtain ⟨W, hW, hWV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hV
    obtain ⟨z, hz, hball⟩ := Metric.mem_nhds_iff.1 hW
    refine ⟨z, hz, fun t ht ↦ ?_⟩
    have htW : t ∈ W := hball (by simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2)
    have hmem_UV : (x, t) ∈ U ×ˢ V := ⟨mem_of_mem_nhds hU, hWV ⟨htW, mem_Ioi.2 ht.1⟩⟩
    have hquot : (((f i (x + t • d) - f i x) / t : ℝ) : EReal) < ((0 : ℝ) : EReal) := hUV hmem_UV
    have hmul := mul_lt_mul_of_pos_right (EReal.coe_lt_coe_iff.1 hquot) ht.1
    simpa [div_mul_cancel₀ _ ht.1.ne'] using hmul
  choose z hz_pos hz_lt using hex_i
  have huniv_ne : (Finset.univ : Finset (Fin p)).Nonempty :=
    Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hp)
  exact ⟨Finset.univ.inf' huniv_ne z, (Finset.lt_inf'_iff huniv_ne).2 fun i _ ↦ hz_pos i,
    fun t ht i ↦ hz_lt i t ⟨ht.1, ht.2.trans_le (Finset.inf'_le z (Finset.mem_univ i))⟩⟩

/-! ### First-Order Necessary Condition for Pareto Optimality -/

/-- Every unconstrained locally weakly Pareto-efficient point $x \in \mathbb{R}^n$ of locally
Lipschitz objectives $\{f_i\}_{i=1}^p$ ($p > 0$) is Clarke substationary. -/
theorem isClarkeSubstationary_of_isLocallyWeaklyEfficient {n p : ℕ} (hp : 0 < p)
    {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ i, LocallyLipschitz (f i))
    {x : EuclideanSpace ℝ (Fin n)}
    (heff : Multiobjective.IsLocallyWeaklyEfficient Set.univ (fun y i ↦ f i y) x) :
    IsClarkeSubstationary f x := by
  by_contra hnot
  obtain ⟨hmem, hmin⟩ := metricProj_zero_mem_and_norm_le_clarkeSubdiffHull hp hf x
  set ξStar := Optimization.metricProj (clarkeSubdiffHull f x) 0
  have hne : ξStar ≠ 0 := fun h0 ↦
    hnot (isClarkeSubstationary_iff_zero_mem_clarkeSubdiffHull.2 (h0 ▸ hmem))
  obtain ⟨z, hz, hdesc⟩ :=
    isDescentDirection_normalizedSearchDir_of_min_clarkeSubdiffHull hf hmem hne hmin
  obtain ⟨_, r, hr, hweak⟩ := Multiobjective.isLocallyWeaklyEfficient_iff_exists_ball_pos.1 heff
  let t : ℝ := min z r / 2; have ht_pos : 0 < t := half_pos (lt_min hz hr)
  have ht_lt_z : t < z := (half_lt_self (lt_min hz hr)).trans_le (min_le_left z r)
  have ht_lt_r : t < r := (half_lt_self (lt_min hz hr)).trans_le (min_le_right z r)
  have hy_mem : x + t • normalizedSearchDir ξStar ∈ Set.univ ∩ Metric.ball x r := by
    refine ⟨mem_univ _, ?_⟩; rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le, norm_normalizedSearchDir hne, mul_one]; exact ht_lt_r
  obtain ⟨i, hi⟩ := (Multiobjective.isWeaklyEfficient_iff_exists_not_lt.1 hweak).2 _ hy_mem
  exact hi (sub_neg.1 (hdesc t ⟨ht_pos, ht_lt_z⟩ i))
/-- Every unconstrained Pareto-efficient point $x \in \mathbb{R}^n$ of locally Lipschitz
objectives $\{f_i\}_{i=1}^p$ ($p > 0$) is Clarke substationary. -/
theorem isClarkeSubstationary_of_isEfficient {n p : ℕ} (hp : 0 < p)
    {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ i, LocallyLipschitz (f i))
    {x : EuclideanSpace ℝ (Fin n)}
    (heff : Multiobjective.IsEfficient Set.univ (fun y i ↦ f i y) x) :
    IsClarkeSubstationary f x := by
  have : Nonempty (Fin p) := Fin.pos_iff_nonempty.1 hp
  exact isClarkeSubstationary_of_isLocallyWeaklyEfficient hp hf
    heff.isWeaklyEfficient.isLocallyWeaklyEfficient

/-! ### Stabilized Goldstein Steepest-Descent Subproblem Carrier -/

/-- Joint Goldstein $\varepsilon$-subdifferential convex hull
$\mathrm{conv}(\bigcup_{i=1}^p \partial_\varepsilon f_i(x))$. -/
noncomputable def goldsteinSubdiffHull {n p : ℕ} (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  convexHull ℝ (⋃ i : Fin p, goldsteinOpenSubdiff (f i) ε x)
/-- Definitional unfolding of `goldsteinSubdiffHull`. -/
theorem goldsteinSubdiffHull_def {n p : ℕ} (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : goldsteinSubdiffHull f ε x =
      convexHull ℝ (⋃ i : Fin p, goldsteinOpenSubdiff (f i) ε x) := by rfl
/-- Each $\partial_\varepsilon f_i(x)$ is contained in `goldsteinSubdiffHull f ε x`. -/
theorem goldsteinOpenSubdiff_subset_goldsteinSubdiffHull {n p : ℕ}
    (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin p) : goldsteinOpenSubdiff (f i) ε x ⊆ goldsteinSubdiffHull f ε x := by
  rw [goldsteinSubdiffHull_def]; exact fun _ hξ ↦ subset_convexHull ℝ _ (mem_iUnion.2 ⟨i, hξ⟩)
/-- For $\varepsilon > 0$, `clarkeSubdiffHull f x ⊆ goldsteinSubdiffHull f ε x`. -/
theorem clarkeSubdiffHull_subset_goldsteinSubdiffHull {n p : ℕ}
    (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin n)) : clarkeSubdiffHull f x ⊆ goldsteinSubdiffHull f ε x := by
  rw [clarkeSubdiffHull_def, goldsteinSubdiffHull_def]
  exact convexHull_mono (iUnion_mono fun i ↦
    clarkeGradSubdiff_subset_goldsteinOpenSubdiff (f i) hε x)
/-- `goldsteinSubdiffHull f ε x` is convex. -/
theorem convex_goldsteinSubdiffHull {n p : ℕ} (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Convex ℝ (goldsteinSubdiffHull f ε x) := by
  rw [goldsteinSubdiffHull_def]; exact convex_convexHull ℝ _
/-- For locally Lipschitz objectives, `goldsteinSubdiffHull f ε x` is compact. -/
theorem isCompact_goldsteinSubdiffHull {n p : ℕ} {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ i, LocallyLipschitz (f i)) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsCompact (goldsteinSubdiffHull f ε x) := by
  rw [goldsteinSubdiffHull_def]; exact isCompact_convexHull_iUnion_of_convex
    (fun i ↦ convex_goldsteinOpenSubdiff (f i) ε x)
    fun i ↦ isCompact_goldsteinOpenSubdiff (hf i) ε x
/-- For locally Lipschitz objectives, `goldsteinSubdiffHull f ε x` is closed. -/
theorem isClosed_goldsteinSubdiffHull {n p : ℕ} {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ i, LocallyLipschitz (f i)) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsClosed (goldsteinSubdiffHull f ε x) := (isCompact_goldsteinSubdiffHull hf ε x).isClosed
/-- For $p > 0$, $\varepsilon > 0$, and locally Lipschitz objectives,
`goldsteinSubdiffHull f ε x` is nonempty. -/
theorem nonempty_goldsteinSubdiffHull {n p : ℕ} (hp : 0 < p)
    {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ i, LocallyLipschitz (f i)) {ε : ℝ}
    (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin n)) : (goldsteinSubdiffHull f ε x).Nonempty :=
  (nonempty_goldsteinOpenSubdiff (hf ⟨0, hp⟩) hε x).mono
    (goldsteinOpenSubdiff_subset_goldsteinSubdiffHull f ε x ⟨0, hp⟩)

/-! ### Sufficient Decrease and Limited Backtracking Line Search (`LBLS`) -/

/-- Armijo multiobjective sufficient-decrease condition along $d = -\xi^* / \|\xi^*\|$. -/
def SuffDecrease {n p : ℕ} (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x ξStar : EuclideanSpace ℝ (Fin n)) (β t : ℝ) : Prop :=
  ∀ i, f i (x + t • normalizedSearchDir ξStar) - f i x ≤ -β * t * ‖ξStar‖
/-- Definitional unfolding of `SuffDecrease`. -/
theorem suffDecrease_def {n p : ℕ} (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x ξStar : EuclideanSpace ℝ (Fin n)) (β t : ℝ) : SuffDecrease f x ξStar β t =
      (∀ i, f i (x + t • normalizedSearchDir ξStar) - f i x ≤ -β * t * ‖ξStar‖) := by rfl
/-- Logical characterization of `SuffDecrease`. -/
@[simp, grind =] theorem suffDecrease_iff {n p : ℕ}
    {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {x ξStar : EuclideanSpace ℝ (Fin n)} {β t : ℝ} :
    SuffDecrease f x ξStar β t ↔
      ∀ i, f i (x + t • normalizedSearchDir ξStar) - f i x ≤ -β * t * ‖ξStar‖ := Iff.rfl
/-- Exact index set $\mathcal{I}$ of objectives admitting no step $t \ge \bar t$ with Armijo
decrease. -/
def insufficientIndexSet {n p : ℕ} (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x ξStar : EuclideanSpace ℝ (Fin n)) (β tBar : ℝ) : Set (Fin p) :=
  {i | ¬ ∃ t ≥ tBar, f i (x + t • normalizedSearchDir ξStar) - f i x ≤ -β * t * ‖ξStar‖}
/-- Definitional unfolding of `insufficientIndexSet`. -/
theorem insufficientIndexSet_def {n p : ℕ} (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x ξStar : EuclideanSpace ℝ (Fin n)) (β tBar : ℝ) : insufficientIndexSet f x ξStar β tBar =
      {i | ¬ ∃ t ≥ tBar,
        f i (x + t • normalizedSearchDir ξStar) - f i x ≤ -β * t * ‖ξStar‖} := by rfl
/-- Membership characterization for `insufficientIndexSet`. -/
@[simp, grind =] theorem mem_insufficientIndexSet_iff {n p : ℕ}
    {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {x ξStar : EuclideanSpace ℝ (Fin n)}
    {β tBar : ℝ} {i : Fin p} : i ∈ insufficientIndexSet f x ξStar β tBar ↔
      ¬ ∃ t ≥ tBar, f i (x + t • normalizedSearchDir ξStar) - f i x ≤ -β * t * ‖ξStar‖ := Iff.rfl
/-- Trial step sizes $(t_0, r t_0, \ldots, r^\tau t_0, \bar t)$ of `LBLS`. -/
noncomputable def lblsTrialSteps (r t0 tBar : ℝ) (τ : ℕ) : List ℝ :=
  (List.range (τ + 1)).map (fun m ↦ r ^ m * t0) ++ [tBar]
/-- Definitional unfolding of `lblsTrialSteps`. -/
theorem lblsTrialSteps_def (r t0 tBar : ℝ) (τ : ℕ) :
    lblsTrialSteps r t0 tBar τ = (List.range (τ + 1)).map (fun m ↦ r ^ m * t0) ++ [tBar] := by rfl
/-- `tBar` always belongs to `lblsTrialSteps r t0 tBar τ`. -/
theorem tBar_mem_lblsTrialSteps (r t0 tBar : ℝ) (τ : ℕ) :
    tBar ∈ lblsTrialSteps r t0 tBar τ := by simp [lblsTrialSteps_def]
/-- Under $0 < r \le 1$, $0 < \bar t$, and $\bar t \le r^\tau t_0$, every trial step in
`lblsTrialSteps r t0 tBar τ` is at least $\bar t$. -/
theorem le_of_mem_lblsTrialSteps {r t0 tBar : ℝ} {τ : ℕ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (htBar : 0 < tBar) (htau : tBar ≤ r ^ τ * t0)
    {t : ℝ} (ht : t ∈ lblsTrialSteps r t0 tBar τ) : tBar ≤ t := by
  rw [lblsTrialSteps_def, List.mem_append] at ht; rcases ht with ht | ht
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ht
    have hm_le : m ≤ τ := Nat.lt_succ_iff.1 (List.mem_range.1 hm)
    have ht0_pos : 0 < t0 := pos_of_mul_pos_right (htBar.trans_le htau) (pow_pos hr0 τ).le
    exact htau.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr0.le hr1 hm_le) ht0_pos.le)
  · exact (List.mem_singleton.1 ht).ge

/-- Limited Backtracking Line Search (`LBLS`): returns `(t, ∅)` at the first trial step satisfying
`SuffDecrease`, or `(0, Ĩ)` where `Ĩ` collects objectives failing Armijo decrease at `tBar`. -/
noncomputable def lbls {n p : ℕ} (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x ξStar : EuclideanSpace ℝ (Fin n)) (β tBar r t0 : ℝ) (τ : ℕ) : ℝ × Finset (Fin p) :=
  match (lblsTrialSteps r t0 tBar τ).find?
      (fun t ↦ @decide (SuffDecrease f x ξStar β t) (Classical.propDecidable _)) with
  | some t => (t, ∅)
  | none => (0, @Finset.filter (Fin p)
      (fun i ↦ -(β * tBar * ‖ξStar‖) < f i (x + tBar • normalizedSearchDir ξStar) - f i x)
      (fun _ ↦ Classical.propDecidable _) Finset.univ)
/-- Definitional unfolding of `lbls`. -/
theorem lbls_def {n p : ℕ} (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x ξStar : EuclideanSpace ℝ (Fin n)) (β tBar r t0 : ℝ) (τ : ℕ) :
    lbls f x ξStar β tBar r t0 τ =
      match (lblsTrialSteps r t0 tBar τ).find?
          (fun t ↦ @decide (SuffDecrease f x ξStar β t) (Classical.propDecidable _)) with
      | some t => (t, ∅)
      | none => (0, @Finset.filter (Fin p)
          (fun i ↦ -(β * tBar * ‖ξStar‖) < f i (x + tBar • normalizedSearchDir ξStar) - f i x)
          (fun _ ↦ Classical.propDecidable _) Finset.univ) := by rfl
/-- Any objective index in `(lbls ...).2` strictly violates Armijo decrease at `tBar`. -/
theorem lt_of_mem_lbls_snd {n p : ℕ} {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x ξStar : EuclideanSpace ℝ (Fin n)} {β tBar r t0 : ℝ} {τ : ℕ} {i : Fin p}
    (hi : i ∈ (lbls f x ξStar β tBar r t0 τ).2) :
    -(β * tBar * ‖ξStar‖) < f i (x + tBar • normalizedSearchDir ξStar) - f i x := by
  rw [lbls_def] at hi; split at hi; · simp at hi
  · exact (Finset.mem_filter.1 hi).2
/-- Case I / Case II dichotomy for `lbls`: either a serious step $t \ge \bar t > 0$ with
$\tilde{\mathcal{I}} = \emptyset$, global sufficient decrease, and $\mathcal{I} = \emptyset$, or a
null step $t = 0$ with nonempty $\tilde{\mathcal{I}} \supseteq \mathcal{I}$. -/
theorem lbls_dichotomy {n p : ℕ} (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x ξStar : EuclideanSpace ℝ (Fin n)) (β : ℝ) {tBar r t0 : ℝ} {τ : ℕ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (htBar : 0 < tBar) (htau : tBar ≤ r ^ τ * t0) :
    (0 < (lbls f x ξStar β tBar r t0 τ).1 ∧ tBar ≤ (lbls f x ξStar β tBar r t0 τ).1 ∧
      (lbls f x ξStar β tBar r t0 τ).2 = ∅ ∧
      SuffDecrease f x ξStar β (lbls f x ξStar β tBar r t0 τ).1 ∧
      insufficientIndexSet f x ξStar β tBar = ∅) ∨
    ((lbls f x ξStar β tBar r t0 τ).1 = 0 ∧ ((lbls f x ξStar β tBar r t0 τ).2).Nonempty ∧
      (∀ i, i ∈ (lbls f x ξStar β tBar r t0 τ).2 ↔
        -(β * tBar * ‖ξStar‖) < f i (x + tBar • normalizedSearchDir ξStar) - f i x) ∧
      insufficientIndexSet f x ξStar β tBar ⊆ ↑((lbls f x ξStar β tBar r t0 τ).2)) := by
  let pDec : ℝ → Bool := fun t ↦ @decide (SuffDecrease f x ξStar β t) (Classical.propDecidable _)
  have hlbls : lbls f x ξStar β tBar r t0 τ =
      match (lblsTrialSteps r t0 tBar τ).find? pDec with
      | some t => (t, ∅)
      | none => (0, @Finset.filter (Fin p)
          (fun i ↦ -(β * tBar * ‖ξStar‖) < f i (x + tBar • normalizedSearchDir ξStar) - f i x)
          (fun _ ↦ Classical.propDecidable _) Finset.univ) := lbls_def ..
  rw [hlbls]; rcases hfind : (lblsTrialSteps r t0 tBar τ).find? pDec with _ | t
  · right; refine ⟨rfl, ?_, fun i ↦ by simp, fun i hi ↦ ?_⟩
    · have hnot : ¬ SuffDecrease f x ξStar β tBar := fun hs ↦
        List.find?_eq_none.1 hfind tBar (tBar_mem_lblsTrialSteps r t0 tBar τ)
          (@decide_eq_true _ (Classical.propDecidable _) hs)
      rw [suffDecrease_iff] at hnot; push Not at hnot
      obtain ⟨i, hi⟩ := hnot; exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, by linarith⟩⟩
    · rw [mem_insufficientIndexSet_iff] at hi
      have hnot : ¬ (f i (x + tBar • normalizedSearchDir ξStar) - f i x ≤ -β * tBar * ‖ξStar‖) :=
        fun hle ↦ hi ⟨tBar, le_rfl, hle⟩
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ i, by linarith⟩)
  · left
    have ht_ge : tBar ≤ t :=
      le_of_mem_lblsTrialSteps hr0 hr1 htBar htau (List.mem_of_find?_eq_some hfind)
    have hdec : pDec t = true := List.find?_some hfind
    have hsuff : SuffDecrease f x ξStar β t :=
      @of_decide_eq_true _ (Classical.propDecidable _) hdec
    refine ⟨htBar.trans_le ht_ge, ht_ge, rfl, hsuff, ?_⟩
    ext i; simp only [mem_insufficientIndexSet_iff, mem_empty_iff_false, iff_false, not_not]
    exact ⟨t, ht_ge, hsuff i⟩
/-- Under standard `LBLS` step-size bounds, the returned step size is nonnegative. -/
theorem lbls_fst_nonneg {n p : ℕ} (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x ξStar : EuclideanSpace ℝ (Fin n)) (β : ℝ) {tBar r t0 : ℝ} {τ : ℕ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (htBar : 0 < tBar) (htau : tBar ≤ r ^ τ * t0) :
    0 ≤ (lbls f x ξStar β tBar r t0 τ).1 := by
  rcases lbls_dichotomy f x ξStar β hr0 hr1 htBar htau with h | h; · exact h.1.le
  · exact h.1.ge
/-- Case I projection for `lbls` when `(lbls ...).1 > 0`. -/
theorem lbls_pos_imp {n p : ℕ} {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x ξStar : EuclideanSpace ℝ (Fin n)} {β tBar r t0 : ℝ} {τ : ℕ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (htBar : 0 < tBar) (htau : tBar ≤ r ^ τ * t0)
    (hpos : 0 < (lbls f x ξStar β tBar r t0 τ).1) :
    tBar ≤ (lbls f x ξStar β tBar r t0 τ).1 ∧ (lbls f x ξStar β tBar r t0 τ).2 = ∅ ∧
      SuffDecrease f x ξStar β (lbls f x ξStar β tBar r t0 τ).1 ∧
      insufficientIndexSet f x ξStar β tBar = ∅ := by
  rcases lbls_dichotomy f x ξStar β hr0 hr1 htBar htau with h | h; · exact h.2
  · linarith [h.1]
/-- Case II projection for `lbls` when `(lbls ...).1 = 0`. -/
theorem lbls_eq_zero_imp {n p : ℕ} {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x ξStar : EuclideanSpace ℝ (Fin n)} {β tBar r t0 : ℝ} {τ : ℕ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (htBar : 0 < tBar) (htau : tBar ≤ r ^ τ * t0)
    (hzero : (lbls f x ξStar β tBar r t0 τ).1 = 0) :
    ((lbls f x ξStar β tBar r t0 τ).2).Nonempty ∧
      (∀ i, i ∈ (lbls f x ξStar β tBar r t0 τ).2 ↔
        -(β * tBar * ‖ξStar‖) < f i (x + tBar • normalizedSearchDir ξStar) - f i x) ∧
      insufficientIndexSet f x ξStar β tBar ⊆ ↑((lbls f x ξStar β tBar r t0 τ).2) := by
  rcases lbls_dichotomy f x ξStar β hr0 hr1 htBar htau with h | h; · linarith [h.1]
  · exact h.2

/-! ### Working-Set Enrichment and Subgradient Separation -/

/-- Inserting $\xi_{\mathrm{new}} \notin \mathrm{conv}(A)$ strictly enlarges $\mathrm{conv}(A)$. -/
theorem convexHull_ssubset_convexHull_insert {n : ℕ} [DecidableEq (EuclideanSpace ℝ (Fin n))]
    {A : Finset (EuclideanSpace ℝ (Fin n))} {ξNew : EuclideanSpace ℝ (Fin n)}
    (hnot : ξNew ∉ convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin n)))) :
    convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin n))) ⊂
      convexHull ℝ ((insert ξNew A : Finset (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))) := by
  rw [Finset.coe_insert, ssubset_iff_subset_not_subset]
  exact ⟨convexHull_mono (Set.subset_insert ξNew (A : Set (EuclideanSpace ℝ (Fin n)))),
    fun hsub ↦ hnot (hsub (subset_convexHull ℝ _ (Set.mem_insert ξNew _)))⟩
/-- If $\xi^* \neq 0$ minimizes the norm over `approxHull S`, $c < 1$, and
$\langle \xi_{\mathrm{new}}, d \rangle \ge -c \|\xi^*\|$, then
$\xi_{\mathrm{new}} \notin \mathrm{approxHull}(S)$. -/
theorem notMem_approxHull_of_inner_normalizedSearchDir_ge {n p : ℕ}
    {S : Fin p → Finset (EuclideanSpace ℝ (Fin n))} {ξStar ξNew : EuclideanSpace ℝ (Fin n)}
    (hmem : ξStar ∈ approxHull S) (hmin : ∀ ξ ∈ approxHull S, ‖ξStar‖ ≤ ‖ξ‖)
    (hξStar_ne : ξStar ≠ 0) {c : ℝ} (hc : c < 1)
    (hcrit : -c * ‖ξStar‖ ≤ ⟪ξNew, normalizedSearchDir ξStar⟫_ℝ) : ξNew ∉ approxHull S := by
  intro hξNew; have hnorm_sq_pos : 0 < ‖ξStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hξStar_ne)
  have hge := (mem_convexNormalCone_iff.1
    (neg_mem_convexNormalCone_of_min_norm (convex_approxHull S) hmem hmin)).2 ξNew hξNew
  rw [inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm] at hge
  nlinarith [(neg_mul_norm_le_inner_normalizedSearchDir_iff hξStar_ne).1 hcrit]
/-- If $\xi^* \neq 0$ minimizes the norm over `approxHull S`, $c < 1$, and
$\langle \xi_{\mathrm{new}}, d \rangle \ge -c \|\xi^*\|$, then
$\xi_{\mathrm{new}} \notin \mathrm{conv}(\mathcal{S}_{\bar i})$. -/
theorem notMem_convexHull_of_inner_normalizedSearchDir_ge {n p : ℕ}
    {S : Fin p → Finset (EuclideanSpace ℝ (Fin n))} {ξStar ξNew : EuclideanSpace ℝ (Fin n)}
    (hmem : ξStar ∈ approxHull S) (hmin : ∀ ξ ∈ approxHull S, ‖ξStar‖ ≤ ‖ξ‖)
    (hξStar_ne : ξStar ≠ 0) {c : ℝ} (hc : c < 1)
    (hcrit : -c * ‖ξStar‖ ≤ ⟪ξNew, normalizedSearchDir ξStar⟫_ℝ) (iBar : Fin p) :
    ξNew ∉ convexHull ℝ (S iBar : Set (EuclideanSpace ℝ (Fin n))) :=
  fun h ↦ notMem_approxHull_of_inner_normalizedSearchDir_ge hmem hmin hξStar_ne hc hcrit
    (convexHull_subset_approxHull S iBar h)
/-- Specialization of `notMem_approxHull_of_inner_normalizedSearchDir_ge` to `minNormSubgrad S`. -/
theorem notMem_approxHull_minNormSubgrad_of_inner_ge {n p : ℕ} (hp : 0 < p)
    {S : Fin p → Finset (EuclideanSpace ℝ (Fin n))} (hne : ∀ i, (S i).Nonempty)
    (hξStar_ne : minNormSubgrad S ≠ 0) {c : ℝ} (hc : c < 1) {ξNew : EuclideanSpace ℝ (Fin n)}
    (hcrit : -c * ‖minNormSubgrad S‖ ≤ ⟪ξNew, normalizedSearchDir (minNormSubgrad S)⟫_ℝ) :
    ξNew ∉ approxHull S :=
  notMem_approxHull_of_inner_normalizedSearchDir_ge (minNormSubgrad_mem hp hne)
    (fun _ hξ ↦ norm_minNormSubgrad_le hp hne hξ) hξStar_ne hc hcrit
/-- Specialization of `notMem_convexHull_of_inner_normalizedSearchDir_ge` to `minNormSubgrad S`. -/
theorem notMem_convexHull_minNormSubgrad_of_inner_ge {n p : ℕ} (hp : 0 < p)
    {S : Fin p → Finset (EuclideanSpace ℝ (Fin n))} (hne : ∀ i, (S i).Nonempty)
    (hξStar_ne : minNormSubgrad S ≠ 0) {c : ℝ} (hc : c < 1) {ξNew : EuclideanSpace ℝ (Fin n)}
    (hcrit : -c * ‖minNormSubgrad S‖ ≤ ⟪ξNew, normalizedSearchDir (minNormSubgrad S)⟫_ℝ)
    (iBar : Fin p) : ξNew ∉ convexHull ℝ (S iBar : Set (EuclideanSpace ℝ (Fin n))) :=
  notMem_convexHull_of_inner_normalizedSearchDir_ge (minNormSubgrad_mem hp hne)
    (fun _ hξ ↦ norm_minNormSubgrad_le hp hne hξ) hξStar_ne hc hcrit iBar

end Papers.arxiv_2406_14905
