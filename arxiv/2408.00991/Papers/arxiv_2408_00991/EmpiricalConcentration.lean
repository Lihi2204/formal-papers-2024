module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ali D. Kara, "Learning
   with Linear Function Approximations in Mean-Field Control", arXiv:2408.00991,
   https://arxiv.org/abs/2408.00991. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00991.Defs
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalities
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Empirical Measure MDP Blocks and Concentration Bounds

Measure-valued finite-population MDP building blocks, empirical concentration constants `M_N`,
the `O(1 / √N)` variance bound, and Hoeffding's discrete convex comparison inequality for
non-identical independent variables from Sections 1.4 and 4.2 of Erhan Bayraktar and Ali D. Kara,
*Learning with Linear Function Approximations in Mean-Field Control*, `arXiv:2408.00991`
(JMLR 26 (2025), 1--38).

## Main declarations

- **Empirical MDP building blocks**: `isEmpiricalPMF`, `admissibleJointEmpirical`,
  `empiricalTransitionKernel`, `empiricalTransitionKernel_eq_map_prodPMF`,
  `empiricalTransitionKernel_independent`, `empiricalStageCost`,
  `empiricalStageCost_empiricalPMF`.
- **Empirical concentration**: `empDistError`, `empConcConst`, `empDistError_nonneg`,
  `empDistError_le_one`, `empDistError_le_empConcConst`, `empConcConst_nonneg`,
  `empConcConst_le_one`, `empConcConst_le_prod`, `empDistError_le_sqrt_div`,
  `empConcConst_le_sqrt_div`, `tendsto_empConcConst_zero`.
- **Hoeffding discrete convex comparison**: `poissonBinomExp`,
  `hoeffding_convex_sum_bernoulli_le`, `empDistError_prodPMF_le`,
  `empDistError_prodPMF_le_empConcConst`.
-/

public section

namespace Papers.arxiv_2408_00991

open Filter ProbabilityTheory Topology
open scoped BigOperators ENNReal

section EmpiricalMDPBlocks

/-- Predicate stating that `μ` is an `N`-agent empirical distribution (`μ ∈ P_N(X)`). -/
def isEmpiricalPMF {X : Type*} (N : ℕ) [NeZero N] (μ : PMF X) : Prop :=
  ∃ x : Fin N → X, empiricalPMF x = μ

/-- Unfolding formula for `isEmpiricalPMF`. -/
lemma isEmpiricalPMF_def {X : Type*} (N : ℕ) [NeZero N] (μ : PMF X) :
    isEmpiricalPMF N μ = ∃ x : Fin N → X, empiricalPMF x = μ := (rfl)

@[simp, grind =] lemma isEmpiricalPMF_iff {X : Type*} (N : ℕ) [NeZero N] (μ : PMF X) :
    isEmpiricalPMF N μ ↔ ∃ x : Fin N → X, empiricalPMF x = μ := Iff.rfl

/-- Admissible joint empirical action distributions `U(μ)` at empirical state `μ` for the
measure-valued finite-population MDP: `Θ ∈ P_N(X × U)` with `X`-marginal `μ`. -/
def admissibleJointEmpirical {X U : Type*} (N : ℕ) [NeZero N] (μ : PMF X) :
    Set (PMF (X × U)) := {Θ | isEmpiricalPMF N Θ ∧ Θ.map Prod.fst = μ}

@[simp, grind =] lemma mem_admissibleJointEmpirical_iff {X U : Type*} {N : ℕ} [NeZero N]
    {μ : PMF X} {Θ : PMF (X × U)} :
    Θ ∈ admissibleJointEmpirical N μ ↔ isEmpiricalPMF N Θ ∧ Θ.map Prod.fst = μ := Iff.rfl

private lemma prodPMF_comp_equiv_map_empiricalPMF {X : Type*} {N : ℕ} [NeZero N] [Fintype X]
    (P : Fin N → PMF X) (σ : Equiv.Perm (Fin N)) :
    (prodPMF (fun i ↦ P (σ i))).map empiricalPMF = (prodPMF P).map empiricalPMF := by
  classical
  have hperm : (prodPMF P).map (fun y : Fin N → X ↦ y ∘ σ) = prodPMF (fun i ↦ P (σ i)) := by
    ext z; rw [PMF.map_apply]
    have huniq (y : Fin N → X) : z = y ∘ σ ↔ y = z ∘ σ.symm :=
      ⟨fun h ↦ funext fun j ↦ by simpa using (congrFun h (σ.symm j)).symm,
       fun h ↦ funext fun i ↦ by simpa using (congrFun h (σ i)).symm⟩
    simp_rw [huniq]
    rw [tsum_eq_single (z ∘ σ.symm)]
    · simp only [↓reduceIte, prodPMF_apply]
      simpa [Function.comp_apply] using
        (Equiv.prod_comp σ fun j ↦ P j (z (σ.symm j))).symm
    · intro y hy; exact ite_eq_right_iff.mpr fun h ↦ absurd h hy
  rw [← hperm, PMF.map_comp]
  exact congrArg (PMF.map · (prodPMF P)) (funext fun y ↦ empiricalPMF_comp_equiv σ y)

/-- Finite-population empirical-measure transition kernel `η(· | μ, Θ)` induced by `T`. On
`admissibleJointEmpirical N μ`, it pushes forward `∏ i, T (xu i).1 (xu i).2 μ` along
`empiricalPMF`, independently of the chosen representative `xu`; otherwise it returns
`PMF.pure μ`. -/
noncomputable def empiricalTransitionKernel {X U : Type*} [Fintype X] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (μ : PMF X) (Θ : PMF (X × U)) : PMF (PMF X) :=
  @dite _ (Θ ∈ admissibleJointEmpirical N μ) (Classical.propDecidable _)
    (fun h ↦
      let hx := (isEmpiricalPMF_iff N Θ).mp (mem_admissibleJointEmpirical_iff.mp h).1
      (prodPMF (fun i ↦ T (hx.choose i).1 (hx.choose i).2 μ)).map empiricalPMF)
    (fun _ ↦ PMF.pure μ)

/-- Unfolding formula for `empiricalTransitionKernel`. -/
lemma empiricalTransitionKernel_def {X U : Type*} [Fintype X] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (μ : PMF X) (Θ : PMF (X × U)) :
    empiricalTransitionKernel N T μ Θ =
      @dite _ (Θ ∈ admissibleJointEmpirical N μ) (Classical.propDecidable _)
        (fun h ↦
          let hx := (isEmpiricalPMF_iff N Θ).mp (mem_admissibleJointEmpirical_iff.mp h).1
          (prodPMF (fun i ↦ T (hx.choose i).1 (hx.choose i).2 μ)).map empiricalPMF)
        (fun _ ↦ PMF.pure μ) := (rfl)

/-- Any representative `(x, u)` of `Θ` with `empiricalPMF x = μ` determines
`empiricalTransitionKernel N T μ Θ`, proving independence of agent ordering. -/
theorem empiricalTransitionKernel_eq_map_prodPMF {X U : Type*} [Fintype X] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (μ : PMF X) (x : Fin N → X) (u : Fin N → U)
    (hx : empiricalPMF x = μ) :
    empiricalTransitionKernel N T μ (empiricalPMF (fun i ↦ (x i, u i))) =
      (prodPMF (fun i ↦ T (x i) (u i) μ)).map empiricalPMF := by
  classical
  let xu : Fin N → X × U := fun i ↦ (x i, u i)
  have hadm : empiricalPMF xu ∈ admissibleJointEmpirical N μ :=
    ⟨⟨xu, rfl⟩, by rw [empiricalPMF_map]; exact hx⟩
  rw [empiricalTransitionKernel_def]; split_ifs with h
  · let hex := (isEmpiricalPMF_iff N (empiricalPMF xu)).mp
      (mem_admissibleJointEmpirical_iff.mp h).1
    obtain ⟨σ, hσ⟩ := (empiricalPMF_eq_iff_exists_perm hex.choose xu).mp hex.choose_spec
    have hP : (fun i ↦ T (xu i).1 (xu i).2 μ) =
        fun i ↦ T (hex.choose (σ i)).1 (hex.choose (σ i)).2 μ :=
      funext fun i ↦ congrArg (fun p : X × U ↦ T p.1 p.2 μ) (congrFun hσ i).symm
    rw [hP]
    exact (prodPMF_comp_equiv_map_empiricalPMF
      (fun i ↦ T (hex.choose i).1 (hex.choose i).2 μ) σ).symm
  · exact absurd hadm h

/-- Permutation invariance of the pushed-forward product transition law across any two orderings
with the same joint empirical distribution. -/
theorem empiricalTransitionKernel_independent {X U : Type*} [Fintype X] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (μ : PMF X) {x x' : Fin N → X} {u u' : Fin N → U}
    (h : empiricalPMF (fun i ↦ (x i, u i)) = empiricalPMF (fun i ↦ (x' i, u' i))) :
    (prodPMF (fun i ↦ T (x i) (u i) μ)).map empiricalPMF =
      (prodPMF (fun i ↦ T (x' i) (u' i) μ)).map empiricalPMF := by
  obtain ⟨σ, hσ⟩ := (empiricalPMF_eq_iff_exists_perm
    (fun i ↦ (x i, u i)) (fun i ↦ (x' i, u' i))).mp h
  have hP : (fun i ↦ T (x' i) (u' i) μ) = fun i ↦ T (x (σ i)) (u (σ i)) μ :=
    funext fun i ↦ congrArg (fun p : X × U ↦ T p.1 p.2 μ) (congrFun hσ i).symm
  rw [hP]
  exact (prodPMF_comp_equiv_map_empiricalPMF (fun i ↦ T (x i) (u i) μ) σ).symm

/-- Stage-wise cost `k(μ, Θ) = ∑ (x, u), Θ(x, u) * c(x, u, μ)` for the measure-valued
finite-population MDP. -/
noncomputable def empiricalStageCost {X U : Type*} [Fintype X] [Fintype U]
    (c : X → U → PMF X → ℝ) (μ : PMF X) (Θ : PMF (X × U)) : ℝ :=
  ∑ p : X × U, (Θ p).toReal * c p.1 p.2 μ

/-- Unfolding formula for `empiricalStageCost`. -/
lemma empiricalStageCost_def {X U : Type*} [Fintype X] [Fintype U]
    (c : X → U → PMF X → ℝ) (μ : PMF X) (Θ : PMF (X × U)) :
    empiricalStageCost c μ Θ = ∑ p : X × U, (Θ p).toReal * c p.1 p.2 μ := (rfl)

/-- Evaluating `empiricalStageCost` on an empirical joint distribution recovers the finite
average `(1 / N) ∑ i, c (x i) (u i) μ`. -/
theorem empiricalStageCost_empiricalPMF {X U : Type*} [Fintype X] [Fintype U]
    {N : ℕ} [NeZero N] (c : X → U → PMF X → ℝ) (μ : PMF X) (x : Fin N → X) (u : Fin N → U) :
    empiricalStageCost c μ (empiricalPMF (fun i ↦ (x i, u i))) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, c (x i) (u i) μ := by
  classical
  rw [empiricalStageCost_def]; simp_rw [toReal_empiricalPMF_apply, mul_assoc]
  rw [← Finset.mul_sum]
  have hp (p : X × U) : ((Finset.univ.filter fun i : Fin N ↦ (x i, u i) = p).card : ℝ) *
      c p.1 p.2 μ = ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (x i, u i) = p),
      c (x i) (u i) μ := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [← (Finset.mem_filter.mp hi).2]
  congr 1; simp_rw [hp]
  simpa using Finset.sum_fiberwise Finset.univ (fun i : Fin N ↦ (x i, u i))
    (fun i ↦ c (x i) (u i) μ)

end EmpiricalMDPBlocks

section EmpiricalConcentration

/-- Expected normalized TV error `E[‖μ^N - μ‖_{TV}]` of an `N`-sample i.i.d. empirical measure
`μ^N` drawn from `μ : PMF Y`. -/
noncomputable def empDistError {Y : Type*} [Fintype Y] (N : ℕ) [NeZero N] (μ : PMF Y) : ℝ :=
  ∑ y : Fin N → Y, (prodPMF (fun _ : Fin N ↦ μ) y).toReal * pmfTvDist (empiricalPMF y) μ

/-- Unfolding formula for `empDistError`. -/
lemma empDistError_def {Y : Type*} [Fintype Y] (N : ℕ) [NeZero N] (μ : PMF Y) :
    empDistError N μ = ∑ y : Fin N → Y,
      (prodPMF (fun _ : Fin N ↦ μ) y).toReal * pmfTvDist (empiricalPMF y) μ := (rfl)

/-- Uniform empirical concentration constant `M_N(Y) = sup_{μ ∈ P(Y)} E[‖μ^N - μ‖_{TV}]`. -/
noncomputable def empConcConst (Y : Type*) [Fintype Y] (N : ℕ) [NeZero N] : ℝ :=
  sSup {e | ∃ μ : PMF Y, e = empDistError N μ}

/-- Unfolding formula for `empConcConst`. -/
lemma empConcConst_def (Y : Type*) [Fintype Y] (N : ℕ) [NeZero N] :
    empConcConst Y N = sSup {e | ∃ μ : PMF Y, e = empDistError N μ} := (rfl)

private lemma empConcConst_empty_eq_zero (Y : Type*) [Fintype Y] (hne : ¬ Nonempty Y)
    (N : ℕ) [NeZero N] : empConcConst Y N = 0 := by
  have hemp : {e | ∃ μ : PMF Y, e = empDistError N μ} = ∅ := by
    ext e; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨μ, _⟩
    obtain ⟨y, _⟩ := PMF.support_nonempty μ
    exact hne ⟨y⟩
  rw [empConcConst_def, hemp, Real.sSup_empty]

private lemma sum_toReal_mul_pmfTvDist {α Z : Type*} [Fintype α] [Fintype Z]
    (P : PMF α) (f : α → PMF Z) (μ : PMF Z) :
    ∑ y : α, (P y).toReal * pmfTvDist (f y) μ =
      (1 / 2 : ℝ) * ∑ a : Z, ∑ y : α, (P y).toReal * |(f y a).toReal - (μ a).toReal| := by
  have hpt (y : α) : (P y).toReal * pmfTvDist (f y) μ =
      (1 / 2 : ℝ) * ∑ a : Z, (P y).toReal * |(f y a).toReal - (μ a).toReal| := by
    rw [pmfTvDist_def, mul_left_comm, Finset.mul_sum]
  simp_rw [hpt]; rw [← Finset.mul_sum]
  exact congrArg ((1 / 2 : ℝ) * ·) Finset.sum_comm

/-- Nonnegativity of `empDistError`. -/
lemma empDistError_nonneg {Y : Type*} [Fintype Y] (N : ℕ) [NeZero N] (μ : PMF Y) :
    0 ≤ empDistError N μ :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (pmfTvDist_nonneg _ _)

/-- Universal upper bound `empDistError N μ ≤ 1`. -/
lemma empDistError_le_one {Y : Type*} [Fintype Y] (N : ℕ) [NeZero N] (μ : PMF Y) :
    empDistError N μ ≤ 1 := by
  rw [empDistError_def]
  calc ∑ y : Fin N → Y,
        (prodPMF (fun _ : Fin N ↦ μ) y).toReal * pmfTvDist (empiricalPMF y) μ
      ≤ ∑ y : Fin N → Y, (prodPMF (fun _ : Fin N ↦ μ) y).toReal * 1 :=
        Finset.sum_le_sum fun _ _ ↦
          mul_le_mul_of_nonneg_left (pmfTvDist_le_one _ _) ENNReal.toReal_nonneg
    _ = 1 := by simp_rw [mul_one, PMF.sum_toReal_eq_one]

private lemma empConcConst_bddAbove (Y : Type*) [Fintype Y] (N : ℕ) [NeZero N] :
    BddAbove {e | ∃ μ : PMF Y, e = empDistError N μ} :=
  ⟨1, by rintro _ ⟨μ, rfl⟩; exact empDistError_le_one N μ⟩

/-- Any distribution's empirical error is bounded by `empConcConst`. -/
lemma empDistError_le_empConcConst {Y : Type*} [Fintype Y] (N : ℕ) [NeZero N] (μ : PMF Y) :
    empDistError N μ ≤ empConcConst Y N :=
  le_csSup (empConcConst_bddAbove Y N) ⟨μ, rfl⟩

/-- Nonnegativity of `empConcConst`. -/
@[simp] lemma empConcConst_nonneg (Y : Type*) [Fintype Y] (N : ℕ) [NeZero N] :
    0 ≤ empConcConst Y N := by
  by_cases hne : Nonempty Y
  · exact (empDistError_nonneg N (PMF.pure (Classical.arbitrary Y))).trans
      (empDistError_le_empConcConst N _)
  · rw [empConcConst_empty_eq_zero Y hne N]

/-- Universal upper bound `empConcConst Y N ≤ 1`. -/
@[simp] lemma empConcConst_le_one (Y : Type*) [Fintype Y] (N : ℕ) [NeZero N] :
    empConcConst Y N ≤ 1 := by
  by_cases hne : Nonempty Y
  · exact csSup_le ⟨empDistError N (PMF.pure (Classical.arbitrary Y)), _, rfl⟩
      (by rintro _ ⟨μ, rfl⟩; exact empDistError_le_one N μ)
  · rw [empConcConst_empty_eq_zero Y hne N]; norm_num

/-- Monotonicity `M_N(X) ≤ M_N(X × U)`: empirical concentration on `X` is at most empirical
concentration on `X × U` whenever `U` is nonempty. -/
theorem empConcConst_le_prod {X U : Type*} [Fintype X] [Fintype U] [Nonempty U]
    (N : ℕ) [NeZero N] : empConcConst X N ≤ empConcConst (X × U) N := by
  classical
  by_cases hneX : Nonempty X
  · refine csSup_le ⟨empDistError N (PMF.pure (Classical.arbitrary X)), _, rfl⟩ ?_
    rintro _ ⟨μ, rfl⟩
    let u₀ : U := Classical.arbitrary U
    let f : X → X × U := fun x ↦ (x, u₀)
    let ν : PMF (X × U) := μ.map f
    have hmap_eq (ρ : PMF X) (x : X) : (ρ.map f) (x, u₀) = ρ x := by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single x (fun _ _ h ↦ by simp [f, h.symm])
        (fun hm ↦ absurd (Finset.mem_univ x) hm)]
      simp [f]
    have hmap_ne (ρ : PMF X) (x : X) {u : U} (hu : u ≠ u₀) : (ρ.map f) (x, u) = 0 := by
      rw [PMF.map_apply, tsum_fintype]
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [f, hu]
    have htv (y : Fin N → X) :
        pmfTvDist (empiricalPMF (f ∘ y)) ν = pmfTvDist (empiricalPMF y) μ := by
      rw [pmfTvDist_def, pmfTvDist_def]; congr 1; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦
        Finset.sum_eq_single u₀ (fun u _ hu ↦ by
          rw [← empiricalPMF_map, hmap_ne _ x hu, hmap_ne μ x hu]; simp)
          (fun hm ↦ absurd (Finset.mem_univ u₀) hm) |>.trans ?_
      rw [← empiricalPMF_map, hmap_eq (empiricalPMF y) x, hmap_eq μ x]
    have hprod_eq (y : Fin N → X) :
        (prodPMF (fun _ : Fin N ↦ ν) (f ∘ y)).toReal =
          (prodPMF (fun _ : Fin N ↦ μ) y).toReal := by
      simp_rw [toReal_prodPMF_apply]
      exact Finset.prod_congr rfl fun i _ ↦ by
        dsimp only [ν, Function.comp_apply, f]; rw [hmap_eq]
    have herr : empDistError N μ = empDistError N ν := by
      rw [empDistError_def, empDistError_def]
      let S : Finset (Fin N → X × U) := Finset.univ.image (fun y : Fin N → X ↦ f ∘ y)
      have hzero : ∀ z : Fin N → X × U, z ∉ S →
          (prodPMF (fun _ : Fin N ↦ ν) z).toReal * pmfTvDist (empiricalPMF z) ν = 0 := by
        intro z hz
        have hex : ∃ i : Fin N, (z i).2 ≠ u₀ := by
          by_contra hall; push Not at hall
          exact hz (Finset.mem_image.mpr ⟨fun i ↦ (z i).1, Finset.mem_univ _,
            funext fun i ↦ Prod.ext rfl (hall i).symm⟩)
        obtain ⟨i, hi⟩ := hex
        have hν0 : ν (z i) = 0 := hmap_ne μ (z i).1 hi
        have hp0 : (prodPMF (fun _ : Fin N ↦ ν) z).toReal = 0 := by
          rw [toReal_prodPMF_apply]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hν0])
        rw [hp0, zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun z _ hz ↦ hzero z hz),
        Finset.sum_image (fun _ _ _ _ h ↦ funext fun i ↦ congrArg Prod.fst (congrFun h i))]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [hprod_eq y, htv y]
    exact herr ▸ empDistError_le_empConcConst N ν
  · rw [empConcConst_empty_eq_zero X hneX N]; exact empConcConst_nonneg (X × U) N

private lemma sum_prodPMF_mul_prod {Y : Type*} [Fintype Y] {N : ℕ}
    (μ : PMF Y) (h : Fin N → Y → ℝ) :
    ∑ y : Fin N → Y, (prodPMF (fun _ : Fin N ↦ μ) y).toReal * (∏ i : Fin N, h i (y i)) =
      ∏ i : Fin N, ∑ x : Y, (μ x).toReal * h i x := by
  simp_rw [toReal_prodPMF_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x ↦ (μ x).toReal * h i x)).symm

private lemma emp_coord_variance {Y : Type*} [Fintype Y] (N : ℕ) [NeZero N] (μ : PMF Y) (a : Y) :
    ∑ y : Fin N → Y, (prodPMF (fun _ : Fin N ↦ μ) y).toReal *
        ((empiricalPMF y a).toReal - (μ a).toReal) ^ 2 =
      (μ a).toReal * (1 - (μ a).toReal) / (N : ℝ) := by
  classical
  let p : ℝ := (μ a).toReal
  let ind : Y → ℝ := fun x ↦ if x = a then 1 else 0
  have hind_sum (c : ℝ) : ∑ x : Y, (μ x).toReal * (ind x * c) = p * c := by
    rw [Finset.sum_eq_single a (fun x _ hx ↦ by simp [ind, hx])
      (fun hm ↦ absurd (Finset.mem_univ a) hm)]
    simp [ind, p]
  have hmean : ∑ x : Y, (μ x).toReal * (ind x - p) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    simpa [mul_one] using sub_eq_zero.mpr (hind_sum 1)
  have hvar : ∑ x : Y, (μ x).toReal * (ind x - p) ^ 2 = p * (1 - p) := by
    have hsq (x : Y) : (ind x - p) ^ 2 = ind x * (1 - 2 * p) + p ^ 2 := by
      by_cases hx : x = a <;> simp [ind, hx]; ring
    simp_rw [hsq, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one,
      one_mul, hind_sum]
    ring
  have hdiff (y : Fin N → Y) :
      ((empiricalPMF y a).toReal - p) ^ 2 =
        ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, (ind (y i) - p) * (ind (y j) - p) := by
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have h_emp : (empiricalPMF y a).toReal - p =
        (N : ℝ)⁻¹ * ∑ i : Fin N, (ind (y i) - p) := by
      rw [toReal_empiricalPMF_apply]
      have hcard : ((Finset.univ.filter fun i : Fin N ↦ y i = a).card : ℝ) =
          ∑ i : Fin N, ind (y i) := by rw [Finset.card_filter, Nat.cast_sum]; simp [ind]
      rw [hcard, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_sub]
      field_simp [hN]
    rw [h_emp, mul_pow, inv_pow]; congr 1; rw [sq, Finset.sum_mul_sum]
  change ∑ y : Fin N → Y, (prodPMF (fun _ : Fin N ↦ μ) y).toReal *
      ((empiricalPMF y a).toReal - p) ^ 2 = p * (1 - p) / (N : ℝ)
  simp_rw [hdiff, mul_left_comm _ ((N : ℝ) ^ 2)⁻¹]; rw [← Finset.mul_sum]
  have hinner : ∑ y : Fin N → Y, (prodPMF (fun _ : Fin N ↦ μ) y).toReal *
      ∑ i : Fin N, ∑ j : Fin N, (ind (y i) - p) * (ind (y j) - p) =
      ∑ i : Fin N, ∑ j : Fin N, ∑ y : Fin N → Y,
        (prodPMF (fun _ : Fin N ↦ μ) y).toReal * ((ind (y i) - p) * (ind (y j) - p)) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hinner]
  have hterm (i j : Fin N) :
      ∑ y : Fin N → Y,
        (prodPMF (fun _ : Fin N ↦ μ) y).toReal * ((ind (y i) - p) * (ind (y j) - p)) =
        if i = j then p * (1 - p) else 0 := by
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, ← sq]
      let h : Fin N → Y → ℝ := fun k x ↦ if k = i then (ind x - p) ^ 2 else 1
      have hprod (y : Fin N → Y) : (ind (y i) - p) ^ 2 = ∏ k : Fin N, h k (y k) := by
        rw [Finset.prod_eq_single i (fun k _ hk ↦ by simp [h, hk])
          (fun hm ↦ absurd (Finset.mem_univ i) hm)]
        simp [h]
      simp_rw [hprod, sum_prodPMF_mul_prod]
      rw [Finset.prod_eq_single i (fun k _ hk ↦ by simp [h, hk, PMF.sum_toReal_eq_one])
        (fun hm ↦ absurd (Finset.mem_univ i) hm)]
      simpa [h] using hvar
    · simp only [hij, ↓reduceIte]
      let h : Fin N → Y → ℝ := fun k x ↦ if k = i ∨ k = j then ind x - p else 1
      have hprod (y : Fin N → Y) :
          (ind (y i) - p) * (ind (y j) - p) = ∏ k : Fin N, h k (y k) := by
        have h1 :=
          (Finset.mul_prod_erase Finset.univ (fun k ↦ h k (y k)) (Finset.mem_univ i)).symm
        have hjmem : j ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
        have h2 := (Finset.mul_prod_erase _ (fun k ↦ h k (y k)) hjmem).symm
        have h3 : ∏ k ∈ (Finset.univ.erase i).erase j, h k (y k) = 1 :=
          Finset.prod_eq_one fun k hk ↦ by
            have hk1 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            have hk2 : k ≠ j := (Finset.mem_erase.mp hk).1
            simp [h, hk1, hk2]
        rw [h1, h2, h3, mul_one]; simp [h]
      simp_rw [hprod, sum_prodPMF_mul_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [h] using hmean)
  simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  field_simp [hN]

/-- Empirical total-variation convergence rate: for a finite space `Y` and `N ≥ 1`,
`empDistError N μ ≤ √|Y| / (2 * √N)`. -/
theorem empDistError_le_sqrt_div {Y : Type*} [Fintype Y] (N : ℕ) [NeZero N] (μ : PMF Y) :
    empDistError N μ ≤ Real.sqrt (Fintype.card Y) / (2 * Real.sqrt N) := by
  let P : PMF (Fin N → Y) := prodPMF (fun _ : Fin N ↦ μ)
  have hcoord (a : Y) :
      ∑ y : Fin N → Y, (P y).toReal * |(empiricalPMF y a).toReal - (μ a).toReal| ≤
        Real.sqrt ((μ a).toReal * (1 - (μ a).toReal) / N) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N → Y))
      (fun y ↦ Real.sqrt (P y).toReal)
      (fun y ↦ Real.sqrt (P y).toReal * |(empiricalPMF y a).toReal - (μ a).toReal|)
    have hL : (∑ y : Fin N → Y, Real.sqrt (P y).toReal *
        (Real.sqrt (P y).toReal * |(empiricalPMF y a).toReal - (μ a).toReal|)) =
        ∑ y : Fin N → Y, (P y).toReal * |(empiricalPMF y a).toReal - (μ a).toReal| :=
      Finset.sum_congr rfl fun y _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
    have hR1 : (∑ y : Fin N → Y, Real.sqrt (P y).toReal ^ 2) = 1 := by
      simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg, PMF.sum_toReal_eq_one]
    have hR2 : (∑ y : Fin N → Y, (Real.sqrt (P y).toReal *
        |(empiricalPMF y a).toReal - (μ a).toReal|) ^ 2) =
        (μ a).toReal * (1 - (μ a).toReal) / N := by
      simp_rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, sq_abs]
      exact emp_coord_variance N μ a
    rw [hL, hR1, hR2, one_mul] at hcs; exact Real.le_sqrt_of_sq_le hcs
  have hsum_var : ∑ a : Y, (μ a).toReal * (1 - (μ a).toReal) ≤ 1 := by
    have h1 : ∑ a : Y, (μ a).toReal * (1 - (μ a).toReal) ≤ ∑ a : Y, (μ a).toReal * 1 :=
      Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left (by linarith [ENNReal.toReal_nonneg (a := μ a)])
          ENNReal.toReal_nonneg
    simpa [mul_one, PMF.sum_toReal_eq_one] using h1
  have hcsY : ∑ a : Y, Real.sqrt ((μ a).toReal * (1 - (μ a).toReal)) ≤
      Real.sqrt (Fintype.card Y) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Y)
      (fun _ ↦ (1 : ℝ)) (fun a ↦ Real.sqrt ((μ a).toReal * (1 - (μ a).toReal)))
    have hprod_nonneg (a : Y) : 0 ≤ (μ a).toReal * (1 - (μ a).toReal) :=
      mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr
        ((Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
          (Finset.mem_univ a)).trans_eq μ.sum_toReal_eq_one))
    simp_rw [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Real.sq_sqrt (hprod_nonneg _)] at hcs
    exact Real.le_sqrt_of_sq_le (hcs.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hsum_var))
  calc empDistError N μ
      = (1 / 2 : ℝ) * ∑ a : Y, ∑ y : Fin N → Y,
          (P y).toReal * |(empiricalPMF y a).toReal - (μ a).toReal| := by
        rw [empDistError_def]; exact sum_toReal_mul_pmfTvDist P empiricalPMF μ
    _ ≤ (1 / 2 : ℝ) * ∑ a : Y, Real.sqrt ((μ a).toReal * (1 - (μ a).toReal) / N) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ hcoord a) (by norm_num)
    _ = (1 / (2 * Real.sqrt N)) * ∑ a : Y, Real.sqrt ((μ a).toReal * (1 - (μ a).toReal)) := by
        simp_rw [div_eq_mul_inv, Real.sqrt_mul' _ (inv_nonneg.mpr (Nat.cast_nonneg N)),
          Real.sqrt_inv, ← Finset.sum_mul]
        ring
    _ ≤ (1 / (2 * Real.sqrt N)) * Real.sqrt (Fintype.card Y) :=
        mul_le_mul_of_nonneg_left hcsY (by positivity)
    _ = Real.sqrt (Fintype.card Y) / (2 * Real.sqrt N) := by ring

/-- Explicit `O(1 / √N)` bound for `empConcConst`: `M_N(Y) ≤ √|Y| / (2 * √N)`. -/
theorem empConcConst_le_sqrt_div (Y : Type*) [Fintype Y] (N : ℕ) [NeZero N] :
    empConcConst Y N ≤ Real.sqrt (Fintype.card Y) / (2 * Real.sqrt N) := by
  by_cases hne : Nonempty Y
  · exact csSup_le ⟨empDistError N (PMF.pure (Classical.arbitrary Y)), _, rfl⟩
      (by rintro _ ⟨μ, rfl⟩; exact empDistError_le_sqrt_div N μ)
  · rw [empConcConst_empty_eq_zero Y hne N]; positivity

/-- As `N → ∞`, the empirical concentration constant `empConcConst Y (N + 1)` converges to `0`. -/
theorem tendsto_empConcConst_zero (Y : Type*) [Fintype Y] :
    Tendsto (fun N : ℕ ↦ empConcConst Y (N + 1)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun N : ℕ ↦ Real.sqrt (Fintype.card Y) / (2 * Real.sqrt (N + 1 : ℕ)))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num)
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))))
  exact squeeze_zero (fun N ↦ empConcConst_nonneg Y (N + 1))
    (fun N ↦ empConcConst_le_sqrt_div Y (N + 1)) hlim

end EmpiricalConcentration

section HoeffdingConcentration

/-- Expected value `E[g(∑_{i=1}^N B_i)]` for independent `B_i ~ Bernoulli(p i)`. -/
noncomputable def poissonBinomExp (N : ℕ) (p : Fin N → ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ b : Fin N → Bool,
    (∏ i : Fin N, if b i then p i else 1 - p i) *
      g (Finset.univ.filter fun i ↦ b i = true).card

/-- Unfolding formula for `poissonBinomExp`. -/
lemma poissonBinomExp_def (N : ℕ) (p : Fin N → ℝ) (g : ℕ → ℝ) :
    poissonBinomExp N p g =
      ∑ b : Fin N → Bool,
        (∏ i : Fin N, if b i then p i else 1 - p i) *
          g (Finset.univ.filter fun i ↦ b i = true).card := (rfl)

private lemma poissonBinomExp_pair_step {N : ℕ} (p p' : Fin N → ℝ) (g : ℕ → ℝ)
    (hg : ∀ s : ℕ, 2 * g (s + 1) ≤ g s + g (s + 2)) {i j : Fin N} (hij : i ≠ j)
    (hother : ∀ m : Fin N, m ≠ i → m ≠ j → p' m = p m)
    (hsum : p' i + p' j = p i + p j) (hprod : p i * p j ≤ p' i * p' j)
    (hp : ∀ m, 0 ≤ p m ∧ p m ≤ 1) :
    poissonBinomExp N p g ≤ poissonBinomExp N p' g := by
  classical
  let R := {m : Fin N // m ≠ i ∧ m ≠ j}
  let e : (Fin N → Bool) ≃ Bool × Bool × (R → Bool) :=
    { toFun := fun b ↦ (b i, b j, fun m ↦ b m.1)
      invFun := fun ⟨bi, bj, br⟩ m ↦
        if hmi : m = i then bi else if hmj : m = j then bj else br ⟨m, hmi, hmj⟩
      left_inv := fun b ↦ funext fun m ↦ by
        by_cases hmi : m = i
        · subst hmi; simp
        · by_cases hmj : m = j
          · subst hmj; simp [hmi]
          · simp [hmi, hmj]
      right_inv := fun ⟨bi, bj, br⟩ ↦ by
        ext1
        · simp
        · ext1
          · simp [hij.symm]
          · funext ⟨m, hmi, hmj⟩; simp [hmi, hmj] }
  let term (r : Fin N → ℝ) (bi bj : Bool) (br : R → Bool) : ℝ :=
    (∏ m : Fin N, if (e.symm (bi, bj, br)) m then r m else 1 - r m) *
      g (Finset.univ.filter fun m : Fin N ↦ (e.symm (bi, bj, br)) m = true).card
  have hrewrite (r : Fin N → ℝ) :
      poissonBinomExp N r g =
        ∑ br : R → Bool, ∑ bi : Bool, ∑ bj : Bool, term r bi bj br := by
    rw [poissonBinomExp_def, ← e.symm.sum_comp, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm), Finset.sum_comm]
  have hterm_eq (r : Fin N → ℝ) (bi bj : Bool) (br : R → Bool) :
      term r bi bj br =
        (∏ m : R, if br m then r m.1 else 1 - r m.1) *
          ((if bi then r i else 1 - r i) * (if bj then r j else 1 - r j)) *
            g ((if bi then 1 else 0) + (if bj then 1 else 0) +
              (Finset.univ.filter fun m : R ↦ br m = true).card) := by
    dsimp only [term]
    let toR (m : Fin N) (hm : m ∈ (Finset.univ.erase i).erase j) : R :=
      ⟨m, (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1, (Finset.mem_erase.mp hm).1⟩
    have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    have hprod_split :
        (∏ m : Fin N, if (e.symm (bi, bj, br)) m then r m else 1 - r m) =
          (∏ m : R, if br m then r m.1 else 1 - r m.1) *
            ((if bi then r i else 1 - r i) * (if bj then r j else 1 - r j)) := by
      have h1 := (Finset.mul_prod_erase Finset.univ
        (fun m ↦ if (e.symm (bi, bj, br)) m then r m else 1 - r m) (Finset.mem_univ i)).symm
      have h2 := (Finset.mul_prod_erase _
        (fun m ↦ if (e.symm (bi, bj, br)) m then r m else 1 - r m) hjmem).symm
      have hrest : (∏ m ∈ (Finset.univ.erase i).erase j,
          if (e.symm (bi, bj, br)) m then r m else 1 - r m) =
          ∏ m : R, if br m then r m.1 else 1 - r m.1 := by
        symm
        refine Finset.prod_bij (fun m _ ↦ m.1) (fun m _ ↦ Finset.mem_erase.mpr
            ⟨m.2.2, Finset.mem_erase.mpr ⟨m.2.1, Finset.mem_univ _⟩⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h) (fun m hm ↦ ⟨toR m hm, Finset.mem_univ _, rfl⟩)
          fun m _ ↦ by simp [e, m.2.1, m.2.2]
      have hi_val : (e.symm (bi, bj, br)) i = bi := by simp [e]
      have hj_val : (e.symm (bi, bj, br)) j = bj := by simp [e, hij.symm]
      rw [h1, h2, hrest, hi_val, hj_val]; ring
    have hcard_split :
        (Finset.univ.filter fun m : Fin N ↦ (e.symm (bi, bj, br)) m = true).card =
          (if bi then 1 else 0) + (if bj then 1 else 0) +
            (Finset.univ.filter fun m : R ↦ br m = true).card := by
      let f : Fin N → ℕ := fun m ↦ if (e.symm (bi, bj, br)) m = true then 1 else 0
      rw [Finset.card_filter]; change ∑ m : Fin N, f m = _
      have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
      have h2 := Finset.add_sum_erase (Finset.univ.erase i) f hjmem
      have hi_val : f i = if bi then 1 else 0 := by simp [f, e]
      have hj_val : f j = if bj then 1 else 0 := by simp [f, e, hij.symm]
      have hrest : ∑ m ∈ (Finset.univ.erase i).erase j, f m =
          (Finset.univ.filter fun m : R ↦ br m = true).card := by
        rw [Finset.card_filter]
        refine Finset.sum_bij toR (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun m _ ↦ ⟨m.1, Finset.mem_erase.mpr
            ⟨m.2.2, Finset.mem_erase.mpr ⟨m.2.1, Finset.mem_univ _⟩⟩, rfl⟩)
          fun m hm ↦ ?_
        have hmi : m ≠ i := (toR m hm).2.1
        have hmj : m ≠ j := (toR m hm).2.2
        simp [f, e, toR, hmi, hmj]
      omega
    rw [hprod_split, hcard_split]
  rw [hrewrite p, hrewrite p']
  refine Finset.sum_le_sum fun br _ ↦ ?_
  let s : ℕ := (Finset.univ.filter fun m : R ↦ br m = true).card
  let W : ℝ := ∏ m : R, if br m then p m.1 else 1 - p m.1
  have hW_eq : (∏ m : R, if br m then p' m.1 else 1 - p' m.1) = W :=
    Finset.prod_congr rfl fun m _ ↦ by rw [hother m.1 m.2.1 m.2.2]
  have hW_nn : 0 ≤ W := Finset.prod_nonneg fun m _ ↦ by
    split_ifs <;> linarith [(hp m.1).1, (hp m.1).2]
  have h4 (r : Fin N → ℝ) (hWr : (∏ m : R, if br m then r m.1 else 1 - r m.1) = W) :
      (∑ bi : Bool, ∑ bj : Bool, term r bi bj br) =
        W * ((1 - (r i + r j)) * g s + (r i + r j) * g (s + 1) +
          (r i * r j) * (g s - 2 * g (s + 1) + g (s + 2))) := by
    simp only [Fintype.sum_bool, hterm_eq, hWr, Bool.false_eq_true, ↓reduceIte, zero_add,
      add_zero, show (1 : ℕ) + 1 = 2 by rfl]
    change W * (r i * r j) * g (2 + s) + W * (r i * (1 - r j)) * g (1 + s) +
        (W * ((1 - r i) * r j) * g (1 + s) + W * ((1 - r i) * (1 - r j)) * g s) = _
    rw [Nat.add_comm 1 s, Nat.add_comm 2 s]; ring
  rw [h4 p rfl, h4 p' hW_eq, hsum]
  have hcvx : 0 ≤ g s - 2 * g (s + 1) + g (s + 2) := by linarith [hg s]
  exact mul_le_mul_of_nonneg_left (by nlinarith [hprod, hcvx]) hW_nn

/-- Hoeffding's discrete convex comparison inequality: for independent `Bernoulli(p i)`
trials with mean `pBar = (1 / N) ∑ i, p i` and discrete-convex `g : ℕ → ℝ`,
`E[g(∑ B_i)] ≤ E[g(Bin(N, pBar))]`. -/
theorem hoeffding_convex_sum_bernoulli_le (N : ℕ) (p : Fin N → ℝ) (g : ℕ → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hg : ∀ s : ℕ, 2 * g (s + 1) ≤ g s + g (s + 2)) :
    let pBar : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, p i
    poissonBinomExp N p g ≤ poissonBinomExp N (fun _ ↦ pBar) g := by
  classical
  intro pBar
  have hstrong : ∀ k : ℕ, ∀ q : Fin N → ℝ,
      (∀ i, 0 ≤ q i ∧ q i ≤ 1) → ((N : ℝ)⁻¹ * ∑ i : Fin N, q i = pBar) →
      (Finset.univ.filter fun i : Fin N ↦ q i ≠ pBar).card ≤ k →
      poissonBinomExp N q g ≤ poissonBinomExp N (fun _ ↦ pBar) g := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro q hq hqBar hcard
      by_cases hall : ∀ i : Fin N, q i = pBar
      · rw [show q = fun _ ↦ pBar from funext hall]
      · push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        have hNpos : (0 : ℝ) < N :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i₀)
        have hsum_diff : ∑ i : Fin N, (q i - pBar) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            show ∑ i : Fin N, q i = (N : ℝ) * pBar by
              rw [← hqBar, ← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul], sub_self]
        have hex_pair : ∃ i j : Fin N, q i < pBar ∧ pBar < q j := by
          rcases lt_or_gt_of_ne hi₀ with hlt | hgt
          · have hpos : ∃ j : Fin N, pBar < q j := by
              by_contra hno; push Not at hno
              have hgt0 : 0 < ∑ m : Fin N, (pBar - q m) := Finset.sum_pos'
                (fun m _ ↦ sub_nonneg.mpr (hno m)) ⟨i₀, Finset.mem_univ i₀, sub_pos.mpr hlt⟩
              have hzero : ∑ m : Fin N, (pBar - q m) = 0 := by
                simp_rw [← neg_sub (q _), Finset.sum_neg_distrib, hsum_diff, neg_zero]
              linarith
            exact ⟨i₀, hpos.choose, hlt, hpos.choose_spec⟩
          · have hneg : ∃ i : Fin N, q i < pBar := by
              by_contra hno; push Not at hno
              have hge : 0 < ∑ m : Fin N, (q m - pBar) := Finset.sum_pos'
                (fun m _ ↦ sub_nonneg.mpr (hno m)) ⟨i₀, Finset.mem_univ i₀, sub_pos.mpr hgt⟩
              linarith
            exact ⟨hneg.choose, i₀, hneg.choose_spec, hgt⟩
        obtain ⟨i, j, hi_lt, hj_gt⟩ := hex_pair
        have hij : i ≠ j := fun h ↦ by subst h; linarith
        let δ : ℝ := min (pBar - q i) (q j - pBar)
        have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hi_lt) (sub_pos.mpr hj_gt)
        have hδ_le1 : δ ≤ pBar - q i := min_le_left _ _
        have hδ_le2 : δ ≤ q j - pBar := min_le_right _ _
        let q' : Fin N → ℝ := fun m ↦ if m = i then q i + δ else if m = j then q j - δ else q m
        have hqi' : q' i = q i + δ := by simp [q']
        have hqj' : q' j = q j - δ := by simp [q', hij.symm]
        have hq' : ∀ m, 0 ≤ q' m ∧ q' m ≤ 1 := fun m ↦ by
          dsimp only [q']; split_ifs <;> exact ⟨by linarith [(hq i).1, (hq j).1, (hq m).1],
            by linarith [(hq i).2, (hq j).2, (hq m).2]⟩
        have hq'Bar : (N : ℝ)⁻¹ * ∑ m : Fin N, q' m = pBar := by
          rw [← hqBar]; congr 1
          have hadd (r : Fin N → ℝ) :
              ∑ m : Fin N, r m = r i + r j + ∑ m ∈ (Finset.univ.erase i).erase j, r m := by
            have h1 := Finset.add_sum_erase Finset.univ r (Finset.mem_univ i)
            have h2 := Finset.add_sum_erase (Finset.univ.erase i) r
              (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
            linarith
          have hrest : ∑ m ∈ (Finset.univ.erase i).erase j, q' m =
              ∑ m ∈ (Finset.univ.erase i).erase j, q m := Finset.sum_congr rfl fun m hm ↦ by
            simp [q', (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1,
              (Finset.mem_erase.mp hm).1]
          rw [hadd q, hadd q', hqi', hqj', hrest]; ring
        have hstep : poissonBinomExp N q g ≤ poissonBinomExp N q' g := by
          refine poissonBinomExp_pair_step q q' g hg hij (fun m hmi hmj ↦ by simp [q', hmi, hmj])
            (by simp [q', hij.symm]) ?_ hq
          rw [hqi', hqj']
          have hdiff : (q i + δ) * (q j - δ) - q i * q j = δ * (q j - q i - δ) := by ring
          nlinarith [mul_nonneg hδ_pos.le (by linarith : 0 ≤ q j - q i - δ)]
        have hsub : (Finset.univ.filter fun m : Fin N ↦ q' m ≠ pBar) ⊂
            (Finset.univ.filter fun m : Fin N ↦ q m ≠ pBar) := by
          rw [Finset.ssubset_iff_of_subset]
          · rcases min_cases (pBar - q i) (q j - pBar) with ⟨hδ, _⟩ | ⟨hδ, _⟩
            · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_lt.ne⟩, ?_⟩
              simp [q', show q i + δ = pBar by dsimp only [δ]; rw [hδ]; ring]
            · refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_gt.ne'⟩, ?_⟩
              simp [q', hij.symm, show q j - δ = pBar by dsimp only [δ]; rw [hδ]; ring]
          · intro m hm; rw [Finset.mem_filter] at hm ⊢
            refine ⟨Finset.mem_univ m, fun hqm ↦ hm.2 ?_⟩
            by_cases hmi : m = i
            · subst hmi; exact absurd hqm hi_lt.ne
            · by_cases hmj : m = j
              · subst hmj; exact absurd hqm hj_gt.ne'
              · simp [q', hmi, hmj, hqm]
        exact hstep.trans
          (ih _ (lt_of_lt_of_le (Finset.card_lt_card hsub) hcard) q' hq' hq'Bar le_rfl)
  exact hstrong _ p hp rfl le_rfl

/-- Expectation of `‖empiricalPMF y - PBar‖_{TV}` for independent non-identical draws `y_i ~ P i`
with mixture average `PBar = (1/N) ∑ i, P i` is bounded by the i.i.d. error `empDistError N PBar`.
-/
theorem empDistError_prodPMF_le {X : Type*} [Fintype X] (N : ℕ) [NeZero N] (P : Fin N → PMF X) :
    ∑ y : Fin N → X,
        (prodPMF P y).toReal * pmfTvDist (empiricalPMF y) ((uniformFinPMF N).bind P) ≤
      empDistError N ((uniformFinPMF N).bind P) := by
  classical
  let PBar : PMF X := (uniformFinPMF N).bind P
  have hPBar (a : X) : (PBar a).toReal = (N : ℝ)⁻¹ * ∑ i : Fin N, (P i a).toReal := by
    dsimp only [PBar]
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun i _ ↦ ENNReal.mul_ne_top ((uniformFinPMF N).apply_ne_top i)
        ((P i).apply_ne_top a))]
    simp_rw [uniformFinPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [← Finset.mul_sum]
  have hbridge (Q : Fin N → PMF X) (a : X) :
      ∑ y : Fin N → X, (prodPMF Q y).toReal * |(empiricalPMF y a).toReal - (PBar a).toReal| =
        poissonBinomExp N (fun i ↦ (Q i a).toReal)
          (fun k ↦ |(N : ℝ)⁻¹ * (k : ℝ) - (PBar a).toReal|) := by
    let g : ℕ → ℝ := fun k ↦ |(N : ℝ)⁻¹ * (k : ℝ) - (PBar a).toReal|
    let ind : (Fin N → X) → (Fin N → Bool) := fun y i ↦ decide (y i = a)
    have heq (y : Fin N → X) :
        |(empiricalPMF y a).toReal - (PBar a).toReal| =
          g (Finset.univ.filter fun i : Fin N ↦ ind y i = true).card := by
      rw [toReal_empiricalPMF_apply]; simp [g, ind]
    simp_rw [heq]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin N → X))) (t := (Finset.univ : Finset (Fin N → Bool)))
      (g := ind) (fun _ _ ↦ Finset.mem_univ _)
      (f := fun y ↦ (prodPMF Q y).toReal * g (Finset.univ.filter fun i ↦ ind y i = true).card)
    rw [← hfib, poissonBinomExp_def]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have h_const : ∀ y ∈ Finset.univ.filter (fun y ↦ ind y = b),
        (prodPMF Q y).toReal * g (Finset.univ.filter fun i ↦ ind y i = true).card =
          (prodPMF Q y).toReal * g (Finset.univ.filter fun i ↦ b i = true).card := fun y hy ↦ by
      rw [(Finset.mem_filter.mp hy).2]
    rw [Finset.sum_congr rfl h_const, ← Finset.sum_mul]; congr 1
    have hind_prod (y : Fin N → X) :
        (if ind y = b then (prodPMF Q y).toReal else 0) =
          ∏ i : Fin N, if decide (y i = a) = b i then (Q i (y i)).toReal else 0 := by
      by_cases hyb : ind y = b
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hyb h), toReal_prodPMF_apply]
        exact Finset.prod_congr rfl fun i _ ↦
          (ite_eq_left_iff.mpr (fun h ↦ absurd (congrFun hyb i) h)).symm
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hyb)]
        have hex : ∃ i : Fin N, decide (y i = a) ≠ b i := by
          by_contra hall; push Not at hall; exact hyb (funext hall)
        obtain ⟨i, hi⟩ := hex
        exact (Finset.prod_eq_zero (Finset.mem_univ i)
          (ite_eq_right_iff.mpr (fun h ↦ absurd h hi))).symm
    rw [Finset.sum_filter]; simp_rw [hind_prod]
    rw [← Fintype.prod_sum (fun i x ↦ if decide (x = a) = b i then (Q i x).toReal else 0)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases hb : b i
    · have hsum_er : ∑ x : X, (if decide (x = a) = false then (Q i x).toReal else 0) =
          ∑ x ∈ Finset.univ.erase a, (Q i x).toReal := by
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext x; simp [Finset.mem_erase]) fun _ _ ↦ rfl
      rw [hsum_er]
      have h1 := Finset.add_sum_erase Finset.univ (fun x : X ↦ (Q i x).toReal) (Finset.mem_univ a)
      rw [PMF.sum_toReal_eq_one] at h1
      simp only [Bool.false_eq_true, ↓reduceIte]; linarith
    · rw [Finset.sum_eq_single a (fun _ _ hx ↦ by simp [hx])
        (fun hm ↦ absurd (Finset.mem_univ a) hm)]
      simp
  have hcoord (a : X) :
      ∑ y : Fin N → X, (prodPMF P y).toReal * |(empiricalPMF y a).toReal - (PBar a).toReal| ≤
        ∑ y : Fin N → X,
          (prodPMF (fun _ : Fin N ↦ PBar) y).toReal *
            |(empiricalPMF y a).toReal - (PBar a).toReal| := by
    rw [hbridge P a, hbridge (fun _ ↦ PBar) a]
    have hp : ∀ i : Fin N, 0 ≤ (P i a).toReal ∧ (P i a).toReal ≤ 1 := fun i ↦
      ⟨ENNReal.toReal_nonneg, (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
        (Finset.mem_univ a)).trans_eq (P i).sum_toReal_eq_one⟩
    have hg (s : ℕ) :
        2 * |(N : ℝ)⁻¹ * ((s + 1 : ℕ) : ℝ) - (PBar a).toReal| ≤
          |(N : ℝ)⁻¹ * (s : ℝ) - (PBar a).toReal| +
            |(N : ℝ)⁻¹ * ((s + 2 : ℕ) : ℝ) - (PBar a).toReal| := by
      have h2 : 2 * ((N : ℝ)⁻¹ * ((s + 1 : ℕ) : ℝ) - (PBar a).toReal) =
          ((N : ℝ)⁻¹ * (s : ℝ) - (PBar a).toReal) +
            ((N : ℝ)⁻¹ * ((s + 2 : ℕ) : ℝ) - (PBar a).toReal) := by push_cast; ring
      rw [← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← abs_mul, h2]; exact abs_add_le _ _
    simpa only [← hPBar a] using hoeffding_convex_sum_bernoulli_le N (fun i ↦ (P i a).toReal)
      (fun k ↦ |(N : ℝ)⁻¹ * (k : ℝ) - (PBar a).toReal|) hp hg
  calc ∑ y : Fin N → X, (prodPMF P y).toReal * pmfTvDist (empiricalPMF y) PBar
      = (1 / 2 : ℝ) * ∑ a : X, ∑ y : Fin N → X,
          (prodPMF P y).toReal * |(empiricalPMF y a).toReal - (PBar a).toReal| :=
        sum_toReal_mul_pmfTvDist (prodPMF P) empiricalPMF PBar
    _ ≤ (1 / 2 : ℝ) * ∑ a : X, ∑ y : Fin N → X,
          (prodPMF (fun _ : Fin N ↦ PBar) y).toReal *
            |(empiricalPMF y a).toReal - (PBar a).toReal| :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ hcoord a) (by norm_num)
    _ = empDistError N PBar := by
        rw [empDistError_def]
        exact (sum_toReal_mul_pmfTvDist (prodPMF (fun _ : Fin N ↦ PBar)) empiricalPMF PBar).symm

/-- Non-identical independent empirical concentration bound:
`E_{y ~ prodPMF P}[‖empiricalPMF y - (1/N) ∑ P_i‖_{TV}] ≤ empConcConst X N`. -/
theorem empDistError_prodPMF_le_empConcConst {X : Type*} [Fintype X] (N : ℕ) [NeZero N]
    (P : Fin N → PMF X) :
    ∑ y : Fin N → X,
        (prodPMF P y).toReal * pmfTvDist (empiricalPMF y) ((uniformFinPMF N).bind P) ≤
      empConcConst X N :=
  (empDistError_prodPMF_le N P).trans (empDistError_le_empConcConst N _)

end HoeffdingConcentration

end Papers.arxiv_2408_00991

end
