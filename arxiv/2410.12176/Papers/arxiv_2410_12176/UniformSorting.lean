module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinran Liu, Rocío Díaz Martín, Yikun Bai,
   Ashkan Shahbazi, Matthew Thorpe, Akram Aldroubi, Soheil Kolouri, "Expected Sliced Transport
   Plans", arXiv:2410.12176 (v1), https://arxiv.org/abs/2410.12176. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2410_12176.ExpectedPlan

/-!
# Uniform Discrete Measures, Sorting Permutations, Projected Wasserstein Distance, and Worked Plans

Formalizes uniform discrete sorting plans, Projected Wasserstein Distance coincidence, worked
three-particle examples, and finite-slice Gibbs weights, plan interpolation, and Linear Optimal
Transportation (LOT) embeddings from Liu et al., *Expected Sliced Transport Plans*
(`arXiv:2410.12176v1`):

1. **Sorting permutations, measurable chambers, and uniform lifted plans**:
   `sortPerm`, `monotone_sliceProj_sortPerm_symm`, `measurableSet_sortPerm_eq`,
   `uniformWeightMatrix`, `isDiscreteCoupling_uniformWeightMatrix`,
   `oneDimOptPlan_uniformProbMeasure`,
   `oneDimOptPlan_uniformProbMeasure_eq_sum_uniformWeightMatrix`,
   `liftedPlan_uniformProbMeasure_of_notMem_overlapSet`, and
   `liftedPlan_uniformProbMeasure_eq_sum_uniformWeightMatrix`.
2. **Projected Wasserstein Distance coincidence and three-particle worked plans**:
   `estDist_rpow_uniformProbMeasure_eq`, `figure1a_sorting_and_liftedPlan`,
   `figure1b_overlapping_thetaSlice`, `figure1b_oneDimOptPlan`, and `figure1b_liftedPlan`.
3. **Finite-slice Gibbs weights, displacement interpolation, and LOT embedding**:
   `discreteTempWeights`, `isWeightVec_discreteTempWeights`, `planInterpolation`,
   `planInterpolation_zero`, `planInterpolation_one`, `barycentricProjection`, `lotEmbedding`, and
   `sum_smul_barycentricProjection`.

## Main declarations

- `Papers.arxiv_2410_12176.sortPerm`, `Papers.arxiv_2410_12176.measurableSet_sortPerm_eq`,
  `Papers.arxiv_2410_12176.uniformWeightMatrix`,
  `Papers.arxiv_2410_12176.isDiscreteCoupling_uniformWeightMatrix`,
  `Papers.arxiv_2410_12176.oneDimOptPlan_uniformProbMeasure`,
  `Papers.arxiv_2410_12176.oneDimOptPlan_uniformProbMeasure_eq_sum_uniformWeightMatrix`,
  `Papers.arxiv_2410_12176.liftedPlan_uniformProbMeasure_of_notMem_overlapSet`,
  `Papers.arxiv_2410_12176.liftedPlan_uniformProbMeasure_eq_sum_uniformWeightMatrix`.
- `Papers.arxiv_2410_12176.estDist_rpow_uniformProbMeasure_eq`,
  `Papers.arxiv_2410_12176.figure1a_sorting_and_liftedPlan`,
  `Papers.arxiv_2410_12176.figure1b_overlapping_thetaSlice`,
  `Papers.arxiv_2410_12176.figure1b_oneDimOptPlan`,
  `Papers.arxiv_2410_12176.figure1b_liftedPlan`.
- `Papers.arxiv_2410_12176.discreteTempWeights`,
  `Papers.arxiv_2410_12176.isWeightVec_discreteTempWeights`,
  `Papers.arxiv_2410_12176.planInterpolation`,
  `Papers.arxiv_2410_12176.barycentricProjection`,
  `Papers.arxiv_2410_12176.lotEmbedding`,
  `Papers.arxiv_2410_12176.sum_smul_barycentricProjection`.

## Source correspondence

- `ExpST.tex` & `Lifting_Experiment.pdf` (`arXiv:2410.12176v1`):
  - Section 2.2.1 (`lines 208–247`, Eqs. (3)–(8) `\label{eq: order}`) & Appendix A.1 Remark A.2
    (`lines 636–655`, Eq. (17) `\label{eq: bar gamma for unif}`): `sortPerm`,
    `monotone_sliceProj_sortPerm_symm`, `measurableSet_sortPerm_eq`, `uniformWeightMatrix`,
    `isDiscreteCoupling_uniformWeightMatrix`, `oneDimOptPlan_uniformProbMeasure`,
    `oneDimOptPlan_uniformProbMeasure_eq_sum_uniformWeightMatrix`,
    `liftedPlan_uniformProbMeasure_of_notMem_overlapSet`,
    `liftedPlan_uniformProbMeasure_eq_sum_uniformWeightMatrix`.
  - Section 2.3 Remark 2.9 (`\label{remark: PWD}`, `lines 360–369`, Eq. (13) `\label{eq: PWD}`):
    `estDist_rpow_uniformProbMeasure_eq`.
  - Section 2.2.1–2.2.2 (`lines 249–254, 282`), Appendix A.1 Remark A.1 (`\label{remark-caption}`,
    `lines 606–614`), & Figure 1 (`Lifting_Experiment.pdf` panels (a) and (b)):
    `figure1a_sorting_and_liftedPlan`, `figure1b_overlapping_thetaSlice`,
    `figure1b_oneDimOptPlan`, `figure1b_liftedPlan`.
  - Section 3.2 (`lines 480–485`, Eq. (15) `\label{eq:temp_implement}`), Section 3.3 (`lines 487–
    502`), & Section 3.5 (`lines 539–550`, Eq. (16)): `discreteTempWeights`,
    `isWeightVec_discreteTempWeights`, `planInterpolation`, `planInterpolation_zero`,
    `planInterpolation_one`, `barycentricProjection`, `lotEmbedding`,
    `sum_smul_barycentricProjection`.

## Formalization Notes

- As noted in `ExpST.tex` line 225, when two distinct support atoms share the same directional
  projection ($\theta \in S_{\mu^1} \cup S_{\mu^2}$), permutation-based matching in Eq. (8)
  depends on index tie-breaking whereas the general discrete lifted
  plan of Eq. (9) splits fiber mass proportionally;
  accordingly `liftedPlan_uniformProbMeasure_of_notMem_overlapSet` and
  `liftedPlan_uniformProbMeasure_eq_sum_uniformWeightMatrix` take non-overlap hypotheses
  `θ ∉ overlapSet ...` (while permitting repeated tuple entries $x_i = x_{i'}$).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_12176

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-! ### 1. Sorting permutations and lifted plans for uniform discrete measures -/

/-- Canonical sorting permutation $\zeta_\theta \in \mathbf{S}_N$ of projected points
$\{\theta \cdot x_i\}_{i=1}^N$ satisfying $\theta \cdot x_{\zeta_\theta^{-1}(1)} \le \dots \le
\theta \cdot x_{\zeta_\theta^{-1}(N)}$. -/
def sortPerm {d N : ℕ} (θ : UnitSphere d) (x : Fin N → EuclideanVec d) :
    Equiv.Perm (Fin N) :=
  (Tuple.sort (fun i : Fin N ↦ sliceProj θ (x i))).symm

/-- Reindexing projected points along `(sortPerm θ x).symm` produces a nondecreasing tuple. -/
theorem monotone_sliceProj_sortPerm_symm {d N : ℕ} (θ : UnitSphere d)
    (x : Fin N → EuclideanVec d) :
    Monotone (fun k : Fin N ↦ sliceProj θ (x ((sortPerm θ x).symm k))) := by
  intro a b hab
  have hm := Tuple.monotone_sort (fun i : Fin N ↦ sliceProj θ (x i)) hab
  simpa [sortPerm] using hm

/-- Every level set $\{\theta \in \mathbb{S}^{d-1} : \zeta_\theta = \pi\}$ of `sortPerm` is a
Borel-measurable subset of $\mathbb{S}^{d-1}$. -/
theorem measurableSet_sortPerm_eq {d N : ℕ} (x : Fin N → EuclideanVec d)
    (π : Equiv.Perm (Fin N)) :
    MeasurableSet {θ : UnitSphere d | sortPerm θ x = π} := by
  have heq : {θ : UnitSphere d | sortPerm θ x = π} =
      (⋂ (i : Fin N) (j : Fin N) (_ : i ≤ j),
        {θ : UnitSphere d | sliceProj θ (x (π.symm i)) ≤ sliceProj θ (x (π.symm j))}) ∩
      (⋂ (i : Fin N) (j : Fin N) (_ : i ≤ j),
        {θ : UnitSphere d |
          sliceProj θ (x (π.symm i)) ≠ sliceProj θ (x (π.symm j)) ∨ π.symm i ≤ π.symm j}) := by
    ext θ
    have hiff : sortPerm θ x = π ↔
        π.symm = Tuple.sort (fun i : Fin N ↦ sliceProj θ (x i)) := by
      rw [sortPerm]
      exact ⟨fun h ↦ by rw [← h, Equiv.symm_symm], fun h ↦ by rw [← h, Equiv.symm_symm]⟩
    rw [Set.mem_ofPred_eq, hiff, Tuple.eq_sort_iff]
    simp only [mem_inter_iff, mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hm, hs⟩ ↦ ⟨fun i j hij ↦ hm hij, fun i j hij ↦ ?_⟩,
      fun ⟨hm, hs⟩ ↦ ⟨fun i j hij ↦ hm i j hij, fun i j hij heq_ij ↦ ?_⟩⟩
    · by_cases heq_ij : sliceProj θ (x (π.symm i)) = sliceProj θ (x (π.symm j))
      · exact Or.inr (hs hij heq_ij)
      · exact Or.inl heq_ij
    · exact (hs i j hij).resolve_left (not_not.2 heq_ij)
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦
        (isClosed_le (continuous_sliceProj_left _) (continuous_sliceProj_left _)).measurableSet
  · exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦ MeasurableSet.union
        (isOpen_ne_fun (continuous_sliceProj_left _) (continuous_sliceProj_left _)).measurableSet
        (MeasurableSet.const _)

/-- Uniform $N$-particle weight matrix assigning $1/N$ when $j = \tau^{-1}(\zeta(i))$ and $0$
otherwise. -/
def uniformWeightMatrix {N : ℕ} (ζ τ : Equiv.Perm (Fin N)) (i j : Fin N) : ℝ :=
  if j = τ.symm (ζ i) then (N : ℝ)⁻¹ else 0

theorem uniformWeightMatrix_def {N : ℕ} (ζ τ : Equiv.Perm (Fin N)) (i j : Fin N) :
    uniformWeightMatrix ζ τ i j = if j = τ.symm (ζ i) then (N : ℝ)⁻¹ else 0 := by
  rw [uniformWeightMatrix]

/-- For any permutations $\zeta, \tau \in \mathbf{S}_N$, `uniformWeightMatrix ζ τ` is a discrete
coupling between the uniform weight vector $1/N$ and itself. -/
theorem isDiscreteCoupling_uniformWeightMatrix {N : ℕ}
    (ζ τ : Equiv.Perm (Fin N)) :
    IsDiscreteCoupling (fun _ ↦ (N : ℝ)⁻¹) (fun _ ↦ (N : ℝ)⁻¹) (uniformWeightMatrix ζ τ) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [uniformWeightMatrix_def]
    split_ifs <;> positivity
  · simp [uniformWeightMatrix_def]
  · simp_rw [uniformWeightMatrix_def]
    rw [Finset.sum_eq_single (ζ.symm (τ j))]
    · simp
    · intro i _ hne
      have hj : j ≠ τ.symm (ζ i) := fun h ↦ hne (by simp [h])
      simp [hj]
    · intro h
      exact False.elim (h (Finset.mem_univ _))

private lemma sum_uniformWeightMatrix_dirac {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {N : ℕ} (f : Fin N → X) (g : Fin N → Y) (ζ τ : Equiv.Perm (Fin N)) :
    (∑ i : Fin N, ∑ j : Fin N,
        ENNReal.ofReal (uniformWeightMatrix ζ τ i j) • Measure.dirac (f i, g j)) =
      uniformProbMeasure (fun i : Fin N ↦ (f i, g (τ.symm (ζ i)))) := by
  rw [uniformProbMeasure_def, finiteProbMeasure_def, Fintype.card_fin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (τ.symm (ζ i))]
  · simp [uniformWeightMatrix_def]
  · intro j _ hne
    simp [uniformWeightMatrix_def, hne]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- For any uniform $N$-particle measures $\mu^1 = \frac{1}{N}\sum_i \delta_{x_i}$ and
$\mu^2 = \frac{1}{N}\sum_j \delta_{y_j}$ ($N > 0$, allowing repeated particles) and any sorting
permutations $\zeta, \tau \in \mathbf{S}_N$ ordering the $\theta$-projections monotonically, the
one-dimensional optimal plan equals $\frac{1}{N}\sum_{i=1}^N \delta_{(\theta \cdot x_i,
\theta \cdot y_{\tau^{-1}(\zeta(i))})}$. -/
theorem oneDimOptPlan_uniformProbMeasure {d N : ℕ} [NeZero N] (θ : UnitSphere d)
    (x y : Fin N → EuclideanVec d) (ζ τ : Equiv.Perm (Fin N))
    (hζ : Monotone (fun k : Fin N ↦ sliceProj θ (x (ζ.symm k))))
    (hτ : Monotone (fun k : Fin N ↦ sliceProj θ (y (τ.symm k)))) :
    oneDimOptPlan θ (uniformProbMeasure x) (uniformProbMeasure y) =
      uniformProbMeasure (fun i : Fin N ↦ (sliceProj θ (x i), sliceProj θ (y (τ.symm (ζ i))))) := by
  have : Nonempty (Fin N) := ⟨⟨0, NeZero.pos N⟩⟩
  have := (isFiniteDiscreteProbMeasure_uniformProbMeasure x).isProbabilityMeasure
  have := (isFiniteDiscreteProbMeasure_uniformProbMeasure y).isProbabilityMeasure
  let p_pair : Fin N → ℝ × ℝ :=
    fun i ↦ (sliceProj θ (x i), sliceProj θ (y (τ.symm (ζ i))))
  have hcoup : TauCeti.IsCoupling (uniformProbMeasure p_pair)
      (thetaSlice θ (uniformProbMeasure x)) (thetaSlice θ (uniformProbMeasure y)) := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, map_uniformProbMeasure p_pair measurable_fst,
        thetaSlice_def, map_uniformProbMeasure x (measurable_sliceProj θ)]
      rfl
    · rw [Measure.snd, map_uniformProbMeasure p_pair measurable_snd,
        thetaSlice_def, map_uniformProbMeasure y (measurable_sliceProj θ)]
      ext B hB
      rw [uniformProbMeasure_def, uniformProbMeasure_def, finiteProbMeasure_apply _ _ hB,
        finiteProbMeasure_apply _ _ hB]
      exact Equiv.sum_comp (ζ.trans τ.symm) fun j ↦
        ENNReal.ofReal (Fintype.card (Fin N) : ℝ)⁻¹ * B.indicator 1 (sliceProj θ (y j))
  let S : Set (ℝ × ℝ) := range fun k : Fin N ↦
    (sliceProj θ (x (ζ.symm k)), sliceProj θ (y (τ.symm k)))
  have hchain : IsChain (· ≤ ·) S := by
    rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ _
    rcases le_total k₁ k₂ with hle | hle
    · exact Or.inl ⟨hζ hle, hτ hle⟩
    · exact Or.inr ⟨hζ hle, hτ hle⟩
  have hnull : uniformProbMeasure p_pair Sᶜ = 0 := by
    have hmeas : MeasurableSet Sᶜ := (Set.finite_range _).measurableSet.compl
    rw [uniformProbMeasure_def, finiteProbMeasure_apply _ _ hmeas]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hmem : p_pair i ∈ S := ⟨ζ i, by simp [p_pair]⟩
    simp [hmem]
  rw [oneDimOptPlan_def]
  exact (Measure.eq_quantileCoupling_of_isChain hcoup hchain hnull).symm

/-- Double Dirac-sum representation of the one-dimensional optimal plan between uniform
$N$-particle measures weighted by `uniformWeightMatrix ζ τ`. -/
theorem oneDimOptPlan_uniformProbMeasure_eq_sum_uniformWeightMatrix {d N : ℕ} [NeZero N]
    (θ : UnitSphere d) (x y : Fin N → EuclideanVec d) (ζ τ : Equiv.Perm (Fin N))
    (hζ : Monotone (fun k : Fin N ↦ sliceProj θ (x (ζ.symm k))))
    (hτ : Monotone (fun k : Fin N ↦ sliceProj θ (y (τ.symm k)))) :
    oneDimOptPlan θ (uniformProbMeasure x) (uniformProbMeasure y) =
      ∑ i : Fin N, ∑ j : Fin N,
        ENNReal.ofReal (uniformWeightMatrix ζ τ i j) •
          Measure.dirac (sliceProj θ (x i), sliceProj θ (y j)) := by
  rw [oneDimOptPlan_uniformProbMeasure θ x y ζ τ hζ hτ,
    sum_uniformWeightMatrix_dirac (fun i ↦ sliceProj θ (x i)) (fun j ↦ sliceProj θ (y j)) ζ τ]

private lemma mem_atomSupport_uniformProbMeasure {d N : ℕ} [NeZero N]
    (x : Fin N → EuclideanVec d) (i : Fin N) :
    x i ∈ atomSupport (uniformProbMeasure x) := by
  rw [mem_atomSupport_measure_iff, uniformProbMeasure_def,
    finiteProbMeasure_apply _ _ (measurableSet_singleton (x i))]
  intro hsum
  have hterm : ENNReal.ofReal (Fintype.card (Fin N) : ℝ)⁻¹ *
      ({x i} : Set (EuclideanVec d)).indicator 1 (x i) = 0 :=
    (Finset.sum_eq_zero_iff.1 hsum) i (Finset.mem_univ i)
  simp only [mem_singleton_iff, indicator_of_mem, Pi.one_apply, mul_one,
    ENNReal.ofReal_eq_zero, inv_nonpos, Fintype.card_fin, Nat.cast_nonpos] at hterm
  exact NeZero.ne N hterm

/-- For any uniform $N$-particle measures $\mu^1 = \frac{1}{N}\sum_i \delta_{x_i}$ and
$\mu^2 = \frac{1}{N}\sum_j \delta_{y_j}$ ($N > 0$, allowing repeated particles $x_i = x_{i'}$), any
direction $\theta \notin S_{\mu^1} \cup S_{\mu^2}$, and any sorting permutations
$\zeta, \tau \in \mathbf{S}_N$ ordering the $\theta$-projections monotonically, the lifted plan
equals $\frac{1}{N}\sum_{i=1}^N \delta_{(x_i, y_{\tau^{-1}(\zeta(i))})}$. -/
theorem liftedPlan_uniformProbMeasure_of_notMem_overlapSet {d N : ℕ} [NeZero N]
    {θ : UnitSphere d} (x y : Fin N → EuclideanVec d)
    (hθ₁ : θ ∉ overlapSet (uniformProbMeasure x))
    (hθ₂ : θ ∉ overlapSet (uniformProbMeasure y))
    (ζ τ : Equiv.Perm (Fin N))
    (hζ : Monotone (fun k : Fin N ↦ sliceProj θ (x (ζ.symm k))))
    (hτ : Monotone (fun k : Fin N ↦ sliceProj θ (y (τ.symm k)))) :
    liftedPlan θ (uniformProbMeasure x) (uniformProbMeasure y) =
      uniformProbMeasure (fun i : Fin N ↦ (x i, y (τ.symm (ζ i)))) := by
  classical
  have : Nonempty (Fin N) := ⟨⟨0, NeZero.pos N⟩⟩
  set μ₁ := uniformProbMeasure x with hμ₁_def
  set μ₂ := uniformProbMeasure y with hμ₂_def
  have hμ₁ : IsDiscreteProbMeasure μ₁ :=
    (isFiniteDiscreteProbMeasure_uniformProbMeasure x).isDiscreteProbMeasure
  have hμ₂ : IsDiscreteProbMeasure μ₂ :=
    (isFiniteDiscreteProbMeasure_uniformProbMeasure y).isDiscreteProbMeasure
  have := hμ₁.isProbabilityMeasure
  have := hμ₂.isProbabilityMeasure
  set γ_unif := uniformProbMeasure (fun i : Fin N ↦ (x i, y (τ.symm (ζ i)))) with hγ_def
  have hsing : ∀ a b : EuclideanVec d,
      liftedPlan θ μ₁ μ₂ {(a, b)} = γ_unif {(a, b)} := by
    intro a b
    by_cases hab : a ∈ atomSupport μ₁ ∧ b ∈ atomSupport μ₂
    · have ha_ne : atomMass μ₁ a ≠ 0 := mem_atomSupport_iff.1 hab.1
      have hb_ne : atomMass μ₂ b ≠ 0 := mem_atomSupport_iff.1 hab.2
      have hlw : liftedWeight θ μ₁ μ₂ a b =
          (oneDimOptPlan θ μ₁ μ₂).real {(sliceProj θ a, sliceProj θ b)} := by
        rw [liftedWeight_eq_uncond,
          fiberMass_eq_atomMass_of_notMem_overlapSet hμ₁ hθ₁ hab.1,
          fiberMass_eq_atomMass_of_notMem_overlapSet hμ₂ hθ₂ hab.2,
          div_self ha_ne, div_self hb_ne, one_mul, one_mul]
      rw [liftedPlan_singleton, hlw, ofReal_measureReal,
        hμ₁_def, hμ₂_def, oneDimOptPlan_uniformProbMeasure θ x y ζ τ hζ hτ,
        uniformProbMeasure_def, finiteProbMeasure_apply _ _ (measurableSet_singleton _),
        hγ_def, uniformProbMeasure_def, finiteProbMeasure_apply _ _ (measurableSet_singleton _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      have hiff₁ : sliceProj θ (x i) = sliceProj θ a ↔ x i = a := by
        refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
        by_contra hne
        exact hθ₁ (mem_overlapSet_iff.2
          ⟨x i, mem_atomSupport_uniformProbMeasure x i, a, hab.1, hne, heq⟩)
      have hiff₂ : sliceProj θ (y (τ.symm (ζ i))) = sliceProj θ b ↔
          y (τ.symm (ζ i)) = b := by
        refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
        by_contra hne
        exact hθ₂ (mem_overlapSet_iff.2
          ⟨y (τ.symm (ζ i)), mem_atomSupport_uniformProbMeasure y _, b, hab.2, hne, heq⟩)
      by_cases hmatch : x i = a ∧ y (τ.symm (ζ i)) = b
      · have hm₁ : (sliceProj θ (x i), sliceProj θ (y (τ.symm (ζ i)))) ∈
            ({(sliceProj θ a, sliceProj θ b)} : Set (ℝ × ℝ)) :=
          mem_singleton_iff.2 (Prod.ext (hiff₁.2 hmatch.1) (hiff₂.2 hmatch.2))
        have hm₂ : (x i, y (τ.symm (ζ i))) ∈
            ({(a, b)} : Set (EuclideanVec d × EuclideanVec d)) :=
          mem_singleton_iff.2 (Prod.ext hmatch.1 hmatch.2)
        rw [indicator_of_mem hm₁, indicator_of_mem hm₂]
        rfl
      · have hn₁ : (sliceProj θ (x i), sliceProj θ (y (τ.symm (ζ i)))) ∉
            ({(sliceProj θ a, sliceProj θ b)} : Set (ℝ × ℝ)) := by
          intro hc
          rcases Prod.mk.inj (mem_singleton_iff.1 hc) with ⟨hc₁, hc₂⟩
          exact hmatch ⟨hiff₁.1 hc₁, hiff₂.1 hc₂⟩
        have hn₂ : (x i, y (τ.symm (ζ i))) ∉
            ({(a, b)} : Set (EuclideanVec d × EuclideanVec d)) := by
          intro hc
          exact hmatch (Prod.mk.inj (mem_singleton_iff.1 hc))
        rw [indicator_of_notMem hn₁, indicator_of_notMem hn₂]
    · have hnot : ¬(atomMass μ₁ a ≠ 0 ∧ atomMass μ₂ b ≠ 0) :=
        fun hc ↦ hab ⟨mem_atomSupport_iff.2 hc.1, mem_atomSupport_iff.2 hc.2⟩
      have hl0 : liftedPlan θ μ₁ μ₂ {(a, b)} = 0 := by
        simp [liftedPlan_singleton, liftedWeight_def, hnot]
      have hr0 : γ_unif {(a, b)} = 0 := by
        rw [hγ_def, uniformProbMeasure_def,
          finiteProbMeasure_apply _ _ (measurableSet_singleton _)]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne : (x i, y (τ.symm (ζ i))) ≠ (a, b) := by
          rintro ⟨rfl, rfl⟩
          exact hab ⟨mem_atomSupport_uniformProbMeasure x i,
            mem_atomSupport_uniformProbMeasure y _⟩
        simp [hne]
      rw [hl0, hr0]
  let F : Finset (EuclideanVec d × EuclideanVec d) :=
    (Finset.univ.image x) ×ˢ (Finset.univ.image y)
  have hF_lhs : liftedPlan θ μ₁ μ₂ (F : Set (EuclideanVec d × EuclideanVec d))ᶜ = 0 := by
    rw [liftedPlan_eq_sum_prod, Measure.sum_apply _ (Finset.measurableSet F).compl]
    refine tsum_eq_zero_iff.2 fun z ↦ ?_
    by_cases hzF : z ∈ (F : Set (EuclideanVec d × EuclideanVec d))
    · have hnot : z ∉ (F : Set (EuclideanVec d × EuclideanVec d))ᶜ := not_not.2 hzF
      rw [smul_apply, Measure.dirac_apply' _ (Finset.measurableSet F).compl,
        indicator_of_notMem hnot, smul_zero]
    · have hz_not_supp : ¬(atomMass μ₁ z.1 ≠ 0 ∧ atomMass μ₂ z.2 ≠ 0) := by
        rintro ⟨hz₁, hz₂⟩
        apply hzF
        have hx_mem : z.1 ∈ Finset.univ.image x := by
          by_contra hx_not
          have h0 : μ₁ {z.1} = 0 := by
            rw [hμ₁_def, uniformProbMeasure_def,
              finiteProbMeasure_apply _ _ (measurableSet_singleton _)]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            have hne : x i ≠ z.1 :=
              fun heq ↦ hx_not (Finset.mem_image.2 ⟨i, Finset.mem_univ i, heq⟩)
            simp [hne]
          exact hz₁ (by simp [atomMass_def, Measure.real, h0])
        have hy_mem : z.2 ∈ Finset.univ.image y := by
          by_contra hy_not
          have h0 : μ₂ {z.2} = 0 := by
            rw [hμ₂_def, uniformProbMeasure_def,
              finiteProbMeasure_apply _ _ (measurableSet_singleton _)]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            have hne : y i ≠ z.2 :=
              fun heq ↦ hy_not (Finset.mem_image.2 ⟨i, Finset.mem_univ i, heq⟩)
            simp [hne]
          exact hz₂ (by simp [atomMass_def, Measure.real, h0])
        exact Finset.mem_product.2 ⟨hx_mem, hy_mem⟩
      simp [liftedWeight_def, hz_not_supp]
  have hF_rhs : γ_unif (F : Set (EuclideanVec d × EuclideanVec d))ᶜ = 0 := by
    rw [hγ_def, uniformProbMeasure_def,
      finiteProbMeasure_apply _ _ (Finset.measurableSet F).compl]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hmem : (x i, y (τ.symm (ζ i))) ∈ (F : Set (EuclideanVec d × EuclideanVec d)) :=
      Finset.mem_coe.2 (Finset.mem_product.2
        ⟨Finset.mem_image_of_mem x (Finset.mem_univ i),
          Finset.mem_image_of_mem y (Finset.mem_univ _)⟩)
    simp [hmem]
  ext B hB
  have hfin_decomp : ∀ m : Measure (EuclideanVec d × EuclideanVec d),
      m (F : Set (EuclideanVec d × EuclideanVec d))ᶜ = 0 →
        m B = ∑ z ∈ F, if z ∈ B then m {z} else 0 := by
    intro m hm
    conv_lhs => rw [← inter_union_sdiff B (F : Set (EuclideanVec d × EuclideanVec d))]
    rw [measure_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
      (hB.diff (Finset.measurableSet F)),
      measure_mono_null (sdiff_subset_compl B _) hm, add_zero]
    have hcov : B ∩ (F : Set (EuclideanVec d × EuclideanVec d)) =
        ⋃ z ∈ F, B ∩ ({z} : Set (EuclideanVec d × EuclideanVec d)) := by
      ext w
      simp only [mem_inter_iff, Finset.mem_coe, mem_iUnion, mem_singleton_iff]
      exact ⟨fun ⟨hwB, hwF⟩ ↦ ⟨w, hwF, hwB, rfl⟩, fun ⟨z, hzF, hwB, hwz⟩ ↦ ⟨hwB, hwz ▸ hzF⟩⟩
    rw [hcov, measure_biUnion_finset]
    · refine Finset.sum_congr rfl fun z _ ↦ ?_
      split_ifs with hzB
      · rw [inter_eq_right.2 (singleton_subset_iff.2 hzB)]
      · have hemp : B ∩ {z} = ∅ :=
          eq_empty_iff_forall_notMem.2 fun w hw ↦ hzB (hw.2 ▸ hw.1)
        rw [hemp, measure_empty]
    · intro z₁ _ z₂ _ hne
      exact Set.disjoint_left.2 fun w hw₁ hw₂ ↦ hne (hw₁.2.symm.trans hw₂.2)
    · intro z _
      exact hB.inter (measurableSet_singleton z)
  rw [hfin_decomp _ hF_lhs, hfin_decomp _ hF_rhs]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs with hzB
  · exact hsing z.1 z.2
  · rfl

/-- Double Dirac-sum representation of the lifted plan between uniform $N$-particle measures
outside projected overlaps, weighted by `uniformWeightMatrix ζ τ`. -/
theorem liftedPlan_uniformProbMeasure_eq_sum_uniformWeightMatrix {d N : ℕ} [NeZero N]
    {θ : UnitSphere d} (x y : Fin N → EuclideanVec d)
    (hθ₁ : θ ∉ overlapSet (uniformProbMeasure x))
    (hθ₂ : θ ∉ overlapSet (uniformProbMeasure y))
    (ζ τ : Equiv.Perm (Fin N))
    (hζ : Monotone (fun k : Fin N ↦ sliceProj θ (x (ζ.symm k))))
    (hτ : Monotone (fun k : Fin N ↦ sliceProj θ (y (τ.symm k)))) :
    liftedPlan θ (uniformProbMeasure x) (uniformProbMeasure y) =
      ∑ i : Fin N, ∑ j : Fin N,
        ENNReal.ofReal (uniformWeightMatrix ζ τ i j) • Measure.dirac (x i, y j) := by
  rw [liftedPlan_uniformProbMeasure_of_notMem_overlapSet x y hθ₁ hθ₂ ζ τ hζ hτ,
    sum_uniformWeightMatrix_dirac x y ζ τ]

/-! ### 2. Projected Wasserstein Distance coincidence and three-particle worked plans -/

/-- For any uniform $N$-particle measures $\mu^1 = \frac{1}{N}\sum_{i=1}^N \delta_{x_i}$ and
$\mu^2 = \frac{1}{N}\sum_{j=1}^N \delta_{y_j}$ ($N > 0$, allowing repeated particles), exponent
$p > 0$, and slicing probability measure $\sigma \ll \mathcal{U}(\mathbb{S}^{d-1})$,
$\mathcal{D}_p(\mu^1, \mu^2)^p = \int_{\mathbb{S}^{d-1}} \frac{1}{N}\sum_{i=1}^N
\|x_i - y_{\tau_\theta^{-1}(\zeta_\theta(i))}\|^p \, d\sigma(\theta)$. -/
theorem estDist_rpow_uniformProbMeasure_eq {d N : ℕ} [NeZero N] {p : ℝ} (hp : 0 < p)
    {σ : Measure (UnitSphere d)} [IsProbabilityMeasure σ]
    (hσ : σ ≪ TauCeti.Probability.uniformSphereMeasure (EuclideanVec d))
    (x y : Fin N → EuclideanVec d) :
    estDist p σ (uniformProbMeasure x) (uniformProbMeasure y) ^ p =
      ∫ θ, (N : ℝ)⁻¹ * ∑ i : Fin N,
        ‖x i - y ((sortPerm θ y).symm (sortPerm θ x i))‖ ^ p ∂σ := by
  have : Nonempty (Fin N) := ⟨⟨0, NeZero.pos N⟩⟩
  let μ₁ := uniformProbMeasure x
  let μ₂ := uniformProbMeasure y
  have hμ₁ := (isFiniteDiscreteProbMeasure_uniformProbMeasure x).isDiscreteProbMeasure
  have hμ₂ := (isFiniteDiscreteProbMeasure_uniformProbMeasure y).isDiscreteProbMeasure
  have hm₁ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ₁ :=
    hasFiniteMoment_finiteProbMeasure (ENNReal.ofReal p) x _
  have hm₂ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ₂ :=
    hasFiniteMoment_finiteProbMeasure (ENNReal.ofReal p) y _
  rw [estDist_rpow_eq_integral_sliceEstDist hp σ hμ₁ hμ₂ hm₁ hm₂]
  have hnull : σ (overlapSet μ₁ ∪ overlapSet μ₂) = 0 :=
    measure_union_null (measure_overlapSet_eq_zero hμ₁ hσ) (measure_overlapSet_eq_zero hμ₂ hσ)
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 hnull] with θ hθ
  have hθ₁ : θ ∉ overlapSet μ₁ := fun h ↦ hθ (Or.inl h)
  have hθ₂ : θ ∉ overlapSet μ₂ := fun h ↦ hθ (Or.inr h)
  have hplan := liftedPlan_uniformProbMeasure_of_notMem_overlapSet x y hθ₁ hθ₂
    (sortPerm θ x) (sortPerm θ y)
    (monotone_sliceProj_sortPerm_symm θ x) (monotone_sliceProj_sortPerm_symm θ y)
  rw [sliceEstDist_def, ENNReal.toReal_rpow, sliceEstEDist_rpow hp, hplan,
    uniformProbMeasure_def, lintegral_finiteProbMeasure]
  have hsum_eq : (∑ i : Fin N,
      ENNReal.ofReal (Fintype.card (Fin N) : ℝ)⁻¹ *
        edist (x i) (y ((sortPerm θ y).symm (sortPerm θ x i))) ^ p) =
      ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin N,
        ‖x i - y ((sortPerm θ y).symm (sortPerm θ x i))‖ ^ p) := by
    rw [Fintype.card_fin, ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg N)),
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) p,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  rw [hsum_eq, ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) p))]

/-- For three-particle uniform measures $\mu^1 = \frac{1}{3}(\delta_{x_0} + \delta_{x_1} +
\delta_{x_2})$ and $\mu^2 = \frac{1}{3}(\delta_{y_0} + \delta_{y_1} + \delta_{y_2})$ with strict
projected orderings $\theta \cdot x_1 < \theta \cdot x_0 < \theta \cdot x_2$ and
$\theta \cdot y_0 < \theta \cdot y_2 < \theta \cdot y_1$, the lifted plan equals
$\frac{1}{3}(\delta_{(x_0, y_2)} + \delta_{(x_1, y_0)} + \delta_{(x_2, y_1)})$. -/
theorem figure1a_sorting_and_liftedPlan {d : ℕ} (θ : UnitSphere d)
    (x y : Fin 3 → EuclideanVec d)
    (hx : sliceProj θ (x 1) < sliceProj θ (x 0) ∧ sliceProj θ (x 0) < sliceProj θ (x 2))
    (hy : sliceProj θ (y 0) < sliceProj θ (y 2) ∧ sliceProj θ (y 2) < sliceProj θ (y 1)) :
    liftedPlan θ (uniformProbMeasure x) (uniformProbMeasure y) =
      uniformProbMeasure ![((x 0), (y 2)), ((x 1), (y 0)), ((x 2), (y 1))] := by
  let ζ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hζ0 : ζ.symm 0 = 1 := by decide
  have hζ1 : ζ.symm 1 = 0 := by decide
  have hζ2 : ζ.symm 2 = 2 := by decide
  have hτ0 : τ.symm 0 = 0 := by decide
  have hτ1 : τ.symm 1 = 2 := by decide
  have hτ2 : τ.symm 2 = 1 := by decide
  have hζ : Monotone (fun k : Fin 3 ↦ sliceProj θ (x (ζ.symm k))) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hζ0, hζ1, hζ2] <;>
      simp only [sliceProj_apply] at hx ⊢ <;>
      first | exact le_rfl | linarith | contradiction
  have hτ : Monotone (fun k : Fin 3 ↦ sliceProj θ (y (τ.symm k))) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hτ0, hτ1, hτ2] <;>
      simp only [sliceProj_apply] at hy ⊢ <;>
      first | exact le_rfl | linarith | contradiction
  have hθ₁ : θ ∉ overlapSet (uniformProbMeasure x) := by
    rw [mem_overlapSet_iff]
    rintro ⟨a, ha, a', ha', hne, heq⟩
    have hmem : ∀ z ∈ atomSupport (uniformProbMeasure x), ∃ i : Fin 3, z = x i := by
      intro z hz
      rw [mem_atomSupport_measure_iff, uniformProbMeasure_def,
        finiteProbMeasure_apply _ _ (measurableSet_singleton z)] at hz
      by_contra hall
      push Not at hall
      exact hz (Finset.sum_eq_zero fun i _ ↦ by simp [Ne.symm (hall i)])
    obtain ⟨i, rfl⟩ := hmem a ha
    obtain ⟨j, rfl⟩ := hmem a' ha'
    have hij : i ≠ j := fun h ↦ hne (congrArg x h)
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, not_true_eq_false] at hij heq ⊢
    all_goals linarith [hx.1, hx.2]
  have hθ₂ : θ ∉ overlapSet (uniformProbMeasure y) := by
    rw [mem_overlapSet_iff]
    rintro ⟨b, hb, b', hb', hne, heq⟩
    have hmem : ∀ z ∈ atomSupport (uniformProbMeasure y), ∃ i : Fin 3, z = y i := by
      intro z hz
      rw [mem_atomSupport_measure_iff, uniformProbMeasure_def,
        finiteProbMeasure_apply _ _ (measurableSet_singleton z)] at hz
      by_contra hall
      push Not at hall
      exact hz (Finset.sum_eq_zero fun i _ ↦ by simp [Ne.symm (hall i)])
    obtain ⟨i, rfl⟩ := hmem b hb
    obtain ⟨j, rfl⟩ := hmem b' hb'
    have hij : i ≠ j := fun h ↦ hne (congrArg y h)
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, not_true_eq_false] at hij heq ⊢
    all_goals linarith [hy.1, hy.2]
  rw [liftedPlan_uniformProbMeasure_of_notMem_overlapSet x y hθ₁ hθ₂ ζ τ hζ hτ]
  have hm0 : τ.symm (ζ 0) = 2 := by decide
  have hm1 : τ.symm (ζ 1) = 0 := by decide
  have hm2 : τ.symm (ζ 2) = 1 := by decide
  congr 1
  funext i
  fin_cases i <;> simp [hm0, hm1, hm2]

/-- For $\mu^1 = 0.1 \delta_{x_0} + 0.3 \delta_{x_1} + 0.6 \delta_{x_2}$ and
$\mu^2 = 0.5 \delta_{y_0} + 0.3 \delta_{y_1} + 0.2 \delta_{y_2}$ with overlapping projections
$\theta \cdot x_0 < \theta \cdot x_1 = \theta \cdot x_2$ and
$\theta \cdot y_0 < \theta \cdot y_1 = \theta \cdot y_2$, the projected slices $\theta_\# \mu^1$
and $\theta_\# \mu^2$ concentrate masses $(0.1, 0.9)$ and $(0.5, 0.5)$ respectively. -/
theorem figure1b_overlapping_thetaSlice {d : ℕ} (θ : UnitSphere d)
    (x y : Fin 3 → EuclideanVec d)
    (hx : sliceProj θ (x 0) < sliceProj θ (x 1) ∧ sliceProj θ (x 1) = sliceProj θ (x 2))
    (hy : sliceProj θ (y 0) < sliceProj θ (y 1) ∧ sliceProj θ (y 1) = sliceProj θ (y 2)) :
    (thetaSlice θ (finiteProbMeasure x ![0.1, 0.3, 0.6])).real {sliceProj θ (x 0)} = 0.1 ∧
      (thetaSlice θ (finiteProbMeasure x ![0.1, 0.3, 0.6])).real {sliceProj θ (x 1)} = 0.9 ∧
      (thetaSlice θ (finiteProbMeasure y ![0.5, 0.3, 0.2])).real {sliceProj θ (y 0)} = 0.5 ∧
      (thetaSlice θ (finiteProbMeasure y ![0.5, 0.3, 0.2])).real {sliceProj θ (y 1)} = 0.5 := by
  have hwx : IsWeightVec (![(0.1 : ℝ), 0.3, 0.6]) := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    simp [Fin.sum_univ_three]
    norm_num
  have hwy : IsWeightVec (![(0.5 : ℝ), 0.3, 0.2]) := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    simp [Fin.sum_univ_three]
    norm_num
  have eval_slice : ∀ (z : Fin 3 → EuclideanVec d) (w : Fin 3 → ℝ), IsWeightVec w →
      ∀ c : ℝ, (thetaSlice θ (finiteProbMeasure z w)).real {c} =
        ∑ i : Fin 3, if sliceProj θ (z i) = c then w i else 0 := by
    intro z w hw c
    rw [thetaSlice_def, map_finiteProbMeasure z w (measurable_sliceProj θ),
      Measure.real, finiteProbMeasure_apply _ _ (measurableSet_singleton c)]
    simp only [Function.comp_apply]
    have hsum : (∑ i : Fin 3, ENNReal.ofReal (w i) *
        ({c} : Set ℝ).indicator 1 (sliceProj θ (z i))) =
        ENNReal.ofReal (∑ i : Fin 3, if sliceProj θ (z i) = c then w i else 0) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by split_ifs <;> [exact hw.nonneg i; norm_num]]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h
      · have hm : sliceProj θ (z i) ∈ ({c} : Set ℝ) := h
        rw [indicator_of_mem hm, Pi.one_apply, mul_one]
      · have hm : sliceProj θ (z i) ∉ ({c} : Set ℝ) := h
        rw [indicator_of_notMem hm, mul_zero, ENNReal.ofReal_zero]
    rw [hsum, ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ by
      split_ifs <;> [exact hw.nonneg i; norm_num])]
  simp only [sliceProj_apply] at hx hy
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eval_slice x _ hwx, Fin.sum_univ_three]
    simp [hx.1.ne', hx.2 ▸ hx.1.ne']
  · rw [eval_slice x _ hwx, Fin.sum_univ_three]
    simp [hx.1.ne, hx.2.symm]
    norm_num
  · rw [eval_slice y _ hwy, Fin.sum_univ_three]
    simp [hy.1.ne', hy.2 ▸ hy.1.ne']
  · rw [eval_slice y _ hwy, Fin.sum_univ_three]
    simp [hy.1.ne, hy.2.symm]
    norm_num

/-- For $\mu^1 = 0.1 \delta_{x_0} + 0.3 \delta_{x_1} + 0.6 \delta_{x_2}$ and
$\mu^2 = 0.5 \delta_{y_0} + 0.3 \delta_{y_1} + 0.2 \delta_{y_2}$ with overlapping projections
$\theta \cdot x_0 < \theta \cdot x_1 = \theta \cdot x_2$ and
$\theta \cdot y_0 < \theta \cdot y_1 = \theta \cdot y_2$, the one-dimensional optimal plan
$\Lambda_\theta^{\mu^1, \mu^2}$ assigns masses $(0.1, 0.4, 0.5)$ to
$(\theta \cdot x_0, \theta \cdot y_0)$, $(\theta \cdot x_1, \theta \cdot y_0)$, and
$(\theta \cdot x_1, \theta \cdot y_1)$. -/
theorem figure1b_oneDimOptPlan {d : ℕ} (θ : UnitSphere d)
    (x y : Fin 3 → EuclideanVec d)
    (hx : sliceProj θ (x 0) < sliceProj θ (x 1) ∧ sliceProj θ (x 1) = sliceProj θ (x 2))
    (hy : sliceProj θ (y 0) < sliceProj θ (y 1) ∧ sliceProj θ (y 1) = sliceProj θ (y 2)) :
    oneDimOptPlan θ (finiteProbMeasure x ![0.1, 0.3, 0.6])
        (finiteProbMeasure y ![0.5, 0.3, 0.2]) =
      finiteProbMeasure
        ![(sliceProj θ (x 0), sliceProj θ (y 0)),
          (sliceProj θ (x 1), sliceProj θ (y 0)),
          (sliceProj θ (x 1), sliceProj θ (y 1))]
        ![0.1, 0.4, 0.5] := by
  have hwx : IsWeightVec (![(0.1 : ℝ), 0.3, 0.6]) :=
    ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
  have hwy : IsWeightVec (![(0.5 : ℝ), 0.3, 0.2]) :=
    ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
  have := isProbabilityMeasure_finiteProbMeasure x hwx
  have := isProbabilityMeasure_finiteProbMeasure y hwy
  let pts : Fin 3 → ℝ × ℝ :=
    ![(sliceProj θ (x 0), sliceProj θ (y 0)),
      (sliceProj θ (x 1), sliceProj θ (y 0)),
      (sliceProj θ (x 1), sliceProj θ (y 1))]
  let π := finiteProbMeasure pts ![0.1, 0.4, 0.5]
  have hcoup : TauCeti.IsCoupling π
      (thetaSlice θ (finiteProbMeasure x ![0.1, 0.3, 0.6]))
      (thetaSlice θ (finiteProbMeasure y ![0.5, 0.3, 0.2])) := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, map_finiteProbMeasure pts _ measurable_fst,
        thetaSlice_def, map_finiteProbMeasure x _ (measurable_sliceProj θ)]
      ext B hB
      rw [finiteProbMeasure_apply _ _ hB, finiteProbMeasure_apply _ _ hB,
        Fin.sum_univ_three, Fin.sum_univ_three]
      change ENNReal.ofReal 0.1 * B.indicator 1 (sliceProj θ (x 0)) +
          ENNReal.ofReal 0.4 * B.indicator 1 (sliceProj θ (x 1)) +
          ENNReal.ofReal 0.5 * B.indicator 1 (sliceProj θ (x 1)) =
        ENNReal.ofReal 0.1 * B.indicator 1 (sliceProj θ (x 0)) +
          ENNReal.ofReal 0.3 * B.indicator 1 (sliceProj θ (x 1)) +
          ENNReal.ofReal 0.6 * B.indicator 1 (sliceProj θ (x 2))
      rw [← hx.2]
      have h45 : ENNReal.ofReal 0.4 + ENNReal.ofReal 0.5 =
          ENNReal.ofReal 0.3 + ENNReal.ofReal 0.6 := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      rw [add_assoc, ← add_mul, h45, add_mul, ← add_assoc]
    · rw [Measure.snd, map_finiteProbMeasure pts _ measurable_snd,
        thetaSlice_def, map_finiteProbMeasure y _ (measurable_sliceProj θ)]
      ext B hB
      rw [finiteProbMeasure_apply _ _ hB, finiteProbMeasure_apply _ _ hB,
        Fin.sum_univ_three, Fin.sum_univ_three]
      change ENNReal.ofReal 0.1 * B.indicator 1 (sliceProj θ (y 0)) +
          ENNReal.ofReal 0.4 * B.indicator 1 (sliceProj θ (y 0)) +
          ENNReal.ofReal 0.5 * B.indicator 1 (sliceProj θ (y 1)) =
        ENNReal.ofReal 0.5 * B.indicator 1 (sliceProj θ (y 0)) +
          ENNReal.ofReal 0.3 * B.indicator 1 (sliceProj θ (y 1)) +
          ENNReal.ofReal 0.2 * B.indicator 1 (sliceProj θ (y 2))
      rw [← hy.2]
      have h14 : ENNReal.ofReal 0.1 + ENNReal.ofReal 0.4 = ENNReal.ofReal 0.5 := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      have h32 : ENNReal.ofReal 0.5 = ENNReal.ofReal 0.3 + ENNReal.ofReal 0.2 := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      rw [← add_mul, h14, add_assoc, ← add_mul, ← h32]
  have hmono : Monotone pts := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact le_rfl
    · exact ⟨hx.1.le, le_rfl⟩
    · exact ⟨hx.1.le, hy.1.le⟩
    · contradiction
    · exact le_rfl
    · exact ⟨le_rfl, hy.1.le⟩
    · contradiction
    · contradiction
    · exact le_rfl
  have hchain : IsChain (· ≤ ·) (range pts) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact (le_total i j).imp (fun h ↦ hmono h) (fun h ↦ hmono h)
  have hnull : π (range pts)ᶜ = 0 := by
    rw [finiteProbMeasure_apply _ _ (Set.finite_range pts).measurableSet.compl]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [mem_range_self i]
  rw [oneDimOptPlan_def]
  exact (Measure.eq_quantileCoupling_of_isChain hcoup hchain hnull).symm

/-- For distinct three-particle configurations $x_0, x_1, x_2$ and $y_0, y_1, y_2$ with weights
$(0.1, 0.3, 0.6)$ and $(0.5, 0.3, 0.2)$ and overlapping projections
$\theta \cdot x_0 < \theta \cdot x_1 = \theta \cdot x_2$ and
$\theta \cdot y_0 < \theta \cdot y_1 = \theta \cdot y_2$, the lifted plan
$\gamma_\theta^{\mu^1, \mu^2}$ decomposes into the seven-arrow coupling with weights
$(0.1, 0.4/3, 0.1, 0.2/3, 0.8/3, 0.2, 0.4/3)$. -/
theorem figure1b_liftedPlan {d : ℕ} (θ : UnitSphere d)
    {x y : Fin 3 → EuclideanVec d}
    (hx_inj : Function.Injective x) (hy_inj : Function.Injective y)
    (hx : sliceProj θ (x 0) < sliceProj θ (x 1) ∧ sliceProj θ (x 1) = sliceProj θ (x 2))
    (hy : sliceProj θ (y 0) < sliceProj θ (y 1) ∧ sliceProj θ (y 1) = sliceProj θ (y 2)) :
    liftedPlan θ (finiteProbMeasure x ![0.1, 0.3, 0.6])
        (finiteProbMeasure y ![0.5, 0.3, 0.2]) =
      finiteProbMeasure
        ![(x 0, y 0), (x 1, y 0), (x 1, y 1), (x 1, y 2),
          (x 2, y 0), (x 2, y 1), (x 2, y 2)]
        ![0.1, 0.4 / 3, 0.1, 0.2 / 3, 0.8 / 3, 0.2, 0.4 / 3] := by
  let wx : Fin 3 → ℝ := ![0.1, 0.3, 0.6]
  let wy : Fin 3 → ℝ := ![0.5, 0.3, 0.2]
  have hwx : IsWeightVec wx :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [wx], by simp [wx, Fin.sum_univ_three]; norm_num⟩
  have hwy : IsWeightVec wy :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [wy], by simp [wy, Fin.sum_univ_three]; norm_num⟩
  let μ₁ := finiteProbMeasure x wx
  let μ₂ := finiteProbMeasure y wy
  have hμ₁ : IsDiscreteProbMeasure μ₁ :=
    (isFiniteDiscreteProbMeasure_finiteProbMeasure x hwx).isDiscreteProbMeasure
  have hμ₂ : IsDiscreteProbMeasure μ₂ :=
    (isFiniteDiscreteProbMeasure_finiteProbMeasure y hwy).isDiscreteProbMeasure
  have hatom : ∀ (z : Fin 3 → EuclideanVec d) (w : Fin 3 → ℝ),
      Function.Injective z → IsWeightVec w → ∀ i : Fin 3,
        atomMass (finiteProbMeasure z w) (z i) = w i := by
    intro z w hinj hw i
    rw [atomMass_def, Measure.real, finiteProbMeasure_apply _ _ (measurableSet_singleton (z i)),
      Finset.sum_eq_single i]
    · simp [ENNReal.toReal_ofReal (hw.nonneg i)]
    · intro j _ hji
      simp [hinj.ne hji]
    · intro h
      exact False.elim (h (Finset.mem_univ i))
  have hslice := figure1b_overlapping_thetaSlice θ x y hx hy
  have hfib_x : ∀ i : Fin 3, fiberMass θ μ₁ (x i) = ![0.1, 0.9, 0.9] i := by
    intro i; fin_cases i
    · change fiberMass θ μ₁ (x 0) = 0.1
      rw [hμ₁.fiberMass_eq_thetaSlice_real θ (x 0)]; exact hslice.1
    · change fiberMass θ μ₁ (x 1) = 0.9
      rw [hμ₁.fiberMass_eq_thetaSlice_real θ (x 1)]; exact hslice.2.1
    · change fiberMass θ μ₁ (x 2) = 0.9
      rw [hμ₁.fiberMass_eq_thetaSlice_real θ (x 2), ← hx.2]; exact hslice.2.1
  have hfib_y : ∀ j : Fin 3, fiberMass θ μ₂ (y j) = 0.5 := by
    intro j; fin_cases j
    · change fiberMass θ μ₂ (y 0) = 0.5
      rw [hμ₂.fiberMass_eq_thetaSlice_real θ (y 0)]; exact hslice.2.2.1
    · change fiberMass θ μ₂ (y 1) = 0.5
      rw [hμ₂.fiberMass_eq_thetaSlice_real θ (y 1)]; exact hslice.2.2.2
    · change fiberMass θ μ₂ (y 2) = 0.5
      rw [hμ₂.fiberMass_eq_thetaSlice_real θ (y 2), ← hy.2]; exact hslice.2.2.2
  have h1d := figure1b_oneDimOptPlan θ x y hx hy
  let pts₁d : Fin 3 → ℝ × ℝ :=
    ![(sliceProj θ (x 0), sliceProj θ (y 0)),
      (sliceProj θ (x 1), sliceProj θ (y 0)),
      (sliceProj θ (x 1), sliceProj θ (y 1))]
  let w₁d : Fin 3 → ℝ := ![0.1, 0.4, 0.5]
  have hw₁d : ∀ i : Fin 3, 0 ≤ w₁d i := fun i ↦ by fin_cases i <;> norm_num [w₁d]
  have h1d_eval : ∀ u v : ℝ, (oneDimOptPlan θ μ₁ μ₂).real {(u, v)} =
      (if (sliceProj θ (x 0), sliceProj θ (y 0)) = (u, v) then 0.1 else 0) +
        (if (sliceProj θ (x 1), sliceProj θ (y 0)) = (u, v) then 0.4 else 0) +
        (if (sliceProj θ (x 1), sliceProj θ (y 1)) = (u, v) then 0.5 else 0) := by
    intro u v
    change (oneDimOptPlan θ (finiteProbMeasure x ![0.1, 0.3, 0.6])
      (finiteProbMeasure y ![0.5, 0.3, 0.2])).real {(u, v)} = _
    rw [h1d, show finiteProbMeasure
        ![(sliceProj θ (x 0), sliceProj θ (y 0)),
          (sliceProj θ (x 1), sliceProj θ (y 0)),
          (sliceProj θ (x 1), sliceProj θ (y 1))] ![0.1, 0.4, 0.5] =
        finiteProbMeasure pts₁d w₁d from rfl,
      Measure.real, finiteProbMeasure_apply _ _ (measurableSet_singleton (u, v))]
    have hsum : (∑ i : Fin 3, ENNReal.ofReal (w₁d i) *
        ({(u, v)} : Set (ℝ × ℝ)).indicator 1 (pts₁d i)) =
        ENNReal.ofReal (∑ i : Fin 3, if pts₁d i = (u, v) then w₁d i else 0) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by split_ifs <;> [exact hw₁d i; norm_num]]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hp : pts₁d i = (u, v) <;> simp [hp]
    rw [hsum, ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ by
      split_ifs <;> [exact hw₁d i; norm_num]), Fin.sum_univ_three]
    rfl
  let wMat : Fin 3 → Fin 3 → ℝ := fun i ↦
    if i = 0 then ![0.1, 0, 0] else if i = 1 then ![0.4 / 3, 0.1, 0.2 / 3]
    else ![0.8 / 3, 0.2, 0.4 / 3]
  have hlw : ∀ i j : Fin 3, liftedWeight θ μ₁ μ₂ (x i) (y j) = wMat i j := by
    intro i j
    rw [liftedWeight_eq_uncond, hatom x wx hx_inj hwx i, hatom y wy hy_inj hwy j,
      hfib_x i, hfib_y j, h1d_eval]
    fin_cases i <;> fin_cases j <;>
      dsimp only [wx, wy, wMat, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ] <;>
      simp only [← hx.2, ← hy.2, Prod.mk.injEq, hx.1.ne, hx.1.ne', hy.1.ne, hy.1.ne',
        Fin.one_eq_zero_iff, Fin.reduceEq, ↓reduceIte] <;>
      norm_num
  let emb : Fin 3 × Fin 3 ↪ EuclideanVec d × EuclideanVec d :=
    ⟨fun ij ↦ (x ij.1, y ij.2), fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h ↦
      Prod.ext (hx_inj (Prod.mk.inj h).1) (hy_inj (Prod.mk.inj h).2)⟩
  change liftedPlan θ μ₁ μ₂ = _
  ext B hB
  rw [liftedPlan_eq_sum_prod, Measure.sum_apply _ hB,
    tsum_eq_sum (s := Finset.univ.map emb)]
  · rw [Finset.sum_map, Fintype.sum_prod_type]
    trans (∑ i : Fin 3, ∑ j : Fin 3, ENNReal.ofReal (wMat i j) * B.indicator 1 (x i, y j))
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      change (ENNReal.ofReal (liftedWeight θ μ₁ μ₂ (x i) (y j)) •
        Measure.dirac (x i, y j)) B = _
      rw [smul_apply, Measure.dirac_apply' _ hB, smul_eq_mul, hlw i j]
    · rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
        finiteProbMeasure_apply _ _ hB]
      iterate 7 rw [Fin.sum_univ_succ]
      rw [Fin.sum_univ_zero, add_zero]
      have hw01 : wMat 0 1 = 0 := rfl
      have hw02 : wMat 0 2 = 0 := rfl
      rw [hw01, hw02, ENNReal.ofReal_zero, zero_mul, zero_mul, add_zero, add_zero]
      simp only [add_assoc]
      rfl
  · intro z hz
    have hnot : ¬(atomMass μ₁ z.1 ≠ 0 ∧ atomMass μ₂ z.2 ≠ 0) := by
      rintro ⟨hz₁, hz₂⟩
      have hx_ex : ∃ i : Fin 3, x i = z.1 := by
        by_contra hall
        push Not at hall
        have h0 : μ₁ {z.1} = 0 := by
          rw [finiteProbMeasure_apply _ _ (measurableSet_singleton z.1)]
          exact Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
        exact hz₁ (by simp [atomMass_def, Measure.real, h0])
      have hy_ex : ∃ j : Fin 3, y j = z.2 := by
        by_contra hall
        push Not at hall
        have h0 : μ₂ {z.2} = 0 := by
          rw [finiteProbMeasure_apply _ _ (measurableSet_singleton z.2)]
          exact Finset.sum_eq_zero fun j _ ↦ by simp [hall j]
        exact hz₂ (by simp [atomMass_def, Measure.real, h0])
      obtain ⟨i, hi⟩ := hx_ex
      obtain ⟨j, hj⟩ := hy_ex
      exact hz (Finset.mem_map.2 ⟨(i, j), Finset.mem_univ _, Prod.ext hi hj⟩)
    have hlw0 : liftedWeight θ μ₁ μ₂ z.1 z.2 = 0 := by
      rw [liftedWeight_def, ite_eq_right_iff]; intro h; exact (hnot h).elim
    change (ENNReal.ofReal (liftedWeight θ μ₁ μ₂ z.1 z.2) • Measure.dirac z) B = 0
    rw [hlw0, ENNReal.ofReal_zero, zero_smul]
    rfl

/-! ### 3. Finite-slice Gibbs weights, displacement interpolation, and LOT embedding -/

/-- Normalized discrete Gibbs slice weights
$\sigma_\tau(\theta^\ell) = e^{-\tau \mathcal{D}_p^p(\mu^1, \mu^2; \theta^\ell)} /
\sum_{\ell'=1}^L e^{-\tau \mathcal{D}_p^p(\mu^1, \mu^2; \theta^{\ell'})}$ over $L$ unit directions
$\theta^1, \dots, \theta^L \in \mathbb{S}^{d-1}$. -/
def discreteTempWeights {d L : ℕ} (p τ : ℝ)
    (μ₁ μ₂ : Measure (EuclideanVec d)) (θs : Fin L → UnitSphere d) (ℓ : Fin L) : ℝ :=
  Real.exp (-τ * sliceEstDist p (θs ℓ) μ₁ μ₂ ^ p) /
    ∑ ℓ' : Fin L, Real.exp (-τ * sliceEstDist p (θs ℓ') μ₁ μ₂ ^ p)

theorem discreteTempWeights_def {d L : ℕ} (p τ : ℝ)
    (μ₁ μ₂ : Measure (EuclideanVec d)) (θs : Fin L → UnitSphere d) (ℓ : Fin L) :
    discreteTempWeights p τ μ₁ μ₂ θs ℓ =
      Real.exp (-τ * sliceEstDist p (θs ℓ) μ₁ μ₂ ^ p) /
        ∑ ℓ' : Fin L, Real.exp (-τ * sliceEstDist p (θs ℓ') μ₁ μ₂ ^ p) := by
  rw [discreteTempWeights]

/-- For $L \ge 1$, `discreteTempWeights p τ μ₁ μ₂ θs` is a probability weight vector on `Fin L`. -/
theorem isWeightVec_discreteTempWeights {d L : ℕ} [NeZero L] (p τ : ℝ)
    (μ₁ μ₂ : Measure (EuclideanVec d)) (θs : Fin L → UnitSphere d) :
    IsWeightVec (discreteTempWeights p τ μ₁ μ₂ θs) := by
  have hpos : 0 < ∑ ℓ' : Fin L, Real.exp (-τ * sliceEstDist p (θs ℓ') μ₁ μ₂ ^ p) :=
    Finset.sum_pos (fun ℓ' _ ↦ Real.exp_pos _) ⟨⟨0, NeZero.pos L⟩, Finset.mem_univ _⟩
  refine ⟨fun ℓ ↦ div_nonneg (Real.exp_pos _).le hpos.le, ?_⟩
  simp only [discreteTempWeights_def, ← Finset.sum_div]
  exact div_self hpos.ne'

/-- Displacement interpolation pushforward $((1 - t)x + t y)_\# \gamma$ of a transport plan
$\gamma$ along the convex-combination map $(x, y) \mapsto (1 - t)x + t y$. -/
def planInterpolation {d : ℕ} (t : ℝ)
    (γ : Measure (EuclideanVec d × EuclideanVec d)) : Measure (EuclideanVec d) :=
  γ.map (fun z ↦ (1 - t) • z.1 + t • z.2)

theorem planInterpolation_def {d : ℕ} (t : ℝ)
    (γ : Measure (EuclideanVec d × EuclideanVec d)) :
    planInterpolation t γ = γ.map (fun z ↦ (1 - t) • z.1 + t • z.2) := by
  rw [planInterpolation]

/-- Displacement interpolation of any probability measure $\gamma$ on $\mathbb{R}^d \times
\mathbb{R}^d$ is a probability measure on $\mathbb{R}^d$. -/
theorem isProbabilityMeasure_planInterpolation {d : ℕ} (t : ℝ)
    (γ : Measure (EuclideanVec d × EuclideanVec d)) [IsProbabilityMeasure γ] :
    IsProbabilityMeasure (planInterpolation t γ) := by
  have hcont : Continuous (fun z : EuclideanVec d × EuclideanVec d ↦ (1 - t) • z.1 + t • z.2) :=
    (continuous_fst.const_smul (1 - t)).add (continuous_snd.const_smul t)
  refine ⟨?_⟩
  rw [planInterpolation_def, Measure.map_apply hcont.measurable MeasurableSet.univ,
    preimage_univ, measure_univ]

/-- At $t = 0$, displacement interpolation of any coupling $\gamma \in \Gamma(\mu^1, \mu^2)$
recovers the first marginal $\mu^1$. -/
theorem planInterpolation_zero {d : ℕ}
    {γ : Measure (EuclideanVec d × EuclideanVec d)} {μ₁ μ₂ : Measure (EuclideanVec d)}
    (hγ : TauCeti.IsCoupling γ μ₁ μ₂) :
    planInterpolation 0 γ = μ₁ := by
  have heq : (fun z : EuclideanVec d × EuclideanVec d ↦ (1 - (0 : ℝ)) • z.1 + (0 : ℝ) • z.2) =
      Prod.fst := by
    ext ⟨x, y⟩ i
    simp
  rw [planInterpolation_def, heq]
  exact hγ.measurePreserving_fst.map_eq

/-- At $t = 1$, displacement interpolation of any coupling $\gamma \in \Gamma(\mu^1, \mu^2)$
recovers the second marginal $\mu^2$. -/
theorem planInterpolation_one {d : ℕ}
    {γ : Measure (EuclideanVec d × EuclideanVec d)} {μ₁ μ₂ : Measure (EuclideanVec d)}
    (hγ : TauCeti.IsCoupling γ μ₁ μ₂) :
    planInterpolation 1 γ = μ₂ := by
  have heq : (fun z : EuclideanVec d × EuclideanVec d ↦ (1 - (1 : ℝ)) • z.1 + (1 : ℝ) • z.2) =
      Prod.snd := by
    ext ⟨x, y⟩ i
    simp
  rw [planInterpolation_def, heq]
  exact hγ.measurePreserving_snd.map_eq

/-- Barycentric projection $b_i(\gamma) := \alpha_i^{-1} \sum_{j=1}^M \gamma_{ij} y_j$ of a
discrete transport plan matrix $\gamma_{ij}$ with reference weights $\alpha_i$ and target locations
$y_j$. -/
def barycentricProjection {d N M : ℕ} (α : Fin N → ℝ) (y : Fin M → EuclideanVec d)
    (γ_mat : Fin N → Fin M → ℝ) (i : Fin N) : EuclideanVec d :=
  (α i)⁻¹ • ∑ j : Fin M, γ_mat i j • y j

theorem barycentricProjection_def {d N M : ℕ} (α : Fin N → ℝ) (y : Fin M → EuclideanVec d)
    (γ_mat : Fin N → Fin M → ℝ) (i : Fin N) :
    barycentricProjection α y γ_mat i = (α i)⁻¹ • ∑ j : Fin M, γ_mat i j • y j := by
  rw [barycentricProjection]

/-- Linear Optimal Transportation (LOT) transport-based embedding
$[\phi(\mu)]_i := b_i(\gamma) - x_i$ relative to reference particles $x_i$. -/
def lotEmbedding {d N M : ℕ} (x : Fin N → EuclideanVec d) (α : Fin N → ℝ)
    (y : Fin M → EuclideanVec d) (γ_mat : Fin N → Fin M → ℝ) (i : Fin N) : EuclideanVec d :=
  barycentricProjection α y γ_mat i - x i

theorem lotEmbedding_def {d N M : ℕ} (x : Fin N → EuclideanVec d) (α : Fin N → ℝ)
    (y : Fin M → EuclideanVec d) (γ_mat : Fin N → Fin M → ℝ) (i : Fin N) :
    lotEmbedding x α y γ_mat i = barycentricProjection α y γ_mat i - x i := by
  rw [lotEmbedding]

/-- Center-of-mass conservation for the barycentric projection: when $\alpha_i \ne 0$ for all $i$
and $\sum_i \gamma_{ij} = \beta_j$, the $\alpha$-weighted sum of barycentric projections equals the
target mean $\sum_j \beta_j y_j$. -/
theorem sum_smul_barycentricProjection {d N M : ℕ} {α : Fin N → ℝ} {β : Fin M → ℝ}
    (y : Fin M → EuclideanVec d) (γ_mat : Fin N → Fin M → ℝ)
    (hα : ∀ i, α i ≠ 0) (hcol : ∀ j, ∑ i : Fin N, γ_mat i j = β j) :
    ∑ i : Fin N, α i • barycentricProjection α y γ_mat i = ∑ j : Fin M, β j • y j := by
  have hcancel : ∀ i : Fin N,
      α i • barycentricProjection α y γ_mat i = ∑ j : Fin M, γ_mat i j • y j := fun i ↦ by
    rw [barycentricProjection_def, smul_smul, mul_inv_cancel₀ (hα i), one_smul]
  simp_rw [hcancel]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul, hcol j]

end Papers.arxiv_2410_12176
