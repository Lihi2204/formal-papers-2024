module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaja Gruntkowska, Alexander Tyurin, Peter
   Richtárik, "Improving the Worst-Case Bidirectional Communication Complexity for Nonconvex
   Distributed Optimization under Function Similarity", arXiv:2402.06412,
   https://arxiv.org/abs/2402.06412. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2402_06412/README.md.
-/

public import PaperLib.Optimization.Compression.RandK
public import PaperLib.Optimization.Compression.TopK
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2402_06412.StochasticExecution
import PaperLib.Optimization.FirstOrder.ConvexSmoothDescent
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Cauchy
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.Uniform.Action

/-!
# Concrete Compressors, Homogeneous Quadratics, and Compression Family Separations

This module formalizes concrete sparsifiers (`PermK` for $d = q n$ and $1 \le d \le n$, `RandK`,
`SameRandK`, independent `RandK`, and `TopK` backed by `PaperLib.Optimization.Compression`),
the deterministic gradient-descent reduction of `MARINA-P` on homogeneous quadratics under
exact-average compressors, Cauchy first-moment non-integrability together with a symmetric
heavy-tailed ($L^1 \setminus L^2$) compressor family proving
$\mathbb{P}(0) \not\subseteq \bigcup_{A, B} \mathbb{U}(A, B)$, unbiased-to-correlated variance
laws, concrete $(\omega, \theta)$ memberships, and biased rescaling under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_06412.permKMeasure`, `Papers.arxiv_2402_06412.randKMeasure`,
  `Papers.arxiv_2402_06412.indepRandKMeasure`, `Papers.arxiv_2402_06412.RandKSubSpace`,
  `Papers.arxiv_2402_06412.randKSubMeasure`,
  `Papers.arxiv_2402_06412.map_subtypeVal_randKSubMeasure`,
  `Papers.arxiv_2402_06412.indepRandKSubMeasure`
* `Papers.arxiv_2402_06412.permK`, `Papers.arxiv_2402_06412.permK_isSparseCompressor`,
  `Papers.arxiv_2402_06412.permK_avgVec`, `Papers.arxiv_2402_06412.permKSmall`,
  `Papers.arxiv_2402_06412.permKSmall_isSparseCompressor`,
  `Papers.arxiv_2402_06412.permKSmall_avgVec`, `Papers.arxiv_2402_06412.randK`,
  `Papers.arxiv_2402_06412.sameRandK`, `Papers.arxiv_2402_06412.indepRandK`,
  `Papers.arxiv_2402_06412.randKSub`, `Papers.arxiv_2402_06412.randKSub_isSparseCompressor`,
  `Papers.arxiv_2402_06412.sameRandKSub`,
  `Papers.arxiv_2402_06412.sameRandKSub_isSparseCompressor`,
  `Papers.arxiv_2402_06412.indepRandKSub`,
  `Papers.arxiv_2402_06412.indepRandKSub_isSparseCompressor`,
  `Papers.arxiv_2402_06412.topKVec`, `Papers.arxiv_2402_06412.topK`,
  `Papers.arxiv_2402_06412.topK_isSparseCompressor`,
  `Papers.arxiv_2402_06412.topK_isBiasedCompressor`
* `Papers.arxiv_2402_06412.HasExactAvg`, `Papers.arxiv_2402_06412.gdIter`,
  `Papers.arxiv_2402_06412.marinaPRun_homog_quad_eq_gd`,
  `Papers.arxiv_2402_06412.marinaPRun_homog_quad_rate`,
  `Papers.arxiv_2402_06412.marinaPRun_homog_quad_permK_commCost`
* `Papers.arxiv_2402_06412.cauchyProdMeasure`,
  `Papers.arxiv_2402_06412.not_isCorrelatedCompressorFamily_cauchyExample`,
  `Papers.arxiv_2402_06412.heavyTailCompressor`,
  `Papers.arxiv_2402_06412.heavyTailCompressor_isCorrelatedCompressorFamily_zero`,
  `Papers.arxiv_2402_06412.not_isABCompressorFamily_heavyTailCompressor`,
  `Papers.arxiv_2402_06412.exists_correlated_zero_not_ab`
* `Papers.arxiv_2402_06412.lemma_theta_same`, `Papers.arxiv_2402_06412.lemma_theta_indep`,
  `Papers.arxiv_2402_06412.sameRandK_mem_U_and_P`,
  `Papers.arxiv_2402_06412.indepRandK_mem_U_and_P`,
  `Papers.arxiv_2402_06412.randKSub_isUnbiasedCompressor`,
  `Papers.arxiv_2402_06412.sameRandKSub_mem_U_and_P`,
  `Papers.arxiv_2402_06412.indepRandKSub_mem_U_and_P`,
  `Papers.arxiv_2402_06412.permK_mem_U_and_P`,
  `Papers.arxiv_2402_06412.permKSmall_mem_U_and_P`,
  `Papers.arxiv_2402_06412.IsUnbiasedCompressor.smul_inv_add_one_isBiasedCompressor`

## Source correspondence

* `arXiv:2402.06412` (`neurips_2024.tex`): `\label{sec:permk}`, `\label{def:biased_compression}`.

## Formalization notes

* In `\label{sec:3compr}` (Example A.4, lines 683–696), standard Cauchy noise $\zeta_u$
  (`ProbabilityTheory.cauchyMeasure 0 1`) is not Lebesgue integrable
  (`TauCeti.Probability.not_integrable_id_cauchyMeasure`), so $\mathbb{E}[\mathcal{C}_i(u)] = u$ in
  `\label{def:corr_compr}` fails (`not_isCorrelatedCompressorFamily_cauchyExample`). Replacing
  $\zeta_u$ by i.i.d. symmetric $L^1 \setminus L^2$ noise restores unbiasedness and proves
  $\mathbb{P}(0) \not\subseteq \bigcup_{A, B} \mathbb{U}(A, B)$.
-/

public section

namespace Papers.arxiv_2402_06412

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset InnerProductSpace RealInnerProductSpace

/-! ### 1. Finite uniform probability spaces and discrete measurability helpers -/

/-- Scoped discrete measurable-space structure on permutation groups `Equiv.Perm α`. -/
scoped instance instMeasurableSpacePerm (α : Type*) : MeasurableSpace (Equiv.Perm α) := ⊤

/-- Scoped discrete measurable-space witness on `Equiv.Perm α`. -/
scoped instance instDiscreteMeasurableSpacePerm (α : Type*) :
    DiscreteMeasurableSpace (Equiv.Perm α) := ⟨fun _ ↦ trivial⟩

private lemma measurable_uncurry_of_finite {Ω α E : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [MeasurableSpace α] [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {F : Ω → α → E} (hF : ∀ ω, Measurable (F ω)) : Measurable (Function.uncurry F) := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  have heq : Function.uncurry F = fun p : Ω × α ↦
      ∑ ω : Ω, (({ω} : Set Ω) ×ˢ (Set.univ : Set α)).indicator (fun q : Ω × α ↦ F ω q.2) p := by
    ext ⟨ω₀, x⟩; simp only [Function.uncurry_apply_pair]; rw [Finset.sum_eq_single ω₀]
    · simp
    · intro ω _ hne; simp [hne.symm]
    · intro hmem; exact absurd (Finset.mem_univ ω₀) hmem
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun ω _ ↦
    ((hF ω).comp measurable_snd).indicator ((measurableSet_singleton ω).prod MeasurableSet.univ)
private lemma measurable_smul_sum_single {d : ℕ} (c : ℝ) (S : Finset (Fin d)) :
    Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      c • ∑ j ∈ S, x j • EuclideanSpace.single j (1 : ℝ)) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    c • ∑ j ∈ S, (EuclideanSpace.proj j).smulRight (EuclideanSpace.single j (1 : ℝ))
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
      c • ∑ j ∈ S, x j • EuclideanSpace.single j (1 : ℝ)) = L := by
    ext x m; simp [L, ContinuousLinearMap.smulRight_apply]
  exact heq ▸ L.measurable
private lemma uniformOn_univ_eq_smul_count {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] :
    ProbabilityTheory.uniformOn (Set.univ : Set Ω) =
      ((Fintype.card Ω : ℝ≥0∞)⁻¹) • Measure.count := by
  ext s hs; rw [ProbabilityTheory.uniformOn_univ, smul_apply, smul_eq_mul, ENNReal.div_eq_inv_mul]
private lemma memLp_two_uniformOn_univ {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {d : ℕ} (f : Ω → EuclideanSpace ℝ (Fin d)) :
    MemLp f 2 (ProbabilityTheory.uniformOn (Set.univ : Set Ω)) := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  refine (memLp_two_iff_integrable_sq_norm (measurable_of_countable f).aestronglyMeasurable).mpr ?_
  rw [← Finset.coe_univ]; exact Finset.integrable_uniformOn_finset Finset.univ _
private lemma filter_val_lt_eq_map {d K : ℕ} (hKd : K ≤ d) :
    Finset.univ.filter (fun j : Fin d ↦ j.1 < K) = (Finset.univ : Finset (Fin K)).map
      ⟨fun r ↦ ⟨r.1, r.2.trans_le hKd⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.2⟩
private lemma sum_coord_single {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ∑ k : Fin d, x k • EuclideanSpace.single k (1 : ℝ) = x := by ext m; simp [Pi.single_apply]
private lemma sum_sq_apply_eq_norm_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ∑ k : Fin d, (x k) ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
private lemma norm_sq_sum_single_finset {d : ℕ} (S : Finset (Fin d)) (a : Fin d → ℝ) :
    ‖∑ k ∈ S, a k • EuclideanSpace.single k (1 : ℝ)‖ ^ 2 = ∑ k ∈ S, (a k) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hcoord : ∀ m : Fin d, ‖(∑ k ∈ S, a k • EuclideanSpace.single k (1 : ℝ)) m‖ ^ 2 =
      if m ∈ S then (a m) ^ 2 else 0 := fun m ↦ by
    split_ifs with hm <;> simp [Pi.single_apply, hm, Real.norm_eq_abs, sq_abs]
  simp_rw [hcoord]; rw [Finset.sum_ite_mem, Finset.univ_inter]
private lemma card_support_sum_single_le {d : ℕ} (S : Finset (Fin d)) (c : ℝ) (f : Fin d → ℝ) :
    #(Finset.univ.filter fun m : Fin d ↦
      (c • ∑ k ∈ S, f k • EuclideanSpace.single k (1 : ℝ)) m ≠ 0) ≤ #S :=
  Finset.card_le_card fun m hm ↦ by
    by_contra hnot; refine (Finset.mem_filter.mp hm).2 ?_
    simp only [PiLp.smul_apply, smul_eq_mul, mul_eq_zero]; right; simp [Pi.single_apply, hnot]

/-- Uniform probability measure on `Equiv.Perm (Fin d)`. -/
noncomputable def permKMeasure (d : ℕ) : Measure (Equiv.Perm (Fin d)) :=
  ProbabilityTheory.uniformOn Set.univ
theorem permKMeasure_def (d : ℕ) :
    permKMeasure d = ProbabilityTheory.uniformOn (Set.univ : Set (Equiv.Perm (Fin d))) := by
  unfold permKMeasure; rfl

/-- `permKMeasure d` is a probability measure for every dimension `d : ℕ`. -/
instance instIsProbabilityMeasurePermKMeasure (d : ℕ) :
    IsProbabilityMeasure (permKMeasure d) := by
  rw [permKMeasure_def]
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- Representation of `permKMeasure d` as normalized counting measure `(d!)⁻¹ • Measure.count`. -/
theorem permKMeasure_eq_smul_count (d : ℕ) :
    permKMeasure d = ((Fintype.card (Equiv.Perm (Fin d)) : ℝ≥0∞)⁻¹) • Measure.count := by
  rw [permKMeasure_def, uniformOn_univ_eq_smul_count]
private lemma integral_permKMeasure_apply {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (idx : Fin d) (φ : Fin d → E) :
    ∫ π, φ (π idx) ∂permKMeasure d = (d : ℝ)⁻¹ • ∑ k : Fin d, φ k := by
  let _ : MulAction.IsPretransitive (Equiv.Perm (Fin d)) (Fin d) :=
    ⟨fun a b ↦ ⟨Equiv.swap a b, Equiv.swap_apply_left a b⟩⟩
  have hmap : (permKMeasure d).map (fun π : Equiv.Perm (Fin d) ↦ π idx) =
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin d)) := by
    rw [permKMeasure_def]
    exact TauCeti.Probability.map_smul_uniformOn_univ (G := Equiv.Perm (Fin d)) idx
  have hm : Measurable (fun π : Equiv.Perm (Fin d) ↦ π idx) := measurable_of_countable _
  have hφ : AEStronglyMeasurable φ (ProbabilityTheory.uniformOn (Set.univ : Set (Fin d))) :=
    (measurable_of_countable φ).aestronglyMeasurable
  rw [← integral_map hm.aemeasurable (by rw [hmap]; exact hφ), hmap,
    TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin]

/-- Uniform probability measure on `K`-element coordinate subsets of `Fin d`, backed by
`Optimization.randKMeasure`. -/
noncomputable def randKMeasure {d K : ℕ} (hKd : K ≤ d) : Measure (Finset (Fin d)) :=
  Optimization.randKMeasure (Fin d) (k := K) (by simpa [Fintype.card_fin] using hKd)

theorem randKMeasure_def {d K : ℕ} (hKd : K ≤ d) :
    randKMeasure hKd =
      Optimization.randKMeasure (Fin d) (k := K) (by simpa [Fintype.card_fin] using hKd) := by
  unfold randKMeasure; rfl

/-- `randKMeasure hKd` is a probability measure whenever `K ≤ d`. -/
instance instIsProbabilityMeasureRandKMeasure {d K : ℕ} (hKd : K ≤ d) :
    IsProbabilityMeasure (randKMeasure hKd) := by
  rw [randKMeasure_def]; infer_instance

/-- Uniform product measure on `n` independent `K`-subset draws `Fin n → Finset (Fin d)`. -/
noncomputable def indepRandKMeasure (n : ℕ) {d K : ℕ} (hKd : K ≤ d) :
    Measure (Fin n → Finset (Fin d)) :=
  Measure.pi (fun _ : Fin n ↦ randKMeasure hKd)

theorem indepRandKMeasure_def (n : ℕ) {d K : ℕ} (hKd : K ≤ d) :
    indepRandKMeasure n hKd = Measure.pi (fun _ : Fin n ↦ randKMeasure hKd) := by
  unfold indepRandKMeasure; rfl

/-- `indepRandKMeasure n hKd` is a probability measure whenever `K ≤ d`. -/
instance instIsProbabilityMeasureIndepRandKMeasure (n : ℕ) {d K : ℕ} (hKd : K ≤ d) :
    IsProbabilityMeasure (indepRandKMeasure n hKd) := by
  rw [indepRandKMeasure_def]; infer_instance

/-- Subtype of exact `K`-element coordinate subsets of `Fin d`. -/
abbrev RandKSubSpace (d K : ℕ) : Type := {S : Finset (Fin d) // #S = K}

/-- Uniform probability measure on exact `K`-element coordinate subsets `RandKSubSpace d K`. -/
noncomputable def randKSubMeasure {d K : ℕ} (_hKd : K ≤ d) : Measure (RandKSubSpace d K) :=
  ProbabilityTheory.uniformOn Set.univ
theorem randKSubMeasure_def {d K : ℕ} (hKd : K ≤ d) :
    randKSubMeasure hKd = ProbabilityTheory.uniformOn (Set.univ : Set (RandKSubSpace d K)) := by
  unfold randKSubMeasure; rfl
/-- `randKSubMeasure hKd` is a probability measure whenever `K ≤ d`. -/
instance instIsProbabilityMeasureRandKSubMeasure {d K : ℕ} (hKd : K ≤ d) :
    IsProbabilityMeasure (randKSubMeasure hKd) := by
  rw [randKSubMeasure_def]
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ
    ⟨⟨Finset.univ.filter fun j : Fin d ↦ j.1 < K, by
      rw [filter_val_lt_eq_map hKd, Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩,
      Set.mem_univ _⟩
private lemma card_randKSubSpace (d K : ℕ) :
    Fintype.card (RandKSubSpace d K) = Nat.choose d K := by
  let e : RandKSubSpace d K ≃ ↥((Finset.univ : Finset (Fin d)).powersetCard K) :=
    ⟨fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S.1, S.2⟩⟩,
      fun T ↦ ⟨T.1, (Finset.mem_powersetCard.mp T.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]
/-- Pushing forward `randKSubMeasure hKd` along `Subtype.val` recovers `randKMeasure hKd`. -/
theorem map_subtypeVal_randKSubMeasure {d K : ℕ} (hKd : K ≤ d) :
    Measure.map Subtype.val (randKSubMeasure hKd) = randKMeasure hKd := by
  refine (Measure.ext_iff_singleton).mpr fun S ↦ ?_
  rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton S),
    randKMeasure_def, Optimization.randKMeasure_def]
  have hKd' : K ≤ Fintype.card (Fin d) := by simpa [Fintype.card_fin] using hKd
  by_cases hS : S ∈ (Finset.univ : Finset (Fin d)).powersetCard K
  · have hpre : (Subtype.val : RandKSubSpace d K → Finset (Fin d)) ⁻¹' {S} =
        ({⟨S, (Finset.mem_powersetCard.mp hS).2⟩} : Set (RandKSubSpace d K)) := by
      ext T; simp [Subtype.ext_iff]
    rw [hpre, randKSubMeasure_def, uniformOn_univ_eq_smul_count, smul_apply, smul_eq_mul,
      Measure.count_singleton, mul_one, card_randKSubSpace,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton S),
      Optimization.randKPMF_apply_of_mem hKd' hS, Fintype.card_fin]
  · have hpre : (Subtype.val : RandKSubSpace d K → Finset (Fin d)) ⁻¹' {S} = ∅ := by
      ext T; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun hT ↦ hS (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hT ▸ T.2⟩)
    rw [hpre, measure_empty, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton S),
      Optimization.randKPMF_apply_of_notMem hKd' hS]

/-- Uniform product measure on `n` independent exact `K`-subset draws. -/
noncomputable def indepRandKSubMeasure (n : ℕ) {d K : ℕ} (hKd : K ≤ d) :
    Measure (Fin n → RandKSubSpace d K) := Measure.pi (fun _ : Fin n ↦ randKSubMeasure hKd)
theorem indepRandKSubMeasure_def (n : ℕ) {d K : ℕ} (hKd : K ≤ d) :
    indepRandKSubMeasure n hKd = Measure.pi (fun _ : Fin n ↦ randKSubMeasure hKd) := by
  unfold indepRandKSubMeasure; rfl
/-- `indepRandKSubMeasure n hKd` is a probability measure whenever `K ≤ d`. -/
instance instIsProbabilityMeasureIndepRandKSubMeasure (n : ℕ) {d K : ℕ} (hKd : K ≤ d) :
    IsProbabilityMeasure (indepRandKSubMeasure n hKd) := by
  rw [indepRandKSubMeasure_def]; infer_instance

/-! ### 2. Concrete Compressors: PermK, RandK, SameRandK, IndepRandK, and TopK -/

/-- Block coordinate index `q * i + r < d` for worker `i` and offset `r` when `d = q * n`. -/
def permKIdx {n q d : ℕ} (hd : d = q * n) (i : Fin n) (r : Fin q) : Fin d :=
  ⟨q * i.1 + r.1, by
    calc q * i.1 + r.1 < q * i.1 + q := Nat.add_lt_add_left r.2 _
      _ = q * (i.1 + 1) := (Nat.mul_succ q i.1).symm
      _ ≤ q * n := Nat.mul_le_mul_left q (Nat.succ_le_of_lt i.2)
      _ = d := hd.symm⟩
private def permKBlockEquiv {n q d : ℕ} (hd : d = q * n) : Fin n × Fin q ≃ Fin d :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n q |>.trans hd.symm))
private lemma permKBlockEquiv_apply {n q d : ℕ} (hd : d = q * n) (i : Fin n) (r : Fin q) :
    permKBlockEquiv hd (i, r) = permKIdx hd i r := by
  ext; simp [permKBlockEquiv, permKIdx, finProdFinEquiv, Nat.add_comm]

/-- Permutation block-sparsifier `PermK` for `d = q * n`, scaling worker `i`'s `q` coordinates
`π (q * i + r)` by `n`. -/
noncomputable def permK {n q d : ℕ} (hd : d = q * n) :
    Fin n → Compressor (Equiv.Perm (Fin d)) d :=
  fun i π x ↦ (n : ℝ) • ∑ r : Fin q,
    x (π (permKIdx hd i r)) • EuclideanSpace.single (π (permKIdx hd i r)) 1
@[simp] theorem permK_apply {n q d : ℕ} (hd : d = q * n) (i : Fin n) (π : Equiv.Perm (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : permK hd i π x = (n : ℝ) • ∑ r : Fin q,
      x (π (permKIdx hd i r)) • EuclideanSpace.single (π (permKIdx hd i r)) 1 := by
  unfold permK; rfl
private def permKWorkerEmb {n q d : ℕ} (hd : d = q * n) (i : Fin n)
    (π : Equiv.Perm (Fin d)) : Fin q ↪ Fin d :=
  ⟨fun r ↦ π (permKIdx hd i r), fun r₁ r₂ h ↦ by
    have h2 : permKBlockEquiv hd (i, r₁) = permKBlockEquiv hd (i, r₂) := by
      rw [permKBlockEquiv_apply, permKBlockEquiv_apply]; exact π.injective h
    exact (Prod.mk.inj ((permKBlockEquiv hd).injective h2)).2⟩

/-- Joint product measurability of `permK hd i` on `Equiv.Perm (Fin d) × ℝ^d`. -/
theorem measurable_uncurry_permK {n q d : ℕ} (hd : d = q * n) (i : Fin n) :
    Measurable (Function.uncurry (permK hd i)) :=
  measurable_uncurry_of_finite fun π ↦ by
    have heq : permK hd i π = fun x ↦ (n : ℝ) •
        ∑ k ∈ Finset.univ.map (permKWorkerEmb hd i π), x k • EuclideanSpace.single k (1 : ℝ) := by
      ext x m; rw [permK_apply, Finset.sum_map]; rfl
    exact heq ▸ measurable_smul_sum_single (n : ℝ) _

/-- Each worker output `permK hd i π x` has at most `q` nonzero coordinates. -/
theorem card_support_permK_le {n q d : ℕ} (hd : d = q * n) (i : Fin n)
    (π : Equiv.Perm (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    #(Finset.univ.filter fun m : Fin d ↦ permK hd i π x m ≠ 0) ≤ q := by
  let S : Finset (Fin d) := Finset.univ.map (permKWorkerEmb hd i π)
  have hsum : permK hd i π x = (n : ℝ) • ∑ k ∈ S, x k • EuclideanSpace.single k (1 : ℝ) := by
    rw [permK_apply, Finset.sum_map]; rfl
  rw [hsum]; exact (card_support_sum_single_le S (n : ℝ) (fun k ↦ x k)).trans_eq (by simp [S])

/-- Each worker compressor `permK hd i` is `q`-sparse for every permutation `π` and `x`. -/
theorem permK_isSparseCompressor {n q d : ℕ} (hd : d = q * n) (i : Fin n) :
    IsSparseCompressor q (permK hd i) :=
  isSparseCompressor_iff.mpr fun π x ↦ by
    simpa only [vecSupportCard_apply] using card_support_permK_le hd i π x

/-- Deterministic restoration `(1 / n) ∑ i, permK hd i π x = x` for `0 < n` and `d = q * n`. -/
theorem permK_avgVec {n q d : ℕ} (hn : 0 < n) (hd : d = q * n) (π : Equiv.Perm (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : avgVec (fun i ↦ permK hd i π x) = x := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [avgVec_apply]
  simp_rw [permK_apply, ← Finset.smul_sum, smul_smul, inv_mul_cancel₀ hn', one_smul,
    ← permKBlockEquiv_apply hd]
  let e : Fin n × Fin q ≃ Fin d := (permKBlockEquiv hd).trans π
  have hprod := (Fintype.sum_prod_type
    (fun p : Fin n × Fin q ↦ x (e p) • EuclideanSpace.single (e p) (1 : ℝ))).symm
  change (∑ i : Fin n, ∑ r : Fin q, x (e (i, r)) • EuclideanSpace.single (e (i, r)) (1 : ℝ)) = x
  rw [hprod, Equiv.sum_comp e (fun k ↦ x k • EuclideanSpace.single k (1 : ℝ)), sum_coord_single]
private noncomputable def permKSmallSlot {n d : ℕ} (hd : 0 < d) (k : Fin n)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if k.1 < (n / d) * d then
    let c : Fin d := ⟨k.1 % d, Nat.mod_lt k.1 hd⟩
    ((n : ℝ) / ((n / d : ℕ) : ℝ)) • (x c • EuclideanSpace.single c 1)
  else 0

/-- Permutation sparsifier `PermK` in the high-worker regime `1 ≤ d ≤ n`: `(n / d) * d` permuted
workers receive a single coordinate scaled by `n / (n / d)` and `n % d` workers output `0`. -/
noncomputable def permKSmall {n d : ℕ} (hd : 0 < d) (_hdn : d ≤ n) :
    Fin n → Compressor (Equiv.Perm (Fin n)) d := fun i π x ↦ permKSmallSlot hd (π i) x
@[simp] theorem permKSmall_apply {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n) (i : Fin n)
    (π : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin d)) : permKSmall hd hdn i π x =
      if (π i).1 < (n / d) * d then
        let c : Fin d := ⟨(π i).1 % d, Nat.mod_lt (π i).1 hd⟩
        ((n : ℝ) / ((n / d : ℕ) : ℝ)) • (x c • EuclideanSpace.single c 1)
      else 0 := by unfold permKSmall permKSmallSlot; rfl

/-- Joint product measurability of `permKSmall hd hdn i` on `Equiv.Perm (Fin n) × ℝ^d`. -/
theorem measurable_uncurry_permKSmall {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n) (i : Fin n) :
    Measurable (Function.uncurry (permKSmall hd hdn i)) :=
  measurable_uncurry_of_finite fun π ↦ by
    by_cases hlt : (π i).1 < (n / d) * d
    · let c : Fin d := ⟨(π i).1 % d, Nat.mod_lt (π i).1 hd⟩
      have heq : permKSmall hd hdn i π = fun x ↦ ((n : ℝ) / ((n / d : ℕ) : ℝ)) •
          ∑ j ∈ ({c} : Finset (Fin d)), x j • EuclideanSpace.single j (1 : ℝ) := by
        ext x m; simp [permKSmall_apply, hlt, c]
      exact heq ▸ measurable_smul_sum_single _ {c}
    · have heq : permKSmall hd hdn i π = fun _ ↦ 0 := by ext x m; simp [permKSmall_apply, hlt]
      exact heq ▸ measurable_const

/-- Each worker output `permKSmall hd hdn i π x` has at most `1` nonzero coordinate. -/
theorem card_support_permKSmall_le {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n) (i : Fin n)
    (π : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin d)) :
    #(Finset.univ.filter fun m : Fin d ↦ permKSmall hd hdn i π x m ≠ 0) ≤ 1 := by
  rw [permKSmall_apply]; split_ifs with hlt
  · simpa using card_support_sum_single_le {⟨(π i).1 % d, Nat.mod_lt (π i).1 hd⟩}
      ((n : ℝ) / ((n / d : ℕ) : ℝ)) (fun k ↦ x k)
  · simp

/-- Each worker compressor `permKSmall hd hdn i` is `1`-sparse for every permutation `π` and
`x`. -/
theorem permKSmall_isSparseCompressor {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n) (i : Fin n) :
    IsSparseCompressor 1 (permKSmall hd hdn i) :=
  isSparseCompressor_iff.mpr fun π x ↦ by
    simpa only [vecSupportCard_apply] using card_support_permKSmall_le hd hdn i π x
private lemma sum_active_slots {n d : ℕ} {E : Type*} [AddCommMonoid E] (hd : 0 < d)
    (φ : Fin d → E) :
    ∑ k : Fin n, (if k.1 < (n / d) * d then φ ⟨k.1 % d, Nat.mod_lt k.1 hd⟩ else 0) =
      (n / d) • ∑ c : Fin d, φ c := by
  rw [← Finset.sum_filter, filter_val_lt_eq_map (Nat.div_mul_le_self n d), Finset.sum_map]
  change (∑ u : Fin ((n / d) * d), φ ⟨u.1 % d, Nat.mod_lt u.1 hd⟩) = (n / d) • ∑ c : Fin d, φ c
  rw [← Equiv.sum_comp finProdFinEquiv
    (fun u : Fin ((n / d) * d) ↦ φ ⟨u.1 % d, Nat.mod_lt u.1 hd⟩)]
  have heq : (∑ p : Fin (n / d) × Fin d,
      φ ⟨(finProdFinEquiv p).1 % d, Nat.mod_lt _ hd⟩) = ∑ p : Fin (n / d) × Fin d, φ p.2 :=
    Finset.sum_congr rfl fun ⟨_, c⟩ _ ↦ congrArg φ <| Fin.ext <| by
      simp [finProdFinEquiv_apply_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.2]
  rw [heq, Fintype.sum_prod_type]; simp [Finset.sum_const]
private lemma avg_permKSmallSlot {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n)
    (x : EuclideanSpace ℝ (Fin d)) : (n : ℝ)⁻¹ • ∑ k : Fin n, permKSmallSlot hd k x = x := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hd.trans_le hdn).ne'
  have hq' : ((n / d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.div_pos hdn hd).ne'
  have hsum := sum_active_slots (n := n) hd
    (fun c : Fin d ↦ ((n : ℝ) / ((n / d : ℕ) : ℝ)) • (x c • EuclideanSpace.single c (1 : ℝ)))
  unfold permKSmallSlot
  rw [hsum, ← Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℝ (n / d), smul_smul, smul_smul]
  have hscalar : (n : ℝ)⁻¹ * ((n / d : ℕ) : ℝ) * ((n : ℝ) / ((n / d : ℕ) : ℝ)) = 1 := by
    field_simp [hn', hq']
  rw [hscalar, one_smul, sum_coord_single]

/-- Deterministic restoration `(1 / n) ∑ i, permKSmall hd hdn i π x = x` when `1 ≤ d ≤ n`. -/
theorem permKSmall_avgVec {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n) (π : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) : avgVec (fun i ↦ permKSmall hd hdn i π x) = x := by
  rw [avgVec_apply]; change (n : ℝ)⁻¹ • ∑ i : Fin n, permKSmallSlot hd (π i) x = x
  rw [Equiv.sum_comp π (fun k ↦ permKSmallSlot hd k x)]; exact avg_permKSmallSlot hd hdn x

/-- Single random `K`-sparsifier `RandK` on `Finset (Fin d)`, backed by
`Optimization.randKApply`. -/
noncomputable def randK {d : ℕ} (K : ℕ) : Compressor (Finset (Fin d)) d :=
  Optimization.randKApply (Fin d) K

theorem randK_def {d : ℕ} (K : ℕ) :
    randK (d := d) K = Optimization.randKApply (Fin d) K := by
  unfold randK; rfl

@[simp]
theorem randK_apply {d : ℕ} (K : ℕ) (S : Finset (Fin d)) (x : EuclideanSpace ℝ (Fin d))
    (j : Fin d) :
    randK K S x j = if j ∈ S then ((d : ℝ) / (K : ℝ)) * x j else 0 := by
  rw [randK_def, Optimization.randKApply_apply, Fintype.card_fin]

/-- Joint product measurability of `randK K` on `Finset (Fin d) × ℝ^d`. -/
theorem measurable_uncurry_randK {d : ℕ} (K : ℕ) :
    Measurable (Function.uncurry (randK (d := d) K)) := by
  rw [randK_def]
  exact (Optimization.stronglyMeasurable_uncurry_randKApply (Fin d) K).measurable

/-- Every output of `randK K S x` has at most `#S` nonzero coordinates (hence `≤ K` on
`K`-element subsets). -/
theorem card_support_randK_le {d K : ℕ} {S : Finset (Fin d)} (hS : #S ≤ K)
    (x : EuclideanSpace ℝ (Fin d)) :
    #(Finset.univ.filter fun m : Fin d ↦ randK K S x m ≠ 0) ≤ K := by
  refine (Finset.card_le_card fun m hm ↦ ?_).trans hS
  by_contra hnot
  exact (Finset.mem_filter.mp hm).2 (by simp [randK_apply, hnot])

/-- Broadcast `SameRandK` compressor family sharing the same `RandK` sample across `n` workers. -/
noncomputable def sameRandK {n d : ℕ} (K : ℕ) : Fin n → Compressor (Finset (Fin d)) d :=
  fun _ ↦ randK K
@[simp] theorem sameRandK_apply {n d : ℕ} (K : ℕ) (i : Fin n) (S : Finset (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : sameRandK K i S x = randK K S x := by unfold sameRandK; rfl

/-- Joint product measurability of `sameRandK K i`. -/
theorem measurable_uncurry_sameRandK {n d : ℕ} (K : ℕ) (i : Fin n) :
    Measurable (Function.uncurry (sameRandK (n := n) (d := d) K i)) :=
  measurable_uncurry_randK K

/-- Mutually independent `RandK` compressor family across `n` workers. -/
noncomputable def indepRandK {n d : ℕ} (K : ℕ) : Fin n → Compressor (Fin n → Finset (Fin d)) d :=
  fun i S x ↦ randK K (S i) x
@[simp] theorem indepRandK_apply {n d : ℕ} (K : ℕ) (i : Fin n) (S : Fin n → Finset (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : indepRandK K i S x = randK K (S i) x := by
  unfold indepRandK; rfl

/-- Joint product measurability of `indepRandK K i`. -/
theorem measurable_uncurry_indepRandK {n d : ℕ} (K : ℕ) (i : Fin n) :
    Measurable (Function.uncurry (indepRandK (n := n) (d := d) K i)) := by
  have heq : Function.uncurry (indepRandK (n := n) (d := d) K i) =
      Function.uncurry (randK (d := d) K) ∘
        fun p : (Fin n → Finset (Fin d)) × EuclideanSpace ℝ (Fin d) ↦ (p.1 i, p.2) := by
    ext ⟨S, x⟩; rfl
  rw [heq]
  exact (measurable_uncurry_randK K).comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)

/-- Mutual independence of `indepRandK K` across `n` workers under `indepRandKMeasure n hKd`. -/
theorem areIndependentCompressors_indepRandK {n d K : ℕ} (hKd : K ≤ d) :
    AreIndependentCompressors (indepRandKMeasure n hKd) (indepRandK (n := n) (d := d) K) := by
  rw [indepRandKMeasure_def, ← Measure.infinitePi_eq_pi]
  exact areIndependentCompressors_iff.mpr fun x ↦
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : Fin n ↦ randKMeasure hKd)).comp
      (fun i s ↦ randK K s (x i))
      (fun _ ↦ (measurable_uncurry_randK K).comp (measurable_id.prodMk measurable_const))

/-- Pointwise `K`-sparse `RandK` compressor on `RandKSubSpace d K`. -/
noncomputable def randKSub {d : ℕ} (K : ℕ) : Compressor (RandKSubSpace d K) d :=
  fun S x ↦ randK K S.1 x
theorem randKSub_def {d : ℕ} (K : ℕ) : randKSub (d := d) K = fun S x ↦ randK K S.1 x := by
  unfold randKSub; rfl
@[simp] theorem randKSub_apply {d : ℕ} (K : ℕ) (S : RandKSubSpace d K)
    (x : EuclideanSpace ℝ (Fin d)) : randKSub K S x = randK K S.1 x := by unfold randKSub; rfl
/-- Joint product measurability of `randKSub K` on `RandKSubSpace d K × ℝ^d`. -/
theorem measurable_uncurry_randKSub {d : ℕ} (K : ℕ) :
    Measurable (Function.uncurry (randKSub (d := d) K)) := by
  have heq : Function.uncurry (randKSub (d := d) K) = Function.uncurry (randK (d := d) K) ∘
      fun p : RandKSubSpace d K × EuclideanSpace ℝ (Fin d) ↦ (p.1.1, p.2) := by
    ext ⟨S, x⟩; rfl
  rw [heq]
  exact (measurable_uncurry_randK K).comp
    ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
/-- Every sample `S : RandKSubSpace d K` makes `randKSub K` pointwise `K`-sparse. -/
theorem randKSub_isSparseCompressor {d K : ℕ} : IsSparseCompressor K (randKSub (d := d) K) :=
  isSparseCompressor_iff.mpr fun S x ↦ by
    simpa only [vecSupportCard_apply, randKSub_apply] using card_support_randK_le S.2.le x

/-- Broadcast subtype `SameRandK` compressor family sharing one `K`-subset across `n` workers. -/
noncomputable def sameRandKSub {n d : ℕ} (K : ℕ) : Fin n → Compressor (RandKSubSpace d K) d :=
  fun _ ↦ randKSub K
@[simp] theorem sameRandKSub_apply {n d : ℕ} (K : ℕ) (i : Fin n) (S : RandKSubSpace d K)
    (x : EuclideanSpace ℝ (Fin d)) : sameRandKSub K i S x = randKSub K S x := by
  unfold sameRandKSub; rfl
/-- Joint product measurability of `sameRandKSub K i`. -/
theorem measurable_uncurry_sameRandKSub {n d : ℕ} (K : ℕ) (i : Fin n) :
    Measurable (Function.uncurry (sameRandKSub (n := n) (d := d) K i)) :=
  measurable_uncurry_randKSub K
/-- Each worker compressor `sameRandKSub K i` is pointwise `K`-sparse. -/
theorem sameRandKSub_isSparseCompressor {n d K : ℕ} (i : Fin n) :
    IsSparseCompressor K (sameRandKSub (n := n) (d := d) K i) := randKSub_isSparseCompressor

/-- Mutually independent subtype `RandK` compressor family across `n` workers. -/
noncomputable def indepRandKSub {n d : ℕ} (K : ℕ) :
    Fin n → Compressor (Fin n → RandKSubSpace d K) d := fun i S x ↦ randKSub K (S i) x
@[simp] theorem indepRandKSub_apply {n d : ℕ} (K : ℕ) (i : Fin n)
    (S : Fin n → RandKSubSpace d K) (x : EuclideanSpace ℝ (Fin d)) :
    indepRandKSub K i S x = randKSub K (S i) x := by unfold indepRandKSub; rfl
/-- Joint product measurability of `indepRandKSub K i`. -/
theorem measurable_uncurry_indepRandKSub {n d : ℕ} (K : ℕ) (i : Fin n) :
    Measurable (Function.uncurry (indepRandKSub (n := n) (d := d) K i)) := by
  have heq : Function.uncurry (indepRandKSub (n := n) (d := d) K i) =
      Function.uncurry (randKSub (d := d) K) ∘
        fun p : (Fin n → RandKSubSpace d K) × EuclideanSpace ℝ (Fin d) ↦ (p.1 i, p.2) := by
    ext ⟨S, x⟩; rfl
  rw [heq]
  exact (measurable_uncurry_randKSub K).comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)
/-- Each worker compressor `indepRandKSub K i` is pointwise `K`-sparse. -/
theorem indepRandKSub_isSparseCompressor {n d K : ℕ} (i : Fin n) :
    IsSparseCompressor K (indepRandKSub (n := n) (d := d) K i) :=
  isSparseCompressor_iff.mpr fun S x ↦ by
    rw [indepRandKSub_apply]; exact isSparseCompressor_iff.mp randKSub_isSparseCompressor (S i) x
/-- Mutual independence of `indepRandKSub K` across `n` workers under `indepRandKSubMeasure`. -/
theorem areIndependentCompressors_indepRandKSub {n d K : ℕ} (hKd : K ≤ d) :
    AreIndependentCompressors (indepRandKSubMeasure n hKd) (indepRandKSub (n := n) (d := d) K) := by
  rw [indepRandKSubMeasure_def, ← Measure.infinitePi_eq_pi]
  exact areIndependentCompressors_iff.mpr fun x ↦
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : Fin n ↦ randKSubMeasure hKd)).comp
      (fun i s ↦ randKSub K s (x i))
      (fun _ ↦ (measurable_uncurry_randKSub K).comp (measurable_id.prodMk measurable_const))

/-- Canonical `K`-subset of largest-magnitude coordinates of `x`, backed by
`Optimization.topKSupport`. -/
noncomputable def topKIndices {d : ℕ} (K : ℕ) (x : EuclideanSpace ℝ (Fin d)) : Finset (Fin d) :=
  Optimization.topKSupport (Fin d) K x

theorem topKIndices_def {d : ℕ} (K : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    topKIndices K x = Optimization.topKSupport (Fin d) K x := by
  unfold topKIndices; rfl

/-- Cardinality of `topKIndices K x` equals `min K d`. -/
theorem card_topKIndices {d : ℕ} (K : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    #(topKIndices K x) = min K d := by
  simpa [topKIndices_def, Fintype.card_fin] using Optimization.card_topKSupport (Fin d) K x

/-- Deterministic `TopK` vector operator retaining the `K` largest-magnitude coordinates of `x`,
backed by `Optimization.topKApply`. -/
noncomputable def topKVec {d : ℕ} (K : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  Optimization.topKApply (Fin d) K x

theorem topKVec_def {d : ℕ} (K : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    topKVec K x = Optimization.topKApply (Fin d) K x := by
  unfold topKVec; rfl

/-- `topKVec K x` has at most `K` nonzero coordinates. -/
theorem card_support_topKVec_le {d : ℕ} (K : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    #(Finset.univ.filter fun m : Fin d ↦ topKVec K x m ≠ 0) ≤ K := by
  refine (Finset.card_le_card fun m hm ↦ ?_).trans
    ((card_topKIndices K x).trans_le (Nat.min_le_left K d))
  by_contra hnot
  rw [topKIndices_def] at hnot
  exact (Finset.mem_filter.mp hm).2 (by simp [topKVec_def, Optimization.topKApply_apply, hnot])

/-- Contractive squared-error bound `‖topKVec K x - x‖ ^ 2 ≤ (1 - K / d) * ‖x‖ ^ 2` for `K ≤ d`
and `0 < d`. -/
theorem norm_topKVec_sub_sq_le {d K : ℕ} (hd : 0 < d) (hKd : K ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖topKVec K x - x‖ ^ 2 ≤ (1 - (K : ℝ) / (d : ℝ)) * ‖x‖ ^ 2 := by
  rw [topKVec_def]
  simpa [Fintype.card_fin] using
    Optimization.norm_topKApply_sub_sq_le_div (ι := Fin d)
      (by simpa [Fintype.card_fin] using Nat.succ_le_of_lt hd)
      (by simpa [Fintype.card_fin] using hKd) x

/-- Deterministic `TopK` compressor lifted to any sample space `Ω`. -/
noncomputable def topK {Ω : Type*} {d : ℕ} (K : ℕ) : Compressor Ω d := fun _ x ↦ topKVec K x

@[simp] theorem topK_apply {Ω : Type*} {d : ℕ} (K : ℕ) (s : Ω) (x : EuclideanSpace ℝ (Fin d)) :
    topK K s x = topKVec K x := by unfold topK; rfl

/-- For `1 ≤ K` and `K ≤ d`, `topK K` belongs to `𝔹(K / d)` on any probability space `(Ω, P)`. -/
theorem topK_isBiasedCompressor {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d K : ℕ} (hK1 : 1 ≤ K) (hKd : K ≤ d) :
    IsBiasedCompressor P ((K : ℝ) / (d : ℝ)) (topK (d := d) K) := by
  have hd : 0 < d := lt_of_lt_of_le Nat.one_pos (hK1.trans hKd)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.one_pos hK1)
  refine isBiasedCompressor_iff.mpr ⟨div_pos hK_pos hd_pos,
    div_le_one_of_le₀ (Nat.cast_le.mpr hKd) hd_pos.le, fun x ↦ ⟨memLp_const (topKVec K x), ?_⟩⟩
  simp only [topK_apply, integral_const, probReal_univ, smul_eq_mul, one_mul]
  exact norm_topKVec_sub_sq_le hd hKd x

/-- The `TopK` compressor `topK K` is `K`-sparse for every sample `s` and vector `x`. -/
theorem topK_isSparseCompressor {Ω : Type*} {d : ℕ} (K : ℕ) :
    IsSparseCompressor K (topK (Ω := Ω) (d := d) K) :=
  isSparseCompressor_iff.mpr fun _ x ↦ by
    simpa only [vecSupportCard_apply, topK_apply] using card_support_topKVec_le K x

/-! ### 3. Warmup: Homogeneous Quadratics and Exact GD Reduction -/

/-- Deterministic average-restoration property `(1 / n) ∑ i, C i x = x` for all `x ∈ ℝ^d`. -/
def HasExactAvg {n d : ℕ} (C : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Prop := ∀ x, avgVec (fun i ↦ C i x) = x
@[simp] theorem hasExactAvg_iff {n d : ℕ}
    {C : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    HasExactAvg C ↔ ∀ x, avgVec (fun i ↦ C i x) = x := by unfold HasExactAvg; rfl

/-- Every realization `π` of `permK hd` satisfies `HasExactAvg` when `0 < n`. -/
theorem hasExactAvg_permK {n q d : ℕ} (hn : 0 < n) (hd : d = q * n) (π : Equiv.Perm (Fin d)) :
    HasExactAvg (fun i ↦ permK hd i π) := hasExactAvg_iff.mpr (permK_avgVec hn hd π)
/-- Every realization `π` of `permKSmall hd hdn` satisfies `HasExactAvg` when `1 ≤ d ≤ n`. -/
theorem hasExactAvg_permKSmall {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n) (π : Equiv.Perm (Fin n)) :
    HasExactAvg (fun i ↦ permKSmall hd hdn i π) := hasExactAvg_iff.mpr (permKSmall_avgVec hd hdn π)

/-- On `c = false` under `HasExactAvg C`, `avgVec w^{t+1} = x^{t+1} + (avgVec w^t - x^t)`. -/
theorem marinaPStep_avgVec_w_false {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ)
    {C : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hC : HasExactAvg C)
    (st : MarinaPState n d) : avgVec (marinaPStep f γ false C st).w =
      (marinaPStep f γ false C st).x + (avgVec st.w - st.x) := by
  have hw : (marinaPStep f γ false C st).w =
      fun i ↦ st.w i + C i ((marinaPStep f γ false C st).x - st.x) := by
    ext i m; simp [marinaPStep_w]
  rw [hw, avgVec_add, hasExactAvg_iff.mp hC ((marinaPStep f γ false C st).x - st.x)]; abel

/-- One-step preservation of `avgVec st.w = st.x` by `marinaPStep` under `HasExactAvg C`. -/
theorem marinaPStep_avgVec_w_eq_x {n d : ℕ} (hn : 0 < n)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) (c : Bool)
    {C : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hC : HasExactAvg C) {st : MarinaPState n d} (hw : avgVec st.w = st.x) :
    avgVec (marinaPStep f γ c C st).w = (marinaPStep f γ c C st).x := by
  cases c
  · rw [marinaPStep_avgVec_w_false f γ hC st, hw, sub_self, add_zero]
  · have hw' : (marinaPStep f γ true C st).w = fun _ ↦ (marinaPStep f γ true C st).x := by
      ext i m; simp [marinaPStep_w]
    rw [hw', avgVec_const hn]

/-- Deterministic invariant `avgVec w^t = x^t` along every sample path of `marinaPRun`. -/
theorem marinaPRun_avgVec_w_eq_x {Ω : Type*} {n d : ℕ} (hn : 0 < n)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) (coin : ℕ → Ω → Bool)
    (C : ℕ → Fin n → Compressor Ω d) {st0 : MarinaPState n d} (hw0 : avgVec st0.w = st0.x)
    {s : Ω} (hC : ∀ t, HasExactAvg (fun i ↦ C t i s)) (t : ℕ) :
    avgVec (marinaPRun f γ coin C st0 t s).w = (marinaPRun f γ coin C st0 t s).x := by
  induction t with
  | zero => simpa [marinaPRun_zero] using hw0
  | succ k ih => rw [marinaPRun_succ]; exact marinaPStep_avgVec_w_eq_x hn f γ (coin k s) (hC k) ih

/-- When every worker holds the same objective `g`, `avgObj f = g` for `0 < n`. -/
theorem avgObj_const {n d : ℕ} (hn : 0 < n) {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i, f i = g) : avgObj f = g := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; ext x; rw [avgObj_apply]
  simp_rw [hf, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hn']

/-- Affine averaging `(1 / n) ∑ i, ∇(quadObj A b c)(w_i) = ∇(quadObj A b c)(avgVec w)`. -/
theorem avgVec_gradient_quadObj {n d : ℕ} (hn : 0 < n) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) (b : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    avgVec (fun i ↦ gradient (quadObj A b c) (w i)) = gradient (quadObj A b c) (avgVec w) := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A; simp_rw [gradient_quadObj hA b c]
  rw [avgVec_add, avgVec_const hn b, avgVec_apply, ← map_sum L, ← map_smul L, ← avgVec_apply]

/-- Deterministic gradient descent trajectory `x^{t+1} = x^t - γ • ∇F(x^t)` initialized at `x0`,
backed by `Optimization.gradDescentIter`. -/
noncomputable def gdIter {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d) :=
  Optimization.gradDescentIter (gradient F) γ x0
@[simp] theorem gdIter_zero {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) : gdIter F γ x0 0 = x0 :=
  Optimization.gradDescentIter_zero (gradient F) γ x0
@[simp] theorem gdIter_succ {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    gdIter F γ x0 (t + 1) = gdIter F γ x0 t - γ • gradient F (gdIter F γ x0 t) := by
  rw [gdIter, Optimization.gradDescentIter_succ, Optimization.gradDescentStep_apply]

/-- Exact deterministic equivalence between `MARINA-P` with exact-average compressors and vanilla
gradient descent `gdIter` on homogeneous quadratics `f_i = quadObj A b c`. -/
theorem marinaPRun_homog_quad_eq_gd {Ω : Type*} {n d : ℕ} (hn : 0 < n)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (b : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i, f i = quadObj A b c)
    (γ : ℝ) (coin : ℕ → Ω → Bool) (C : ℕ → Fin n → Compressor Ω d)
    {st0 : MarinaPState n d} (hw0 : avgVec st0.w = st0.x)
    {s : Ω} (hC : ∀ t, HasExactAvg (fun i ↦ C t i s)) (t : ℕ) :
    avgVec (marinaPRun f γ coin C st0 t s).w = (marinaPRun f γ coin C st0 t s).x ∧
      avgVec (fun i ↦ gradient (f i) ((marinaPRun f γ coin C st0 t s).w i)) =
        gradient (avgObj f) ((marinaPRun f γ coin C st0 t s).x) ∧
      (marinaPRun f γ coin C st0 (t + 1) s).x = (marinaPRun f γ coin C st0 t s).x -
          γ • gradient (avgObj f) ((marinaPRun f γ coin C st0 t s).x) ∧
      (marinaPRun f γ coin C st0 t s).x = gdIter (avgObj f) γ st0.x t := by
  have hF : avgObj f = quadObj A b c := avgObj_const hn hf
  have hstep_all : ∀ k : ℕ,
      avgVec (marinaPRun f γ coin C st0 k s).w = (marinaPRun f γ coin C st0 k s).x ∧
        avgVec (fun i ↦ gradient (f i) ((marinaPRun f γ coin C st0 k s).w i)) =
          gradient (avgObj f) ((marinaPRun f γ coin C st0 k s).x) ∧
        (marinaPRun f γ coin C st0 (k + 1) s).x = (marinaPRun f γ coin C st0 k s).x -
            γ • gradient (avgObj f) ((marinaPRun f γ coin C st0 k s).x) := fun k ↦ by
    have hwk := marinaPRun_avgVec_w_eq_x hn f γ coin C hw0 hC k
    have hgk : avgVec (fun i ↦ gradient (f i) ((marinaPRun f γ coin C st0 k s).w i)) =
        gradient (avgObj f) ((marinaPRun f γ coin C st0 k s).x) := by
      simp_rw [hf, hF]; rw [avgVec_gradient_quadObj hn hA b c, hwk]
    exact ⟨hwk, hgk, by rw [marinaPRun_succ, marinaPStep_x, hgk]⟩
  have hgd : ∀ k : ℕ, (marinaPRun f γ coin C st0 k s).x = gdIter (avgObj f) γ st0.x k := by
    intro k; induction k with
    | zero => simp [marinaPRun_zero, gdIter_zero]
    | succ m ih => rw [(hstep_all m).2.2, ih, gdIter_succ]
  rcases hstep_all t with ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3, hgd t⟩

/-- Nonconvex deterministic GD rate `≤ 2 * initGap F fStar x0 / (γ * T)` for `L`-smooth `F` with
`0 < γ`, `γ * L ≤ 1`, and `0 < T`. -/
theorem gdIter_min_norm_gradient_sq_le {d : ℕ} {L fStar γ : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : IsSmooth L F) (hb : IsBoundedBelowBy fStar F)
    (hγ : 0 < γ) (hγL : γ * L ≤ 1) (x0 : EuclideanSpace ℝ (Fin d)) {T : ℕ} (hT : 0 < T) :
    (T : ℝ)⁻¹ * (∑ t ∈ Finset.range T, ‖gradient F (gdIter F γ x0 t)‖ ^ 2) ≤
        2 * initGap F fStar x0 / (γ * (T : ℝ)) ∧
      ∃ t < T, ‖gradient F (gdIter F γ x0 t)‖ ^ 2 ≤ 2 * initGap F fStar x0 / (γ * (T : ℝ)) := by
  have hdesc : ∀ t : ℕ, γ / 2 * ‖gradient F (gdIter F γ x0 t)‖ ^ 2 ≤
      F (gdIter F γ x0 t) - F (gdIter F γ x0 (t + 1)) := fun t ↦ by
    have hp := lemma_page hF hγ (gdIter_succ F γ x0 t)
    have h1 : L / 2 ≤ 1 / (2 * γ) := by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have hnn := mul_nonneg (sub_nonneg.mpr h1)
      (sq_nonneg ‖gdIter F γ x0 (t + 1) - gdIter F γ x0 t‖)
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero] at hp; linarith
  have hsum_le : γ / 2 * ∑ t ∈ Finset.range T, ‖gradient F (gdIter F γ x0 t)‖ ^ 2 ≤
      initGap F fStar x0 := by
    rw [Finset.mul_sum]
    calc ∑ t ∈ Finset.range T, (γ / 2 * ‖gradient F (gdIter F γ x0 t)‖ ^ 2)
        ≤ ∑ t ∈ Finset.range T, (F (gdIter F γ x0 t) - F (gdIter F γ x0 (t + 1))) :=
          Finset.sum_le_sum fun t _ ↦ hdesc t
      _ = F x0 - F (gdIter F γ x0 T) := by
          simpa [gdIter_zero] using Finset.sum_range_sub' (fun t ↦ F (gdIter F γ x0 t)) T
      _ ≤ initGap F fStar x0 := by
          rw [initGap_apply]; exact sub_le_sub_left (hb.le (gdIter F γ x0 T)) (F x0)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have havg : (T : ℝ)⁻¹ * (∑ t ∈ Finset.range T, ‖gradient F (gdIter F γ x0 t)‖ ^ 2) ≤
      2 * initGap F fStar x0 / (γ * (T : ℝ)) := by
    rw [le_div_iff₀ (mul_pos hγ hT_pos)]
    calc (T : ℝ)⁻¹ * (∑ t ∈ Finset.range T, ‖gradient F (gdIter F γ x0 t)‖ ^ 2) * (γ * (T : ℝ))
        = 2 * (γ / 2 * ∑ t ∈ Finset.range T, ‖gradient F (gdIter F γ x0 t)‖ ^ 2) := by
          field_simp [hT_pos.ne']
      _ ≤ 2 * initGap F fStar x0 := by linarith
  obtain ⟨t, ht_mem, ht_min⟩ := Finset.exists_min_image (Finset.range T)
    (fun k ↦ ‖gradient F (gdIter F γ x0 k)‖ ^ 2) (Finset.nonempty_range_iff.mpr hT.ne')
  have hmin : (T : ℝ) * ‖gradient F (gdIter F γ x0 t)‖ ^ 2 ≤
      ∑ k ∈ Finset.range T, ‖gradient F (gdIter F γ x0 k)‖ ^ 2 := by
    simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum ht_min
  exact ⟨havg, t, Finset.mem_range.mp ht_mem,
    ((le_inv_mul_iff₀ hT_pos).mpr (by linarith)).trans havg⟩

/-- Deterministic `O(L δ^0 / T)` convergence rate of `MARINA-P` on homogeneous quadratics with
exact-average compressors. -/
theorem marinaPRun_homog_quad_rate {Ω : Type*} {n d : ℕ} (hn : 0 < n)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (b : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i, f i = quadObj A b c)
    {fStar γ : ℝ} (hb : IsBoundedBelowBy fStar (avgObj f))
    (hγ : 0 < γ) (hγA : γ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤ 1)
    (coin : ℕ → Ω → Bool) (C : ℕ → Fin n → Compressor Ω d)
    {st0 : MarinaPState n d} (hw0 : avgVec st0.w = st0.x)
    (hC : ∀ t s, HasExactAvg (fun i ↦ C t i s)) {T : ℕ} (hT : 0 < T) :
    ∃ t < T, ∀ s : Ω, ‖gradient (avgObj f) ((marinaPRun f γ coin C st0 t s).x)‖ ^ 2 ≤
        2 * initGap (avgObj f) fStar st0.x / (γ * (T : ℝ)) := by
  have hSmooth : IsSmooth ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ (avgObj f) :=
    avgObj_const hn hf ▸ isSmooth_quadObj hA b c
  obtain ⟨_, t, htT, ht_le⟩ := gdIter_min_norm_gradient_sq_le hSmooth hb hγ hγA st0.x hT
  exact ⟨t, htT, fun s ↦ by
    rwa [(marinaPRun_homog_quad_eq_gd hn hA b c hf γ coin C hw0 (fun k ↦ hC k s) t).2.2.2]⟩

/-- End-to-end `s2w` communication complexity bound `≤ (2 * d / n) * T = O(d δ^0 L / (n ε))` for
`MARINA-P` with `PermK` (`d = q * n`, `p = 1 / n`, `γ = 1 / ‖A‖`) on homogeneous quadratics. -/
theorem marinaPRun_homog_quad_permK_commCost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n q d : ℕ} (hn : 0 < n) (hd : d = q * n)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (hA_pos : 0 < ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖) (b : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i, f i = quadObj A b c)
    {fStar ε : ℝ} (hb : IsBoundedBelowBy fStar (avgObj f)) (hε : 0 < ε)
    (coin : ℕ → Ω → Bool) (πSeq : ℕ → Ω → Equiv.Perm (Fin d))
    {st0 : MarinaPState n d} (hw0 : avgVec st0.w = st0.x) :
    let L := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖; let γ := 1 / L
    let C : ℕ → Fin n → Compressor Ω d := fun t i s ↦ permK hd i (πSeq t s)
    let T := max 1 ⌈2 * L * initGap (avgObj f) fStar st0.x / ε⌉₊
    (∃ t < T, (∀ s : Ω, ‖gradient (avgObj f) ((marinaPRun f γ coin C st0 t s).x)‖ ^ 2 ≤ ε) ∧
      IsEpsStationary P (avgObj f) ε (fun s ↦ (marinaPRun f γ coin C st0 t s).x)) ∧
      commCost (bernoulliSparsifierCoords (1 / (n : ℝ)) d q) T ≤
        (2 * (d : ℝ) / (n : ℝ)) * (T : ℝ) ∧
      commCost (bernoulliSparsifierCoords (1 / (n : ℝ)) d q) T ≤
        (2 * (d : ℝ) / (n : ℝ)) * (2 * L * initGap (avgObj f) fStar st0.x / ε + 1) := by
  dsimp only; set L := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖; set γ := 1 / L
  let C : ℕ → Fin n → Compressor Ω d := fun t i s ↦ permK hd i (πSeq t s)
  set K0 := ⌈2 * L * initGap (avgObj f) fStar st0.x / ε⌉₊; set T := max 1 K0
  have hT_pos : 0 < T := lt_of_lt_of_le Nat.one_pos (le_max_left 1 K0)
  have hγ_pos : 0 < γ := one_div_pos.mpr hA_pos
  have hγL : γ * L ≤ 1 := by rw [one_div_mul_cancel hA_pos.ne']
  obtain ⟨t, htT, ht_bound⟩ := marinaPRun_homog_quad_rate hn hA b c hf hb hγ_pos hγL coin C hw0
    (fun k s ↦ hasExactAvg_permK hn hd (πSeq k s)) hT_pos
  have hrate_le_eps : 2 * initGap (avgObj f) fStar st0.x / (γ * (T : ℝ)) ≤ ε := by
    rcases eq_or_lt_of_le (hb.initGap_nonneg st0.x) with hgap0 | _
    · rw [← hgap0, mul_zero, zero_div]; exact hε.le
    · have hmul := (div_le_iff₀ hε).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 K0)))
      rw [div_le_iff₀ (mul_pos hγ_pos (Nat.cast_pos.mpr hT_pos))]
      change 2 * initGap (avgObj f) fStar st0.x ≤ ε * ((1 / L) * (T : ℝ))
      calc 2 * initGap (avgObj f) fStar st0.x
          = L⁻¹ * (2 * L * initGap (avgObj f) fStar st0.x) := by field_simp [hA_pos.ne']
        _ ≤ L⁻¹ * ((T : ℝ) * ε) := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hA_pos.le)
        _ = ε * ((1 / L) * (T : ℝ)) := by ring
  have hpt : ∀ s : Ω, ‖gradient (avgObj f) ((marinaPRun f γ coin C st0 t s).x)‖ ^ 2 ≤ ε :=
    fun s ↦ (ht_bound s).trans hrate_le_eps
  have hconst_x : ∀ s : Ω, (marinaPRun f γ coin C st0 t s).x = gdIter (avgObj f) γ st0.x t :=
    fun s ↦ (marinaPRun_homog_quad_eq_gd hn hA b c hf γ coin C hw0
      (fun k ↦ hasExactAvg_permK hn hd (πSeq k s)) t).2.2.2
  have hstat : IsEpsStationary P (avgObj f) ε (fun s ↦ (marinaPRun f γ coin C st0 t s).x) := by
    have heq_fn : (fun s : Ω ↦ ‖gradient (avgObj f) ((marinaPRun f γ coin C st0 t s).x)‖ ^ 2) =
        fun _ : Ω ↦ ‖gradient (avgObj f) (gdIter (avgObj f) γ st0.x t)‖ ^ 2 := by
      ext s; rw [hconst_x s]
    refine isEpsStationary_iff.mpr ⟨by rw [heq_fn]; exact integrable_const _, ?_⟩
    rw [heq_fn, integral_const, probReal_univ, smul_eq_mul, one_mul]
    obtain ⟨s0⟩ := nonempty_of_isProbabilityMeasure P; exact hconst_x s0 ▸ hpt s0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hq_le : (q : ℝ) ≤ (d : ℝ) / (n : ℝ) := by
    have hd_cast : (d : ℝ) = (q : ℝ) * (n : ℝ) := by exact_mod_cast hd
    rw [hd_cast, mul_div_cancel_right₀ _ hn_pos.ne']
  have hcomm1 : commCost (bernoulliSparsifierCoords (1 / (n : ℝ)) d q) T ≤
      (2 * (d : ℝ) / (n : ℝ)) * (T : ℝ) := by
    rw [commCost_apply]
    exact mul_le_mul_of_nonneg_right (bernoulliSparsifierCoords_le_two_mul_div hn rfl hq_le)
      (Nat.cast_nonneg T)
  have hT_upper : (T : ℝ) ≤ 2 * L * initGap (avgObj f) fStar st0.x / ε + 1 := by
    have harg_nn : 0 ≤ 2 * L * initGap (avgObj f) fStar st0.x / ε :=
      div_nonneg (mul_nonneg (by positivity) (hb.initGap_nonneg st0.x)) hε.le
    rw [show (T : ℝ) = max (1 : ℝ) (K0 : ℝ) by simp [T]]
    exact max_le (by linarith) (Nat.ceil_lt_add_one harg_nn).le
  exact ⟨⟨t, htT, hpt, hstat⟩, hcomm1,
    hcomm1.trans (mul_le_mul_of_nonneg_left hT_upper (by positivity))⟩

/-! ### 4. Appendix A: Cauchy Non-Integrability and `ℙ(0) ⊈ ⋃_{A, B} 𝕌(A, B)` -/

/-- Product sample space indexing an i.i.d. real-valued noise draw by `u ∈ ℝ^1`. -/
abbrev CauchyProdSpace : Type := EuclideanSpace ℝ (Fin 1) → ℝ
/-- Infinite-product probability measure of i.i.d. standard Cauchy draws indexed by `ℝ^1`. -/
noncomputable def cauchyProdMeasure : Measure CauchyProdSpace :=
  Measure.infinitePi (fun _ : EuclideanSpace ℝ (Fin 1) ↦ ProbabilityTheory.cauchyMeasure (0 : ℝ) 1)
/-- `cauchyProdMeasure` is a probability measure on `CauchyProdSpace`. -/
instance instIsProbabilityMeasureCauchyProdMeasure :
    IsProbabilityMeasure cauchyProdMeasure := by unfold cauchyProdMeasure; infer_instance
/-- Literal antithetic Cauchy compressor pair `C_0(u) = u + ζ_u`, `C_1(u) = u - ζ_u` on `ℝ^1`. -/
noncomputable def cauchyExampleCompressor : Fin 2 → Compressor CauchyProdSpace 1 :=
  fun i s u ↦
    if i = 0 then u + EuclideanSpace.single 0 (s u) else u - EuclideanSpace.single 0 (s u)

/-- Literal standard Cauchy noise fails `IsCorrelatedCompressorFamily` for every `θ : ℝ`. -/
theorem not_isCorrelatedCompressorFamily_cauchyExample (θ : ℝ) :
    ¬ IsCorrelatedCompressorFamily cauchyProdMeasure θ cauchyExampleCompressor := by
  intro hcorr; let π0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hproj : Integrable (fun s : CauchyProdSpace ↦ π0 (cauchyExampleCompressor 0 s 0))
      cauchyProdMeasure :=
    π0.integrable_comp ((isCorrelatedCompressorFamily_iff.mp hcorr).2.1 0 0).1
  have heq : (fun s : CauchyProdSpace ↦ π0 (cauchyExampleCompressor 0 s 0)) = fun s ↦ s 0 := by
    ext s; simp [π0, cauchyExampleCompressor]
  rw [heq] at hproj
  have hmap : cauchyProdMeasure.map (fun s : CauchyProdSpace ↦ s 0) =
      ProbabilityTheory.cauchyMeasure (0 : ℝ) 1 := by
    unfold cauchyProdMeasure; exact Measure.infinitePi_map_eval _ 0
  have hf_meas : AEStronglyMeasurable (id : ℝ → ℝ)
      (cauchyProdMeasure.map fun s : CauchyProdSpace ↦ s 0) := by
    rw [hmap]; exact measurable_id.aestronglyMeasurable
  refine TauCeti.Probability.not_integrable_id_cauchyMeasure 0 one_ne_zero ?_; rw [← hmap]
  exact (integrable_map_measure hf_meas (measurable_pi_apply 0).aemeasurable).mpr hproj
private noncomputable def heavyTailMagNN (k : ℕ) : NNReal :=
  ⟨(3 / 4 : ℝ) * (1 / 4 : ℝ) ^ k, by positivity⟩
@[simp] private lemma coe_heavyTailMagNN (k : ℕ) :
    (heavyTailMagNN k : ℝ) = (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := rfl
private noncomputable def heavyTailMagMeasure : Measure ℕ :=
  Measure.count.withDensity (fun k : ℕ ↦ (heavyTailMagNN k : ℝ≥0∞))
private instance instIsProbabilityMeasureHeavyTailMag :
    IsProbabilityMeasure heavyTailMagMeasure := by
  constructor
  rw [heavyTailMagMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_count]
  have hsum_nn : HasSum heavyTailMagNN 1 := by
    rw [← NNReal.hasSum_coe]
    have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).mul_left
      (3 / 4 : ℝ)
    norm_num at hg; exact hg
  rw [ENNReal.tsum_coe_eq hsum_nn, ENNReal.coe_one]
private noncomputable def heavyTailSignMeasure : Measure Bool :=
  ProbabilityTheory.uniformOn Set.univ
private instance instIsProbabilityMeasureHeavyTailSign :
    IsProbabilityMeasure heavyTailSignMeasure :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- Single-coordinate symmetric heavy-tailed ($L^1 \setminus L^2$) probability law on `ℕ × Bool`. -/
noncomputable def heavyTailLaw : Measure (ℕ × Bool) :=
  heavyTailMagMeasure.prod heavyTailSignMeasure
/-- `heavyTailLaw` is a probability measure on `ℕ × Bool`. -/
instance instIsProbabilityMeasureHeavyTailLaw : IsProbabilityMeasure heavyTailLaw := by
  unfold heavyTailLaw; infer_instance
/-- Heavy-tailed noise vector `(± 2^k) e_0 ∈ ℝ^1` associated to `z : ℕ × Bool`. -/
noncomputable def heavyTailNoiseVec (z : ℕ × Bool) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 ((2 : ℝ) ^ z.1 * if z.2 then (1 : ℝ) else -1)
private lemma integrable_and_integral_heavyTailNoiseVec :
    Integrable heavyTailNoiseVec heavyTailLaw ∧ ∫ z, heavyTailNoiseVec z ∂heavyTailLaw = 0 := by
  have hf1 : Integrable (fun k : ℕ ↦ (2 : ℝ) ^ k) heavyTailMagMeasure := by
    rw [heavyTailMagMeasure,
      integrable_withDensity_iff_integrable_coe_smul (measurable_of_countable _),
      integrable_count_iff]
    refine ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_left (3 / 4 : ℝ)).congr fun k ↦ ?_
    simp only [coe_heavyTailMagNN, smul_eq_mul]
    rw [Real.norm_of_nonneg (by positivity), mul_assoc, ← mul_pow]; norm_num
  have hf2 : Integrable (fun b : Bool ↦ if b then (1 : ℝ) else -1) heavyTailSignMeasure := by
    rw [heavyTailSignMeasure, ← Finset.coe_univ]
    exact Finset.integrable_uniformOn_finset Finset.univ _
  have hint_f2 : (∫ b : Bool, (if b then (1 : ℝ) else -1) ∂heavyTailSignMeasure) = 0 := by
    rw [heavyTailSignMeasure, TauCeti.Probability.integral_uniformOn_univ]; simp
  have hprod : Integrable (fun z : ℕ × Bool ↦ (2 : ℝ) ^ z.1 * if z.2 then (1 : ℝ) else -1)
      heavyTailLaw := hf1.mul_prod hf2
  have hint_prod : (∫ z : ℕ × Bool, ((2 : ℝ) ^ z.1 * if z.2 then (1 : ℝ) else -1)
      ∂heavyTailLaw) = 0 := by
    unfold heavyTailLaw
    rw [integral_prod_mul (fun k : ℕ ↦ (2 : ℝ) ^ k) (fun b : Bool ↦ if b then (1 : ℝ) else -1),
      hint_f2, mul_zero]
  let e0CLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)
  have heq : heavyTailNoiseVec = fun z ↦ e0CLM ((2 : ℝ) ^ z.1 * if z.2 then (1 : ℝ) else -1) := by
    ext ⟨k, b⟩ m; fin_cases m
    cases b <;> simp [heavyTailNoiseVec, e0CLM, ContinuousLinearMap.smulRight_apply]
  rw [heq]; refine ⟨e0CLM.integrable_comp hprod, ?_⟩
  rw [e0CLM.integral_comp_comm hprod, hint_prod, map_zero]
private lemma heavyTailLaw_singleton_true (k : ℕ) :
    heavyTailLaw {(k, true)} = ENNReal.ofReal ((3 / 8 : ℝ) * (1 / 4 : ℝ) ^ k) := by
  have hprod_set : ({(k, true)} : Set (ℕ × Bool)) = ({k} : Set ℕ) ×ˢ ({true} : Set Bool) := by
    ext ⟨a, b⟩; simp
  have hmag : heavyTailMagMeasure {k} = ENNReal.ofReal ((3 / 4 : ℝ) * (1 / 4 : ℝ) ^ k) := by
    rw [heavyTailMagMeasure, withDensity_apply _ (measurableSet_singleton k),
      lintegral_singleton, Measure.count_singleton, mul_one]
    exact ENNReal.ofReal_coe_nnreal.symm
  have hsign : heavyTailSignMeasure {true} = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [heavyTailSignMeasure, ← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]
    simp [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two]
  unfold heavyTailLaw
  rw [hprod_set, Measure.prod_prod, hmag, hsign, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- Infinite-product sample space indexing an i.i.d. copy of `heavyTailLaw` by `u ∈ ℝ^1`. -/
abbrev HeavyTailSpace : Type := EuclideanSpace ℝ (Fin 1) → ℕ × Bool
/-- Infinite-product probability measure of i.i.d. `heavyTailLaw` draws indexed by `ℝ^1`. -/
noncomputable def heavyTailProdMeasure : Measure HeavyTailSpace :=
  Measure.infinitePi (fun _ : EuclideanSpace ℝ (Fin 1) ↦ heavyTailLaw)
/-- `heavyTailProdMeasure` is a probability measure on `HeavyTailSpace`. -/
instance instIsProbabilityMeasureHeavyTailProdMeasure :
    IsProbabilityMeasure heavyTailProdMeasure := by unfold heavyTailProdMeasure; infer_instance
/-- Heavy-tailed (`L^1 \setminus L^2`) antithetic pair `C_0(u) = u + ζ_u`, `C_1(u) = u - ζ_u`. -/
noncomputable def heavyTailCompressor : Fin 2 → Compressor HeavyTailSpace 1 :=
  fun i s u ↦ if i = 0 then u + heavyTailNoiseVec (s u) else u - heavyTailNoiseVec (s u)

/-- Pointwise deterministic restoration `(1 / 2) * (C_0(u) + C_1(u)) = u` for every `s` and `u`. -/
theorem heavyTailCompressor_avgVec (s : HeavyTailSpace) (u : EuclideanSpace ℝ (Fin 1)) :
    avgVec (fun i ↦ heavyTailCompressor i s u) = u := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [avgVec_apply, Fin.sum_univ_two]
  simp only [heavyTailCompressor, ↓reduceIte, h10, Nat.cast_ofNat]
  ext m; simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]; ring

/-- `heavyTailCompressor` belongs to `ℙ(0)` (`IsCorrelatedCompressorFamily · 0`). -/
theorem heavyTailCompressor_isCorrelatedCompressorFamily_zero :
    IsCorrelatedCompressorFamily heavyTailProdMeasure 0 heavyTailCompressor := by
  obtain ⟨hnoise_int, hnoise_zero⟩ := integrable_and_integral_heavyTailNoiseVec
  refine isCorrelatedCompressorFamily_iff.mpr ⟨le_rfl, fun i u ↦ ?_, fun u ↦ ?_⟩
  · have hmap : heavyTailProdMeasure.map (fun s : HeavyTailSpace ↦ s u) = heavyTailLaw := by
      unfold heavyTailProdMeasure; exact Measure.infinitePi_map_eval _ u
    have hcomp_int : Integrable (fun s : HeavyTailSpace ↦ heavyTailNoiseVec (s u))
        heavyTailProdMeasure := (integrable_map_measure
          (by rw [hmap]; exact hnoise_int.aestronglyMeasurable)
          (measurable_pi_apply u).aemeasurable).mp (by rwa [hmap])
    have hcomp_eq : (∫ s : HeavyTailSpace, heavyTailNoiseVec (s u) ∂heavyTailProdMeasure) = 0 :=
      (integral_map (f := heavyTailNoiseVec) (μ := heavyTailProdMeasure)
        (measurable_pi_apply u).aemeasurable
        (by rw [hmap]; exact hnoise_int.aestronglyMeasurable)).symm.trans
        (by rw [hmap, hnoise_zero])
    fin_cases i
    · simp only [Fin.zero_eta, heavyTailCompressor, ↓reduceIte]
      exact ⟨(integrable_const u).add hcomp_int, by
        rw [integral_add (integrable_const u) hcomp_int, integral_const, probReal_univ, one_smul,
          hcomp_eq, add_zero]⟩
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [Fin.mk_one, heavyTailCompressor, h10, ↓reduceIte]
      exact ⟨(integrable_const u).sub hcomp_int, by
        rw [integral_sub (integrable_const u) hcomp_int, integral_const, probReal_univ, one_smul,
          hcomp_eq, sub_zero]⟩
  · simp_rw [heavyTailCompressor_avgVec, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_mul]; exact ⟨integrable_const 0, by simp⟩

/-- `heavyTailCompressor` fails `IsABCompressorFamily` for all `A, B ∈ ℝ` at `u_0 ≠ u_1`. -/
theorem not_isABCompressorFamily_heavyTailCompressor (A B : ℝ) :
    ¬ IsABCompressorFamily heavyTailProdMeasure A B heavyTailCompressor := by
  intro hAB; let u0 : EuclideanSpace ℝ (Fin 1) := 0
  let u1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hu01 : u0 ≠ u1 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h; simp [u0, u1] at h0
  let u : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![u0, u1]
  let g : HeavyTailSpace → ℝ :=
    fun s ↦ ‖avgVec (fun i ↦ heavyTailCompressor i s (u i)) - avgVec u‖ ^ 2
  have hint : Integrable g heavyTailProdMeasure := ((isABCompressorFamily_iff.mp hAB).2.2.2 u).1
  let E : ℕ → Set HeavyTailSpace := fun k ↦ Set.pi ({u0, u1} : Finset (EuclideanSpace ℝ (Fin 1)))
    (fun v ↦ if v = u0 then {(k + 1, true)} else {(0, true)})
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦ MeasurableSet.pi (Finset.countable_toSet _)
    fun v _ ↦ by split_ifs <;> exact measurableSet_singleton _
  have hE_disj : Pairwise (Function.onFun Disjoint E) := fun k₁ k₂ hne ↦
    Set.disjoint_left.mpr fun s hs1 hs2 ↦ by
      have h1 : s u0 = (k₁ + 1, true) := by simpa [E] using hs1 u0 (by simp)
      have h2 : s u0 = (k₂ + 1, true) := by simpa [E] using hs2 u0 (by simp)
      exact hne (Nat.succ.inj (Prod.mk.inj (h1.symm.trans h2)).1)
  have hE_real (k : ℕ) : heavyTailProdMeasure.real (E k) = (9 / 256 : ℝ) * (1 / 4 : ℝ) ^ k := by
    rw [measureReal_def, show heavyTailProdMeasure (E k) = ∏ v ∈ ({u0, u1} : Finset _),
      heavyTailLaw (if v = u0 then {(k + 1, true)} else {(0, true)}) by
        unfold heavyTailProdMeasure
        exact Measure.infinitePi_pi _ (fun v _ ↦ by split_ifs <;> exact measurableSet_singleton _),
      Finset.prod_pair hu01]
    simp only [↓reduceIte, hu01.symm, heavyTailLaw_singleton_true]
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]; ring
  have hg_lower : ∀ (k : ℕ), ∀ s ∈ E k, (1 / 4 : ℝ) * (4 : ℝ) ^ k ≤ g s := fun k s hs ↦ by
    have hs0 : s u0 = (k + 1, true) := by simpa [E] using hs u0 (by simp)
    have hs1 : s u1 = (0, true) := by simpa [E, hu01.symm] using hs u1 (by simp)
    have hcoord : (avgVec (fun i ↦ heavyTailCompressor i s (u i)) - avgVec u) 0 =
        (1 / 2 : ℝ) * ((2 : ℝ) ^ (k + 1) - 1) := by
      rw [avgVec_apply, avgVec_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      change ((2 : ℝ)⁻¹ • ((u0 + heavyTailNoiseVec (s u0)) + (u1 - heavyTailNoiseVec (s u1))) -
          (2 : ℝ)⁻¹ • (u0 + u1)) 0 = (1 / 2 : ℝ) * ((2 : ℝ) ^ (k + 1) - 1)
      rw [hs0, hs1]; simp [u0, u1, heavyTailNoiseVec]; ring
    dsimp only [g]; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, hcoord, Real.norm_eq_abs,
      sq_abs]
    have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hbase : (1 / 2 : ℝ) * (2 : ℝ) ^ k ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ (k + 1) - 1) := by
      rw [pow_succ]; linarith
    have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h14 : (1 / 4 : ℝ) * (4 : ℝ) ^ k = ((1 / 2 : ℝ) * (2 : ℝ) ^ k) ^ 2 := by
      rw [h4, mul_pow]; norm_num
    exact h14.trans_le (pow_le_pow_left₀ (by positivity) hbase 2)
  have hcell : ∀ k : ℕ, (9 / 1024 : ℝ) ≤ ∫ s in E k, g s ∂heavyTailProdMeasure := fun k ↦ by
    have hconst_le := setIntegral_mono_on
      (integrable_const ((1 / 4 : ℝ) * (4 : ℝ) ^ k)).integrableOn hint.integrableOn
      (hE_meas k) (hg_lower k)
    rw [setIntegral_const, smul_eq_mul, hE_real k] at hconst_le
    have hprod_one : (4 : ℝ) ^ k * (1 / 4 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    have hlhs : (9 / 256 : ℝ) * (1 / 4 : ℝ) ^ k * ((1 / 4 : ℝ) * (4 : ℝ) ^ k) = 9 / 1024 := by
      rw [show (9 / 256 : ℝ) * (1 / 4 : ℝ) ^ k * ((1 / 4 : ℝ) * (4 : ℝ) ^ k) =
        (9 / 1024 : ℝ) * ((4 : ℝ) ^ k * (1 / 4 : ℝ) ^ k) by ring, hprod_one, mul_one]
    linarith
  let N : ℕ := ⌈(∫ s, g s ∂heavyTailProdMeasure) * (1024 / 9 : ℝ)⌉₊ + 1
  have hsum_le : ∑ k ∈ Finset.range N, (∫ s in E k, g s ∂heavyTailProdMeasure) ≤
      ∫ s, g s ∂heavyTailProdMeasure := by
    rw [← integral_biUnion_finset (Finset.range N) (fun k _ ↦ hE_meas k)
      (fun k₁ _ k₂ _ hne ↦ hE_disj hne) (fun k _ ↦ hint.integrableOn)]
    exact setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hN_lower : (N : ℝ) * (9 / 1024 : ℝ) ≤
      ∑ k ∈ Finset.range N, (∫ s in E k, g s ∂heavyTailProdMeasure) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.range N) fun k _ ↦ hcell k
  have hceil : (∫ s, g s ∂heavyTailProdMeasure) * (1024 / 9 : ℝ) < (N : ℝ) := by
    simp only [N, Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil ((∫ s, g s ∂heavyTailProdMeasure) * (1024 / 9 : ℝ))]
  linarith

/-- Strict separation `ℙ(0) ⊈ ⋃_{A, B} 𝕌(A, B)` on `n = 2` workers in dimension `d = 1`. -/
theorem exists_correlated_zero_not_ab :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (C : Fin 2 → Compressor Ω 1),
      IsCorrelatedCompressorFamily P 0 C ∧ ∀ A B : ℝ, ¬ IsABCompressorFamily P A B C :=
  ⟨HeavyTailSpace, inferInstance, heavyTailProdMeasure, inferInstance, heavyTailCompressor,
    heavyTailCompressor_isCorrelatedCompressorFamily_zero,
    not_isABCompressorFamily_heavyTailCompressor⟩

/-! ### 5. Appendix A: Lemmas on Unbiased, Independent, and Concrete Compressor Families -/

/-- Any `n`-tuple (`0 < n`) of unbiased compressors `C_i ∈ 𝕌(ω)` belongs to `ℙ(ω)`. -/
theorem lemma_theta_same {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n) {ω : ℝ} {C : Fin n → Compressor Ω d}
    (hC : ∀ i, IsUnbiasedCompressor P ω (C i)) : IsCorrelatedCompressorFamily P ω C := by
  refine isCorrelatedCompressorFamily_iff.mpr
    ⟨(hC ⟨0, hn⟩).nonneg, fun i x ↦ ⟨(hC i).integrable x, (hC i).integral_eq x⟩, fun x ↦ ?_⟩
  let Δ : Fin n → Ω → EuclideanSpace ℝ (Fin d) := fun i s ↦ C i s x - x
  have hΔ_L2 : ∀ i, MemLp (Δ i) 2 P := fun i ↦ ((hC i).memLp x).sub (memLp_const x)
  have havg_L2 : MemLp (fun s ↦ avgVec (fun i ↦ Δ i s)) 2 P := by
    simp only [avgVec_apply]
    exact (memLp_finsetSum Finset.univ fun i _ ↦ hΔ_L2 i).const_smul (n : ℝ)⁻¹
  simp_rw [fun s ↦ (avgVec_sub_const hn (fun i ↦ C i s x) x).symm]
  have hint_sq : Integrable (fun s ↦ ‖avgVec (fun i ↦ Δ i s)‖ ^ 2) P :=
    havg_L2.integrable_norm_pow (by norm_num)
  have hint_rhs : Integrable (fun s ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δ i s‖ ^ 2) P :=
    (integrable_sum_finset Finset.univ fun i _ ↦
      (hΔ_L2 i).integrable_norm_pow (by norm_num)).const_mul (n : ℝ)⁻¹
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; refine ⟨hint_sq, ?_⟩
  calc ∫ s, ‖avgVec (fun i ↦ Δ i s)‖ ^ 2 ∂P
      ≤ ∫ s, ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δ i s‖ ^ 2) ∂P :=
        integral_mono hint_sq hint_rhs fun s ↦ norm_avgVec_sq_le (fun i ↦ Δ i s)
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ s, ‖Δ i s‖ ^ 2 ∂P := by
        rw [integral_const_mul, integral_sum_finset Finset.univ fun i _ ↦
          (hΔ_L2 i).integrable_norm_pow (by norm_num)]
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, ω * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ (hC i).integral_norm_sub_sq_le x)
        (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = ω * ‖x‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul, hn']

/-- Mutually independent unbiased compressors `C_i ∈ 𝕌(ω)` (`0 < n`) belong to `ℙ(ω / n)`. -/
theorem lemma_theta_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n) {ω : ℝ} {C : Fin n → Compressor Ω d}
    (hC : ∀ i, IsUnbiasedCompressor P ω (C i)) (hind : AreIndependentCompressors P C) :
    IsCorrelatedCompressorFamily P (ω / (n : ℝ)) C := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine isCorrelatedCompressorFamily_iff.mpr ⟨div_nonneg (hC ⟨0, hn⟩).nonneg hn_pos.le,
    fun i x ↦ ⟨(hC i).integrable x, (hC i).integral_eq x⟩, fun x ↦ ?_⟩
  let Δ : Fin n → Ω → EuclideanSpace ℝ (Fin d) := fun i s ↦ C i s x - x
  have hΔ_L2 : ∀ i, MemLp (Δ i) 2 P := fun i ↦ ((hC i).memLp x).sub (memLp_const x)
  have hΔ_zero : ∀ i, ∫ s, Δ i s ∂P = 0 := fun i ↦ by
    rw [integral_sub ((hC i).integrable x) (integrable_const x), (hC i).integral_eq x,
      integral_const, probReal_univ, one_smul, sub_self]
  have hΔ_indep : ProbabilityTheory.iIndepFun Δ P := (areIndependentCompressors_iff.mp hind
    (fun _ ↦ x)).comp (fun _ z ↦ z - x) (fun _ ↦ measurable_id.sub measurable_const)
  have horth : ∀ {i j : Fin n}, i ≠ j → ∫ s, ⟪Δ i s, Δ j s⟫_ℝ ∂P = 0 := fun {i j} hij ↦ by
    have hij_indep : IndepFun (Δ i) (Δ j) P := hΔ_indep.indepFun hij
    let πk : Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun k ↦ EuclideanSpace.proj k
    simp_rw [show ∀ s, ⟪Δ i s, Δ j s⟫_ℝ = ∑ k : Fin d, πk k (Δ i s) * πk k (Δ j s) from
      fun s ↦ by rw [PiLp.inner_apply]; simp [πk, mul_comm]]
    rw [integral_sum_finset (f := fun k s ↦ πk k (Δ i s) * πk k (Δ j s)) Finset.univ fun k _ ↦
      ((πk k).comp_memLp' (hΔ_L2 i)).integrable_mul ((πk k).comp_memLp' (hΔ_L2 j))]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk_indep : IndepFun (fun s ↦ πk k (Δ i s)) (fun s ↦ πk k (Δ j s)) P :=
      hij_indep.comp (πk k).measurable (πk k).measurable
    rw [hk_indep.integral_fun_mul_eq_mul_integral
      ((πk k).continuous.comp_aestronglyMeasurable (hΔ_L2 i).aestronglyMeasurable)
      ((πk k).continuous.comp_aestronglyMeasurable (hΔ_L2 j).aestronglyMeasurable)]
    have hi_zero : ∫ s, πk k (Δ i s) ∂P = 0 := by
      rw [(πk k).integral_comp_comm ((hΔ_L2 i).integrable one_le_two), hΔ_zero i, map_zero]
    rw [hi_zero, zero_mul]
  have havg_pt : ∀ s, avgVec (fun i ↦ C i s x) - x = avgVec (fun i ↦ Δ i s) :=
    fun s ↦ (avgVec_sub_const hn (fun i ↦ C i s x) x).symm
  have havg_L2 : MemLp (fun s ↦ avgVec (fun i ↦ Δ i s)) 2 P := by
    simp only [avgVec_apply]
    exact (memLp_finsetSum Finset.univ fun i _ ↦ hΔ_L2 i).const_smul (n : ℝ)⁻¹
  simp_rw [havg_pt]; refine ⟨havg_L2.integrable_norm_pow (by norm_num), ?_⟩
  have hexp : ∀ s, ‖avgVec (fun i ↦ Δ i s)‖ ^ 2 = ((n : ℝ)⁻¹) ^ 2 *
      (∑ i : Fin n, ‖Δ i s‖ ^ 2 + ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ⟪Δ i s, Δ j s⟫_ℝ) :=
      fun s ↦ by
    rw [avgVec_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), mul_pow,
      ← real_inner_self_eq_norm_sq, sum_inner]
    have hinner_i : ∀ i : Fin n, ⟪Δ i s, ∑ j : Fin n, Δ j s⟫_ℝ =
        ‖Δ i s‖ ^ 2 + ∑ j ∈ Finset.univ.erase i, ⟪Δ i s, Δ j s⟫_ℝ := fun i ↦ by
      rw [inner_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        real_inner_self_eq_norm_sq]
    simp_rw [hinner_i, Finset.sum_add_distrib]
  have hint_diag : ∀ i ∈ (Finset.univ : Finset (Fin n)), Integrable (fun s ↦ ‖Δ i s‖ ^ 2) P :=
    fun i _ ↦ (hΔ_L2 i).integrable_norm_pow (by norm_num)
  have hint_off : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun s ↦ ∑ j ∈ Finset.univ.erase i, ⟪Δ i s, Δ j s⟫_ℝ) P :=
    fun i _ ↦ integrable_sum_finset (Finset.univ.erase i) fun j _ ↦
      (hΔ_L2 i).integrable_inner (𝕜 := ℝ) (hΔ_L2 j)
  simp_rw [hexp]
  rw [integral_const_mul, integral_add (integrable_sum_finset Finset.univ hint_diag)
      (integrable_sum_finset Finset.univ hint_off),
    integral_sum_finset Finset.univ hint_diag, integral_sum_finset Finset.univ hint_off]
  have hoff_zero : ∑ i : Fin n, ∫ s, (∑ j ∈ Finset.univ.erase i, ⟪Δ i s, Δ j s⟫_ℝ) ∂P = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_sum_finset (Finset.univ.erase i) fun j _ ↦
      (hΔ_L2 i).integrable_inner (𝕜 := ℝ) (hΔ_L2 j)]
    exact Finset.sum_eq_zero fun j hj ↦ horth (Finset.ne_of_mem_erase hj).symm
  rw [hoff_zero, add_zero]
  calc ((n : ℝ)⁻¹) ^ 2 * ∑ i : Fin n, ∫ s, ‖Δ i s‖ ^ 2 ∂P
      ≤ ((n : ℝ)⁻¹) ^ 2 * ∑ _i : Fin n, ω * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ (hC i).integral_norm_sub_sq_le x) (sq_nonneg _)
    _ = (ω / (n : ℝ)) * ‖x‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']

private lemma isUnbiasedCompressor_uniformOn_of_norm_sq {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω]
    [IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set Ω))]
    {d : ℕ} {c : ℝ} {C : Compressor Ω d} (hc : 1 ≤ c)
    (hunb : ∀ x, ∫ s, C s x ∂ProbabilityTheory.uniformOn (Set.univ : Set Ω) = x)
    (hnorm2 : ∀ x, ∫ s, ‖C s x‖ ^ 2 ∂ProbabilityTheory.uniformOn (Set.univ : Set Ω) =
      c * ‖x‖ ^ 2) :
    IsUnbiasedCompressor (ProbabilityTheory.uniformOn (Set.univ : Set Ω)) (c - 1) C := by
  refine isUnbiasedCompressor_iff.mpr ⟨by linarith, fun x ↦ ?_⟩
  have hL2 : MemLp (fun s ↦ C s x) 2 (ProbabilityTheory.uniformOn (Set.univ : Set Ω)) :=
    memLp_two_uniformOn_univ _
  have hvd := variance_decomp hL2 0; simp only [sub_zero, hunb x] at hvd
  exact ⟨hL2, hunb x, by linarith [hnorm2 x]⟩
private lemma isCorrelatedCompressorFamily_zero_of_hasExactAvg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n d : ℕ} {ω : ℝ} {C : Fin n → Compressor Ω d}
    (hunb : ∀ i, IsUnbiasedCompressor P ω (C i))
    (havg : ∀ s, HasExactAvg (fun i ↦ C i s)) : IsCorrelatedCompressorFamily P 0 C := by
  refine isCorrelatedCompressorFamily_iff.mpr
    ⟨le_rfl, fun i x ↦ ⟨(hunb i).integrable x, (hunb i).integral_eq x⟩, fun x ↦ ?_⟩
  simp_rw [fun s ↦ hasExactAvg_iff.mp (havg s) x, sub_self, norm_zero,
    zero_pow (by norm_num : 2 ≠ 0), zero_mul]
  exact ⟨integrable_const 0, by simp⟩
/-- Single `RandK` belongs to `𝕌(d / K - 1)` under `randKMeasure hKd` for `1 ≤ K ≤ d`. -/
theorem randK_isUnbiasedCompressor {d K : ℕ} (hK1 : 1 ≤ K) (hKd : K ≤ d) :
    IsUnbiasedCompressor (randKMeasure hKd) ((d : ℝ) / (K : ℝ) - 1) (randK (d := d) K) := by
  have hK_real_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.one_pos hK1)
  refine (isUnbiasedCompressor_def _ _ _).mpr ⟨sub_nonneg.mpr
    ((one_le_div hK_real_pos).mpr (Nat.cast_le.mpr hKd)), ?_⟩
  rw [randKMeasure_def, randK_def]
  simpa [Fintype.card_fin] using
    Optimization.isUnbiasedCompressor_randK (ι := Fin d) hK1 (by simpa [Fintype.card_fin] using hKd)

/-- `SameRandK` belongs to `𝕌(d / K - 1)` worker-wise and `ℙ(d / K - 1)` jointly for `0 < n` and
`1 ≤ K ≤ d`. -/
theorem sameRandK_mem_U_and_P {n d K : ℕ} (hn : 0 < n) (hK1 : 1 ≤ K) (hKd : K ≤ d) :
    (∀ i : Fin n, IsUnbiasedCompressor (randKMeasure hKd) ((d : ℝ) / (K : ℝ) - 1)
      (sameRandK (n := n) K i)) ∧
      IsCorrelatedCompressorFamily (randKMeasure hKd) ((d : ℝ) / (K : ℝ) - 1)
        (sameRandK (n := n) K) := by
  have hunb : ∀ i : Fin n, IsUnbiasedCompressor (randKMeasure hKd) ((d : ℝ) / (K : ℝ) - 1)
      (sameRandK (n := n) K i) := fun _ ↦ randK_isUnbiasedCompressor hK1 hKd
  exact ⟨hunb, lemma_theta_same hn hunb⟩

private lemma isUnbiasedCompressor_comp_measureMap {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsFiniteMeasure P'] {d : ℕ} {ω : ℝ}
    {C' : Compressor Ω' d} (hC' : IsUnbiasedCompressor P' ω C') {φ : Ω → Ω'}
    (hφ : Measurable φ) (hmap : P.map φ = P') :
    IsUnbiasedCompressor P ω (fun s x ↦ C' (φ s) x) := by
  refine isUnbiasedCompressor_iff.mpr ⟨hC'.nonneg, fun x ↦ ?_⟩
  have hL2₀ := hC'.memLp x
  have hL2 : MemLp ((fun s' ↦ C' s' x) ∘ φ) 2 P := by
    rwa [← memLp_map_measure_iff (by rw [hmap]; exact hL2₀.aestronglyMeasurable)
      hφ.aemeasurable, hmap]
  have heq : ∫ s, C' (φ s) x ∂P = x := by
    rw [← integral_map (f := fun s' ↦ C' s' x) hφ.aemeasurable
      (by rw [hmap]; exact hL2₀.aestronglyMeasurable), hmap]
    exact hC'.integral_eq x
  have hvar : ∫ s, ‖C' (φ s) x - x‖ ^ 2 ∂P ≤ ω * ‖x‖ ^ 2 := by
    rw [← integral_map (f := fun s' ↦ ‖C' s' x - x‖ ^ 2) hφ.aemeasurable
      (by rw [hmap]; exact ((hL2₀.sub (memLp_const x)).integrable_norm_pow
        (by norm_num)).aestronglyMeasurable), hmap]
    exact hC'.integral_norm_sub_sq_le x
  exact ⟨hL2, heq, hvar⟩

/-- Independent `RandK` across `n` workers (`0 < n`, `1 ≤ K ≤ d`) is mutually independent,
belongs to `𝕌(d / K - 1)` worker-wise, and belongs to `ℙ((d / K - 1) / n)` jointly. -/
theorem indepRandK_mem_U_and_P {n d K : ℕ} (hn : 0 < n) (hK1 : 1 ≤ K) (hKd : K ≤ d) :
    AreIndependentCompressors (indepRandKMeasure n hKd) (indepRandK (n := n) (d := d) K) ∧
      (∀ i : Fin n, IsUnbiasedCompressor (indepRandKMeasure n hKd) ((d : ℝ) / (K : ℝ) - 1)
        (indepRandK (n := n) K i)) ∧
      IsCorrelatedCompressorFamily (indepRandKMeasure n hKd)
        (((d : ℝ) / (K : ℝ) - 1) / (n : ℝ)) (indepRandK (n := n) K) := by
  have hind := areIndependentCompressors_indepRandK (n := n) hKd
  have hpi : indepRandKMeasure n hKd = Measure.infinitePi (fun _ : Fin n ↦ randKMeasure hKd) := by
    rw [indepRandKMeasure_def, Measure.infinitePi_eq_pi]
  have hunb : ∀ i : Fin n, IsUnbiasedCompressor (indepRandKMeasure n hKd)
      ((d : ℝ) / (K : ℝ) - 1) (indepRandK (n := n) K i) := fun i ↦
    isUnbiasedCompressor_comp_measureMap (randK_isUnbiasedCompressor hK1 hKd)
      (measurable_pi_apply i)
      (by rw [hpi]; exact Measure.infinitePi_map_eval (fun _ : Fin n ↦ randKMeasure hKd) i)
  exact ⟨hind, hunb, lemma_theta_indep hn hunb hind⟩

/-- Subtype `RandK` belongs to `𝕌(d / K - 1)` under `randKSubMeasure hKd` for `1 ≤ K ≤ d`. -/
theorem randKSub_isUnbiasedCompressor {d K : ℕ} (hK1 : 1 ≤ K) (hKd : K ≤ d) :
    IsUnbiasedCompressor (randKSubMeasure hKd) ((d : ℝ) / (K : ℝ) - 1) (randKSub (d := d) K) :=
  isUnbiasedCompressor_comp_measureMap (randK_isUnbiasedCompressor hK1 hKd)
    measurable_subtype_coe (map_subtypeVal_randKSubMeasure hKd)

/-- Subtype `SameRandK` belongs to `𝕌(d / K - 1)` worker-wise and `ℙ(d / K - 1)` jointly for
`0 < n` and `1 ≤ K ≤ d`. -/
theorem sameRandKSub_mem_U_and_P {n d K : ℕ} (hn : 0 < n) (hK1 : 1 ≤ K) (hKd : K ≤ d) :
    (∀ i : Fin n, IsUnbiasedCompressor (randKSubMeasure hKd) ((d : ℝ) / (K : ℝ) - 1)
      (sameRandKSub (n := n) K i)) ∧
      IsCorrelatedCompressorFamily (randKSubMeasure hKd) ((d : ℝ) / (K : ℝ) - 1)
        (sameRandKSub (n := n) K) := by
  have hunb : ∀ i : Fin n, IsUnbiasedCompressor (randKSubMeasure hKd) ((d : ℝ) / (K : ℝ) - 1)
      (sameRandKSub (n := n) K i) := fun _ ↦ randKSub_isUnbiasedCompressor hK1 hKd
  exact ⟨hunb, lemma_theta_same hn hunb⟩

/-- Independent subtype `RandK` across `n` workers (`0 < n`, `1 ≤ K ≤ d`) is mutually independent,
belongs to `𝕌(d / K - 1)` worker-wise, and belongs to `ℙ((d / K - 1) / n)` jointly. -/
theorem indepRandKSub_mem_U_and_P {n d K : ℕ} (hn : 0 < n) (hK1 : 1 ≤ K) (hKd : K ≤ d) :
    AreIndependentCompressors (indepRandKSubMeasure n hKd) (indepRandKSub (n := n) (d := d) K) ∧
      (∀ i : Fin n, IsUnbiasedCompressor (indepRandKSubMeasure n hKd) ((d : ℝ) / (K : ℝ) - 1)
        (indepRandKSub (n := n) K i)) ∧
      IsCorrelatedCompressorFamily (indepRandKSubMeasure n hKd)
        (((d : ℝ) / (K : ℝ) - 1) / (n : ℝ)) (indepRandKSub (n := n) K) := by
  have hind := areIndependentCompressors_indepRandKSub (n := n) hKd
  have hpi : indepRandKSubMeasure n hKd =
      Measure.infinitePi (fun _ : Fin n ↦ randKSubMeasure hKd) := by
    rw [indepRandKSubMeasure_def, Measure.infinitePi_eq_pi]
  have hunb : ∀ i : Fin n, IsUnbiasedCompressor (indepRandKSubMeasure n hKd)
      ((d : ℝ) / (K : ℝ) - 1) (indepRandKSub (n := n) K i) := fun i ↦
    isUnbiasedCompressor_comp_measureMap (randKSub_isUnbiasedCompressor hK1 hKd)
      (measurable_pi_apply i)
      (by rw [hpi]; exact Measure.infinitePi_map_eval (fun _ : Fin n ↦ randKSubMeasure hKd) i)
  exact ⟨hind, hunb, lemma_theta_indep hn hunb hind⟩

/-- `PermK` (`d = q * n`, `0 < n`, `0 < q`) belongs to `𝕌(n - 1)` worker-wise and `ℙ(0)` jointly. -/
theorem permK_mem_U_and_P {n q d : ℕ} (hn : 0 < n) (hq : 0 < q) (hd : d = q * n) :
    (∀ i : Fin n, IsUnbiasedCompressor (permKMeasure d) ((n : ℝ) - 1) (permK hd i)) ∧
      IsCorrelatedCompressorFamily (permKMeasure d) 0 (permK hd) := by
  have hd_pos : 0 < d := hd ▸ Nat.mul_pos hq hn
  have hd_real_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hd_cast : (d : ℝ) = (q : ℝ) * (n : ℝ) := by exact_mod_cast hd
  have hunb : ∀ i : Fin n, IsUnbiasedCompressor (permKMeasure d) ((n : ℝ) - 1) (permK hd i) :=
      fun i ↦ by
    rw [permKMeasure_def]
    refine isUnbiasedCompressor_uniformOn_of_norm_sq (by exact_mod_cast hn)
      (fun x ↦ ?_) (fun x ↦ ?_)
    · rw [← permKMeasure_def]; simp_rw [permK_apply]
      rw [integral_smul, integral_sum_finset Finset.univ fun r _ ↦ by
        rw [permKMeasure_def, ← Finset.coe_univ]
        exact Finset.integrable_uniformOn_finset Finset.univ _]
      have hterm : ∀ r : Fin q, (∫ π, x (π (permKIdx hd i r)) •
          EuclideanSpace.single (π (permKIdx hd i r)) (1 : ℝ) ∂permKMeasure d) =
          (d : ℝ)⁻¹ • x := fun r ↦ by
        rw [integral_permKMeasure_apply (permKIdx hd i r)
          (fun k ↦ x k • EuclideanSpace.single k (1 : ℝ)), sum_coord_single]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ q, smul_smul]
      have hscalar : (n : ℝ) * ((q : ℝ) * (d : ℝ)⁻¹) = 1 := by
        rw [hd_cast]; field_simp [hd_real_pos.ne']
      rw [hscalar, one_smul]
    · rw [← permKMeasure_def]
      have hpt : ∀ π : Equiv.Perm (Fin d),
          ‖permK hd i π x‖ ^ 2 = (n : ℝ) ^ 2 * ∑ r : Fin q, (x (π (permKIdx hd i r))) ^ 2 :=
          fun π ↦ by
        have hmap : permK hd i π x = (n : ℝ) • ∑ k ∈ Finset.univ.map (permKWorkerEmb hd i π),
            x k • EuclideanSpace.single k (1 : ℝ) := by rw [permK_apply, Finset.sum_map]; rfl
        rw [hmap, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n), mul_pow,
          norm_sq_sum_single_finset, Finset.sum_map]; rfl
      simp_rw [hpt]; rw [integral_const_mul, integral_sum_finset Finset.univ fun r _ ↦ by
        rw [permKMeasure_def, ← Finset.coe_univ]
        exact Finset.integrable_uniformOn_finset Finset.univ _]
      have hterm2 : ∀ r : Fin q,
          (∫ π, (x (π (permKIdx hd i r))) ^ 2 ∂permKMeasure d) = (d : ℝ)⁻¹ * ‖x‖ ^ 2 := fun r ↦ by
        rw [integral_permKMeasure_apply (permKIdx hd i r) (fun k ↦ (x k) ^ 2),
          smul_eq_mul, sum_sq_apply_eq_norm_sq]
      simp_rw [hterm2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hd_cast]; have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; field_simp [hq_ne, hn_ne]
  exact ⟨hunb, isCorrelatedCompressorFamily_zero_of_hasExactAvg hunb (hasExactAvg_permK hn hd)⟩

/-- `PermK` for `1 ≤ d ≤ n` (`permKSmall`) belongs to `𝕌(n / ⌊n / d⌋ - 1)` (hence `𝕌(n - 1)`)
worker-wise and `ℙ(0)` jointly under `permKMeasure n`. -/
theorem permKSmall_mem_U_and_P {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n) :
    (∀ i : Fin n, IsUnbiasedCompressor (permKMeasure n) ((n : ℝ) / ((n / d : ℕ) : ℝ) - 1)
      (permKSmall hd hdn i)) ∧
    (∀ i : Fin n, IsUnbiasedCompressor (permKMeasure n) ((n : ℝ) - 1) (permKSmall hd hdn i)) ∧
    IsCorrelatedCompressorFamily (permKMeasure n) 0 (permKSmall hd hdn) := by
  have hn : 0 < n := hd.trans_le hdn; have hq : 0 < n / d := Nat.div_pos hdn hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hq_pos : (0 : ℝ) < (n / d : ℕ) := Nat.cast_pos.mpr hq
  have hω_le : (n : ℝ) / ((n / d : ℕ) : ℝ) - 1 ≤ (n : ℝ) - 1 := by
    have hq1 : (1 : ℝ) ≤ (n / d : ℕ) := by exact_mod_cast hq
    linarith [div_le_div_of_nonneg_left hn_pos.le zero_lt_one hq1]
  have hunb_sharp : ∀ i : Fin n, IsUnbiasedCompressor (permKMeasure n)
      ((n : ℝ) / ((n / d : ℕ) : ℝ) - 1) (permKSmall hd hdn i) := fun i ↦ by
    rw [permKMeasure_def]
    refine isUnbiasedCompressor_uniformOn_of_norm_sq
      ((one_le_div hq_pos).mpr (Nat.cast_le.mpr (Nat.div_le_self n d))) (fun x ↦ ?_) (fun x ↦ ?_)
    · rw [← permKMeasure_def]; change ∫ π, permKSmallSlot hd (π i) x ∂permKMeasure n = x
      rw [integral_permKMeasure_apply i (fun k ↦ permKSmallSlot hd k x)]
      exact avg_permKSmallSlot hd hdn x
    · rw [← permKMeasure_def]; change ∫ π, ‖permKSmallSlot hd (π i) x‖ ^ 2 ∂permKMeasure n = _
      rw [integral_permKMeasure_apply i (fun k ↦ ‖permKSmallSlot hd k x‖ ^ 2), smul_eq_mul]
      have hslot_sq : ∀ k : Fin n, ‖permKSmallSlot hd k x‖ ^ 2 =
          if k.1 < (n / d) * d then
            ((n : ℝ) / ((n / d : ℕ) : ℝ)) ^ 2 * (x ⟨k.1 % d, Nat.mod_lt k.1 hd⟩) ^ 2
          else 0 := fun k ↦ by
        dsimp only [permKSmallSlot]; split_ifs with hlt
        · rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
            Real.norm_eq_abs, mul_pow, sq_abs, PiLp.norm_single, norm_one, one_pow, mul_one]
        · simp
      simp_rw [hslot_sq]
      rw [sum_active_slots (n := n) hd
        (fun c : Fin d ↦ ((n : ℝ) / ((n / d : ℕ) : ℝ)) ^ 2 * (x c) ^ 2),
        nsmul_eq_mul, ← Finset.mul_sum, sum_sq_apply_eq_norm_sq]
      field_simp [hn_pos.ne', hq_pos.ne']
  have hunb_n : ∀ i : Fin n, IsUnbiasedCompressor (permKMeasure n) ((n : ℝ) - 1)
      (permKSmall hd hdn i) := fun i ↦ (hunb_sharp i).mono hω_le
  exact ⟨hunb_sharp, hunb_n,
    isCorrelatedCompressorFamily_zero_of_hasExactAvg hunb_n (hasExactAvg_permKSmall hd hdn)⟩

/-! ### 6. Appendix B: Rescaling Unbiased Compressors into Biased Compressors -/

/-- Rescaling any unbiased compressor `C ∈ 𝕌(ω)` by `(ω + 1)⁻¹` gives
`(ω + 1)⁻¹ • C ∈ 𝔹((ω + 1)⁻¹)`. -/
theorem IsUnbiasedCompressor.smul_inv_add_one_isBiasedCompressor {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {ω : ℝ}
    {C : Compressor Ω d} (hC : IsUnbiasedCompressor P ω C) :
    IsBiasedCompressor P (ω + 1)⁻¹ (fun s x ↦ (ω + 1)⁻¹ • C s x) := by
  have hω0 : 0 ≤ ω := hC.nonneg; have hω1_pos : 0 < ω + 1 := by linarith
  have hα_pos : 0 < (ω + 1)⁻¹ := inv_pos.mpr hω1_pos
  refine isBiasedCompressor_iff.mpr ⟨hα_pos, inv_le_one_of_one_le₀ (by linarith), fun x ↦ ?_⟩
  have hL2 : MemLp (fun s ↦ (ω + 1)⁻¹ • C s x) 2 P := (hC.memLp x).const_smul (ω + 1)⁻¹
  refine ⟨hL2, ?_⟩; have hvd := variance_decomp hL2 x
  rw [show (∫ s', (ω + 1)⁻¹ • C s' x ∂P) = (ω + 1)⁻¹ • x by rw [integral_smul, hC.integral_eq x]]
    at hvd
  have hvar_part : ∫ s, ‖(ω + 1)⁻¹ • C s x - (ω + 1)⁻¹ • x‖ ^ 2 ∂P ≤
      ((ω + 1)⁻¹) ^ 2 * (ω * ‖x‖ ^ 2) := by
    have hpt : ∀ s, ‖(ω + 1)⁻¹ • C s x - (ω + 1)⁻¹ • x‖ ^ 2 =
        ((ω + 1)⁻¹) ^ 2 * ‖C s x - x‖ ^ 2 := fun s ↦ by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hα_pos.le, mul_pow]
    simp_rw [hpt]; rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hC.integral_norm_sub_sq_le x) (sq_nonneg _)
  have hbias_part : ‖(ω + 1)⁻¹ • x - x‖ ^ 2 = ((ω + 1)⁻¹ - 1) ^ 2 * ‖x‖ ^ 2 := by
    rw [show (ω + 1)⁻¹ • x - x = ((ω + 1)⁻¹ - 1) • x by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have halg : ((ω + 1)⁻¹) ^ 2 * (ω * ‖x‖ ^ 2) + ((ω + 1)⁻¹ - 1) ^ 2 * ‖x‖ ^ 2 =
      (1 - (ω + 1)⁻¹) * ‖x‖ ^ 2 := by field_simp [hω1_pos.ne']; ring
  linarith

end Papers.arxiv_2402_06412
