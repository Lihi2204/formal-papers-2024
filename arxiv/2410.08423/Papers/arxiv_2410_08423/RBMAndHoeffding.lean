module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youngwoo Kwon, Qian Qin, Guanyang Wang,
   Yuchen Wei, "A phase transition in sampling from Restricted Boltzmann Machines",
   arXiv:2410.08423, https://arxiv.org/abs/2410.08423, DOI: https://doi.org/10.1214/25-aap2265.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2410_08423.Defs
import PaperLib.Probability.Coupling.DoeblinMinorization
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Moments.SubGaussian
/-!
# RBM Gibbs Sampler Reduction, Mixing Time Properties, and Hoeffding Concentration

Reduction from the bipartite RBM Gibbs sampler to the binomial Markov chain on `Ω_n`, mixing-time
monotonicity and submultiplicativity, and Hoeffding concentration and `L¹` deviation bounds for
`K_{c,n}` in `arXiv:2410.08423`.
-/
public section
namespace Papers.arxiv_2410_08423
open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology unitInterval

private lemma sum_layer_boltzmann_mul {n n' : ℕ} (W : Matrix (Fin n) (Fin n') ℝ)
    (a : Fin n → ℝ) (b : Fin n' → ℝ) (yh : Fin n' → Fin 2) (yv' : Fin n → Fin 2) :
    (∑ yv, Real.exp (-rbmEnergy W a b (yv, yh))) * rbmVisibleWeight W a yh yv' =
      Real.exp (-rbmEnergy W a b (yv', yh)) := by
  let u : Fin n → ℝ := fun i ↦ a i + ∑ j, W i j * bitReal (yh j)
  have henergy (yv : Fin n → Fin 2) : -rbmEnergy W a b (yv, yh) =
      (∑ j, b j * bitReal (yh j)) + ∑ i, bitReal (yv i) * u i := by
    rw [rbmEnergy_def]
    have hmul : (∑ i, bitReal (yv i) * u i) =
        (∑ i, a i * bitReal (yv i)) + ∑ i, ∑ j, bitReal (yv i) * W i j * bitReal (yh j) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [u]; rw [mul_add, Finset.mul_sum]
      exact congrArg₂ _ (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    linarith
  have hpi : (∑ z : Fin n → Fin 2, Real.exp (∑ i, bitReal (z i) * u i)) =
      ∏ i, (1 + Real.exp (u i)) := by
    simp_rw [Real.exp_sum]
    have hp := (Finset.prod_univ_sum (t := fun _ : Fin n ↦ (Finset.univ : Finset (Fin 2)))
      (f := fun i q ↦ Real.exp (bitReal q * u i))).symm
    rw [Fintype.piFinset_univ] at hp
    exact hp.trans (Finset.prod_congr rfl fun _ _ ↦ by simp [Fin.sum_univ_two])
  have hw : rbmVisibleWeight W a yh yv' =
      (∏ i, Real.exp (bitReal (yv' i) * u i)) / ∏ i, (1 + Real.exp (u i)) := by
    rw [rbmVisibleWeight_def, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rcases Fin.exists_fin_two.mp ⟨yv' i, rfl⟩ with h | h <;>
      [simp [h, u, one_sub_sigmoid_eq]; simp [h, u, sigmoid_eq_exp_div]]
  have hden : (∏ i, (1 + Real.exp (u i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
  simp_rw [henergy, Real.exp_add, ← Finset.mul_sum, hpi, hw]
  rw [mul_assoc, mul_div_cancel₀ _ hden, ← Real.exp_sum, ← Real.exp_add]
/-- `rbmMeasure W a b` is invariant under `rbmGibbsKernel W a b`. -/
theorem rbmGibbsKernel_invariant {n n' : ℕ} (W : Matrix (Fin n) (Fin n') ℝ) (a : Fin n → ℝ)
    (b : Fin n' → ℝ) : (rbmGibbsKernel W a b).Invariant (rbmMeasure W a b) := by
  have htr (yv : Fin n → Fin 2) (yh : Fin n' → Fin 2) :
      rbmEnergy W.transpose b a (yh, yv) = rbmEnergy W a b (yv, yh) := by
    rw [rbmEnergy_def, rbmEnergy_def, Finset.sum_comm (s := Finset.univ) (t := Finset.univ),
      show (∑ i, ∑ j, bitReal (yh j) * W.transpose j i * bitReal (yv i)) =
        ∑ i, ∑ j, bitReal (yv i) * W i j * bitReal (yh j) from
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          simp [Matrix.transpose_apply]; ring]; ring
  rw [rbmGibbsKernel_def, rbmMeasure_def, Kernel.invariant_ofPMF_toMeasure_iff]; intro y'
  rw [tsum_fintype]
  have hZ : 0 ≤ (rbmPartition W a b)⁻¹ := inv_nonneg.mpr (rbmPartition_pos W a b).le
  simp_rw [show ∀ y : RBMConfig n n', rbmPMF W a b y * rbmGibbsPMF W a b y y' =
    ENNReal.ofReal ((rbmPartition W a b)⁻¹ * (Real.exp (-rbmEnergy W a b y) *
      (rbmVisibleWeight W a y.2 y'.1 * rbmHiddenWeight W b y'.1 y'.2))) from fun y ↦ by
    rw [rbmPMF_apply, rbmGibbsPMF_apply,
      ← ENNReal.ofReal_mul (mul_nonneg hZ (Real.exp_pos _).le), mul_assoc]]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg hZ
    (mul_nonneg (Real.exp_pos _).le (mul_nonneg (rbmVisibleWeight_nonneg _ _ _ _)
      (rbmHiddenWeight_nonneg _ _ _ _))), ← Finset.mul_sum, rbmPMF_apply]
  congr 2; rw [Fintype.sum_prod_type_right,
    show (∑ yh, ∑ yv, Real.exp (-rbmEnergy W a b (yv, yh)) *
        (rbmVisibleWeight W a yh y'.1 * rbmHiddenWeight W b y'.1 y'.2)) =
      (∑ yh, ((∑ yv, Real.exp (-rbmEnergy W a b (yv, yh))) * rbmVisibleWeight W a yh y'.1)) *
        rbmHiddenWeight W b y'.1 y'.2 by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      simp_rw [← mul_assoc]; rw [← Finset.sum_mul, ← Finset.sum_mul]]
  simp_rw [sum_layer_boltzmann_mul, ← htr y'.1,
    show rbmHiddenWeight W b y'.1 y'.2 = rbmVisibleWeight W.transpose b y'.1 y'.2 by
      rw [rbmHiddenWeight_def, rbmVisibleWeight_def]; rfl]
  exact (sum_layer_boltzmann_mul W.transpose b a y'.1 y'.2).trans (by rw [htr])
private def vecCount {n : ℕ} (z : Fin n → Fin 2) : Fin (n + 1) :=
  ⟨∑ i : Fin n, (z i : ℕ), Nat.lt_succ_of_le <|
    (Finset.sum_le_sum fun i _ ↦ Nat.le_of_lt_succ (z i).2).trans_eq (by simp)⟩
private lemma card_vecCount_eq {n : ℕ} (j : Fin (n + 1)) :
    (Finset.univ.filter fun z : Fin n → Fin 2 ↦ vecCount z = j).card = n.choose j := by
  let e : (Fin n → Fin 2) ≃ Finset (Fin n) :=
    { toFun := fun z ↦ Finset.univ.filter fun i ↦ z i = 1
      invFun := fun s i ↦ if i ∈ s then 1 else 0
      left_inv := fun z ↦ funext fun i ↦ by
        rcases Fin.exists_fin_two.mp ⟨z i, rfl⟩ with h | h <;> simp [h]
      right_inv := fun s ↦ by ext i; simp }
  have hcard (z : Fin n → Fin 2) : (vecCount z : ℕ) = (e z).card := by
    simp only [vecCount, e, Equiv.coe_fn_mk, Finset.card_filter]; exact Finset.sum_congr rfl
      fun i _ ↦ by rcases Fin.exists_fin_two.mp ⟨z i, rfl⟩ with h | h <;> simp [h]
  rw [Finset.card_bij (s := Finset.univ.filter fun z : Fin n → Fin 2 ↦ vecCount z = j)
    (t := (Finset.univ : Finset (Fin n)).powersetCard j) (fun z _ ↦ e z)
    (fun z hz ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      simpa [Fin.ext_iff, hcard] using (Finset.mem_filter.mp hz).2⟩)
    (fun _ _ _ _ h ↦ e.injective h) (fun s hs ↦ ⟨e.symm s,
      by simp [Fin.ext_iff, hcard, (Finset.mem_powersetCard.mp hs).2], e.apply_symm_apply s⟩),
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
private lemma sum_fin_two_vec_by_count {n : ℕ} (g : Fin (n + 1) → ℝ) :
    (∑ z : Fin n → Fin 2, g (vecCount z)) = ∑ j : Fin (n + 1), (n.choose j : ℝ) * g j := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := vecCount) (t := Finset.univ) (fun _ _ ↦ mem_univ _)]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Finset.sum_congr rfl (s₁ := Finset.univ.filter (fun z : Fin n → Fin 2 ↦ vecCount z = j))
      (g := fun _ ↦ g j) (fun _ hz ↦ by rw [(Finset.mem_filter.mp hz).2]),
      Finset.sum_const, card_vecCount_eq, nsmul_eq_mul]
private noncomputable def vecAvg {n : ℕ} (z : Fin n → Fin 2) : OmegaState n :=
  ofFinGrid n (vecCount z)
private lemma coe_vecAvg {n : ℕ} (z : Fin n → Fin 2) :
    ((vecAvg z : OmegaState n) : ℝ) = (n : ℝ)⁻¹ * ∑ i : Fin n, bitReal (z i) := by
  simp [vecAvg, vecCount, bitReal_def, div_eq_inv_mul]
private lemma visibleAvgState_eq_vecAvg {n : ℕ} (y : RBMConfig n n) :
    visibleAvgState y = vecAvg y.1 := by ext; simp [visibleAvg_def, coe_vecAvg]
private lemma hiddenAvgState_eq_vecAvg {n : ℕ} (y : RBMConfig n n) :
    hiddenAvgState y = vecAvg y.2 := by ext; simp [hiddenAvg_def, coe_vecAvg]
private lemma sum_homog_boltzmann_fiber {n : ℕ} (hn : 0 < n) (c : ℝ) (j : Fin (n + 1)) :
    (∑ y ∈ Finset.univ.filter (fun y : RBMConfig n n ↦ vecCount y.1 = j),
        Real.exp (-rbmEnergy (homogWeight c n) 0 0 y)) = gibbsStationaryWeight c n j := by
  rw [show Finset.univ.filter (fun y : RBMConfig n n ↦ vecCount y.1 = j) =
      (Finset.univ.filter fun yv : Fin n → Fin 2 ↦ vecCount yv = j) ×ˢ Finset.univ by
    ext ⟨yv, yh⟩; simp, Finset.sum_product,
    Finset.sum_congr rfl (g := fun _ ↦ ∑ k : Fin (n + 1), (n.choose k : ℝ) *
      Real.exp (c * (n : ℝ) * ((j : ℝ) / (n : ℝ)) * ((k : ℝ) / (n : ℝ)))) fun yv hyv ↦
      (Finset.sum_congr rfl fun yh _ ↦ by
        rw [neg_rbmEnergy_homog hn, ← coe_visibleAvgState, visibleAvgState_eq_vecAvg, vecAvg,
          (Finset.mem_filter.mp hyv).2, coe_ofFinGrid, ← coe_hiddenAvgState,
          hiddenAvgState_eq_vecAvg, vecAvg, coe_ofFinGrid]).trans (sum_fin_two_vec_by_count _),
    Finset.sum_const, card_vecCount_eq, nsmul_eq_mul, Finset.mul_sum]
  simp_rw [← mul_assoc]; exact gibbsStationaryWeight_eq_double_sum hn c j
/-- Homogeneous zero-bias partition function identity (`n > 0`). -/
theorem rbmPartition_homog_eq_norm {n : ℕ} (hn : 0 < n) (c : ℝ) :
    rbmPartition (homogWeight c n) 0 0 = gibbsStationaryNorm c n := by
  rw [rbmPartition_def, gibbsStationaryNorm_def,
    ← Finset.sum_fiberwise_of_maps_to (g := fun y : RBMConfig n n ↦ vecCount y.1)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  exact Finset.sum_congr rfl fun j _ ↦ sum_homog_boltzmann_fiber hn c j
private lemma measure_eq_of_real_singleton {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ x : α, μ.real {x} = ν.real {x}) : μ = ν := by
  ext s -
  classical
  let _ := Fintype.ofFinite α
  rw [← s.coe_toFinset, ← ofReal_measureReal, ← ofReal_measureReal,
    ← sum_measureReal_singleton, ← sum_measureReal_singleton]; simp_rw [h]
/-- Under `P_{W,0,0}` (`n > 0`), the law of `visibleAvgState` is `gibbsStationary c n`. -/
theorem map_visibleAvgState_rbmMeasure {n : ℕ} (hn : 0 < n) (c : ℝ) :
    (rbmMeasure (homogWeight c n) 0 0).map visibleAvgState = gibbsStationary c n := by
  refine measure_eq_of_real_singleton fun x ↦ ?_; obtain ⟨j, rfl⟩ := ofFinGrid_surjective n x
  rw [gibbsStationary_real_singleton hn,
    map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton _),
    show visibleAvgState ⁻¹' ({ofFinGrid n j} : Set (OmegaState n)) =
      ↑(Finset.univ.filter fun y : RBMConfig n n ↦ vecCount y.1 = j) by
      ext y; simp [visibleAvgState_eq_vecAvg, vecAvg, (ofFinGrid_injective hn).eq_iff],
    ← sum_measureReal_singleton]
  simp_rw [rbmMeasure_real_singleton, ← Finset.mul_sum, sum_homog_boltzmann_fiber hn c j,
    rbmPartition_homog_eq_norm hn c]
/-- Under `P_{W,0,0}` (`n > 0`), the law of `hiddenAvgState` is `gibbsStationary c n`. -/
theorem map_hiddenAvgState_rbmMeasure {n : ℕ} (hn : 0 < n) (c : ℝ) :
    (rbmMeasure (homogWeight c n) 0 0).map hiddenAvgState = gibbsStationary c n := by
  have hswap : (rbmMeasure (homogWeight c n) 0 0).map Prod.swap =
      rbmMeasure (homogWeight c n) 0 0 := measure_eq_of_real_singleton fun y ↦ by
    rw [map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton _),
      show Prod.swap ⁻¹' ({y} : Set (RBMConfig n n)) = {y.swap} by
        ext z; simp [Prod.swap_eq_iff_eq_swap],
      rbmMeasure_real_singleton, rbmMeasure_real_singleton,
      show -rbmEnergy (homogWeight c n) 0 0 y.swap = -rbmEnergy (homogWeight c n) 0 0 y by
        rw [neg_rbmEnergy_homog hn c y.swap, neg_rbmEnergy_homog hn c y,
          visibleAvg_def, hiddenAvg_def, visibleAvg_def, hiddenAvg_def]; dsimp; ring]
  rw [show hiddenAvgState = visibleAvgState ∘ (Prod.swap : RBMConfig n n → RBMConfig n n) by
      ext y; simp [coe_hiddenAvgState, coe_visibleAvgState, hiddenAvg_def, visibleAvg_def],
    ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _), hswap,
    map_visibleAvgState_rbmMeasure hn c]
/-- Markov kernel contraction of normalized total-variation distance `probTvDist`. -/
theorem probTvDist_comp_le {S T : Type*} [MeasurableSpace S] [MeasurableSpace T] (M : Kernel S T)
    [IsMarkovKernel M] (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    probTvDist (M ∘ₘ μ) (M ∘ₘ ν) ≤ probTvDist μ ν := by
  rw [probTvDist_def, probTvDist_def]
  exact mul_le_mul_of_nonneg_left (ProbabilityTheory.tvDist_comp_le M (by simp)) (by norm_num)
/-- Measurable pushforward contraction of normalized total-variation distance `probTvDist`. -/
theorem probTvDist_map_le {S T : Type*} [MeasurableSpace S] [MeasurableSpace T] {f : S → T}
    (hf : Measurable f) (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    probTvDist (μ.map f) (ν.map f) ≤ probTvDist μ ν := by
  rw [← Measure.deterministic_comp_eq_map hf, ← Measure.deterministic_comp_eq_map hf]
  exact probTvDist_comp_le (Kernel.deterministic f hf) μ ν
private noncomputable def homogBernoulliWeight (c : ℝ) (n : ℕ) (x : ℝ) (z : Fin n → Fin 2) : ℝ :=
  ∏ i : Fin n, if z i = 1 then dynMap c x else 1 - dynMap c x
private lemma homogBernoulliWeight_nonneg (c : ℝ) (n : ℕ) (x : ℝ) (z : Fin n → Fin 2) :
    0 ≤ homogBernoulliWeight c n x z := Finset.prod_nonneg fun _ _ ↦ by
  rw [dynMap_apply]; split_ifs; · exact Real.sigmoid_nonneg _
  · linarith [Real.sigmoid_le_one (c * x)]
private noncomputable def homogBernoulliPMF (c : ℝ) (n : ℕ) (x : ℝ) : PMF (Fin n → Fin 2) :=
  ⟨fun z ↦ ENNReal.ofReal (homogBernoulliWeight c n x z), by
    have hsum : (∑ z : Fin n → Fin 2, ENNReal.ofReal (homogBernoulliWeight c n x z)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ homogBernoulliWeight_nonneg c n x z]
      simp_rw [homogBernoulliWeight]; rw [prod_bernoulli_sum_eq_one, ENNReal.ofReal_one]
    exact hsum ▸ hasSum_fintype _⟩
private noncomputable def rbmLiftPMF (c : ℝ) (n : ℕ) (x : OmegaState n) : PMF (RBMConfig n n) :=
  (homogBernoulliPMF c n x).bind fun yv' ↦
    (homogBernoulliPMF c n (vecAvg yv')).map fun yh' ↦ (yv', yh')
/-- De-initialization lift kernel mapping `x ∈ Ω_n` to one homogeneous RBM Gibbs update. -/
noncomputable def rbmLiftKernel (c : ℝ) (n : ℕ) : Kernel (OmegaState n) (RBMConfig n n) :=
  Kernel.ofPMF (rbmLiftPMF c n)
/-- `rbmLiftKernel c n` is a Markov kernel. -/
instance instIsMarkovKernelRbmLiftKernel (c : ℝ) (n : ℕ) : IsMarkovKernel (rbmLiftKernel c n) :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF _))
private lemma rbmGibbsKernel_homog_eq_comp_lift (c : ℝ) (n : ℕ) :
    rbmGibbsKernel (homogWeight c n) 0 0 =
      rbmLiftKernel c n ∘ₖ Kernel.deterministic hiddenAvgState (measurable_of_countable _) := by
  classical rw [rbmGibbsKernel_def, rbmLiftKernel, ← Kernel.ofPMF_pure, Kernel.ofPMF_comp_ofPMF]
  congr 1; ext y y' : 2
  have hlift : rbmLiftPMF c n (hiddenAvgState y) y' = ENNReal.ofReal
      (homogBernoulliWeight c n (hiddenAvgState y) y'.1 *
        homogBernoulliWeight c n (vecAvg y'.1) y'.2) := by
    rw [rbmLiftPMF, PMF.bind_apply, tsum_fintype,
      Finset.sum_eq_single y'.1 (fun yv _ hyv ↦ by
        rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero] <;>
          [simp; (intro yh _; simp [Prod.ext_iff, hyv.symm])])
        (fun h ↦ False.elim (h (Finset.mem_univ _))), PMF.map_apply, tsum_fintype,
      Finset.sum_eq_single y'.2 (fun yh _ hyh ↦ by simp [Prod.ext_iff, hyh.symm])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp only [↓reduceIte, homogBernoulliPMF, DFunLike.coe]
    rw [← ENNReal.ofReal_mul (homogBernoulliWeight_nonneg _ _ _ _)]
  rw [PMF.pure_bind, rbmGibbsPMF_apply, hlift]; congr 1
  have hlayer (z w : Fin n → Fin 2) : (∏ i : Fin n,
      let u := (0 : Fin n → ℝ) i + ∑ j : Fin n, homogWeight c n i j * bitReal (z j)
      if w i = 1 then Real.sigmoid u else 1 - Real.sigmoid u) =
      homogBernoulliWeight c n (vecAvg z) w := Finset.prod_congr rfl fun i _ ↦ by
    have hu : (0 : Fin n → ℝ) i + (∑ j : Fin n, homogWeight c n i j * bitReal (z j)) =
        c * (vecAvg z : ℝ) := by
      simp only [Pi.zero_apply, zero_add, homogWeight_apply, ← Finset.mul_sum, coe_vecAvg]; ring
    dsimp only; rw [hu, dynMap_def]
  have hv := hlayer y.2 y'.1; rw [← hiddenAvgState_eq_vecAvg y, ← rbmVisibleWeight_def] at hv
  rw [hv, show rbmHiddenWeight (homogWeight c n) 0 y'.1 y'.2 =
      homogBernoulliWeight c n (vecAvg y'.1) y'.2 by simpa [rbmHiddenWeight_def] using hlayer _ _]
private lemma ofPMF_map_homogBernoulli_eq_gibbsKernel {n : ℕ} (hn : 0 < n) (c : ℝ) :
    Kernel.ofPMF (fun x : OmegaState n ↦ (homogBernoulliPMF c n x).map vecAvg) =
      gibbsKernel c n := by
  ext x : 1; refine measure_eq_of_real_singleton fun y ↦ ?_
  obtain ⟨j, rfl⟩ := ofFinGrid_surjective n y
  rw [gibbsKernel_real_singleton hn, Kernel.ofPMF_apply, Measure.real,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.map_apply, tsum_fintype,
    show (∑ b : Fin n → Fin 2, @ite ℝ≥0∞ (ofFinGrid n j = vecAvg b)
      (Classical.propDecidable _) (homogBernoulliPMF c n x b) 0) =
      ∑ z ∈ Finset.univ.filter (fun z : Fin n → Fin 2 ↦ vecCount z = j),
        ENNReal.ofReal (homogBernoulliWeight c n x z) by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun z _ ↦ ?_
      simp [vecAvg, (ofFinGrid_injective hn).eq_iff, eq_comm, homogBernoulliPMF, DFunLike.coe],
    ← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ homogBernoulliWeight_nonneg c n x z,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun z _ ↦ homogBernoulliWeight_nonneg c n x z),
    Finset.sum_congr rfl (s₁ := Finset.univ.filter (fun z : Fin n → Fin 2 ↦ vecCount z = j))
      (g := fun _ ↦ dynMap c x ^ (j : ℕ) * (1 - dynMap c x) ^ (n - (j : ℕ))) fun z hz ↦ by
      rw [homogBernoulliWeight,
        ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ z i = 1)]
      have hc1 : (Finset.univ.filter fun i : Fin n ↦ z i = 1).card = (j : ℕ) := by
        rw [Finset.card_filter, ← (Finset.mem_filter.mp hz).2, vecCount]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rcases Fin.exists_fin_two.mp ⟨z i, rfl⟩ with h | h <;> simp [h]
      have hc0 : (Finset.univ.filter fun i : Fin n ↦ ¬ z i = 1).card = n - (j : ℕ) := by
        rw [Finset.filter_not, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
          Fintype.card_fin, hc1]
      rw [Finset.prod_congr rfl (g := fun _ ↦ dynMap c x)
          (fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]), Finset.prod_const, hc1,
        Finset.prod_congr rfl (g := fun _ ↦ 1 - dynMap c x)
          (fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]), Finset.prod_const, hc0],
    Finset.sum_const, card_vecCount_eq, nsmul_eq_mul]; ring
/-- Applying `rbmLiftKernel c n` to `gibbsStationary c n` recovers `rbmMeasure` (`n > 0`). -/
theorem rbmLiftKernel_comp_gibbsStationary {n : ℕ} (hn : 0 < n) (c : ℝ) :
    rbmLiftKernel c n ∘ₘ gibbsStationary c n = rbmMeasure (homogWeight c n) 0 0 := by
  rw [← map_hiddenAvgState_rbmMeasure hn c,
    ← Measure.deterministic_comp_eq_map (measurable_of_countable _),
    Measure.comp_assoc, ← rbmGibbsKernel_homog_eq_comp_lift]
  exact (rbmGibbsKernel_invariant (homogWeight c n) 0 0).def
/-- Pushforward of `t` homogeneous RBM sweeps via `hiddenAvgState` is `2t` `gibbsKernel` steps. -/
theorem map_hiddenAvgState_rbmGibbsKernel_pow_comp {n : ℕ} (hn : 0 < n) (c : ℝ)
    (ν : Measure (RBMConfig n n)) (t : ℕ) :
    (((rbmGibbsKernel (homogWeight c n) 0 0 ^ t) ∘ₘ ν)).map hiddenAvgState =
      (gibbsKernel c n ^ (2 * t)) ∘ₘ (ν.map hiddenAvgState) := by
  have hstep (μ : Measure (RBMConfig n n)) :
      (rbmGibbsKernel (homogWeight c n) 0 0 ∘ₘ μ).map hiddenAvgState =
        (gibbsKernel c n ^ (2 : ℕ)) ∘ₘ (μ.map hiddenAvgState) := by
    rw [rbmGibbsKernel_homog_eq_comp_lift, ← Measure.comp_assoc,
      Measure.deterministic_comp_eq_map, Measure.map_comp _ _ (measurable_of_countable _),
      rbmLiftKernel, Kernel.map_ofPMF _ (measurable_of_countable _),
      show (fun x : OmegaState n ↦ (rbmLiftPMF c n x).map hiddenAvgState) =
        fun x : OmegaState n ↦ ((homogBernoulliPMF c n x).map vecAvg).bind
          fun x' : OmegaState n ↦ (homogBernoulliPMF c n x').map vecAvg by
        ext x : 1; rw [rbmLiftPMF, PMF.map_bind, PMF.bind_map]; congr 1; ext yv' : 1
        rw [PMF.map_comp,
          show (hiddenAvgState ∘ fun yh' : Fin n → Fin 2 ↦ (yv', yh')) = vecAvg from
            funext fun yh' ↦ hiddenAvgState_eq_vecAvg (yv', yh')]; rfl,
      ← Kernel.ofPMF_comp_ofPMF, ofPMF_map_homogBernoulli_eq_gibbsKernel hn c,
      show gibbsKernel c n ^ (2 : ℕ) = gibbsKernel c n ∘ₖ gibbsKernel c n by
        change gibbsKernel c n ^ (1 + 1) = _; rw [Kernel.pow_add, pow_one]]
  induction t with
  | zero =>
    simp only [pow_zero, Nat.mul_zero]; change (Kernel.id ∘ₘ _).map _ = Kernel.id ∘ₘ _; simp
  | succ t ih =>
    rw [show (rbmGibbsKernel (homogWeight c n) 0 0 ^ (t + 1)) =
        rbmGibbsKernel (homogWeight c n) 0 0 ∘ₖ (rbmGibbsKernel (homogWeight c n) 0 0 ^ t) by
      rw [Nat.add_comm, Kernel.pow_add, pow_one], ← Measure.comp_assoc, hstep, ih,
      Measure.comp_assoc, show (gibbsKernel c n ^ (2 * (t + 1))) =
        (gibbsKernel c n ^ (2 : ℕ)) ∘ₖ (gibbsKernel c n ^ (2 * t)) by
      rw [Nat.mul_succ, Nat.add_comm, Kernel.pow_add]]
private instance instIsMarkovKernelPow {S : Type*} [MeasurableSpace S]
    (K : Kernel S S) [IsMarkovKernel K] (t : ℕ) : IsMarkovKernel (K ^ t) :=
  Nat.rec (inferInstanceAs (IsMarkovKernel Kernel.id))
    (fun t _ ↦ by rw [← Nat.add_one, Nat.add_comm, Kernel.pow_add, pow_one]; infer_instance) t
/-- Lower TV comparison: `‖X_{2t} - π_{c,n}‖_{TV} ≤ ‖Y_t - P_{W,0,0}‖_{TV}` (`n > 0`). -/
theorem probTvDist_gibbsKernel_even_le_rbm {n : ℕ} (hn : 0 < n) (c : ℝ)
    (ν : Measure (RBMConfig n n)) [IsProbabilityMeasure ν] (t : ℕ) :
    probTvDist ((gibbsKernel c n ^ (2 * t)) ∘ₘ (ν.map hiddenAvgState)) (gibbsStationary c n) ≤
      probTvDist ((rbmGibbsKernel (homogWeight c n) 0 0 ^ t) ∘ₘ ν)
        (rbmMeasure (homogWeight c n) 0 0) := by
  rw [← map_hiddenAvgState_rbmGibbsKernel_pow_comp hn c ν t, ← map_hiddenAvgState_rbmMeasure hn c]
  exact probTvDist_map_le (measurable_of_countable _) _ _
/-- Upper de-initialization TV comparison (`n > 0`). -/
theorem probTvDist_rbmGibbsKernel_succ_le_gibbsKernel_even {n : ℕ} (hn : 0 < n) (c : ℝ)
    (ν : Measure (RBMConfig n n)) [IsProbabilityMeasure ν] (t : ℕ) :
    probTvDist ((rbmGibbsKernel (homogWeight c n) 0 0 ^ (t + 1)) ∘ₘ ν)
        (rbmMeasure (homogWeight c n) 0 0) ≤
      probTvDist ((gibbsKernel c n ^ (2 * t)) ∘ₘ (ν.map hiddenAvgState))
        (gibbsStationary c n) := by
  let μ_t := (rbmGibbsKernel (homogWeight c n) 0 0 ^ t : Kernel _ _) ∘ₘ ν
  have : IsProbabilityMeasure (ν.map hiddenAvgState) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
      inferInstance
  rw [show (rbmGibbsKernel (homogWeight c n) 0 0 ^ (t + 1)) ∘ₘ ν =
      rbmGibbsKernel (homogWeight c n) 0 0 ∘ₘ μ_t by
      dsimp [μ_t]; rw [Nat.add_comm t 1, Kernel.pow_add, pow_one, ← Measure.comp_assoc],
    rbmGibbsKernel_homog_eq_comp_lift, ← Measure.comp_assoc, Measure.deterministic_comp_eq_map]
  dsimp [μ_t]; rw [map_hiddenAvgState_rbmGibbsKernel_pow_comp hn c ν t,
    ← rbmLiftKernel_comp_gibbsStationary hn c]
  exact probTvDist_comp_le (rbmLiftKernel c n) _ _
/-- Covariance `Cov(s_v(Y), s_h(Y))` under `rbmMeasure (homogWeight c n) 0 0`. -/
noncomputable def rbmLayerCov (c : ℝ) (n : ℕ) : ℝ :=
  ∫ y, (visibleAvg y - ∫ z, visibleAvg z ∂rbmMeasure (homogWeight c n) 0 0) *
    (hiddenAvg y - ∫ z, hiddenAvg z ∂rbmMeasure (homogWeight c n) 0 0)
    ∂rbmMeasure (homogWeight c n) 0 0
lemma rbmLayerCov_def (c : ℝ) (n : ℕ) : rbmLayerCov c n =
    ∫ y, (visibleAvg y - ∫ z, visibleAvg z ∂rbmMeasure (homogWeight c n) 0 0) *
      (hiddenAvg y - ∫ z, hiddenAvg z ∂rbmMeasure (homogWeight c n) 0 0)
      ∂rbmMeasure (homogWeight c n) 0 0 := (rfl)
private lemma rbmLayerCov_eq_double_sum {n : ℕ} (hn : 0 < n) (c : ℝ) :
    rbmLayerCov c n = (1 / 2 : ℝ) * ∑ x : OmegaState n, ∑ x' : OmegaState n,
      (gibbsStationary c n).real {x} * (gibbsStationary c n).real {x'} *
        (((x : ℝ) - (x' : ℝ)) * (dynMap c x - dynMap c x')) := by
  let μ := rbmMeasure (homogWeight c n) 0 0; let π := gibbsStationary c n
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmean {f : RBMConfig n n → OmegaState n} (hf : μ.map f = π) :
      (∫ z, (f z : ℝ) ∂μ) = ∫ x : OmegaState n, (x : ℝ) ∂π :=
    (integral_map (μ := μ) (φ := f) (measurable_of_countable _).aemeasurable
      (f := fun x : OmegaState n ↦ (x : ℝ))
      (measurable_of_finite _).aestronglyMeasurable).symm.trans (by rw [hf])
  have hmv : (∫ z, visibleAvg z ∂μ) = ∫ x : OmegaState n, (x : ℝ) ∂π := by
    simpa [coe_visibleAvgState] using hmean (map_visibleAvgState_rbmMeasure hn c)
  have hmh : (∫ z, hiddenAvg z ∂μ) = ∫ x : OmegaState n, (x : ℝ) ∂π := by
    simpa [coe_hiddenAvgState] using hmean (map_hiddenAvgState_rbmMeasure hn c)
  set m := ∫ x : OmegaState n, (x : ℝ) ∂π
  have hm_sum : m = ∑ x : OmegaState n, π.real {x} * (x : ℝ) := by simp [m, integral_fintype]
  have hk_mean (x : OmegaState n) :
      (∑ x' : OmegaState n, (gibbsKernel c n x).real {x'} * (x' : ℝ)) = dynMap c x := by
    have hlaw := ProbabilityTheory.integral_of_hasLaw_binomial (n := n)
      (p := unitInterval.sigmoid (c * (x : ℝ))) (X := id) ⟨aemeasurable_id, Measure.map_id⟩
    rw [ProbabilityTheory.integral_map_cast_binomial] at hlaw; dsimp only [id_eq] at hlaw
    rw [show (∑ x' : OmegaState n, (gibbsKernel c n x).real {x'} * (x' : ℝ)) =
        ∫ x' : OmegaState n, (x' : ℝ) ∂(gibbsKernel c n x) by
          simp [integral_fintype, smul_eq_mul],
      gibbsKernel_apply, integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_finite _).aestronglyMeasurable, ProbabilityTheory.integral_binomial,
      show (∑ k ∈ Finset.Iic n,
          ((n.choose k : ℝ) * (unitInterval.sigmoid (c * (x : ℝ)) : ℝ) ^ k *
            (1 - (unitInterval.sigmoid (c * (x : ℝ)) : ℝ)) ^ (n - k)) • (ofNatGrid n k : ℝ)) =
        (∑ k ∈ Finset.Iic n, ((n.choose k : ℝ) * (unitInterval.sigmoid (c * (x : ℝ)) : ℝ) ^ k *
          (1 - (unitInterval.sigmoid (c * (x : ℝ)) : ℝ)) ^ (n - k)) • (k : ℝ)) / (n : ℝ) by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [ofNatGrid_of_le (Finset.mem_Iic.mp hk), coe_ofFinGrid, smul_eq_mul, smul_eq_mul]
        ring, hlaw, dynMap_apply]
    change (Real.sigmoid (c * (x : ℝ)) * (n : ℝ)) / (n : ℝ) = _; field_simp [hn0]
  let P := Kernel.ofPMF fun x : OmegaState n ↦
    ((homogBernoulliPMF c n x).map vecAvg).map fun x' ↦ (x, x')
  let _ : IsMarkovKernel P := inferInstance
  have hpair_map : μ.map (fun y ↦ (visibleAvgState y, hiddenAvgState y)) = P ∘ₘ π := by
    have hpmf (x : OmegaState n) : (rbmLiftPMF c n x).map
        (fun y ↦ (visibleAvgState y, hiddenAvgState y)) =
        ((homogBernoulliPMF c n x).map vecAvg).bind fun x' ↦
          ((homogBernoulliPMF c n x').map vecAvg).map fun x'' ↦ (x', x'') := by
      rw [rbmLiftPMF, PMF.map_bind, PMF.bind_map]; congr 1; ext yv' : 1
      dsimp only [Function.comp_apply]; rw [PMF.map_comp, PMF.map_comp]; congr 1; ext yh' : 1
      simp [visibleAvgState_eq_vecAvg, hiddenAvgState_eq_vecAvg]
    dsimp only [μ, π, P]; rw [← rbmLiftKernel_comp_gibbsStationary hn c,
      Measure.map_comp _ _ (measurable_of_countable _), rbmLiftKernel,
      Kernel.map_ofPMF _ (measurable_of_countable _), funext hpmf, ← Kernel.ofPMF_comp_ofPMF,
      ofPMF_map_homogBernoulli_eq_gibbsKernel hn c, ← Measure.comp_assoc,
      (gibbsKernel_invariant c n).def]
  have hcond (g : OmegaState n → ℝ) : (∫ y, g (visibleAvgState y) * hiddenAvg y ∂μ) =
      ∑ x : OmegaState n, π.real {x} * (g x * dynMap c x) := by
    have h1 := (integral_map (μ := μ) (φ := fun y ↦ (visibleAvgState y, hiddenAvgState y))
      (measurable_of_countable _).aemeasurable
      (f := fun p : OmegaState n × OmegaState n ↦ g p.1 * (p.2 : ℝ))
      (measurable_of_finite _).aestronglyMeasurable).symm
    simp only [coe_hiddenAvgState] at h1
    rw [h1, hpair_map, integral_fintype, Fintype.sum_prod_type]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hPx (z : OmegaState n) : P z = (gibbsKernel c n z).map fun w ↦ (z, w) := by
        rw [Kernel.ofPMF_apply, ← PMF.toMeasure_map _ _ (measurable_of_countable _),
          ← Kernel.ofPMF_apply (fun u : OmegaState n ↦ (homogBernoulliPMF c n u).map vecAvg),
          ofPMF_map_homogBernoulli_eq_gibbsKernel hn c]
      have hpair (x' : OmegaState n) :
          (P ∘ₘ π).real {(x, x')} = π.real {x} * (gibbsKernel c n x).real {x'} := by
        rw [Measure.real, Measure.bind_apply (measurableSet_singleton _)
          (Kernel.measurable _).aemeasurable, lintegral_fintype,
          Finset.sum_eq_single x (fun z _ hzx ↦ by
            rw [hPx, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
              show (fun w : OmegaState n ↦ (z, w)) ⁻¹' {(x, x')} = ∅ by ext w; simp [hzx],
              measure_empty, zero_mul]) (fun h ↦ False.elim (h (Finset.mem_univ _))),
          show P x {(x, x')} = gibbsKernel c n x {x'} by
            rw [hPx, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
              show (fun w : OmegaState n ↦ (x, w)) ⁻¹' {(x, x')} = {x'} by ext w; simp],
          mul_comm (gibbsKernel c n x {x'}), ENNReal.toReal_mul]; rfl
      rw [show (∑ x' : OmegaState n, (P ∘ₘ π).real {(x, x')} • (g x * (x' : ℝ))) =
          π.real {x} * (g x * ∑ x', (gibbsKernel c n x).real {x'} * (x' : ℝ)) by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x' _ ↦ by rw [smul_eq_mul, hpair x']; ring, hk_mean x]
    · exact Integrable.of_finite
  have hm_dyn : (∑ x, π.real {x} * dynMap c x) = m := by
    have h1 := hcond fun _ ↦ 1; simp only [one_mul] at h1; linarith [hmh]
  have hπ_one : (∑ x, π.real {x}) = 1 := by
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  rw [rbmLayerCov_def, hmv, hmh,
    show (fun y : RBMConfig n n ↦ (visibleAvg y - m) * (hiddenAvg y - m)) =
      fun y ↦ (visibleAvgState y : ℝ) * hiddenAvg y +
        (-m * (visibleAvgState y : ℝ) + (-m * hiddenAvg y + m * m)) by
      ext y; simp [coe_visibleAvgState]; ring,
    integral_add Integrable.of_finite Integrable.of_finite, integral_add Integrable.of_finite
      Integrable.of_finite, integral_add Integrable.of_finite Integrable.of_finite,
    hcond (fun x ↦ (x : ℝ)), integral_const_mul, integral_const_mul, hmh,
    show (∫ y, (visibleAvgState y : ℝ) ∂μ) = m by simpa [coe_visibleAvgState] using hmv,
    show (∫ _y : RBMConfig n n, m * m ∂μ) = m * m by simp [μ],
    show (∑ x, ∑ x', π.real {x} * π.real {x'} *
          (((x : ℝ) - (x' : ℝ)) * (dynMap c x - dynMap c x'))) =
        2 * ((∑ x, π.real {x} * ((x : ℝ) * dynMap c x)) - m * m) by
      simp_rw [show ∀ x x' : OmegaState n,
          π.real {x} * π.real {x'} * (((x : ℝ) - (x' : ℝ)) * (dynMap c x - dynMap c x')) =
            (π.real {x} * ((x : ℝ) * dynMap c x)) * π.real {x'} -
              (π.real {x} * (x : ℝ)) * (π.real {x'} * dynMap c x') -
              (π.real {x} * dynMap c x) * (π.real {x'} * (x' : ℝ)) +
              π.real {x} * (π.real {x'} * ((x' : ℝ) * dynMap c x')) from fun _ _ ↦ by ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp_rw [← Finset.mul_sum, hπ_one, mul_one, hm_dyn, ← Finset.sum_mul, ← hm_sum]
      rw [hπ_one, hm_dyn]; ring]; ring
/-- At `c = 0`, the visible and hidden empirical averages have zero covariance. -/
@[simp] theorem rbmLayerCov_zero (n : ℕ) : rbmLayerCov 0 n = 0 := by
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · simp [rbmLayerCov_def, visibleAvg_def]
  · rw [rbmLayerCov_eq_double_sum hn 0]; simp [dynMap_def]
/-- When `c = 0`, the cross-layer empirical-average covariance vanishes. -/
theorem rbmLayerCov_eq_zero_of_eq_zero {n : ℕ} {c : ℝ} (hc : c = 0) :
    rbmLayerCov c n = 0 := hc ▸ rbmLayerCov_zero n
private lemma coe_zero_lt_coe_one_grid {n : ℕ} (hn : 0 < n) :
    ((ofFinGrid n 0 : OmegaState n) : ℝ) < (ofFinGrid n ⟨1, Nat.succ_lt_succ hn⟩ : ℝ) := by
  simp only [coe_ofFinGrid, Fin.val_zero, CharP.cast_eq_zero, zero_div, Nat.cast_one, one_div,
    inv_pos, Nat.cast_pos, hn]
private lemma sum_pair_chebyshev_pos {n : ℕ} (hn : 0 < n) (c : ℝ) {f : ℝ → ℝ}
    (hmono : Monotone f) (h01 : f (ofFinGrid n 0) < f (ofFinGrid n ⟨1, Nat.succ_lt_succ hn⟩)) :
    0 < ∑ x : OmegaState n, ∑ x' : OmegaState n,
      (gibbsStationary c n).real {x} * (gibbsStationary c n).real {x'} *
        (((x : ℝ) - (x' : ℝ)) * (f x - f x')) := by
  let x₀ := ofFinGrid n 0; let x₁ := ofFinGrid n ⟨1, Nat.succ_lt_succ hn⟩
  have hterm (x x' : OmegaState n) : 0 ≤ (gibbsStationary c n).real {x} *
      (gibbsStationary c n).real {x'} * (((x : ℝ) - (x' : ℝ)) * (f x - f x')) := by
    refine mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) ?_
    rcases le_total (x' : ℝ) (x : ℝ) with hle | hle
    · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (hmono hle))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr (hmono hle))
  refine Finset.sum_pos' (fun x _ ↦ Finset.sum_nonneg fun x' _ ↦ hterm x x')
    ⟨x₁, Finset.mem_univ _, Finset.sum_pos' (fun x' _ ↦ hterm x₁ x') ⟨x₀, Finset.mem_univ _, ?_⟩⟩
  exact mul_pos (mul_pos (gibbsStationary_real_singleton_pos hn c x₁)
    (gibbsStationary_real_singleton_pos hn c x₀))
    (mul_pos (sub_pos.mpr (coe_zero_lt_coe_one_grid hn)) (sub_pos.mpr h01))
/-- When `c > 0` (`n > 0`), `0 < rbmLayerCov c n` (`Remark 1`, `RBMv0.tex:L186-190`). -/
theorem rbmLayerCov_pos_of_pos {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) :
    0 < rbmLayerCov c n := by
  rw [rbmLayerCov_eq_double_sum hn c]; refine mul_pos (by norm_num) ?_
  refine sum_pair_chebyshev_pos hn c (fun a b hab ↦ ?_) ?_
  · rw [dynMap_apply, dynMap_apply]; exact Real.sigmoid_le (mul_le_mul_of_nonneg_left hab hc.le)
  · rw [dynMap_apply, dynMap_apply]
    exact Real.sigmoid_lt (mul_lt_mul_of_pos_left (coe_zero_lt_coe_one_grid hn) hc)
/-- When `c < 0` (`n > 0`), `rbmLayerCov c n < 0` (`Remark 1`, `RBMv0.tex:L186-190`). -/
theorem rbmLayerCov_neg_of_neg {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : c < 0) :
    rbmLayerCov c n < 0 := neg_pos.mp <| by
  rw [rbmLayerCov_eq_double_sum hn c, ← mul_neg]; refine mul_pos (by norm_num) ?_
  have hneg : -(∑ x : OmegaState n, ∑ x' : OmegaState n,
      (gibbsStationary c n).real {x} * (gibbsStationary c n).real {x'} *
        (((x : ℝ) - (x' : ℝ)) * (dynMap c x - dynMap c x'))) =
      ∑ x : OmegaState n, ∑ x' : OmegaState n,
        (gibbsStationary c n).real {x} * (gibbsStationary c n).real {x'} *
          (((x : ℝ) - (x' : ℝ)) * (-dynMap c x - -dynMap c x')) := by
    simp_rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hneg]; refine sum_pair_chebyshev_pos hn c (f := fun x ↦ -dynMap c x) (fun a b hab ↦ ?_) ?_
  · change -dynMap c a ≤ -dynMap c b; rw [dynMap_apply, dynMap_apply, neg_le_neg_iff]
    exact Real.sigmoid_le (mul_le_mul_of_nonpos_left hab hc.le)
  · rw [dynMap_apply, dynMap_apply, neg_lt_neg_iff]
    exact Real.sigmoid_lt (mul_lt_mul_of_neg_left (coe_zero_lt_coe_one_grid hn) hc)
/-- Joint PMF of `(visibleAvgState, hiddenAvgState)` under `rbmMeasure (homogWeight c n) 0 0`
(`n > 0`). -/
theorem rbmLayerJoint_real_singleton {n : ℕ} (hn : 0 < n) (c : ℝ) (j k : Fin (n + 1)) :
    ((rbmMeasure (homogWeight c n) 0 0).map
      (fun y ↦ (visibleAvgState y, hiddenAvgState y))).real
        {(ofFinGrid n j, ofFinGrid n k)} =
      (rbmPartition (homogWeight c n) 0 0)⁻¹ * (n.choose j : ℝ) * (n.choose k : ℝ) *
        Real.exp (c * (n : ℝ) * (ofFinGrid n j : ℝ) * (ofFinGrid n k : ℝ)) := by
  classical
  rw [map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton _),
    show (fun y : RBMConfig n n ↦ (visibleAvgState y, hiddenAvgState y)) ⁻¹'
        {(ofFinGrid n j, ofFinGrid n k)} =
      ↑((Finset.univ.filter fun yv : Fin n → Fin 2 ↦ vecCount yv = j) ×ˢ
        (Finset.univ.filter fun yh : Fin n → Fin 2 ↦ vecCount yh = k)) by
      ext ⟨yv, yh⟩
      simp [visibleAvgState_eq_vecAvg, hiddenAvgState_eq_vecAvg, vecAvg,
        (ofFinGrid_injective hn).eq_iff],
    ← sum_measureReal_singleton]
  simp_rw [rbmMeasure_real_singleton]
  rw [Finset.sum_congr rfl (g := fun _ ↦ (rbmPartition (homogWeight c n) 0 0)⁻¹ *
      Real.exp (c * (n : ℝ) * (ofFinGrid n j : ℝ) * (ofFinGrid n k : ℝ))) fun y hy ↦ by
      obtain ⟨hyv, hyh⟩ := Finset.mem_product.mp hy
      rw [neg_rbmEnergy_homog hn, ← coe_visibleAvgState, visibleAvgState_eq_vecAvg, vecAvg,
        (Finset.mem_filter.mp hyv).2, ← coe_hiddenAvgState, hiddenAvgState_eq_vecAvg, vecAvg,
        (Finset.mem_filter.mp hyh).2],
    Finset.sum_const, Finset.card_product, card_vecCount_eq, card_vecCount_eq, nsmul_eq_mul]
  push_cast; ring
/-- Exact log cross-ratio (local log odds-ratio) of `(visibleAvgState, hiddenAvgState)` under
`rbmMeasure (homogWeight c n) 0 0` (`n > 0`, `Remark 1`, `RBMv0.tex:L186-190`): its sign matches
`c` for `x₁ < x₂`, `y₁ < y₂` and its magnitude `|c| * n * |x₂ - x₁| * |y₂ - y₁|` grows strictly
linearly with `|c|`. -/
theorem rbmLayerJoint_log_crossRatio {n : ℕ} (hn : 0 < n) (c : ℝ)
    (x₁ x₂ y₁ y₂ : OmegaState n) :
    let P := (rbmMeasure (homogWeight c n) 0 0).map
      fun y ↦ (visibleAvgState y, hiddenAvgState y)
    Real.log ((P.real {(x₂, y₂)} * P.real {(x₁, y₁)}) /
        (P.real {(x₁, y₂)} * P.real {(x₂, y₁)})) =
      c * (n : ℝ) * ((x₂ : ℝ) - (x₁ : ℝ)) * ((y₂ : ℝ) - (y₁ : ℝ)) := by
  dsimp only
  obtain ⟨j₁, rfl⟩ := ofFinGrid_surjective n x₁
  obtain ⟨j₂, rfl⟩ := ofFinGrid_surjective n x₂
  obtain ⟨k₁, rfl⟩ := ofFinGrid_surjective n y₁
  obtain ⟨k₂, rfl⟩ := ofFinGrid_surjective n y₂
  simp only [rbmLayerJoint_real_singleton hn c]
  have hZ : 0 < (rbmPartition (homogWeight c n) 0 0)⁻¹ :=
    inv_pos.mpr (rbmPartition_pos _ _ _)
  have hcj₁ : 0 < (n.choose j₁ : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ j₁.2)
  have hcj₂ : 0 < (n.choose j₂ : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ j₂.2)
  have hck₁ : 0 < (n.choose k₁ : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ k₁.2)
  have hck₂ : 0 < (n.choose k₂ : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ k₂.2)
  let C : ℝ := (rbmPartition (homogWeight c n) 0 0)⁻¹ ^ 2 *
    (n.choose j₁ : ℝ) * (n.choose j₂ : ℝ) * (n.choose k₁ : ℝ) * (n.choose k₂ : ℝ)
  have hC : C ≠ 0 := by dsimp [C]; positivity
  set E₂₂ := Real.exp (c * (n : ℝ) * (ofFinGrid n j₂ : ℝ) * (ofFinGrid n k₂ : ℝ))
  set E₁₁ := Real.exp (c * (n : ℝ) * (ofFinGrid n j₁ : ℝ) * (ofFinGrid n k₁ : ℝ))
  set E₁₂ := Real.exp (c * (n : ℝ) * (ofFinGrid n j₁ : ℝ) * (ofFinGrid n k₂ : ℝ))
  set E₂₁ := Real.exp (c * (n : ℝ) * (ofFinGrid n j₂ : ℝ) * (ofFinGrid n k₁ : ℝ))
  rw [show ((rbmPartition (homogWeight c n) 0 0)⁻¹ * (n.choose j₂ : ℝ) * (n.choose k₂ : ℝ) * E₂₂ *
        ((rbmPartition (homogWeight c n) 0 0)⁻¹ * (n.choose j₁ : ℝ) * (n.choose k₁ : ℝ) * E₁₁)) /
      ((rbmPartition (homogWeight c n) 0 0)⁻¹ * (n.choose j₁ : ℝ) * (n.choose k₂ : ℝ) * E₁₂ *
        ((rbmPartition (homogWeight c n) 0 0)⁻¹ * (n.choose j₂ : ℝ) * (n.choose k₁ : ℝ) * E₂₁)) =
      (C * (E₂₂ * E₁₁)) / (C * (E₁₂ * E₂₁)) by dsimp [C]; ring,
    mul_div_mul_left _ _ hC]
  dsimp only [E₂₂, E₁₁, E₁₂, E₂₁]
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub, Real.log_exp]
  ring
private lemma kernel_pow_apply_eq_comp_dirac {S : Type*} [MeasurableSpace S]
    (K : Kernel S S) (t : ℕ) (x : S) : (K ^ t) x = (K ^ t) ∘ₘ Measure.dirac x :=
  Measure.ext fun s hs ↦ by rw [Measure.bind_apply hs (Kernel.measurable _).aemeasurable,
    lintegral_dirac' _ (Kernel.measurable_coe _ hs)]
/-- `t ↦ probTvDist ((K ^ t) x) π` is antitone when `K.Invariant π`. -/
theorem antitone_probTvDist_pow {S : Type*} [MeasurableSpace S] (K : Kernel S S)
    [IsMarkovKernel K] {π : Measure S} [IsProbabilityMeasure π] (hπ : K.Invariant π) (x : S) :
    Antitone (fun t : ℕ ↦ probTvDist ((K ^ t) x) π) :=
  antitone_nat_of_succ_le fun t ↦ by
    rw [show (K ^ (t + 1)) x = K ∘ₘ ((K ^ t) x) by
      rw [Nat.add_comm, Kernel.pow_add, pow_one, Kernel.comp_apply]]
    nth_rw 1 [← hπ.def]; exact probTvDist_comp_le K ((K ^ t) x) π
/-- Equivalence of hitting-time and tail-threshold formulas for `mixingTime`. -/
theorem mixingTime_eq_sup_forall_ge {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S]
    (ε : ℝ) {K : Kernel S S} [IsMarkovKernel K] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : K.Invariant π) : mixingTime ε K π = Finset.univ.sup' Finset.univ_nonempty fun x : S ↦
      sInf {t : ℕ | ∀ t' ≥ t, probTvDist ((K ^ t') x) π < ε} := by
  rw [mixingTime_def]; refine Finset.sup'_congr Finset.univ_nonempty rfl fun x _ ↦ ?_; congr 1
  ext t
  exact ⟨fun ht t' htt' ↦ (antitone_probTvDist_pow K hπ x htt').trans_lt ht, fun h ↦ h t le_rfl⟩
/-- Upper-bound criterion for `mixingTime`. -/
theorem mixingTime_le_of_forall_lt {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S]
    {ε : ℝ} {K : Kernel S S} {π : Measure S} {t : ℕ}
    (h : ∀ x : S, probTvDist ((K ^ t) x) π < ε) : mixingTime ε K π ≤ t := by
  rw [mixingTime_def, Finset.sup'_le_iff]; exact fun x _ ↦ Nat.sInf_le (h x)
/-- Uniform eventual mixing of `gibbsKernel c n` to `gibbsStationary c n` for `ε > 0`. -/
theorem gibbsKernel_eventually_mixes (c : ℝ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ, ∀ x : OmegaState n,
      probTvDist ((gibbsKernel c n ^ t) x) (gibbsStationary c n) < ε := by
  classical rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · refine ⟨0, fun x ↦ ?_⟩
    have hsub : Subsingleton (OmegaState 0) := ⟨fun a b ↦ Subtype.ext <| by
      obtain ⟨_, _, ha⟩ := mem_omegaFinset.mp a.2; obtain ⟨_, _, hb⟩ := mem_omegaFinset.mp b.2
      simp [← ha, ← hb]⟩
    have hp (μ : Measure (OmegaState 0)) [IsProbabilityMeasure μ] (y : OmegaState 0) :
        μ.real {y} = 1 := by
      have h1 : (Finset.univ : Finset (OmegaState 0)) = {y} := by
        ext z; simp [Subsingleton.elim z y]
      have hs := probReal_univ (μ := μ)
      rw [← Finset.coe_univ, ← sum_measureReal_singleton] at hs; simpa [h1] using hs
    rw [measure_eq_of_real_singleton (μ := (gibbsKernel c 0 ^ 0) x) (ν := gibbsStationary c 0)
      (fun y ↦ by rw [hp, hp]), probTvDist_self]; exact hε
  · have hk_pos (x y : OmegaState n) : 0 < (gibbsKernel c n x).real {y} := by
      obtain ⟨j, rfl⟩ := ofFinGrid_surjective n y; rw [gibbsKernel_real_singleton hn]
      have hchoose : 0 < (n.choose j : ℝ) := by
        exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ j.2)
      have hp : 0 < dynMap c x := dynMap_apply c x ▸ Real.sigmoid_pos _
      have hq : 0 < 1 - dynMap c x := dynMap_apply c x ▸ sub_pos.mpr (Real.sigmoid_lt_one _)
      positivity
    let ratio : OmegaState n × OmegaState n → ℝ := fun p ↦
      (gibbsKernel c n p.1).real {p.2} / (gibbsStationary c n).real {p.2}
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty ratio
    have hδ_pos : 0 < δ := Finset.lt_inf'_iff _ |>.mpr fun p _ ↦
      div_pos (hk_pos p.1 p.2) (gibbsStationary_real_singleton_pos hn c p.2)
    have hdoeb : IsDoeblinMinorized (gibbsKernel c n) δ (gibbsStationary c n) :=
      ProbabilityTheory.isDoeblinMinorized_iff.mpr ⟨hδ_pos.le, inferInstance, fun x B _ ↦ by
        classical
        rw [← ofReal_measureReal (μ := gibbsStationary c n),
          ← ofReal_measureReal (μ := gibbsKernel c n x), ← ENNReal.ofReal_mul hδ_pos.le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← B.coe_toFinset, ← sum_measureReal_singleton, ← sum_measureReal_singleton,
          Finset.mul_sum]
        exact Finset.sum_le_sum fun y _ ↦
          (le_div_iff₀ (gibbsStationary_real_singleton_pos hn c y)).mp
            (Finset.inf'_le ratio (Finset.mem_univ (x, y)))⟩
    have h1_nn : 0 ≤ 1 - δ := sub_nonneg.mpr hdoeb.eps_le_one
    obtain ⟨t, ht⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one h1_nn (by linarith)).eventually
      (gt_mem_nhds hε)).exists; refine ⟨t, fun x ↦ ?_⟩
    have htv := hdoeb.tvDist_pow_comp_invariant_le (μ := Measure.dirac x)
      (gibbsKernel_invariant c n) t; rw [← kernel_pow_apply_eq_comp_dirac] at htv
    have hdirac : tvDist (Measure.dirac x) (gibbsStationary c n) ≤ 2 :=
      tvDist_le_add.trans_eq (by simp; norm_num)
    exact (show probTvDist ((gibbsKernel c n ^ t) x) (gibbsStationary c n) ≤ (1 - δ) ^ t by
      rw [probTvDist_def]
      linarith [htv.trans (mul_le_mul_of_nonneg_left hdirac (pow_nonneg h1_nn t))]).trans_lt ht
/-- For `ε > 0`, `mixingTime` of `gibbsKernel c n` coincides in `ℕ∞` with `emixingTime`. -/
theorem coe_mixingTime_gibbsKernel (c : ℝ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (mixingTime ε (gibbsKernel c n) (gibbsStationary c n) : ℕ∞) =
      emixingTime ε (gibbsKernel c n) (gibbsStationary c n) := by
  obtain ⟨T, hT⟩ := gibbsKernel_eventually_mixes c n hε
  let f : OmegaState n → ℕ := fun x ↦
    sInf {t : ℕ | probTvDist ((gibbsKernel c n ^ t) x) (gibbsStationary c n) < ε}
  rw [mixingTime_def, emixingTime_def]
  have hsup : ((Finset.univ.sup' Finset.univ_nonempty f : ℕ) : ℕ∞) = ⨆ x, (f x : ℕ∞) := by
    refine le_antisymm ?_ (iSup_le fun x ↦ by exact_mod_cast Finset.le_sup' f (Finset.mem_univ x))
    obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    exact hx ▸ le_iSup (fun y ↦ (f y : ℕ∞)) x
  rw [hsup]; refine iSup_congr fun x ↦ ?_
  let A : Set ℕ := {t : ℕ | probTvDist ((gibbsKernel c n ^ t) x) (gibbsStationary c n) < ε}
  have hA_ne : A.Nonempty := ⟨T, hT x⟩
  rw [show {t : ℕ∞ | ∃ m : ℕ, t = (m : ℕ∞) ∧
      probTvDist ((gibbsKernel c n ^ m) x) (gibbsStationary c n) < ε} = Nat.cast '' A by
    ext t; exact ⟨fun ⟨m, hm1, hm2⟩ ↦ ⟨m, hm2, hm1.symm⟩, fun ⟨m, hm1, hm2⟩ ↦ ⟨m, hm2.symm, hm1⟩⟩]
  exact le_antisymm
    (le_csInf (hA_ne.image _) fun _ ⟨m, hm, hm_eq⟩ ↦ hm_eq ▸ by exact_mod_cast Nat.sInf_le hm)
    (csInf_le (OrderBot.bddBelow _) ⟨sInf A, Nat.sInf_mem hA_ne, rfl⟩)
/-- For `ε > 0`, `emixingTime` of `gibbsKernel c n` is finite (`< ⊤`). -/
theorem emixingTime_gibbsKernel_lt_top (c : ℝ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    emixingTime ε (gibbsKernel c n) (gibbsStationary c n) < ⊤ :=
  coe_mixingTime_gibbsKernel c n hε ▸ ENat.natCast_lt_top _
/-- Attainment of `mixingTime` for `gibbsKernel c n` (`ε > 0`). -/
theorem probTvDist_gibbsKernel_pow_mixingTime_lt (c : ℝ) (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (x : OmegaState n) :
    probTvDist ((gibbsKernel c n ^ mixingTime ε (gibbsKernel c n) (gibbsStationary c n)) x)
      (gibbsStationary c n) < ε := by
  obtain ⟨T, hT⟩ := gibbsKernel_eventually_mixes c n hε
  let A : Set ℕ := {t : ℕ | probTvDist ((gibbsKernel c n ^ t) x) (gibbsStationary c n) < ε}
  have hle : sInf A ≤ mixingTime ε (gibbsKernel c n) (gibbsStationary c n) := by
    rw [mixingTime_def]; exact Finset.le_sup'
      (fun y ↦ sInf {t : ℕ | probTvDist ((gibbsKernel c n ^ t) y) (gibbsStationary c n) < ε})
      (Finset.mem_univ x)
  exact (antitone_probTvDist_pow (gibbsKernel c n) (gibbsKernel_invariant c n) x hle).trans_lt
    (Nat.sInf_mem (s := A) ⟨T, hT x⟩)
/-- Lower-bound criterion for `mixingTime` of `gibbsKernel c n` (`ε > 0`). -/
theorem succ_le_mixingTime_gibbsKernel_of_le (c : ℝ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) {t : ℕ}
    (h : ∃ x : OmegaState n, ε ≤ probTvDist ((gibbsKernel c n ^ t) x) (gibbsStationary c n)) :
    t + 1 ≤ mixingTime ε (gibbsKernel c n) (gibbsStationary c n) := by
  by_contra! hlt; obtain ⟨x, hx⟩ := h
  have hanti := antitone_probTvDist_pow (gibbsKernel c n) (gibbsKernel_invariant c n) x
    (Nat.lt_succ_iff.mp hlt); linarith [probTvDist_gibbsKernel_pow_mixingTime_lt c n hε x]
/-- Specialized `1/4`-mixing-time lower bound criterion for `tau`. -/
theorem succ_le_tau_gibbsKernel_of_le (c : ℝ) (n : ℕ) {t : ℕ}
    (h : ∃ x : OmegaState n, 1 / 4 ≤ probTvDist ((gibbsKernel c n ^ t) x) (gibbsStationary c n)) :
    t + 1 ≤ tau (gibbsKernel c n) (gibbsStationary c n) := by
  rw [tau_def]; exact succ_le_mixingTime_gibbsKernel_of_le c n (by norm_num) h
/-- Submultiplicativity `mixingTime ε K_{c,n} π_{c,n} ≤ ⌈log₂(1 / ε)⌉₊ * tau K_{c,n} π_{c,n}` for
all `ε > 0` (`Section 1.3`, `RBMv0.tex` line 231). -/
theorem mixingTime_gibbsKernel_le_ceil_logb_mul_tau (c : ℝ) (n : ℕ) {ε : ℝ}
    (hε0 : 0 < ε) : mixingTime ε (gibbsKernel c n) (gibbsStationary c n) ≤
      ⌈Real.logb 2 (1 / ε)⌉₊ * tau (gibbsKernel c n) (gibbsStationary c n) := by
  rcases lt_or_ge ε 1 with hε1 | hε1
  · set K := gibbsKernel c n; set π := gibbsStationary c n
    set t₀ := tau K π; set k := ⌈Real.logb 2 (1 / ε)⌉₊
    have hk_pos : 0 < k := Nat.ceil_pos.mpr (Real.logb_pos (by norm_num) (one_lt_one_div hε0 hε1))
    have hhalf_pow : (1 / 2 : ℝ) ^ k ≤ ε := by
      have hrpow : 1 / ε ≤ (2 : ℝ) ^ (k : ℝ) :=
        (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mp (Nat.le_ceil _)
      rw [Real.rpow_natCast, div_le_iff₀ hε0, ← inv_le_iff_one_le_mul₀' (by positivity)] at hrpow
      simpa [one_div, inv_pow] using hrpow
    let pairDist : OmegaState n × OmegaState n → ℝ :=
      fun p ↦ probTvDist ((K ^ t₀) p.1) ((K ^ t₀) p.2)
    let ρ : ℝ := Finset.univ.sup' Finset.univ_nonempty pairDist
    have hρ_nn : 0 ≤ ρ := (probTvDist_nonneg _ _).trans
      (Finset.le_sup' pairDist (Finset.mem_univ (Classical.arbitrary _)))
    have hρ_lt_half : ρ < 1 / 2 := Finset.sup'_lt_iff _ |>.mpr fun p _ ↦ by
      have h1 := probTvDist_gibbsKernel_pow_mixingTime_lt c n (by norm_num : (0 : ℝ) < 1 / 4) p.1
      have h2 := probTvDist_gibbsKernel_pow_mixingTime_lt c n (by norm_num : (0 : ℝ) < 1 / 4) p.2
      have htri := probTvDist_triangle ((K ^ t₀) p.1) π ((K ^ t₀) p.2)
      rw [probTvDist_comm π ((K ^ t₀) p.2)] at htri
      dsimp [pairDist, K, π, t₀] at htri ⊢; rw [tau_def] at htri ⊢; linarith
    have hdob : dobrushinCoeff (K ^ t₀) ≤ ρ :=
      (ProbabilityTheory.dobrushinCoeff_le_iff hρ_nn).mpr fun x x' ↦ by
        have hle : probTvDist ((K ^ t₀) x) ((K ^ t₀) x') ≤ ρ :=
          Finset.le_sup' pairDist (Finset.mem_univ (x, x')); rw [probTvDist_def] at hle; linarith
    have hinv_pow {M : Kernel (OmegaState n) (OmegaState n)} (hM : M.Invariant π) (m : ℕ) :
        (M ^ m).Invariant π := Nat.rec Measure.id_comp
      (fun m ih ↦ by rw [← Nat.add_one, Nat.add_comm, Kernel.pow_add, pow_one]; exact hM.comp ih) m
    refine mixingTime_le_of_forall_lt fun x ↦ ?_
    have hπ_inv : ((K ^ t₀) ^ k).Invariant π := hinv_pow (hinv_pow (gibbsKernel_invariant c n) t₀) k
    have htv_pow := ProbabilityTheory.tvDist_pow_comp_le (K ^ t₀)
      (μ := Measure.dirac x) (μ' := π) (by simp) k
    rw [← kernel_pow_apply_eq_comp_dirac, hπ_inv.def, ← pow_mul, Nat.mul_comm t₀ k] at htv_pow
    have hdirac : tvDist (Measure.dirac x) π ≤ 2 := tvDist_le_add.trans_eq (by simp; norm_num)
    have hdob_nn : 0 ≤ dobrushinCoeff (K ^ t₀) := by
      have h := ProbabilityTheory.tvDist_le_two_mul_dobrushinCoeff (K ^ t₀) x x
      rw [tvDist_self] at h; linarith
    exact (show probTvDist ((K ^ (k * t₀)) x) π ≤ ρ ^ k by
      rw [probTvDist_def]
      linarith [htv_pow.trans (mul_le_mul_of_nonneg_left hdirac (pow_nonneg hdob_nn k)),
        pow_le_pow_left₀ hdob_nn hdob k]).trans_lt
      ((pow_lt_pow_left₀ hρ_lt_half hρ_nn hk_pos.ne').trans_le hhalf_pow)
  · refine (mixingTime_le_of_forall_lt (t := 0) fun x ↦ ?_).trans (Nat.zero_le _)
    set π := gibbsStationary c n
    have hsum1 : (∑ y : OmegaState n, π.real {y}) = 1 := by
      rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
    have hx_pos : 0 < π.real {x} := by
      rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
      · have hsub : Subsingleton (OmegaState 0) := ⟨fun a b ↦ Subtype.ext <| by
          obtain ⟨_, _, ha⟩ := mem_omegaFinset.mp a.2; obtain ⟨_, _, hb⟩ := mem_omegaFinset.mp b.2
          simp [← ha, ← hb]⟩
        have huniv : (Finset.univ : Finset (OmegaState 0)) = {x} := by
          ext z; simp [Subsingleton.elim z x]
        rw [huniv, Finset.sum_singleton] at hsum1; linarith
      · exact gibbsStationary_real_singleton_pos hn c x
    have hx_le1 : π.real {x} ≤ 1 := by
      rw [← hsum1]
      exact Finset.single_le_sum (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ x)
    have hk0 : (gibbsKernel c n ^ 0) x = Measure.dirac x := by
      rw [pow_zero]; change Kernel.id x = _; rw [Kernel.id_apply]
    have htv_le : probTvDist (Measure.dirac x) π ≤ 1 - π.real {x} := by
      rw [probTvDist_eq_iSup_abs_measureReal_sub]
      refine ciSup_le fun B ↦ ?_
      by_cases hB : MeasurableSet B
      · rw [ciSup_pos hB]
        by_cases hxB : x ∈ B
        · have hdir : (Measure.dirac x).real B = 1 := by
            rw [Measure.real, Measure.dirac_apply' x hB,
              Set.indicator_of_mem hxB, Pi.one_apply, ENNReal.toReal_one]
          have hlo : π.real {x} ≤ π.real B :=
            measureReal_mono (Set.singleton_subset_iff.mpr hxB)
          have hhi : π.real B ≤ 1 :=
            (measureReal_mono (Set.subset_univ B)).trans_eq probReal_univ
          rw [hdir, abs_of_nonneg (by linarith)]
          linarith
        · have hdir : (Measure.dirac x).real B = 0 := by
            rw [Measure.real, Measure.dirac_apply' x hB,
              Set.indicator_of_notMem hxB, ENNReal.toReal_zero]
          have hsub : B ⊆ ({x} : Set (OmegaState n))ᶜ :=
            fun z hz hzx ↦ hxB ((Set.mem_singleton_iff.mp hzx) ▸ hz)
          have hhi : π.real B ≤ 1 - π.real {x} :=
            (measureReal_mono hsub).trans_eq
              (probReal_compl_eq_one_sub (measurableSet_singleton x))
          rw [hdir, zero_sub, abs_neg, abs_of_nonneg measureReal_nonneg]
          exact hhi
      · have h0 : (⨆ (_ : MeasurableSet B), |(Measure.dirac x).real B - π.real B|) = 0 := by
          simp [hB]
        linarith
    rw [hk0]; linarith
/-- Two-sided Hoeffding tail bound for `gibbsKernel c n` (`n > 0`, `ε ≥ 0`). -/
theorem gibbsKernel_abs_ge_le {n : ℕ} (hn : 0 < n) (c : ℝ) (x : OmegaState n)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (gibbsKernel c n x).real {x' : OmegaState n | ε ≤ |(x' : ℝ) - dynMap c x|} ≤
      2 * Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let v : ℝ≥0 := ⟨1 / (4 * (n : ℝ)), by positivity⟩
  have hsub : ProbabilityTheory.HasSubgaussianMGF
      (fun x' : OmegaState n ↦ (x' : ℝ) - dynMap c x) v (gibbsKernel c n x) := by
    refine ⟨fun _ ↦ Integrable.of_finite, fun t ↦ ?_⟩
    let p : I := unitInterval.sigmoid (c * (x : ℝ)); let u : ℝ := t / (n : ℝ)
    have hp_coe : (p : ℝ) = dynMap c x := by rw [dynMap_apply]; rfl
    have hbern : (p : ℝ) * Real.exp (u * (1 - (p : ℝ))) +
        (1 - (p : ℝ)) * Real.exp (u * -(p : ℝ)) ≤ Real.exp (u ^ 2 / 8) := by
      let μ₁ : Measure ℕ := ProbabilityTheory.binomial 1 p
      let X : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 1
      have hIic1 : Finset.Iic 1 = ({0, 1} : Finset ℕ) := by decide
      have hμX : μ₁[X] = (p : ℝ) := by rw [ProbabilityTheory.integral_binomial, hIic1]; simp [X]
      have hmgf := (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := μ₁) (a := (0 : ℝ))
        (b := 1) (measurable_of_countable X).aemeasurable (Filter.Eventually.of_forall fun k ↦
          by dsimp [X]; split_ifs <;> constructor <;> norm_num)).mgf_le u
      rw [ProbabilityTheory.mgf, hμX, ProbabilityTheory.integral_binomial, hIic1] at hmgf
      simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton,
        Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero, pow_one,
        Nat.choose_self, tsub_self, smul_eq_mul, X, ↓reduceIte, zero_sub, one_ne_zero] at hmgf
      rw [show (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) * u ^ 2 / 2 = u ^ 2 / 8 by norm_num; ring]
        at hmgf; linarith
    rw [ProbabilityTheory.mgf, gibbsKernel_apply,
      integral_map (measurable_of_countable _).aemeasurable
        (measurable_of_finite _).aestronglyMeasurable, ProbabilityTheory.integral_binomial,
      show Finset.Iic n = Finset.range (n + 1) by ext k; simp,
      show (∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) •
            Real.exp (t * ((ofNatGrid n k : ℝ) - dynMap c x))) =
        ((p : ℝ) * Real.exp (u * (1 - (p : ℝ))) +
          (1 - (p : ℝ)) * Real.exp (u * -(p : ℝ))) ^ n by
        rw [add_pow]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [ofNatGrid_of_le hkle, coe_ofFinGrid, ← hp_coe, smul_eq_mul, mul_pow, mul_pow,
          ← Real.exp_nat_mul, ← Real.exp_nat_mul,
          show t * ((k : ℝ) / (n : ℝ) - (p : ℝ)) =
            (k : ℝ) * (u * (1 - (p : ℝ))) + ((n - k : ℕ) : ℝ) * (u * -(p : ℝ)) by
            rw [Nat.cast_sub hkle]; dsimp [u]; field_simp [hn0]; ring, Real.exp_add]; ring]
    refine (pow_le_pow_left₀ (add_nonneg (mul_nonneg p.2.1 (Real.exp_pos _).le)
      (mul_nonneg (sub_nonneg.mpr p.2.2) (Real.exp_pos _).le)) hbern n).trans_eq ?_
    rw [← Real.exp_nat_mul]; congr 1
    change (n : ℝ) * (u ^ 2 / 8) = (1 / (4 * (n : ℝ))) * t ^ 2 / 2; dsimp [u]; field_simp [hn0]
    ring
  let S₁ := {x' : OmegaState n | ε ≤ (x' : ℝ) - dynMap c x}
  let S₂ := {x' : OmegaState n | ε ≤ -((x' : ℝ) - dynMap c x)}
  have hpos := hsub.measure_ge_le hε; have hneg := hsub.neg.measure_ge_le hε
  have hexp_eq : -ε ^ 2 / (2 * (v : ℝ)) = -2 * (n : ℝ) * ε ^ 2 := by
    change -ε ^ 2 / (2 * (1 / (4 * (n : ℝ)))) = -2 * (n : ℝ) * ε ^ 2; field_simp [hn0]; ring
  rw [hexp_eq] at hpos hneg; simp only [Pi.neg_apply] at hneg
  rw [show {x' : OmegaState n | ε ≤ |(x' : ℝ) - dynMap c x|} = S₁ ∪ S₂ by
    ext x'; simp [S₁, S₂, le_abs]]
  linarith [measureReal_union_le (μ := gibbsKernel c n x) S₁ S₂]
/-- Open-interval Hoeffding concentration bound (`n ≥ 1`, `ε > 0`, `Lemma 4`). -/
theorem gibbsKernel_Ioo_ge {n : ℕ} (hn : 0 < n) (c : ℝ) (x : OmegaState n)
    {ε : ℝ} (hε : 0 < ε) : 1 - 2 * Real.exp (-2 * (n : ℝ) * ε ^ 2) ≤ (gibbsKernel c n x).real
      {x' : OmegaState n | (x' : ℝ) ∈ Set.Ioo (dynMap c x - ε) (dynMap c x + ε)} := by
  have htail := gibbsKernel_abs_ge_le hn c x hε.le
  rw [← show {x' : OmegaState n | (x' : ℝ) ∈ Set.Ioo (dynMap c x - ε) (dynMap c x + ε)}ᶜ =
      {x' : OmegaState n | ε ≤ |(x' : ℝ) - dynMap c x|} by
    ext x'
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_Ioo, ← not_lt, abs_sub_lt_iff]
    exact not_congr ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩,
    probReal_compl_eq_one_sub MeasurableSet.of_discrete] at htail; linarith
/-- Integrability of `2 exp(-2 n ε²)` on `(0, ∞)` for `n > 0`. -/
theorem integrableOn_two_exp_neg_two_mul_sq {n : ℕ} (hn : 0 < n) :
    IntegrableOn (fun ε : ℝ ↦ 2 * Real.exp (-2 * (n : ℝ) * ε ^ 2)) (Set.Ioi 0) := by
  simpa [IntegrableOn, neg_mul] using
    (integrableOn_Ioi_exp_neg_mul_sq_iff.mpr (by positivity : (0 : ℝ) < 2 * n)).const_mul 2
/-- Half-line Gaussian integral `∫₀^∞ 2 exp(-2 n ε²) dε = √(π / (2n))` for `n > 0` (`Lemma 4`). -/
theorem integral_two_exp_neg_two_mul_sq {n : ℕ} (hn : 0 < n) :
    (∫ ε in Set.Ioi (0 : ℝ), 2 * Real.exp (-2 * (n : ℝ) * ε ^ 2)) =
      Real.sqrt (Real.pi / (2 * (n : ℝ))) := by
  have hpos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  let a : ℝ := Real.sqrt (2 * (n : ℝ)); have ha : 0 < a := Real.sqrt_pos.mpr hpos
  rw [show (fun ε : ℝ ↦ 2 * Real.exp (-2 * (n : ℝ) * ε ^ 2)) =
      fun ε : ℝ ↦ 2 * Real.exp (-(1 : ℝ) * (a * ε) ^ 2) by
    ext ε; dsimp [a]; rw [mul_pow, Real.sq_sqrt hpos.le]; ring_nf, integral_const_mul,
    integral_comp_mul_left_Ioi (fun u : ℝ ↦ Real.exp (-(1 : ℝ) * u ^ 2)) 0 ha,
    mul_zero, integral_gaussian_Ioi 1, div_one, smul_eq_mul, Real.sqrt_div Real.pi_pos.le]
  dsimp [a]; field_simp [ha.ne']
/-- Tail-integral Hoeffding bound on the `L¹` deviation of `gibbsKernel c n` from `dynMap c x`
(`Lemma 4`). -/
theorem integral_abs_sub_dynMap_le_integral {n : ℕ} (hn : 0 < n) (c : ℝ) (x : OmegaState n) :
    (∫ x', |(x' : ℝ) - dynMap c x| ∂(gibbsKernel c n x)) ≤
      ∫ ε in Set.Ioi (0 : ℝ), 2 * Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
  let f : OmegaState n → ℝ := fun x' ↦ |(x' : ℝ) - dynMap c x|
  rw [(Integrable.of_finite (f := f)).integral_eq_integral_meas_le
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)]
  have hg₂ := integrableOn_two_exp_neg_two_mul_sq hn
  have hanti : Antitone fun ε : ℝ ↦ (gibbsKernel c n x).real {x' : OmegaState n | ε ≤ f x'} :=
    fun _ _ hab ↦ measureReal_mono fun _ hx' ↦ hab.trans hx'
  have hbnd : ∀ ε ∈ Set.Ioi (0 : ℝ), (gibbsKernel c n x).real {x' : OmegaState n | ε ≤ f x'} ≤
      2 * Real.exp (-2 * (n : ℝ) * ε ^ 2) := fun ε hε ↦ gibbsKernel_abs_ge_le hn c x hε.le
  exact setIntegral_mono_on (hg₂.mono' hanti.measurable.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr <| Filter.Eventually.of_forall fun ε hε ↦
      (Real.norm_of_nonneg measureReal_nonneg).trans_le (hbnd ε hε))) hg₂ measurableSet_Ioi hbnd
/-- Expected absolute deviation bound `E_{X' ~ K_{c,n}(x, ·)} |X' - m_c(x)| ≤ √(π / (2n))`
(`Lemma 4`). -/
theorem integral_abs_sub_dynMap_le {n : ℕ} (hn : 0 < n) (c : ℝ) (x : OmegaState n) :
    (∫ x', |(x' : ℝ) - dynMap c x| ∂(gibbsKernel c n x)) ≤ Real.sqrt (Real.pi / (2 * (n : ℝ))) :=
  (integral_abs_sub_dynMap_le_integral hn c x).trans_eq (integral_two_exp_neg_two_mul_sq hn)
/-- Finite-sum form `∑_{x' ∈ Ω_n} K_{c,n}(x, {x'}) |x' - m_c(x)| ≤ √(π / (2n))` (`n > 0`,
`Lemma 4`). -/
theorem sum_gibbsKernel_mul_abs_sub_dynMap_le {n : ℕ} (hn : 0 < n) (c : ℝ) (x : OmegaState n) :
    (∑ x' : OmegaState n, (gibbsKernel c n x).real {x'} * |(x' : ℝ) - dynMap c x|) ≤
      Real.sqrt (Real.pi / (2 * (n : ℝ))) := by
  simpa [integral_fintype, smul_eq_mul] using integral_abs_sub_dynMap_le hn c x
end Papers.arxiv_2410_08423
