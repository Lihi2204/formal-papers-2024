module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Gerasimenko, "Towards kinetic
   equations of open systems of active soft matter", arXiv:2412.09137,
   https://arxiv.org/abs/2412.09137, DOI: https://doi.org/10.1007/978-3-031-77378-5_11. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_09137/README.md.
-/

public import Papers.arxiv_2412_09137.KineticEquation
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Convergence Threshold Counterexample (`arXiv:2412.09137`)

Compiling genuine-carrier counterexample (`erratum_convergence_exponential_threshold`) documenting
the convergence threshold discrepancies in `main.tex`
(`main.tex:721-722, 780-782, 811-817`):
1. `‖F_{1+0}^0‖_{L^1} < e^{-(3s+2)}` does not guarantee `L^1_2` summability when environment
   marginals have norm `1`.
2. The threshold `e^{-4} < 1/2` is strictly smaller than `1/2`, yet at `α = 1/2` with
   `‖F_{0+n}^0‖ = 2^{-n}`, the majorant series `∑ 2^{n+1} ‖F_{0+n}^0‖ = ∑ 2` diverges.
3. On an explicit two-species `TwoBodyOpenSystem` with `g ≡ 1`,
   `sup_n (e^{-5})^{-n} ‖F_{0+n}^0‖ < ∞` (`e^{-5} < e^{-4}`), and small positive initial tracer
   densities (`‖F_{1+0}^0‖ < e^{-(3s+2)}`), at `t = log 2` the perturbation has `‖K(log 2)‖ ≥ 1`
   and `T(log 2)` is non-invertible.
-/

public section

open Filter MeasureTheory NormedSpace Topology
open scoped ENNReal Finset NNReal Nat

namespace Papers.arxiv_2412_09137

noncomputable section

section ConvergenceCounterexample

private abbrev KeOmega : Type := EntityState (Fin 2) ℝ

private def keNu : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)

private def keMu : Measure KeOmega := entityMeasure (𝓙 := Fin 2) keNu

private lemma keNu_univ : keNu Set.univ = 1 := by
  rw [keNu, Measure.restrict_apply_univ, Real.volume_Ioo]
  simp

private instance instIsFiniteMeasureKeNu : IsFiniteMeasure keNu :=
  ⟨by rw [keNu_univ]; exact ENNReal.one_lt_top⟩

private lemma keMu_univ : keMu Set.univ = 2 := by
  rw [keMu, entityMeasure_def]
  have hprod : ((Measure.count : Measure (Fin 2)).prod keNu) Set.univ =
      (Measure.count (Set.univ : Set (Fin 2))) * keNu Set.univ := by
    rw [← Set.univ_prod_univ]
    exact Measure.prod_prod (Set.univ : Set (Fin 2)) (Set.univ : Set ℝ)
  rw [hprod, Measure.count_univ, keNu_univ, mul_one]
  norm_num

private instance instIsFiniteMeasureKeMu : IsFiniteMeasure keMu :=
  ⟨by rw [keMu_univ]; norm_num⟩

private lemma integral_keNu_const (c : ℝ) :
    ∫ _ : ℝ, c ∂keNu = c := by
  rw [integral_const, smul_eq_mul, Measure.real_def, keNu_univ, ENNReal.toReal_one, one_mul]

private lemma integral_keMu_of_fst_const (f : KeOmega → ℝ)
    (hf : ∀ j v, f (j, v) = f (j, 0)) (hint : Integrable f keMu) :
    ∫ p : KeOmega, f p ∂keMu = f (0, 0) + f (1, 0) := by
  rw [keMu, entityMeasure_def] at hint ⊢
  rw [integral_prod _ hint]
  simp_rw [integral_congr_ae (Eventually.of_forall fun v ↦ hf _ v), integral_keNu_const]
  rw [integral_count, Fin.sum_univ_two]

private lemma keConstFenv_sym (c : ℝ) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ)
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ KeOmega) σ.symm)
      (measurePreserving_piCongrLeft (fun _ : Fin n ↦ keMu) σ.symm)
      (Lp.const 1 (Measure.pi fun _ : Fin n ↦ keMu) c) =
    Lp.const 1 (Measure.pi fun _ : Fin n ↦ keMu) c := by
  apply Lp.ext_iff.2
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin n ↦ keMu) σ.symm
  have hconst := Lp.coeFn_const (p := 1) (μ := Measure.pi fun _ : Fin n ↦ keMu) c
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (Lp.const 1 (Measure.pi fun _ : Fin n ↦ keMu) c) hmp,
    hmp.quasiMeasurePreserving.ae_eq_comp hconst, hconst] with y h1 h2 h3
  change (Lp.compMeasurePreserving _ hmp
    (Lp.const 1 (Measure.pi fun _ : Fin n ↦ keMu) c) :
    (Fin n → KeOmega) → ℝ) y = _
  rw [h1]
  exact h2.trans h3.symm

private lemma coeFn_tracerDensity_fst_ae_ke (F₁₀ : StateSector KeOmega keMu 0) :
    (fun x : Config KeOmega 0 ↦ tracerDensity keMu F₁₀ x.1) =ᵐ[configMeasure keMu 0] F₁₀.1 := by
  let oneFenv : ∀ n : ℕ, Lp ℝ 1 (Measure.pi fun _ : Fin n ↦ keMu) :=
    fun n ↦ Lp.const 1 (Measure.pi fun _ : Fin n ↦ keMu) (1 : ℝ)
  let oneG : ∀ n : ℕ, BoundedBorelMap (Config KeOmega n) ℝ :=
    fun _ ↦ BoundedBorelMap.const (1 : ℝ)
  have oneG_sym : ∀ n, IsEnvSymmetric (oneG n) := fun n ↦ by
    rw [isEnvSymmetric_iff]; intro σ x
    change (BoundedBorelMap.const (1 : ℝ) : BoundedBorelMap (Config KeOmega n) ℝ)
        (permuteEnv σ x) =
      (BoundedBorelMap.const (1 : ℝ) : BoundedBorelMap (Config KeOmega n) ℝ) x
    rw [BoundedBorelMap.const_apply, BoundedBorelMap.const_apply]
  have hF0 : (oneFenv 0 : (Fin 0 → KeOmega) → ℝ) =ᵐ[Measure.pi fun _ : Fin 0 ↦ keMu] 1 :=
    Lp.coeFn_const (p := 1) (μ := Measure.pi fun _ : Fin 0 ↦ keMu) (1 : ℝ)
  have hg0 : ∀ x, oneG 0 x = 1 := fun x ↦ by
    change (BoundedBorelMap.const (1 : ℝ) : BoundedBorelMap (Config KeOmega 0) ℝ) x = 1
    rw [BoundedBorelMap.const_apply]
  have hzero := correlatedSectorState_zero keMu oneFenv (keConstFenv_sym 1) oneG oneG_sym F₁₀
    hF0 hg0
  have hae := coeFn_correlatedSectorState keMu oneFenv (keConstFenv_sym 1) oneG oneG_sym F₁₀ 0
  rw [hzero] at hae
  have hsnd : (fun x : Config KeOmega 0 ↦ oneFenv 0 x.2) =ᵐ[configMeasure keMu 0] 1 := by
    rw [configMeasure_def]
    exact Measure.quasiMeasurePreserving_snd.ae_eq_comp hF0
  filter_upwards [hae, hsnd] with x hx1 hx2
  have hg1 : oneG 0 x = 1 := hg0 x
  have h0x : oneFenv 0 x.2 = 1 := hx2
  rw [hx1, hg1, one_mul, h0x, mul_one]

private def keSys : TwoBodyOpenSystem KeOmega keMu where
  rateTracer _ := 0
  rateTracerBound := 0
  kernelTracer _ _ := 1 / 2
  measurable_rateTracer := measurable_const
  rateTracer_nonneg _ := le_rfl
  rateTracer_le _ := le_rfl
  measurable_kernelTracer := measurable_const
  kernelTracer_nonneg _ _ := by norm_num
  integral_kernelTracer _ := by
    rw [integral_keMu_of_fst_const _ (fun _ _ ↦ rfl) (integrable_const _)]
    norm_num
  rateEnv1 _ := 0
  rateEnv1Bound := 0
  kernelEnv1 _ _ := 1 / 2
  measurable_rateEnv1 := measurable_const
  rateEnv1_nonneg _ := le_rfl
  rateEnv1_le _ := le_rfl
  measurable_kernelEnv1 := measurable_const
  kernelEnv1_nonneg _ _ := by norm_num
  integral_kernelEnv1 _ := by
    rw [integral_keMu_of_fst_const _ (fun _ _ ↦ rfl) (integrable_const _)]
    norm_num
  rateEnv2 _ _ := 0
  rateEnv2Bound := 0
  kernelEnv2 _ _ _ := 1 / 2
  measurable_rateEnv2 := measurable_const
  rateEnv2_nonneg _ _ := le_rfl
  rateEnv2_le _ _ := le_rfl
  measurable_kernelEnv2 := measurable_const
  kernelEnv2_nonneg _ _ _ := by norm_num
  integral_kernelEnv2 _ _ := by
    rw [integral_keMu_of_fst_const _ (fun _ _ ↦ rfl) (integrable_const _)]
    norm_num
  rateInt _ _ := 1
  rateIntBound := 1
  kernelInt _ _ _ := 1 / 2
  measurable_rateInt := measurable_const
  rateInt_nonneg _ _ := zero_le_one
  rateInt_le _ _ := le_rfl
  measurable_kernelInt := measurable_const
  kernelInt_nonneg _ _ _ := by norm_num
  integral_kernelInt _ _ := by
    rw [integral_keMu_of_fst_const _ (fun _ _ ↦ rfl) (integrable_const _)]
    norm_num

private lemma measurable_keF10Fn :
    Measurable (fun x : Config KeOmega 0 ↦
      if x.1.1 = 0 then (3 / 4 : ℝ) else (1 / 4 : ℝ)) :=
  Measurable.ite ((measurable_fst.comp measurable_fst) (MeasurableSet.singleton (0 : Fin 2)))
    measurable_const measurable_const

private lemma integrable_keF10Fn :
    Integrable (fun x : Config KeOmega 0 ↦
      if x.1.1 = 0 then (3 / 4 : ℝ) else (1 / 4 : ℝ)) (configMeasure keMu 0) :=
  Integrable.of_bound measurable_keF10Fn.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by split_ifs <;> norm_num)

private def keF10 : StateSector KeOmega keMu 0 :=
  StateSector.ofIntegrable
    (fun x : Config KeOmega 0 ↦ if x.1.1 = 0 then (3 / 4 : ℝ) else (1 / 4 : ℝ))
    integrable_keF10Fn (isEnvSymmetric_zero_sector _)

private lemma norm_keF10_eq_one : ‖keF10‖ = 1 := by
  change ‖keF10.1‖ = 1
  rw [L1.norm_eq_integral_norm]
  have hae : (fun x : Config KeOmega 0 ↦ ‖(keF10.1 : Config KeOmega 0 → ℝ) x‖)
      =ᵐ[configMeasure keMu 0]
      fun x : Config KeOmega 0 ↦ if x.1.1 = 0 then (3 / 4 : ℝ) else (1 / 4 : ℝ) := by
    filter_upwards [StateSector.coeFn_ofIntegrable _ integrable_keF10Fn
      (isEnvSymmetric_zero_sector _)] with x hx
    have hx' : (keF10.1 : Config KeOmega 0 → ℝ) x =
        if x.1.1 = 0 then (3 / 4 : ℝ) else (1 / 4 : ℝ) := hx
    rw [hx', Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> norm_num)]
  have hint_prod : Integrable (fun x : Config KeOmega 0 ↦
      if x.1.1 = 0 then (3 / 4 : ℝ) else (1 / 4 : ℝ))
      (keMu.prod (Measure.pi fun _ : Fin 0 ↦ keMu)) := by
    rw [← configMeasure_def]; exact integrable_keF10Fn
  have hpi : (Measure.pi fun _ : Fin 0 ↦ keMu) Set.univ = 1 := by
    rw [Measure.pi_univ]; simp only [Finset.univ_eq_empty, Finset.prod_empty]
  have hint_u : Integrable (fun u : KeOmega ↦
      if u.1 = 0 then (3 / 4 : ℝ) else (1 / 4 : ℝ)) keMu :=
    Integrable.of_bound (Measurable.ite (measurable_fst (MeasurableSet.singleton (0 : Fin 2)))
      measurable_const measurable_const).aestronglyMeasurable 1
      (Eventually.of_forall fun _ ↦ by split_ifs <;> norm_num)
  rw [integral_congr_ae hae, configMeasure_def, integral_prod_symm _ hint_prod]
  have hinner_eq : (fun y : Fin 0 → KeOmega ↦
      ∫ x : KeOmega, (if (x, y).1.1 = 0 then (3 / 4 : ℝ) else (1 / 4 : ℝ)) ∂keMu) =
      fun _ ↦ (1 : ℝ) := funext fun _ ↦ by
    rw [integral_keMu_of_fst_const _ (fun _ _ ↦ rfl) hint_u]; norm_num
  rw [hinner_eq, integral_const, smul_eq_mul, Measure.real_def, hpi, ENNReal.toReal_one, one_mul]

private def kePsiFn (x : Config KeOmega 0) : ℝ := if x.1.1 = 0 then 1 else -1

private lemma integrable_kePsiFn : Integrable kePsiFn (configMeasure keMu 0) :=
  Integrable.of_bound (Measurable.ite
    ((measurable_fst.comp measurable_fst) (MeasurableSet.singleton (0 : Fin 2)))
    measurable_const measurable_const).aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by dsimp [kePsiFn]; split_ifs <;> norm_num)

private def kePsi : StateSector KeOmega keMu 0 :=
  StateSector.ofIntegrable kePsiFn integrable_kePsiFn (isEnvSymmetric_zero_sector _)

private lemma norm_kePsi_eq_two : ‖kePsi‖ = 2 := by
  change ‖kePsi.1‖ = 2
  rw [L1.norm_eq_integral_norm]
  have hae : (fun x : Config KeOmega 0 ↦ ‖(kePsi.1 : Config KeOmega 0 → ℝ) x‖)
      =ᵐ[configMeasure keMu 0] fun _ ↦ (1 : ℝ) := by
    filter_upwards [StateSector.coeFn_ofIntegrable kePsiFn integrable_kePsiFn
      (isEnvSymmetric_zero_sector _)] with x hx
    have hx' : (kePsi.1 : Config KeOmega 0 → ℝ) x = kePsiFn x := hx
    rw [hx', Real.norm_eq_abs]; dsimp [kePsiFn]; split_ifs <;> norm_num
  have hcfg0 : (configMeasure keMu 0).real Set.univ = 2 := by
    rw [configMeasure_def, Measure.real_def, ← Set.univ_prod_univ, Measure.prod_prod,
      keMu_univ, Measure.pi_univ]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]; norm_num
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, hcfg0, mul_one]

private lemma kePsi_ne_zero : kePsi ≠ 0 := by
  intro h0
  have h2 := norm_kePsi_eq_two
  rw [h0, norm_zero] at h2
  norm_num at h2

private lemma keSys_dualSubsetGenerator_false (W : Finset (Fin 1)) :
    dualSubsetGenerator keSys 1 false W = 0 := by
  ext1 f; refine eq_of_forall_integral_boundedBorelMap_mul_eq fun b ↦ ?_
  rw [← integral_obsSubsetGenerator_mul_eq]
  have hzero : obsSubsetGenerator keSys 1 false W b = 0 := by
    ext x; rw [obsSubsetGenerator_def, BoundedBorelMap.zero_apply]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_apply, BoundedBorelMap.add_apply]
    have he1 : ∀ i ∈ W, obsEnv1Op keSys i b x = 0 := fun i _ ↦ by
      rw [obsEnv1Op_apply]; change (0 : ℝ) * _ = 0; simp
    have he2 : ∀ i₁ ∈ W, ∀ i₂ ∈ W.erase i₁, obsEnv2Op keSys i₁ i₂ b x = 0 := fun i₁ _ i₂ _ ↦ by
      rw [obsEnv2Op_apply]; change (0 : ℝ) * _ = 0; simp
    have hs1 : (∑ i ∈ W, obsEnv1Op keSys i) b x = 0 := by
      rw [sum_apply, ← BoundedBorelMap.evalCLM_apply x (∑ i ∈ W, obsEnv1Op keSys i b), map_sum]
      exact Finset.sum_eq_zero fun i hi ↦ by
        rw [BoundedBorelMap.evalCLM_apply]
        exact he1 i hi
    have hs2 : (∑ i₁ ∈ W, ∑ i₂ ∈ W.erase i₁, obsEnv2Op keSys i₁ i₂) b x = 0 := by
      simp only [sum_apply]
      rw [← BoundedBorelMap.evalCLM_apply x
        (∑ i₁ ∈ W, ∑ i₂ ∈ W.erase i₁, obsEnv2Op keSys i₁ i₂ b), map_sum]
      refine Finset.sum_eq_zero fun i₁ hi₁ ↦ ?_
      rw [map_sum]
      exact Finset.sum_eq_zero fun i₂ hi₂ ↦ by
        rw [BoundedBorelMap.evalCLM_apply]
        exact he2 i₁ hi₁ i₂ hi₂
    rw [hs1, hs2, add_zero]
  rw [hzero]
  simp only [BoundedBorelMap.zero_apply, zero_mul, integral_zero]
  exact (integral_eq_zero_of_ae ((Lp.coeFn_zero ℝ 1 _).mono fun x hx ↦ by
    change b x * (0 : Lp ℝ 1 (configMeasure keMu 1)) x = 0
    rw [hx, Pi.zero_apply, mul_zero])).symm

private lemma keSys_dualTracerOp_zero {n : ℕ} : dualTracerOp (n := n) keSys = 0 := by
  ext1 f; refine eq_of_forall_integral_boundedBorelMap_mul_eq fun b ↦ ?_
  rw [← integral_obsTracerOp_mul_eq]
  have hzero : obsTracerOp keSys b = 0 := by
    ext x; rw [obsTracerOp_apply, BoundedBorelMap.zero_apply]; change (0 : ℝ) * _ = 0; simp
  rw [hzero]
  simp only [BoundedBorelMap.zero_apply, zero_mul, integral_zero]
  exact (integral_eq_zero_of_ae ((Lp.coeFn_zero ℝ 1 _).mono fun x hx ↦ by
    change b x * (0 : Lp ℝ 1 (configMeasure keMu n)) x = 0
    rw [hx, Pi.zero_apply, mul_zero])).symm

private lemma keSys_dualIntOp_kePsi
    (F₁ : StateSector KeOmega keMu 1)
    (hF₁ : (F₁.1 : Config KeOmega 1 → ℝ) =ᵐ[configMeasure keMu 1]
      fun x : Config KeOmega 1 ↦ kePsiFn (x.1, Fin.elim0)) :
    dualIntOp keSys 0 F₁.1 = -F₁.1 := by
  refine eq_of_forall_integral_boundedBorelMap_mul_eq fun b ↦ ?_
  rw [← integral_obsIntOp_mul_eq]
  have hLHS : (∫ x : Config KeOmega 1, (obsIntOp keSys 0 b) x * F₁.1 x
        ∂(configMeasure keMu 1)) =
      ∫ x : Config KeOmega 1, (obsIntOp keSys 0 b) x * kePsiFn (x.1, Fin.elim0)
        ∂(configMeasure keMu 1) :=
    integral_congr_ae (hF₁.mono fun x hx ↦ congrArg ((obsIntOp keSys 0 b) x * ·) hx)
  have hRHS : (∫ x : Config KeOmega 1, b x * (-F₁.1) x ∂(configMeasure keMu 1)) =
      -∫ x : Config KeOmega 1, b x * kePsiFn (x.1, Fin.elim0)
        ∂(configMeasure keMu 1) := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg F₁.1, hF₁] with x hneg hx
    rw [hneg, Pi.neg_apply, hx]; ring
  rw [hLHS, hRHS]
  have hpsi_meas : Measurable (fun x : Config KeOmega 1 ↦ kePsiFn (x.1, Fin.elim0)) :=
    Measurable.ite ((measurable_fst.comp measurable_fst) (MeasurableSet.singleton (0 : Fin 2)))
      measurable_const measurable_const
  have hint1 : Integrable (fun x : Config KeOmega 1 ↦
      (obsIntOp keSys 0 b) x * kePsiFn (x.1, Fin.elim0)) (configMeasure keMu 1) :=
    Integrable.of_bound ((obsIntOp keSys 0 b).measurable.mul hpsi_meas).aestronglyMeasurable
      ‖obsIntOp keSys 0 b‖ (Eventually.of_forall fun x ↦ by
        rw [norm_mul]
        have hpsi : ‖kePsiFn (x.1, Fin.elim0)‖ ≤ 1 := by
          dsimp [kePsiFn]; split_ifs <;> norm_num
        exact (mul_le_mul (BoundedBorelMap.norm_coe_le_norm (obsIntOp keSys 0 b) x) hpsi
          (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _))
  have hint2 : Integrable (fun x : Config KeOmega 1 ↦
      b x * kePsiFn (x.1, Fin.elim0)) (configMeasure keMu 1) :=
    Integrable.of_bound (b.measurable.mul hpsi_meas).aestronglyMeasurable
      ‖b‖ (Eventually.of_forall fun x ↦ by
        rw [norm_mul]
        have hpsi : ‖kePsiFn (x.1, Fin.elim0)‖ ≤ 1 := by
          dsimp [kePsiFn]; split_ifs <;> norm_num
        exact (mul_le_mul (BoundedBorelMap.norm_coe_le_norm b x) hpsi (norm_nonneg _)
          (norm_nonneg _)).trans_eq (mul_one _))
  have hsum_eq : (fun x : Config KeOmega 1 ↦
        (obsIntOp keSys 0 b) x * kePsiFn (x.1, Fin.elim0) +
          b x * kePsiFn (x.1, Fin.elim0)) =
      fun x ↦ (∫ v : KeOmega, (1 / 2 : ℝ) * b (v, x.2) ∂keMu) *
        kePsiFn (x.1, Fin.elim0) := by
    ext x; rw [obsIntOp_apply]
    change (1 : ℝ) * ((∫ v, (1 / 2 : ℝ) * b (v, x.2) ∂keMu) - b x) *
      kePsiFn (x.1, Fin.elim0) + b x * kePsiFn (x.1, Fin.elim0) = _
    ring
  have hint_prod : Integrable (fun x : Config KeOmega 1 ↦
      (∫ v : KeOmega, (1 / 2 : ℝ) * b (v, x.2) ∂keMu) *
        kePsiFn (x.1, Fin.elim0)) (keMu.prod (Measure.pi fun _ : Fin 1 ↦ keMu)) := by
    rw [← configMeasure_def, ← hsum_eq]; exact hint1.add hint2
  have hzero_sum : (∫ x : Config KeOmega 1,
        (obsIntOp keSys 0 b) x * kePsiFn (x.1, Fin.elim0) ∂(configMeasure keMu 1)) +
      (∫ x : Config KeOmega 1,
        b x * kePsiFn (x.1, Fin.elim0) ∂(configMeasure keMu 1)) = 0 := by
    rw [← integral_add hint1 hint2, integral_congr_ae (Eventually.of_forall (congrFun hsum_eq)),
      configMeasure_def, integral_prod_symm _ hint_prod]
    have hinner : ∀ y : Fin 1 → KeOmega,
        (∫ u : KeOmega, (∫ v : KeOmega, (1 / 2 : ℝ) * b (v, y) ∂keMu) *
          kePsiFn (u, Fin.elim0) ∂keMu) = 0 := fun y ↦ by
      rw [integral_const_mul]
      have hint_u : Integrable (fun u : KeOmega ↦ kePsiFn (u, Fin.elim0)) keMu :=
        Integrable.of_bound (Measurable.ite
          (measurable_fst (MeasurableSet.singleton (0 : Fin 2)))
          measurable_const measurable_const).aestronglyMeasurable 1
          (Eventually.of_forall fun u ↦ by dsimp [kePsiFn]; split_ifs <;> norm_num)
      rw [integral_keMu_of_fst_const _ (fun _ _ ↦ rfl) hint_u]
      dsimp [kePsiFn]; norm_num
    simp_rw [hinner, integral_zero]
  linarith

private def keFenv : ∀ n : ℕ, Lp ℝ 1 (Measure.pi fun _ : Fin n ↦ keMu)
  | 0 => Lp.const 1 (Measure.pi fun _ : Fin 0 ↦ keMu) (1 : ℝ)
  | 1 => Lp.const 1 (Measure.pi fun _ : Fin 1 ↦ keMu) (1 : ℝ)
  | _ + 2 => 0

private lemma keFenv_sym (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ)
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ KeOmega) σ.symm)
      (measurePreserving_piCongrLeft (fun _ : Fin n ↦ keMu) σ.symm) (keFenv n) =
    keFenv n := by
  rcases n with _ | _ | n
  · exact keConstFenv_sym 1 0 σ
  · exact keConstFenv_sym 1 1 σ
  · change Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) _ _ 0 = 0; exact map_zero _

private lemma keFenv_add_two_norm_zero (m : ℕ) : ‖keFenv (m + 2)‖ = 0 := by
  change ‖(0 : Lp ℝ 1 (Measure.pi fun _ : Fin (m + 2) ↦ keMu))‖ = 0
  exact norm_zero

private def keG : ∀ n : ℕ, BoundedBorelMap (Config KeOmega n) ℝ :=
  fun _ ↦ BoundedBorelMap.const (1 : ℝ)

private lemma keG_sym (n : ℕ) : IsEnvSymmetric (keG n) := by
  rw [isEnvSymmetric_iff]; intro σ x
  change (BoundedBorelMap.const (1 : ℝ) : BoundedBorelMap (Config KeOmega n) ℝ)
      (permuteEnv σ x) =
    (BoundedBorelMap.const (1 : ℝ) : BoundedBorelMap (Config KeOmega n) ℝ) x
  rw [BoundedBorelMap.const_apply, BoundedBorelMap.const_apply]

private lemma keG_norm_le (n : ℕ) : ‖keG n‖ ≤ 1 :=
  (BoundedBorelMap.norm_le zero_le_one).2 fun x ↦ by
    change ‖(BoundedBorelMap.const (1 : ℝ) : BoundedBorelMap (Config KeOmega n) ℝ) x‖ ≤ 1
    rw [BoundedBorelMap.const_apply]; norm_num

private lemma keFenv_summable2 :
    Summable fun m : ℕ ↦ (2 : ℝ) ^ (m + 1) * (‖keG m‖ * ‖keFenv m‖) :=
  summable_of_ne_finset_zero (s := {0, 1}) fun m hm ↦ by
    rcases m with _ | _ | m
    · exact absurd (by simp) hm
    · exact absurd (by simp) hm
    · rw [keFenv_add_two_norm_zero, mul_zero, mul_zero]

private def keTailJoin01 :
    Config KeOmega 0 × (Fin 1 → KeOmega) ≃ᵐ Config KeOmega 1 where
  toFun p := (p.1.1, p.2)
  invFun x := ((x.1, Fin.elim0), x.2)
  left_inv _ := Prod.ext (Prod.ext rfl (funext fun i ↦ Fin.elim0 i)) rfl
  right_inv _ := rfl
  measurable_toFun := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  measurable_invFun := (measurable_fst.prodMk
    (Measurable.of_eval fun i ↦ Fin.elim0 i)).prodMk measurable_snd

private lemma measurePreserving_keTailJoin01 :
    MeasurePreserving keTailJoin01
      ((configMeasure keMu 0).prod (Measure.pi fun _ : Fin 1 ↦ keMu))
      (configMeasure keMu 1) := by
  have hfst : MeasurePreserving (fun y : Config KeOmega 0 ↦ y.1)
      (configMeasure keMu 0) keMu :=
    ⟨measurable_fst, by
      change Measure.map Prod.fst (configMeasure keMu 0) = keMu
      rw [configMeasure_def, Measure.map_fst_prod, Measure.pi_univ]; simp⟩
  rw [configMeasure_def (μ := keMu) (n := 1)]
  exact hfst.prod (MeasurePreserving.id (Measure.pi fun _ : Fin 1 ↦ keMu))

private lemma keSys_tracerFreeSectorExp_id (τ : ℝ) :
    tracerFreeSectorExp keSys 1 τ =
      ContinuousLinearMap.id ℝ (StateSector KeOmega keMu 0) := by
  have hgen : twoBodyDualGenerator keSys 1 0 = 0 := by
    ext1 f; apply Subtype.ext
    rw [coe_twoBodyDualGenerator_apply,
      show (Finset.univ : Finset (Fin 0)) = ∅ from by ext i; exact Fin.elim0 i,
      dualSubsetGenerator_true_empty, keSys_dualTracerOp_zero]
    rfl
  rw [tracerFreeSectorExp_def, evolveStateSector_def, hgen, smul_zero, NormedSpace.exp_zero,
    ContinuousLinearMap.one_def]

private lemma keSys_tracerPerturbationOp_kePsi :
    tracerPerturbationOp keSys 1 (Real.log 2) keFenv keFenv_sym keG keG_sym kePsi = -kePsi := by
  have ht : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hK_sum : Summable fun n : ℕ ↦
      scatteringCumulantOp keSys 1 (Real.log 2) keFenv keFenv_sym keG keG_sym 0 (n + 1) :=
    Summable.of_norm_bounded (((summable_nat_add_iff 1).2 keFenv_summable2).mul_left _)
      fun n ↦ (norm_scatteringCumulantOp_le keSys keFenv keFenv_sym keG keG_sym zero_le_one ht 0
        (n + 1)).trans_eq (by
          congr 1; congr 1
          exact (by rintro _ _ rfl; rfl : ∀ {a b : ℕ}, a = b →
            ‖keG a‖ * ‖keFenv a‖ = ‖keG b‖ * ‖keFenv b‖) (Nat.zero_add (n + 1)))
  have hts :=
    (ContinuousLinearMap.apply ℝ (StateSector KeOmega keMu 0) kePsi).map_tsum hK_sum
  dsimp only [ContinuousLinearMap.apply_apply] at hts
  rw [tracerPerturbationOp_def, hts, tsum_eq_single 0]
  · rw [scatteringCumulantOp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, keSys_tracerFreeSectorExp_id, ContinuousLinearMap.id_apply,
      correlatedSectorStateCLM_apply]
    let F₁ := correlatedSectorState keMu keFenv keFenv_sym keG keG_sym kePsi 1
    have htr_ae : (tracerDensity keMu kePsi : KeOmega → ℝ) =ᵐ[keMu]
        fun u ↦ kePsiFn (u, Fin.elim0) := by
      have h1 := coeFn_tracerDensity_fst_ae_ke kePsi
      have h2 := StateSector.coeFn_ofIntegrable kePsiFn integrable_kePsiFn
        (isEnvSymmetric_zero_sector _)
      have h12 : (fun x : Config KeOmega 0 ↦ tracerDensity keMu kePsi x.1)
          =ᵐ[keMu.prod (Measure.pi fun _ : Fin 0 ↦ keMu)] fun x ↦ kePsiFn x := by
        rw [← configMeasure_def]; exact h1.trans h2
      have hpi0 : (Measure.pi fun _ : Fin 0 ↦ keMu) Set.univ = 1 := by
        rw [Measure.pi_univ]; simp only [Finset.univ_eq_empty, Finset.prod_empty]
      have : NeZero (Measure.pi fun _ : Fin 0 ↦ keMu) :=
        ⟨fun h ↦ by rw [h] at hpi0; simp at hpi0⟩
      filter_upwards [Measure.ae_ae_of_ae_prod h12] with u hu
      obtain ⟨y, hy⟩ := hu.exists
      simpa [Subsingleton.elim y (Fin.elim0 : Fin 0 → KeOmega)] using hy
    have hF₁_ae : (F₁.1 : Config KeOmega 1 → ℝ) =ᵐ[configMeasure keMu 1]
        fun x ↦ kePsiFn (x.1, Fin.elim0) := by
      have hfst : (fun x : Config KeOmega 1 ↦ tracerDensity keMu kePsi x.1)
          =ᵐ[configMeasure keMu 1] fun x ↦ kePsiFn (x.1, Fin.elim0) := by
        rw [configMeasure_def]; exact Measure.quasiMeasurePreserving_fst.ae_eq_comp htr_ae
      have hsnd : (fun x : Config KeOmega 1 ↦ keFenv 1 x.2) =ᵐ[configMeasure keMu 1]
          fun _ ↦ (1 : ℝ) := by
        rw [configMeasure_def]
        exact Measure.quasiMeasurePreserving_snd.ae_eq_comp
          (Lp.coeFn_const (p := 1) (μ := Measure.pi fun _ : Fin 1 ↦ keMu) (1 : ℝ))
      filter_upwards [coeFn_correlatedSectorState keMu keFenv keFenv_sym keG keG_sym kePsi 1,
        hfst, hsnd] with x hx h1 h2
      have hg1 : keG 1 x = 1 := by
        change (BoundedBorelMap.const (1 : ℝ) : BoundedBorelMap (Config KeOmega 1) ℝ) x = 1
        rw [BoundedBorelMap.const_apply]
      have h2' : keFenv 1 x.2 = 1 := h2
      rw [hx, hg1, h1, h2', one_mul, mul_one]
    let A := dualSubsetGenerator keSys 1 true (Finset.univ : Finset (Fin 1))
    have hAF : A F₁.1 = -F₁.1 := by
      dsimp only [A]
      rw [dualSubsetGenerator_def, add_assoc, add_apply, add_apply, keSys_dualTracerOp_zero,
        zero_add]
      have hfalse : (∑ i : Fin 1, dualEnv1Op keSys i +
          ∑ i₁ : Fin 1, ∑ i₂ ∈ Finset.univ.erase i₁, dualEnv2Op keSys i₁ i₂) F₁.1 = 0 := by
        have h0 := congrArg (fun T ↦ T F₁.1)
          (keSys_dualSubsetGenerator_false (Finset.univ : Finset (Fin 1)))
        simpa [dualSubsetGenerator_def] using h0
      rw [← add_apply, hfalse, add_zero, ite_eq_left_iff.2 (fun h ↦ absurd rfl h), smul_apply,
        one_smul, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      exact keSys_dualIntOp_kePsi F₁ hF₁_ae
    have hpow : ∀ k : ℕ, (((Real.log 2) • A) ^ k) F₁.1 = (-Real.log 2) ^ k • F₁.1 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
          smul_apply, map_smul, hAF, smul_neg, smul_neg, smul_smul, ← neg_smul, pow_succ',
          neg_mul, mul_comm]
    have hexp_F₁ : NormedSpace.exp ((Real.log 2) • A) F₁.1 = (1 / 2 : ℝ) • F₁.1 := by
      have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((Real.log 2) • A)).mapL
        (ContinuousLinearMap.apply ℝ (Lp ℝ 1 (configMeasure keMu 1)) F₁.1)
      have h2 : HasSum (fun k : ℕ ↦ (k !⁻¹ : ℝ) • (((Real.log 2) • A) ^ k) F₁.1)
          ((1 / 2 : ℝ) • F₁.1) := by
        have hexp_val : Real.exp (-Real.log 2) = (1 / 2 : ℝ) := by
          rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
        have hre : HasSum (fun k : ℕ ↦ ((k !⁻¹ : ℝ) • (-Real.log 2) ^ k) • F₁.1)
            ((1 / 2 : ℝ) • F₁.1) := by
          rw [← hexp_val, Real.exp_eq_exp_ℝ]
          exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (-Real.log 2)).smul_const F₁.1
        refine hre.congr_fun fun k ↦ ?_
        rw [hpow k, smul_eq_mul, smul_smul]
      exact h1.unique h2
    have hcum : dualCumulant keSys 1 (Real.log 2) (castAddFinset 0 1) (castAddCompl 0 1)
        disjoint_sdiff_self_right F₁.1 = (-1 / 2 : ℝ) • F₁.1 := by
      have hcK : (castAddFinset 0 1 : Finset (Fin 1)) = ∅ :=
        Finset.card_eq_zero.1 (card_castAddFinset 0 1)
      have hcZ : (castAddCompl 0 1 : Finset (Fin 1)) = Finset.univ := by
        rw [castAddCompl_def, hcK, Finset.sdiff_empty]
      have hswap : ∀ (K Z : Finset (Fin 1)) (hKZ : Disjoint K Z), K = ∅ → Z = Finset.univ →
          dualCumulant keSys 1 (Real.log 2) K Z hKZ =
            dualCumulant keSys 1 (Real.log 2) ∅ Finset.univ (Finset.disjoint_empty_left _) := by
        rintro _ _ _ rfl rfl; rfl
      rw [hswap _ _ _ hcK hcZ, dualCumulant_two_split keSys 1 (Real.log 2),
        sub_apply, hexp_F₁, dualSubsetGenerator_true_empty,
        keSys_dualTracerOp_zero, keSys_dualSubsetGenerator_false, smul_zero,
        NormedSpace.exp_zero, ContinuousLinearMap.comp_apply, one_apply_eq_self,
        one_apply_eq_self, sub_eq_add_neg, ← neg_one_smul ℝ F₁.1, ← add_smul]
      norm_num
    have hmrg : marginalizeEnvTailLp keMu 0 1 F₁.1 = (2 : ℝ) • kePsi.1 := by
      apply Lp.ext_iff.2
      have hcomp := (measurePreserving_keTailJoin01.quasiMeasurePreserving.ae_eq_comp hF₁_ae)
      have hae2 := Measure.ae_ae_of_ae_prod hcomp
      filter_upwards [coeFn_marginalizeEnvTailLp keMu (s := 0) (n := 1) F₁.1, hae2,
        Lp.coeFn_smul (2 : ℝ) kePsi.1, StateSector.coeFn_ofIntegrable kePsiFn integrable_kePsiFn
          (isEnvSymmetric_zero_sector _)] with y hy1 hy2 hsm hpsi
      have hpi1 : (Measure.pi fun _ : Fin 1 ↦ keMu).real Set.univ = 2 := by
        rw [Measure.real_def, Measure.pi_univ, Fin.prod_univ_one, keMu_univ]; norm_num
      have hy2' : (fun z : Fin 1 → KeOmega ↦
          F₁.1 (y.1, fun k : Fin 1 ↦ Fin.addCases (m := 0) (n := 1) y.2 z k))
          =ᵐ[Measure.pi fun _ : Fin 1 ↦ keMu] fun _ ↦ kePsiFn y := by
        refine hy2.mono fun z hz ↦ ?_
        have hadd : (y.1, fun k : Fin 1 ↦ Fin.addCases (m := 0) (n := 1) y.2 z k) =
            keTailJoin01 (y, z) :=
          Prod.ext rfl (funext fun k ↦ by rw [Fin.eq_zero k]; rfl)
        have hy0 : (y.1, (Fin.elim0 : Fin 0 → KeOmega)) = y :=
          Prod.ext rfl (funext fun k ↦ Fin.elim0 k)
        change F₁.1 (y.1, fun k : Fin 1 ↦ Fin.addCases (m := 0) (n := 1) y.2 z k) = _
        rw [hadd, ← hy0]; exact hz
      have hpsi' : (kePsi.1 : Config KeOmega 0 → ℝ) y = kePsiFn y := hpsi
      change (marginalizeEnvTailLp keMu 0 1 F₁.1 : Config KeOmega 0 → ℝ) y =
        ((2 : ℝ) • kePsi.1 : Lp ℝ 1 (configMeasure keMu 0)) y
      rw [hy1, integral_congr_ae hy2', integral_const, smul_eq_mul, hpi1, hsm, Pi.smul_apply,
        smul_eq_mul, hpsi']
    apply Subtype.ext
    rw [coe_evolvedReducedSectorStep_apply, hcum, map_smul, hmrg, Nat.factorial_one,
      Nat.cast_one, div_one, one_smul, smul_smul]
    norm_num
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    apply norm_le_zero_iff.1
    refine ((scatteringCumulantOp keSys 1 (Real.log 2) keFenv keFenv_sym keG keG_sym 0
      (m + 2)).le_opNorm kePsi).trans ?_
    have hbd := norm_scatteringCumulantOp_le keSys keFenv keFenv_sym keG keG_sym zero_le_one ht 0
      (m + 2)
    have h0 : ‖keFenv (0 + (m + 2))‖ = 0 := by
      have heq : ‖keFenv (0 + (m + 2))‖ = ‖keFenv (m + 2)‖ :=
        (by rintro _ _ rfl; rfl : ∀ {a b : ℕ}, a = b → ‖keFenv a‖ = ‖keFenv b‖)
          (Nat.zero_add (m + 2))
      rw [heq, keFenv_add_two_norm_zero]
    rw [h0, mul_zero, mul_zero, mul_zero] at hbd
    exact (mul_le_mul_of_nonneg_right hbd (norm_nonneg _)).trans_eq (zero_mul _)

private lemma keSys_tracerEvolutionOp_kePsi :
    tracerEvolutionOp keSys 1 (Real.log 2) keFenv keFenv_sym keG keG_sym kePsi = 0 := by
  have ht : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hF0 : (keFenv 0 : (Fin 0 → KeOmega) → ℝ) =ᵐ[Measure.pi fun _ : Fin 0 ↦ keMu] 1 :=
    Lp.coeFn_const (p := 1) (μ := Measure.pi fun _ : Fin 0 ↦ keMu) (1 : ℝ)
  have hg0 : ∀ x, keG 0 x = 1 := fun x ↦ by
    change (BoundedBorelMap.const (1 : ℝ) : BoundedBorelMap (Config KeOmega 0) ℝ) x = 1
    rw [BoundedBorelMap.const_apply]
  rw [tracerEvolutionOp_eq_one_add_mul keSys keFenv keFenv_sym keG keG_sym zero_le_one ht hF0 hg0
      keFenv_summable2,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    keSys_tracerFreeSectorExp_id, ContinuousLinearMap.id_apply,
    add_apply, one_apply_eq_self, keSys_tracerPerturbationOp_kePsi, add_neg_cancel]

private lemma integrable_keHalfDensityFn :
    Integrable (fun _ : Config KeOmega 0 ↦ (1 / 2 : ℝ)) (configMeasure keMu 0) :=
  Integrable.of_bound measurable_const.aestronglyMeasurable 1
    (Eventually.of_forall fun _ ↦ by norm_num)

private def keHalfDensity : StateSector KeOmega keMu 0 :=
  StateSector.ofIntegrable (fun _ : Config KeOmega 0 ↦ (1 / 2 : ℝ))
    integrable_keHalfDensityFn (isEnvSymmetric_zero_sector _)

private lemma norm_keHalfDensity_eq_one : ‖keHalfDensity‖ = 1 := by
  change ‖keHalfDensity.1‖ = 1
  rw [L1.norm_eq_integral_norm]
  have hae : (fun x : Config KeOmega 0 ↦ ‖(keHalfDensity.1 : Config KeOmega 0 → ℝ) x‖)
      =ᵐ[configMeasure keMu 0] fun _ ↦ (1 / 2 : ℝ) := by
    filter_upwards [StateSector.coeFn_ofIntegrable _ integrable_keHalfDensityFn
      (isEnvSymmetric_zero_sector _)] with x hx
    have hx' : (keHalfDensity.1 : Config KeOmega 0 → ℝ) x = (1 / 2 : ℝ) := hx
    rw [hx', Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hcfg0 : (configMeasure keMu 0).real Set.univ = 2 := by
    rw [configMeasure_def, Measure.real_def, ← Set.univ_prod_univ, Measure.prod_prod,
      keMu_univ, Measure.pi_univ]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]; norm_num
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, hcfg0]; norm_num

/-- **Erratum 4 (Convergence thresholds, `main.tex:721-722, 780-782, 811-817`)**:
1. The density-norm inequality `‖F_{1+0}^0‖_{L^1} < e^{-(3s+2)}` does not ensure `L^1_2`
   summability of the initial correlation series when environment marginals satisfy
   `‖F_{0+n}^0‖ = 1` (`∑ 2^(n+1) ‖g_n‖ ‖F_{0+n}^0‖ = ∞`).
2. The threshold `e^{-4} < 1/2` is strictly smaller than `1/2`, yet at `α = 1/2` with
   `‖F_{0+n}^0‖ = 2^{-n}` (`sup_n α^{-n} ‖F_{0+n}^0‖ = 1 < ∞`), the exact majorant series
   `∑ 2^{n+1} ‖F_{0+n}^0‖ = ∑ 2` diverges.
3. Moreover, on the concrete two-species system `keSys` with `g ≡ 1`, `F_env` satisfying
   `sup_n (e^{-5})^{-n} ‖F_{0+n}^0‖ < ∞` (`e^{-5} < e^{-4}`), and small positive initial
   densities (`‖F_{1+0}^0‖ < e^{-(3s+2)}`), at `t = log 2` the perturbation satisfies
   `‖K(log 2)‖ ≥ 1` (`K(log 2) ψ = -ψ` for `ψ ≠ 0`) and `T(log 2)` maps two distinct small
   nonnegative densities to the same state, so `T(log 2)` fails to be invertible. -/
theorem erratum_convergence_exponential_threshold (s : ℕ) :
    ∃ (μ : Measure (EntityState (Fin 2) ℝ)) (_ : SigmaFinite μ)
      (sys : TwoBodyOpenSystem (EntityState (Fin 2) ℝ) μ)
      (F_env : ∀ n : ℕ, Lp ℝ 1 (Measure.pi fun _ : Fin n ↦ μ))
      (hF_env : ∀ n (σ : Equiv.Perm (Fin n)),
        Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ)
          (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ EntityState (Fin 2) ℝ) σ.symm)
          (measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) σ.symm) (F_env n) = F_env n)
      (g : ∀ n : ℕ, BoundedBorelMap (Config (EntityState (Fin 2) ℝ) n) ℝ)
      (hg_sym : ∀ n, IsEnvSymmetric (g n))
      (F₁₀ F₁₀' ψ : StateSector (EntityState (Fin 2) ℝ) μ 0),
      (‖F₁₀‖ < Real.exp (-(3 * (s : ℝ) + 2)) ∧
        ¬ Summable fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) * (1 : ℝ)) ∧
      (Real.exp (-4) < (1 / 2 : ℝ) ∧
        (∀ n : ℕ, ((1 / 2 : ℝ)⁻¹) ^ n * (2 : ℝ)⁻¹ ^ n = 1) ∧
        ¬ Summable fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) * (2 : ℝ)⁻¹ ^ n) ∧
      (Real.exp (-5) < Real.exp (-4) ∧
        (∃ C : ℝ, ∀ n : ℕ, ((Real.exp (-5))⁻¹) ^ n * ‖F_env n‖ ≤ C) ∧
        (∀ n, ‖g n‖ ≤ 1) ∧
        (∀ᵐ x ∂(configMeasure μ 0), 0 ≤ F₁₀.1 x) ∧
        (∀ᵐ x ∂(configMeasure μ 0), 0 ≤ F₁₀'.1 x) ∧
        F₁₀ ≠ F₁₀' ∧
        ‖F₁₀‖ < Real.exp (-(3 * (s : ℝ) + 2)) ∧
        ‖F₁₀'‖ < Real.exp (-(3 * (s : ℝ) + 2)) ∧
        ψ ≠ 0 ∧
        1 ≤ ‖tracerPerturbationOp sys 1 (Real.log 2) F_env hF_env g hg_sym‖ ∧
        tracerEvolutionOp sys 1 (Real.log 2) F_env hF_env g hg_sym ψ = 0 ∧
        evolvedTracerState sys 1 (Real.log 2) F₁₀ F_env hF_env g hg_sym =
          evolvedTracerState sys 1 (Real.log 2) F₁₀' F_env hF_env g hg_sym) := by
  let c : ℝ := Real.exp (-(3 * (s : ℝ) + 3))
  let F₁₀ : StateSector KeOmega keMu 0 := c • keF10
  let F₁₀' : StateSector KeOmega keMu 0 := c • keHalfDensity
  have hc_pos : 0 < c := Real.exp_pos _
  have hF₁₀_norm : ‖F₁₀‖ < Real.exp (-(3 * (s : ℝ) + 2)) := by
    dsimp only [F₁₀]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, norm_keF10_eq_one, mul_one]
    exact Real.exp_lt_exp.2 (by linarith)
  have hF₁₀'_norm : ‖F₁₀'‖ < Real.exp (-(3 * (s : ℝ) + 2)) := by
    dsimp only [F₁₀']
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, norm_keHalfDensity_eq_one, mul_one]
    exact Real.exp_lt_exp.2 (by linarith)
  have hdiff : F₁₀ - F₁₀' = (c / 4 : ℝ) • kePsi := by
    apply Subtype.ext; apply Lp.ext_iff.2
    filter_upwards [Lp.coeFn_sub F₁₀.1 F₁₀'.1, Lp.coeFn_smul c keF10.1,
      Lp.coeFn_smul c keHalfDensity.1, Lp.coeFn_smul (c / 4 : ℝ) kePsi.1,
      StateSector.coeFn_ofIntegrable _ integrable_keF10Fn (isEnvSymmetric_zero_sector _),
      StateSector.coeFn_ofIntegrable _ integrable_keHalfDensityFn (isEnvSymmetric_zero_sector _),
      StateSector.coeFn_ofIntegrable kePsiFn integrable_kePsiFn (isEnvSymmetric_zero_sector _)]
      with x hsub hsm1 hsm2 hsm3 hF hH hP
    change (F₁₀.1 - F₁₀'.1 : Lp ℝ 1 (configMeasure keMu 0)) x = _
    rw [hsub, Pi.sub_apply]
    change (c • keF10.1 : Lp ℝ 1 _) x - (c • keHalfDensity.1 : Lp ℝ 1 _) x =
      ((c / 4 : ℝ) • kePsi.1 : Lp ℝ 1 _) x
    rw [hsm1, hsm2, hsm3, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hF' : (keF10.1 : Config KeOmega 0 → ℝ) x =
        if x.1.1 = 0 then (3 / 4 : ℝ) else 1 / 4 := hF
    have hH' : (keHalfDensity.1 : Config KeOmega 0 → ℝ) x = (1 / 2 : ℝ) := hH
    have hP' : (kePsi.1 : Config KeOmega 0 → ℝ) x = kePsiFn x := hP
    rw [hF', hH', hP']; dsimp [kePsiFn]; split_ifs <;> ring
  refine ⟨keMu, inferInstance, keSys, keFenv, keFenv_sym, keG, keG_sym, F₁₀, F₁₀', kePsi,
    ⟨hF₁₀_norm, ?_⟩, ⟨?_, fun n ↦ ?_, ?_⟩,
    ⟨Real.exp_lt_exp.2 (by norm_num), ⟨2 * Real.exp 5, fun n ↦ ?_⟩, keG_norm_le, ?_, ?_, ?_,
      hF₁₀_norm, hF₁₀'_norm, kePsi_ne_zero, ?_, keSys_tracerEvolutionOp_kePsi, ?_⟩⟩
  · intro hs
    have hle := hs.tendsto_atTop_zero
    have h1 : ∀ n : ℕ, (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) * 1 := fun n ↦ by
      rw [mul_one, pow_succ]; have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num); linarith
    have hcontra : (2 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hle h1
    linarith
  · have hexp4 : Real.exp (-4 : ℝ) = Real.exp (-1 : ℝ) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hexp4]
    calc Real.exp (-1 : ℝ) ^ 4 ≤ (1 / 2 : ℝ) ^ 4 :=
          pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_neg_one_lt_half.le 4
      _ < 1 / 2 := by norm_num
  · rw [← mul_pow]; norm_num
  · have heq : (fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) * (2 : ℝ)⁻¹ ^ n) = fun _ ↦ (2 : ℝ) := by
      ext n
      rw [pow_succ, mul_comm ((2 : ℝ) ^ n) 2, mul_assoc, ← mul_pow,
        mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]
    rw [heq]
    intro hs
    have h0 : (2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero
    norm_num at h0
  · rcases n with _ | _ | n
    · have h0 : ‖keFenv 0‖ = 1 := by
        change ‖Lp.const 1 (Measure.pi fun _ : Fin 0 ↦ keMu) (1 : ℝ)‖ = 1
        rw [Lp.norm_const' 1 _ (1 : ℝ) one_ne_zero ENNReal.one_ne_top]
        have hpi : (Measure.pi fun _ : Fin 0 ↦ keMu).real Set.univ = 1 := by
          rw [Measure.real_def, Measure.pi_univ]; simp
        rw [hpi]; norm_num
      rw [pow_zero, one_mul, h0]
      linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 5)]
    · have h1 : ‖keFenv 1‖ = 2 := by
        change ‖Lp.const 1 (Measure.pi fun _ : Fin 1 ↦ keMu) (1 : ℝ)‖ = 2
        rw [Lp.norm_const' 1 _ (1 : ℝ) one_ne_zero ENNReal.one_ne_top]
        have hpi : (Measure.pi fun _ : Fin 1 ↦ keMu).real Set.univ = 2 := by
          rw [Measure.real_def, Measure.pi_univ, Fin.prod_univ_one, keMu_univ]; norm_num
        rw [hpi]; norm_num
      rw [pow_one, h1, Real.exp_neg, inv_inv]; ring_nf; rfl
    · rw [keFenv_add_two_norm_zero, mul_zero]; positivity
  · filter_upwards [Lp.coeFn_smul c keF10.1,
      StateSector.coeFn_ofIntegrable _ integrable_keF10Fn (isEnvSymmetric_zero_sector _)]
      with x hsm hx
    change 0 ≤ (c • keF10.1 : Lp ℝ 1 _) x
    rw [hsm, Pi.smul_apply, smul_eq_mul]
    have hx' : (keF10.1 : Config KeOmega 0 → ℝ) x =
        if x.1.1 = 0 then (3 / 4 : ℝ) else 1 / 4 := hx
    rw [hx']; exact mul_nonneg hc_pos.le (by split_ifs <;> norm_num)
  · filter_upwards [Lp.coeFn_smul c keHalfDensity.1,
      StateSector.coeFn_ofIntegrable _ integrable_keHalfDensityFn (isEnvSymmetric_zero_sector _)]
      with x hsm hx
    change 0 ≤ (c • keHalfDensity.1 : Lp ℝ 1 _) x
    rw [hsm, Pi.smul_apply, smul_eq_mul]
    have hx' : (keHalfDensity.1 : Config KeOmega 0 → ℝ) x = (1 / 2 : ℝ) := hx
    rw [hx']; exact mul_nonneg hc_pos.le (by norm_num)
  · intro heq
    have h0 : (c / 4 : ℝ) • kePsi = 0 := by rw [← hdiff, heq, sub_self]
    exact kePsi_ne_zero ((smul_eq_zero.1 h0).resolve_left (by positivity))
  · have hpos : 0 < ‖kePsi‖ := norm_pos_iff.2 kePsi_ne_zero
    have hle := (tracerPerturbationOp keSys 1 (Real.log 2) keFenv keFenv_sym keG
      keG_sym).le_opNorm kePsi
    rw [keSys_tracerPerturbationOp_kePsi, norm_neg] at hle
    exact le_of_mul_le_mul_right (by simpa only [one_mul] using hle) hpos
  · have ht : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    rw [← tracerEvolutionOp_apply keSys keFenv keFenv_sym keG keG_sym zero_le_one ht
        keFenv_summable2 F₁₀,
      ← tracerEvolutionOp_apply keSys keFenv keFenv_sym keG keG_sym zero_le_one ht
        keFenv_summable2 F₁₀',
      ← sub_eq_zero, ← map_sub, hdiff, map_smul, keSys_tracerEvolutionOp_kePsi, smul_zero]

end ConvergenceCounterexample

end

end Papers.arxiv_2412_09137
