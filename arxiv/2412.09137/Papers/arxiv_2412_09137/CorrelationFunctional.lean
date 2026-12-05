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

public import Mathlib.Analysis.SpecificLimits.Normed
public import Papers.arxiv_2412_09137.DualCluster
public import Papers.arxiv_2412_09137.DualSemigroup
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Correlated Initial States, Evolved Reduced States, and Correlation Functionals

Formalizes ambient `Lp` environment tail marginalization (`marginalizeEnvTailLp`), correlated
initial states `F^{(c)}(0)`, cumulant-series evolved reduced states `F_{1+s}(t)`
and `F_{1+0}(t)`, open-system Neumann inversion of `T(t)`, ordered-dissection
operators `openDissectionOp` (`\widetilde{\mathfrak{V}}_{1+n}`), and reduced correlation
functionals `F_{1+s}(t | \psi)`
from Section 3 of V. I. Gerasimenko (`arXiv:2412.09137`, `main.tex` lines 545–558 and 663–723).
-/

public section

open Filter MeasureTheory NormedSpace Topology
open scoped ENNReal Finset NNReal Nat

namespace Papers.arxiv_2412_09137

noncomputable section

/-! ### Ambient `Lp` Environment Tail Marginalization -/

section AmbientMarginalization

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]

private def tailJoinEquiv (s n : ℕ) : Config Ω s × (Fin n → Ω) ≃ᵐ Config Ω (s + n) :=
  MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl Ω).prodCongr
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin s ⊕ Fin n ↦ Ω)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (s + n) ↦ Ω) finSumFinEquiv)))

private lemma tailJoinEquiv_apply (s n : ℕ) (y : Config Ω s) (z : Fin n → Ω) :
    tailJoinEquiv (Ω := Ω) s n (y, z) = (y.1, Fin.addCases y.2 z) := by
  ext1; · rfl
  · ext k; obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
    · change ((Equiv.piCongrLeft (fun _ : Fin (s + n) ↦ Ω) finSumFinEquiv) (Sum.elim y.2 z))
        (finSumFinEquiv (Sum.inl i)) = Fin.addCases y.2 z (finSumFinEquiv (Sum.inl i))
      rw [Equiv.piCongrLeft_apply_apply]; simp
    · change ((Equiv.piCongrLeft (fun _ : Fin (s + n) ↦ Ω) finSumFinEquiv) (Sum.elim y.2 z))
        (finSumFinEquiv (Sum.inr j)) = Fin.addCases y.2 z (finSumFinEquiv (Sum.inr j))
      rw [Equiv.piCongrLeft_apply_apply]; simp

private lemma measurePreserving_tailJoinEquiv (s n : ℕ) :
    MeasurePreserving (tailJoinEquiv (Ω := Ω) s n)
      ((configMeasure μ s).prod (Measure.pi fun _ : Fin n ↦ μ)) (configMeasure μ (s + n)) := by
  rw [configMeasure_def, configMeasure_def]
  exact ((MeasurePreserving.id μ).prod
    ((measurePreserving_piCongrLeft (fun _ : Fin (s + n) ↦ μ) finSumFinEquiv).comp
      (measurePreserving_sumPiEquivProdPi_symm _))).comp
    ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩

private lemma integrable_comp_tailJoinEquiv (s n : ℕ) (f : Lp ℝ 1 (configMeasure μ (s + n))) :
    Integrable (fun p : Config Ω s × (Fin n → Ω) ↦ f (tailJoinEquiv s n p))
      ((configMeasure μ s).prod (Measure.pi fun _ : Fin n ↦ μ)) :=
  ((measurePreserving_tailJoinEquiv μ s n).integrable_comp_emb
    (tailJoinEquiv (Ω := Ω) s n).measurableEmbedding).2 (L1.integrable_coeFn f)

private def rawTailMargFun (s n : ℕ) (f : Lp ℝ 1 (configMeasure μ (s + n))) :
    Lp ℝ 1 (configMeasure μ s) :=
  (integrable_comp_tailJoinEquiv μ s n f).integral_prod_left.toL1
    (fun y ↦ ∫ z : Fin n → Ω, f (tailJoinEquiv s n (y, z)) ∂(Measure.pi fun _ : Fin n ↦ μ))

private lemma coeFn_rawTailMargFun (s n : ℕ) (f : Lp ℝ 1 (configMeasure μ (s + n))) :
    (rawTailMargFun μ s n f : Config Ω s → ℝ) =ᵐ[configMeasure μ s]
      fun y ↦ ∫ z : Fin n → Ω, f (tailJoinEquiv s n (y, z)) ∂(Measure.pi fun _ : Fin n ↦ μ) :=
  (integrable_comp_tailJoinEquiv μ s n f).integral_prod_left.coeFn_toL1

private lemma norm_rawTailMargFun_le (s n : ℕ) (f : Lp ℝ 1 (configMeasure μ (s + n))) :
    ‖rawTailMargFun μ s n f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul, L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
  have hf := integrable_comp_tailJoinEquiv μ s n f
  rw [integral_congr_ae ((coeFn_rawTailMargFun μ s n f).mono fun _ hy ↦ congrArg norm hy)]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
    hf.norm.integral_prod_left (Eventually.of_forall fun _ ↦
      norm_integral_le_integral_norm _)).trans_eq ?_
  rw [← integral_prod _ hf.norm]
  exact (measurePreserving_tailJoinEquiv μ s n).integral_comp
    (tailJoinEquiv (Ω := Ω) s n).measurableEmbedding (fun x ↦ ‖f x‖)

/-- Contractive `Lp ℝ 1` operator integrating out the trailing `n` environment coordinates. -/
def marginalizeEnvTailLp (s n : ℕ) :
    Lp ℝ 1 (configMeasure μ (s + n)) →L[ℝ] Lp ℝ 1 (configMeasure μ s) :=
  LinearMap.mkContinuous
    { toFun := rawTailMargFun μ s n
      map_add' := fun F G ↦ Lp.ext_iff.2 <| by
        have hp := (measurePreserving_tailJoinEquiv μ s n).quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_add F G)
        filter_upwards [coeFn_rawTailMargFun μ s n (F + G), coeFn_rawTailMargFun μ s n F,
          coeFn_rawTailMargFun μ s n G,
          Lp.coeFn_add (rawTailMargFun μ s n F) (rawTailMargFun μ s n G),
          Measure.ae_ae_of_ae_prod hp, (integrable_comp_tailJoinEquiv μ s n F).prod_right_ae,
          (integrable_comp_tailJoinEquiv μ s n G).prod_right_ae] with
          y hyFG hyF hyG hyadd hyprod hIF hIG
        rw [hyFG, hyadd, Pi.add_apply, hyF, hyG, ← integral_add hIF hIG]
        exact integral_congr_ae hyprod
      map_smul' := fun c F ↦ Lp.ext_iff.2 <| by
        have hp := (measurePreserving_tailJoinEquiv μ s n).quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_smul c F)
        filter_upwards [coeFn_rawTailMargFun μ s n (c • F), coeFn_rawTailMargFun μ s n F,
          Lp.coeFn_smul c (rawTailMargFun μ s n F), Measure.ae_ae_of_ae_prod hp] with
          y hycF hyF hysmul hyprod
        rw [RingHom.id_apply, hycF, hysmul, Pi.smul_apply, smul_eq_mul, hyF, ← integral_const_mul]
        exact integral_congr_ae hyprod }
    1 (norm_rawTailMargFun_le μ s n)

/-- Almost-everywhere evaluation of `marginalizeEnvTailLp`. -/
theorem coeFn_marginalizeEnvTailLp {s n : ℕ} (f : Lp ℝ 1 (configMeasure μ (s + n))) :
    (marginalizeEnvTailLp μ s n f : Config Ω s → ℝ) =ᵐ[configMeasure μ s]
      fun y : Config Ω s ↦
        ∫ z : Fin n → Ω, f (y.1, Fin.addCases y.2 z) ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  have hcoe : marginalizeEnvTailLp μ s n f = rawTailMargFun μ s n f := by
    unfold marginalizeEnvTailLp; rfl
  rw [hcoe]; filter_upwards [coeFn_rawTailMargFun μ s n f] with y hy
  simpa [tailJoinEquiv_apply] using hy

/-- Pointwise norm contraction `‖marginalizeEnvTailLp μ s n f‖ ≤ ‖f‖`. -/
theorem norm_marginalizeEnvTailLp_apply_le {s n : ℕ} (f : Lp ℝ 1 (configMeasure μ (s + n))) :
    ‖marginalizeEnvTailLp μ s n f‖ ≤ ‖f‖ := by
  change ‖rawTailMargFun μ s n f‖ ≤ ‖f‖
  simpa only [one_mul] using norm_rawTailMargFun_le μ s n f

/-- Operator norm bound `‖marginalizeEnvTailLp μ s n‖ ≤ 1`. -/
theorem norm_marginalizeEnvTailLp_le (s n : ℕ) : ‖marginalizeEnvTailLp μ s n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦
    (norm_marginalizeEnvTailLp_apply_le μ f).trans_eq (one_mul _).symm

/-- Compatibility of `marginalizeEnvTailLp` with `marginalizeEnvTail` on `StateSector`. -/
theorem coe_marginalizeEnvTailLp {s n : ℕ} (f : StateSector Ω μ (s + n)) :
    marginalizeEnvTailLp μ s n f.1 = (marginalizeEnvTail μ s n f).1 :=
  Lp.ext_iff.2 ((coeFn_marginalizeEnvTailLp μ f.1).trans (coeFn_marginalizeEnvTail μ f).symm)

/-- Marginalizing zero trailing coordinates is the identity on `Lp ℝ 1 (configMeasure μ s)`. -/
@[simp] theorem marginalizeEnvTailLp_zero (s : ℕ) (f : Lp ℝ 1 (configMeasure μ s)) :
    marginalizeEnvTailLp μ s 0 f = f := by
  apply Lp.ext_iff.2
  filter_upwards [coeFn_marginalizeEnvTailLp μ (s := s) (n := 0) f] with y hy
  have hpi : (Measure.pi fun _ : Fin 0 ↦ μ) Set.univ = 1 := by rw [Measure.pi_univ]; simp
  have hadd : ∀ z : Fin 0 → Ω, (y.1, fun i : Fin (s + 0) ↦ Fin.addCases y.2 z i) = y := fun z ↦
    Prod.ext rfl (funext fun j ↦ by simp [Fin.addCases]; rfl)
  rw [hy]; simp_rw [hadd]
  rw [integral_const, smul_eq_mul, Measure.real_def, hpi, ENNReal.toReal_one, one_mul]

private def extendPermTail {s n : ℕ} (σ : Equiv.Perm (Fin s)) : Equiv.Perm (Fin (s + n)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr σ (Equiv.refl (Fin n))).trans finSumFinEquiv)

private lemma tailJoinEquiv_permuteEnv {s n : ℕ} (σ : Equiv.Perm (Fin s))
    (y : Config Ω s) (z : Fin n → Ω) :
    tailJoinEquiv (Ω := Ω) s n (permuteEnv σ y, z) =
      permuteEnv (extendPermTail σ) (tailJoinEquiv (Ω := Ω) s n (y, z)) := by
  rw [tailJoinEquiv_apply, tailJoinEquiv_apply, permuteEnv_apply, permuteEnv_apply]
  refine Prod.ext rfl (funext fun k ↦ ?_)
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;> simp [extendPermTail]

private lemma compMeasurePreserving_marginalizeEnvTailLp {s n : ℕ} (σ : Equiv.Perm (Fin s))
    (f : Lp ℝ 1 (configMeasure μ (s + n))) :
    Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (permuteEnv σ) (measurePreserving_permuteEnv μ σ)
        (marginalizeEnvTailLp μ s n f) =
      marginalizeEnvTailLp μ s n (Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ)
        (permuteEnv (extendPermTail σ)) (measurePreserving_permuteEnv μ (extendPermTail σ)) f) := by
  apply Lp.ext_iff.2
  let f' := Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (permuteEnv (extendPermTail σ))
    (measurePreserving_permuteEnv μ (extendPermTail σ)) f
  have hperm := (measurePreserving_permuteEnv μ σ).quasiMeasurePreserving.ae_eq_comp
    (coeFn_marginalizeEnvTailLp μ f)
  have hcompR := (measurePreserving_tailJoinEquiv μ s n).quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_compMeasurePreserving f (measurePreserving_permuteEnv μ (extendPermTail σ)))
  filter_upwards [Lp.coeFn_compMeasurePreserving (marginalizeEnvTailLp μ s n f)
      (measurePreserving_permuteEnv μ σ), hperm, coeFn_marginalizeEnvTailLp μ f',
    Measure.ae_ae_of_ae_prod hcompR] with y hyL hyP hyR hyprod
  change (Lp.compMeasurePreserving (permuteEnv σ) (measurePreserving_permuteEnv μ σ)
    (marginalizeEnvTailLp μ s n f) : Config Ω s → ℝ) y = (marginalizeEnvTailLp μ s n f') y
  rw [hyL, hyP, hyR]; simp_rw [← tailJoinEquiv_apply]
  exact integral_congr_ae (hyprod.mono fun z hz ↦ by
    dsimp only [Function.comp_def] at hz ⊢; rw [tailJoinEquiv_permuteEnv]; exact hz.symm)

/-- Cardinality of `Finset.image (Fin.castAdd n) Finset.univ : Finset (Fin (s + n))`. -/
@[simp] theorem card_image_castAdd (s n : ℕ) :
    #(Finset.image (Fin.castAdd n) (Finset.univ : Finset (Fin s))) = s := by
  rw [Finset.card_image_of_injective _ (Fin.castAdd_injective s n), Finset.card_univ,
    Fintype.card_fin]

/-- Subset `K_s = {0, ..., s - 1}` of `Fin (s + n)` embedded via `Fin.castAdd n`. -/
abbrev castAddFinset (s n : ℕ) : Finset (Fin (s + n)) := Finset.image (Fin.castAdd n) Finset.univ

/-- Complementary subset `Z_{s, n} = {s, ..., s + n - 1}` of `Fin (s + n)`. -/
abbrev castAddCompl (s n : ℕ) : Finset (Fin (s + n)) := Finset.univ \ castAddFinset s n

theorem castAddFinset_def (s n : ℕ) :
    castAddFinset s n = Finset.image (Fin.castAdd n) Finset.univ := rfl

theorem castAddCompl_def (s n : ℕ) :
    castAddCompl s n = Finset.univ \ castAddFinset s n := rfl

theorem mem_castAddFinset (s n : ℕ) (k : Fin (s + n)) :
    k ∈ castAddFinset s n ↔ ∃ i : Fin s, Fin.castAdd n i = k := by
  simp [castAddFinset]

theorem mem_castAddCompl (s n : ℕ) (k : Fin (s + n)) :
    k ∈ castAddCompl s n ↔ k ∉ castAddFinset s n := by
  simp [castAddCompl]

theorem card_castAddFinset (s n : ℕ) : #(castAddFinset s n) = s := card_image_castAdd s n

@[simp] theorem card_castAddCompl (s n : ℕ) : #(castAddCompl s n) = n := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    card_image_castAdd, Nat.add_sub_cancel_left]

private lemma liftEnvSubsetCLM_castAdd_apply {s n : ℕ} (b : BoundedBorelMap (Config Ω s) ℝ)
    (hK : #(Finset.image (Fin.castAdd n) (Finset.univ : Finset (Fin s))) = s)
    (x : Config Ω (s + n)) :
    liftEnvSubsetCLM (Finset.image (Fin.castAdd n) Finset.univ) (hK.symm ▸ b) x =
      b (x.1, fun i : Fin s ↦ x.2 (Fin.castAdd n i)) := by
  let K : Finset (Fin (s + n)) := Finset.image (Fin.castAdd n) Finset.univ
  have hemb : ⇑(K.orderEmbOfFin hK) = Fin.castAdd n := (Finset.orderEmbOfFin_unique hK
    (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) fun _ _ h ↦ h).symm
  have heq : ∀ {m : ℕ} (hm : #K = m) (g : BoundedBorelMap (Config Ω m) ℝ),
      liftEnvSubsetCLM K (hm.symm ▸ g) x = g (x.1, fun i ↦ x.2 (K.orderEmbOfFin hm i)) := by
    intro _ hm g; cases hm; simp [liftEnvSubsetCLM_apply, restrictEnv_apply]
  rw [heq hK b, hemb]

/-- Fubini pairing on `Lp ℝ 1` between a lifted observable on `K_s` and `marginalizeEnvTailLp`. -/
theorem integral_liftEnvSubsetCLM_castAdd_mul {s n : ℕ}
    (b : BoundedBorelMap (Config Ω s) ℝ) (f : Lp ℝ 1 (configMeasure μ (s + n)))
    (hK : #(Finset.image (Fin.castAdd n) (Finset.univ : Finset (Fin s))) = s :=
      card_image_castAdd s n) :
    (∫ x : Config Ω (s + n), liftEnvSubsetCLM (Finset.image (Fin.castAdd n) Finset.univ)
        (hK.symm ▸ b) x * f x ∂(configMeasure μ (s + n))) =
      ∫ y : Config Ω s, b y * (marginalizeEnvTailLp μ s n f) y ∂(configMeasure μ s) := by
  have hm : Measurable (fun x : Config Ω (s + n) ↦
      (x.1, fun i : Fin s ↦ x.2 (Fin.castAdd n i))) := measurable_fst.prodMk
    (Measurable.of_eval fun i ↦ (measurable_pi_apply (Fin.castAdd n i)).comp measurable_snd)
  have hInt_sn : Integrable (fun x : Config Ω (s + n) ↦
      b (x.1, fun i ↦ x.2 (Fin.castAdd n i)) * f x) (configMeasure μ (s + n)) := by
    refine ((L1.integrable_coeFn f).norm.const_mul ‖b‖).mono'
      ((b.measurable.comp hm).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
    filter_upwards with x; rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (BoundedBorelMap.norm_coe_le_norm b _) (norm_nonneg _)
  have hjoin : ∀ p : Config Ω s × (Fin n → Ω), ((tailJoinEquiv (Ω := Ω) s n p).1,
      fun i : Fin s ↦ (tailJoinEquiv (Ω := Ω) s n p).2 (Fin.castAdd n i)) = p.1 := by
    rintro ⟨y, z⟩; rw [tailJoinEquiv_apply]; ext <;> simp
  have hInt_prod : Integrable (fun p : Config Ω s × (Fin n → Ω) ↦
      b p.1 * f (tailJoinEquiv s n p)) ((configMeasure μ s).prod (Measure.pi fun _ : Fin n ↦ μ)) :=
    by simpa only [Function.comp_def, hjoin] using
      ((measurePreserving_tailJoinEquiv μ s n).integrable_comp_emb
        (tailJoinEquiv (Ω := Ω) s n).measurableEmbedding).2 hInt_sn
  have hpull := (measurePreserving_tailJoinEquiv μ s n).integral_comp
    (tailJoinEquiv (Ω := Ω) s n).measurableEmbedding
    (fun x : Config Ω (s + n) ↦ b (x.1, fun i ↦ x.2 (Fin.castAdd n i)) * f x)
  simp_rw [liftEnvSubsetCLM_castAdd_apply b hK]
  rw [← hpull]; simp_rw [hjoin]; rw [integral_prod _ hInt_prod]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_marginalizeEnvTailLp μ f] with y hy
  rw [integral_const_mul, hy]; simp_rw [tailJoinEquiv_apply]

end AmbientMarginalization

/-! ### Correlated Initial States `F^{(c)}(0)` -/

section CorrelatedInitialState

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]

private def configZeroEquiv : Config Ω 0 ≃ᵐ Ω where
  toFun x := x.1
  invFun u := (u, Fin.elim0)
  left_inv _ := Prod.ext rfl (funext fun i ↦ Fin.elim0 i)
  right_inv _ := rfl
  measurable_toFun := measurable_fst
  measurable_invFun := measurable_id.prodMk (Measurable.of_eval fun i ↦ Fin.elim0 i)

private lemma measurePreserving_configZeroEquiv :
    MeasurePreserving (configZeroEquiv (Ω := Ω)) (configMeasure μ 0) μ := by
  refine ⟨configZeroEquiv.measurable, ?_⟩
  change Measure.map Prod.fst (configMeasure μ 0) = μ
  rw [configMeasure_def, Measure.map_fst_prod, Measure.pi_univ]; simp

private def tracerDensityIso : Lp ℝ 1 (configMeasure μ 0) →ₗᵢ[ℝ] Lp ℝ 1 μ :=
  Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (configZeroEquiv (Ω := Ω)).symm
    ((measurePreserving_configZeroEquiv μ).symm configZeroEquiv)

/-- Isometric identification of `F₁₀ : StateSector Ω μ 0` with `Lp ℝ 1 μ`. -/
def tracerDensity (F₁₀ : StateSector Ω μ 0) : Lp ℝ 1 μ := tracerDensityIso μ F₁₀.1

@[simp] theorem norm_tracerDensity (F₁₀ : StateSector Ω μ 0) : ‖tracerDensity μ F₁₀‖ = ‖F₁₀‖ :=
  (tracerDensityIso μ).norm_map F₁₀.1

@[simp] theorem tracerDensity_add (F₁₀ G₁₀ : StateSector Ω μ 0) :
    tracerDensity μ (F₁₀ + G₁₀) = tracerDensity μ F₁₀ + tracerDensity μ G₁₀ :=
  map_add (tracerDensityIso μ) F₁₀.1 G₁₀.1

@[simp] theorem tracerDensity_smul (c : ℝ) (F₁₀ : StateSector Ω μ 0) :
    tracerDensity μ (c • F₁₀) = c • tracerDensity μ F₁₀ :=
  map_smul (tracerDensityIso μ) c F₁₀.1

private lemma coeFn_tracerDensity_fst_ae (F₁₀ : StateSector Ω μ 0) :
    (fun x : Config Ω 0 ↦ tracerDensity μ F₁₀ x.1) =ᵐ[configMeasure μ 0] F₁₀.1 := by
  have h1 := (measurePreserving_configZeroEquiv μ).quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_compMeasurePreserving F₁₀.1
      ((measurePreserving_configZeroEquiv μ).symm configZeroEquiv))
  have hcoe : tracerDensity μ F₁₀ = Lp.compMeasurePreserving (configZeroEquiv (Ω := Ω)).symm
      ((measurePreserving_configZeroEquiv μ).symm configZeroEquiv) F₁₀.1 := by
    unfold tracerDensity tracerDensityIso; rfl
  rw [← hcoe] at h1
  refine h1.mono fun x hx ↦ ?_
  change tracerDensity μ F₁₀ (configZeroEquiv x) =
    F₁₀.1 (configZeroEquiv.symm (configZeroEquiv x)) at hx
  rwa [configZeroEquiv.symm_apply_apply x] at hx

private lemma integrable_correlated_prod (F₁₀ : StateSector Ω μ 0) {n : ℕ}
    (F_env_n : Lp ℝ 1 (Measure.pi fun _ : Fin n ↦ μ)) (g_n : BoundedBorelMap (Config Ω n) ℝ) :
    Integrable (fun x : Config Ω n ↦ g_n x * (tracerDensity μ F₁₀ x.1 * F_env_n x.2))
      (configMeasure μ n) := by
  have hprod : Integrable (fun x : Config Ω n ↦ tracerDensity μ F₁₀ x.1 * F_env_n x.2)
      (configMeasure μ n) := by
    rw [configMeasure_def]
    exact (L1.integrable_coeFn (tracerDensity μ F₁₀)).mul_prod (L1.integrable_coeFn F_env_n)
  refine (hprod.norm.const_mul ‖g_n‖).mono'
    (g_n.measurable.aestronglyMeasurable.mul hprod.aestronglyMeasurable) ?_
  filter_upwards with x; rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (BoundedBorelMap.norm_coe_le_norm g_n x) (norm_nonneg _)

section CorrelatedFamily

variable (F_env : ∀ n : ℕ, Lp ℝ 1 (Measure.pi fun _ : Fin n ↦ μ))
  (hF_env : ∀ n (σ : Equiv.Perm (Fin n)),
    Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Ω) σ.symm)
      (measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) σ.symm) (F_env n) = F_env n)
  (g : ∀ n : ℕ, BoundedBorelMap (Config Ω n) ℝ) (hg_sym : ∀ n, IsEnvSymmetric (g n))

include hF_env hg_sym in
private lemma mem_stateSector_correlated (F₁₀ : StateSector Ω μ 0) (n : ℕ) :
    (integrable_correlated_prod μ F₁₀ (F_env n) (g n)).toL1 _ ∈ stateSectorSubmodule Ω μ n := by
  rw [mem_stateSectorSubmodule]; intro σ; apply Lp.ext_iff.2
  have hInt := integrable_correlated_prod μ F₁₀ (F_env n) (g n)
  have hpi_ae : (fun y : Fin n → Ω ↦ F_env n (fun i ↦ y (σ i)))
      =ᵐ[Measure.pi fun _ : Fin n ↦ μ] F_env n := by
    have hcoe := Lp.coeFn_compMeasurePreserving (F_env n)
      (measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) σ.symm)
    have hσ : Lp.compMeasurePreserving _ (measurePreserving_piCongrLeft _ σ.symm) (F_env n) =
        F_env n := hF_env n σ
    rw [hσ] at hcoe
    refine hcoe.symm.mono fun y hy ↦ ?_
    have heq : (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Ω) σ.symm) y = fun i ↦ y (σ i) :=
      funext fun i ↦ by
        rw [MeasurableEquiv.coe_piCongrLeft]
        simpa using Equiv.piCongrLeft_apply_apply (fun _ : Fin n ↦ Ω) σ.symm y (σ i)
    dsimp only [Function.comp_def] at hy; rwa [heq] at hy
  have hsnd_ae : (fun x : Config Ω n ↦ F_env n (fun i ↦ x.2 (σ i))) =ᵐ[configMeasure μ n]
      fun x ↦ F_env n x.2 := by
    rw [configMeasure_def]; exact Measure.quasiMeasurePreserving_snd.ae_eq_comp hpi_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving (hInt.toL1 _) (measurePreserving_permuteEnv μ σ),
    (measurePreserving_permuteEnv μ σ).quasiMeasurePreserving.ae_eq_comp hInt.coeFn_toL1,
    hsnd_ae, hInt.coeFn_toL1] with x hx1 hx2 hxsnd hx3
  change (Lp.compMeasurePreserving (permuteEnv σ) (measurePreserving_permuteEnv μ σ)
    (hInt.toL1 _) : Config Ω n → ℝ) x = (hInt.toL1 _) x
  rw [hx1]; dsimp only [Function.comp_def] at hx2 ⊢
  rw [hx2, hx3, (isEnvSymmetric_iff _).1 (hg_sym n) σ x, permuteEnv_apply]
  dsimp only at hxsnd ⊢; rw [hxsnd]

/-- Sector `n` of the correlated initial state `F^{(c)}(0)` (`\label{ch}`, `main.tex:548-553`). -/
def correlatedSectorState (F₁₀ : StateSector Ω μ 0) (n : ℕ) : StateSector Ω μ n :=
  ⟨(integrable_correlated_prod μ F₁₀ (F_env n) (g n)).toL1 _,
    mem_stateSector_correlated μ F_env hF_env g hg_sym F₁₀ n⟩

/-- Almost-everywhere evaluation of `correlatedSectorState`. -/
theorem coeFn_correlatedSectorState (F₁₀ : StateSector Ω μ 0) (n : ℕ) :
    (correlatedSectorState μ F_env hF_env g hg_sym F₁₀ n).1 =ᵐ[configMeasure μ n]
      fun x : Config Ω n ↦ g n x * (tracerDensity μ F₁₀ x.1 * F_env n x.2) :=
  (integrable_correlated_prod μ F₁₀ (F_env n) (g n)).coeFn_toL1

/-- Sector `L^1` norm estimate `‖F^{(c)}_{1+n}(0)‖ ≤ ‖g_{1+n}‖ * ‖F_{0+n}^0‖ * ‖F_{1+0}^0‖`. -/
theorem norm_correlatedSectorState_le (F₁₀ : StateSector Ω μ 0) (n : ℕ) :
    ‖correlatedSectorState μ F_env hF_env g hg_sym F₁₀ n‖ ≤ ‖g n‖ * ‖F_env n‖ * ‖F₁₀‖ := by
  change ‖(correlatedSectorState μ F_env hF_env g hg_sym F₁₀ n).1‖ ≤ _
  rw [L1.norm_eq_integral_norm, integral_congr_ae
    ((coeFn_correlatedSectorState μ F_env hF_env g hg_sym F₁₀ n).mono fun _ hx ↦ congrArg norm hx)]
  have hint : Integrable (fun x : Config Ω n ↦
      ‖g n‖ * (‖tracerDensity μ F₁₀ x.1‖ * ‖F_env n x.2‖)) (configMeasure μ n) := by
    rw [configMeasure_def]
    exact ((L1.integrable_coeFn (tracerDensity μ F₁₀)).norm.mul_prod
      (L1.integrable_coeFn (F_env n)).norm).const_mul ‖g n‖
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hint
    (Eventually.of_forall fun x ↦ ?_)).trans_eq ?_
  · dsimp only; rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (BoundedBorelMap.norm_coe_le_norm (g n) x)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · rw [integral_const_mul, configMeasure_def, integral_prod_mul (fun u ↦ ‖tracerDensity μ F₁₀ u‖)
      (fun y ↦ ‖F_env n y‖), ← L1.norm_eq_integral_norm (tracerDensity μ F₁₀),
      ← L1.norm_eq_integral_norm (F_env n), norm_tracerDensity]; ring

/-- At `n = 0`, `correlatedSectorState` equals `F₁₀` when `F_{0+0}^0 = 1` a.e. and `g_{1+0} = 1`. -/
theorem correlatedSectorState_zero (F₁₀ : StateSector Ω μ 0)
    (hF_env0 : (F_env 0 : (Fin 0 → Ω) → ℝ) =ᵐ[Measure.pi fun _ : Fin 0 ↦ μ] 1)
    (hg0 : ∀ x, g 0 x = 1) :
    correlatedSectorState μ F_env hF_env g hg_sym F₁₀ 0 = F₁₀ := by
  apply Subtype.ext; apply Lp.ext_iff.2
  have hsnd : (fun x : Config Ω 0 ↦ F_env 0 x.2) =ᵐ[configMeasure μ 0] 1 := by
    rw [configMeasure_def]; exact Measure.quasiMeasurePreserving_snd.ae_eq_comp hF_env0
  filter_upwards [coeFn_correlatedSectorState μ F_env hF_env g hg_sym F₁₀ 0,
    coeFn_tracerDensity_fst_ae μ F₁₀, hsnd] with x hx hfst h0
  rw [hx, hg0 x, one_mul, hfst, show F_env 0 x.2 = 1 from h0, mul_one]

/-- Additivity of `correlatedSectorState` in the tracer density `F₁₀`. -/
theorem correlatedSectorState_add_tracer (F₁₀ G₁₀ : StateSector Ω μ 0) (n : ℕ) :
    correlatedSectorState μ F_env hF_env g hg_sym (F₁₀ + G₁₀) n =
      correlatedSectorState μ F_env hF_env g hg_sym F₁₀ n +
        correlatedSectorState μ F_env hF_env g hg_sym G₁₀ n := by
  apply Subtype.ext; apply Lp.ext_iff.2
  have htr : (fun x : Config Ω n ↦ tracerDensity μ (F₁₀ + G₁₀) x.1) =ᵐ[configMeasure μ n]
      fun x ↦ tracerDensity μ F₁₀ x.1 + tracerDensity μ G₁₀ x.1 := by
    rw [configMeasure_def, tracerDensity_add]
    exact Measure.quasiMeasurePreserving_fst.ae_eq_comp
      (Lp.coeFn_add (tracerDensity μ F₁₀) (tracerDensity μ G₁₀))
  filter_upwards [coeFn_correlatedSectorState μ F_env hF_env g hg_sym (F₁₀ + G₁₀) n,
    coeFn_correlatedSectorState μ F_env hF_env g hg_sym F₁₀ n,
    coeFn_correlatedSectorState μ F_env hF_env g hg_sym G₁₀ n,
    Lp.coeFn_add (correlatedSectorState μ F_env hF_env g hg_sym F₁₀ n).1
      (correlatedSectorState μ F_env hF_env g hg_sym G₁₀ n).1, htr] with
    x hx hfx hgx hadd hxtr
  rw [Submodule.coe_add, hadd, Pi.add_apply, hx, hfx, hgx, hxtr]; ring

/-- Scalar linearity of `correlatedSectorState` in the tracer density `F₁₀`. -/
theorem correlatedSectorState_smul_tracer (c : ℝ) (F₁₀ : StateSector Ω μ 0) (n : ℕ) :
    correlatedSectorState μ F_env hF_env g hg_sym (c • F₁₀) n =
      c • correlatedSectorState μ F_env hF_env g hg_sym F₁₀ n := by
  apply Subtype.ext; apply Lp.ext_iff.2
  have htr : (fun x : Config Ω n ↦ tracerDensity μ (c • F₁₀) x.1) =ᵐ[configMeasure μ n]
      fun x ↦ c * tracerDensity μ F₁₀ x.1 := by
    rw [configMeasure_def, tracerDensity_smul]
    exact Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_smul c (tracerDensity μ F₁₀))
  filter_upwards [coeFn_correlatedSectorState μ F_env hF_env g hg_sym (c • F₁₀) n,
    coeFn_correlatedSectorState μ F_env hF_env g hg_sym F₁₀ n,
    Lp.coeFn_smul c (correlatedSectorState μ F_env hF_env g hg_sym F₁₀ n).1, htr] with
    x hx hfx hsmul hxtr
  rw [Submodule.coe_smul, hsmul, Pi.smul_apply, smul_eq_mul, hx, hfx, hxtr]; ring

/-- Continuous linear map sending `F₁₀ : StateSector Ω μ 0` to `correlatedSectorState ... n`. -/
def correlatedSectorStateCLM (n : ℕ) : StateSector Ω μ 0 →L[ℝ] StateSector Ω μ n :=
  LinearMap.mkContinuous
    { toFun := fun F₁₀ ↦ correlatedSectorState μ F_env hF_env g hg_sym F₁₀ n
      map_add' := fun F₁₀ G₁₀ ↦ correlatedSectorState_add_tracer μ F_env hF_env g hg_sym F₁₀ G₁₀ n
      map_smul' := fun c F₁₀ ↦ correlatedSectorState_smul_tracer μ F_env hF_env g hg_sym c F₁₀ n }
    (‖g n‖ * ‖F_env n‖) (norm_correlatedSectorState_le μ F_env hF_env g hg_sym · n)

@[simp] theorem correlatedSectorStateCLM_apply (n : ℕ) (F₁₀ : StateSector Ω μ 0) :
    correlatedSectorStateCLM μ F_env hF_env g hg_sym n F₁₀ =
      correlatedSectorState μ F_env hF_env g hg_sym F₁₀ n := by
  unfold correlatedSectorStateCLM; rfl

/-- Operator norm bound `‖correlatedSectorStateCLM ... n‖ ≤ ‖g n‖ * ‖F_env n‖`. -/
theorem norm_correlatedSectorStateCLM_le (n : ℕ) :
    ‖correlatedSectorStateCLM μ F_env hF_env g hg_sym n‖ ≤ ‖g n‖ * ‖F_env n‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) _

/-- Correlated initial state sequence `F^{(c)}(0) ∈ StateSeq Ω μ α hα`. -/
def correlatedInitialState {α : ℝ} {hα : 1 < α} (F₁₀ : StateSector Ω μ 0)
    (h_sum : Summable fun n : ℕ ↦ α ^ n * (‖g n‖ * ‖F_env n‖)) : StateSeq Ω μ α hα where
  term := correlatedSectorState μ F_env hF_env g hg_sym F₁₀
  summable := Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (pow_nonneg (zero_lt_one.trans hα).le n) (norm_nonneg _))
    (fun n ↦ (mul_le_mul_of_nonneg_left
      (norm_correlatedSectorState_le μ F_env hF_env g hg_sym F₁₀ n)
      (pow_nonneg (zero_lt_one.trans hα).le n)).trans_eq (by ring)) (h_sum.mul_right ‖F₁₀‖)

@[simp] theorem correlatedInitialState_term {α : ℝ} {hα : 1 < α} (F₁₀ : StateSector Ω μ 0)
    (h_sum : Summable fun n : ℕ ↦ α ^ n * (‖g n‖ * ‖F_env n‖)) (n : ℕ) :
    (correlatedInitialState (hα := hα) μ F_env hF_env g hg_sym F₁₀ h_sum).term n =
      correlatedSectorState μ F_env hF_env g hg_sym F₁₀ n := by
  unfold correlatedInitialState; rfl

end CorrelatedFamily

omit [SigmaFinite μ] in
/-- Weighted summability of `α ^ n * (‖g n‖ * ‖F_env n‖)` under uniform boundedness of `g`. -/
theorem summable_correlated_of_bdd {α : ℝ} (hα : 0 ≤ α)
    (F_env : ∀ n : ℕ, Lp ℝ 1 (Measure.pi fun _ : Fin n ↦ μ))
    (g : ∀ n : ℕ, BoundedBorelMap (Config Ω n) ℝ) (hg_bdd : ∃ G : ℝ, ∀ n, ‖g n‖ ≤ G)
    (hF_sum : Summable fun n : ℕ ↦ α ^ n * ‖F_env n‖) :
    Summable fun n : ℕ ↦ α ^ n * (‖g n‖ * ‖F_env n‖) := by
  obtain ⟨G, hG⟩ := hg_bdd
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (hF_sum.mul_left (max 0 G))
  calc α ^ n * (‖g n‖ * ‖F_env n‖)
      ≤ α ^ n * (max 0 G * ‖F_env n‖) := by gcongr; exact (hG n).trans (le_max_right 0 G)
    _ = max 0 G * (α ^ n * ‖F_env n‖) := by ring

end CorrelatedInitialState

/-! ### Evolved Reduced States `F_{1+s}(t)` and `F_{1+0}(t)` -/

section EvolvedReducedState

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]

private lemma noncommProd_congr_cf {α R : Type*} [Monoid R] {s₁ s₂ : Finset α}
    {f g : α → R} (h₁ : s₁ = s₂) (h₂ : ∀ x ∈ s₂, f x = g x)
    (hc₁ : (s₁ : Set α).Pairwise (Function.onFun Commute f))
    (_hc₂ : (s₂ : Set α).Pairwise (Function.onFun Commute g)) :
    s₁.noncommProd f hc₁ = s₂.noncommProd g _hc₂ := Finset.noncommProd_congr h₁ h₂ hc₁

/-- Permutation equivariance of `dualCumulant sys ε t K Z` for setwise-preserving `τ`. -/
theorem compMeasurePreserving_dualCumulant_of_maps (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ)
    {m : ℕ} (K Z : Finset (Fin m)) (hKZ : Disjoint K Z) (τ : Equiv.Perm (Fin m))
    (hK : K.map τ.toEmbedding = K) (hZ : Z.map τ.toEmbedding = Z)
    (g : Lp ℝ 1 (configMeasure μ m)) :
    Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (permuteEnv τ) (measurePreserving_permuteEnv μ τ)
        (dualCumulant sys ε t K Z hKZ g) =
      dualCumulant sys ε t K Z hKZ (Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (permuteEnv τ)
        (measurePreserving_permuteEnv μ τ) g) := by
  let U : Lp ℝ 1 (configMeasure μ m) →L[ℝ] Lp ℝ 1 (configMeasure μ m) :=
    (Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (permuteEnv τ)
      (measurePreserving_permuteEnv μ τ)).toContinuousLinearMap
  change U (dualCumulant sys ε t K Z hKZ g) = dualCumulant sys ε t K Z hKZ (U g)
  rw [dualCumulant_def]; simp only [FunLike.coe_sum, Finset.sum_apply, map_sum]
  have hmemZ : ∀ x, τ x ∈ Z ↔ x ∈ Z := fun x ↦ by
    simpa [Finset.mem_map] using (congrArg (τ x ∈ ·) hZ).symm
  have hmemK : ∀ x, τ x ∈ K ↔ x ∈ K := fun x ↦ by
    simpa [Finset.mem_map] using (congrArg (τ x ∈ ·) hK).symm
  let eOpt : ClusterElem Z ≃ ClusterElem Z := Equiv.optionCongr
    ⟨fun z ↦ ⟨τ z.1, (hmemZ z.1).2 z.2⟩, fun z ↦ ⟨τ.symm z.1, (hmemZ _).1 (by simp [z.2])⟩,
      fun z ↦ Subtype.ext (τ.symm_apply_apply z.1), fun z ↦ Subtype.ext (τ.apply_symm_apply z.1)⟩
  let S : Finset (ClusterElem Z) := Finset.univ
  let ePart : Finpartition S ≃ Finpartition S := (Finpartition.orderIsoOfEquiv eOpt S).toEquiv.trans
    ⟨fun Q ↦ Q.copy (Finset.map_univ_equiv eOpt), fun Q ↦ Q.copy (Finset.map_univ_equiv eOpt).symm,
      fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩
  have hdec_map : ∀ B : Finset (ClusterElem Z),
      ((decluster K B).1, (decluster K B).2.map τ.toEmbedding) =
        decluster K (B.map eOpt.toEmbedding) := fun B ↦ by
    ext1
    · simp only [decluster_def, decide_eq_decide, Finset.mem_map, Equiv.toEmbedding_apply]
      exact ⟨fun h ↦ ⟨none, h, rfl⟩,
        fun ⟨o, ho, h⟩ ↦ by cases o with | none => exact ho | some _ => cases h⟩
    · ext x; dsimp only; rw [Finset.mem_map, mem_snd_decluster K (B.map eOpt.toEmbedding)]
      refine ⟨?_, ?_⟩
      · rintro ⟨a, ha, rfl⟩; rcases (mem_snd_decluster K B).1 ha with ⟨hn, haK⟩ | ⟨haZ, hasome⟩
        · exact Or.inl ⟨Finset.mem_map.2 ⟨none, hn, rfl⟩, (hmemK a).2 haK⟩
        · exact Or.inr ⟨(hmemZ a).2 haZ, Finset.mem_map.2 ⟨some ⟨a, haZ⟩, hasome, rfl⟩⟩
      · rintro (⟨hn, hxK⟩ | ⟨hxZ, hsome⟩)
        · rcases Finset.mem_map.1 hn with ⟨_ | _, hoB, ho⟩
          · exact ⟨τ.symm x, (mem_snd_decluster K B).2
              (Or.inl ⟨hoB, (hmemK (τ.symm x)).1 (by simpa using hxK)⟩), by simp⟩
          · cases ho
        · rcases Finset.mem_map.1 hsome with ⟨_ | z, hoB, ho⟩
          · cases ho
          · exact ⟨z.1, (mem_snd_decluster K B).2 (Or.inr ⟨z.2, hoB⟩),
              congrArg Subtype.val (Option.some.inj ho)⟩
  let E (B : Finset (ClusterElem Z)) :=
    NormedSpace.exp (t • dualSubsetGenerator sys ε (decluster K B).1 (decluster K B).2)
  have hconj : ∀ B, U.comp (E B) = (E (B.map eOpt.toEmbedding)).comp U := fun B ↦
    ContinuousLinearMap.ext fun f ↦ by
      dsimp only [ContinuousLinearMap.comp_apply, U, E]; rw [← hdec_map B]
      exact compMeasurePreserving_exp_dualSubsetGenerator sys ε t
        (decluster K B).1 (decluster K B).2 τ f
  have hprod_conj : ∀ {s : Finset (Finset (Option ↥Z))} (c₁ c₂), U (s.noncommProd E c₁ g) =
      (s.image (Finset.map eOpt.toEmbedding)).noncommProd E c₂ (U g) := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _ _; simp
    | insert a s ha ih =>
      intro c₁ c₂
      have ha' : a.map eOpt.toEmbedding ∉ s.image (Finset.map eOpt.toEmbedding) := by
        simpa [Finset.mem_image, (Finset.map_injective _).eq_iff] using ha
      have hcomm : (↑(insert (a.map eOpt.toEmbedding) (s.image (Finset.map eOpt.toEmbedding))) :
          Set (Finset (Option ↥Z))).Pairwise (Function.onFun Commute E) := fun x hx y hy hxy ↦ c₂
        (by simpa only [Finset.coe_image, Finset.coe_insert, Set.image_insert_eq] using hx)
        (by simpa only [Finset.coe_image, Finset.coe_insert, Set.image_insert_eq] using hy) hxy
      rw [Finset.noncommProd_insert_of_notMem s a E c₁ ha, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, show U (E a _) = (U.comp (E a)) _ from rfl, hconj a,
        ContinuousLinearMap.comp_apply,
        ih _ (hcomm.mono (Finset.coe_subset.2 (Finset.subset_insert _ _)))]
      have hR := congrFun (congrArg DFunLike.coe
        ((noncommProd_congr_cf (Finset.image_insert _ a s) (fun _ _ ↦ rfl) c₂ hcomm).trans
          (Finset.noncommProd_insert_of_notMem _ _ E hcomm ha'))) (U g)
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at hR; exact hR.symm
  conv_rhs => rw [← Equiv.sum_comp ePart]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  have hcard : #(ePart P).parts = #P.parts := by
    simpa [ePart] using Finpartition.card_parts_orderIsoOfEquiv eOpt S P
  have hparts_eq : (ePart P).parts = P.parts.image (Finset.map eOpt.toEmbedding) := by
    ext C; simp [ePart, Finpartition.parts_orderIsoOfEquiv]
  have hc_img : (↑(P.parts.image (Finset.map eOpt.toEmbedding)) :
      Set (Finset (Option ↥Z))).Pairwise (Function.onFun Commute E) := by
    rw [← hparts_eq]; exact pairwise_commute_exp_dualDecluster sys ε t hKZ (ePart P)
  simp only [FunLike.coe_smul, Pi.smul_apply, map_smul, hcard]
  exact congrArg _ ((hprod_conj _ hc_img).trans (congrFun (congrArg DFunLike.coe
    (noncommProd_congr_cf hparts_eq.symm (fun _ _ ↦ rfl) hc_img _)) (U g)))

private lemma castAddFinset_map_extendPermTail {s n : ℕ} (σ : Equiv.Perm (Fin s)) :
    (castAddFinset s n).map (extendPermTail σ).toEmbedding = castAddFinset s n := by
  ext k; simp only [castAddFinset, Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_image,
    Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, ⟨i, rfl⟩, h⟩ ↦ ⟨σ i, by simpa [extendPermTail] using h⟩,
    fun ⟨i, h⟩ ↦ ⟨_, ⟨σ.symm i, rfl⟩, by simp [extendPermTail, ← h]⟩⟩

private lemma castAddCompl_map_extendPermTail {s n : ℕ} (σ : Equiv.Perm (Fin s)) :
    (castAddCompl s n).map (extendPermTail σ).toEmbedding = castAddCompl s n := by
  have hmem : ∀ a, extendPermTail σ a ∈ castAddFinset s n ↔ a ∈ castAddFinset s n := fun a ↦ by
    have h := castAddFinset_map_extendPermTail (n := n) σ
    refine ⟨fun ha ↦ ?_, fun ha ↦ h ▸ Finset.mem_map.2 ⟨a, ha, rfl⟩⟩
    rw [← h, Finset.mem_map] at ha; rcases ha with ⟨b, hb, hab⟩
    exact ((extendPermTail σ).injective hab) ▸ hb
  ext k; simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Equiv.toEmbedding_apply]
  exact ⟨fun ⟨a, ha, hka⟩ ↦ hka ▸ fun hk ↦ ha ((hmem a).1 hk), fun hk ↦
    ⟨(extendPermTail σ).symm k, fun hm ↦ hk (by simpa using (hmem _).2 hm), by simp⟩⟩

private lemma mem_stateSector_marginalizeEnvTailLp_dualCumulant (sys : TwoBodyOpenSystem Ω μ)
    (ε t : ℝ) (s n : ℕ) (f : StateSector Ω μ (s + n)) :
    marginalizeEnvTailLp μ s n (dualCumulant sys ε t (castAddFinset s n) (castAddCompl s n)
      disjoint_sdiff_self_right f.1) ∈ stateSectorSubmodule Ω μ s := by
  rw [mem_stateSectorSubmodule]; intro σ
  rw [compMeasurePreserving_marginalizeEnvTailLp,
    compMeasurePreserving_dualCumulant_of_maps sys ε t (castAddFinset s n) (castAddCompl s n)
      disjoint_sdiff_self_right (extendPermTail σ) (castAddFinset_map_extendPermTail σ)
      (castAddCompl_map_extendPermTail σ),
    (mem_stateSectorSubmodule Ω f.1).1 f.2 (extendPermTail σ)]

/-- Termwise `(1/n!) marginalizeEnvTailLp (dualCumulant ...)` step for `evolvedReducedSector`. -/
def evolvedReducedSectorStep (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ) (s n : ℕ) :
    StateSector Ω μ (s + n) →L[ℝ] StateSector Ω μ s :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨(1 / (n ! : ℝ)) • marginalizeEnvTailLp μ s n (dualCumulant sys ε t (castAddFinset s n)
          (castAddCompl s n) disjoint_sdiff_self_right f.1),
          (stateSectorSubmodule Ω μ s).smul_mem _
            (mem_stateSector_marginalizeEnvTailLp_dualCumulant sys ε t s n f)⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by simp only [Submodule.coe_add, map_add, smul_add]
      map_smul' := fun c _ ↦ Subtype.ext <| by
        simp only [RingHom.id_apply, Submodule.coe_smul, map_smul, smul_comm c] }
    ((1 / (n ! : ℝ)) *
      ‖dualCumulant sys ε t (castAddFinset s n) (castAddCompl s n) disjoint_sdiff_self_right‖)
    fun f ↦ by
      change ‖(1 / (n ! : ℝ)) • marginalizeEnvTailLp μ s n _‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_assoc]
      exact mul_le_mul_of_nonneg_left ((norm_marginalizeEnvTailLp_apply_le μ _).trans
        ((dualCumulant sys ε t (castAddFinset s n) (castAddCompl s n)
          disjoint_sdiff_self_right).le_opNorm f.1)) (by positivity)

@[simp] theorem coe_evolvedReducedSectorStep_apply (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ)
    (s n : ℕ) (f : StateSector Ω μ (s + n)) :
    (evolvedReducedSectorStep sys ε t s n f).1 =
      (1 / (n ! : ℝ)) • marginalizeEnvTailLp μ s n (dualCumulant sys ε t (castAddFinset s n)
        (castAddCompl s n) disjoint_sdiff_self_right f.1) := by
  unfold evolvedReducedSectorStep; rfl

/-- Operator norm bound `‖evolvedReducedSectorStep sys ε t s n‖ ≤ 2 ^ (n + 1)` (`0 ≤ ε, t`). -/
theorem norm_evolvedReducedSectorStep_le (sys : TwoBodyOpenSystem Ω μ) {ε t : ℝ} (hε : 0 ≤ ε)
    (ht : 0 ≤ t) (s n : ℕ) : ‖evolvedReducedSectorStep sys ε t s n‖ ≤ (2 : ℝ) ^ (n + 1) := by
  refine (LinearMap.mkContinuous_norm_le _ (by positivity) _).trans ?_
  calc _ ≤ (1 / (n ! : ℝ)) * ((2 : ℝ) ^ (n + 1) * (n ! : ℝ)) := by
        gcongr; simpa only [card_castAddCompl] using norm_dualCumulant_le sys hε ht
          (castAddFinset s n) (castAddCompl s n) disjoint_sdiff_self_right
    _ = _ := by field_simp [Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)]

/-- At `n = 0`, `evolvedReducedSectorStep sys ε t s 0` equals `evolveStateSector sys ε s t`. -/
theorem evolvedReducedSectorStep_zero_eq (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ) (s : ℕ) :
    evolvedReducedSectorStep sys ε t s 0 = evolveStateSector sys ε s t := by
  refine ContinuousLinearMap.ext fun f ↦ Subtype.ext ?_
  have hstep : (evolvedReducedSectorStep sys ε t s 0 f).1 =
      (1 / ((0 : ℕ)! : ℝ)) • marginalizeEnvTailLp μ s 0 (dualCumulant sys ε t (castAddFinset s 0)
        (castAddCompl s 0) disjoint_sdiff_self_right f.1) := by
    unfold evolvedReducedSectorStep; rfl
  have h0 : ∀ (Z : Finset (Fin (s + 0))) (hZ : Disjoint (castAddFinset s 0) Z), Z = ∅ →
      dualCumulant sys ε t (castAddFinset s 0) Z hZ f.1 =
        dualCumulant sys ε t (castAddFinset s 0) ∅ (Finset.disjoint_empty_right _) f.1 := by
    rintro _ _ rfl; rfl
  rw [hstep, h0 _ _ (Finset.card_eq_zero.1 (card_castAddCompl s 0)), dualCumulant_empty_right,
    Finset.eq_univ_of_card (castAddFinset s 0)
      (by rw [card_castAddFinset, Nat.add_zero, Fintype.card_fin]),
    Nat.factorial_zero, Nat.cast_one, div_one, one_smul, marginalizeEnvTailLp_zero,
    coe_evolveStateSector_apply]

/-- At `t = 0` and `n ≥ 1`, `evolvedReducedSectorStep sys ε 0 s (n + 1)` vanishes identically. -/
theorem evolvedReducedSectorStep_at_zero_succ (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ) (s n : ℕ) :
    evolvedReducedSectorStep sys ε 0 s (n + 1) = 0 := by
  refine ContinuousLinearMap.ext fun f ↦ Subtype.ext ?_
  have hstep : (evolvedReducedSectorStep sys ε 0 s (n + 1) f).1 =
      (1 / (((n + 1 : ℕ)! : ℝ))) • marginalizeEnvTailLp μ s (n + 1) (dualCumulant sys ε 0
        (castAddFinset s (n + 1)) (castAddCompl s (n + 1)) disjoint_sdiff_self_right f.1) := by
    unfold evolvedReducedSectorStep; rfl
  have hne : castAddCompl s (n + 1) ≠ ∅ := fun h ↦ by
    have := congrArg Finset.card h; rw [card_castAddCompl, Finset.card_empty] at this; omega
  rw [hstep, dualCumulant_at_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_apply,
    map_zero, smul_zero, zero_apply, Submodule.coe_zero]

/-- Sector `s` of the evolved reduced state `F_{1+s}(t)` (`\label{F_1(t)}`, `main.tex:665-671`). -/
def evolvedReducedSector (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ)
    (F₀ : ∀ m, StateSector Ω μ m) (s : ℕ) : StateSector Ω μ s :=
  ∑' n : ℕ, evolvedReducedSectorStep sys ε t s n (F₀ (s + n))

theorem evolvedReducedSector_def (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ)
    (F₀ : ∀ m, StateSector Ω μ m) (s : ℕ) :
    evolvedReducedSector sys ε t F₀ s =
      ∑' n : ℕ, evolvedReducedSectorStep sys ε t s n (F₀ (s + n)) := by
  unfold evolvedReducedSector; rfl

/-- At `t = 0`, `evolvedReducedSector sys ε 0 F₀ s` reduces unconditionally to `F₀ s`. -/
@[simp] theorem evolvedReducedSector_zero_time (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    (F₀ : ∀ m, StateSector Ω μ m) (s : ℕ) : evolvedReducedSector sys ε 0 F₀ s = F₀ s := by
  rw [evolvedReducedSector_def, tsum_eq_single 0]
  · change (evolvedReducedSectorStep sys ε 0 s 0) (F₀ s) = F₀ s
    rw [evolvedReducedSectorStep_zero_eq, evolveStateSector_zero]
  · rintro (_ | n) hn; exacts [absurd rfl hn, by rw [evolvedReducedSectorStep_at_zero_succ]; rfl]

/-- Summability of the cumulant series defining `evolvedReducedSector` for `0 ≤ ε, t`. -/
theorem summable_evolvedReducedSector_terms (sys : TwoBodyOpenSystem Ω μ) {ε t : ℝ} (hε : 0 ≤ ε)
    (ht : 0 ≤ t) (F₀ : ∀ m, StateSector Ω μ m) (s : ℕ)
    (h_sum : Summable fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) * ‖F₀ (s + n)‖) :
    Summable fun n : ℕ ↦ evolvedReducedSectorStep sys ε t s n (F₀ (s + n)) :=
  Summable.of_norm_bounded h_sum fun n ↦
    ((evolvedReducedSectorStep sys ε t s n).le_opNorm (F₀ (s + n))).trans
      (mul_le_mul_of_nonneg_right (norm_evolvedReducedSectorStep_le sys hε ht s n) (norm_nonneg _))

/-- Norm estimate `‖evolvedReducedSector sys ε t F₀ s‖ ≤ ∑' n, 2 ^ (n + 1) * ‖F₀ (s + n)‖`. -/
theorem norm_evolvedReducedSector_le (sys : TwoBodyOpenSystem Ω μ) {ε t : ℝ} (hε : 0 ≤ ε)
    (ht : 0 ≤ t) (F₀ : ∀ m, StateSector Ω μ m) (s : ℕ)
    (h_sum : Summable fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) * ‖F₀ (s + n)‖) :
    ‖evolvedReducedSector sys ε t F₀ s‖ ≤ ∑' n : ℕ, (2 : ℝ) ^ (n + 1) * ‖F₀ (s + n)‖ := by
  have hbd : ∀ n, ‖evolvedReducedSectorStep sys ε t s n (F₀ (s + n))‖ ≤
      (2 : ℝ) ^ (n + 1) * ‖F₀ (s + n)‖ := fun n ↦
    ((evolvedReducedSectorStep sys ε t s n).le_opNorm (F₀ (s + n))).trans
      (mul_le_mul_of_nonneg_right (norm_evolvedReducedSectorStep_le sys hε ht s n) (norm_nonneg _))
  have hns : Summable fun n : ℕ ↦ ‖evolvedReducedSectorStep sys ε t s n (F₀ (s + n))‖ :=
    Summable.of_norm_bounded h_sum fun n ↦ by
      simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hbd n
  rw [evolvedReducedSector_def]
  exact (norm_tsum_le_tsum_norm hns).trans (hns.tsum_le_tsum hbd h_sum)

/-- Additivity of `evolvedReducedSector` in the initial sector sequence under summability. -/
theorem evolvedReducedSector_add (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ)
    {F₀ G₀ : ∀ m, StateSector Ω μ m} {s : ℕ}
    (hF : Summable fun n : ℕ ↦ evolvedReducedSectorStep sys ε t s n (F₀ (s + n)))
    (hG : Summable fun n : ℕ ↦ evolvedReducedSectorStep sys ε t s n (G₀ (s + n))) :
    evolvedReducedSector sys ε t (fun m ↦ F₀ m + G₀ m) s =
      evolvedReducedSector sys ε t F₀ s + evolvedReducedSector sys ε t G₀ s := by
  simp only [evolvedReducedSector_def, map_add]; exact hF.tsum_add hG

/-- Scalar linearity of `evolvedReducedSector` in the initial sector sequence under summability. -/
theorem evolvedReducedSector_smul (sys : TwoBodyOpenSystem Ω μ) (ε t c : ℝ)
    {F₀ : ∀ m, StateSector Ω μ m} {s : ℕ}
    (hF : Summable fun n : ℕ ↦ evolvedReducedSectorStep sys ε t s n (F₀ (s + n))) :
    evolvedReducedSector sys ε t (fun m ↦ c • F₀ m) s = c • evolvedReducedSector sys ε t F₀ s := by
  simp only [evolvedReducedSector_def, map_smul]; exact hF.tsum_const_smul c

/-- Evolved reduced tracer state `F_{1+0}(t) : StateSector Ω μ 0` (repaired `\label{F_1(t)}`). -/
def evolvedTracerState (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ) (F₁₀ : StateSector Ω μ 0)
    (F_env : ∀ n : ℕ, Lp ℝ 1 (Measure.pi fun _ : Fin n ↦ μ))
    (hF_env : ∀ n (σ : Equiv.Perm (Fin n)),
      Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Ω) σ.symm)
        (measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) σ.symm) (F_env n) = F_env n)
    (g : ∀ n : ℕ, BoundedBorelMap (Config Ω n) ℝ) (hg_sym : ∀ n, IsEnvSymmetric (g n)) :
    StateSector Ω μ 0 :=
  evolvedReducedSector sys ε t (correlatedSectorState μ F_env hF_env g hg_sym F₁₀) 0

theorem evolvedTracerState_def (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ) (F₁₀ : StateSector Ω μ 0)
    (F_env : ∀ n : ℕ, Lp ℝ 1 (Measure.pi fun _ : Fin n ↦ μ))
    (hF_env : ∀ n (σ : Equiv.Perm (Fin n)),
      Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Ω) σ.symm)
        (measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) σ.symm) (F_env n) = F_env n)
    (g : ∀ n : ℕ, BoundedBorelMap (Config Ω n) ℝ) (hg_sym : ∀ n, IsEnvSymmetric (g n)) :
    evolvedTracerState sys ε t F₁₀ F_env hF_env g hg_sym =
      evolvedReducedSector sys ε t (correlatedSectorState μ F_env hF_env g hg_sym F₁₀) 0 := by
  unfold evolvedTracerState; rfl

private lemma summable_evolved_shift {α : ℝ} (F₀ : ∀ m, StateSector Ω μ m)
    (h_sum : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * (max α 2) ^ m * ‖F₀ m‖) (s : ℕ) :
    Summable fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) * ‖F₀ (s + n)‖ := by
  let M : ℝ := max α 2
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le zero_lt_two (le_max_right _ _)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (((summable_nat_add_iff s).2 h_sum).mul_left (2 * (M ^ s)⁻¹))
  have h2n : (2 : ℝ) ^ n ≤ M ^ n := pow_le_pow_left₀ zero_le_two (le_max_right _ _) n
  have h1m : (1 : ℝ) ≤ ((n + s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (n + s)
  calc (2 : ℝ) ^ (n + 1) * ‖F₀ (s + n)‖
      = 2 * (M ^ s)⁻¹ * (M ^ s * ((2 : ℝ) ^ n * ‖F₀ (s + n)‖)) := by
        rw [pow_succ]; field_simp [(pow_pos hM0 s).ne']
    _ ≤ 2 * (M ^ s)⁻¹ * (((n + s + 1 : ℕ) : ℝ) * M ^ (n + s) * ‖F₀ (n + s)‖) := by
        rw [Nat.add_comm s n, pow_add, mul_assoc (((n + s + 1 : ℕ) : ℝ))]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc M ^ s * ((2 : ℝ) ^ n * ‖F₀ (n + s)‖)
            ≤ M ^ s * (M ^ n * ‖F₀ (n + s)‖) := by gcongr
          _ = 1 * ((M ^ n * M ^ s) * ‖F₀ (n + s)‖) := by ring
          _ ≤ ((n + s + 1 : ℕ) : ℝ) * ((M ^ n * M ^ s) * ‖F₀ (n + s)‖) := by gcongr

private lemma sum_weighted_evolved_le {α : ℝ} (hα : 1 < α) (sys : TwoBodyOpenSystem Ω μ)
    {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t) (F₀ : ∀ m, StateSector Ω μ m)
    (h_sum : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * (max α 2) ^ m * ‖F₀ m‖)
    (S : Finset ℕ) :
    (∑ s ∈ S, α ^ s * ‖evolvedReducedSector sys ε t F₀ s‖) ≤
      2 * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * (max α 2) ^ m * ‖F₀ m‖ := by
  have hα0 : 0 ≤ α := (zero_lt_one.trans hα).le
  let M : ℝ := max α 2
  let a : ℕ × ℕ → ℝ := fun p ↦ α ^ p.1 * ((2 : ℝ) ^ (p.2 + 1) * ‖F₀ (p.1 + p.2)‖)
  have hfin : ∀ N : Finset ℕ, (∑ n ∈ N, ∑ s ∈ S, a (s, n)) ≤
      2 * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * M ^ m * ‖F₀ m‖ := fun N ↦ by
    let P := S ×ˢ N; let K := P.image fun p : ℕ × ℕ ↦ p.1 + p.2
    have hpt : ∀ p : ℕ × ℕ, a p ≤ 2 * (M ^ (p.1 + p.2) * ‖F₀ (p.1 + p.2)‖) := fun ⟨s, n⟩ ↦ by
      have h1 : α ^ s ≤ M ^ s := pow_le_pow_left₀ hα0 (le_max_left _ _) s
      have h2 : (2 : ℝ) ^ n ≤ M ^ n := pow_le_pow_left₀ zero_le_two (le_max_right _ _) n
      calc a (s, n) = 2 * ((α ^ s * (2 : ℝ) ^ n) * ‖F₀ (s + n)‖) := by
            dsimp only [a]; rw [pow_succ]; ring
        _ ≤ 2 * (M ^ (s + n) * ‖F₀ (s + n)‖) := by rw [pow_add]; gcongr
    calc (∑ n ∈ N, ∑ s ∈ S, a (s, n))
        = ∑ p ∈ P, a p := (Finset.sum_product_right' S N (fun s n ↦ a (s, n))).symm
      _ ≤ ∑ p ∈ P, 2 * (M ^ (p.1 + p.2) * ‖F₀ (p.1 + p.2)‖) := Finset.sum_le_sum fun p _ ↦ hpt p
      _ ≤ ∑ p ∈ K.biUnion Finset.antidiagonal, 2 * (M ^ (p.1 + p.2) * ‖F₀ (p.1 + p.2)‖) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ Finset.mem_biUnion.2
            ⟨p.1 + p.2, Finset.mem_image_of_mem _ hp, Finset.mem_antidiagonal.2 rfl⟩)
            fun _ _ _ ↦ by positivity
      _ = 2 * ∑ m ∈ K, ((m + 1 : ℕ) : ℝ) * M ^ m * ‖F₀ m‖ := by
          rw [Finset.sum_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_left.2 fun _ h₁ h₂ ↦
            hne ((Finset.mem_antidiagonal.1 h₁).symm.trans (Finset.mem_antidiagonal.1 h₂))),
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_congr rfl fun p hp ↦ by rw [Finset.mem_antidiagonal.1 hp],
            Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]; ring
      _ ≤ 2 * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * M ^ m * ‖F₀ m‖ :=
          mul_le_mul_of_nonneg_left (h_sum.sum_le_tsum K fun _ _ ↦ by positivity) zero_le_two
  calc (∑ s ∈ S, α ^ s * ‖evolvedReducedSector sys ε t F₀ s‖)
      ≤ ∑ s ∈ S, ∑' n : ℕ, a (s, n) := Finset.sum_le_sum fun s _ ↦
        (mul_le_mul_of_nonneg_left (norm_evolvedReducedSector_le sys hε ht F₀ s
          (summable_evolved_shift F₀ h_sum s)) (pow_nonneg hα0 s)).trans_eq
          tsum_mul_left.symm
    _ = ∑' n : ℕ, ∑ s ∈ S, a (s, n) := (Summable.tsum_finsetSum fun s _ ↦
        (summable_evolved_shift F₀ h_sum s).mul_left (α ^ s)).symm
    _ ≤ 2 * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * M ^ m * ‖F₀ m‖ :=
        Real.tsum_le_of_sum_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) hfin

/-- Sequence `F(t) ∈ StateSeq Ω μ α hα` of evolved reduced states for `0 ≤ ε, t`. -/
def evolvedReducedState {α : ℝ} {hα : 1 < α} (sys : TwoBodyOpenSystem Ω μ) {ε t : ℝ} (hε : 0 ≤ ε)
    (ht : 0 ≤ t) (F₀ : ∀ m, StateSector Ω μ m)
    (h_sum : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * (max α 2) ^ m * ‖F₀ m‖) :
    StateSeq Ω μ α hα where
  term := evolvedReducedSector sys ε t F₀
  summable := summable_of_sum_le
    (fun s ↦ mul_nonneg (pow_nonneg (zero_lt_one.trans hα).le s) (norm_nonneg _))
    (sum_weighted_evolved_le hα sys hε ht F₀ h_sum)

@[simp] theorem evolvedReducedState_term {α : ℝ} {hα : 1 < α} (sys : TwoBodyOpenSystem Ω μ)
    {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t) (F₀ : ∀ m, StateSector Ω μ m)
    (h_sum : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * (max α 2) ^ m * ‖F₀ m‖) (s : ℕ) :
    (evolvedReducedState (hα := hα) sys hε ht F₀ h_sum).term s =
      evolvedReducedSector sys ε t F₀ s := by
  unfold evolvedReducedState; rfl

/-- Weighted `L^1_α` norm estimate for `evolvedReducedState`. -/
theorem norm_evolvedReducedState_le {α : ℝ} {hα : 1 < α} (sys : TwoBodyOpenSystem Ω μ) {ε t : ℝ}
    (hε : 0 ≤ ε) (ht : 0 ≤ t) (F₀ : ∀ m, StateSector Ω μ m)
    (h_sum : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * (max α 2) ^ m * ‖F₀ m‖) :
    (evolvedReducedState (hα := hα) sys hε ht F₀ h_sum).norm ≤
      2 * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * (max α 2) ^ m * ‖F₀ m‖ := by
  rw [StateSeq.norm_def]; simp_rw [evolvedReducedState_term]
  exact Real.tsum_le_of_sum_le
    (fun s ↦ mul_nonneg (pow_nonneg (zero_lt_one.trans hα).le s) (norm_nonneg _))
    (sum_weighted_evolved_le hα sys hε ht F₀ h_sum)

end EvolvedReducedState

/-! ### Open-System Neumann Inversion and Correlation Functionals -/

section CorrelationFunctionals

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]

private lemma clm_tsum_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℕ → E →L[ℝ] F} (hT : Summable T) (x : E) :
    (∑' n : ℕ, T n) x = ∑' n : ℕ, T n x :=
  (ContinuousLinearMap.apply ℝ F x).map_tsum hT

/-- Continuous linear transport between `StateSector Ω μ m₁` and `StateSector Ω μ m₂`. -/
def castStateCLM {m₁ m₂ : ℕ} (h : m₁ = m₂) : StateSector Ω μ m₁ →L[ℝ] StateSector Ω μ m₂ := by
  subst h; exact ContinuousLinearMap.id ℝ _

private lemma norm_castStateCLM_le {m₁ m₂ : ℕ} (h : m₁ = m₂) :
    ‖castStateCLM (Ω := Ω) (μ := μ) h‖ ≤ 1 := by subst h; exact ContinuousLinearMap.norm_id_le

private lemma castStateCLM_apply {m₁ m₂ : ℕ} (h : m₁ = m₂) (f : StateSector Ω μ m₁) :
    castStateCLM (Ω := Ω) (μ := μ) h f = h ▸ f := by subst h; rfl

private lemma summable_shift_two {a : ℕ → ℝ}
    (h_sum : Summable fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) * a n) (s : ℕ) :
    Summable fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) * a (s + n) := by
  refine (((summable_nat_add_iff s).2 h_sum).mul_left ((2 : ℝ)⁻¹ ^ s)).congr fun n ↦ ?_
  rw [inv_pow, Nat.add_comm n s, show s + n + 1 = s + (n + 1) by omega, pow_add]
  field_simp [(by positivity : (2 : ℝ) ^ s ≠ 0)]

/-- Free tracer evolution group `E₀(t) = exp(t • twoBodyDualGenerator sys ε 0)`. -/
def tracerFreeSectorExp (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ) :
    StateSector Ω μ 0 →L[ℝ] StateSector Ω μ 0 := evolveStateSector sys ε 0 t

theorem tracerFreeSectorExp_def (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ) :
    tracerFreeSectorExp sys ε t = evolveStateSector sys ε 0 t := by unfold tracerFreeSectorExp; rfl

@[simp] theorem tracerFreeSectorExp_zero (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ) :
    tracerFreeSectorExp sys ε 0 = ContinuousLinearMap.id ℝ (StateSector Ω μ 0) :=
  ContinuousLinearMap.ext fun f ↦ by rw [tracerFreeSectorExp_def, evolveStateSector_zero]; rfl

/-- Group composition law `E₀(t₁ + t₂) = E₀(t₁) ∘ E₀(t₂)` for `tracerFreeSectorExp`. -/
theorem tracerFreeSectorExp_add (sys : TwoBodyOpenSystem Ω μ) (ε t₁ t₂ : ℝ) :
    tracerFreeSectorExp sys ε (t₁ + t₂) =
      (tracerFreeSectorExp sys ε t₁).comp (tracerFreeSectorExp sys ε t₂) :=
  evolveStateSector_add sys ε 0 t₁ t₂

/-- Operator norm bound `‖tracerFreeSectorExp sys ε t‖ ≤ exp(2 |t| max 0 a^{[◇]}_*)`. -/
theorem norm_tracerFreeSectorExp_le (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ) :
    ‖tracerFreeSectorExp sys ε t‖ ≤ Real.exp (2 * |t| * max 0 sys.rateTracerBound) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun f ↦ ?_
  change ‖(tracerFreeSectorExp sys ε t f).1‖ ≤ _
  rw [tracerFreeSectorExp_def, coe_evolveStateSector_apply,
    show (Finset.univ : Finset (Fin 0)) = ∅ from by ext i; exact Fin.elim0 i,
    dualSubsetGenerator_true_empty]
  exact ((NormedSpace.exp (t • dualTracerOp sys)).le_opNorm f.1).trans
    (mul_le_mul_of_nonneg_right (norm_exp_dualTracerOp_le sys t) (norm_nonneg f.1))

section NeumannInversion

variable (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ)
  (F_env : ∀ n : ℕ, Lp ℝ 1 (Measure.pi fun _ : Fin n ↦ μ))
  (hF_env : ∀ n (σ : Equiv.Perm (Fin n)),
    Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Ω) σ.symm)
      (measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) σ.symm) (F_env n) = F_env n)
  (g : ∀ n : ℕ, BoundedBorelMap (Config Ω n) ℝ) (hg_sym : ∀ n, IsEnvSymmetric (g n))

/-- `(1 + n)`-order scattering cumulant operator `\widehat{\mathfrak{A}}_{1+n}`
(repaired `\label{scacu}`, `main.tex:702-706`). -/
def scatteringCumulantOp (s n : ℕ) : StateSector Ω μ 0 →L[ℝ] StateSector Ω μ s :=
  (evolvedReducedSectorStep sys ε t s n).comp
    ((correlatedSectorStateCLM μ F_env hF_env g hg_sym (s + n)).comp
      (tracerFreeSectorExp sys ε (-t)))

theorem scatteringCumulantOp_def (s n : ℕ) :
    scatteringCumulantOp sys ε t F_env hF_env g hg_sym s n =
      (evolvedReducedSectorStep sys ε t s n).comp
        ((correlatedSectorStateCLM μ F_env hF_env g hg_sym (s + n)).comp
          (tracerFreeSectorExp sys ε (-t))) := by unfold scatteringCumulantOp; rfl

/-- Leading `n = 0` scattering cumulant (`\label{rrrls}`, `main.tex:713-716`). -/
theorem scatteringCumulantOp_zero (s : ℕ) :
    scatteringCumulantOp sys ε t F_env hF_env g hg_sym s 0 =
      (evolveStateSector sys ε s t).comp ((correlatedSectorStateCLM μ F_env hF_env g hg_sym s).comp
        (tracerFreeSectorExp sys ε (-t))) := by
  rw [scatteringCumulantOp_def, evolvedReducedSectorStep_zero_eq]; rfl

/-- Operator norm bound for `scatteringCumulantOp` when `0 ≤ ε` and `0 ≤ t`. -/
theorem norm_scatteringCumulantOp_le {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t) (s n : ℕ) :
    ‖scatteringCumulantOp sys ε t F_env hF_env g hg_sym s n‖ ≤
      Real.exp (2 * |t| * max 0 sys.rateTracerBound) *
        ((2 : ℝ) ^ (n + 1) * (‖g (s + n)‖ * ‖F_env (s + n)‖)) := by
  have h1 := norm_evolvedReducedSectorStep_le sys hε ht s n
  have h2 := norm_correlatedSectorStateCLM_le μ F_env hF_env g hg_sym (s + n)
  have h3 : ‖tracerFreeSectorExp sys ε (-t)‖ ≤
      Real.exp (2 * |t| * max 0 sys.rateTracerBound) := by
    simpa [abs_neg] using norm_tracerFreeSectorExp_le sys ε (-t)
  rw [scatteringCumulantOp_def]
  refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
    (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))).trans ?_
  calc _ ≤ (2 : ℝ) ^ (n + 1) * (‖g (s + n)‖ * ‖F_env (s + n)‖ *
          Real.exp (2 * |t| * max 0 sys.rateTracerBound)) := by gcongr
    _ = _ := by ring

private lemma norm_tracerStep_le {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t) (n : ℕ) :
    ‖(evolvedReducedSectorStep sys ε t 0 n).comp ((castStateCLM (Nat.zero_add n).symm).comp
        (correlatedSectorStateCLM μ F_env hF_env g hg_sym n))‖ ≤
      (2 : ℝ) ^ (n + 1) * (‖g n‖ * ‖F_env n‖) :=
  ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
    (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))).trans
    (mul_le_mul (norm_evolvedReducedSectorStep_le sys hε ht 0 n)
      ((mul_le_mul (norm_castStateCLM_le (Nat.zero_add n).symm)
        (norm_correlatedSectorStateCLM_le μ F_env hF_env g hg_sym n) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul _)) (by positivity) (by positivity))

private lemma summable_tracerStep {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t)
    (h_sum : Summable fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) * (‖g n‖ * ‖F_env n‖)) :
    Summable fun n : ℕ ↦ (evolvedReducedSectorStep sys ε t 0 n).comp
      ((castStateCLM (Nat.zero_add n).symm).comp
        (correlatedSectorStateCLM μ F_env hF_env g hg_sym n)) :=
  Summable.of_norm_bounded h_sum (norm_tracerStep_le sys F_env hF_env g hg_sym hε ht)

/-- Linear tracer evolution operator `T(t) : StateSector Ω μ 0 →L[ℝ] StateSector Ω μ 0`. -/
def tracerEvolutionOp : StateSector Ω μ 0 →L[ℝ] StateSector Ω μ 0 :=
  ∑' n : ℕ, (evolvedReducedSectorStep sys ε t 0 n).comp
    ((castStateCLM (Nat.zero_add n).symm).comp (correlatedSectorStateCLM μ F_env hF_env g hg_sym n))

theorem tracerEvolutionOp_def :
    tracerEvolutionOp sys ε t F_env hF_env g hg_sym =
      ∑' n : ℕ, (evolvedReducedSectorStep sys ε t 0 n).comp
        ((castStateCLM (Nat.zero_add n).symm).comp
          (correlatedSectorStateCLM μ F_env hF_env g hg_sym n)) := by
  unfold tracerEvolutionOp; rfl

/-- Evaluation `tracerEvolutionOp ... F₁₀ = evolvedTracerState ... F₁₀` under summability. -/
theorem tracerEvolutionOp_apply {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t)
    (h_sum : Summable fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) * (‖g n‖ * ‖F_env n‖))
    (F₁₀ : StateSector Ω μ 0) :
    tracerEvolutionOp sys ε t F_env hF_env g hg_sym F₁₀ =
      evolvedTracerState sys ε t F₁₀ F_env hF_env g hg_sym := by
  rw [tracerEvolutionOp_def,
    clm_tsum_apply (summable_tracerStep sys F_env hF_env g hg_sym hε ht h_sum),
    evolvedTracerState_def, evolvedReducedSector_def]
  refine tsum_congr fun n ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    correlatedSectorStateCLM_apply, castStateCLM_apply]
  exact congrArg (evolvedReducedSectorStep sys ε t 0 n)
    ((by rintro _ _ rfl; rfl : ∀ {a b : ℕ} (h : a = b),
      h ▸ correlatedSectorState μ F_env hF_env g hg_sym F₁₀ a =
        correlatedSectorState μ F_env hF_env g hg_sym F₁₀ b) (Nat.zero_add n).symm)

/-- Operator norm bound `‖tracerEvolutionOp ...‖ ≤ ∑' n, 2 ^ (n + 1) * (‖g n‖ * ‖F_env n‖)`. -/
theorem norm_tracerEvolutionOp_le {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t)
    (h_sum : Summable fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) * (‖g n‖ * ‖F_env n‖)) :
    ‖tracerEvolutionOp sys ε t F_env hF_env g hg_sym‖ ≤
      ∑' n : ℕ, (2 : ℝ) ^ (n + 1) * (‖g n‖ * ‖F_env n‖) := by
  have hbd := norm_tracerStep_le sys F_env hF_env g hg_sym hε ht
  have hns : Summable fun n : ℕ ↦ ‖(evolvedReducedSectorStep sys ε t 0 n).comp
      ((castStateCLM (Nat.zero_add n).symm).comp
        (correlatedSectorStateCLM μ F_env hF_env g hg_sym n))‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd h_sum
  rw [tracerEvolutionOp_def]
  exact (norm_tsum_le_tsum_norm hns).trans (hns.tsum_le_tsum hbd h_sum)

/-- Perturbation operator `K(t) := ∑_{n ≥ 1} \widehat{\mathfrak{A}}_{1+n}(t, 0)`. -/
def tracerPerturbationOp : StateSector Ω μ 0 →L[ℝ] StateSector Ω μ 0 :=
  ∑' n : ℕ, scatteringCumulantOp sys ε t F_env hF_env g hg_sym 0 (n + 1)

theorem tracerPerturbationOp_def :
    tracerPerturbationOp sys ε t F_env hF_env g hg_sym =
      ∑' n : ℕ, scatteringCumulantOp sys ε t F_env hF_env g hg_sym 0 (n + 1) := by
  unfold tracerPerturbationOp; rfl

private lemma norm_scatteringCumulantOp_zero_succ_le {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t)
    (n : ℕ) :
    ‖scatteringCumulantOp sys ε t F_env hF_env g hg_sym 0 (n + 1)‖ ≤
      Real.exp (2 * |t| * max 0 sys.rateTracerBound) *
        ((2 : ℝ) ^ (n + 2) * ((fun m ↦ ‖g m‖ * ‖F_env m‖) (n + 1))) := by
  refine (norm_scatteringCumulantOp_le sys F_env hF_env g hg_sym hε ht 0 (n + 1)).trans_eq ?_
  congr 1; congr 1
  exact (by rintro _ _ rfl; rfl : ∀ {a b : ℕ}, a = b →
    (fun m ↦ ‖g m‖ * ‖F_env m‖) a = (fun m ↦ ‖g m‖ * ‖F_env m‖) b) (Nat.zero_add _)

/-- Factorization `T(t) = (1 + K(t)) * E₀(t)` when `F_{0+0}^0 = 1` a.e. and `g_{1+0} = 1`. -/
theorem tracerEvolutionOp_eq_one_add_mul {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t)
    (hF_env0 : (F_env 0 : (Fin 0 → Ω) → ℝ) =ᵐ[Measure.pi fun _ : Fin 0 ↦ μ] 1)
    (hg0 : ∀ x, g 0 x = 1)
    (h_sum : Summable fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) * (‖g n‖ * ‖F_env n‖)) :
    tracerEvolutionOp sys ε t F_env hF_env g hg_sym =
      (1 + tracerPerturbationOp sys ε t F_env hF_env g hg_sym) * tracerFreeSectorExp sys ε t := by
  have hT := summable_tracerStep sys F_env hF_env g hg_sym hε ht h_sum
  have hK : Summable fun n : ℕ ↦ scatteringCumulantOp sys ε t F_env hF_env g hg_sym 0 (n + 1) :=
    Summable.of_norm_bounded (((summable_nat_add_iff 1).2 h_sum).mul_left _)
      (norm_scatteringCumulantOp_zero_succ_le sys F_env hF_env g hg_sym hε ht)
  have h0 : (evolvedReducedSectorStep sys ε t 0 0).comp ((castStateCLM (Nat.zero_add 0).symm).comp
      (correlatedSectorStateCLM μ F_env hF_env g hg_sym 0)) = tracerFreeSectorExp sys ε t := by
    ext1 f; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      correlatedSectorStateCLM_apply, castStateCLM_apply]
    change (evolvedReducedSectorStep sys ε t 0 0)
      (correlatedSectorState μ F_env hF_env g hg_sym f 0) = tracerFreeSectorExp sys ε t f
    rw [evolvedReducedSectorStep_zero_eq,
      correlatedSectorState_zero μ F_env hF_env g hg_sym f hF_env0 hg0]; rfl
  have htail : (tracerPerturbationOp sys ε t F_env hF_env g hg_sym).comp
      (tracerFreeSectorExp sys ε t) = ∑' n : ℕ, (evolvedReducedSectorStep sys ε t 0 (n + 1)).comp
        ((castStateCLM (Nat.zero_add (n + 1)).symm).comp
          (correlatedSectorStateCLM μ F_env hF_env g hg_sym (n + 1))) := by
    have hstep_sum : Summable fun n : ℕ ↦ (evolvedReducedSectorStep sys ε t 0 (n + 1)).comp
        ((castStateCLM (Nat.zero_add (n + 1)).symm).comp
          (correlatedSectorStateCLM μ F_env hF_env g hg_sym (n + 1))) :=
      (summable_nat_add_iff 1).2 hT
    ext1 f
    rw [ContinuousLinearMap.comp_apply, tracerPerturbationOp_def, clm_tsum_apply hK,
      clm_tsum_apply hstep_sum]
    refine tsum_congr fun n ↦ ?_
    rw [scatteringCumulantOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply
        (tracerFreeSectorExp sys ε (-t)),
      ← tracerFreeSectorExp_add, neg_add_cancel, tracerFreeSectorExp_zero,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      correlatedSectorStateCLM_apply, castStateCLM_apply]
    exact congrArg (evolvedReducedSectorStep sys ε t 0 (n + 1))
      ((by rintro _ _ rfl; rfl : ∀ {a b : ℕ} (h : a = b),
        correlatedSectorState μ F_env hF_env g hg_sym f a =
          h ▸ correlatedSectorState μ F_env hF_env g hg_sym f b) (Nat.zero_add (n + 1)))
  rw [tracerEvolutionOp_def, hT.tsum_eq_zero_add, h0, add_mul, one_mul,
    ContinuousLinearMap.mul_def, htail]

/-- Operator norm bound for `tracerPerturbationOp`. -/
theorem norm_tracerPerturbationOp_le {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t)
    (h_sum : Summable fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) * (‖g n‖ * ‖F_env n‖)) :
    ‖tracerPerturbationOp sys ε t F_env hF_env g hg_sym‖ ≤
      Real.exp (2 * |t| * max 0 sys.rateTracerBound) *
        ∑' n : ℕ, (2 : ℝ) ^ (n + 2) * ((fun m ↦ ‖g m‖ * ‖F_env m‖) (n + 1)) := by
  have hshift := ((summable_nat_add_iff 1).2 h_sum).mul_left
    (Real.exp (2 * |t| * max 0 sys.rateTracerBound))
  have hbd := norm_scatteringCumulantOp_zero_succ_le sys F_env hF_env g hg_sym hε ht
  have hns : Summable fun n : ℕ ↦ ‖scatteringCumulantOp sys ε t F_env hF_env g hg_sym 0 (n + 1)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd hshift
  rw [tracerPerturbationOp_def, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hns).trans (hns.tsum_le_tsum hbd hshift)

/-- Sufficient small-correlation / short-time condition guaranteeing `‖K(t)‖ < 1`. -/
theorem norm_tracerPerturbationOp_lt_one {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t)
    (h_sum : Summable fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) * (‖g n‖ * ‖F_env n‖))
    (hlt : Real.exp (2 * |t| * max 0 sys.rateTracerBound) *
      ∑' n : ℕ, (2 : ℝ) ^ (n + 2) * ((fun m ↦ ‖g m‖ * ‖F_env m‖) (n + 1)) < 1) :
    ‖tracerPerturbationOp sys ε t F_env hF_env g hg_sym‖ < 1 :=
  (norm_tracerPerturbationOp_le sys F_env hF_env g hg_sym hε ht h_sum).trans_lt hlt

/-- Open-system Neumann inverse `T(t)⁻¹ := E₀(-t) ∘ ∑_{k=0}^∞ (-K(t))^k` when `‖K(t)‖ < 1`. -/
def invTracerEvolutionOp (hK : ‖tracerPerturbationOp sys ε t F_env hF_env g hg_sym‖ < 1) :
    StateSector Ω μ 0 →L[ℝ] StateSector Ω μ 0 :=
  let K := tracerPerturbationOp sys ε t F_env hF_env g hg_sym
  let u : (StateSector Ω μ 0 →L[ℝ] StateSector Ω μ 0)ˣ :=
    ⟨1 + K, ∑' k : ℕ, (-K) ^ k,
      by simpa only [sub_neg_eq_add] using mul_neg_geom_series (-K) (by rwa [norm_neg]),
      by simpa only [sub_neg_eq_add] using geom_series_mul_neg (-K) (by rwa [norm_neg])⟩
  (tracerFreeSectorExp sys ε (-t)).comp (u⁻¹ : (StateSector Ω μ 0 →L[ℝ] StateSector Ω μ 0)ˣ).val

theorem invTracerEvolutionOp_def (hK : ‖tracerPerturbationOp sys ε t F_env hF_env g hg_sym‖ < 1) :
    invTracerEvolutionOp sys ε t F_env hF_env g hg_sym hK =
      (tracerFreeSectorExp sys ε (-t)).comp
        (∑' k : ℕ, (-(tracerPerturbationOp sys ε t F_env hF_env g hg_sym)) ^ k) := by
  unfold invTracerEvolutionOp; rfl

/-- Left operator inverse identity `T(t)⁻¹ * T(t) = 1`. -/
theorem invTracerEvolutionOp_mul_tracerEvolutionOp {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t)
    (hF_env0 : (F_env 0 : (Fin 0 → Ω) → ℝ) =ᵐ[Measure.pi fun _ : Fin 0 ↦ μ] 1)
    (hg0 : ∀ x, g 0 x = 1) (h_sum : Summable fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) * (‖g n‖ * ‖F_env n‖))
    (hK : ‖tracerPerturbationOp sys ε t F_env hF_env g hg_sym‖ < 1) :
    (invTracerEvolutionOp sys ε t F_env hF_env g hg_sym hK).comp
        (tracerEvolutionOp sys ε t F_env hF_env g hg_sym) =
      ContinuousLinearMap.id ℝ (StateSector Ω μ 0) := by
  let K := tracerPerturbationOp sys ε t F_env hF_env g hg_sym
  have hgeom : (∑' k : ℕ, (-K) ^ k) * (1 + K) = 1 := by
    simpa only [sub_neg_eq_add] using geom_series_mul_neg (-K) (by rwa [norm_neg])
  rw [invTracerEvolutionOp_def,
    tracerEvolutionOp_eq_one_add_mul sys F_env hF_env g hg_sym hε ht hF_env0 hg0 h_sum]
  change tracerFreeSectorExp sys ε (-t) *
    ((∑' k : ℕ, (-K) ^ k) * ((1 + K) * tracerFreeSectorExp sys ε t)) = _
  rw [← mul_assoc (∑' k : ℕ, (-K) ^ k), hgeom, one_mul, ContinuousLinearMap.mul_def,
    ← tracerFreeSectorExp_add, neg_add_cancel, tracerFreeSectorExp_zero]

/-- Right operator inverse identity `T(t) * T(t)⁻¹ = 1`. -/
theorem tracerEvolutionOp_mul_invTracerEvolutionOp {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t)
    (hF_env0 : (F_env 0 : (Fin 0 → Ω) → ℝ) =ᵐ[Measure.pi fun _ : Fin 0 ↦ μ] 1)
    (hg0 : ∀ x, g 0 x = 1) (h_sum : Summable fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) * (‖g n‖ * ‖F_env n‖))
    (hK : ‖tracerPerturbationOp sys ε t F_env hF_env g hg_sym‖ < 1) :
    (tracerEvolutionOp sys ε t F_env hF_env g hg_sym).comp
        (invTracerEvolutionOp sys ε t F_env hF_env g hg_sym hK) =
      ContinuousLinearMap.id ℝ (StateSector Ω μ 0) := by
  let K := tracerPerturbationOp sys ε t F_env hF_env g hg_sym
  have hgeom : (1 + K) * (∑' k : ℕ, (-K) ^ k) = 1 := by
    simpa only [sub_neg_eq_add] using mul_neg_geom_series (-K) (by rwa [norm_neg])
  rw [invTracerEvolutionOp_def,
    tracerEvolutionOp_eq_one_add_mul sys F_env hF_env g hg_sym hε ht hF_env0 hg0 h_sum]
  change ((1 + K) * tracerFreeSectorExp sys ε t) *
    (tracerFreeSectorExp sys ε (-t) * ∑' k : ℕ, (-K) ^ k) = _
  rw [mul_assoc (1 + K), ← mul_assoc (tracerFreeSectorExp sys ε t),
    show tracerFreeSectorExp sys ε t * tracerFreeSectorExp sys ε (-t) =
      (tracerFreeSectorExp sys ε t).comp (tracerFreeSectorExp sys ε (-t)) from rfl,
    ← tracerFreeSectorExp_add, add_neg_cancel, tracerFreeSectorExp_zero,
    ← ContinuousLinearMap.one_def, one_mul, hgeom, ContinuousLinearMap.one_def]

/-- Left inversion identity `T(t)⁻¹ (T(t) F₁₀) = F₁₀`. -/
theorem invTracerEvolutionOp_tracerEvolutionOp {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t)
    (hF_env0 : (F_env 0 : (Fin 0 → Ω) → ℝ) =ᵐ[Measure.pi fun _ : Fin 0 ↦ μ] 1)
    (hg0 : ∀ x, g 0 x = 1) (h_sum : Summable fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) * (‖g n‖ * ‖F_env n‖))
    (hK : ‖tracerPerturbationOp sys ε t F_env hF_env g hg_sym‖ < 1) (F₁₀ : StateSector Ω μ 0) :
    invTracerEvolutionOp sys ε t F_env hF_env g hg_sym hK
      (tracerEvolutionOp sys ε t F_env hF_env g hg_sym F₁₀) = F₁₀ :=
  DFunLike.congr_fun (invTracerEvolutionOp_mul_tracerEvolutionOp sys F_env hF_env g hg_sym
    hε ht hF_env0 hg0 h_sum hK) F₁₀

/-- Right inversion identity `T(t) (T(t)⁻¹ ψ) = ψ`. -/
theorem tracerEvolutionOp_invTracerEvolutionOp {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t)
    (hF_env0 : (F_env 0 : (Fin 0 → Ω) → ℝ) =ᵐ[Measure.pi fun _ : Fin 0 ↦ μ] 1)
    (hg0 : ∀ x, g 0 x = 1) (h_sum : Summable fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) * (‖g n‖ * ‖F_env n‖))
    (hK : ‖tracerPerturbationOp sys ε t F_env hF_env g hg_sym‖ < 1) (ψ : StateSector Ω μ 0) :
    tracerEvolutionOp sys ε t F_env hF_env g hg_sym
      (invTracerEvolutionOp sys ε t F_env hF_env g hg_sym hK ψ) = ψ :=
  DFunLike.congr_fun (tracerEvolutionOp_mul_invTracerEvolutionOp sys F_env hF_env g hg_sym
    hε ht hF_env0 hg0 h_sum hK) ψ

/-- Operator norm bound `‖T(t)⁻¹‖ ≤ exp(2|t| max 0 a^{[◇]}_*) * (1 - ‖K(t)‖)⁻¹`. -/
theorem norm_invTracerEvolutionOp_le {ε t : ℝ}
    (hK : ‖tracerPerturbationOp sys ε t F_env hF_env g hg_sym‖ < 1) :
    ‖invTracerEvolutionOp sys ε t F_env hF_env g hg_sym hK‖ ≤
      Real.exp (2 * |t| * max 0 sys.rateTracerBound) *
        (1 - ‖tracerPerturbationOp sys ε t F_env hF_env g hg_sym‖)⁻¹ := by
  let K := tracerPerturbationOp sys ε t F_env hF_env g hg_sym
  have hgeom_le : ‖∑' k : ℕ, (-K) ^ k‖ ≤ (1 - ‖K‖)⁻¹ := by
    have h1 := tsum_geometric_le_of_norm_lt_one (-K) (by rwa [norm_neg])
    rw [norm_neg] at h1
    have hnorm1 : ‖(1 : StateSector Ω μ 0 →L[ℝ] StateSector Ω μ 0)‖ ≤ 1 := by
      rw [ContinuousLinearMap.one_def]; exact ContinuousLinearMap.norm_id_le
    linarith
  have hexp_le : ‖tracerFreeSectorExp sys ε (-t)‖ ≤
      Real.exp (2 * |t| * max 0 sys.rateTracerBound) := by
    simpa [abs_neg] using norm_tracerFreeSectorExp_le sys ε (-t)
  rw [invTracerEvolutionOp_def]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hexp_le hgeom_le (norm_nonneg _) (Real.exp_nonneg _))

/-- Reduced correlation functional `F_{1+s}(t | ψ) ∈ StateSector Ω μ s`
(repaired `\label{f}`). -/
def correlationFunctional (hK : ‖tracerPerturbationOp sys ε t F_env hF_env g hg_sym‖ < 1)
    (s : ℕ) (ψ : StateSector Ω μ 0) : StateSector Ω μ s :=
  evolvedReducedSector sys ε t
    (correlatedSectorState μ F_env hF_env g hg_sym
      (invTracerEvolutionOp sys ε t F_env hF_env g hg_sym hK ψ)) s

/-- Evaluating `F_{1+s}(t | ·)` at `evolvedTracerState` recovers `F_{1+s}(t)`. -/
theorem correlationFunctional_evolvedTracerState {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t)
    (F₁₀ : StateSector Ω μ 0)
    (hF_env0 : (F_env 0 : (Fin 0 → Ω) → ℝ) =ᵐ[Measure.pi fun _ : Fin 0 ↦ μ] 1)
    (hg0 : ∀ x, g 0 x = 1) (h_sum : Summable fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) * (‖g n‖ * ‖F_env n‖))
    (hK : ‖tracerPerturbationOp sys ε t F_env hF_env g hg_sym‖ < 1) (s : ℕ) :
    correlationFunctional sys ε t F_env hF_env g hg_sym hK s
        (evolvedTracerState sys ε t F₁₀ F_env hF_env g hg_sym) =
      evolvedReducedSector sys ε t (correlatedSectorState μ F_env hF_env g hg_sym F₁₀) s := by
  rw [correlationFunctional, ← tracerEvolutionOp_apply sys F_env hF_env g hg_sym hε ht h_sum F₁₀,
    invTracerEvolutionOp_tracerEvolutionOp sys F_env hF_env g hg_sym hε ht hF_env0 hg0 h_sum hK]

/-- Open-system Neumann / scattering-cumulant series expansion of `correlationFunctional`
(repaired `\label{skrrc}`, `main.tex:685-696`). -/
theorem correlationFunctional_eq_neumann_tsum
    (hK : ‖tracerPerturbationOp sys ε t F_env hF_env g hg_sym‖ < 1)
    (s : ℕ) (ψ : StateSector Ω μ 0) :
    correlationFunctional sys ε t F_env hF_env g hg_sym hK s ψ =
      ∑' n : ℕ, scatteringCumulantOp sys ε t F_env hF_env g hg_sym s n
        (∑' k : ℕ, ((-(tracerPerturbationOp sys ε t F_env hF_env g hg_sym)) ^ k) ψ) := by
  have hgeom : Summable fun k : ℕ ↦
      (-(tracerPerturbationOp sys ε t F_env hF_env g hg_sym)) ^ k :=
    summable_geometric_of_norm_lt_one (by rwa [norm_neg])
  rw [correlationFunctional, evolvedReducedSector_def]
  refine tsum_congr fun n ↦ ?_
  rw [scatteringCumulantOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    correlatedSectorStateCLM_apply, invTracerEvolutionOp_def, ContinuousLinearMap.comp_apply,
    clm_tsum_apply hgeom ψ]

/-- Sector `L^1_{1+s}` norm convergence estimate for `correlationFunctional`. -/
theorem norm_correlationFunctional_le {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t)
    (h_sum : Summable fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) * (‖g n‖ * ‖F_env n‖))
    (hK : ‖tracerPerturbationOp sys ε t F_env hF_env g hg_sym‖ < 1)
    (s : ℕ) (ψ : StateSector Ω μ 0) :
    ‖correlationFunctional sys ε t F_env hF_env g hg_sym hK s ψ‖ ≤
      ((2 : ℝ)⁻¹ ^ s * ∑' m : ℕ, (2 : ℝ) ^ (m + 1) * (‖g m‖ * ‖F_env m‖)) *
        (Real.exp (2 * |t| * max 0 sys.rateTracerBound) *
          (1 - ‖tracerPerturbationOp sys ε t F_env hF_env g hg_sym‖)⁻¹ * ‖ψ‖) := by
  let psi0 := invTracerEvolutionOp sys ε t F_env hF_env g hg_sym hK ψ
  have hshift := summable_shift_two h_sum s
  have hF_bd : ∀ n, (2 : ℝ) ^ (n + 1) * ‖correlatedSectorState μ F_env hF_env g hg_sym psi0
      (s + n)‖ ≤ (2 : ℝ) ^ (n + 1) * (‖g (s + n)‖ * ‖F_env (s + n)‖) * ‖psi0‖ := fun n ↦
    (mul_le_mul_of_nonneg_left (norm_correlatedSectorState_le μ F_env hF_env g hg_sym psi0 (s + n))
      (by positivity)).trans_eq (by ring)
  have hF_sum : Summable fun n : ℕ ↦
      (2 : ℝ) ^ (n + 1) * ‖correlatedSectorState μ F_env hF_env g hg_sym psi0 (s + n)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hF_bd (hshift.mul_right ‖psi0‖)
  have hpsi0 : ‖psi0‖ ≤ Real.exp (2 * |t| * max 0 sys.rateTracerBound) *
      (1 - ‖tracerPerturbationOp sys ε t F_env hF_env g hg_sym‖)⁻¹ * ‖ψ‖ :=
    ((invTracerEvolutionOp sys ε t F_env hF_env g hg_sym hK).le_opNorm ψ).trans
      (mul_le_mul_of_nonneg_right
        (norm_invTracerEvolutionOp_le sys F_env hF_env g hg_sym hK) (norm_nonneg ψ))
  have htsum_shift : (∑' n : ℕ, (2 : ℝ) ^ (n + 1) * (‖g (s + n)‖ * ‖F_env (s + n)‖)) ≤
      (2 : ℝ)⁻¹ ^ s * ∑' m : ℕ, (2 : ℝ) ^ (m + 1) * (‖g m‖ * ‖F_env m‖) := by
    have heq : (fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) * (‖g (s + n)‖ * ‖F_env (s + n)‖)) =
        fun n ↦ (2 : ℝ)⁻¹ ^ s * ((2 : ℝ) ^ (n + s + 1) * (‖g (n + s)‖ * ‖F_env (n + s)‖)) := by
      ext n; rw [inv_pow, Nat.add_comm s n, show n + s + 1 = s + (n + 1) by omega,
        pow_add (2 : ℝ) s (n + 1)]; field_simp [(by positivity : (2 : ℝ) ^ s ≠ 0)]
    rw [heq, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (((summable_nat_add_iff s).2 h_sum).tsum_le_tsum_of_inj
      (fun n ↦ n + s) (fun _ _ h ↦ Nat.add_right_cancel h) (fun _ _ ↦ by positivity)
      (fun _ ↦ le_rfl) h_sum) (by positivity)
  exact (norm_evolvedReducedSector_le sys hε ht _ s hF_sum).trans
    ((hF_sum.tsum_le_tsum hF_bd (hshift.mul_right ‖psi0‖)).trans_eq tsum_mul_right |>.trans
      (mul_le_mul htsum_shift hpsi0 (norm_nonneg _) (by positivity)))

end NeumannInversion

end CorrelationFunctionals

end

end Papers.arxiv_2412_09137
