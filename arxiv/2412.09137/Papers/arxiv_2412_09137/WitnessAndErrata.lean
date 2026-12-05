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
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Intended-Domain Non-Vacuity Witness and Source Discrepancy Counterexamples

This module provides:
1. A non-trivial, non-degenerate intended-domain instantiation (`EntityState (Fin 2) ℝ` with
   product measure `entityMeasure ((volume : Measure ℝ).restrict (Set.Ioo 0 1))`, nontrivial
   `TwoBodyOpenSystem` with species- and interaction-dependent rates/kernels, positive `ε`, nonzero
   non-factorized correlated initial data, and an `s`-ary test observable) witnessing all joint
   hypotheses of **Lemma 1**, **Theorem 1**, **Lemma 2**, the correlation duality identity
   `\label{w}`, and **Theorem 2** simultaneously.
2. Genuine-carrier compiling counterexamples documenting the source discrepancies in
`arXiv:2412.09137`:
   - `erratum_F1t_dimensional_mismatch`: `\label{F_1(t)}` (`main.tex:665-671`) integrates over
     `d\mathbf{u}` as well as `d\mathbf{u}_1 \cdots d\mathbf{u}_n`, collapsing a sector density in
     `L^1_{1+0}` to a constant scalar.
   - `erratum_scacu_missing_env_and_neumann`: `\label{scacu}` / `\label{rrrls}` / `\label{skrrc}`
     (`main.tex:685-719`) omit the initial environment marginals `F_{0+s+n}^0` (already differing
     by a factor of `16` at `t = 0, s = 1` on `witnessSystem`) and omit the open-system Neumann
     inversion `(1 + K(t))⁻¹` in `T(t)⁻¹` (`K(t) ≠ 0` and `T(t) ≠ E₀(t)` for small `t > 0`, with
     `‖K(t)‖ < 1` and `T(t)⁻¹ ≠ E₀(-t)`).
   - `erratum_avmar12_missing_tracer_integral`: `\label{avmar-12}` (`main.tex:735-740`) prints the
     integration domain `(\mathcal{J} \times \mathcal{U})^s` instead of
     `(\mathcal{J} \times \mathcal{U})^{1+s}` for an integral over `1 + s` variables
     `d\mathbf{u}\, d\mathbf{u}_1 \cdots d\mathbf{u}_s`.
   - `erratum_convergence_exponential_threshold` (in
     `Papers.arxiv_2412_09137.ConvergenceErratum`): refutes the printed exponential threshold
     and unrestricted `t ∈ ℝ` convergence claims in `main.tex:721-722, 780-782, 811-817`.
   - `erratum_additive_leading_zero`: `main.tex:509-511` prints `B^{(1)}(0) = (0, O_{1+0}(u),
     O_{0+1}(u_1), 0, ...)` with a spurious leading `0`, falsifying `\label{af}` and
     `\label{avmar-11}` at `t = 0`.

## Formalization Notes

All counterexamples target the compiled LaTeX of V. I. Gerasimenko, `arXiv:2412.09137`
(`main.tex`), as detailed in `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory NormedSpace Topology
open scoped ENNReal Finset NNReal Nat

namespace Papers.arxiv_2412_09137

noncomputable section

/-! ### Non-Degenerate Intended-Domain Witness (`EntityState (Fin 2) ℝ`, `M = 2`) -/

section Witness

private abbrev WitnessOmega : Type := EntityState (Fin 2) ℝ

private def witnessNu : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)

private def witnessMu : Measure WitnessOmega := entityMeasure (𝓙 := Fin 2) witnessNu

private lemma witnessNu_univ : witnessNu Set.univ = 1 := by
  rw [witnessNu, Measure.restrict_apply_univ, Real.volume_Ioo]
  simp

private instance instIsFiniteMeasureWitnessNu : IsFiniteMeasure witnessNu :=
  ⟨by rw [witnessNu_univ]; exact ENNReal.one_lt_top⟩

private lemma witnessMu_univ : witnessMu Set.univ = 2 := by
  rw [witnessMu, entityMeasure_def]
  have hprod : ((Measure.count : Measure (Fin 2)).prod witnessNu) Set.univ =
      (Measure.count (Set.univ : Set (Fin 2))) * witnessNu Set.univ := by
    rw [← Set.univ_prod_univ]
    exact Measure.prod_prod (Set.univ : Set (Fin 2)) (Set.univ : Set ℝ)
  rw [hprod, Measure.count_univ, witnessNu_univ, mul_one]
  norm_num

private instance instIsFiniteMeasureWitnessMu : IsFiniteMeasure witnessMu :=
  ⟨by rw [witnessMu_univ]; norm_num⟩

private lemma integral_witnessNu_const (c : ℝ) :
    ∫ _ : ℝ, c ∂witnessNu = c := by
  rw [integral_const, smul_eq_mul, Measure.real_def, witnessNu_univ, ENNReal.toReal_one, one_mul]

private lemma measurable_eq_fin2 {X : Type*} [MeasurableSpace X] {f g : X → Fin 2}
    (hf : Measurable f) (hg : Measurable g) : MeasurableSet {x | f x = g x} := by
  have hm : Measurable fun x ↦ (f x, g x) := hf.prodMk hg
  exact hm (MeasurableSet.of_discrete (s := {p : Fin 2 × Fin 2 | p.1 = p.2}))

private lemma integral_witnessMu_of_fst_const (f : WitnessOmega → ℝ)
    (hf : ∀ j v, f (j, v) = f (j, 0)) (hint : Integrable f witnessMu) :
    ∫ p : WitnessOmega, f p ∂witnessMu = f (0, 0) + f (1, 0) := by
  rw [witnessMu, entityMeasure_def] at hint ⊢
  rw [integral_prod _ hint]
  simp_rw [integral_congr_ae (Eventually.of_forall fun v ↦ hf _ v), integral_witnessNu_const]
  rw [integral_count, Fin.sum_univ_two]

private def witnessRateTracer (x : WitnessOmega) : ℝ :=
  if x.1 = 0 then (1 / 4 : ℝ) else (1 / 2 : ℝ)

private def witnessKernelTracer (v _ : WitnessOmega) : ℝ :=
  if v.1 = 0 then (3 / 4 : ℝ) else (1 / 4 : ℝ)

private def witnessRateEnv1 (x : WitnessOmega) : ℝ :=
  if x.1 = 0 then (1 / 3 : ℝ) else (1 / 6 : ℝ)

private def witnessKernelEnv1 (v _ : WitnessOmega) : ℝ :=
  if v.1 = 0 then (2 / 3 : ℝ) else (1 / 3 : ℝ)

private def witnessRateEnv2 (_ _ : WitnessOmega) : ℝ := 1 / 5

private def witnessKernelEnv2 (v _ _ : WitnessOmega) : ℝ :=
  if v.1 = 0 then (1 / 2 : ℝ) else (1 / 2 : ℝ)

private def witnessRateInt (u u₁ : WitnessOmega) : ℝ :=
  if u.1 = u₁.1 then (1 / 2 : ℝ) else (1 / 4 : ℝ)

private def witnessKernelInt (v _ u₁ : WitnessOmega) : ℝ :=
  if u₁.1 = 0 then (if v.1 = 0 then (3 / 5 : ℝ) else (2 / 5 : ℝ))
  else (if v.1 = 0 then (2 / 5 : ℝ) else (3 / 5 : ℝ))

private def witnessSystem : TwoBodyOpenSystem WitnessOmega witnessMu where
  rateTracer := witnessRateTracer
  rateTracerBound := 1 / 2
  kernelTracer := witnessKernelTracer
  measurable_rateTracer :=
    Measurable.ite (measurable_fst (MeasurableSet.singleton (0 : Fin 2)))
      measurable_const measurable_const
  rateTracer_nonneg u := by dsimp [witnessRateTracer]; split_ifs <;> norm_num
  rateTracer_le u := by dsimp [witnessRateTracer]; split_ifs <;> norm_num
  measurable_kernelTracer :=
    Measurable.ite ((measurable_fst.comp measurable_fst) (MeasurableSet.singleton (0 : Fin 2)))
      measurable_const measurable_const
  kernelTracer_nonneg v u := by dsimp [witnessKernelTracer]; split_ifs <;> norm_num
  integral_kernelTracer u := by
    rw [integral_witnessMu_of_fst_const _ (fun _ _ ↦ rfl)]
    · dsimp [witnessKernelTracer]; norm_num
    · refine Integrable.of_bound (Measurable.ite
        (measurable_fst (MeasurableSet.singleton (0 : Fin 2)))
        measurable_const measurable_const).aestronglyMeasurable 1
        (Eventually.of_forall fun v ↦ ?_)
      dsimp [witnessKernelTracer]; split_ifs <;> norm_num
  rateEnv1 := witnessRateEnv1
  rateEnv1Bound := 1 / 3
  kernelEnv1 := witnessKernelEnv1
  measurable_rateEnv1 :=
    Measurable.ite (measurable_fst (MeasurableSet.singleton (0 : Fin 2)))
      measurable_const measurable_const
  rateEnv1_nonneg u := by dsimp [witnessRateEnv1]; split_ifs <;> norm_num
  rateEnv1_le u := by dsimp [witnessRateEnv1]; split_ifs <;> norm_num
  measurable_kernelEnv1 :=
    Measurable.ite ((measurable_fst.comp measurable_fst) (MeasurableSet.singleton (0 : Fin 2)))
      measurable_const measurable_const
  kernelEnv1_nonneg v u := by dsimp [witnessKernelEnv1]; split_ifs <;> norm_num
  integral_kernelEnv1 u := by
    rw [integral_witnessMu_of_fst_const _ (fun _ _ ↦ rfl)]
    · dsimp [witnessKernelEnv1]; norm_num
    · refine Integrable.of_bound (Measurable.ite
        (measurable_fst (MeasurableSet.singleton (0 : Fin 2)))
        measurable_const measurable_const).aestronglyMeasurable 1
        (Eventually.of_forall fun v ↦ ?_)
      dsimp [witnessKernelEnv1]; split_ifs <;> norm_num
  rateEnv2 := witnessRateEnv2
  rateEnv2Bound := 1 / 5
  kernelEnv2 := witnessKernelEnv2
  measurable_rateEnv2 := measurable_const
  rateEnv2_nonneg _ _ := by norm_num [witnessRateEnv2]
  rateEnv2_le _ _ := by norm_num [witnessRateEnv2]
  measurable_kernelEnv2 :=
    Measurable.ite ((measurable_fst.comp measurable_fst) (MeasurableSet.singleton (0 : Fin 2)))
      measurable_const measurable_const
  kernelEnv2_nonneg v _ _ := by dsimp [witnessKernelEnv2]; split_ifs <;> norm_num
  integral_kernelEnv2 u₁ u₂ := by
    rw [integral_witnessMu_of_fst_const _ (fun _ _ ↦ rfl)]
    · dsimp [witnessKernelEnv2]; norm_num
    · refine Integrable.of_bound (Measurable.ite
        (measurable_fst (MeasurableSet.singleton (0 : Fin 2)))
        measurable_const measurable_const).aestronglyMeasurable 1
        (Eventually.of_forall fun v ↦ ?_)
      dsimp [witnessKernelEnv2]; split_ifs <;> norm_num
  rateInt := witnessRateInt
  rateIntBound := 1 / 2
  kernelInt := witnessKernelInt
  measurable_rateInt :=
    Measurable.ite (measurable_eq_fin2 (measurable_fst.comp measurable_fst)
      (measurable_fst.comp measurable_snd)) measurable_const measurable_const
  rateInt_nonneg u₁ u₂ := by dsimp [witnessRateInt]; split_ifs <;> norm_num
  rateInt_le u₁ u₂ := by dsimp [witnessRateInt]; split_ifs <;> norm_num
  measurable_kernelInt := by
    refine Measurable.ite ((measurable_fst.comp (measurable_snd.comp measurable_snd))
      (MeasurableSet.singleton (0 : Fin 2))) ?_ ?_ <;>
    exact Measurable.ite
      ((measurable_fst.comp measurable_fst) (MeasurableSet.singleton (0 : Fin 2)))
      measurable_const measurable_const
  kernelInt_nonneg v u u₁ := by dsimp [witnessKernelInt]; split_ifs <;> norm_num
  integral_kernelInt u u₁ := by
    rw [integral_witnessMu_of_fst_const _ (fun _ _ ↦ rfl)]
    · dsimp [witnessKernelInt]; split_ifs <;> norm_num
    · refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun v ↦ ?_)
      · refine (Measurable.ite (by by_cases hu : u₁.1 = 0 <;> simp [hu]) ?_ ?_).aestronglyMeasurable
        · exact Measurable.ite (measurable_fst (MeasurableSet.singleton (0 : Fin 2)))
            measurable_const measurable_const
        · exact Measurable.ite (measurable_fst (MeasurableSet.singleton (0 : Fin 2)))
            measurable_const measurable_const
      · dsimp [witnessKernelInt]; split_ifs <;> norm_num

private lemma measurable_witnessF10Fn :
    Measurable (fun x : Config WitnessOmega 0 ↦
      if x.1.1 = 0 then (3 / 4 : ℝ) else (1 / 4 : ℝ)) :=
  Measurable.ite ((measurable_fst.comp measurable_fst) (MeasurableSet.singleton (0 : Fin 2)))
    measurable_const measurable_const

private lemma integrable_witnessF10Fn :
    Integrable (fun x : Config WitnessOmega 0 ↦
      if x.1.1 = 0 then (3 / 4 : ℝ) else (1 / 4 : ℝ)) (configMeasure witnessMu 0) :=
  Integrable.of_bound measurable_witnessF10Fn.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by split_ifs <;> norm_num)

private def witnessF10 : StateSector WitnessOmega witnessMu 0 :=
  StateSector.ofIntegrable
    (fun x : Config WitnessOmega 0 ↦ if x.1.1 = 0 then (3 / 4 : ℝ) else (1 / 4 : ℝ))
    integrable_witnessF10Fn (isEnvSymmetric_zero_sector _)

private lemma integral_witnessF10_eq_one :
    ∫ x : Config WitnessOmega 0, (witnessF10.1 : Config WitnessOmega 0 → ℝ) x
      ∂(configMeasure witnessMu 0) = 1 := by
  have hcoe := StateSector.coeFn_ofIntegrable
    (fun x : Config WitnessOmega 0 ↦ if x.1.1 = 0 then (3 / 4 : ℝ) else (1 / 4 : ℝ))
    integrable_witnessF10Fn (isEnvSymmetric_zero_sector _)
  change ∫ x : Config WitnessOmega 0, ((StateSector.ofIntegrable _ integrable_witnessF10Fn
      (isEnvSymmetric_zero_sector _)).1 : Config WitnessOmega 0 → ℝ) x
      ∂(configMeasure witnessMu 0) = 1
  have hint_prod : Integrable (fun x : Config WitnessOmega 0 ↦
      if x.1.1 = 0 then (3 / 4 : ℝ) else (1 / 4 : ℝ))
      (witnessMu.prod (Measure.pi fun _ : Fin 0 ↦ witnessMu)) := by
    rw [← configMeasure_def]; exact integrable_witnessF10Fn
  rw [integral_congr_ae hcoe, configMeasure_def, integral_prod_symm _ hint_prod]
  have hpi : (Measure.pi fun _ : Fin 0 ↦ witnessMu) Set.univ = 1 := by
    rw [Measure.pi_univ]; simp only [Finset.univ_eq_empty, Finset.prod_empty]
  have hint_u : Integrable (fun u : WitnessOmega ↦
      if u.1 = 0 then (3 / 4 : ℝ) else (1 / 4 : ℝ)) witnessMu :=
    Integrable.of_bound (Measurable.ite (measurable_fst (MeasurableSet.singleton (0 : Fin 2)))
      measurable_const measurable_const).aestronglyMeasurable 1
      (Eventually.of_forall fun _ ↦ by split_ifs <;> norm_num)
  have hinner : ∀ _ : Fin 0 → WitnessOmega,
      (∫ x : WitnessOmega, (if x.1 = 0 then (3 / 4 : ℝ) else (1 / 4 : ℝ)) ∂witnessMu) = 1 :=
    fun _ ↦ by
      rw [integral_witnessMu_of_fst_const _ (fun _ _ ↦ rfl) hint_u]; norm_num
  have hinner_eq : (fun y : Fin 0 → WitnessOmega ↦
      ∫ x : WitnessOmega, (if (x, y).1.1 = 0 then (3 / 4 : ℝ) else (1 / 4 : ℝ)) ∂witnessMu) =
      fun _ ↦ (1 : ℝ) := funext hinner
  rw [hinner_eq, integral_const, smul_eq_mul, Measure.real_def, hpi, ENNReal.toReal_one, one_mul]

private lemma witnessF10_ne_zero : witnessF10 ≠ 0 := by
  intro h0
  have hint : ∫ x : Config WitnessOmega 0, (witnessF10.1 : Config WitnessOmega 0 → ℝ) x
      ∂(configMeasure witnessMu 0) = 0 := by
    have hae : (witnessF10.1 : Config WitnessOmega 0 → ℝ) =ᵐ[configMeasure witnessMu 0] 0 := by
      rw [h0]; exact Lp.coeFn_zero ℝ 1 _
    exact integral_eq_zero_of_ae hae
  linarith [integral_witnessF10_eq_one]

private def witnessFenv : ∀ n : ℕ, Lp ℝ 1 (Measure.pi fun _ : Fin n ↦ witnessMu)
  | 0 => Lp.const 1 (Measure.pi fun _ : Fin 0 ↦ witnessMu) (1 : ℝ)
  | 1 => Lp.const 1 (Measure.pi fun _ : Fin 1 ↦ witnessMu) (1 / 16 : ℝ)
  | _ + 2 => 0

private lemma constFenv_sym (c : ℝ) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ)
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ WitnessOmega) σ.symm)
      (measurePreserving_piCongrLeft (fun _ : Fin n ↦ witnessMu) σ.symm)
      (Lp.const 1 (Measure.pi fun _ : Fin n ↦ witnessMu) c) =
    Lp.const 1 (Measure.pi fun _ : Fin n ↦ witnessMu) c := by
  apply Lp.ext_iff.2
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin n ↦ witnessMu) σ.symm
  have hconst := Lp.coeFn_const (p := 1) (μ := Measure.pi fun _ : Fin n ↦ witnessMu) c
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (Lp.const 1 (Measure.pi fun _ : Fin n ↦ witnessMu) c) hmp,
    hmp.quasiMeasurePreserving.ae_eq_comp hconst, hconst] with y h1 h2 h3
  change (Lp.compMeasurePreserving _ hmp
    (Lp.const 1 (Measure.pi fun _ : Fin n ↦ witnessMu) c) :
    (Fin n → WitnessOmega) → ℝ) y = _
  rw [h1]
  exact h2.trans h3.symm

private lemma witnessFenv_sym (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ)
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ WitnessOmega) σ.symm)
      (measurePreserving_piCongrLeft (fun _ : Fin n ↦ witnessMu) σ.symm) (witnessFenv n) =
    witnessFenv n := by
  rcases n with _ | _ | n
  · exact constFenv_sym 1 0 σ
  · exact constFenv_sym (1 / 16) 1 σ
  · change Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) _ _ 0 = 0
    exact map_zero _

private def witnessG : ∀ n : ℕ, BoundedBorelMap (Config WitnessOmega n) ℝ
  | 1 =>
    BoundedBorelMap.ofFunction
      (fun x : Config WitnessOmega 1 ↦
        if x.1.1 = (x.2 0).1 then (1 / 2 : ℝ) else (1 / 4 : ℝ))
      (Measurable.ite (measurable_eq_fin2 (measurable_fst.comp measurable_fst)
        (measurable_fst.comp ((measurable_pi_apply 0).comp measurable_snd)))
        measurable_const measurable_const)
      ⟨1, zero_le_one, fun x ↦ by split_ifs <;> norm_num⟩
  | 0 => BoundedBorelMap.const 1
  | _ + 2 => BoundedBorelMap.const 1

private lemma witnessG_sym (n : ℕ) : IsEnvSymmetric (witnessG n) := by
  rcases n with _ | _ | n
  · exact isEnvSymmetric_zero_sector _
  · rw [isEnvSymmetric_iff]; intro σ x
    have hσ0 : σ 0 = 0 := by omega
    change (BoundedBorelMap.ofFunction _ _ _) (permuteEnv σ x) =
      (BoundedBorelMap.ofFunction _ _ _) x
    rw [BoundedBorelMap.ofFunction_apply, BoundedBorelMap.ofFunction_apply, permuteEnv_apply]
    simp only [hσ0]
  · rw [isEnvSymmetric_iff]; intro σ x
    change (BoundedBorelMap.const 1 : BoundedBorelMap (Config WitnessOmega (n + 2)) ℝ)
        (permuteEnv σ x) =
      (BoundedBorelMap.const 1 : BoundedBorelMap (Config WitnessOmega (n + 2)) ℝ) x
    rw [BoundedBorelMap.const_apply, BoundedBorelMap.const_apply]

private lemma witnessFenv_add_two_norm_zero (m : ℕ) : ‖witnessFenv (m + 2)‖ = 0 := by
  change ‖(0 : Lp ℝ 1 (Measure.pi fun _ : Fin (m + 2) ↦ witnessMu))‖ = 0
  exact norm_zero

private lemma norm_witnessFenv_one : ‖witnessFenv 1‖ = (1 / 8 : ℝ) := by
  change ‖Lp.const 1 (Measure.pi fun _ : Fin 1 ↦ witnessMu) (1 / 16 : ℝ)‖ = 1 / 8
  rw [Lp.norm_const' 1 (Measure.pi fun _ : Fin 1 ↦ witnessMu) (1 / 16 : ℝ)
    one_ne_zero ENNReal.one_ne_top]
  have hpi1 : (Measure.pi fun _ : Fin 1 ↦ witnessMu).real Set.univ = 2 := by
    rw [Measure.real_def, Measure.pi_univ, Fin.prod_univ_one, witnessMu_univ]; norm_num
  rw [hpi1]; norm_num

private lemma witnessFenv_zero_ae :
    (witnessFenv 0 : (Fin 0 → WitnessOmega) → ℝ) =ᵐ[Measure.pi fun _ : Fin 0 ↦ witnessMu] 1 :=
  Lp.coeFn_const (p := 1) (μ := Measure.pi fun _ : Fin 0 ↦ witnessMu) (1 : ℝ)

private lemma witnessG_zero_eq (x : Config WitnessOmega 0) : witnessG 0 x = 1 := by
  change (BoundedBorelMap.const 1 : BoundedBorelMap (Config WitnessOmega 0) ℝ) x = 1
  rw [BoundedBorelMap.const_apply]

private lemma witness_env_summable2 :
    Summable fun m : ℕ ↦ (2 : ℝ) ^ (m + 1) * (‖witnessG m‖ * ‖witnessFenv m‖) :=
  summable_of_ne_finset_zero (s := {0, 1}) fun m hm ↦ by
    rcases m with _ | _ | m
    · exact absurd (by simp) hm
    · exact absurd (by simp) hm
    · rw [witnessFenv_add_two_norm_zero, mul_zero, mul_zero]

private lemma witness_norm_env_sum :
    Summable fun m : ℕ ↦ ((m : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (m + 1) *
      (‖witnessG m‖ * ‖witnessFenv m‖) := by
  refine summable_of_ne_finset_zero (s := {0, 1}) fun m hm ↦ ?_
  rcases m with _ | _ | m
  · exact absurd (by simp) hm
  · exact absurd (by simp) hm
  · rw [witnessFenv_add_two_norm_zero, mul_zero, mul_zero]

private lemma witness_perturbation_lt_one :
    ‖tracerPerturbationOp witnessSystem 1 0 witnessFenv witnessFenv_sym witnessG
      witnessG_sym‖ < 1 := by
  refine norm_tracerPerturbationOp_lt_one witnessSystem witnessFenv witnessFenv_sym witnessG
    witnessG_sym zero_le_one le_rfl witness_env_summable2 ?_
  simp only [abs_zero, mul_zero, zero_mul, Real.exp_zero, one_mul]
  rw [tsum_eq_single 0]
  · have hF1 : ‖witnessFenv 1‖ = (1 / 8 : ℝ) := norm_witnessFenv_one
    have hG1 : ‖witnessG 1‖ ≤ 1 := by
      refine (BoundedBorelMap.norm_le zero_le_one).2 fun x ↦ ?_
      have hval : (witnessG 1) x = if x.1.1 = (x.2 0).1 then (1 / 2 : ℝ) else 1 / 4 := by
        change (BoundedBorelMap.ofFunction _ _ _) x = _
        rw [BoundedBorelMap.ofFunction_apply]
      rw [hval, Real.norm_eq_abs]; split_ifs <;> norm_num
    have hmul : ‖witnessG 1‖ * ‖witnessFenv 1‖ ≤ 1 / 8 :=
      (mul_le_mul hG1 hF1.le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    change (2 : ℝ) ^ (0 + 2) * (‖witnessG 1‖ * ‖witnessFenv 1‖) < 1
    calc (2 : ℝ) ^ (0 + 2) * (‖witnessG 1‖ * ‖witnessFenv 1‖)
        = 4 * (‖witnessG 1‖ * ‖witnessFenv 1‖) := by norm_num
      _ ≤ 4 * (1 / 8) := by gcongr
      _ < 1 := by norm_num
  · intro n hn
    rcases n with _ | n
    · exact absurd rfl hn
    · rw [witnessFenv_add_two_norm_zero n, mul_zero, mul_zero]

private def witnessObs0 : ObservableSector WitnessOmega 0 :=
  ObservableSector.ofFunction
    (fun x : Config WitnessOmega 0 ↦ if x.1.1 = 0 then (1 : ℝ) else (0 : ℝ))
    (Measurable.ite ((measurable_fst.comp measurable_fst) (MeasurableSet.singleton (0 : Fin 2)))
      measurable_const measurable_const)
    ⟨1, zero_le_one, fun x ↦ by split_ifs <;> norm_num⟩
    (isEnvSymmetric_zero_sector _)

private def witnessObsSeq : ObservableSeq WitnessOmega 1 zero_lt_one :=
  tracerOnlyReducedObservable (γ := 1) (hγ := zero_lt_one) witnessObs0

private def witnessStateSeq : StateSeq WitnessOmega witnessMu 2 (by norm_num) :=
  correlatedInitialState witnessMu witnessFenv witnessFenv_sym witnessG witnessG_sym witnessF10
    (summable_of_ne_finset_zero (s := {0, 1}) fun m hm ↦ by
      rcases m with _ | _ | m
      · exact absurd (by simp) hm
      · exact absurd (by simp) hm
      · rw [witnessFenv_add_two_norm_zero, mul_zero, mul_zero])

/-- Joint intended-domain non-vacuity theorem instantiating **Lemma 1**, **Theorem 1**, **Lemma 2**,
mean-value duality `\label{w}`, and **Theorem 2** on the concrete
two-species spatial open system `EntityState (Fin 2) ℝ` with `entityMeasure` on `(0, 1)`, `ε = 1`,
`γ = 1`, `α = 2`, a non-zero tracer density, and a non-factorized correlated environment. -/
theorem intendedDomain_nonvacuity_witness :
    ∃ (μ : Measure (EntityState (Fin 2) ℝ)) (_ : SigmaFinite μ)
      (sys : TwoBodyOpenSystem (EntityState (Fin 2) ℝ) μ)
      (F₁₀ : StateSector (EntityState (Fin 2) ℝ) μ 0)
      (F_env : ∀ n : ℕ, Lp ℝ 1 (Measure.pi fun _ : Fin n ↦ μ))
      (hF_env : ∀ n (σ : Equiv.Perm (Fin n)),
        Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ)
          (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ EntityState (Fin 2) ℝ) σ.symm)
          (measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) σ.symm) (F_env n) = F_env n)
      (g : ∀ n : ℕ, BoundedBorelMap (Config (EntityState (Fin 2) ℝ) n) ℝ)
      (hg_sym : ∀ n, IsEnvSymmetric (g n))
      (hK : ‖tracerPerturbationOp sys 1 0 F_env hF_env g hg_sym‖ < 1)
      (B₀ : ObservableSeq (EntityState (Fin 2) ℝ) 1 zero_lt_one)
      (F_seq : StateSeq (EntityState (Fin 2) ℝ) μ 2 (by norm_num)),
      F₁₀ ≠ 0 ∧
      Continuous (fun t : ℝ≥0 ↦
        seqPairing μ (by norm_num) (observableSemigroup sys.toManyBody zero_le_one t B₀)
          F_seq) ∧
      (∀ t : ℝ≥0,
        (evolveReducedSeq sys zero_le_one t B₀).norm ≤ Real.exp 2 * B₀.norm) ∧
      (∀ s t, HasDerivAt (fun τ : ℝ ↦ evolveReducedSector sys 1 τ B₀.term s)
        (dualBBGKYGenerator sys 1 (evolveReducedSector sys 1 t B₀.term) s) t) ∧
      (evolveStateSector sys 1 1 0 =
          ContinuousLinearMap.id ℝ (StateSector (EntityState (Fin 2) ℝ) μ 1) ∧
        (∀ t₁ t₂ : ℝ, evolveStateSector sys 1 1 (t₁ + t₂) =
          (evolveStateSector sys 1 1 t₁).comp (evolveStateSector sys 1 1 t₂)) ∧
        (∀ t : ℝ, 0 ≤ t → ‖evolveStateSector sys 1 1 t‖ ≤ 1) ∧
        ∀ f : StateSector (EntityState (Fin 2) ℝ) μ 1,
          Continuous fun t : ℝ ↦ evolveStateSector sys 1 1 t f) ∧
      ((∑' s : ℕ, (1 / (s ! : ℝ)) * sectorPairing μ
          ((evolveReducedSeq sys zero_le_one 0 B₀).term s)
          (correlatedSectorState μ F_env hF_env g hg_sym F₁₀ s)) =
        ∑' s : ℕ, (1 / (s ! : ℝ)) * sectorPairing μ (B₀.term s)
          (correlationFunctional sys 1 0 F_env hF_env g hg_sym hK s
            (evolvedTracerState sys 1 0 F₁₀ F_env hF_env g hg_sym))) ∧
      ContinuousOn (fun t : ℝ ↦
        evolvedTracerState sys 1 t F₁₀ F_env hF_env g hg_sym) (Set.Ici 0) ∧
      (∀ {t : ℝ}, 0 ≤ t →
        HasDerivWithinAt (fun τ : ℝ ↦
          evolvedTracerState sys 1 τ F₁₀ F_env hF_env g hg_sym)
          (fokkerPlanckRhs sys 1
            (evolvedTracerState sys 1 t F₁₀ F_env hF_env g hg_sym)
            (evolvedReducedSector sys 1 t
              (correlatedSectorState μ F_env hF_env g hg_sym F₁₀) 1))
          (Set.Ici t) t) ∧
      (fokkerPlanckRhs sys 1
          (evolvedTracerState sys 1 0 F₁₀ F_env hF_env g hg_sym)
          (evolvedReducedSector sys 1 0
            (correlatedSectorState μ F_env hF_env g hg_sym F₁₀) 1) =
        fokkerPlanckRhs sys 1
          (evolvedTracerState sys 1 0 F₁₀ F_env hF_env g hg_sym)
          (correlationFunctional sys 1 0 F_env hF_env g hg_sym hK 1
            (evolvedTracerState sys 1 0 F₁₀ F_env hF_env g hg_sym))) := by
  have h2_alpha : Summable fun m : ℕ ↦
      ((m + 1 : ℕ) : ℝ) * (max (2 : ℝ) 2) ^ m * (‖witnessG m‖ * ‖witnessFenv m‖) :=
    summable_of_ne_finset_zero (s := {0, 1}) fun m hm ↦ by
      rcases m with _ | _ | m
      · exact absurd (by simp) hm
      · exact absurd (by simp) hm
      · rw [witnessFenv_add_two_norm_zero, mul_zero, mul_zero]
  have hT2 := theorem2_fokkerPlanck_kinetic_cauchy witnessSystem zero_le_one witnessF10
    witnessFenv witnessFenv_sym witnessG witnessG_sym witnessFenv_zero_ae witnessG_zero_eq
    witness_env_summable2
  have hT1 := theorem1_dualBBGKY_cauchy_solution witnessSystem zero_le_one witnessObsSeq
  refine ⟨witnessMu, inferInstance, witnessSystem, witnessF10, witnessFenv, witnessFenv_sym,
    witnessG, witnessG_sym, witness_perturbation_lt_one, witnessObsSeq, witnessStateSeq,
    witnessF10_ne_zero,
    lemma1_observableSemigroup_weakStar_continuous witnessSystem.toManyBody
      (by norm_num) zero_le_one witnessObsSeq witnessStateSeq,
    fun t ↦ ?_, hT1.2.2.1, lemma2_dualSectorSemigroup witnessSystem zero_le_one 1,
    seqPairing_evolveReducedSeq_correlationFunctional (α := 2) (hα := by norm_num)
      witnessSystem (by norm_num) zero_le_one 0 witnessObsSeq witnessF10 witnessFenv
      witnessFenv_sym witnessG witnessG_sym witnessFenv_zero_ae witnessG_zero_eq h2_alpha
      witness_perturbation_lt_one,
    hT2.2.1, fun ht ↦ (hT2.2.2.2.1 witness_norm_env_sum ht).1,
    hT2.2.2.2.2.2 le_rfl witness_perturbation_lt_one⟩
  simpa only [mul_one] using (hT1.2.1 t).2

end Witness

/-! ### Source Discrepancy Counterexamples (`arXiv:2412.09137`) -/

section ErrataCounterexamples

/-- **Erratum 1 (`\label{F_1(t)}`, `main.tex:665-671`)**: the printed formula integrates over
`d\mathbf{u}\, d\mathbf{u}_1 \cdots d\mathbf{u}_n`, yielding the constant scalar `1` (mass
`∫ F_{1+0}(t, \mathbf{u}) d\mathbf{u}`) rather than a sector density in `L^1_{1+0}` that
distinguishes species `0` (`3/4`) and `1` (`1/4`) at `t = 0`. -/
theorem erratum_F1t_dimensional_mismatch :
    ∃ (μ : Measure (EntityState (Fin 2) ℝ)) (_ : SigmaFinite μ)
      (sys : TwoBodyOpenSystem (EntityState (Fin 2) ℝ) μ)
      (F₁₀ : StateSector (EntityState (Fin 2) ℝ) μ 0)
      (F_env : ∀ n : ℕ, Lp ℝ 1 (Measure.pi fun _ : Fin n ↦ μ))
      (hF_env : ∀ n (σ : Equiv.Perm (Fin n)),
        Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ)
          (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ EntityState (Fin 2) ℝ) σ.symm)
          (measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) σ.symm) (F_env n) = F_env n)
      (g : ∀ n : ℕ, BoundedBorelMap (Config (EntityState (Fin 2) ℝ) n) ℝ)
      (hg_sym : ∀ n, IsEnvSymmetric (g n))
      (f : Config (EntityState (Fin 2) ℝ) 0 → ℝ),
      (F₁₀.1 : Config (EntityState (Fin 2) ℝ) 0 → ℝ) =ᵐ[configMeasure μ 0] f ∧
      (∑' n : ℕ, (1 / (n ! : ℝ)) * ∫ x : Config (EntityState (Fin 2) ℝ) n,
        (dualCumulant sys 1 0 (∅ : Finset (Fin n)) Finset.univ
          (Finset.disjoint_empty_left _)
          (correlatedSectorState μ F_env hF_env g hg_sym F₁₀ n).1) x
          ∂(configMeasure μ n)) = 1 ∧
      ∃ u₀ u₁ : Config (EntityState (Fin 2) ℝ) 0,
        u₀.1 = ((0 : Fin 2), 0) ∧ u₁.1 = ((1 : Fin 2), 0) ∧ f u₀ ≠ f u₁ := by
  refine ⟨witnessMu, inferInstance, witnessSystem, witnessF10, witnessFenv, witnessFenv_sym,
    witnessG, witnessG_sym,
    (fun x : Config WitnessOmega 0 ↦ if x.1.1 = 0 then (3 / 4 : ℝ) else (1 / 4 : ℝ)), ?_, ?_,
    ⟨((0 : Fin 2), 0), Fin.elim0⟩, ⟨((1 : Fin 2), 0), Fin.elim0⟩, rfl, rfl, by norm_num⟩
  · exact StateSector.coeFn_ofIntegrable _ integrable_witnessF10Fn (isEnvSymmetric_zero_sector _)
  · have hzero : ∀ n : ℕ, 1 ≤ n →
        dualCumulant witnessSystem 1 0 (∅ : Finset (Fin n)) Finset.univ
          (Finset.disjoint_empty_left _)
          (correlatedSectorState witnessMu witnessFenv witnessFenv_sym witnessG witnessG_sym
            witnessF10 n).1 = 0 := fun n hn ↦ by
      have hne : (Finset.univ : Finset (Fin n)) ≠ ∅ := by
        intro h
        have hc : #(Finset.univ : Finset (Fin n)) = 0 := by rw [h]; rfl
        rw [Finset.card_univ, Fintype.card_fin] at hc; omega
      rw [dualCumulant_at_zero, ite_eq_right_iff.2 fun h ↦ absurd h hne]
      simp only [zero_apply]
    rw [tsum_eq_single 0]
    · have hempty : (Finset.univ : Finset (Fin 0)) = ∅ := by ext i; exact Fin.elim0 i
      rw [dualCumulant_at_zero, ite_eq_left_iff.2 fun h ↦ absurd hempty h]
      simp only [Nat.factorial_zero, Nat.cast_one, div_one, one_mul, ContinuousLinearMap.id_apply]
      have h0 : correlatedSectorState witnessMu witnessFenv witnessFenv_sym witnessG witnessG_sym
          witnessF10 0 = witnessF10 :=
        correlatedSectorState_zero witnessMu witnessFenv witnessFenv_sym witnessG witnessG_sym
          witnessF10 (Lp.coeFn_const (p := 1) (μ := Measure.pi fun _ : Fin 0 ↦ witnessMu) (1 : ℝ))
          (fun x ↦ by
            change (BoundedBorelMap.const 1 : BoundedBorelMap (Config WitnessOmega 0) ℝ) x = 1
            rw [BoundedBorelMap.const_apply])
      rw [h0]
      exact integral_witnessF10_eq_one
    · intro n hn
      rw [hzero n (Nat.pos_of_ne_zero hn), integral_eq_zero_of_ae (Lp.coeFn_zero ℝ 1 _), mul_zero]

private lemma coeFn_tracerDensity_fst_ae_witness (F₁₀ : StateSector WitnessOmega witnessMu 0) :
    (fun x : Config WitnessOmega 0 ↦ tracerDensity witnessMu F₁₀ x.1) =ᵐ[configMeasure witnessMu 0]
      F₁₀.1 := by
  let oneFenv : ∀ n : ℕ, Lp ℝ 1 (Measure.pi fun _ : Fin n ↦ witnessMu) :=
    fun n ↦ Lp.const 1 (Measure.pi fun _ : Fin n ↦ witnessMu) (1 : ℝ)
  let oneG : ∀ n : ℕ, BoundedBorelMap (Config WitnessOmega n) ℝ :=
    fun _ ↦ BoundedBorelMap.const (1 : ℝ)
  have oneG_sym : ∀ n, IsEnvSymmetric (oneG n) := fun n ↦ by
    rw [isEnvSymmetric_iff]; intro σ x
    change (BoundedBorelMap.const (1 : ℝ) : BoundedBorelMap (Config WitnessOmega n) ℝ)
        (permuteEnv σ x) =
      (BoundedBorelMap.const (1 : ℝ) : BoundedBorelMap (Config WitnessOmega n) ℝ) x
    rw [BoundedBorelMap.const_apply, BoundedBorelMap.const_apply]
  have hF0 : (oneFenv 0 : (Fin 0 → WitnessOmega) → ℝ) =ᵐ[Measure.pi fun _ : Fin 0 ↦ witnessMu]
      1 := Lp.coeFn_const (p := 1) (μ := Measure.pi fun _ : Fin 0 ↦ witnessMu) (1 : ℝ)
  have hg0 : ∀ x, oneG 0 x = 1 := fun x ↦ by
    change (BoundedBorelMap.const (1 : ℝ) : BoundedBorelMap (Config WitnessOmega 0) ℝ) x = 1
    rw [BoundedBorelMap.const_apply]
  have hzero := correlatedSectorState_zero witnessMu oneFenv (constFenv_sym 1) oneG oneG_sym F₁₀
    hF0 hg0
  have hae := coeFn_correlatedSectorState witnessMu oneFenv (constFenv_sym 1) oneG oneG_sym F₁₀ 0
  rw [hzero] at hae
  have hsnd : (fun x : Config WitnessOmega 0 ↦ oneFenv 0 x.2) =ᵐ[configMeasure witnessMu 0] 1 := by
    rw [configMeasure_def]
    exact Measure.quasiMeasurePreserving_snd.ae_eq_comp hF0
  filter_upwards [hae, hsnd] with x hx1 hx2
  have hg1 : oneG 0 x = 1 := hg0 x
  have h0x : oneFenv 0 x.2 = 1 := hx2
  rw [hx1, hg1, one_mul, h0x, mul_one]

private lemma norm_witnessF10_eq_one : ‖witnessF10‖ = 1 := by
  change ‖witnessF10.1‖ = 1
  rw [L1.norm_eq_integral_norm]
  have hae : (fun x : Config WitnessOmega 0 ↦ ‖(witnessF10.1 : Config WitnessOmega 0 → ℝ) x‖)
      =ᵐ[configMeasure witnessMu 0]
      fun x : Config WitnessOmega 0 ↦ (witnessF10.1 : Config WitnessOmega 0 → ℝ) x := by
    filter_upwards [StateSector.coeFn_ofIntegrable _ integrable_witnessF10Fn
      (isEnvSymmetric_zero_sector _)] with x hx
    have hx' : ((StateSector.ofIntegrable _ integrable_witnessF10Fn
        (isEnvSymmetric_zero_sector _)).1 : Config WitnessOmega 0 → ℝ) x =
        if x.1.1 = 0 then (3 / 4 : ℝ) else 1 / 4 := hx
    change ‖((StateSector.ofIntegrable _ integrable_witnessF10Fn
        (isEnvSymmetric_zero_sector _)).1 : Config WitnessOmega 0 → ℝ) x‖ = _
    rw [hx', Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> norm_num)]
    exact hx'.symm
  rw [integral_congr_ae hae]
  exact integral_witnessF10_eq_one

private lemma witness_fokkerPlanckCollision_ne_zero :
    fokkerPlanckCollisionOp witnessSystem
      (correlatedSectorState witnessMu witnessFenv witnessFenv_sym witnessG witnessG_sym
        witnessF10 1) ≠ 0 := by
  intro hcol0
  let F₁₁ := correlatedSectorState witnessMu witnessFenv witnessFenv_sym witnessG witnessG_sym
    witnessF10 1
  have hzero : (∫ y : Config WitnessOmega 0,
      witnessObs0.1 y * (fokkerPlanckCollisionOp witnessSystem F₁₁).1 y
        ∂(configMeasure witnessMu 0)) = 0 := by
    rw [hcol0]
    exact integral_eq_zero_of_ae ((Lp.coeFn_zero ℝ 1 _).mono fun y hy ↦ by
      change witnessObs0.1 y * (0 : Lp ℝ 1 (configMeasure witnessMu 0)) y = 0
      rw [hy, Pi.zero_apply, mul_zero])
  have hK0 : Finset.image (Fin.castAdd 1) (Finset.univ : Finset (Fin 0)) = ∅ := by
    ext k; simp
  have hKcard : #(Finset.image (Fin.castAdd 1) (Finset.univ : Finset (Fin 0))) = 0 := by
    rw [hK0, Finset.card_empty]
  obtain ⟨b0Cast, hb0Cast_eq⟩ : ∃ b : BoundedBorelMap (Config WitnessOmega #(∅ : Finset (Fin 1))) ℝ,
      b = Finset.card_empty.symm ▸ witnessObs0.1 := ⟨Finset.card_empty.symm ▸ witnessObs0.1, rfl⟩
  obtain ⟨gLift, hgLift⟩ : ∃ g : BoundedBorelMap (Config WitnessOmega 1) ℝ,
      g = liftEnvSubsetCLM (∅ : Finset (Fin 1)) b0Cast := ⟨_, rfl⟩
  have hpair : (∫ y : Config WitnessOmega 0,
        witnessObs0.1 y * (fokkerPlanckCollisionOp witnessSystem F₁₁).1 y
          ∂(configMeasure witnessMu 0)) =
      ∫ x : Config WitnessOmega 1,
        (obsIntOp witnessSystem 0 gLift) x *
          F₁₁.1 x ∂(configMeasure witnessMu 1) := by
    rw [coe_fokkerPlanckCollisionOp_apply]
    have hmrg := integral_liftEnvSubsetCLM_castAdd_mul witnessMu witnessObs0.1
      (dualIntOp (n := 1) witnessSystem 0 F₁₁.1) hKcard
    have hcast : liftEnvSubsetCLM (Finset.image (Fin.castAdd 1) Finset.univ)
        (hKcard.symm ▸ witnessObs0.1) = gLift := by
      rw [hgLift, hb0Cast_eq]
      exact (by rintro _ _ rfl; rfl :
        ∀ (K : Finset (Fin 1)) (h : #K = 0), K = ∅ →
          liftEnvSubsetCLM K (h.symm ▸ witnessObs0.1) =
            liftEnvSubsetCLM (∅ : Finset (Fin 1)) (Finset.card_empty.symm ▸ witnessObs0.1))
        _ hKcard hK0
    rw [hcast] at hmrg
    rw [← hmrg, integral_obsIntOp_mul_eq witnessSystem 0 _ F₁₁.1]
  have hb0_apply : ∀ z : Config WitnessOmega 0,
      witnessObs0.1 z = if z.1.1 = 0 then (1 : ℝ) else 0 := fun z ↦ by
    change (ObservableSector.ofFunction _ _ _ _).1 z = _
    rw [ObservableSector.ofFunction_apply]
  have hb0Cast : ∀ z : Config WitnessOmega #(∅ : Finset (Fin 1)),
      b0Cast z = if z.1.1 = 0 then (1 : ℝ) else 0 := fun z ↦ by
    have hgen : ∀ {m : ℕ} (hm : m = 0)
        (w : BoundedBorelMap (Config WitnessOmega m) ℝ),
        w = hm.symm ▸ witnessObs0.1 →
        ∀ y : Config WitnessOmega m, w y = witnessObs0.1 (y.1, Fin.elim0) := by
      rintro m rfl _ rfl y
      exact congrArg witnessObs0.1 (Prod.ext rfl (funext fun i ↦ Fin.elim0 i))
    rw [hgen Finset.card_empty b0Cast hb0Cast_eq z, hb0_apply]
  let phi : Config WitnessOmega 1 → ℝ :=
    obsIntOp witnessSystem 0 gLift
  have hphi_val : ∀ x : Config WitnessOmega 1, phi x =
      if x.1.1 = 0 then
        (if (x.2 0).1 = 0 then (-1 / 5 : ℝ) else (-3 / 20 : ℝ))
      else
        (if (x.2 0).1 = 0 then (3 / 20 : ℝ) else (1 / 5 : ℝ)) := fun x ↦ by
    dsimp only [phi]
    rw [obsIntOp_apply]
    have hlift : ∀ z : Config WitnessOmega 1,
        gLift z = if z.1.1 = 0 then (1 : ℝ) else 0 := fun z ↦ by
      rw [hgLift, liftEnvSubsetCLM_apply, hb0Cast]
      simp [restrictEnv_apply]
    have hint_g : Integrable (fun v : WitnessOmega ↦
        witnessKernelInt v x.1 (x.2 0) * gLift (v, x.2)) witnessMu :=
      Integrable.of_bound (Measurable.ite (by by_cases hu : (x.2 0).1 = 0 <;> simp [hu])
        (Measurable.ite (measurable_fst (MeasurableSet.singleton (0 : Fin 2)))
          measurable_const measurable_const)
        (Measurable.ite (measurable_fst (MeasurableSet.singleton (0 : Fin 2)))
          measurable_const measurable_const) |>.mul
        (gLift.measurable.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable 1
        (Eventually.of_forall fun v ↦ by
          dsimp [witnessKernelInt]; rw [hlift]; split_ifs <;> norm_num)
    have hgain : (∫ v : WitnessOmega,
          witnessKernelInt v x.1 (x.2 0) * gLift (v, x.2) ∂witnessMu) =
        if (x.2 0).1 = 0 then (3 / 5 : ℝ) else (2 / 5 : ℝ) := by
      rw [integral_witnessMu_of_fst_const _ (fun j v ↦ by
        dsimp [witnessKernelInt]; rw [hlift, hlift]) hint_g]
      rw [hlift (((0 : Fin 2), 0), x.2), hlift (((1 : Fin 2), 0), x.2)]
      rcases (by omega : (x.2 0).1 = 0 ∨ (x.2 0).1 = 1) with h2 | h2 <;>
        simp [witnessKernelInt, h2]
    change witnessRateInt x.1 (x.2 0) *
      ((∫ v : WitnessOmega, witnessKernelInt v x.1 (x.2 0) * gLift (v, x.2) ∂witnessMu) -
      gLift x) = _
    rw [hgain, hlift x]
    rcases (by omega : x.1.1 = 0 ∨ x.1.1 = 1) with h1 | h1 <;>
      rcases (by omega : (x.2 0).1 = 0 ∨ (x.2 0).1 = 1) with h2 | h2 <;>
      simp [witnessRateInt, h1, h2] <;> norm_num
  let w : WitnessOmega → WitnessOmega → ℝ := fun u u₁ ↦
    phi (u, fun _ : Fin 1 ↦ u₁) * witnessG 1 (u, fun _ : Fin 1 ↦ u₁) * (1 / 16 : ℝ)
  have hw_val : ∀ u u₁ : WitnessOmega, w u u₁ =
      if u.1 = 0 then
        (if u₁.1 = 0 then (-1 / 160 : ℝ) else (-3 / 1280 : ℝ))
      else
        (if u₁.1 = 0 then (3 / 1280 : ℝ) else (1 / 160 : ℝ)) := fun u u₁ ↦ by
    have hg_val : ∀ x : Config WitnessOmega 1,
        witnessG 1 x = if x.1.1 = (x.2 0).1 then (1 / 2 : ℝ) else (1 / 4 : ℝ) := fun x ↦ by
      change (BoundedBorelMap.ofFunction _ _ _) x = _
      rw [BoundedBorelMap.ofFunction_apply]
    dsimp only [w]
    rw [hphi_val, hg_val]; dsimp only
    rcases (by omega : u.1 = 0 ∨ u.1 = 1) with h1 | h1 <;>
      rcases (by omega : u₁.1 = 0 ∨ u₁.1 = 1) with h2 | h2 <;>
      simp [h1, h2] <;> norm_num
  have hF₁₁_ae : (fun x : Config WitnessOmega 1 ↦ phi x * F₁₁.1 x) =ᵐ[configMeasure witnessMu 1]
      fun x : Config WitnessOmega 1 ↦
        w x.1 (x.2 0) * tracerDensity witnessMu witnessF10 x.1 := by
    have hF1 : (fun x : Config WitnessOmega 1 ↦ witnessFenv 1 x.2) =ᵐ[configMeasure witnessMu 1]
        fun _ ↦ (1 / 16 : ℝ) := by
      rw [configMeasure_def]
      exact Measure.quasiMeasurePreserving_snd.ae_eq_comp
        (Lp.coeFn_const (p := 1) (μ := Measure.pi fun _ : Fin 1 ↦ witnessMu) (1 / 16 : ℝ))
    filter_upwards [coeFn_correlatedSectorState witnessMu witnessFenv witnessFenv_sym
      witnessG witnessG_sym witnessF10 1, hF1] with x hx1 hx2
    have hconst : (fun _ : Fin 1 ↦ x.2 0) = x.2 := funext fun k ↦ by rw [Fin.eq_zero k]
    have h2 : witnessFenv 1 x.2 = 1 / 16 := hx2
    rw [hx1, h2]
    dsimp only [w]
    rw [hconst]; ring
  have hint_prod : Integrable (fun x : Config WitnessOmega 1 ↦
      w x.1 (x.2 0) * tracerDensity witnessMu witnessF10 x.1)
      (witnessMu.prod (Measure.pi fun _ : Fin 1 ↦ witnessMu)) := by
    have htr : Integrable (fun x : Config WitnessOmega 1 ↦
        tracerDensity witnessMu witnessF10 x.1)
        (witnessMu.prod (Measure.pi fun _ : Fin 1 ↦ witnessMu)) :=
      (L1.integrable_coeFn (tracerDensity witnessMu witnessF10)).comp_fst
        (Measure.pi fun _ : Fin 1 ↦ witnessMu)
    have hw_meas : Measurable (fun x : Config WitnessOmega 1 ↦ w x.1 (x.2 0)) := by
      have hw_eq : (fun x : Config WitnessOmega 1 ↦ w x.1 (x.2 0)) =
          fun x ↦ if x.1.1 = 0 then
            (if (x.2 0).1 = 0 then (-1 / 160 : ℝ) else (-3 / 1280 : ℝ))
          else
            (if (x.2 0).1 = 0 then (3 / 1280 : ℝ) else (1 / 160 : ℝ)) :=
        funext fun x ↦ hw_val x.1 (x.2 0)
      rw [hw_eq]
      exact Measurable.ite ((measurable_fst.comp measurable_fst) (MeasurableSet.singleton 0))
        (Measurable.ite
          ((measurable_fst.comp ((measurable_pi_apply 0).comp measurable_snd))
            (MeasurableSet.singleton 0)) measurable_const measurable_const)
        (Measurable.ite
          ((measurable_fst.comp ((measurable_pi_apply 0).comp measurable_snd))
            (MeasurableSet.singleton 0)) measurable_const measurable_const)
    refine (htr.norm.const_mul 1).mono'
      (hw_meas.aestronglyMeasurable.mul
        ((L1.integrable_coeFn (tracerDensity witnessMu witnessF10)).aestronglyMeasurable.comp_fst))
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, one_mul]
    have hbd : ‖w x.1 (x.2 0)‖ ≤ 1 := by
      rw [hw_val, Real.norm_eq_abs]; split_ifs <;> norm_num
    exact (mul_le_mul_of_nonneg_right hbd
      (norm_nonneg (tracerDensity witnessMu witnessF10 x.1))).trans_eq (one_mul _)
  have hinner_eval : ∀ u : WitnessOmega,
      (∫ y : Fin 1 → WitnessOmega, w u (y 0) * tracerDensity witnessMu witnessF10 u
        ∂(Measure.pi fun _ : Fin 1 ↦ witnessMu)) =
      (if u.1 = 0 then (-11 / 1280 : ℝ) else (11 / 1280 : ℝ)) *
        tracerDensity witnessMu witnessF10 u := fun u ↦ by
    rw [integral_mul_const]
    have hpi := (measurePreserving_piUnique (fun _ : Fin 1 ↦ witnessMu)).integral_comp'
      (fun u₁ : WitnessOmega ↦ w u u₁)
    simp only [MeasurableEquiv.piUnique_apply, Fin.eq_zero (default : Fin 1)] at hpi
    rw [hpi]
    have hint_wu : Integrable (fun u₁ : WitnessOmega ↦ w u u₁) witnessMu := by
      have hmeas_wu : Measurable (fun u₁ : WitnessOmega ↦ w u u₁) := by
        rw [show (fun u₁ : WitnessOmega ↦ w u u₁) = fun u₁ ↦
            if u.1 = 0 then (if u₁.1 = 0 then (-1 / 160 : ℝ) else (-3 / 1280 : ℝ))
            else (if u₁.1 = 0 then (3 / 1280 : ℝ) else (1 / 160 : ℝ)) from
          funext fun u₁ ↦ hw_val u u₁]
        by_cases hu : u.1 = 0
        · simp only [hu, ↓reduceIte]
          exact Measurable.ite (measurable_fst (MeasurableSet.singleton 0))
            measurable_const measurable_const
        · simp only [hu, ↓reduceIte]
          exact Measurable.ite (measurable_fst (MeasurableSet.singleton 0))
            measurable_const measurable_const
      exact Integrable.of_bound hmeas_wu.aestronglyMeasurable
        1 (Eventually.of_forall fun u₁ ↦ by rw [hw_val, Real.norm_eq_abs]; split_ifs <;> norm_num)
    rw [integral_witnessMu_of_fst_const _ (fun j v ↦ by simp only [hw_val]) hint_wu]
    congr 1; simp only [hw_val]; by_cases hu : u.1 = 0 <;> simp [hu] <;> norm_num
  have hlift0 : (∫ u : WitnessOmega,
        (if u.1 = 0 then (-11 / 1280 : ℝ) else (11 / 1280 : ℝ)) *
          tracerDensity witnessMu witnessF10 u ∂witnessMu) =
      ∫ x : Config WitnessOmega 0,
        (if x.1.1 = 0 then (-11 / 1280 : ℝ) else (11 / 1280 : ℝ)) *
          tracerDensity witnessMu witnessF10 x.1 ∂(configMeasure witnessMu 0) := by
    have hpi0 : (Measure.pi fun _ : Fin 0 ↦ witnessMu) Set.univ = 1 := by
      rw [Measure.pi_univ]; simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have hint0 : Integrable (fun x : Config WitnessOmega 0 ↦
        (if x.1.1 = 0 then (-11 / 1280 : ℝ) else (11 / 1280 : ℝ)) *
          tracerDensity witnessMu witnessF10 x.1)
        (witnessMu.prod (Measure.pi fun _ : Fin 0 ↦ witnessMu)) := by
      refine Integrable.mono'
        (((L1.integrable_coeFn (tracerDensity witnessMu witnessF10)).comp_fst
          (Measure.pi fun _ : Fin 0 ↦ witnessMu)).norm.const_mul 1)
        ((Measurable.ite ((measurable_fst.comp measurable_fst) (MeasurableSet.singleton 0))
          measurable_const measurable_const).aestronglyMeasurable.mul
          ((L1.integrable_coeFn
            (tracerDensity witnessMu witnessF10)).aestronglyMeasurable.comp_fst))
        (Eventually.of_forall fun x ↦ ?_)
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.norm_eq_abs]; split_ifs <;> norm_num
    have hinner0 : ∀ u : WitnessOmega,
        (∫ _ : Fin 0 → WitnessOmega,
          (if u.1 = 0 then (-11 / 1280 : ℝ) else (11 / 1280 : ℝ)) *
            tracerDensity witnessMu witnessF10 u ∂(Measure.pi fun _ : Fin 0 ↦ witnessMu)) =
        (if u.1 = 0 then (-11 / 1280 : ℝ) else (11 / 1280 : ℝ)) *
          tracerDensity witnessMu witnessF10 u := fun u ↦ by
      rw [integral_const, smul_eq_mul, Measure.real_def, hpi0, ENNReal.toReal_one, one_mul]
    symm
    rw [configMeasure_def, integral_prod _ hint0]
    simp_rw [hinner0]
  have hval0 : (∫ x : Config WitnessOmega 0,
      (if x.1.1 = 0 then (-11 / 1280 : ℝ) else (11 / 1280 : ℝ)) *
        tracerDensity witnessMu witnessF10 x.1 ∂(configMeasure witnessMu 0)) = -11 / 2560 := by
    have hae_F := StateSector.coeFn_ofIntegrable
      (fun x : Config WitnessOmega 0 ↦ if x.1.1 = 0 then (3 / 4 : ℝ) else (1 / 4 : ℝ))
      integrable_witnessF10Fn (isEnvSymmetric_zero_sector _)
    have hae_fn : (fun x : Config WitnessOmega 0 ↦
        (if x.1.1 = 0 then (-11 / 1280 : ℝ) else (11 / 1280 : ℝ)) *
          tracerDensity witnessMu witnessF10 x.1) =ᵐ[configMeasure witnessMu 0]
        fun x : Config WitnessOmega 0 ↦
          if x.1.1 = 0 then (-33 / 5120 : ℝ) else (11 / 5120 : ℝ) := by
      filter_upwards [coeFn_tracerDensity_fst_ae_witness witnessF10, hae_F] with x hx1 hx2
      have hx2' : (witnessF10.1 : Config WitnessOmega 0 → ℝ) x =
          if x.1.1 = 0 then (3 / 4 : ℝ) else 1 / 4 := hx2
      rw [hx1, hx2']; by_cases h0x : x.1.1 = 0 <;> simp [h0x] <;> norm_num
    have hint_fn_prod : Integrable (fun x : Config WitnessOmega 0 ↦
        if x.1.1 = 0 then (-33 / 5120 : ℝ) else (11 / 5120 : ℝ))
        (witnessMu.prod (Measure.pi fun _ : Fin 0 ↦ witnessMu)) :=
      Integrable.of_bound (Measurable.ite
        ((measurable_fst.comp measurable_fst) (MeasurableSet.singleton 0))
        measurable_const measurable_const).aestronglyMeasurable 1
        (Eventually.of_forall fun _ ↦ by split_ifs <;> norm_num)
    have hpi0 : (Measure.pi fun _ : Fin 0 ↦ witnessMu) Set.univ = 1 := by
      rw [Measure.pi_univ]; simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have hint_u : Integrable (fun u : WitnessOmega ↦
        if u.1 = 0 then (-33 / 5120 : ℝ) else (11 / 5120 : ℝ)) witnessMu :=
      Integrable.of_bound (Measurable.ite (measurable_fst (MeasurableSet.singleton 0))
        measurable_const measurable_const).aestronglyMeasurable 1
        (Eventually.of_forall fun _ ↦ by split_ifs <;> norm_num)
    rw [integral_congr_ae hae_fn, configMeasure_def, integral_prod_symm _ hint_fn_prod]
    have hinner_eq : (fun y : Fin 0 → WitnessOmega ↦
        ∫ x : WitnessOmega, (if (x, y).1.1 = 0 then (-33 / 5120 : ℝ) else (11 / 5120 : ℝ))
          ∂witnessMu) = fun _ ↦ (-11 / 2560 : ℝ) := funext fun _ ↦ by
      rw [integral_witnessMu_of_fst_const _ (fun _ _ ↦ rfl) hint_u]; norm_num
    rw [hinner_eq, integral_const, smul_eq_mul, Measure.real_def, hpi0, ENNReal.toReal_one,
      one_mul]
  rw [hpair, integral_congr_ae hF₁₁_ae, configMeasure_def, integral_prod _ hint_prod] at hzero
  simp_rw [hinner_eval] at hzero
  rw [hlift0, hval0] at hzero
  norm_num at hzero

/-- **Erratum 2 (`\label{scacu}` / `\label{rrrls}` / `\label{skrrc}`, `main.tex:685-719`)**:
1. The printed scattering cumulant definitions omit the initial environment distribution
   `F_{0+s+n}^0`: already at `t = 0, s = 1` on `witnessSystem` (`witnessFenv 1 = 1/16`), omitting
   `F_{0+1}^0` replaces `correlationFunctional ... 1 F₁₀` by `16 • correlationFunctional ... 1 F₁₀`.
2. Replacing `T(t)⁻¹` by the single free tracer inverse
   `E₀(-t) = e^{-t\Lambda^{*[\diamond]}(\diamond)}` omits the Neumann inversion
   `(1 + K(t))⁻¹ = ∑_{k=0}^∞ (-K(t))^k`: for small `t > 0` at `ε = 1`, `‖K(t)‖ < 1` holds yet
   `K(t) ≠ 0`, `T(t) ≠ E₀(t)`, and `T(t)⁻¹ ≠ E₀(-t)`. -/
theorem erratum_scacu_missing_env_and_neumann :
    ∃ (μ : Measure (EntityState (Fin 2) ℝ)) (_ : SigmaFinite μ)
      (sys : TwoBodyOpenSystem (EntityState (Fin 2) ℝ) μ)
      (F₁₀ : StateSector (EntityState (Fin 2) ℝ) μ 0)
      (F_env : ∀ n : ℕ, Lp ℝ 1 (Measure.pi fun _ : Fin n ↦ μ))
      (hF_env : ∀ n (σ : Equiv.Perm (Fin n)),
        Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ)
          (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ EntityState (Fin 2) ℝ) σ.symm)
          (measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) σ.symm) (F_env n) = F_env n)
      (g : ∀ n : ℕ, BoundedBorelMap (Config (EntityState (Fin 2) ℝ) n) ℝ)
      (hg_sym : ∀ n, IsEnvSymmetric (g n))
      (F_noEnv : ∀ n : ℕ, Lp ℝ 1 (Measure.pi fun _ : Fin n ↦ μ))
      (hF_noEnv : ∀ n (σ : Equiv.Perm (Fin n)),
        Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ)
          (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ EntityState (Fin 2) ℝ) σ.symm)
          (measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) σ.symm) (F_noEnv n) = F_noEnv n)
      (hK0 : ‖tracerPerturbationOp sys 1 0 F_env hF_env g hg_sym‖ < 1),
      ((F_noEnv 1 : (Fin 1 → EntityState (Fin 2) ℝ) → ℝ) =ᵐ[Measure.pi fun _ : Fin 1 ↦ μ] 1 ∧
        correlatedSectorState μ F_noEnv hF_noEnv g hg_sym F₁₀ 1 ≠
          correlationFunctional sys 1 0 F_env hF_env g hg_sym hK0 1 F₁₀) ∧
      (fokkerPlanckCollisionOp sys (correlatedSectorState μ F_env hF_env g hg_sym F₁₀ 1) ≠ 0 ∧
        ∃ t : ℝ, 0 < t ∧
          ∃ hKt : ‖tracerPerturbationOp sys 1 t F_env hF_env g hg_sym‖ < 1,
            evolvedTracerState sys 1 t F₁₀ F_env hF_env g hg_sym ≠
              tracerFreeSectorExp sys 1 t F₁₀ ∧
            tracerPerturbationOp sys 1 t F_env hF_env g hg_sym
              (tracerFreeSectorExp sys 1 t F₁₀) ≠ 0 ∧
            invTracerEvolutionOp sys 1 t F_env hF_env g hg_sym hKt ≠
              tracerFreeSectorExp sys 1 (-t)) := by
  let F_noEnv : ∀ n : ℕ, Lp ℝ 1 (Measure.pi fun _ : Fin n ↦ witnessMu) :=
    fun n ↦ Lp.const 1 (Measure.pi fun _ : Fin n ↦ witnessMu) (1 : ℝ)
  refine ⟨witnessMu, inferInstance, witnessSystem, witnessF10, witnessFenv, witnessFenv_sym,
    witnessG, witnessG_sym, F_noEnv, constFenv_sym 1, witness_perturbation_lt_one,
    ⟨Lp.coeFn_const (p := 1) (μ := Measure.pi fun _ : Fin 1 ↦ witnessMu) (1 : ℝ), ?_⟩,
    ⟨witness_fokkerPlanckCollision_ne_zero, ?_⟩⟩
  · let F₁₁ := correlatedSectorState witnessMu witnessFenv witnessFenv_sym witnessG witnessG_sym
      witnessF10 1
    have hcf0 : correlationFunctional witnessSystem 1 0 witnessFenv witnessFenv_sym witnessG
        witnessG_sym witness_perturbation_lt_one 1 witnessF10 = F₁₁ := by
      have ht0 : evolvedTracerState witnessSystem 1 0 witnessF10 witnessFenv witnessFenv_sym
          witnessG witnessG_sym = witnessF10 :=
        (theorem2_fokkerPlanck_kinetic_cauchy witnessSystem zero_le_one witnessF10
          witnessFenv witnessFenv_sym witnessG witnessG_sym witnessFenv_zero_ae
          witnessG_zero_eq witness_env_summable2).1
      calc correlationFunctional witnessSystem 1 0 witnessFenv witnessFenv_sym witnessG
            witnessG_sym witness_perturbation_lt_one 1 witnessF10
          = correlationFunctional witnessSystem 1 0 witnessFenv witnessFenv_sym witnessG
              witnessG_sym witness_perturbation_lt_one 1
              (evolvedTracerState witnessSystem 1 0 witnessF10 witnessFenv witnessFenv_sym
                witnessG witnessG_sym) := by rw [ht0]
        _ = evolvedReducedSector witnessSystem 1 0
              (correlatedSectorState witnessMu witnessFenv witnessFenv_sym witnessG witnessG_sym
                witnessF10) 1 :=
            correlationFunctional_evolvedTracerState witnessSystem witnessFenv witnessFenv_sym
              witnessG witnessG_sym zero_le_one le_rfl witnessF10 witnessFenv_zero_ae
              witnessG_zero_eq witness_env_summable2 witness_perturbation_lt_one 1
        _ = F₁₁ := evolvedReducedSector_zero_time _ _ _ 1
    have hsmul : correlatedSectorState witnessMu F_noEnv (constFenv_sym 1) witnessG witnessG_sym
        witnessF10 1 = (16 : ℝ) • F₁₁ := by
      apply Subtype.ext; apply Lp.ext_iff.2
      have h1 : (fun x : Config WitnessOmega 1 ↦ F_noEnv 1 x.2) =ᵐ[configMeasure witnessMu 1]
          fun _ ↦ (1 : ℝ) := by
        rw [configMeasure_def]
        exact Measure.quasiMeasurePreserving_snd.ae_eq_comp
          (Lp.coeFn_const (p := 1) (μ := Measure.pi fun _ : Fin 1 ↦ witnessMu) (1 : ℝ))
      have h16 : (fun x : Config WitnessOmega 1 ↦ witnessFenv 1 x.2) =ᵐ[configMeasure witnessMu 1]
          fun _ ↦ (1 / 16 : ℝ) := by
        rw [configMeasure_def]
        exact Measure.quasiMeasurePreserving_snd.ae_eq_comp
          (Lp.coeFn_const (p := 1) (μ := Measure.pi fun _ : Fin 1 ↦ witnessMu) (1 / 16 : ℝ))
      filter_upwards [coeFn_correlatedSectorState witnessMu F_noEnv (constFenv_sym 1) witnessG
          witnessG_sym witnessF10 1,
        coeFn_correlatedSectorState witnessMu witnessFenv witnessFenv_sym witnessG witnessG_sym
          witnessF10 1,
        Lp.coeFn_smul (16 : ℝ) F₁₁.1, h1, h16] with x hno hyes hsm ha1 ha16
      have ha1' : F_noEnv 1 x.2 = 1 := ha1
      have ha16' : witnessFenv 1 x.2 = 1 / 16 := ha16
      rw [Submodule.coe_smul, hsm, Pi.smul_apply, smul_eq_mul, hno, hyes, ha1', ha16']
      ring
    have hF₁₁_ne : F₁₁ ≠ 0 := by
      have hnorm_pos : (1 / 32 : ℝ) ≤ ‖F₁₁‖ := by
        change (1 / 32 : ℝ) ≤ ‖F₁₁.1‖
        rw [L1.norm_eq_integral_norm]
        have h16 : (fun x : Config WitnessOmega 1 ↦ witnessFenv 1 x.2) =ᵐ[configMeasure witnessMu 1]
            fun _ ↦ (1 / 16 : ℝ) := by
          rw [configMeasure_def]
          exact Measure.quasiMeasurePreserving_snd.ae_eq_comp
            (Lp.coeFn_const (p := 1) (μ := Measure.pi fun _ : Fin 1 ↦ witnessMu) (1 / 16 : ℝ))
        have hint_low : Integrable (fun x : Config WitnessOmega 1 ↦
              (1 / 64 : ℝ) * ‖tracerDensity witnessMu witnessF10 x.1‖)
            (configMeasure witnessMu 1) := by
          rw [configMeasure_def]
          exact ((L1.integrable_coeFn (tracerDensity witnessMu witnessF10)).norm.comp_fst
            (Measure.pi fun _ : Fin 1 ↦ witnessMu)).const_mul (1 / 64 : ℝ)
        have hle_ae : (fun x : Config WitnessOmega 1 ↦
              (1 / 64 : ℝ) * ‖tracerDensity witnessMu witnessF10 x.1‖) ≤ᵐ[configMeasure witnessMu 1]
            fun x : Config WitnessOmega 1 ↦ ‖F₁₁.1 x‖ := by
          filter_upwards [coeFn_correlatedSectorState witnessMu witnessFenv witnessFenv_sym
            witnessG witnessG_sym witnessF10 1, h16] with x hx1 hx2
          have hg_low : (1 / 4 : ℝ) ≤ witnessG 1 x := by
            have hv : witnessG 1 x = if x.1.1 = (x.2 0).1 then (1 / 2 : ℝ) else 1 / 4 := by
              change (BoundedBorelMap.ofFunction _ _ _) x = _
              rw [BoundedBorelMap.ofFunction_apply]
            rw [hv]; split_ifs <;> norm_num
          have hx2' : witnessFenv 1 x.2 = 1 / 16 := hx2
          rw [hx1, hx2', norm_mul, norm_mul,
            Real.norm_of_nonneg (by linarith : 0 ≤ witnessG 1 x),
            Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16)]
          calc (1 / 64 : ℝ) * ‖tracerDensity witnessMu witnessF10 x.1‖
              = (1 / 4 : ℝ) * (‖tracerDensity witnessMu witnessF10 x.1‖ * (1 / 16)) := by ring
            _ ≤ witnessG 1 x * (‖tracerDensity witnessMu witnessF10 x.1‖ * (1 / 16)) := by gcongr
        have hint_val : (∫ x : Config WitnessOmega 1,
            (1 / 64 : ℝ) * ‖tracerDensity witnessMu witnessF10 x.1‖
              ∂(configMeasure witnessMu 1)) = 1 / 32 := by
          rw [integral_const_mul, configMeasure_def]
          have hpm := integral_prod_mul (μ := witnessMu)
            (ν := Measure.pi fun _ : Fin 1 ↦ witnessMu)
            (fun u ↦ ‖tracerDensity witnessMu witnessF10 u‖) (fun _ ↦ (1 : ℝ))
          simp only [mul_one] at hpm
          rw [hpm, ← L1.norm_eq_integral_norm (tracerDensity witnessMu witnessF10),
            norm_tracerDensity, norm_witnessF10_eq_one, one_mul, integral_const, smul_eq_mul,
            mul_one, Measure.real_def, Measure.pi_univ, Fin.prod_univ_one, witnessMu_univ]
          norm_num
        rw [← hint_val]
        exact integral_mono_ae hint_low (L1.integrable_coeFn F₁₁.1).norm hle_ae
      intro h0
      rw [h0] at hnorm_pos
      norm_num at hnorm_pos
    rw [hcf0, hsmul]
    intro heq
    have h15 : ((15 : ℝ) • F₁₁) = 0 := by
      have h16 : (15 : ℝ) • F₁₁ + (1 : ℝ) • F₁₁ = (16 : ℝ) • F₁₁ :=
        (add_smul (15 : ℝ) 1 F₁₁).symm.trans (by norm_num)
      rw [one_smul] at h16
      have hadd : (15 : ℝ) • F₁₁ + F₁₁ = 0 + F₁₁ := by rw [h16, heq, zero_add]
      exact add_right_cancel hadd
    exact hF₁₁_ne ((smul_eq_zero.1 h15).resolve_left (by norm_num))
  · have h_neq : ∃ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
        evolvedTracerState witnessSystem 1 t witnessF10 witnessFenv witnessFenv_sym witnessG
          witnessG_sym ≠ tracerFreeSectorExp witnessSystem 1 t witnessF10 := by
      by_contra h_all
      push Not at h_all
      have ht0 : evolvedTracerState witnessSystem 1 0 witnessF10 witnessFenv witnessFenv_sym
          witnessG witnessG_sym = witnessF10 := by
        have h := (theorem2_fokkerPlanck_kinetic_cauchy witnessSystem zero_le_one witnessF10
          witnessFenv witnessFenv_sym witnessG witnessG_sym witnessFenv_zero_ae
          witnessG_zero_eq witness_env_summable2).1
        dsimp only at h
        exact h
      have h0_eq : evolvedTracerState witnessSystem 1 0 witnessF10 witnessFenv witnessFenv_sym
          witnessG witnessG_sym = tracerFreeSectorExp witnessSystem 1 0 witnessF10 := by
        rw [ht0, tracerFreeSectorExp_zero, ContinuousLinearMap.id_apply]
      have h_ev : (fun τ : ℝ ↦ evolvedTracerState witnessSystem 1 τ witnessF10 witnessFenv
            witnessFenv_sym witnessG witnessG_sym) =ᶠ[𝓝[Set.Ici 0] (0 : ℝ)]
          fun τ : ℝ ↦ tracerFreeSectorExp witnessSystem 1 τ witnessF10 := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
          self_mem_nhdsWithin] with τ hτ_lt (hτ_ge : 0 ≤ τ)
        rcases eq_or_lt_of_le hτ_ge with rfl | hτ_pos
        · exact h0_eq
        · exact h_all τ ⟨hτ_pos, hτ_lt⟩
      have hd1 := ((theorem2_fokkerPlanck_kinetic_cauchy witnessSystem zero_le_one witnessF10
          witnessFenv witnessFenv_sym witnessG witnessG_sym witnessFenv_zero_ae
          witnessG_zero_eq witness_env_summable2).2.2.2.1 witness_norm_env_sum le_rfl).1
      dsimp only at hd1
      have hd2 : HasDerivWithinAt (fun τ : ℝ ↦ tracerFreeSectorExp witnessSystem 1 τ witnessF10)
          (twoBodyDualGenerator witnessSystem 1 0 witnessF10) (Set.Ici 0) 0 := by
        have hd := hasDerivAt_evolveStateSector witnessSystem 1 0 witnessF10 0
        rw [evolveStateSector_zero] at hd
        simp_rw [tracerFreeSectorExp_def]
        exact hd.hasDerivWithinAt
      have heq_deriv := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Set.Ici 0)
        (hd1.congr_of_eventuallyEq h_ev.symm h0_eq.symm) hd2
      rw [ht0, evolvedReducedSector_zero_time, fokkerPlanckRhs_def, one_smul] at heq_deriv
      have hcol0 : fokkerPlanckCollisionOp witnessSystem
          (correlatedSectorState witnessMu witnessFenv witnessFenv_sym witnessG witnessG_sym
            witnessF10 1) = 0 := by
        have h := congrArg (· - twoBodyDualGenerator witnessSystem 1 0 witnessF10) heq_deriv
        simpa using h
      exact witness_fokkerPlanckCollision_ne_zero hcol0
    obtain ⟨t, ht_mem, ht_neq⟩ := h_neq
    have hKt : ‖tracerPerturbationOp witnessSystem 1 t witnessFenv witnessFenv_sym witnessG
        witnessG_sym‖ < 1 := by
      refine norm_tracerPerturbationOp_lt_one witnessSystem witnessFenv witnessFenv_sym witnessG
        witnessG_sym zero_le_one ht_mem.1.le witness_env_summable2 ?_
      let term : ℕ → ℝ := fun m ↦ ‖witnessG m‖ * ‖witnessFenv m‖
      have hterm_zero : ∀ k : ℕ, 2 ≤ k → term k = 0 := fun k hk ↦ by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
        dsimp only [term]
        rw [witnessFenv_add_two_norm_zero, mul_zero]
      have hsum_val : (∑' n : ℕ, (2 : ℝ) ^ (n + 2) * term (n + 1)) ≤ 1 / 2 := by
        rw [tsum_eq_single 0]
        · have hF1 : ‖witnessFenv 1‖ = (1 / 8 : ℝ) := norm_witnessFenv_one
          have hG1 : ‖witnessG 1‖ ≤ 1 := by
            refine (BoundedBorelMap.norm_le zero_le_one).2 fun x ↦ ?_
            have hv : witnessG 1 x = if x.1.1 = (x.2 0).1 then (1 / 2 : ℝ) else 1 / 4 := by
              change (BoundedBorelMap.ofFunction _ _ _) x = _
              rw [BoundedBorelMap.ofFunction_apply]
            rw [hv, Real.norm_eq_abs]; split_ifs <;> norm_num
          have hmul : term 1 ≤ 1 / 8 :=
            (mul_le_mul hG1 hF1.le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
          rw [show (0 + 1 : ℕ) = 1 from rfl]
          calc (2 : ℝ) ^ (0 + 2) * term 1
              = 4 * term 1 := by norm_num
            _ ≤ 4 * (1 / 8) := by gcongr
            _ = 1 / 2 := by norm_num
        · intro n hn
          rw [hterm_zero (n + 1) (by omega), mul_zero]
      have hexp_lt : Real.exp (2 * |t| * max 0 witnessSystem.rateTracerBound) < 2 := by
        have hb : witnessSystem.rateTracerBound = 1 / 2 := rfl
        rw [hb, max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_pos ht_mem.1]
        have hlt1 : 2 * t * (1 / 2) < 1 / 2 := by linarith [ht_mem.2]
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
          rw [← Real.exp_nat_mul]
          norm_num
          exact lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        exact (Real.exp_lt_exp.2 hlt1).trans hexp_half
      refine (mul_le_mul_of_nonneg_left hsum_val (Real.exp_nonneg _)).trans_lt ?_
      linarith
    have hK_neq : tracerPerturbationOp witnessSystem 1 t witnessFenv witnessFenv_sym witnessG
        witnessG_sym (tracerFreeSectorExp witnessSystem 1 t witnessF10) ≠ 0 := by
      intro h0
      apply ht_neq
      rw [← tracerEvolutionOp_apply witnessSystem witnessFenv witnessFenv_sym witnessG witnessG_sym
          zero_le_one ht_mem.1.le witness_env_summable2 witnessF10,
        tracerEvolutionOp_eq_one_add_mul witnessSystem witnessFenv witnessFenv_sym witnessG
          witnessG_sym zero_le_one ht_mem.1.le witnessFenv_zero_ae witnessG_zero_eq
          witness_env_summable2,
        ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        add_apply, one_apply_eq_self, h0, add_zero]
    have hinv_neq : invTracerEvolutionOp witnessSystem 1 t witnessFenv witnessFenv_sym witnessG
        witnessG_sym hKt ≠ tracerFreeSectorExp witnessSystem 1 (-t) := by
      intro heq
      apply ht_neq
      have h1 : invTracerEvolutionOp witnessSystem 1 t witnessFenv witnessFenv_sym witnessG
          witnessG_sym hKt (evolvedTracerState witnessSystem 1 t witnessF10 witnessFenv
            witnessFenv_sym witnessG witnessG_sym) = witnessF10 := by
        rw [← tracerEvolutionOp_apply witnessSystem witnessFenv witnessFenv_sym witnessG
          witnessG_sym zero_le_one ht_mem.1.le witness_env_summable2 witnessF10]
        exact invTracerEvolutionOp_tracerEvolutionOp witnessSystem witnessFenv witnessFenv_sym
          witnessG witnessG_sym zero_le_one ht_mem.1.le witnessFenv_zero_ae witnessG_zero_eq
          witness_env_summable2 hKt witnessF10
      rw [heq] at h1
      have h2' := congrArg (tracerFreeSectorExp witnessSystem 1 t) h1
      rw [← ContinuousLinearMap.comp_apply, ← tracerFreeSectorExp_add, add_neg_cancel,
        tracerFreeSectorExp_zero, ContinuousLinearMap.id_apply] at h2'
      exact h2'
    exact ⟨t, ht_mem.1, hKt, ht_neq, hK_neq, hinv_neq⟩

/-- **Erratum 3 (`\label{avmar-12}`, `main.tex:735-740`)**: the printed domain
`(\mathcal{J} \times \mathcal{U})^s` omits the tracer factor `(\mathcal{J} \times \mathcal{U})`,
which is strictly smaller in total mass (`2 ^ s ≠ 2 ^ (1 + s)`) than the actual `(1 + s)`-fold
integration domain `(Fin s → EntityState (Fin 2) ℝ)` vs `Config (EntityState (Fin 2) ℝ) s` over
which `F_{1+s}` is integrated (`d\mathbf{u}\, d\mathbf{u}_1 \cdots d\mathbf{u}_s`). -/
theorem erratum_avmar12_missing_tracer_integral (s : ℕ) :
    ∃ μ : Measure (EntityState (Fin 2) ℝ),
      (Measure.pi fun _ : Fin s ↦ μ) Set.univ = (2 : ℝ≥0∞) ^ s ∧
      (configMeasure μ s) Set.univ = (2 : ℝ≥0∞) ^ (1 + s) ∧
      (Measure.pi fun _ : Fin s ↦ μ) Set.univ ≠ (configMeasure μ s) Set.univ := by
  refine ⟨witnessMu, ?_⟩
  have hpi : (Measure.pi fun _ : Fin s ↦ witnessMu) Set.univ = (2 : ℝ≥0∞) ^ s := by
    rw [Measure.pi_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, witnessMu_univ]
  have hcfg : (configMeasure witnessMu s) Set.univ = (2 : ℝ≥0∞) ^ (1 + s) := by
    rw [configMeasure_def, ← Set.univ_prod_univ, Measure.prod_prod, witnessMu_univ, hpi,
      pow_add, pow_one]
  refine ⟨hpi, hcfg, fun heq ↦ ?_⟩
  rw [hpi, hcfg] at heq
  have hreal := congrArg ENNReal.toReal heq
  simp only [ENNReal.toReal_pow, ENNReal.toReal_ofNat] at hreal
  have hlt : (2 : ℝ) ^ s < (2 : ℝ) ^ (1 + s) := by
    rw [pow_add, pow_one]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) s]
  linarith

/-- **Erratum 5 (`B^{(1)}(0)`, `main.tex:509-511`)**: the printed tuple
`B^{(1)}(0) = (0, O_{1+0}(\mathbf{u}), O_{0+1}(\mathbf{u}_1), 0, ...)` inserts a spurious leading
`0` into sector `B_{1+0}` and shifts `O_{1+0}` to `B_{1+1}` and `O_{0+1}` to `B_{1+2}`, falsifying
`\label{af}` (`main.tex:514-518`) at `s = 0, t = 0`, additivity `O_{1+1} = O_{1+0} + O_{0+1}`, and
`\label{avmar-11}` (`main.tex:726-731`) at `t = 0`. The repaired `additiveReducedObservable`
satisfies all three. -/
theorem erratum_additive_leading_zero :
    ∃ (μ : Measure (EntityState (Fin 2) ℝ)) (_ : SigmaFinite μ)
      (sys : TwoBodyOpenSystem (EntityState (Fin 2) ℝ) μ)
      (F₁₀ : StateSector (EntityState (Fin 2) ℝ) μ 0)
      (F_env : ∀ n : ℕ, Lp ℝ 1 (Measure.pi fun _ : Fin n ↦ μ))
      (hF_env : ∀ n (σ : Equiv.Perm (Fin n)),
        Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ)
          (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ EntityState (Fin 2) ℝ) σ.symm)
          (measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) σ.symm) (F_env n) = F_env n)
      (g : ∀ n : ℕ, BoundedBorelMap (Config (EntityState (Fin 2) ℝ) n) ℝ)
      (hg_sym : ∀ n, IsEnvSymmetric (g n))
      (hK0 : ‖tracerPerturbationOp sys 1 0 F_env hF_env g hg_sym‖ < 1)
      (O₁₀ : ObservableSector (EntityState (Fin 2) ℝ) 0)
      (O₀₁ : BoundedBorelMap (EntityState (Fin 2) ℝ) ℝ)
      (B_lit : ObservableSeq (EntityState (Fin 2) ℝ) 1 zero_lt_one),
      O₁₀ ≠ 0 ∧
      O₀₁ ≠ 0 ∧
      B_lit.term 0 = 0 ∧
      (∀ x : Config (EntityState (Fin 2) ℝ) 1, (B_lit.term 1).1 x = O₁₀.1 (x.1, Fin.elim0)) ∧
      (∀ x : Config (EntityState (Fin 2) ℝ) 2, (B_lit.term 2).1 x = O₀₁ (x.2 0)) ∧
      (∀ n : ℕ, B_lit.term (n + 3) = 0) ∧
      ((evolveReducedSeq sys zero_le_one 0 B_lit).term 0).1 ≠
        obsCumulant sys 1 0 (∅ : Finset (Fin 0)) Finset.univ (Finset.disjoint_empty_left _)
          (liftEnvSubsetCLM (∅ : Finset (Fin 0)) O₁₀.1) ∧
      (∃ x : Config (EntityState (Fin 2) ℝ) 1,
        (unreducedObsTerm B_lit.term 1).1 x ≠ O₁₀.1 (x.1, Fin.elim0) + O₀₁ (x.2 0)) ∧
      ((∑' s : ℕ, (1 / (s ! : ℝ)) * sectorPairing μ
          ((evolveReducedSeq sys zero_le_one 0 B_lit).term s)
          (correlatedSectorState μ F_env hF_env g hg_sym F₁₀ s)) ≠
        (∫ x : Config (EntityState (Fin 2) ℝ) 0, O₁₀.1 x *
          (evolvedTracerState sys 1 0 F₁₀ F_env hF_env g hg_sym).1 x ∂(configMeasure μ 0)) +
        (∫ x : Config (EntityState (Fin 2) ℝ) 1, O₀₁ (x.2 0) *
          (correlationFunctional sys 1 0 F_env hF_env g hg_sym hK0 1
            (evolvedTracerState sys 1 0 F₁₀ F_env hF_env g hg_sym)).1 x
            ∂(configMeasure μ 1))) ∧
      (((evolveReducedSeq sys zero_le_one 0
          (additiveReducedObservable (γ := 1) (hγ := zero_lt_one) O₁₀ O₀₁)).term 0).1 =
        obsCumulant sys 1 0 (∅ : Finset (Fin 0)) Finset.univ (Finset.disjoint_empty_left _)
          (liftEnvSubsetCLM (∅ : Finset (Fin 0)) O₁₀.1) ∧
        (∑' s : ℕ, (1 / (s ! : ℝ)) * sectorPairing μ
          ((evolveReducedSeq sys zero_le_one 0
            (additiveReducedObservable (γ := 1) (hγ := zero_lt_one) O₁₀ O₀₁)).term s)
          (correlatedSectorState μ F_env hF_env g hg_sym F₁₀ s)) =
        (∫ x : Config (EntityState (Fin 2) ℝ) 0, O₁₀.1 x *
          (evolvedTracerState sys 1 0 F₁₀ F_env hF_env g hg_sym).1 x ∂(configMeasure μ 0)) +
        (∫ x : Config (EntityState (Fin 2) ℝ) 1, O₀₁ (x.2 0) *
          (correlationFunctional sys 1 0 F_env hF_env g hg_sym hK0 1
            (evolvedTracerState sys 1 0 F₁₀ F_env hF_env g hg_sym)).1 x
            ∂(configMeasure μ 1))) := by
  let O₀₁ : BoundedBorelMap WitnessOmega ℝ := BoundedBorelMap.const (1 / 2 : ℝ)
  let proj0 : Config WitnessOmega 1 → Config WitnessOmega 0 := fun x ↦ (x.1, Fin.elim0)
  have hproj0 : Measurable proj0 :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun i ↦ Fin.elim0 i)
  let b1 : ObservableSector WitnessOmega 1 :=
    ObservableSector.ofFunction (fun x : Config WitnessOmega 1 ↦ witnessObs0.1 (x.1, Fin.elim0))
      (witnessObs0.1.measurable.comp hproj0)
      ⟨1, zero_le_one, fun x ↦ by
        change ‖(ObservableSector.ofFunction _ _ _ _).1 (x.1, Fin.elim0)‖ ≤ 1
        rw [ObservableSector.ofFunction_apply, Real.norm_eq_abs]; split_ifs <;> norm_num⟩
      (by rw [isEnvSymmetric_iff]; intro σ x; simp [permuteEnv_apply])
  let b2 : ObservableSector WitnessOmega 2 :=
    ObservableSector.ofFunction (fun _ : Config WitnessOmega 2 ↦ (1 / 2 : ℝ)) measurable_const
      ⟨1 / 2, by norm_num, fun _ ↦ by rw [Real.norm_eq_abs]; norm_num⟩
      (by rw [isEnvSymmetric_iff]; intro _ _; rfl)
  let litTerm : ∀ n : ℕ, ObservableSector WitnessOmega n
    | 0 => 0 | 1 => b1 | 2 => b2 | _ + 3 => 0
  have hb1_norm : ‖b1‖ ≤ 1 := by
    change ‖b1.1‖ ≤ 1
    exact (BoundedBorelMap.norm_le zero_le_one).2 fun x ↦ by
      change ‖(ObservableSector.ofFunction _ _ _ _).1 x‖ ≤ 1
      rw [ObservableSector.ofFunction_apply]
      change ‖(ObservableSector.ofFunction _ _ _ _).1 (x.1, Fin.elim0)‖ ≤ 1
      rw [ObservableSector.ofFunction_apply, Real.norm_eq_abs]; split_ifs <;> norm_num
  have hb2_norm : ‖b2‖ ≤ 1 / 2 := by
    change ‖b2.1‖ ≤ 1 / 2
    exact (BoundedBorelMap.norm_le (by norm_num)).2 fun x ↦ by
      change ‖(ObservableSector.ofFunction _ _ _ _).1 x‖ ≤ 1 / 2
      rw [ObservableSector.ofFunction_apply, Real.norm_eq_abs]; norm_num
  let B_lit : ObservableSeq WitnessOmega 1 zero_lt_one :=
    { term := litTerm
      bddAbove := by
        refine ⟨1, ?_⟩
        rintro _ ⟨n, rfl⟩
        rcases n with _ | _ | _ | n
        · simp [litTerm]
        · simpa [litTerm] using hb1_norm
        · change (1 : ℝ) ^ 2 / ((2 : ℕ)! : ℝ) * ‖litTerm 2‖ ≤ 1
          rw [show litTerm 2 = b2 from rfl]
          exact (mul_le_mul (show (1 : ℝ) ^ 2 / ((2 : ℕ)! : ℝ) ≤ 1 / 2 by norm_num)
            hb2_norm (norm_nonneg _) (by norm_num)).trans (by norm_num)
        · simp [litTerm] }
  have hb1_apply : ∀ x : Config WitnessOmega 1,
      (B_lit.term 1).1 x = witnessObs0.1 (x.1, Fin.elim0) := fun x ↦ by
    change (ObservableSector.ofFunction _ _ _ _).1 x = _
    rw [ObservableSector.ofFunction_apply]
  have hb2_apply : ∀ x : Config WitnessOmega 2, (B_lit.term 2).1 x = O₀₁ (x.2 0) := fun x ↦ by
    change (ObservableSector.ofFunction _ _ _ _).1 x = (BoundedBorelMap.const (1 / 2 : ℝ)) (x.2 0)
    rw [ObservableSector.ofFunction_apply, BoundedBorelMap.const_apply]
  have haf0 : witnessObs0.1 = obsCumulant witnessSystem 1 0 (∅ : Finset (Fin 0)) Finset.univ
      (Finset.disjoint_empty_left _) (liftEnvSubsetCLM (∅ : Finset (Fin 0)) witnessObs0.1) := by
    have h := evolveReducedSector_additiveReducedObservable (γ := 1) (hγ := zero_lt_one)
      witnessSystem 1 0 witnessObs0 O₀₁ 0
    rw [evolveReducedSector_zero_time, additiveReducedObservable_zero,
      Finset.sum_eq_zero fun j _ ↦ Fin.elim0 j, add_zero] at h
    exact h
  refine ⟨witnessMu, inferInstance, witnessSystem, witnessF10, witnessFenv, witnessFenv_sym,
    witnessG, witnessG_sym, witness_perturbation_lt_one, witnessObs0, O₀₁, B_lit,
    ?_, ?_, rfl, hb1_apply, hb2_apply, fun _ ↦ rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have heval := congrArg (fun b : ObservableSector WitnessOmega 0 ↦
      b.1 (((0 : Fin 2), 0), Fin.elim0)) h0
    change (ObservableSector.ofFunction _ _ _ _).1 _ = (0 : BoundedBorelMap _ ℝ) _ at heval
    rw [ObservableSector.ofFunction_apply, BoundedBorelMap.zero_apply] at heval; norm_num at heval
  · intro h0
    have heval := congrArg (fun f : BoundedBorelMap WitnessOmega ℝ ↦ f ((0 : Fin 2), 0)) h0
    change (BoundedBorelMap.const (1 / 2 : ℝ) : BoundedBorelMap WitnessOmega ℝ) _ =
      (0 : BoundedBorelMap WitnessOmega ℝ) _ at heval
    rw [BoundedBorelMap.const_apply, BoundedBorelMap.zero_apply] at heval; norm_num at heval
  · rw [evolveReducedSeq_zero]
    change (0 : ObservableSector WitnessOmega 0).1 ≠ _
    rw [Submodule.coe_zero, ← haf0]
    intro h0
    have heval := congrArg (fun f : BoundedBorelMap (Config WitnessOmega 0) ℝ ↦
      f (((0 : Fin 2), 0), Fin.elim0)) h0
    change (0 : BoundedBorelMap _ ℝ) _ = (ObservableSector.ofFunction _ _ _ _).1 _ at heval
    rw [BoundedBorelMap.zero_apply, ObservableSector.ofFunction_apply] at heval; norm_num at heval
  · refine ⟨(((0 : Fin 2), 0), fun _ ↦ ((0 : Fin 2), 0)), ?_⟩
    rw [unreducedObsTerm_apply]
    have hK_cases : (Finset.univ : Finset (Finset (Fin 1))) = {∅, Finset.univ} := by
      ext K; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases Finset.eq_empty_or_nonempty K with rfl | ⟨i, hi⟩
      · left; rfl
      · right; exact Finset.eq_univ_iff_forall.2 fun j ↦ by rwa [Subsingleton.elim j i]
    have hne : (∅ : Finset (Fin 1)) ≠ Finset.univ := by
      intro h; have := congrArg Finset.card h; simp at this
    rw [hK_cases, Finset.sum_pair hne]
    have h0 : (B_lit.term #(∅ : Finset (Fin 1))).1
        (restrictEnv ∅ ((((0 : Fin 2), 0), fun _ ↦ ((0 : Fin 2), 0)) : Config WitnessOmega 1)) =
        0 := (by rintro _ rfl _; rfl :
      ∀ {m : ℕ} (hm : m = 0) (z : Config WitnessOmega m), (B_lit.term m).1 z = 0)
      Finset.card_empty _
    have h1 : (B_lit.term #(Finset.univ : Finset (Fin 1))).1
        (restrictEnv Finset.univ ((((0 : Fin 2), 0), fun _ ↦ ((0 : Fin 2), 0)) :
          Config WitnessOmega 1)) = 1 := by
      have hcard : #(Finset.univ : Finset (Fin 1)) = 1 := by simp
      rw [(by rintro _ rfl z; exact hb1_apply z :
        ∀ {m : ℕ} (hm : m = 1) (z : Config WitnessOmega m),
          (B_lit.term m).1 z = witnessObs0.1 (z.1, Fin.elim0)) hcard _]
      change (ObservableSector.ofFunction _ _ _ _).1 _ = 1
      rw [ObservableSector.ofFunction_apply, restrictEnv_apply]; norm_num
    have ho10 : witnessObs0.1 (((0 : Fin 2), 0), Fin.elim0) = 1 := by
      change (ObservableSector.ofFunction _ _ _ _).1 _ = 1
      rw [ObservableSector.ofFunction_apply]; norm_num
    have ho01 : O₀₁ ((0 : Fin 2), 0) = 1 / 2 := BoundedBorelMap.const_apply _ _
    rw [h0, h1, ho10, ho01]; norm_num
  · rw [evolveReducedSeq_zero]
    let F₁₀t := evolvedTracerState witnessSystem 1 0 witnessF10 witnessFenv witnessFenv_sym
      witnessG witnessG_sym
    let Fc := correlatedSectorState witnessMu witnessFenv witnessFenv_sym witnessG witnessG_sym
      witnessF10
    have h_lhs_eq : (∑' s : ℕ, (1 / (s ! : ℝ)) * sectorPairing witnessMu (B_lit.term s) (Fc s)) =
        sectorPairing witnessMu b1 (Fc 1) := by
      rw [tsum_eq_single 1]
      · simp; rfl
      · intro s hs
        rcases s with _ | _ | s
        · have h0b : B_lit.term 0 = 0 := rfl
          rw [h0b, sectorPairing_def, Submodule.coe_zero]
          simp
        · exact absurd rfl hs
        · have hnorm0 : ‖Fc (s + 2)‖ = 0 := by
            have hle := norm_correlatedSectorState_le witnessMu witnessFenv witnessFenv_sym
              witnessG witnessG_sym witnessF10 (s + 2)
            rw [witnessFenv_add_two_norm_zero, mul_zero, zero_mul] at hle
            exact le_antisymm hle (norm_nonneg _)
          have hzero : Fc (s + 2) = 0 := norm_eq_zero.1 hnorm0
          rw [hzero, sectorPairing_def]
          have hint0 : (∫ x : Config WitnessOmega (s + 2),
              (B_lit.term (s + 2)).1 x * (0 : StateSector WitnessOmega witnessMu (s + 2)).1 x
                ∂(configMeasure witnessMu (s + 2))) = 0 :=
            integral_eq_zero_of_ae ((Lp.coeFn_zero ℝ 1 _).mono fun x hx ↦ by
              change (B_lit.term (s + 2)).1 x * (0 : Lp ℝ 1 _) x = 0
              rw [hx, Pi.zero_apply, mul_zero])
          rw [hint0, mul_zero]
    have h_lhs_le : (∑' s : ℕ, (1 / (s ! : ℝ)) * sectorPairing witnessMu (B_lit.term s) (Fc s)) ≤
        1 / 16 := by
      rw [h_lhs_eq]
      have hG1 : ‖witnessG 1‖ ≤ 1 / 2 := (BoundedBorelMap.norm_le (by norm_num)).2 fun x ↦ by
        have hv : witnessG 1 x = if x.1.1 = (x.2 0).1 then (1 / 2 : ℝ) else 1 / 4 := by
          change (BoundedBorelMap.ofFunction _ _ _) x = _; rw [BoundedBorelMap.ofFunction_apply]
        rw [hv, Real.norm_eq_abs]; split_ifs <;> norm_num
      have hFc1 : ‖Fc 1‖ ≤ 1 / 16 := by
        refine (norm_correlatedSectorState_le witnessMu witnessFenv witnessFenv_sym witnessG
          witnessG_sym witnessF10 1).trans ?_
        rw [norm_witnessFenv_one, norm_witnessF10_eq_one]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hG1 (by norm_num))
          zero_le_one).trans_eq (by norm_num)
      calc sectorPairing witnessMu b1 (Fc 1)
          ≤ |sectorPairing witnessMu b1 (Fc 1)| := le_abs_self _
        _ ≤ ‖b1‖ * ‖Fc 1‖ := abs_sectorPairing_le witnessMu b1 (Fc 1)
        _ ≤ 1 * (1 / 16) := by gcongr
        _ = 1 / 16 := one_mul _
    have ht0 : F₁₀t = witnessF10 :=
      (theorem2_fokkerPlanck_kinetic_cauchy witnessSystem zero_le_one witnessF10 witnessFenv
        witnessFenv_sym witnessG witnessG_sym witnessFenv_zero_ae witnessG_zero_eq
        witness_env_summable2).1
    have hcf1 : correlationFunctional witnessSystem 1 0 witnessFenv witnessFenv_sym witnessG
        witnessG_sym witness_perturbation_lt_one 1 F₁₀t = Fc 1 := by
      rw [correlationFunctional_evolvedTracerState witnessSystem witnessFenv witnessFenv_sym
        witnessG witnessG_sym zero_le_one le_rfl witnessF10 witnessFenv_zero_ae witnessG_zero_eq
        witness_env_summable2 witness_perturbation_lt_one 1, evolvedReducedSector_zero_time]
    have h_int0 : (∫ x : Config WitnessOmega 0,
        witnessObs0.1 x * F₁₀t.1 x ∂(configMeasure witnessMu 0)) = 3 / 4 := by
      rw [ht0]
      have hae_F := StateSector.coeFn_ofIntegrable
        (fun x : Config WitnessOmega 0 ↦ if x.1.1 = 0 then (3 / 4 : ℝ) else (1 / 4 : ℝ))
        integrable_witnessF10Fn (isEnvSymmetric_zero_sector _)
      have hae_prod : (fun x : Config WitnessOmega 0 ↦ witnessObs0.1 x * witnessF10.1 x)
          =ᵐ[configMeasure witnessMu 0]
          fun x : Config WitnessOmega 0 ↦ if x.1.1 = 0 then (3 / 4 : ℝ) else 0 := by
        filter_upwards [hae_F] with x hx
        have hx' : (witnessF10.1 : Config WitnessOmega 0 → ℝ) x =
            if x.1.1 = 0 then (3 / 4 : ℝ) else 1 / 4 := hx
        have ho : witnessObs0.1 x = if x.1.1 = 0 then (1 : ℝ) else 0 := by
          change (ObservableSector.ofFunction _ _ _ _).1 x = _
          rw [ObservableSector.ofFunction_apply]
        rw [ho, hx']; by_cases h0 : x.1.1 = 0 <;> simp [h0]
      have hint_u : Integrable (fun u : WitnessOmega ↦
          if u.1 = 0 then (3 / 4 : ℝ) else 0) witnessMu :=
        Integrable.of_bound (Measurable.ite (measurable_fst (MeasurableSet.singleton 0))
          measurable_const measurable_const).aestronglyMeasurable 1
          (Eventually.of_forall fun _ ↦ by split_ifs <;> norm_num)
      have hint_prod : Integrable (fun x : Config WitnessOmega 0 ↦
          if x.1.1 = 0 then (3 / 4 : ℝ) else 0)
          (witnessMu.prod (Measure.pi fun _ : Fin 0 ↦ witnessMu)) :=
        Integrable.of_bound (Measurable.ite
          ((measurable_fst.comp measurable_fst) (MeasurableSet.singleton 0))
          measurable_const measurable_const).aestronglyMeasurable 1
          (Eventually.of_forall fun _ ↦ by split_ifs <;> norm_num)
      have hpi0 : (Measure.pi fun _ : Fin 0 ↦ witnessMu) Set.univ = 1 := by
        rw [Measure.pi_univ]; simp only [Finset.univ_eq_empty, Finset.prod_empty]
      rw [integral_congr_ae hae_prod, configMeasure_def, integral_prod_symm _ hint_prod]
      have hinner : ∀ y : Fin 0 → WitnessOmega, (∫ x : WitnessOmega,
          (if (x, y).1.1 = 0 then (3 / 4 : ℝ) else 0) ∂witnessMu) = 3 / 4 := fun y ↦ by
        rw [integral_witnessMu_of_fst_const _ (fun _ _ ↦ rfl) hint_u]; norm_num
      simp_rw [hinner, integral_const, smul_eq_mul, Measure.real_def, hpi0, ENNReal.toReal_one,
        one_mul]
    have h_int1 : 0 ≤ ∫ x : Config WitnessOmega 1, O₀₁ (x.2 0) *
        (correlationFunctional witnessSystem 1 0 witnessFenv witnessFenv_sym witnessG
          witnessG_sym witness_perturbation_lt_one 1 F₁₀t).1 x ∂(configMeasure witnessMu 1) := by
      rw [hcf1]
      refine integral_nonneg_of_ae ?_
      have h16 : (fun x : Config WitnessOmega 1 ↦ witnessFenv 1 x.2) =ᵐ[configMeasure witnessMu 1]
          fun _ ↦ (1 / 16 : ℝ) := by
        rw [configMeasure_def]
        exact Measure.quasiMeasurePreserving_snd.ae_eq_comp
          (Lp.coeFn_const (p := 1) (μ := Measure.pi fun _ : Fin 1 ↦ witnessMu) (1 / 16 : ℝ))
      have hae_F := StateSector.coeFn_ofIntegrable
        (fun x : Config WitnessOmega 0 ↦ if x.1.1 = 0 then (3 / 4 : ℝ) else (1 / 4 : ℝ))
        integrable_witnessF10Fn (isEnvSymmetric_zero_sector _)
      have hae_nonneg0 : ∀ᵐ x : Config WitnessOmega 0 ∂(configMeasure witnessMu 0),
          0 ≤ tracerDensity witnessMu witnessF10 x.1 := by
        filter_upwards [coeFn_tracerDensity_fst_ae_witness witnessF10, hae_F] with x hx1 hx2
        have hx2' : (witnessF10.1 : Config WitnessOmega 0 → ℝ) x =
            if x.1.1 = 0 then (3 / 4 : ℝ) else 1 / 4 := hx2
        rw [hx1, hx2']; split_ifs <;> norm_num
      let S : Set WitnessOmega := {u | tracerDensity witnessMu witnessF10 u < 0}
      have hS_null : witnessMu S = 0 := by
        have hprod0 : (configMeasure witnessMu 0) (S ×ˢ Set.univ) = 0 := by
          rw [Set.prod_univ]
          simpa [S, not_le] using ae_iff.1 hae_nonneg0
        have hpi0 : (Measure.pi fun _ : Fin 0 ↦ witnessMu) Set.univ = 1 := by
          rw [Measure.pi_univ]; simp only [Finset.univ_eq_empty, Finset.prod_empty]
        rw [configMeasure_def, Measure.prod_prod, hpi0, mul_one] at hprod0
        exact hprod0
      have hae_nonneg_u : ∀ᵐ u : WitnessOmega ∂witnessMu,
          0 ≤ tracerDensity witnessMu witnessF10 u :=
        ae_iff.2 (by simpa [S, not_le] using hS_null)
      have hae_tr : ∀ᵐ x : Config WitnessOmega 1 ∂(configMeasure witnessMu 1),
          0 ≤ tracerDensity witnessMu witnessF10 x.1 := by
        rw [configMeasure_def]
        exact Measure.quasiMeasurePreserving_fst.ae hae_nonneg_u
      filter_upwards [coeFn_correlatedSectorState witnessMu witnessFenv witnessFenv_sym
        witnessG witnessG_sym witnessF10 1, h16, hae_tr] with x hx1 hx2 htr
      have hg1 : 0 ≤ witnessG 1 x := by
        have hv : witnessG 1 x = if x.1.1 = (x.2 0).1 then (1 / 2 : ℝ) else 1 / 4 := by
          change (BoundedBorelMap.ofFunction _ _ _) x = _; rw [BoundedBorelMap.ofFunction_apply]
        rw [hv]; split_ifs <;> norm_num
      have hx2' : witnessFenv 1 x.2 = 1 / 16 := hx2
      have ho01 : O₀₁ (x.2 0) = 1 / 2 := BoundedBorelMap.const_apply _ _
      rw [hx1, hx2', ho01]
      positivity
    change (∑' s : ℕ, (1 / (s ! : ℝ)) * sectorPairing witnessMu (B_lit.term s) (Fc s)) ≠ _ + _
    have h_rhs_ge : (3 / 4 : ℝ) ≤ (∫ x : Config WitnessOmega 0,
        witnessObs0.1 x * F₁₀t.1 x ∂(configMeasure witnessMu 0)) +
        ∫ x : Config WitnessOmega 1, O₀₁ (x.2 0) *
          (correlationFunctional witnessSystem 1 0 witnessFenv witnessFenv_sym witnessG
            witnessG_sym witness_perturbation_lt_one 1 F₁₀t).1 x
            ∂(configMeasure witnessMu 1) := by linarith [h_int0, h_int1]
    exact ne_of_lt (by dsimp only [F₁₀t] at h_rhs_ge; linarith [h_lhs_le, h_rhs_ge])
  · rw [evolveReducedSeq_zero]
    change ((additiveReducedObservable (γ := 1) (hγ := zero_lt_one) witnessObs0 O₀₁).term 0).1 = _
    rw [additiveReducedObservable_zero]
    exact haf0
  · exact seqPairing_additive_correlationFunctional witnessSystem zero_le_one 0 witnessObs0 O₀₁
      witnessF10 witnessFenv witnessFenv_sym witnessG witnessG_sym witnessFenv_zero_ae
      witnessG_zero_eq witness_env_summable2 witness_perturbation_lt_one

end ErrataCounterexamples

end

end Papers.arxiv_2412_09137
