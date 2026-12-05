module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Kamihigashi, John Stachurski,
   "Quantitative convergence rates for stochastically monotone Markov chains", arXiv:2409.19874,
   https://arxiv.org/abs/2409.19874, DOI: https://doi.org/10.1017/jpr.2025.10055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19874.ConvergenceTheorem
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.Prod

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stochastic Recursive Sequences (`arXiv:2409.19874`, Section 4.2)

Formalizes Section 4.2 (`Stochastic Recursive Sequences`) of Takashi Kamihigashi
and John Stachurski, *Quantitative convergence rates for stochastically monotone Markov chains*
(`arXiv:2409.19874`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_19874.srsKernel`: the Markov kernel `Q(x, B) = phi {w | F x w ∈ B}`
  associated with a stochastic recursive sequence `X_{t+1} = F(X_t, W_{t+1})` (`\eqref{eq:srs}`).
* `Papers.arxiv_2409_19874.isStochasticallyMonotoneKernel_srsKernel`: monotonicity of
  `x ↦ F x w` for all `w` implies `IsStochasticallyMonotoneKernel (srsKernel F hF phi)`.
* `Papers.arxiv_2409_19874.isMarkovProcess_srs`: a recursive sequence driven by shocks
  `W_{t+1} ~ phi` independent of `ℱ t` is `Markov-(srsKernel F hF phi, μ)`.
* `Papers.arxiv_2409_19874.srsOrderMixLower`: the computable lower bound
  `e = inf_{(x, x') ∈ C × C} (phi × phi){(w, w') | F x' w' ≤ F x w}` (`\eqref{eq:lbe}`).
* `Papers.arxiv_2409_19874.srsOrderMixLower_le_partialStochDom` and
  `Papers.arxiv_2409_19874.srsOrderMixLower_le_smallSetOrderMixEps`: the lower bound chain
  `e ≤ α(Q_x, Q_{x'}) ≤ ε` (`\eqref{eq:ele}`).
* `Papers.arxiv_2409_19874.kolmogorovMetric_srs_iterLeftMarkovOp_le`: quantitative
  convergence corollary of Theorem 3.1 for monotone stochastic recursive sequences.

## Source correspondence

* `ocb2.tex` Section 4.2 (`\label{ss:srs}`, lines 771–817):
  `\eqref{eq:srs}`, `\eqref{eq:lbe}`, `\eqref{eq:ele}`.

## Formalization Notes

* Line 809 writes `$X' = F(x', W)$` after introducing independent draws `$W, W' \sim \phi$`,
  meaning `$X' = F(x', W')$`.
* Line 814 (`\eqref{eq:ele}`) writes
  `$\mathbb{P}\{X' \preceq X\} \leq \alpha(Q(x, \cdot), Q(x', \cdot))$`, whereas by
  `\eqref{eq:alo}` this bounds `$\alpha(Q(x', \cdot), Q(x, \cdot))$`; by symmetry of `C × C`,
  `$e \leq \epsilon \leq \alpha(Q(x, \cdot), Q(x', \cdot))$` holds for all `(x, x') ∈ C × C`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_19874

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Transition Kernel of a Stochastic Recursive Sequence (`\eqref{eq:srs}`) -/

section SRSKernel

variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]

/-- Markov transition kernel `Q(x, B) = phi {w | F x w ∈ B}` associated with a stochastic
recursive sequence `X_{t+1} = F(X_t, W_{t+1})` with i.i.d. shock law `phi` (`\eqref{eq:srs}`). -/
def srsKernel (F : X → W → X) (hF : Measurable (Function.uncurry F)) (phi : Measure W) :
    Kernel X X :=
  Kernel.mapOfMeasurable (Kernel.id ×ₖ Kernel.const X phi) (Function.uncurry F) hF

/-- Definitional unfolding of `srsKernel`. -/
theorem srsKernel_def (F : X → W → X) (hF : Measurable (Function.uncurry F)) (phi : Measure W) :
    srsKernel F hF phi = (Kernel.id ×ₖ Kernel.const X phi).map (Function.uncurry F) := by
  exact Kernel.mapOfMeasurable_eq_map _ hF

/-- Fiberwise probability measure of `srsKernel`: `(srsKernel F hF phi) x = phi.map (F x)`. -/
@[simp]
theorem srsKernel_apply (F : X → W → X) (hF : Measurable (Function.uncurry F)) (phi : Measure W)
    [SFinite phi] (x : X) :
    srsKernel F hF phi x = phi.map (F x) := by
  rw [srsKernel_def, Kernel.map_apply _ hF, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.prod_eq_of_sfinite,
    Measure.dirac_bind Measurable.map_prodMk_left, Measure.map_map hF measurable_prodMk_left]
  rfl

/-- Set-evaluation formula `srsKernel F hF phi x B = phi {w | F x w ∈ B}` (`ocb2.tex:790`). -/
theorem srsKernel_apply_mem (F : X → W → X) (hF : Measurable (Function.uncurry F))
    (phi : Measure W) [SFinite phi] (x : X) {B : Set X} (hB : MeasurableSet B) :
    srsKernel F hF phi x B = phi {w | F x w ∈ B} := by
  have hFx : Measurable (F x) := hF.comp measurable_prodMk_left
  rw [srsKernel_apply, Measure.map_apply hFx hB]
  rfl

/-- `srsKernel F hF phi` is a Markov kernel whenever `phi` is a probability measure. -/
instance isMarkovKernel_srsKernel (F : X → W → X) (hF : Measurable (Function.uncurry F))
    (phi : Measure W) [IsProbabilityMeasure phi] : IsMarkovKernel (srsKernel F hF phi) := by
  rw [srsKernel_def]
  exact Kernel.IsMarkovKernel.map _ hF

/-- Right Markov operator action of `srsKernel`: `(Q g)(x) = ∫ w, g (F x w) ∂phi`. -/
theorem rightMarkovOp_srsKernel_eq (F : X → W → X) (hF : Measurable (Function.uncurry F))
    (phi : Measure W) [SFinite phi] {g : X → ℝ} (hg : Measurable g) (x : X) :
    rightMarkovOp (srsKernel F hF phi) g x = ∫ w, g (F x w) ∂phi := by
  rw [rightMarkovOp_def, srsKernel_apply]
  exact integral_map (hF.comp measurable_prodMk_left).aemeasurable hg.aestronglyMeasurable

/-- Geometric-drift characterization for `srsKernel` in terms of `phi`-expectations. -/
theorem isGeometricDrift_srsKernel_iff (F : X → W → X) (hF : Measurable (Function.uncurry F))
    (phi : Measure W) [SFinite phi] {V : X → ℝ} (hV_meas : Measurable V) {lam beta : ℝ} :
    IsGeometricDrift (srsKernel F hF phi) V lam beta ↔
      0 ≤ lam ∧ 0 ≤ beta ∧ (∀ x, 1 ≤ V x) ∧
        (∀ x, Integrable (fun w ↦ V (F x w)) phi) ∧
        ∀ x, ∫ w, V (F x w) ∂phi ≤ lam * V x + beta := by
  rw [isGeometricDrift_iff]
  refine ⟨fun ⟨hlam, hbeta, _, h1, hint, hdrift⟩ ↦ ⟨hlam, hbeta, h1, fun x ↦ ?_, fun x ↦ ?_⟩,
    fun ⟨hlam, hbeta, h1, hint, hdrift⟩ ↦ ⟨hlam, hbeta, hV_meas, h1, fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · have hFx : Measurable (F x) := hF.comp measurable_prodMk_left
    exact (integrable_map_measure hV_meas.aestronglyMeasurable hFx.aemeasurable).mp
      (by simpa [srsKernel_apply] using hint x)
  · simpa only [rightMarkovOp_srsKernel_eq F hF phi hV_meas x] using hdrift x
  · have hFx : Measurable (F x) := hF.comp measurable_prodMk_left
    rw [srsKernel_apply]
    exact (integrable_map_measure hV_meas.aestronglyMeasurable hFx.aemeasurable).mpr (hint x)
  · simpa only [rightMarkovOp_srsKernel_eq F hF phi hV_meas x] using hdrift x

/-- If `x ↦ F x w` is monotone for every `w`, then `srsKernel F hF phi` is stochastically
monotone (`ocb2.tex:792`). -/
theorem isStochasticallyMonotoneKernel_srsKernel [Preorder X] (F : X → W → X)
    (hF : Measurable (Function.uncurry F)) (phi : Measure W) [SFinite phi]
    (hmono : ∀ w, Monotone (fun x ↦ F x w)) :
    IsStochasticallyMonotoneKernel (srsKernel F hF phi) := by
  refine isStochasticallyMonotoneKernel_iff.mpr fun x y hxy ↦ ?_
  rw [srsKernel_apply, srsKernel_apply]
  have hFx : Measurable (F x) := hF.comp measurable_prodMk_left
  have hFy : Measurable (F y) := hF.comp measurable_prodMk_left
  refine isStochasticallyDominated_iff.mpr ⟨?_, fun U hU_meas hU_upper ↦ ?_⟩
  · simp [Measure.map_apply hFx MeasurableSet.univ, Measure.map_apply hFy MeasurableSet.univ]
  · rw [Measure.map_apply hFx hU_meas, Measure.map_apply hFy hU_meas]
    exact measure_mono fun w hw ↦ hU_upper (hmono w hxy) hw

/-- An adapted stochastic recursive sequence `X_{t+1} = F(X_t, W_{t+1})` driven by shocks
`W_{t+1} ~ phi` independent of `ℱ t` is a `Markov-(srsKernel F hF phi, μ)` process. -/
theorem isMarkovProcess_srs {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {Xproc : ℕ → Ω → X} {Wproc : ℕ → Ω → W}
    (F : X → W → X) (hF : Measurable (Function.uncurry F)) (phi : Measure W)
    [IsProbabilityMeasure phi] {μ : Measure X} (hX_adp : Adapted ℱ Xproc)
    (hX0 : HasLaw (Xproc 0) μ P) (hW_law : ∀ t : ℕ, HasLaw (Wproc (t + 1)) phi P)
    (hW_indep : ∀ t : ℕ,
      Indep (MeasurableSpace.comap (Wproc (t + 1)) inferInstance) (ℱ t) P)
    (hsrs : ∀ t ω, Xproc (t + 1) ω = F (Xproc t ω) (Wproc (t + 1) ω)) :
    IsMarkovProcess P ℱ Xproc (srsKernel F hF phi) μ := by
  refine isMarkovProcess_iff.mpr ⟨‹_›, hX_adp, hX0, fun t h hh_meas ⟨C, hh_bdd⟩ ↦ ?_⟩
  have hX_meas : ∀ s, Measurable (Xproc s) := fun s ↦ (hX_adp s).mono (ℱ.le s) le_rfl
  have hint : Integrable (fun ω ↦ h (Xproc (t + 1) ω)) P :=
    .of_bound (hh_meas.comp (hX_meas (t + 1))).aestronglyMeasurable C
      (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hh_bdd _)
  have hQ_meas : StronglyMeasurable (rightMarkovOp (srsKernel F hF phi) h) :=
    hh_meas.stronglyMeasurable.integral_kernel
  have hrhs_meas :
      StronglyMeasurable[ℱ t] (fun ω ↦ rightMarkovOp (srsKernel F hF phi) h (Xproc t ω)) :=
    hQ_meas.comp_measurable (hX_adp t)
  have hrhs_bdd : ∀ y, |rightMarkovOp (srsKernel F hF phi) h y| ≤ max 0 C := fun y ↦ by
    have hy_int : Integrable h (srsKernel F hF phi y) :=
      .of_bound hh_meas.aestronglyMeasurable C
        (.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hh_bdd z)
    calc |rightMarkovOp (srsKernel F hF phi) h y|
        ≤ ∫ z, |h z| ∂(srsKernel F hF phi y) := by
          simpa [rightMarkovOp_def, Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := srsKernel F hF phi y) h
      _ ≤ ∫ _, max 0 C ∂(srsKernel F hF phi y) := integral_mono hy_int.norm
          (integrable_const _) fun z ↦ (hh_bdd z).trans (le_max_right 0 C)
      _ = max 0 C := by simp [probReal_univ]
  have hrhs_int :
      Integrable (fun ω ↦ rightMarkovOp (srsKernel F hF phi) h (Xproc t ω)) P :=
    .of_bound (hrhs_meas.mono (ℱ.le t)).aestronglyMeasurable (max 0 C)
      (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hrhs_bdd _)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le t) hint
    (fun _ _ _ ↦ hrhs_int.integrableOn) (fun A hA _ ↦ ?_)
    hrhs_meas.aestronglyMeasurable).symm
  classical
  let g : Ω → ℝ × X := fun ω ↦ (A.indicator (1 : Ω → ℝ) ω, Xproc t ω)
  have hg_ft : Measurable[ℱ t] g := (measurable_const.indicator hA).prodMk (hX_adp t)
  have hg_meas : Measurable g := hg_ft.mono (ℱ.le t) le_rfl
  have hW_ae : AEMeasurable (Wproc (t + 1)) P := (hW_law t).aemeasurable
  have hind : Wproc (t + 1) ⟂ᵢ[P] g :=
    (IndepFun_iff_Indep (Wproc (t + 1)) g P).mpr
      (indep_of_indep_of_le_right (hW_indep t) (measurable_iff_comap_le.mp hg_ft))
  have hmap : P.map (fun ω ↦ (Wproc (t + 1) ω, g ω)) = phi.prod (P.map g) := by
    rw [hind.map_prod_eq_prod_map_map hW_ae hg_meas.aemeasurable, (hW_law t).map_eq]
  let φ : W × (ℝ × X) → ℝ := fun p ↦ p.2.1 * h (F p.2.2 p.1)
  have hφ_meas : Measurable φ :=
    (measurable_fst.comp measurable_snd).mul
      (hh_meas.comp (hF.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst)))
  have h_eq_lhs : ∀ ω, φ (Wproc (t + 1) ω, g ω) =
      A.indicator (fun ω ↦ h (Xproc (t + 1) ω)) ω := fun ω ↦ by
    dsimp only [φ, g]
    rw [← hsrs t ω]
    by_cases hω : ω ∈ A <;> simp [hω]
  have hφ_P_int : Integrable (fun ω ↦ φ (Wproc (t + 1) ω, g ω)) P := by
    rw [show (fun ω ↦ φ (Wproc (t + 1) ω, g ω)) =
        A.indicator (fun ω ↦ h (Xproc (t + 1) ω)) from funext h_eq_lhs]
    exact hint.indicator (ℱ.le t A hA)
  have hφ_prod_int : Integrable φ (phi.prod (P.map g)) := by
    rw [← hmap]
    exact (integrable_map_measure hφ_meas.aestronglyMeasurable
      (hW_ae.prodMk hg_meas.aemeasurable)).mpr hφ_P_int
  have hlhs_eq : ∫ ω in A, h (Xproc (t + 1) ω) ∂P = ∫ p, φ p ∂(phi.prod (P.map g)) := by
    rw [← integral_indicator (ℱ.le t A hA), ← funext h_eq_lhs, ← hmap,
      integral_map (hW_ae.prodMk hg_meas.aemeasurable) hφ_meas.aestronglyMeasurable]
  have hrhs_eq : ∫ ω in A, rightMarkovOp (srsKernel F hF phi) h (Xproc t ω) ∂P =
      ∫ z, ∫ w, φ (w, z) ∂phi ∂(P.map g) := by
    have heq : (fun ω ↦ A.indicator (1 : Ω → ℝ) ω *
        rightMarkovOp (srsKernel F hF phi) h (Xproc t ω)) =
        A.indicator (fun ω ↦ rightMarkovOp (srsKernel F hF phi) h (Xproc t ω)) := by
      ext ω
      by_cases hω : ω ∈ A <;> simp [hω]
    rw [← integral_indicator (ℱ.le t A hA), ← heq]
    have hmap_g : ∫ z, z.1 * rightMarkovOp (srsKernel F hF phi) h z.2 ∂(P.map g) =
        ∫ ω, A.indicator (1 : Ω → ℝ) ω *
          rightMarkovOp (srsKernel F hF phi) h (Xproc t ω) ∂P :=
      integral_map hg_meas.aemeasurable
        (measurable_fst.mul (hQ_meas.measurable.comp measurable_snd)).aestronglyMeasurable
    rw [← hmap_g]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only [φ]
    rw [integral_const_mul, rightMarkovOp_srsKernel_eq F hF phi hh_meas z.2]
  rw [hlhs_eq, hrhs_eq, integral_prod_symm _ hφ_prod_int]

end SRSKernel

/-! ### Lower Bound `\eqref{eq:lbe}` and Convergence Corollary (`\eqref{eq:ele}`) -/

section SRSLowerBound

variable {X W : Type*}

/-- Computable order-mixing lower bound (`\eqref{eq:lbe}`, `ocb2.tex:797–805`):
`e = inf_{(x, x') ∈ C × C} (phi × phi){(w, w') | F x' w' ≤ F x w}`, taking `1` when `C` is
empty. -/
def srsOrderMixLower [Preorder X] [MeasurableSpace W]
    (F : X → W → X) (C : Set X) (phi : Measure W) : ℝ :=
  @ite ℝ C.Nonempty (Classical.propDecidable _)
    (sInf ((fun p : X × X ↦
      (phi.prod phi).real {q : W × W | F p.2 q.2 ≤ F p.1 q.1}) '' (C ×ˢ C))) 1

/-- Definitional unfolding of `srsOrderMixLower`. -/
theorem srsOrderMixLower_def [Preorder X] [MeasurableSpace W]
    (F : X → W → X) (C : Set X) (phi : Measure W) :
    srsOrderMixLower F C phi =
      @ite ℝ C.Nonempty (Classical.propDecidable _)
        (sInf ((fun p : X × X ↦
          (phi.prod phi).real {q : W × W | F p.2 q.2 ≤ F p.1 q.1}) '' (C ×ˢ C))) 1 := by rfl

/-- When `C` is nonempty, `srsOrderMixLower F C phi` equals the infimum over `C ×ˢ C`. -/
theorem srsOrderMixLower_eq_sInf [Preorder X] [MeasurableSpace W]
    (F : X → W → X) {C : Set X} (hC : C.Nonempty) (phi : Measure W) :
    srsOrderMixLower F C phi =
      sInf ((fun p : X × X ↦
        (phi.prod phi).real {q : W × W | F p.2 q.2 ≤ F p.1 q.1}) '' (C ×ˢ C)) := by
  classical
  rw [srsOrderMixLower_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hC h

/-- For an empty small set, `srsOrderMixLower F ∅ phi = 1`. -/
@[simp]
theorem srsOrderMixLower_empty [Preorder X] [MeasurableSpace W]
    (F : X → W → X) (phi : Measure W) :
    srsOrderMixLower F (∅ : Set X) phi = 1 := by
  classical
  rw [srsOrderMixLower_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h not_nonempty_empty

/-- When `C` is not nonempty, `srsOrderMixLower F C phi = 1`. -/
theorem srsOrderMixLower_eq_one_of_not_nonempty [Preorder X]
    [MeasurableSpace W] (F : X → W → X) {C : Set X} (hC : ¬ C.Nonempty) (phi : Measure W) :
    srsOrderMixLower F C phi = 1 := by
  classical
  rw [srsOrderMixLower_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hC

/-- Nonnegativity of `srsOrderMixLower F C phi`. -/
theorem srsOrderMixLower_nonneg [Preorder X] [MeasurableSpace W]
    (F : X → W → X) (C : Set X) (phi : Measure W) :
    0 ≤ srsOrderMixLower F C phi := by
  by_cases hC : C.Nonempty
  · rw [srsOrderMixLower_eq_sInf F hC phi]
    refine Real.sInf_nonneg ?_
    rintro r ⟨p, -, rfl⟩
    exact measureReal_nonneg
  · rw [srsOrderMixLower_eq_one_of_not_nonempty F hC phi]
    exact zero_le_one

/-- Upper bound `srsOrderMixLower F C phi ≤ 1` when `phi` is a probability measure. -/
theorem srsOrderMixLower_le_one [Preorder X] [MeasurableSpace W]
    (F : X → W → X) (C : Set X) (phi : Measure W) [IsProbabilityMeasure phi] :
    srsOrderMixLower F C phi ≤ 1 := by
  by_cases hC : C.Nonempty
  · obtain ⟨x, hx⟩ := hC
    rw [srsOrderMixLower_eq_sInf F ⟨x, hx⟩ phi]
    have hbdd :
        BddBelow ((fun p : X × X ↦
          (phi.prod phi).real {q : W × W | F p.2 q.2 ≤ F p.1 q.1}) '' (C ×ˢ C)) := by
      refine ⟨0, ?_⟩
      rintro r ⟨p, -, rfl⟩
      exact measureReal_nonneg
    exact (csInf_le hbdd ⟨(x, x), ⟨hx, hx⟩, rfl⟩).trans
      ((measureReal_mono (subset_univ _)).trans_eq probReal_univ)
  · rw [srsOrderMixLower_eq_one_of_not_nonempty F hC phi]

/-- Pointwise upper bound `srsOrderMixLower F C phi ≤ (phi.prod phi).real ...` on `C ×ˢ C`. -/
theorem srsOrderMixLower_le_apply [Preorder X] [MeasurableSpace W]
    (F : X → W → X) (C : Set X) (phi : Measure W) {p : X × X} (hp : p ∈ C ×ˢ C) :
    srsOrderMixLower F C phi ≤
      (phi.prod phi).real {q : W × W | F p.2 q.2 ≤ F p.1 q.1} := by
  rw [srsOrderMixLower_eq_sInf F ⟨p.1, hp.1⟩ phi]
  refine csInf_le ⟨0, ?_⟩ ⟨p, hp, rfl⟩
  rintro r ⟨q, -, rfl⟩
  exact measureReal_nonneg

/-- Lower-bound introduction rule for `srsOrderMixLower F C phi`. -/
theorem le_srsOrderMixLower [Preorder X] [MeasurableSpace W]
    (F : X → W → X) (C : Set X) (phi : Measure W) {c : ℝ} (hc1 : c ≤ 1)
    (hc : ∀ p ∈ C ×ˢ C,
      c ≤ (phi.prod phi).real {q : W × W | F p.2 q.2 ≤ F p.1 q.1}) :
    c ≤ srsOrderMixLower F C phi := by
  by_cases hC : C.Nonempty
  · rw [srsOrderMixLower_eq_sInf F hC phi]
    refine le_csInf ((hC.prod hC).image _) ?_
    rintro r ⟨p, hp, rfl⟩
    exact hc p hp
  · rw [srsOrderMixLower_eq_one_of_not_nonempty F hC phi]
    exact hc1

/-- Nonnegativity of `1 - srsOrderMixLower F C phi` when `phi` is a probability measure. -/
theorem one_sub_srsOrderMixLower_nonneg [Preorder X] [MeasurableSpace W]
    (F : X → W → X) (C : Set X) (phi : Measure W) [IsProbabilityMeasure phi] :
    0 ≤ 1 - srsOrderMixLower F C phi :=
  sub_nonneg.mpr (srsOrderMixLower_le_one F C phi)

/-- **First inequality of `\eqref{eq:ele}`**: for any `x, x' ∈ C`,
`srsOrderMixLower F C phi ≤ partialStochDom (srsKernel F hF phi x) (srsKernel F hF phi x')`. -/
theorem srsOrderMixLower_le_partialStochDom [MeasurableSpace X] [Preorder X] [MeasurableSpace W]
    (F : X → W → X) (hF : Measurable (Function.uncurry F)) (C : Set X) (phi : Measure W)
    [IsProbabilityMeasure phi] {x x' : X} (hx : x ∈ C) (hx' : x' ∈ C) :
    srsOrderMixLower F C phi ≤
      partialStochDom (srsKernel F hF phi x) (srsKernel F hF phi x') := by
  let g : W × W → X × X := fun q ↦ (F x q.2, F x' q.1)
  have hFx : Measurable (F x) := hF.comp measurable_prodMk_left
  have hFx' : Measurable (F x') := hF.comp measurable_prodMk_left
  have hg1 : Measurable fun q : W × W ↦ F x q.2 := hFx.comp measurable_snd
  have hg2 : Measurable fun q : W × W ↦ F x' q.1 := hFx'.comp measurable_fst
  have hg : Measurable g := hg1.prodMk hg2
  let ρ : Measure (X × X) := (phi.prod phi).map g
  have hρ : TauCeti.IsCoupling ρ (srsKernel F hF phi x) (srsKernel F hF phi x') := by
    rw [srsKernel_apply, srsKernel_apply]
    exact TauCeti.isCoupling_map_prodMk_of_measurePreserving
      ((hFx.measurePreserving phi).comp (measurePreserving_snd (μ := phi) (ν := phi)))
      ((hFx'.measurePreserving phi).comp (measurePreserving_fst (μ := phi) (ν := phi)))
  have h_le_ρ : (phi.prod phi).real {q : W × W | F x q.2 ≤ F x' q.1} ≤
      ρ.real (orderGraph X) := by
    rw [measureReal_def, measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top ρ (orderGraph X)) ?_
    have hpre : {q : W × W | F x q.2 ≤ F x' q.1} = g ⁻¹' orderGraph X := rfl
    rw [hpre]
    exact Measure.le_map_apply hg.aemeasurable (orderGraph X)
  calc srsOrderMixLower F C phi
      ≤ (phi.prod phi).real {q : W × W | F (x', x).2 q.2 ≤ F (x', x).1 q.1} :=
        srsOrderMixLower_le_apply F C phi ⟨hx', hx⟩
    _ = (phi.prod phi).real {q : W × W | F x q.2 ≤ F x' q.1} := rfl
    _ ≤ ρ.real (orderGraph X) := h_le_ρ
    _ ≤ partialStochDom (srsKernel F hF phi x) (srsKernel F hF phi x') :=
        measureReal_orderGraph_le_partialStochDom hρ

/-- **Second inequality of `\eqref{eq:ele}`**: `e ≤ ε` for the SRS kernel `srsKernel F hF phi`. -/
theorem srsOrderMixLower_le_smallSetOrderMixEps [MeasurableSpace X] [Preorder X]
    [MeasurableSpace W] (F : X → W → X) (hF : Measurable (Function.uncurry F))
    (C : Set X) (phi : Measure W) [IsProbabilityMeasure phi] :
    srsOrderMixLower F C phi ≤ smallSetOrderMixEps (srsKernel F hF phi) C := by
  refine le_smallSetOrderMixEps (srsKernel F hF phi) C (srsOrderMixLower_le_one F C phi) ?_
  rintro ⟨x, x'⟩ ⟨hx, hx'⟩
  exact srsOrderMixLower_le_partialStochDom F hF C phi hx hx'

/-- **Convergence rate for monotone stochastic recursive sequences** (Theorem 3.1 +
`\eqref{eq:ele}`): replaces `1 - ε` by `1 - srsOrderMixLower F (driftSmallSet V d) phi`. -/
theorem kolmogorovMetric_srs_iterLeftMarkovOp_le
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [PartialOrder X] [OrderClosedTopology X] [MeasurableSpace W]
    (F : X → W → X) (hF : Measurable (Function.uncurry F)) (phi : Measure W)
    [IsProbabilityMeasure phi] (hmono : ∀ w, Monotone (fun x ↦ F x w))
    {V : X → ℝ} {lam beta d : ℝ} (hV : IsGeometricDrift (srsKernel F hF phi) V lam beta)
    (hd : 1 ≤ d) (μ μ' : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hμ : Integrable V μ) (hμ' : Integrable V μ') (j t : ℕ) :
    kolmogorovMetric (iterLeftMarkovOp μ (srsKernel F hF phi) t)
        (iterLeftMarkovOp μ' (srsKernel F hF phi) t) ≤
      (1 - srsOrderMixLower F (driftSmallSet V d) phi) ^ j +
        driftGamma lam beta d ^ t * d ^ ((j : ℤ) - 1) * driftH V μ μ' := by
  have hQ := isStochasticallyMonotoneKernel_srsKernel F hF phi hmono
  have hbase := kolmogorovMetric_iterLeftMarkovOp_le (srsKernel F hF phi) hQ hV hd μ μ'
    hμ hμ' j t
  have hpow :
      (1 - smallSetOrderMixEps (srsKernel F hF phi) (driftSmallSet V d)) ^ j ≤
        (1 - srsOrderMixLower F (driftSmallSet V d) phi) ^ j :=
    pow_le_pow_left₀ (one_sub_smallSetOrderMixEps_nonneg _ _)
      (sub_le_sub_left (srsOrderMixLower_le_smallSetOrderMixEps F hF _ phi) 1) j
  linarith

/-- Extended-nonnegative convergence rate for monotone stochastic recursive sequences without
integrability hypotheses on `V`. -/
theorem kolmogorovMetric_srs_iterLeftMarkovOp_le_ennreal
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [PartialOrder X] [OrderClosedTopology X] [MeasurableSpace W]
    (F : X → W → X) (hF : Measurable (Function.uncurry F)) (phi : Measure W)
    [IsProbabilityMeasure phi] (hmono : ∀ w, Monotone (fun x ↦ F x w))
    {V : X → ℝ} {lam beta d : ℝ} (hV : IsGeometricDrift (srsKernel F hF phi) V lam beta)
    (hd : 1 ≤ d) (μ μ' : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (j t : ℕ) :
    ENNReal.ofReal (kolmogorovMetric (iterLeftMarkovOp μ (srsKernel F hF phi) t)
        (iterLeftMarkovOp μ' (srsKernel F hF phi) t)) ≤
      ENNReal.ofReal ((1 - srsOrderMixLower F (driftSmallSet V d) phi) ^ j) +
        ENNReal.ofReal (driftGamma lam beta d ^ t * d ^ ((j : ℤ) - 1)) *
          ennrealDriftH V μ μ' := by
  have hQ := isStochasticallyMonotoneKernel_srsKernel F hF phi hmono
  have hbase := kolmogorovMetric_iterLeftMarkovOp_le_ennreal (srsKernel F hF phi) hQ hV hd
    μ μ' j t
  have hpow :
      (1 - smallSetOrderMixEps (srsKernel F hF phi) (driftSmallSet V d)) ^ j ≤
        (1 - srsOrderMixLower F (driftSmallSet V d) phi) ^ j :=
    pow_le_pow_left₀ (one_sub_smallSetOrderMixEps_nonneg _ _)
      (sub_le_sub_left (srsOrderMixLower_le_smallSetOrderMixEps F hF _ phi) 1) j
  exact hbase.trans (add_le_add (ENNReal.ofReal_le_ofReal hpow) le_rfl)

end SRSLowerBound

end Papers.arxiv_2409_19874
