module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Bresch, Dirk A. Lorenz, Felix
   Schneppe, Maximilian Winkler, "Matrix-Free Stochastic Calculation of Operator Norms Without
   Using Adjoints", arXiv:2410.08297 (v3), https://arxiv.org/abs/2410.08297, DOI:
   https://doi.org/10.1137/25m1772277. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.UniformHitting
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2410_08297.CanonicalAndBenchmarks
public import Papers.arxiv_2410_08297.Defs
public import TauCeti.Analysis.InnerProductSpace.SingularValues
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.Projective
import Papers.arxiv_2410_08297.AlmostSureConvergence
import Papers.arxiv_2410_08297.StepSizeAndAscent

/-!
# Markov Chain Representation and Leading Singular Subspace Convergence
Formalizes the time-homogeneous Markov kernel on $\mathbb{S}^{d-1}$, eigenspace accumulation
points of iterates, and general-multiplicity leading eigenspace convergence
$\mathrm{dist}(E_{\sigma_1}, v^k) \to 0$ (`arXiv:2410.08297v3`).
-/

public section
namespace Papers.arxiv_2410_08297

open scoped InnerProductSpace Real Topology ENNReal
open Filter MeasureTheory Metric Module Preorder ProbabilityTheory
variable {d m : ℕ}
private abbrev Euc (k : ℕ) := EuclideanSpace ℝ (Fin k)
private noncomputable abbrev Sph (d : ℕ) := sphere (0 : Euc d) 1
private abbrev FinD (d : ℕ) := Fin (finrank ℝ (Euc d))
private noncomputable abbrev stepPt (A : Euc d →L[ℝ] Euc m) (v : Sph d) (y : Euc d) : Sph d :=
  ⟨gaussUpdate A v y, mem_sphere_zero_iff_norm.mpr
    (norm_gaussUpdate (mem_sphere_zero_iff_norm.mp v.2) y)⟩
section MarkovChain
/-- Stochastic iterate `algV A v₀ y k ω` viewed on the unit sphere $\mathbb{S}^{d-1}$. -/
noncomputable def algVSphere {Ω : Type*}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ ω, ‖v₀ ω‖ = 1)
    (y : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) :
    sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  ⟨algV A v₀ y k ω, mem_sphere_zero_iff_norm.mpr (norm_algV hv₀ k ω)⟩
/-- Unfolds `algVSphere`. -/
theorem algVSphere_def {Ω : Type*} (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ ω, ‖v₀ ω‖ = 1)
    (y : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) : algVSphere A hv₀ y k =
      fun ω ↦ ⟨algV A v₀ y k ω, mem_sphere_zero_iff_norm.mpr (norm_algV hv₀ k ω)⟩ := by rfl
/-- Coercing `algVSphere A hv₀ y k ω` to $\mathbb{R}^d$ recovers `algV A v₀ y k ω`. -/
@[simp] theorem coe_algVSphere {Ω : Type*}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ ω, ‖v₀ ω‖ = 1)
    (y : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) :
    (algVSphere A hv₀ y k ω : EuclideanSpace ℝ (Fin d)) = algV A v₀ y k ω := by rfl
/-- Measurability of `algVSphere A hv₀ y k`. -/
@[fun_prop] theorem measurable_algVSphere {Ω : Type*} [MeasurableSpace Ω]
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ ω, ‖v₀ ω‖ = 1)
    (y : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hv₀_meas : Measurable v₀)
    (hy_meas : ∀ j, Measurable (y j)) (k : ℕ) : Measurable (algVSphere A hv₀ y k) := by
  rw [algVSphere_def]; exact (measurable_algV hv₀_meas hy_meas k).subtype_mk
private theorem measurable_sphereStep (A : Euc d →L[ℝ] Euc m) :
    Measurable (fun p : Sph d × Euc d ↦ stepPt A p.1 p.2) :=
  (measurable_gaussUpdate A (continuous_subtype_val.measurable.comp measurable_fst)
    measurable_snd).subtype_mk
/-- One-step Markov kernel on $\mathbb{S}^{d-1}$ induced by `gaussUpdate A` and `stdGaussian`. -/
noncomputable def algMarkovKernel (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    Kernel (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  (Kernel.id ×ₖ Kernel.const _ (stdGaussian (EuclideanSpace ℝ (Fin d)))).map (fun p ↦
    ⟨gaussUpdate A p.1 p.2, mem_sphere_zero_iff_norm.mpr (norm_gaussUpdate
      (mem_sphere_zero_iff_norm.mp p.1.2) p.2)⟩)
/-- Unfolds `algMarkovKernel`. -/
theorem algMarkovKernel_def (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    algMarkovKernel A = (Kernel.id ×ₖ Kernel.const _ (stdGaussian (EuclideanSpace ℝ (Fin d)))).map
      (fun p ↦ ⟨gaussUpdate A p.1 p.2, mem_sphere_zero_iff_norm.mpr (norm_gaussUpdate
        (mem_sphere_zero_iff_norm.mp p.1.2) p.2)⟩) := by rfl
/-- `algMarkovKernel A` is a Markov kernel. -/
instance isMarkovKernel_algMarkovKernel
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    IsMarkovKernel (algMarkovKernel A) := by
  rw [algMarkovKernel_def]; exact Kernel.IsMarkovKernel.map _ (measurable_sphereStep A)
/-- Evaluating `algMarkovKernel A` at `v` pushes forward `stdGaussian` along `gaussUpdate A v`. -/
@[simp] theorem algMarkovKernel_apply (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    algMarkovKernel A v = (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun y ↦
      (⟨gaussUpdate A v y, mem_sphere_zero_iff_norm.mpr (norm_gaussUpdate
        (mem_sphere_zero_iff_norm.mp v.2) y)⟩ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
  rw [algMarkovKernel_def, Kernel.map_apply _ (measurable_sphereStep A), Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (measurable_sphereStep A) measurable_prodMk_left]; rfl
/-- Path measure on $(\mathbb{S}^{d-1})^{\mathbb{N}}$ generated by `μ₀`, `algMarkovKernel A`. -/
noncomputable def algTrajMeasure (μ₀ : Measure (sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    Measure (ℕ → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  Kernel.trajMeasure (X := fun _ ↦ sphere (0 : EuclideanSpace ℝ (Fin d)) 1) μ₀
    (Kernel.markovStepKernel (fun _ ↦ algMarkovKernel A))
/-- Unfolds `algTrajMeasure`. -/
theorem algTrajMeasure_def (μ₀ : Measure (sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    algTrajMeasure μ₀ A = Kernel.trajMeasure (X := fun _ ↦ sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
      μ₀ (Kernel.markovStepKernel (fun _ ↦ algMarkovKernel A)) := by rfl
/-- When `μ₀` is a probability measure, `algTrajMeasure μ₀ A` is a probability measure. -/
instance isProbabilityMeasure_algTrajMeasure
    (μ₀ : Measure (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) [IsProbabilityMeasure μ₀]
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    IsProbabilityMeasure (algTrajMeasure μ₀ A) := by rw [algTrajMeasure_def]; infer_instance
private theorem map_pair_step_eq_compProd {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] (A : Euc d →L[ℝ] Euc m) {U : Ω → β}
    {Y : Ω → Euc d} {f : β → Sph d} (hU : Measurable U) (hY : Measurable Y)
    (hf : Measurable f) (hindep : U ⟂ᵢ[P] Y) (hY_law : HasLaw Y (stdGaussian (Euc d)) P) :
    P.map (fun ω ↦ (U ω, stepPt A (f (U ω)) (Y ω))) = (P.map U) ⊗ₘ ((algMarkovKernel A).comap
      f hf) := by
  let g : β × Euc d → β × Sph d := fun p ↦ (p.1, stepPt A (f p.1) p.2)
  have hg : Measurable g := measurable_fst.prodMk ((measurable_sphereStep A).comp
    ((hf.comp measurable_fst).prodMk measurable_snd))
  rw [show (fun ω ↦ (U ω, _)) = g ∘ fun ω ↦ (U ω, Y ω) from rfl, ← Measure.map_map hg
    (hU.prodMk hY), hindep.map_prod_eq_prod_map_map hU.aemeasurable hY.aemeasurable, hY_law.map_eq]
  ext s hs; rw [Measure.map_apply hg hs, Measure.prod_apply (hg hs), Measure.compProd_apply hs]
  refine lintegral_congr fun u ↦ ?_; have hfu : Measurable (fun y : Euc d ↦ stepPt A (f u) y) :=
    (measurable_gaussUpdate A measurable_const measurable_id).subtype_mk
  rw [Kernel.comap_apply, algMarkovKernel_apply, Measure.map_apply hfu (hs.preimage
    measurable_prodMk_left)]; rfl
private theorem indepFun_prodAssoc_of_indepFun {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → α} {V : Ω → β} {W : Ω → γ} (hU : Measurable U)
    (hV : Measurable V) (hW : Measurable W) (h1 : U ⟂ᵢ[P] fun ω ↦ (V ω, W ω)) (h2 : V ⟂ᵢ[P] W) :
    (fun ω ↦ (U ω, V ω)) ⟂ᵢ[P] W := by
  have hpush := congrArg (Measure.map MeasurableEquiv.prodAssoc.symm) (by
    rw [h1.map_prod_eq_prod_map_map hU.aemeasurable (hV.prodMk hW).aemeasurable,
      h2.map_prod_eq_prod_map_map hV.aemeasurable hW.aemeasurable] : P.map (fun ω ↦ (U ω,
      (V ω, W ω))) = (P.map U).prod ((P.map V).prod (P.map W)))
  rw [Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable (hU.prodMk (hV.prodMk hW)),
    ← Measure.prodAssoc_prod, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
    MeasurableEquiv.prodAssoc.measurable, show (MeasurableEquiv.prodAssoc.symm ∘
    MeasurableEquiv.prodAssoc : ((α × β) × γ) → ((α × β) × γ)) = id from funext
    MeasurableEquiv.prodAssoc.left_inv, Measure.map_id, ← (h1.comp measurable_id
    measurable_fst).map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable] at hpush
  exact (indepFun_iff_map_prod_eq_prod_map_map (hU.prodMk hV).aemeasurable
    hW.aemeasurable).mpr hpush
private noncomputable def algVSphereDet (A : Euc d →L[ℝ] Euc m) : ∀ k : ℕ,
    Sph d × (Fin k → Euc d) → Sph d
  | 0 => Prod.fst
  | k + 1 => fun p ↦
      stepPt A (algVSphereDet A k (p.1, fun i : Fin k ↦ p.2 i.castSucc)) (p.2 (Fin.last k))
private theorem measurable_algVSphereDet (A : Euc d →L[ℝ] Euc m) :
    ∀ k : ℕ, Measurable (algVSphereDet A k)
  | 0 => measurable_fst
  | k + 1 => (measurable_gaussUpdate A (continuous_subtype_val.measurable.comp
      ((measurable_algVSphereDet A k).comp (measurable_fst.prodMk (Measurable.of_eval fun i ↦
        (measurable_pi_apply (Fin.castSucc i)).comp measurable_snd))))
      ((measurable_pi_apply (Fin.last k)).comp measurable_snd)).subtype_mk
private theorem algVSphere_eq_algVSphereDet {Ω : Type*} (A : Euc d →L[ℝ] Euc m)
    {v₀ : Ω → Euc d} (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (y : ℕ → Ω → Euc d) :
    ∀ (k : ℕ) (ω : Ω), algVSphere A hv₀ y k ω =
      algVSphereDet A k (⟨v₀ ω, mem_sphere_zero_iff_norm.mpr (hv₀ ω)⟩, fun i : Fin k ↦ y i ω)
  | 0, _ => Subtype.ext (by simp [coe_algVSphere, algVSphereDet, algV_zero])
  | k + 1, ω => Subtype.ext <| by
      simp only [coe_algVSphere, algV_succ, algVSphereDet]
      rw [← coe_algVSphere A hv₀ y k ω, algVSphere_eq_algVSphereDet A hv₀ y k ω]; rfl
private theorem indepFun_frestrictLe_algVSphere_y {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (A : Euc d →L[ℝ] Euc m) {v₀ : Ω → Euc d} (hv₀ : ∀ ω, ‖v₀ ω‖ = 1)
    {y : ℕ → Ω → Euc d} (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω) (n : ℕ) :
    (fun ω ↦ frestrictLe n (fun k ↦ algVSphere A hv₀ y k ω)) ⟂ᵢ[P] y n := by
  have : Nonempty Ω := Measure.nonempty_of_neZero P; let fb : Euc d → Euc d := fun z ↦
    if ‖z‖ = 1 then z else v₀ (Classical.arbitrary Ω)
  have hfb : Measurable fb := Measurable.ite (isClosed_eq continuous_norm
    continuous_const).measurableSet measurable_id measurable_const
  let clamp : Euc d → Sph d := fun z ↦
    ⟨fb z, mem_sphere_zero_iff_norm.mpr (by dsimp [fb]; split_ifs with h <;> simp [h, hv₀])⟩
  have hclamp : Measurable clamp := hfb.subtype_mk
  have h1 : (clamp ∘ v₀) ⟂ᵢ[P] fun ω ↦ (fun i : Fin n ↦ y i ω, y n ω) := by
    simpa [Function.comp_def] using (hv₀_indep.comp hclamp measurable_id).comp measurable_id
      ((Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply (i : ℕ)).prodMk
        (measurable_pi_apply n))
  have h2 : (fun ω (i : Fin n) ↦ y i ω) ⟂ᵢ[P] y n := by
    simpa [Function.comp_def] using (hy_indep.indepFun_finset (Finset.range n) {n} (by simp)
      hy_meas).comp (Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply
        (⟨i.1, Finset.mem_range.2 i.2⟩ : Finset.range n))
      (measurable_pi_apply (⟨n, Finset.mem_singleton_self n⟩ : ({n} : Finset ℕ)))
  let G : Sph d × (Fin n → Euc d) → Π _ : Finset.Iic n, Sph d := fun p i ↦ algVSphereDet A i.1
    (p.1, fun j : Fin i.1 ↦ p.2 ⟨j.1, lt_of_lt_of_le j.2 (Finset.mem_Iic.mp i.2)⟩)
  have hG : Measurable G := Measurable.of_eval fun i ↦ (measurable_algVSphereDet A i.1).comp
    (measurable_fst.prodMk (Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp measurable_snd))
  have heq : (G ∘ fun ω ↦ (clamp (v₀ ω), fun i : Fin n ↦ y i ω)) = fun ω ↦ frestrictLe n
      (fun k ↦ algVSphere A hv₀ y k ω) := by
    ext ω i; simp [G, clamp, fb, hv₀ ω, ← algVSphere_eq_algVSphereDet A hv₀ y i.1 ω]
  simpa [heq] using (indepFun_prodAssoc_of_indepFun (hclamp.comp hv₀_meas)
    (Measurable.of_eval fun i : Fin n ↦ hy_meas i) (hy_meas n) h1 h2).comp hG measurable_id
/-- The normalized iterates `(algVSphere A hv₀ y k)_{k ∈ ℕ}` have joint trajectory law
`algTrajMeasure μ₀ A` on $(\mathbb{S}^{d-1})^{\mathbb{N}}$ with `μ₀ = P.map v₀`. -/
theorem hasLaw_algVSphere_algTrajMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ ω, ‖v₀ ω‖ = 1)
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hv₀_meas : Measurable v₀)
    (hy_meas : ∀ j, Measurable (y j)) (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦
      y j ω) (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    HasLaw (fun ω k ↦ algVSphere A hv₀ y k ω)
      (algTrajMeasure (P.map (fun ω ↦ (⟨v₀ ω, mem_sphere_zero_iff_norm.mpr (hv₀ ω)⟩ :
        sphere (0 : EuclideanSpace ℝ (Fin d)) 1))) A) P := by
  let S : Type _ := ↥(Sph d); let v₀S : Ω → S := fun ω ↦ ⟨v₀ ω, mem_sphere_zero_iff_norm.mpr
    (hv₀ ω)⟩; let Φ : Ω → ℕ → S := fun ω k ↦ algVSphere A hv₀ y k ω
  have hΦ : Measurable Φ := Measurable.of_eval fun k ↦ measurable_algVSphere A hv₀ y hv₀_meas
    hy_meas k; let T : Measure (ℕ → S) := algTrajMeasure (P.map v₀S) A
  have : IsProbabilityMeasure (P.map v₀S) := (Measure.isProbabilityMeasure_map_iff
    hv₀_meas.subtype_mk.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure T := isProbabilityMeasure_algTrajMeasure (P.map v₀S) A
  let μT : (n : ℕ) → Measure (Π _ : Finset.Iic n, S) := fun n ↦ T.map (frestrictLe n)
  have : ∀ n, IsProbabilityMeasure (μT n) := fun n ↦ (Measure.isProbabilityMeasure_map_iff
    (measurable_frestrictLe n).aemeasurable).mpr inferInstance
  have hF := isProjectiveMeasureFamily_inducedFamily (X := fun _ ↦ S) μT fun _ _ h ↦ by
    dsimp only [μT]; rw [Measure.map_map (measurable_frestrictLe₂ h) (measurable_frestrictLe _),
      frestrictLe₂_comp_frestrictLe h]
  have hQ : ∀ n : ℕ, P.map (fun ω ↦ frestrictLe n (Φ ω)) = T.map (frestrictLe n) := by
    intro n; induction n with
    | zero =>
      let e₀ := MeasurableEquiv.piUnique (fun _ : Finset.Iic (0 : ℕ) ↦ S); have h0 :
        (default : Finset.Iic (0 : ℕ)) = ⟨0, Finset.mem_Iic.2 le_rfl⟩ := Subsingleton.elim _ _
      have hT0 : (T.map (frestrictLe 0)).map e₀ = P.map v₀S := by
        dsimp only [T]
        rw [algTrajMeasure_def, Measure.map_map e₀.measurable (measurable_frestrictLe 0),
          show (e₀ ∘ (frestrictLe 0 : (ℕ → S) → (Π _ : Finset.Iic (0 : ℕ), S))) =
            fun x : ℕ → S ↦ x 0 from funext fun x ↦ by
              simp [e₀, MeasurableEquiv.piUnique, Equiv.piUnique, h0]]
        exact Kernel.trajMeasure_map_eval_zero (P.map v₀S) _
      have hP0 : (P.map (fun ω ↦ frestrictLe 0 (Φ ω))).map e₀ = P.map v₀S := by
        rw [show (fun ω ↦ frestrictLe 0 (Φ ω)) = frestrictLe 0 ∘ Φ from rfl,
          Measure.map_map e₀.measurable ((measurable_frestrictLe 0).comp hΦ)]
        congr 1; funext ω; exact Subtype.ext (by simp [e₀, MeasurableEquiv.piUnique,
          Equiv.piUnique, h0, Φ, algV_zero, v₀S])
      have hs := congrArg (Measure.map e₀.symm) (hP0.trans hT0.symm); rwa [Measure.map_map
        e₀.symm.measurable e₀.measurable, Measure.map_map e₀.symm.measurable e₀.measurable,
        MeasurableEquiv.symm_comp_self, Measure.map_id, Measure.map_id] at hs
    | succ n ih =>
      have hΦn : Measurable fun ω ↦ frestrictLe n (Φ ω) := (measurable_frestrictLe n).comp hΦ
      have hΦn1 : Measurable fun ω ↦ Φ ω (n + 1) := measurable_algVSphere A hv₀ y hv₀_meas hy_meas _
      have hpair_eq : P.map (fun ω ↦ (frestrictLe n (Φ ω), Φ ω (n + 1))) =
          T.map (fun x : ℕ → S ↦ (frestrictLe n x, x (n + 1))) := by
        have hfn : (fun ω ↦ (frestrictLe n (Φ ω), Φ ω (n + 1))) = fun ω ↦ (frestrictLe n (Φ ω),
            stepPt A ((frestrictLe n (Φ ω)) ⟨n, Finset.mem_Iic.2 le_rfl⟩) (y n ω)) :=
          funext fun ω ↦ Prod.ext rfl (Subtype.ext (by simp [Φ, algV_succ]))
        rw [hfn, map_pair_step_eq_compProd A hΦn (hy_meas n) (measurable_pi_apply _)
          (indepFun_frestrictLe_algVSphere_y A hv₀ hv₀_meas hy_meas hy_indep hv₀_indep n)
          (hy_law n), ih]; dsimp only [T]
        rw [algTrajMeasure_def, ← Kernel.markovStepKernel_def (fun _ ↦ algMarkovKernel A) n]
        exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (a := n)
          (X := fun _ ↦ S) (μ₀ := P.map v₀S)
          (κ := Kernel.markovStepKernel (fun _ ↦ algMarkovKernel A))
      let join : (Π _ : Finset.Iic n, S) × S → (Π _ : Finset.Iic (n + 1), S) := fun p i ↦
        if h : i.1 ≤ n then p.1 ⟨i.1, Finset.mem_Iic.2 h⟩ else p.2
      have hjoin : Measurable join := Measurable.of_eval fun i ↦ by
        by_cases hi : i.1 ≤ n
        · have hj : (fun p : (Π _ : Finset.Iic n, S) × S ↦ join p i) =
              fun p ↦ p.1 (⟨i.1, Finset.mem_Iic.2 hi⟩ : Finset.Iic n) := by
            funext p; dsimp only [join]; split_ifs; rfl
          rw [hj]
          exact (measurable_pi_apply (⟨i.1, Finset.mem_Iic.2 hi⟩ : Finset.Iic n)).comp
            measurable_fst
        · have hj : (fun p : (Π _ : Finset.Iic n, S) × S ↦ join p i) = fun p ↦ p.2 := by
            funext p; dsimp only [join]; split_ifs; rfl
          rw [hj]
          exact measurable_snd
      have hjoin_eq : ∀ x : ℕ → S, join (frestrictLe n x, x (n + 1)) = frestrictLe (n + 1) x :=
        fun x ↦ funext fun i ↦ by
          by_cases hi : i.1 ≤ n
          · simp [join, hi]
          · have hi_eq : i.1 = n + 1 := by have := Finset.mem_Iic.mp i.2; omega
            simp [join, hi_eq]
      have hpush := congrArg (Measure.map join) hpair_eq; rw [Measure.map_map hjoin (hΦn.prodMk
        hΦn1), Measure.map_map hjoin ((measurable_frestrictLe n).prodMk
        (measurable_pi_apply (n + 1)))] at hpush; simpa only [Function.comp_def, hjoin_eq] using
        hpush
  have : ∀ i : Finset ℕ, IsFiniteMeasure (inducedFamily (X := fun _ ↦ S) μT i) := fun i ↦
    ⟨by
      rw [inducedFamily, Measure.map_apply (Measurable.of_eval fun j ↦ measurable_pi_apply
        (⟨j.1, i.subset_Iic_sup_id j.2⟩ : Finset.Iic (i.sup id))) MeasurableSet.univ,
        Set.preimage_univ]; exact measure_lt_top _ _⟩
  exact ⟨hΦ.aemeasurable, ((isProjectiveLimit_nat_iff hF (P.map Φ)).mpr fun n ↦ by
    rw [Measure.map_map (measurable_frestrictLe n) hΦ]; change P.map (fun ω ↦ frestrictLe n (Φ ω)) =
      _; rw [hQ n, inducedFamily_Iic]).unique ((isProjectiveLimit_nat_iff hF T).mpr fun n ↦ by
    rw [inducedFamily_Iic])⟩
/-- Specialization of `hasLaw_algVSphere_algTrajMeasure` to `CanonicalSampleSpace d`. -/
theorem hasLaw_algVSphere_canonicalProbMeasure (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    HasLaw (fun ω k ↦ algVSphere A (norm_canonicalV₀ (d := d)) (canonicalY d) k ω) (algTrajMeasure
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) A)
      (canonicalProbMeasure d) := by
  have : IsProbabilityMeasure (canonicalProbMeasure d) :=
    instIsProbabilityMeasureCanonicalProbMeasure hd
  have hmap : (canonicalProbMeasure d).map (fun ω : CanonicalSampleSpace d ↦
      (⟨canonicalV₀ d ω, mem_sphere_zero_iff_norm.mpr (norm_canonicalV₀ ω)⟩ : Sph d)) =
      TauCeti.Probability.uniformSphereMeasure (Euc d) := by
    rw [canonicalProbMeasure_def]; simp only [canonicalV₀_apply, Subtype.coe_eta]
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  rw [← hmap]; exact hasLaw_algVSphere_algTrajMeasure A (norm_canonicalV₀ (d := d))
    (measurable_canonicalV₀ d) (measurable_canonicalY d) (iIndepFun_canonicalY hd)
    (indepFun_canonicalV₀_Y hd) (hasLaw_canonicalY hd)
/-- One-step joint transition law: `(v^k, v^{k+1})` has law `(P.map v^k) ⊗ₘ algMarkovKernel A`. -/
theorem map_algVSphere_pair_eq_compProd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ ω, ‖v₀ ω‖ = 1)
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hv₀_meas : Measurable v₀)
    (hy_meas : ∀ j, Measurable (y j)) (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦
      y j ω) (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) (k : ℕ) :
    P.map (fun ω ↦ (algVSphere A hv₀ y k ω, algVSphere A hv₀ y (k + 1) ω)) =
      (P.map (algVSphere A hv₀ y k)) ⊗ₘ algMarkovKernel A := by
  have hfn : (fun ω ↦ (algVSphere A hv₀ y k ω, algVSphere A hv₀ y (k + 1) ω)) = fun ω ↦
      (algVSphere A hv₀ y k ω, stepPt A (algVSphere A hv₀ y k ω) (y k ω)) := funext fun ω ↦
    Prod.ext rfl (Subtype.ext (algV_succ A v₀ y k ω))
  simpa [hfn, Kernel.comap_id] using map_pair_step_eq_compProd A (measurable_algVSphere A hv₀ y
    hv₀_meas hy_meas k) (hy_meas k) measurable_id ((indepFun_frestrictLe_algVSphere_y A hv₀
      hv₀_meas hy_meas hy_indep hv₀_indep k).comp (measurable_pi_apply (⟨k, Finset.mem_Iic.2
      le_rfl⟩ : Finset.Iic k)) measurable_id) (hy_law k)
/-- Conditional distribution of `x (k + 1)` given `frestrictLe k x` under `algTrajMeasure μ₀ A`
coincides a.e. with `Kernel.markovStepKernel`. -/
theorem condDistrib_algTrajMeasure [Nonempty (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)]
    (μ₀ : Measure (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) [IsProbabilityMeasure μ₀]
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    condDistrib (fun x : ℕ → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ x (k + 1))
        (frestrictLe k) (algTrajMeasure μ₀ A) =ᵐ[(algTrajMeasure μ₀ A).map (frestrictLe k)]
      Kernel.markovStepKernel (fun _ ↦ algMarkovKernel A) k := by
  have : StandardBorelSpace (Sph d) := isClosed_sphere.measurableSet.standardBorel
  dsimp only [algTrajMeasure]; exact Kernel.condDistrib_trajMeasure
end MarkovChain
section EigenspaceAccumulation
/-- Pathwise monotone limit $\sigma(\omega) = \sup_{k \in \mathbb{N}} \|A v^k(\omega)\|$. -/
noncomputable def limitSingVal {Ω : Type*}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v₀ : Ω → EuclideanSpace ℝ (Fin d)) (y : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) : ℝ :=
  ⨆ k, ‖A (algV A v₀ y k ω)‖
/-- Unfolds `limitSingVal`. -/
theorem limitSingVal_def {Ω : Type*} (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v₀ : Ω → EuclideanSpace ℝ (Fin d)) (y : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    limitSingVal A v₀ y = fun ω ↦ ⨆ k, ‖A (algV A v₀ y k ω)‖ := by rfl
/-- Evaluates `limitSingVal`. -/
@[simp] theorem limitSingVal_apply {Ω : Type*}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v₀ : Ω → EuclideanSpace ℝ (Fin d)) (y : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    limitSingVal A v₀ y ω = ⨆ k, ‖A (algV A v₀ y k ω)‖ := by rfl
/-- Measurability of `limitSingVal A v₀ y`. -/
@[fun_prop] theorem measurable_limitSingVal {Ω : Type*} [MeasurableSpace Ω]
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j)) :
    Measurable (limitSingVal A v₀ y) := by
  rw [limitSingVal_def]; exact Measurable.iSup fun k ↦
    (A.continuous.measurable.comp (measurable_algV hv₀_meas hy_meas k)).norm
private theorem gramOp_rightSingularBasis (A : Euc d →L[ℝ] Euc m) (i : FinD d) :
    gramOp A (A.toLinearMap.rightSingularBasis i) = (A.toLinearMap.singularValues i ^ 2) •
      A.toLinearMap.rightSingularBasis i := ext_inner_right ℝ fun x ↦ by
  rw [inner_gramOp_left, real_inner_smul_left]
  exact A.toLinearMap.inner_apply_rightSingularBasis i x
private theorem tendsto_infDist_eigenspace_of_residual_zero (A : Euc d →L[ℝ] Euc m)
    {u : ℕ → Euc d} (hu_norm : ∀ k, ‖u k‖ = 1) {σ : ℝ} (hσ_nn : 0 ≤ σ)
    (hσ_lim : Tendsto (fun k ↦ ‖A (u k)‖) atTop (𝓝 σ))
    (hres : Tendsto (fun k ↦ eigenvectorResidual A (u k)) atTop (𝓝 0)) :
    Module.End.HasEigenvalue (gramOp A).toLinearMap (σ ^ 2) ∧ (∃ i : FinD d,
      σ = A.toLinearMap.singularValues i) ∧ Tendsto (fun k ↦ infDist (u k)
      (Module.End.eigenspace (gramOp A).toLinearMap (σ ^ 2) : Set (Euc d))) atTop (𝓝 0) := by
  let b := A.toLinearMap.rightSingularBasis; let s := A.toLinearMap.singularValues
  have hshift : Tendsto (fun k ↦ gramOp A (u k) - σ ^ 2 • u k) atTop (𝓝 0) := by
    have hsmul : Tendsto (fun k ↦ (‖A (u k)‖ ^ 2 - σ ^ 2) • u k) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]; simp_rw [norm_smul, hu_norm, mul_one]
      exact tendsto_zero_iff_norm_tendsto_zero.mp (sub_self (σ ^ 2) ▸
        (hσ_lim.pow 2).sub tendsto_const_nhds)
    simpa [eigenvectorResidual_apply, gramOp_apply, sub_smul] using hres.add hsmul
  have hcoord : ∀ i : FinD d, s i ≠ σ → Tendsto (fun k ↦ ⟪b i, u k⟫_ℝ) atTop (𝓝 0) := fun i hi ↦ by
    have hsq_ne : s i ^ 2 - σ ^ 2 ≠ 0 := fun h0 ↦ hi ((sq_eq_sq₀
      (A.toLinearMap.singularValues_nonneg i) hσ_nn).mp (sub_eq_zero.mp h0))
    have hinn : Tendsto (fun k ↦ ⟪b i, gramOp A (u k) - σ ^ 2 • u k⟫_ℝ) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        ((continuous_const.inner continuous_id).tendsto (0 : Euc d)).comp hshift
    rw [show (fun k ↦ ⟪b i, gramOp A (u k) - σ ^ 2 • u k⟫_ℝ) = fun k ↦ (s i ^ 2 - σ ^ 2) *
        ⟪b i, u k⟫_ℝ from funext fun k ↦ by
      rw [inner_sub_right, inner_gramOp_right, ← inner_gramOp_left, gramOp_rightSingularBasis A i,
        real_inner_smul_left, real_inner_smul_right]; ring] at hinn
    exact (by simpa only [mul_zero] using hinn.const_mul (s i ^ 2 - σ ^ 2)⁻¹ : Tendsto (fun k ↦
      (s i ^ 2 - σ ^ 2)⁻¹ * ((s i ^ 2 - σ ^ 2) * ⟪b i, u k⟫_ℝ)) atTop (𝓝 0)).congr fun k ↦ by
      field_simp [hsq_ne]
  let p : ℕ → Euc d := fun k ↦ ∑ i ∈ Finset.univ.filter (fun i : FinD d ↦ s i = σ),
    ⟪b i, u k⟫_ℝ • b i
  have hp_mem : ∀ k, p k ∈ Module.End.eigenspace (gramOp A).toLinearMap (σ ^ 2) := fun k ↦
    Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (by
      rw [Module.End.mem_eigenspace_iff]; change gramOp A (b i) = σ ^ 2 • b i
      rw [gramOp_rightSingularBasis A i, (Finset.mem_filter.mp hi).2])
  have hsum_tend : ∀ t : Finset (FinD d), (∀ i ∈ t, s i ≠ σ) →
      Tendsto (fun k ↦ ∑ i ∈ t, ⟪b i, u k⟫_ℝ • b i) atTop (𝓝 0) := by
    intro t ht; induction t using Finset.induction_on with | empty => simp | @insert a t ha ih =>
      simpa [Finset.sum_insert ha] using ((hcoord a (ht a (Finset.mem_insert_self a t))).smul
        (tendsto_const_nhds (x := b a))).add (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  have hdiff_tend : Tendsto (fun k ↦ u k - p k) atTop (𝓝 0) := by
    rw [show (fun k ↦ u k - p k) = fun k ↦ ∑ i ∈ Finset.univ.filter (fun i : FinD d ↦
        s i ≠ σ), ⟪b i, u k⟫_ℝ • b i from funext fun k ↦ by
      have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : FinD d ↦ s i = σ)
        (fun i ↦ ⟪b i, u k⟫_ℝ • b i)).symm
      calc u k - p k = (∑ i, ⟪b i, u k⟫_ℝ • b i) - p k := by rw [b.sum_repr' (u k)]
        _ = _ := by rw [hpart, add_sub_cancel_left]]
    exact hsum_tend _ fun i hi ↦ (Finset.mem_filter.mp hi).2
  obtain ⟨i₀, hi₀⟩ : ∃ i : FinD d, s i = σ := by
    by_contra hnone; push Not at hnone
    have hp0 : ∀ k, p k = 0 := fun k ↦ Finset.sum_eq_zero fun i hi ↦
      absurd (Finset.mem_filter.mp hi).2 (hnone i)
    exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ (hu_norm k).symm)
      (by
        simpa [Function.comp_def] using (continuous_norm.tendsto 0).comp (by
          simpa [hp0] using hdiff_tend : Tendsto u atTop (𝓝 0)) : Tendsto (fun k ↦ ‖u k‖) atTop
          (𝓝 0)))
  exact ⟨Module.End.hasEigenvalue_of_hasEigenvector (x := b i₀) ⟨by
      rw [Module.End.mem_eigenspace_iff]; change gramOp A (b i₀) = σ ^ 2 • b i₀
      rw [gramOp_rightSingularBasis A i₀, hi₀],
    norm_ne_zero_iff.mp (by rw [b.norm_eq_one i₀]; exact one_ne_zero)⟩, ⟨i₀, hi₀.symm⟩,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_zero_iff_norm_tendsto_zero.mp hdiff_tend) (fun _ ↦ infDist_nonneg)
      fun k ↦ (infDist_le_dist_of_mem (hp_mem k)).trans_eq (dist_eq_norm _ _)⟩
/-- Almost surely, `‖A v^k‖` increases to a singular value `σ = limitSingVal A v₀ y ω` and `v^k`
converges in distance to `eigenspace (gramOp A) (σ ^ 2)`. -/
theorem ae_exists_subseq_eigenspace_dist_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    ∀ᵐ ω ∂P, ∃ σ : ℝ, σ = limitSingVal A v₀ y ω ∧ 0 ≤ σ ∧
      Module.End.HasEigenvalue (gramOp A).toLinearMap (σ ^ 2) ∧ (∃ i : Fin (finrank ℝ
        (EuclideanSpace ℝ (Fin d))), σ = A.toLinearMap.singularValues i) ∧
      Monotone (fun k ↦ ‖A (algV A v₀ y k ω)‖) ∧ Tendsto (fun k ↦ ‖A (algV A v₀ y k ω)‖) atTop
        (𝓝 σ) ∧ Tendsto (fun k ↦ infDist (algV A v₀ y k ω) (Module.End.eigenspace
        (gramOp A).toLinearMap (σ ^ 2) : Set (EuclideanSpace ℝ (Fin d)))) atTop (𝓝 0) ∧
      ∃ k_sub : ℕ → ℕ, StrictMono k_sub ∧ Tendsto (fun j ↦ infDist (algV A v₀ y (k_sub j) ω)
        (Module.End.eigenspace (gramOp A).toLinearMap (σ ^ 2) : Set (EuclideanSpace ℝ (Fin d))))
        atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_eigenvectorResidual_zero hd A hv₀ hv₀_meas hy_meas hy_indep
    hv₀_indep hy_law] with ω hres
  have hmono := monotone_norm_apply_algV A v₀ y ω; have hbdd : BddAbove (Set.range fun k ↦
    ‖A (algV A v₀ y k ω)‖) := ⟨‖A‖, by rintro _ ⟨k, rfl⟩; exact norm_apply_algV_le_opNorm hv₀ k ω⟩
  have hσ_lim : Tendsto (fun k ↦ ‖A (algV A v₀ y k ω)‖) atTop (𝓝 (limitSingVal A v₀ y ω)) :=
    tendsto_atTop_ciSup hmono hbdd; have hσ_nn : 0 ≤ limitSingVal A v₀ y ω :=
    (norm_nonneg _).trans (le_ciSup hbdd 0)
  obtain ⟨heig, hisv, hinf⟩ := tendsto_infDist_eigenspace_of_residual_zero A
    (fun k ↦ norm_algV hv₀ k ω) hσ_nn hσ_lim hres
  exact ⟨limitSingVal A v₀ y ω, rfl, hσ_nn, heig, hisv, hmono, hσ_lim, hinf,
    ⟨id, strictMono_id, hinf⟩⟩
private theorem exists_unitSphere_proj_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hd : 1 ≤ d) {v₀ : Ω → Euc d} {y : ℕ → Ω → Euc d} (hv₀_meas : Measurable v₀)
    (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hv₀_law : HasLaw v₀ ((TauCeti.Probability.uniformSphereMeasure (Euc d)).map Subtype.val) P) :
    ∃ v₀' : Ω → Euc d, (∀ ω, ‖v₀' ω‖ = 1) ∧ Measurable v₀' ∧ (v₀' ⟂ᵢ[P] fun ω j ↦ y j ω) ∧
      v₀' =ᵐ[P] v₀ ∧
      HasLaw v₀' ((TauCeti.Probability.uniformSphereMeasure (Euc d)).map Subtype.val) P := by
  let fallback : Euc d → Euc d := fun z ↦ if ‖z‖ = 1 then z else EuclideanSpace.single ⟨0, hd⟩ 1
  have hfb : Measurable fallback := Measurable.ite (isClosed_eq continuous_norm
    continuous_const).measurableSet measurable_id measurable_const
  have hm : MeasurableSet {v : Euc d | ‖v‖ ≠ 1} := (isClosed_eq continuous_norm
    continuous_const).measurableSet.compl; have hv₀_norm : ∀ᵐ ω ∂P, ‖v₀ ω‖ = 1 := by
    rw [ae_iff]; change P (v₀ ⁻¹' {v | ‖v‖ ≠ 1}) = 0
    rw [← Measure.map_apply hv₀_meas hm, hv₀_law.map_eq, Measure.map_apply
      continuous_subtype_val.measurable hm, show (Subtype.val ⁻¹' {v : Euc d | ‖v‖ ≠ 1} :
        Set (sphere (0 : Euc d) 1)) = ∅ by ext x; simp, measure_empty]
  let v₀' := fallback ∘ v₀; have hv₀'_ae : v₀' =ᵐ[P] v₀ := by
    filter_upwards [hv₀_norm] with ω hω; simp [v₀', fallback, hω]
  refine ⟨v₀', fun ω ↦ ?_, hfb.comp hv₀_meas, hv₀_indep.comp hfb measurable_id, hv₀'_ae,
    ⟨(hfb.comp hv₀_meas).aemeasurable, by rw [Measure.map_congr hv₀'_ae, hv₀_law.map_eq]⟩⟩
  dsimp [v₀', fallback]; split_ifs with h; exacts [h, by rw [PiLp.norm_single, norm_one]]
private theorem algV_congr_init {Ω : Type*} (A : Euc d →L[ℝ] Euc m) {v₀ v₀' : Ω → Euc d}
    {y : ℕ → Ω → Euc d} {ω : Ω} (h : v₀' ω = v₀ ω) : ∀ k, algV A v₀' y k ω = algV A v₀ y k ω
  | 0 => by simp [algV_zero, h]
  | k + 1 => by simp [algV_succ, algV_congr_init A h k]
/-- Almost-sure singular-value limit and eigenspace distance convergence under uniform spherical
initialization. -/
theorem ae_exists_subseq_eigenspace_dist_tendsto_zero_of_hasLaw_uniformSphere {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) (hv₀_law : HasLaw v₀
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val) P) :
    ∀ᵐ ω ∂P, ∃ σ : ℝ, σ = limitSingVal A v₀ y ω ∧ 0 ≤ σ ∧
      Module.End.HasEigenvalue (gramOp A).toLinearMap (σ ^ 2) ∧ (∃ i : Fin (finrank ℝ
        (EuclideanSpace ℝ (Fin d))), σ = A.toLinearMap.singularValues i) ∧
      Monotone (fun k ↦ ‖A (algV A v₀ y k ω)‖) ∧ Tendsto (fun k ↦ ‖A (algV A v₀ y k ω)‖) atTop
        (𝓝 σ) ∧ Tendsto (fun k ↦ infDist (algV A v₀ y k ω) (Module.End.eigenspace
        (gramOp A).toLinearMap (σ ^ 2) : Set (EuclideanSpace ℝ (Fin d)))) atTop (𝓝 0) ∧
      ∃ k_sub : ℕ → ℕ, StrictMono k_sub ∧ Tendsto (fun j ↦ infDist (algV A v₀ y (k_sub j) ω)
        (Module.End.eigenspace (gramOp A).toLinearMap (σ ^ 2) : Set (EuclideanSpace ℝ (Fin d))))
        atTop (𝓝 0) := by
  obtain ⟨v₀', hv₀'_norm, hv₀'_meas, hv₀'_indep, hv₀'_ae, _⟩ :=
    exists_unitSphere_proj_sub hd hv₀_meas hv₀_indep hv₀_law
  filter_upwards [hv₀'_ae, ae_exists_subseq_eigenspace_dist_tendsto_zero hd A hv₀'_norm
    hv₀'_meas hy_meas hy_indep hv₀'_indep hy_law] with ω hω hprop
  simpa only [limitSingVal_apply, algV_congr_init A hω] using hprop
end EigenspaceAccumulation
section SubspaceConvergence
/-- Subspace convergence: if `‖u k‖ = 1` and `‖A (u k)‖ → ‖A‖`, `infDist (u k) E_{σ₁} → 0`. -/
theorem tendsto_infDist_leadingSingularSpace_zero_of_tendsto_norm (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {u : ℕ → EuclideanSpace ℝ (Fin d)} (hu_norm : ∀ k, ‖u k‖ = 1)
    (hnorm : Tendsto (fun k ↦ ‖A (u k)‖) atTop (𝓝 ‖A‖)) :
    Tendsto (fun k ↦ infDist (u k) (leadingSingularSpace A : Set (EuclideanSpace ℝ (Fin d))))
      atTop (𝓝 0) := by
  by_cases htop : leadingSingularSpace A = ⊤
  · exact tendsto_const_nhds.congr fun k ↦ (infDist_zero_of_mem (htop ▸ Submodule.mem_top)).symm
  · have hgap : 0 < ‖A‖ ^ 2 - secondSingularValue A ^ 2 := sub_pos.mpr (pow_lt_pow_left₀
      (secondSingularValue_lt_opNorm hd htop) (secondSingularValue_nonneg A) two_ne_zero)
    let E := leadingSingularSpace A; let q : ℕ → Euc d := fun k ↦ u k - E.starProjection (u k)
    have hq_sq_le : ∀ k, ‖q k‖ ^ 2 ≤
        (‖A‖ ^ 2 - ‖A (u k)‖ ^ 2) / (‖A‖ ^ 2 - secondSingularValue A ^ 2) := fun k ↦ by
      let p_k := E.starProjection (u k); have hp_mem : p_k ∈ E := E.starProjection_apply_mem (u k)
      have hq_orth : q k ∈ Eᗮ := E.sub_starProjection_mem_orthogonal (u k)
      have hpq : ⟪p_k, q k⟫_ℝ = 0 := (Submodule.mem_orthogonal E (q k)).mp hq_orth p_k hp_mem
      have hpyth : ‖p_k‖ ^ 2 + ‖q k‖ ^ 2 = 1 := by
        have h1 : ‖p_k + q k‖ ^ 2 = 1 := by
          simp only [p_k, q, add_sub_cancel]; rw [hu_norm k, one_pow]
        rwa [norm_add_sq_real, hpq, mul_zero, add_zero] at h1
      have hAq_sq : ‖A (q k)‖ ^ 2 ≤ secondSingularValue A ^ 2 * ‖q k‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
          (norm_apply_le_secondSingularValue_mul_norm hq_orth) 2
      have hAu_sq : ‖A (u k)‖ ^ 2 ≤
          ‖A‖ ^ 2 * ‖p_k‖ ^ 2 + secondSingularValue A ^ 2 * ‖q k‖ ^ 2 := by
        rw [show u k = p_k + q k from by dsimp [p_k, q]; abel, map_add, norm_add_sq_real,
          show ‖A p_k‖ ^ 2 = ‖A‖ ^ 2 * ‖p_k‖ ^ 2 by
            rw [← inner_gramOp_self, gramOp_apply,
              (mem_leadingSingularSpace_iff A p_k).mp hp_mem, real_inner_smul_right,
              real_inner_self_eq_norm_sq],
          show ⟪A p_k, A (q k)⟫_ℝ = 0 by
            rw [← inner_gramOp_left, gramOp_apply,
              (mem_leadingSingularSpace_iff A p_k).mp hp_mem, real_inner_smul_left, hpq, mul_zero]]
        linarith
      rw [le_div_iff₀ hgap]; nlinarith
    exact (by
      simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
        (Real.continuous_sqrt.tendsto 0).comp (tendsto_of_tendsto_of_tendsto_of_le_of_le
          tendsto_const_nhds (by
            rw [← zero_div (‖A‖ ^ 2 - secondSingularValue A ^ 2), ← sub_self (‖A‖ ^ 2)]
            exact ((tendsto_const_nhds (x := ‖A‖ ^ 2)).sub (hnorm.pow 2)).div_const _)
          (fun _ ↦ sq_nonneg _) hq_sq_le) : Tendsto (fun k ↦ ‖q k‖) atTop (𝓝 0)).congr
      fun k ↦ by rw [← E.dist_starProjection_eq_infDist (u k), dist_eq_norm]
/-- Almost surely, entry into `superlevelSetB A` implies `dist(E_{σ₁}, v^k) → 0`. -/
theorem ae_tendsto_infDist_leadingSingularSpace_of_mem_superlevelSetB {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    ∀ᵐ ω ∂P, (∃ k₀ : ℕ, algV A v₀ y k₀ ω ∈ superlevelSetB A) → Tendsto (fun k ↦ infDist
      (algV A v₀ y k ω) (leadingSingularSpace A : Set (EuclideanSpace ℝ (Fin d)))) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_norm_apply_algV_of_mem_superlevelSetB hd A hv₀ hv₀_meas hy_meas
    hy_indep hv₀_indep hy_law] with ω hconv hmem
  exact tendsto_infDist_leadingSingularSpace_zero_of_tendsto_norm hd A (fun k ↦ norm_algV hv₀ k ω)
    (hconv hmem)
/-- Under `NoHighMultSingularValue A` and non-singular start, `dist(E_{σ₁}, v^k) → 0` a.s. -/
theorem ae_tendsto_infDist_leadingSingularSpace_of_noHighMult {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) (hA : NoHighMultSingularValue A)
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hv₀_ns : ∀ᵐ ω ∂P, ¬ IsRightSingularVector A (v₀ ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ infDist (algV A v₀ y k ω)
      (leadingSingularSpace A : Set (EuclideanSpace ℝ (Fin d)))) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_norm_apply_algV_of_noHighMult hd A hA hv₀ hv₀_meas hy_meas hy_indep
    hv₀_indep hy_law hv₀_ns] with ω hconv
  exact tendsto_infDist_leadingSingularSpace_zero_of_tendsto_norm hd A (fun k ↦ norm_algV hv₀ k ω)
    hconv
/-- Under uniform spherical initialization, `dist(E_{σ₁}, v^k) → 0` almost surely for any
leading singular multiplicity. -/
theorem ae_tendsto_infDist_leadingSingularSpace_of_hasLaw_uniformSphere {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) (hv₀_law : HasLaw v₀
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val) P) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ infDist (algV A v₀ y k ω)
      (leadingSingularSpace A : Set (EuclideanSpace ℝ (Fin d)))) atTop (𝓝 0) := by
  obtain ⟨v₀', hv₀'_norm, hv₀'_meas, hv₀'_indep, hv₀'_ae, hv₀'_law⟩ :=
    exists_unitSphere_proj_sub hd hv₀_meas hv₀_indep hv₀_law
  filter_upwards [hv₀'_ae, ae_tendsto_norm_apply_algV_of_hasLaw_uniformSphere hd A hv₀'_meas
    hy_meas hy_indep hv₀'_indep hy_law hv₀'_law] with ω heq hconv
  exact tendsto_infDist_leadingSingularSpace_zero_of_tendsto_norm hd A
    (fun k ↦ by rw [← algV_congr_init A heq k]; exact norm_algV hv₀'_norm k ω)
    (hconv.congr fun k ↦ by rw [algV_congr_init A heq k])
end SubspaceConvergence
end Papers.arxiv_2410_08297
end
