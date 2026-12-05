module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Bartman-Szwarc, Anna Ochal, Mircea
   Sofonea, Domingo A. Tarzia, "A new penalty method for elliptic quasivariational
   inequalities", arXiv:2409.16031v1, https://arxiv.org/abs/2409.16031v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.EllipticBoundarySystems.KornElasticity
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import Papers.arxiv_2409_16031.Defs

import PaperLib.Analysis.PolyhedralSteklovRegularity.TraceCompactness
import PaperLib.MeasureTheory.Integral.Pratt
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Contact-Mechanics Setup, Trace Compactness, and Integral Clarke Identity (`arxiv-2409.16031`, §4)

Section 4 (`\label{s5}`) contact-mechanics setup for `\mathcal{P}^c` (`\eqref{51}`) and
`\mathcal{P}^c_n` (`\eqref{51n}`) in Bartman-Szwarc–Ochal–Sofonea–Tarzia (`arXiv:2409.16031`),
proved under standard Lean axioms: boundary partition, energy space `V`, Korn norm equivalence,
trace compactness, `\eqref{trace}`, normal/tangential traces, elasticity `\eqref{IF}`, loads
`\eqref{f0}`/`\eqref{sm}`, constraint `K` `\eqref{KK}`, nonsmooth potential `\eqref{jnu}`, and the
integral Clarke directional derivative identity `\eqref{2a}`.
-/

public section
noncomputable section
namespace Papers.arxiv_2409_16031

open Bornology Filter Function MeasureTheory Metric Set TauCeti.PDE TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal

section GenericHelpers

private lemma isCompactOperator_sum {X Y ι : Type*} [TopologicalSpace X] [AddCommMonoid X]
    [TopologicalSpace Y] [AddCommMonoid Y] [ContinuousAdd Y] {s : Finset ι}
    (f : ι → X → Y) (hf : ∀ i ∈ s, IsCompactOperator (f i)) :
    IsCompactOperator (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (fun x ↦ ∑ i ∈ (∅ : Finset ι), f i x) = 0 from funext fun _ ↦ Finset.sum_empty]
    exact isCompactOperator_zero
  | insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma piLp_sum_ofLp {ι : Type*} {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)]
    (s : Finset ι) (f : ι → PiLp 2 F) (j : ι) : (∑ i ∈ s, f i).ofLp j = ∑ i ∈ s, (f i).ofLp j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]

private lemma coeFn_lp_sum {α ι : Type*} [MeasurableSpace α] {σ : Measure α} (s : Finset ι)
    (f : ι → Lp ℝ 2 σ) (g : ι → α → ℝ) (hf : ∀ i, (f i : α → ℝ) =ᵐ[σ] g i) :
    ((∑ i ∈ s, f i : Lp ℝ 2 σ) : α → ℝ) =ᵐ[σ] fun x ↦ ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℝ 2 σ] with x hx; simpa using hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), hf a, ih] with x hadd hae hs
    rw [hadd, Pi.add_apply, hae, hs, Finset.sum_insert ha]

private lemma memLp_piLp_of_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} [Fintype ι] {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)]
    (f : ∀ i, Lp (F i) 2 μ) : MemLp (fun x ↦ WithLp.toLp 2 (fun i ↦ f i x)) 2 μ := by
  classical
  have hmeas : AEStronglyMeasurable (fun x ↦ WithLp.toLp 2 (fun i ↦ f i x)) μ := by
    rw [show (fun x ↦ WithLp.toLp 2 (fun i ↦ f i x)) =
        fun x ↦ ∑ i : ι, WithLp.toLp 2 (Pi.single i (f i x)) by
      funext x; refine PiLp.ext fun j ↦ ?_
      change f j x = (∑ i : ι, WithLp.toLp 2 (Pi.single i (f i x))).ofLp j
      rw [piLp_sum_ofLp]; simp]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      ((PiLp.continuous_toLp 2 F).comp (continuous_single i)).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (f i))
  have hsum : ∀ s : Finset ι, MemLp (fun x ↦ ∑ i ∈ s, ‖f i x‖) 2 μ := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [show (fun x ↦ ∑ i ∈ insert a s, ‖f i x‖) = fun x ↦ ‖f a x‖ + ∑ i ∈ s, ‖f i x‖ from
        funext fun _ ↦ Finset.sum_insert ha]
      exact (Lp.memLp (f a)).norm.add ih
  refine (hsum Finset.univ).mono' hmeas (Eventually.of_forall fun x ↦ le_of_sq_le_sq ?_
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  rw [PiLp.norm_sq_eq_of_L2]; exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg (f i x)

private lemma memLp_lp2Mul {α : Type*} [MeasurableSpace α] {σ : Measure α}
    (g : α → ℝ) (hgm : AEStronglyMeasurable g σ) (hgb : ∀ᵐ x ∂σ, |g x| ≤ 1) (φ : Lp ℝ 2 σ) :
    MemLp (fun x ↦ g x * φ x) 2 σ :=
  (Lp.memLp φ).mono (hgm.mul (Lp.aestronglyMeasurable φ)) <| hgb.mono fun _ hx ↦ by
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (abs_nonneg _) hx

private def lp2MulCLM {α : Type*} [MeasurableSpace α] {σ : Measure α}
    (g : α → ℝ) (hgm : AEStronglyMeasurable g σ) (hgb : ∀ᵐ x ∂σ, |g x| ≤ 1) :
    Lp ℝ 2 σ →L[ℝ] Lp ℝ 2 σ :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ (memLp_lp2Mul g hgm hgb φ).toLp _
      map_add' := fun φ ψ ↦ Lp.ext <| by
        filter_upwards [(memLp_lp2Mul g hgm hgb (φ + ψ)).coeFn_toLp,
          Lp.coeFn_add ((memLp_lp2Mul g hgm hgb φ).toLp _) ((memLp_lp2Mul g hgm hgb ψ).toLp _),
          (memLp_lp2Mul g hgm hgb φ).coeFn_toLp, (memLp_lp2Mul g hgm hgb ψ).coeFn_toLp,
          Lp.coeFn_add φ ψ] with x h0 ha h1 h2 hφ
        rw [h0, ha, Pi.add_apply, h1, h2, hφ, Pi.add_apply, mul_add]
      map_smul' := fun c φ ↦ Lp.ext <| by
        filter_upwards [(memLp_lp2Mul g hgm hgb (c • φ)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_lp2Mul g hgm hgb φ).toLp _),
          (memLp_lp2Mul g hgm hgb φ).coeFn_toLp, Lp.coeFn_smul c φ] with x h0 hs h1 hφ
        simp only [RingHom.id_apply]
        rw [h0, hs, Pi.smul_apply, smul_eq_mul, h1, hφ, Pi.smul_apply, smul_eq_mul]; ring }
    1 fun φ ↦ by
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg φ)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_mono_ae (Lp.memLp _).norm.integrable_sq (Lp.memLp φ).norm.integrable_sq ?_
      filter_upwards [(memLp_lp2Mul g hgm hgb φ).coeFn_toLp, hgb] with x hx hgx
      rw [hx, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (sq_abs (g x) ▸ pow_le_one₀ (abs_nonneg _) hgx)

private lemma coeFn_lp2MulCLM {α : Type*} [MeasurableSpace α] {σ : Measure α}
    (g : α → ℝ) (hgm : AEStronglyMeasurable g σ) (hgb : ∀ᵐ x ∂σ, |g x| ≤ 1) (φ : Lp ℝ 2 σ) :
    (lp2MulCLM g hgm hgb φ : α → ℝ) =ᵐ[σ] fun x ↦ g x * φ x := (memLp_lp2Mul g hgm hgb φ).coeFn_toLp

private lemma integrable_inner_of_memLp {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure α} {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ ∧
      ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have hprod : (fun x ↦ ‖f x‖ * ‖g x‖) =ᵐ[μ] fun x ↦ ⟪hf.norm.toLp _ x, hg.norm.toLp _ x⟫_ℝ := by
    filter_upwards [hf.norm.coeFn_toLp, hg.norm.coeFn_toLp] with x hx hy
    rw [hx, hy, Real.inner_apply]
  refine ⟨(L2.integrable_inner (hf.norm.toLp _) (hg.norm.toLp _)).congr hprod.symm |>.mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ (Real.norm_eq_abs _).symm ▸ abs_real_inner_le_norm _ _), ?_⟩
  rw [integral_congr_ae hprod, ← L2.inner_def]
  exact (real_inner_le_norm _ _).trans_eq (by
    rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm _ hf.aestronglyMeasurable,
      eLpNorm_norm _ hg.aestronglyMeasurable])

private lemma integral_mul_abs_le_norm {α : Type*} [MeasurableSpace α] {σ : Measure α}
    (f g : Lp ℝ 2 σ) :
    Integrable (fun x ↦ |f x| * |g x|) σ ∧ ∫ x, |f x| * |g x| ∂σ ≤ ‖f‖ * ‖g‖ := by
  have h := integrable_inner_of_memLp (Lp.memLp f).norm (Lp.memLp g).norm
  refine ⟨h.1.congr (Eventually.of_forall fun _ ↦ by
    simp only [Real.inner_apply, Real.norm_eq_abs]), ?_⟩
  have h2 := h.2
  rw [eLpNorm_norm _ (Lp.aestronglyMeasurable f), eLpNorm_norm _ (Lp.aestronglyMeasurable g),
    ← Lp.norm_def, ← Lp.norm_def] at h2
  simpa only [Real.norm_eq_abs, abs_abs] using h2

private lemma integral_const_mul_abs_le {α : Type*} [MeasurableSpace α] {σ : Measure α}
    [IsFiniteMeasure σ] {c : ℝ} (hc : 0 ≤ c) (f : Lp ℝ 2 σ) :
    Integrable (fun x ↦ c * |f x|) σ ∧ ∫ x, c * |f x| ∂σ ≤ c * Real.sqrt (σ.real univ) * ‖f‖ := by
  have h := integrable_inner_of_memLp (memLp_const c) (Lp.memLp f).norm
  have hn : (eLpNorm (fun _ : α ↦ c) 2 σ).toReal = c * Real.sqrt (σ.real univ) := by
    rw [← Lp.norm_toLp _ (memLp_const c), ← Real.sqrt_sq (norm_nonneg _),
      MemLp.norm_toLp_sq (memLp_const c), integral_const, smul_eq_mul, Real.norm_eq_abs,
      abs_of_nonneg hc, Real.sqrt_mul measureReal_nonneg, Real.sqrt_sq hc, mul_comm]
  refine ⟨h.1.congr (Eventually.of_forall fun _ ↦ by
    simp only [Real.inner_apply, Real.norm_eq_abs]), ?_⟩
  have h2 := h.2
  rw [eLpNorm_norm _ (Lp.aestronglyMeasurable f), ← Lp.norm_def, hn] at h2
  simpa only [Real.norm_eq_abs, abs_abs, abs_of_nonneg hc] using h2

private lemma integral_growth_mul_abs_le {α : Type*} [MeasurableSpace α] {σ : Measure α}
    [IsFiniteMeasure σ] {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (u v : Lp ℝ 2 σ) :
    Integrable (fun x ↦ (c₀ + c₁ * |u x|) * |v x|) σ ∧
      ∫ x, (c₀ + c₁ * |u x|) * |v x| ∂σ ≤ (c₀ * Real.sqrt (σ.real univ) + c₁ * ‖u‖) * ‖v‖ := by
  have h0 := integral_const_mul_abs_le hc₀ v; have h1 := integral_mul_abs_le_norm u v
  refine ⟨(h0.1.add (h1.1.const_mul c₁)).congr (Eventually.of_forall fun _ ↦ by
    dsimp only [Pi.add_apply]; ring), ?_⟩
  have hsplit : ∫ x, (c₀ + c₁ * |u x|) * |v x| ∂σ =
      ∫ x, c₀ * |v x| ∂σ + c₁ * ∫ x, |u x| * |v x| ∂σ := by
    rw [show (fun x ↦ (c₀ + c₁ * |u x|) * |v x|) = fun x ↦ c₀ * |v x| + c₁ * (|u x| * |v x|) from
      funext fun _ ↦ by ring, integral_add h0.1 (h1.1.const_mul c₁)]
    congr 1; exact integral_const_mul c₁ (fun x ↦ |u x| * |v x|)
  calc ∫ x, (c₀ + c₁ * |u x|) * |v x| ∂σ
      = ∫ x, c₀ * |v x| ∂σ + c₁ * ∫ x, |u x| * |v x| ∂σ := hsplit
    _ ≤ c₀ * Real.sqrt (σ.real univ) * ‖v‖ + c₁ * (‖u‖ * ‖v‖) := by gcongr; exacts [h0.2, h1.2]
    _ = (c₀ * Real.sqrt (σ.real univ) + c₁ * ‖u‖) * ‖v‖ := by ring

private lemma aestronglyMeasurable_caratheodory {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [TopologicalSpace E] [NormedAddCommGroup F]
    {g : α → E → F} {u : α → E} (hg_meas : ∀ e : E, AEStronglyMeasurable (fun x ↦ g x e) μ)
    (hg_cont : ∀ᵐ x ∂μ, Continuous (g x)) (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun x ↦ g x (u x)) μ := by
  let v := hu.mk u; have hv : StronglyMeasurable v := hu.stronglyMeasurable_mk
  let seq : ℕ → α → F := fun n x ↦ g x (hv.approx n x)
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := seq) (fun n ↦ ?_) ?_
  · rw [show seq n = fun x ↦ ∑ e ∈ (hv.approx n).range,
        ((hv.approx n ⁻¹' {e}).indicator (fun y ↦ g y e)) x by
      ext x; rw [Finset.sum_eq_single (hv.approx n x)]
      · simp [seq]
      · intro e _ hne; rw [Set.indicator_of_notMem (by simpa using hne.symm)]
      · exact fun h ↦ (h ((hv.approx n).mem_range_self x)).elim]
    exact Finset.aestronglyMeasurable_fun_sum _ fun e _ ↦
      (hg_meas e).indicator ((hv.approx n).measurableSet_fiber e)
  · filter_upwards [hg_cont, hu.ae_eq_mk] with x hc hx
    rw [hx]; exact (hc.tendsto (v x)).comp (hv.tendsto_approx x)

end GenericHelpers

section ContactModules

variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)
local notation "σ∂" => euclideanSurfaceMeasure

/-! ### 1. Domain Partition, Contact Energy Space, and Korn Norm Equivalence -/

section DomainAndSpace

/-- Ambient dimension `d ∈ {2, 3}` implies `0 < d`. -/
theorem dim_pos_of_two_or_three (hd23 : d = 2 ∨ d = 3) : 0 < d := by
  rcases hd23 with rfl | rfl <;> omega

/-- Measurable partition `(Γ₁, Γ₂, Γ₃)` of `∂Ω` with positive clamping and contact measures. -/
def IsContactBoundaryPartition (Ω : Opens Euc) (Γ₁ Γ₂ Γ₃ : Set Euc) : Prop :=
  MeasurableSet Γ₁ ∧ MeasurableSet Γ₂ ∧ MeasurableSet Γ₃ ∧
    Disjoint Γ₁ Γ₂ ∧ Disjoint Γ₁ Γ₃ ∧ Disjoint Γ₂ Γ₃ ∧
    Γ₁ ∪ Γ₂ ∪ Γ₃ = frontier ↑Ω ∧ 0 < σ∂ ↑Ω Γ₁ ∧ 0 < σ∂ ↑Ω Γ₃

@[simp, grind =] theorem isContactBoundaryPartition_iff {Ω : Opens Euc} {Γ₁ Γ₂ Γ₃ : Set Euc} :
    IsContactBoundaryPartition Ω Γ₁ Γ₂ Γ₃ ↔
      MeasurableSet Γ₁ ∧ MeasurableSet Γ₂ ∧ MeasurableSet Γ₃ ∧
        Disjoint Γ₁ Γ₂ ∧ Disjoint Γ₁ Γ₃ ∧ Disjoint Γ₂ Γ₃ ∧
        Γ₁ ∪ Γ₂ ∪ Γ₃ = frontier ↑Ω ∧ 0 < σ∂ ↑Ω Γ₁ ∧ 0 < σ∂ ↑Ω Γ₃ := Iff.rfl

theorem IsContactBoundaryPartition.subset_frontier_one {Ω : Opens Euc} {Γ₁ Γ₂ Γ₃ : Set Euc}
    (h : IsContactBoundaryPartition Ω Γ₁ Γ₂ Γ₃) : Γ₁ ⊆ frontier ↑Ω :=
  h.2.2.2.2.2.2.1 ▸ subset_union_left.trans subset_union_left

theorem IsContactBoundaryPartition.subset_frontier_two {Ω : Opens Euc} {Γ₁ Γ₂ Γ₃ : Set Euc}
    (h : IsContactBoundaryPartition Ω Γ₁ Γ₂ Γ₃) : Γ₂ ⊆ frontier ↑Ω :=
  h.2.2.2.2.2.2.1 ▸ subset_union_right.trans subset_union_left

theorem IsContactBoundaryPartition.subset_frontier_three {Ω : Opens Euc} {Γ₁ Γ₂ Γ₃ : Set Euc}
    (h : IsContactBoundaryPartition Ω Γ₁ Γ₂ Γ₃) : Γ₃ ⊆ frontier ↑Ω :=
  h.2.2.2.2.2.2.1 ▸ subset_union_right

/-- Contact energy space `V = {v ∈ H¹(Ω)^d : v = 0 on Γ₁}`, using `MixedDirichletH1Vec`. -/
abbrev ContactSpace (hd : 0 < d) {Ω : Opens Euc} (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc))
    (Γ₁ : Set Euc) := MixedDirichletH1Vec hd hΩ Γ₁

variable {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {Γ₁ : Set (EuclideanSpace ℝ (Fin d))}

/-- Strain inner product `(u, v)_V = (ε(u), ε(v))_Q`. -/
@[expose] def strainInner (u v : ContactSpace hd hΩ Γ₁) : ℝ :=
  ⟪sobolevSymmStrainL (u : SobolevH1Vec Ω), sobolevSymmStrainL (v : SobolevH1Vec Ω)⟫_ℝ

theorem strainInner_def (u v : ContactSpace hd hΩ Γ₁) :
    strainInner u v =
      ⟪sobolevSymmStrainL (u : SobolevH1Vec Ω), sobolevSymmStrainL (v : SobolevH1Vec Ω)⟫_ℝ := rfl

@[simp, grind =] theorem strainInner_eq (u v : ContactSpace hd hΩ Γ₁) :
    strainInner u v =
      ⟪sobolevSymmStrainL (u : SobolevH1Vec Ω), sobolevSymmStrainL (v : SobolevH1Vec Ω)⟫_ℝ := rfl

theorem strainInner_symm (u v : ContactSpace hd hΩ Γ₁) : strainInner u v = strainInner v u :=
  real_inner_comm _ _

/-- Strain norm `‖u‖_V = ‖ε(u)‖_Q`. -/
@[expose] def strainNorm (u : ContactSpace hd hΩ Γ₁) : ℝ :=
  ‖sobolevSymmStrainL (u : SobolevH1Vec Ω)‖

theorem strainNorm_def (u : ContactSpace hd hΩ Γ₁) :
    strainNorm u = ‖sobolevSymmStrainL (u : SobolevH1Vec Ω)‖ := rfl

@[simp, grind =] theorem strainNorm_eq (u : ContactSpace hd hΩ Γ₁) :
    strainNorm u = ‖sobolevSymmStrainL (u : SobolevH1Vec Ω)‖ := rfl

theorem strainNorm_nonneg (u : ContactSpace hd hΩ Γ₁) : 0 ≤ strainNorm u := norm_nonneg _

theorem strainNorm_sq_eq_strainInner (u : ContactSpace hd hΩ Γ₁) :
    strainNorm u ^ 2 = strainInner u u := (real_inner_self_eq_norm_sq _).symm

/-- Korn norm equivalence on `ContactSpace`: `C_K ‖u‖_{H¹}² ≤ ‖ε(u)‖_Q² ≤ ‖u‖_{H¹}²`. -/
theorem korn_norm_equivalence (hd : 0 < d) {Ω : Opens Euc}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)) (hconn : IsConnected (Ω : Set Euc))
    {Γ₁ : Set Euc} (hΓ₁_meas : MeasurableSet Γ₁) (hΓ₁_sub : Γ₁ ⊆ frontier ↑Ω)
    (hΓ₁_pos : 0 < σ∂ ↑Ω Γ₁) :
    ∃ CK : ℝ, 0 < CK ∧ ∀ u : ContactSpace hd hΩ Γ₁,
      CK * ‖u‖ ^ 2 ≤ strainNorm u ^ 2 ∧ strainNorm u ^ 2 ≤ ‖u‖ ^ 2 := by
  obtain ⟨CK, hCK, hKorn⟩ := korn_first_clamped_inequality hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos
  refine ⟨CK, hCK, fun u ↦ ⟨hKorn u, ?_⟩⟩
  have h1 := pow_le_pow_left₀ (strainNorm_nonneg u)
    (norm_sobolevSymmStrainL_le_norm_sobolevGradL (u : SobolevH1Vec Ω)) 2
  have h2 : ‖sobolevGradL (u : SobolevH1Vec Ω)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [← Submodule.norm_coe u, norm_sobolevH1Vec_sq_eq]
    linarith [sq_nonneg ‖sobolevH1VecValueL (u : SobolevH1Vec Ω)‖]
  exact h1.trans h2

/-- `ContactSpace` is reflexive as a real Hilbert space. -/
theorem surjective_inclusionInDoubleDual_contactSpace (hd : 0 < d) {Ω : Opens Euc}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)) (Γ₁ : Set Euc) :
    Surjective (NormedSpace.inclusionInDoubleDual ℝ (ContactSpace hd hΩ Γ₁)) :=
  TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace

end DomainAndSpace

/-! ### 2. Boundary Trace Spaces, Compactness, Trace Bound, and Normal/Tangential Traces -/

section TracesAndCompactness

/-- Vector-valued `L²(Γ)^d` trace space with respect to `(d - 1)`-dimensional surface measure. -/
abbrev TraceSpace (Ω : Opens Euc) (Γ : Set Euc) :=
  PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 ((σ∂ ↑Ω).restrict Γ))

/-- `TraceSpace Ω Γ` is reflexive as a real Hilbert space. -/
theorem surjective_inclusionInDoubleDual_traceSpace (Ω : Opens Euc) (Γ : Set Euc) :
    Surjective (NormedSpace.inclusionInDoubleDual ℝ (TraceSpace Ω Γ)) :=
  TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace

private lemma isFiniteMeasure_euclideanSurfaceMeasure {Ω : Opens Euc}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)) : IsFiniteMeasure (σ∂ (Ω : Set Euc)) :=
  ⟨by rw [euclideanSurfaceMeasure_univ]
      have hlt := euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
      rwa [euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self] at hlt⟩

private abbrev splitOpens' (hd : 0 < d) (Ω : Opens Euc) :
    Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
  ⟨euclideanSplitEquiv hd '' ↑Ω, (euclideanSplitEquiv hd).toHomeomorph.isOpenMap _ Ω.isOpen⟩

private lemma measurePreserving_splitSurface (hd : 0 < d) (Ω : Opens Euc) :
    MeasurePreserving (euclideanSplitEquiv hd) (σ∂ ↑Ω)
      ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1)))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).restrict
        (frontier (splitOpens' hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))))) := by
  let e := euclideanSplitEquiv hd
  have hmp_all : MeasurePreserving e (μHE[d - 1] : Measure Euc)
      (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1)))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) := by
    refine ⟨e.continuous.measurable, ?_⟩; ext s hs
    have hpre : e ⁻¹' s = e.symm '' s := by
      ext x; exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩,
        fun ⟨y, hy, hyx⟩ ↦ by rwa [← hyx, Set.mem_preimage, e.apply_symm_apply]⟩
    rw [Measure.map_apply e.continuous.measurable hs, finrank_euclideanSpace_fin, hpre]
    exact e.symm.isometry.euclideanHausdorffMeasure_image s
  have hfr : e ⁻¹' frontier (splitOpens' hd Ω : Set _) = frontier ↑Ω := by
    change e ⁻¹' frontier (e.toHomeomorph '' ↑Ω) = _; rw [← e.toHomeomorph.image_frontier]
    exact e.injective.preimage_image _
  rw [euclideanSurfaceMeasure_def, ← hfr]
  exact hmp_all.restrict_preimage isClosed_frontier.measurableSet

/-- Trace compactness of `frontierTraceEuclidL` on bounded Lipschitz domains. -/
theorem isCompactOperator_frontierTraceEuclidL (hd : 0 < d) {Ω : Opens Euc}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)) :
    IsCompactOperator (frontierTraceEuclidL hd hΩ) := by
  obtain ⟨L, hLD1, hLD2⟩ := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let e_lin := euclideanSplitEquiv hd; let e := e_lin.toAffineIsometryEquiv
  let Ω' := splitOpens' hd Ω
  have hΩ'Ω : (Ω' : Set _) = e.symm ⁻¹' ↑Ω := e_lin.toEquiv.image_eq_preimage_symm _
  have hΩΩ' : (Ω : Set _) = e ⁻¹' ↑Ω' := (e.injective.preimage_image _).symm
  let pullL := TauCeti.W1p.compAffineIsometryEquivL (p := 2) e.symm hΩ'Ω
  let pushL := TauCeti.W1p.compAffineIsometryEquivL (p := 2) e.symm.symm hΩΩ'
  let tr' := TauCeti.W1p.frontierTrace (Ω := Ω') (p := 2) ENNReal.ofNat_ne_top hLD1 hLD2
  let hmp := measurePreserving_splitSurface hd Ω
  let backL := (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ e_lin hmp).toContinuousLinearMap
  have hmp_vol : MeasurePreserving e (volume.restrict ↑Ω) (volume.restrict ↑Ω') := by
    have h1 := e.measurePreserving.restrict_preimage Ω'.isOpen.measurableSet; rwa [← hΩΩ'] at h1
  have hcomp_eq : (frontierTraceEuclidL hd hΩ).comp pushL = backL.comp tr' := by
    refine DFunLike.coe_injective <|
      (TauCeti.W1p.denseRange_restrictL_ofTestFunctionₗ_top (Ω := Ω') (p := 2)
        ENNReal.ofNat_ne_top hLD1 hLD2).equalizer
        ((frontierTraceEuclidL hd hΩ).comp pushL).continuous (backL.comp tr').continuous
        (funext fun φ ↦ Lp.ext ?_)
    let w := TauCeti.W1p.restrictL (le_top : Ω' ≤ ⊤) (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)
    have hL := frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ
      (φ.continuous.comp e.continuous).continuousOn
      ((TauCeti.W1p.value_compAffineIsometryEquivL_ae e.symm.symm hΩΩ' w).trans
        (hmp_vol.quasiMeasurePreserving.ae (TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae _ φ)))
    have htr := TauCeti.W1p.frontierTrace_ae_eq_of_continuousOn (Ω := Ω') (p := 2)
      ENNReal.ofNat_ne_top hLD1 hLD2 φ.continuous.continuousOn
      (TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ)
    filter_upwards [hL, Lp.coeFn_compMeasurePreserving (tr' w) hmp,
      hmp.quasiMeasurePreserving.ae htr] with x hxL hx1 hx2
    change (frontierTraceEuclidL hd hΩ (pushL w)) x = (Lp.compMeasurePreserving e_lin hmp (tr' w)) x
    rw [hxL, hx1]; dsimp only [Function.comp_apply]; rw [hx2]; rfl
  have hfactor : frontierTraceEuclidL hd hΩ = backL.comp (tr'.comp pullL) :=
    ContinuousLinearMap.ext fun u ↦ by
      have hpp : pushL (pullL u) = u :=
        TauCeti.W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL e.symm hΩ'Ω hΩΩ' u
      simpa only [ContinuousLinearMap.comp_apply, hpp] using DFunLike.congr_fun hcomp_eq (pullL u)
  rw [hfactor]
  exact ((TauCeti.W1p.isCompactOperator_frontierTrace hLD1 hLD2).comp_clm pullL).clm_comp backL

/-- Compactness of the scalar partial boundary trace `partialBoundaryTraceL hd hΩ Γ`. -/
theorem isCompactOperator_partialBoundaryTraceL (hd : 0 < d) {Ω : Opens Euc}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)) (Γ : Set Euc) :
    IsCompactOperator (partialBoundaryTraceL hd hΩ Γ) := by
  let R : Lp ℝ 2 (σ∂ ↑Ω) →L[ℝ] Lp ℝ 2 ((σ∂ ↑Ω).restrict Γ) := Lp.LpToLpOfMeasureLeSMul
    (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top (by simpa [one_smul] using
      (Measure.restrict_le_self : (σ∂ ↑Ω).restrict Γ ≤ σ∂ ↑Ω))
  rw [show partialBoundaryTraceL hd hΩ Γ = R.comp (frontierTraceEuclidL hd hΩ) by
    ext u; exact (partialBoundaryTraceL_ae_eq hd hΩ Γ u).trans (Lp.coeFn_LpToLpOfMeasureLeSMul
      (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top (by simpa [one_smul] using
        (Measure.restrict_le_self : (σ∂ ↑Ω).restrict Γ ≤ σ∂ ↑Ω)) _).symm]
  exact (isCompactOperator_frontierTraceEuclidL hd hΩ).clm_comp R

private def piLpSingleCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (i : Fin d) :
    X →L[ℝ] PiLp 2 (fun _ : Fin d ↦ X) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun j ↦ if j = i then x else 0)
      map_add' := fun _ _ ↦ PiLp.ext fun j ↦ by by_cases hj : j = i <;> simp [hj]
      map_smul' := fun _ _ ↦ PiLp.ext fun j ↦ by by_cases hj : j = i <;> simp [hj] }
    1 fun x ↦ by
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg x)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [PiLp.norm_sq_eq_of_L2]
      rw [show (∑ j : Fin d, ‖if j = i then x else (0 : X)‖ ^ 2) =
          ∑ j : Fin d, if j = i then ‖x‖ ^ 2 else 0 from
        Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp, Finset.sum_ite_eq' Finset.univ i]
      simp

/-- Compactness of the vector-valued partial boundary trace `vecPartialBoundaryTraceL hd hΩ Γ`. -/
theorem isCompactOperator_vecPartialBoundaryTraceL (hd : 0 < d) {Ω : Opens Euc}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)) (Γ : Set Euc) :
    IsCompactOperator (vecPartialBoundaryTraceL hd hΩ Γ) := by
  let f (i : Fin d) : SobolevH1Vec Ω →L[ℝ] TraceSpace Ω Γ := (piLpSingleCLM i).comp
    ((partialBoundaryTraceL hd hΩ Γ).comp (PiLp.proj 2 (fun _ : Fin d ↦ TauCeti.W1p volume Ω 2) i))
  have hsum : (vecPartialBoundaryTraceL hd hΩ Γ : SobolevH1Vec Ω → TraceSpace Ω Γ) =
      fun u ↦ ∑ i : Fin d, f i u := by
    ext1 u; refine PiLp.ext fun j ↦ ?_
    rw [vecPartialBoundaryTraceL_apply, piLp_sum_ofLp]
    simp [f, piLpSingleCLM, Finset.sum_ite_eq]
  rw [hsum]
  exact isCompactOperator_sum (fun i u ↦ f i u) fun i _ ↦
    ((isCompactOperator_partialBoundaryTraceL hd hΩ Γ).comp_clm
      (PiLp.proj 2 (fun _ : Fin d ↦ TauCeti.W1p volume Ω 2) i)).clm_comp (piLpSingleCLM i)

/-- Boundary trace `γ_Γ : V →L[ℝ] L²(Γ)^d` restricting `vecPartialBoundaryTraceL` to `V`. -/
@[expose] def contactTraceL (hd : 0 < d) {Ω : Opens Euc}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)) (Γ₁ Γ : Set Euc) :
    ContactSpace hd hΩ Γ₁ →L[ℝ] TraceSpace Ω Γ :=
  (vecPartialBoundaryTraceL hd hΩ Γ).comp (mixedDirichletSubmodule hd hΩ Γ₁).subtypeL

theorem contactTraceL_def (hd : 0 < d) {Ω : Opens Euc}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)) (Γ₁ Γ : Set Euc) :
    contactTraceL hd hΩ Γ₁ Γ =
      (vecPartialBoundaryTraceL hd hΩ Γ).comp (mixedDirichletSubmodule hd hΩ Γ₁).subtypeL := rfl

@[simp, grind =] theorem contactTraceL_apply (hd : 0 < d) {Ω : Opens Euc}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)) (Γ₁ Γ : Set Euc) (u : ContactSpace hd hΩ Γ₁) :
    contactTraceL hd hΩ Γ₁ Γ u = vecPartialBoundaryTraceL hd hΩ Γ (u : SobolevH1Vec Ω) := rfl

/-- Compactness of `contactTraceL hd hΩ Γ₁ Γ : V →L[ℝ] L²(Γ)^d`. -/
theorem isCompactOperator_contactTraceL (hd : 0 < d) {Ω : Opens Euc}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)) (Γ₁ Γ : Set Euc) :
    IsCompactOperator (contactTraceL hd hΩ Γ₁ Γ) :=
  (isCompactOperator_vecPartialBoundaryTraceL hd hΩ Γ).comp_clm
    (mixedDirichletSubmodule hd hΩ Γ₁).subtypeL

/-- Trace inequality `‖v‖_{L²(∂Ω)^d} ≤ d₀ ‖v‖_V` on `ContactSpace`. -/
theorem exists_traceBound_strain (hd : 0 < d) {Ω : Opens Euc}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)) (hconn : IsConnected (Ω : Set Euc))
    {Γ₁ : Set Euc} (hΓ₁_meas : MeasurableSet Γ₁) (hΓ₁_sub : Γ₁ ⊆ frontier ↑Ω)
    (hΓ₁_pos : 0 < σ∂ ↑Ω Γ₁) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ v : ContactSpace hd hΩ Γ₁,
      ‖vecFrontierTraceEuclidL hd hΩ (v : SobolevH1Vec Ω)‖ ≤ d₀ * strainNorm v := by
  obtain ⟨CK, hCK, hKorn⟩ := korn_norm_equivalence hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos
  let γ := vecFrontierTraceEuclidL hd hΩ
  refine ⟨max 1 (‖γ‖ * (Real.sqrt CK)⁻¹), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun v ↦ ?_⟩
  have hv_le : ‖v‖ ≤ (Real.sqrt CK)⁻¹ * strainNorm v :=
    (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hCK)).mpr
      ((pow_le_pow_iff_left₀ (by positivity) (strainNorm_nonneg v) two_ne_zero).mp <| by
        rw [mul_pow, Real.sq_sqrt hCK.le]; exact (hKorn v).1)
  calc ‖γ (v : SobolevH1Vec Ω)‖ ≤ ‖γ‖ * ‖v‖ := (γ.le_opNorm _).trans_eq (by rw [Submodule.norm_coe])
    _ ≤ ‖γ‖ * ((Real.sqrt CK)⁻¹ * strainNorm v) := mul_le_mul_of_nonneg_left hv_le (norm_nonneg γ)
    _ ≤ max 1 (‖γ‖ * (Real.sqrt CK)⁻¹) * strainNorm v := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (strainNorm_nonneg v)

theorem norm_contactTraceL_le_strain (hd : 0 < d) {Ω : Opens Euc}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)} {Γ₁ Γ : Set Euc} {d₀ : ℝ}
    (htr : ∀ v : ContactSpace hd hΩ Γ₁,
      ‖vecFrontierTraceEuclidL hd hΩ (v : SobolevH1Vec Ω)‖ ≤ d₀ * strainNorm v)
    (v : ContactSpace hd hΩ Γ₁) : ‖contactTraceL hd hΩ Γ₁ Γ v‖ ≤ d₀ * strainNorm v :=
  (norm_vecPartialBoundaryTraceL_le hd hΩ Γ (v : SobolevH1Vec Ω)).trans (htr v)

private lemma norm_outwardNormal_ae_one {Ω : Opens Euc} (Γ : Set Euc) {ν : Euc → Euc}
    (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) : ∀ᵐ x ∂((σ∂ ↑Ω).restrict Γ), ‖ν x‖ = 1 := by
  have hmem : ∀ᵐ x ∂(σ∂ (Ω : Set Euc)), x ∈ frontier (Ω : Set Euc) := by
    rw [euclideanSurfaceMeasure_def]; exact ae_restrict_mem isClosed_frontier.measurableSet
  exact Filter.Eventually.mono (ae_mono Measure.restrict_le_self hmem) fun x hx ↦
    (isBoundaryOutwardNormal_iff.mp hν).1 x hx

/-- Pointwise trace vector `(ξ₁ x, …, ξ_d x) ∈ ℝ^d` for `ξ ∈ TraceSpace Ω Γ`. -/
@[expose] def traceVecEval {Ω : Opens Euc} {Γ : Set Euc} (ξ : TraceSpace Ω Γ) (x : Euc) : Euc :=
  WithLp.toLp 2 (fun i ↦ ξ i x)

theorem traceVecEval_def {Ω : Opens Euc} {Γ : Set Euc} (ξ : TraceSpace Ω Γ) (x : Euc) :
    traceVecEval ξ x = WithLp.toLp 2 (fun i ↦ ξ i x) := rfl

@[simp, grind =] theorem traceVecEval_apply {Ω : Opens Euc} {Γ : Set Euc} (ξ : TraceSpace Ω Γ)
    (x : Euc) (i : Fin d) : traceVecEval ξ x i = ξ i x := rfl

theorem memLp_traceVecEval {Ω : Opens Euc} {Γ : Set Euc} (ξ : TraceSpace Ω Γ) :
    MemLp (traceVecEval ξ) 2 ((σ∂ ↑Ω).restrict Γ) := memLp_piLp_of_lp (fun i ↦ ξ i)

private lemma integral_norm_traceVecEval_sq {Ω : Opens Euc} {Γ : Set Euc} (ξ : TraceSpace Ω Γ) :
    ∫ x in Γ, ‖traceVecEval ξ x‖ ^ 2 ∂(σ∂ ↑Ω) = ‖ξ‖ ^ 2 := by
  simp_rw [fun x ↦ show ‖traceVecEval ξ x‖ ^ 2 = ∑ i : Fin d, ‖ξ i x‖ ^ 2 by
    rw [EuclideanSpace.norm_sq_eq]; rfl]
  rw [integral_finsetSum Finset.univ fun i _ ↦ (Lp.memLp (ξ i)).norm.integrable_sq,
    PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ ↦ Lp.integral_norm_sq_eq_norm_sq (ξ i)

private lemma outwardNormal_coord_meas {Ω : Opens Euc} {Γ : Set Euc} {ν : Euc → Euc}
    (hν_meas : Measurable ν) (i : Fin d) :
    AEStronglyMeasurable (fun x ↦ ν x i) ((σ∂ ↑Ω).restrict Γ) :=
  ((PiLp.continuous_apply 2 _ i).measurable.comp hν_meas).aestronglyMeasurable

private lemma outwardNormal_coord_bd {Ω : Opens Euc} (Γ : Set Euc) {ν : Euc → Euc}
    (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (i : Fin d) :
    ∀ᵐ x ∂((σ∂ ↑Ω).restrict Γ), |ν x i| ≤ 1 :=
  (norm_outwardNormal_ae_one Γ hν).mono fun x hx ↦ by
    rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le (ν x) i).trans_eq hx

/-- Normal trace operator `ξ ↦ ξ · ν : TraceSpace Ω Γ →L[ℝ] L²(Γ, σ_∂ ⌞ Γ)`. -/
def normalCompL {Ω : Opens Euc} (Γ : Set Euc) (ν : Euc → Euc)
    (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν) :
    TraceSpace Ω Γ →L[ℝ] Lp ℝ 2 ((σ∂ ↑Ω).restrict Γ) :=
  ∑ i : Fin d, (lp2MulCLM (fun x ↦ ν x i) (outwardNormal_coord_meas hν_meas i)
    (outwardNormal_coord_bd Γ hν i)).comp (PiLp.proj 2 (fun _ : Fin d ↦ Lp ℝ 2 _) i)

/-- Tangential trace operator `ξ ↦ ξ - (ξ · ν) ν : TraceSpace Ω Γ →L[ℝ] TraceSpace Ω Γ`. -/
def tangentialCompL {Ω : Opens Euc} (Γ : Set Euc) (ν : Euc → Euc)
    (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν) :
    TraceSpace Ω Γ →L[ℝ] TraceSpace Ω Γ :=
  ContinuousLinearMap.id ℝ (TraceSpace Ω Γ) - (∑ i : Fin d, (piLpSingleCLM i).comp
    (lp2MulCLM (fun x ↦ ν x i) (outwardNormal_coord_meas hν_meas i)
      (outwardNormal_coord_bd Γ hν i))).comp (normalCompL Γ ν hν hν_meas)

section NormalTangentialAPI
variable {Ω : Opens (EuclideanSpace ℝ (Fin d))} (Γ : Set (EuclideanSpace ℝ (Fin d)))
  {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  (hν : IsBoundaryOutwardNormal (Ω : Set (EuclideanSpace ℝ (Fin d))) ν) (hν_meas : Measurable ν)

theorem normalCompL_ae_eq (ξ : TraceSpace Ω Γ) :
    (normalCompL Γ ν hν hν_meas ξ : Euc → ℝ) =ᵐ[(σ∂ ↑Ω).restrict Γ]
      fun x ↦ ⟪traceVecEval ξ x, ν x⟫_ℝ := by
  let T (i : Fin d) := lp2MulCLM (fun x ↦ ν x i) (outwardNormal_coord_meas hν_meas i)
    (outwardNormal_coord_bd Γ hν i)
  have hfin := coeFn_lp_sum Finset.univ (fun i ↦ T i (ξ i)) (fun i x ↦ ν x i * ξ i x)
    fun i ↦ coeFn_lp2MulCLM _ _ _ (ξ i)
  rw [show (normalCompL Γ ν hν hν_meas ξ : Lp ℝ 2 _) = ∑ i : Fin d, T i (ξ i) by
    simp [normalCompL, T]]
  filter_upwards [hfin] with x hx
  rw [hx, PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Real.inner_apply, traceVecEval_apply, mul_comm]

theorem norm_normalCompL_apply_le (ξ : TraceSpace Ω Γ) : ‖normalCompL Γ ν hν hν_meas ξ‖ ≤ ‖ξ‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg ξ)
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← integral_norm_traceVecEval_sq ξ]
  refine integral_mono_ae (Lp.memLp _).norm.integrable_sq
    (memLp_traceVecEval ξ).norm.integrable_sq ?_
  filter_upwards [normalCompL_ae_eq Γ hν hν_meas ξ, norm_outwardNormal_ae_one Γ hν] with x hx hνx
  rw [hx, Real.norm_eq_abs, sq_abs, ← sq_abs ⟪traceVecEval ξ x, ν x⟫_ℝ]
  exact pow_le_pow_left₀ (abs_nonneg _)
    ((abs_real_inner_le_norm _ _).trans_eq (by rw [hνx, mul_one])) 2

theorem norm_normalCompL_le_one : ‖normalCompL Γ ν hν hν_meas‖ ≤ 1 :=
  (normalCompL Γ ν hν hν_meas).opNorm_le_bound zero_le_one fun ξ ↦
    (norm_normalCompL_apply_le Γ hν hν_meas ξ).trans_eq (one_mul _).symm

theorem traceVecEval_tangentialCompL_ae (ξ : TraceSpace Ω Γ) :
    ∀ᵐ x ∂((σ∂ ↑Ω).restrict Γ), traceVecEval (tangentialCompL Γ ν hν hν_meas ξ) x =
      traceVecEval ξ x - normalCompL Γ ν hν hν_meas ξ x • ν x := by
  let φ := normalCompL Γ ν hν hν_meas ξ
  let T (i : Fin d) := lp2MulCLM (fun x ↦ ν x i) (outwardNormal_coord_meas hν_meas i)
    (outwardNormal_coord_bd Γ hν i)
  have hcomp : ∀ i : Fin d, ((tangentialCompL Γ ν hν hν_meas ξ i : Lp ℝ 2 _) : Euc → ℝ) =ᵐ[
      (σ∂ ↑Ω).restrict Γ] fun x ↦ ξ i x - φ x * ν x i := fun i ↦ by
    have htan : tangentialCompL Γ ν hν hν_meas ξ i = ξ i - T i φ := by
      change (ξ - (∑ j : Fin d, (piLpSingleCLM j).comp (T j)) φ) i = _
      rw [PiLp.sub_apply]; congr 1; rw [sum_apply]
      change (∑ j : Fin d, piLpSingleCLM j (T j φ)).ofLp i = _
      rw [piLp_sum_ofLp]; simp [piLpSingleCLM, Finset.sum_ite_eq]
    rw [htan]; filter_upwards [Lp.coeFn_sub (ξ i) (T i φ), coeFn_lp2MulCLM _ _ _ φ] with x hxs hxm
    rw [hxs, Pi.sub_apply, hxm, mul_comm]
  filter_upwards [ae_all_iff.mpr hcomp] with x hx; exact PiLp.ext fun i ↦ hx i

theorem norm_traceVecEval_tangentialCompL_ae_le (ξ : TraceSpace Ω Γ) :
    ∀ᵐ x ∂((σ∂ ↑Ω).restrict Γ),
      ‖traceVecEval (tangentialCompL Γ ν hν hν_meas ξ) x‖ ≤ ‖traceVecEval ξ x‖ := by
  filter_upwards [traceVecEval_tangentialCompL_ae Γ hν hν_meas ξ, normalCompL_ae_eq Γ hν hν_meas ξ,
    norm_outwardNormal_ae_one Γ hν] with x hτ hνx hunit
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [hτ, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hunit, mul_one, sq_abs,
    real_inner_smul_right, hνx]
  nlinarith [sq_nonneg (normalCompL Γ ν hν hν_meas ξ x)]

theorem norm_tangentialCompL_apply_le (ξ : TraceSpace Ω Γ) :
    ‖tangentialCompL Γ ν hν hν_meas ξ‖ ≤ ‖ξ‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← integral_norm_traceVecEval_sq, ← integral_norm_traceVecEval_sq]
  exact integral_mono_ae (memLp_traceVecEval _).norm.integrable_sq
    (memLp_traceVecEval _).norm.integrable_sq
    ((norm_traceVecEval_tangentialCompL_ae_le Γ hν hν_meas ξ).mono fun _ h ↦
      pow_le_pow_left₀ (norm_nonneg _) h 2)

end NormalTangentialAPI
end TracesAndCompactness

/-! ### 3. Symmetric Tensors, Elasticity, Loads, Constraint `K`, and Contact Problems -/

section ElasticityAndProblems

/-- Space `\mathbb{S}^d` of second-order symmetric tensors with Frobenius inner product. -/
@[expose] def symmTensorSubmodule (d : ℕ) :
    Submodule ℝ (PiLp 2 (fun _ : Fin d ↦ EuclideanSpace ℝ (Fin d))) where
  carrier := {M | ∀ i j : Fin d, M i j = M j i}
  add_mem' {_ _} hM hN i j := by simp [hM i j, hN i j]
  zero_mem' _ _ := rfl
  smul_mem' c {_} hM i j := by simp [hM i j]

/-- Type of `d × d` real symmetric tensors `\mathbb{S}^d`. -/
abbrev SymmTensor (d : ℕ) := symmTensorSubmodule d

@[simp, grind =] theorem mem_symmTensorSubmodule_iff {M : PiLp 2 (fun _ : Fin d ↦ Euc)} :
    M ∈ symmTensorSubmodule d ↔ ∀ i j : Fin d, M i j = M j i := Iff.rfl

private lemma isClosed_symmTensorSubmodule (d : ℕ) :
    IsClosed (symmTensorSubmodule d : Set (PiLp 2 (fun _ : Fin d ↦ EuclideanSpace ℝ (Fin d)))) := by
  have heval : ∀ k l : Fin d,
      Continuous (fun M : PiLp 2 fun _ : Fin d ↦ EuclideanSpace ℝ (Fin d) ↦ M k l) :=
    fun k l ↦ (PiLp.continuous_apply 2 _ l).comp (PiLp.continuous_apply 2 _ k)
  rw [show (symmTensorSubmodule d :
      Set (PiLp 2 (fun _ : Fin d ↦ EuclideanSpace ℝ (Fin d)))) =
      ⋂ i : Fin d, ⋂ j : Fin d, {M | M i j - M j i = 0} by ext M; simp [sub_eq_zero]]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_singleton.preimage ((heval i j).sub (heval j i))

/-- Pointwise evaluation `ε(u)(x) ∈ \mathbb{S}^d` of the weak symmetric strain. -/
@[expose] def strainEval {Ω : Opens Euc} (u : SobolevH1Vec Ω) (x : Euc) : SymmTensor d :=
  ⟨WithLp.toLp 2 (fun i ↦ WithLp.toLp 2 (fun j ↦ sobolevSymmStrainL u i j x)),
    fun i j ↦ congrArg (fun f : Lp ℝ 2 _ ↦ f x) (sobolevSymmStrainL_symm u i j)⟩

theorem strainEval_def {Ω : Opens Euc} (u : SobolevH1Vec Ω) (x : Euc) :
    strainEval u x = ⟨WithLp.toLp 2 (fun i ↦ WithLp.toLp 2 (fun j ↦ sobolevSymmStrainL u i j x)),
      fun i j ↦ congrArg (fun f : Lp ℝ 2 _ ↦ f x) (sobolevSymmStrainL_symm u i j)⟩ := rfl

@[simp, grind =] theorem strainEval_apply {Ω : Opens Euc} (u : SobolevH1Vec Ω) (x : Euc)
    (i j : Fin d) : (strainEval u x : PiLp 2 (fun _ : Fin d ↦ Euc)) i j =
      sobolevSymmStrainL u i j x := rfl

/-- Pointwise `L²(Ω)^d` value evaluation `u(x) ∈ ℝ^d` for `u ∈ H¹(Ω; ℝ^d)`. -/
@[expose] def valueVecEval {Ω : Opens Euc} (u : SobolevH1Vec Ω) (x : Euc) : Euc :=
  WithLp.toLp 2 (fun i ↦ sobolevH1VecValueL u i x)

theorem valueVecEval_def {Ω : Opens Euc} (u : SobolevH1Vec Ω) (x : Euc) :
    valueVecEval u x = WithLp.toLp 2 (fun i ↦ sobolevH1VecValueL u i x) := rfl

@[simp, grind =] theorem valueVecEval_apply {Ω : Opens Euc} (u : SobolevH1Vec Ω) (x : Euc)
    (i : Fin d) : valueVecEval u x i = sobolevH1VecValueL u i x := rfl

theorem memLp_strainEval {Ω : Opens Euc} (u : SobolevH1Vec Ω) :
    MemLp (strainEval u) 2 (volume.restrict ↑Ω) := by
  have hrow : ∀ i : Fin d, MemLp (fun x ↦ WithLp.toLp 2 (fun j ↦ sobolevSymmStrainL u i j x)) 2
      (volume.restrict ↑Ω) := fun i ↦ memLp_piLp_of_lp (fun j ↦ sobolevSymmStrainL u i j)
  have hcoe : MemLp (fun x ↦ (strainEval u x : PiLp 2 (fun _ : Fin d ↦ Euc))) 2
      (volume.restrict ↑Ω) := (memLp_piLp_of_lp (fun i ↦ (hrow i).toLp _)).ae_eq <| by
    filter_upwards [ae_all_iff.mpr fun i ↦ (hrow i).coeFn_toLp] with x hx; exact PiLp.ext hx
  exact hcoe.mono (aestronglyMeasurable_iff_aemeasurable.mpr
    ((MeasurableEmbedding.subtype_coe
      (isClosed_symmTensorSubmodule d).measurableSet).aemeasurable_comp_iff.mp
      hcoe.aestronglyMeasurable.aemeasurable)) (Eventually.of_forall fun _ ↦ le_rfl)

theorem memLp_valueVecEval {Ω : Opens Euc} (u : SobolevH1Vec Ω) :
    MemLp (valueVecEval u) 2 (volume.restrict ↑Ω) :=
  memLp_piLp_of_lp (fun i ↦ sobolevH1VecValueL u i)

theorem strainEval_sub_ae {Ω : Opens Euc} (u v : SobolevH1Vec Ω) :
    strainEval (u - v) =ᵐ[volume.restrict ↑Ω] fun x ↦ strainEval u x - strainEval v x := by
  have hc : ∀ i j : Fin d, ((sobolevSymmStrainL (u - v) i j : Lp ℝ 2 _) : Euc → ℝ) =ᵐ[
      volume.restrict ↑Ω] fun x ↦ sobolevSymmStrainL u i j x - sobolevSymmStrainL v i j x :=
    fun i j ↦ by rw [map_sub]; exact (Lp.coeFn_sub _ _).mono fun x hx ↦ hx
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hc i)] with x hx
  exact Subtype.ext <| PiLp.ext fun i ↦ PiLp.ext fun j ↦ hx i j

theorem valueVecEval_sub_ae {Ω : Opens Euc} (u v : SobolevH1Vec Ω) :
    valueVecEval (u - v) =ᵐ[volume.restrict ↑Ω] fun x ↦ valueVecEval u x - valueVecEval v x := by
  have hc : ∀ i : Fin d, ((sobolevH1VecValueL (u - v) i : Lp ℝ 2 _) : Euc → ℝ) =ᵐ[
      volume.restrict ↑Ω] fun x ↦ sobolevH1VecValueL u i x - sobolevH1VecValueL v i x :=
    fun i ↦ by rw [map_sub]; exact (Lp.coeFn_sub _ _).mono fun x hx ↦ hx
  filter_upwards [ae_all_iff.mpr hc] with x hx; exact PiLp.ext hx

theorem integral_inner_strainEval_eq {Ω : Opens Euc} (u v : SobolevH1Vec Ω) :
    ∫ x in ↑Ω, ⟪strainEval u x, strainEval v x⟫_ℝ =
      ⟪sobolevSymmStrainL u, sobolevSymmStrainL v⟫_ℝ := by
  simp_rw [fun x ↦ show ⟪strainEval u x, strainEval v x⟫_ℝ =
      ∑ i : Fin d, ∑ j : Fin d, ⟪sobolevSymmStrainL u i j x, sobolevSymmStrainL v i j x⟫_ℝ by
    simp only [Submodule.coe_inner, PiLp.inner_apply, strainEval_apply], PiLp.inner_apply,
    L2.inner_def]
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun _ _ ↦
    L2.integrable_inner _ _]
  exact Finset.sum_congr rfl fun i _ ↦
    integral_finsetSum Finset.univ fun _ _ ↦ L2.integrable_inner _ _

/-- Admissible elasticity operator: Lipschitz, strongly monotone, measurable, `ℱ(·, 0) ∈ L²`. -/
def IsAdmissibleElasticityOp (Ω : Opens Euc) (Lℱ mℱ : ℝ) (ℱ : Euc → SymmTensor d → SymmTensor d) :
    Prop :=
  0 < Lℱ ∧ 0 < mℱ ∧
    (∀ᵐ x ∂(volume.restrict ↑Ω), ∀ ε₁ ε₂, ‖ℱ x ε₁ - ℱ x ε₂‖ ≤ Lℱ * ‖ε₁ - ε₂‖) ∧
    (∀ᵐ x ∂(volume.restrict ↑Ω), ∀ ε₁ ε₂, mℱ * ‖ε₁ - ε₂‖ ^ 2 ≤ ⟪ℱ x ε₁ - ℱ x ε₂, ε₁ - ε₂⟫_ℝ) ∧
    (∀ ε : SymmTensor d, AEStronglyMeasurable (fun x ↦ ℱ x ε) (volume.restrict ↑Ω)) ∧
    MemLp (fun x ↦ ℱ x 0) 2 (volume.restrict ↑Ω)

theorem isAdmissibleElasticityOp_iff {Ω : Opens Euc} {Lℱ mℱ : ℝ}
    {ℱ : Euc → SymmTensor d → SymmTensor d} :
    IsAdmissibleElasticityOp Ω Lℱ mℱ ℱ ↔
      0 < Lℱ ∧ 0 < mℱ ∧
        (∀ᵐ x ∂(volume.restrict ↑Ω), ∀ ε₁ ε₂, ‖ℱ x ε₁ - ℱ x ε₂‖ ≤ Lℱ * ‖ε₁ - ε₂‖) ∧
        (∀ᵐ x ∂(volume.restrict ↑Ω),
          ∀ ε₁ ε₂, mℱ * ‖ε₁ - ε₂‖ ^ 2 ≤ ⟪ℱ x ε₁ - ℱ x ε₂, ε₁ - ε₂⟫_ℝ) ∧
        (∀ ε : SymmTensor d, AEStronglyMeasurable (fun x ↦ ℱ x ε) (volume.restrict ↑Ω)) ∧
        MemLp (fun x ↦ ℱ x 0) 2 (volume.restrict ↑Ω) := Iff.rfl

theorem memLp_elasticOp_strainEval {Ω : Opens Euc} {Lℱ mℱ : ℝ}
    {ℱ : Euc → SymmTensor d → SymmTensor d} (hℱ : IsAdmissibleElasticityOp Ω Lℱ mℱ ℱ)
    (u : SobolevH1Vec Ω) : MemLp (fun x ↦ ℱ x (strainEval u x)) 2 (volume.restrict ↑Ω) := by
  rcases hℱ with ⟨hL, _, hLip, _, hMeas, h0⟩
  have hcont : ∀ᵐ x ∂(volume.restrict ↑Ω), Continuous (ℱ x) := hLip.mono fun x hx ↦
    (LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal Lℱ hL.le]; exact hx a b).continuous
  refine (((memLp_strainEval u).norm.const_mul Lℱ).add h0.norm).mono'
    (aestronglyMeasurable_caratheodory hMeas hcont (memLp_strainEval u).aestronglyMeasurable) ?_
  filter_upwards [hLip] with x hx
  calc ‖ℱ x (strainEval u x)‖ ≤ ‖ℱ x (strainEval u x) - ℱ x 0‖ + ‖ℱ x 0‖ := norm_le_norm_sub_add _ _
    _ ≤ Lℱ * ‖strainEval u x‖ + ‖ℱ x 0‖ := by simpa only [sub_zero] using add_le_add_left (hx _ 0) _

theorem integrable_elasticPairing {Ω : Opens Euc} {Lℱ mℱ : ℝ}
    {ℱ : Euc → SymmTensor d → SymmTensor d} (hℱ : IsAdmissibleElasticityOp Ω Lℱ mℱ ℱ)
    (u v : SobolevH1Vec Ω) :
    Integrable (fun x ↦ ⟪ℱ x (strainEval u x), strainEval v x⟫_ℝ) (volume.restrict ↑Ω) :=
  (integrable_inner_of_memLp (memLp_elasticOp_strainEval hℱ u) (memLp_strainEval v)).1

/-- Admissible contact loads: `F_b ∈ L²(Γ₃)`, `f₀ ∈ L²(Ω)^d`, `f₂ ∈ L²(Γ₂)^d`. -/
def IsAdmissibleContactLoads (Ω : Opens Euc) (Γ₂ Γ₃ : Set Euc) (F_b : Euc → ℝ)
    (f₀ f₂ : Euc → Euc) : Prop :=
  MemLp F_b 2 ((σ∂ ↑Ω).restrict Γ₃) ∧ MemLp f₀ 2 (volume.restrict ↑Ω) ∧
    MemLp f₂ 2 ((σ∂ ↑Ω).restrict Γ₂)

@[simp, grind =] theorem isAdmissibleContactLoads_iff {Ω : Opens Euc} {Γ₂ Γ₃ : Set Euc}
    {F_b : Euc → ℝ} {f₀ f₂ : Euc → Euc} :
    IsAdmissibleContactLoads Ω Γ₂ Γ₃ F_b f₀ f₂ ↔ MemLp F_b 2 ((σ∂ ↑Ω).restrict Γ₃) ∧
      MemLp f₀ 2 (volume.restrict ↑Ω) ∧ MemLp f₂ 2 ((σ∂ ↑Ω).restrict Γ₂) := Iff.rfl

/-- Nonnegativity of the friction bound `F_b ≥ 0` a.e. on `Γ₃`. -/
def IsNonnegFrictionBound (Ω : Opens Euc) (Γ₃ : Set Euc) (F_b : Euc → ℝ) : Prop :=
  0 ≤ᵐ[(σ∂ ↑Ω).restrict Γ₃] F_b

@[simp, grind =] theorem isNonnegFrictionBound_iff {Ω : Opens Euc} {Γ₃ : Set Euc} {F_b : Euc → ℝ} :
    IsNonnegFrictionBound Ω Γ₃ F_b ↔ 0 ≤ᵐ[(σ∂ ↑Ω).restrict Γ₃] F_b := Iff.rfl

/-- Smallness condition on the friction bound: `d₀² ‖F_b‖_{L²(Γ₃)} < m_ℱ`. -/
def IsSmallFrictionBound (Ω : Opens Euc) (Γ₃ : Set Euc) (F_b : Euc → ℝ) (d₀ mℱ : ℝ) : Prop :=
  d₀ ^ 2 * (eLpNorm F_b 2 ((σ∂ ↑Ω).restrict Γ₃)).toReal < mℱ

@[simp, grind =] theorem isSmallFrictionBound_iff {Ω : Opens Euc} {Γ₃ : Set Euc} {F_b : Euc → ℝ}
    {d₀ mℱ : ℝ} : IsSmallFrictionBound Ω Γ₃ F_b d₀ mℱ ↔
      d₀ ^ 2 * (eLpNorm F_b 2 ((σ∂ ↑Ω).restrict Γ₃)).toReal < mℱ := Iff.rfl

theorem integrable_friction_tangential (hd : 0 < d) {Ω : Opens Euc}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)} {Γ₁ Γ₃ : Set Euc} {ν : Euc → Euc}
    (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν) {F_b : Euc → ℝ}
    (hFb : MemLp F_b 2 ((σ∂ ↑Ω).restrict Γ₃)) (v : ContactSpace hd hΩ Γ₁) :
    Integrable (fun x ↦
      F_b x * ‖traceVecEval (tangentialCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ v)) x‖)
      ((σ∂ ↑Ω).restrict Γ₃) :=
  (integrable_inner_of_memLp hFb (memLp_traceVecEval _).norm).1.congr <|
    Eventually.of_forall fun _ ↦ by dsimp only; rw [Real.inner_apply]

theorem integrable_bodyForce_pairing {Ω : Opens Euc} {f₀ : Euc → Euc}
    (hf₀ : MemLp f₀ 2 (volume.restrict ↑Ω)) (v : SobolevH1Vec Ω) :
    Integrable (fun x ↦ ⟪f₀ x, valueVecEval v x⟫_ℝ) (volume.restrict ↑Ω) :=
  (integrable_inner_of_memLp hf₀ (memLp_valueVecEval v)).1

theorem integrable_traction_pairing (hd : 0 < d) {Ω : Opens Euc}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)} {Γ₁ Γ₂ : Set Euc} {f₂ : Euc → Euc}
    (hf₂ : MemLp f₂ 2 ((σ∂ ↑Ω).restrict Γ₂)) (v : ContactSpace hd hΩ Γ₁) :
    Integrable (fun x ↦ ⟪f₂ x, traceVecEval (contactTraceL hd hΩ Γ₁ Γ₂ v) x⟫_ℝ)
      ((σ∂ ↑Ω).restrict Γ₂) := (integrable_inner_of_memLp hf₂ (memLp_traceVecEval _)).1

/-- Signorini unilateral contact set `K = {v ∈ V : v_ν ≤ 0 a.e. on Γ₃}`. -/
@[expose] def contactK (hd : 0 < d) {Ω : Opens Euc} (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc))
    (Γ₁ Γ₃ : Set Euc) (ν : Euc → Euc) (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν)
    (hν_meas : Measurable ν) : Set (ContactSpace hd hΩ Γ₁) :=
  {v | normalCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ v) ≤ᵐ[(σ∂ ↑Ω).restrict Γ₃] 0}

theorem contactK_def (hd : 0 < d) {Ω : Opens Euc} (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc))
    (Γ₁ Γ₃ : Set Euc) (ν : Euc → Euc) (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν)
    (hν_meas : Measurable ν) : contactK hd hΩ Γ₁ Γ₃ ν hν hν_meas =
      {v | normalCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ v) ≤ᵐ[(σ∂ ↑Ω).restrict Γ₃] 0} :=
  rfl

@[simp, grind =] theorem mem_contactK_iff {hd : 0 < d} {Ω : Opens Euc}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)} {Γ₁ Γ₃ : Set Euc} {ν : Euc → Euc}
    {hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν} {hν_meas : Measurable ν}
    {v : ContactSpace hd hΩ Γ₁} :
    v ∈ contactK hd hΩ Γ₁ Γ₃ ν hν hν_meas ↔
      normalCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ v) ≤ᵐ[(σ∂ ↑Ω).restrict Γ₃] 0 := Iff.rfl

section ContactKProps
variable (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
  (Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin d)))
  (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (hν : IsBoundaryOutwardNormal (Ω : Set (EuclideanSpace ℝ (Fin d))) ν) (hν_meas : Measurable ν)

theorem zero_mem_contactK : (0 : ContactSpace hd hΩ Γ₁) ∈ contactK hd hΩ Γ₁ Γ₃ ν hν hν_meas := by
  rw [mem_contactK_iff, map_zero, map_zero]; exact (Lp.coeFn_zero ℝ 2 _).le

theorem nonempty_contactK : (contactK hd hΩ Γ₁ Γ₃ ν hν hν_meas).Nonempty :=
  ⟨0, zero_mem_contactK hd hΩ Γ₁ Γ₃ ν hν hν_meas⟩

private lemma contactK_eq_preimage : contactK hd hΩ Γ₁ Γ₃ ν hν hν_meas =
    ((normalCompL Γ₃ ν hν hν_meas).comp (contactTraceL hd hΩ Γ₁ Γ₃)) ⁻¹' Iic 0 := by
  ext v; rw [mem_contactK_iff, mem_preimage, mem_Iic, ContinuousLinearMap.comp_apply, ← Lp.coeFn_le]
  exact ⟨fun h ↦ h.trans (Lp.coeFn_zero ℝ 2 _).symm.le, fun h ↦ h.trans (Lp.coeFn_zero ℝ 2 _).le⟩

/-- `contactK` is closed in `ContactSpace`. -/
theorem isClosed_contactK : IsClosed (contactK hd hΩ Γ₁ Γ₃ ν hν hν_meas) := by
  rw [contactK_eq_preimage]
  exact isClosed_Iic.preimage
    ((normalCompL Γ₃ ν hν hν_meas).comp (contactTraceL hd hΩ Γ₁ Γ₃)).continuous

/-- `contactK` is convex in `ContactSpace`. -/
theorem convex_contactK : Convex ℝ (contactK hd hΩ Γ₁ Γ₃ ν hν hν_meas) := by
  have hc : Convex ℝ (Iic (0 : Lp ℝ 2 ((σ∂ ↑Ω).restrict Γ₃))) := by
    intro f hf g hg a b ha hb _; rw [mem_Iic, ← Lp.coeFn_le] at hf hg ⊢
    filter_upwards [hf, hg, Lp.coeFn_add (a • f) (b • g), Lp.coeFn_smul a f, Lp.coeFn_smul b g,
      Lp.coeFn_zero ℝ 2 _] with x hfx hgx hadd hsa hsb hz
    rw [hz, Pi.zero_apply] at hfx hgx ⊢
    rw [hadd, Pi.add_apply, hsa, hsb, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hfx) (mul_nonpos_of_nonneg_of_nonpos hb hgx)
  rw [contactK_eq_preimage]
  exact hc.linear_preimage
    ((normalCompL Γ₃ ν hν hν_meas).comp (contactTraceL hd hΩ Γ₁ Γ₃)).toLinearMap

theorem isAdmissibleConstraint_contactK :
    IsAdmissibleConstraint (contactK hd hΩ Γ₁ Γ₃ ν hν hν_meas) :=
  isAdmissibleConstraint_iff.mpr ⟨nonempty_contactK hd hΩ Γ₁ Γ₃ ν hν hν_meas,
    isClosed_contactK hd hΩ Γ₁ Γ₃ ν hν hν_meas, convex_contactK hd hΩ Γ₁ Γ₃ ν hν hν_meas⟩

end ContactKProps

/-- Unilateral frictional contact problem `\mathcal{P}^c`. -/
def IsSolPc (hd : 0 < d) {Ω : Opens Euc} (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc))
    (Γ₁ Γ₂ Γ₃ : Set Euc) (ν : Euc → Euc) (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν)
    (hν_meas : Measurable ν) (ℱ : Euc → SymmTensor d → SymmTensor d) (F_b : Euc → ℝ)
    (f₀ f₂ : Euc → Euc) (u : ContactSpace hd hΩ Γ₁) : Prop :=
  u ∈ contactK hd hΩ Γ₁ Γ₃ ν hν hν_meas ∧ ∀ v ∈ contactK hd hΩ Γ₁ Γ₃ ν hν hν_meas,
    (∫ x in ↑Ω, ⟪f₀ x, valueVecEval ((v - u : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) x⟫_ℝ) +
      (∫ x in Γ₂, ⟪f₂ x, traceVecEval (contactTraceL hd hΩ Γ₁ Γ₂ (v - u)) x⟫_ℝ ∂σ∂ ↑Ω) ≤
    (∫ x in ↑Ω, ⟪ℱ x (strainEval (u : SobolevH1Vec Ω) x),
        strainEval (v : SobolevH1Vec Ω) x - strainEval (u : SobolevH1Vec Ω) x⟫_ℝ) +
      ∫ x in Γ₃, F_b x *
        (‖traceVecEval (tangentialCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ v)) x‖ -
         ‖traceVecEval (tangentialCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ u)) x‖) ∂σ∂ ↑Ω

@[simp, grind =] theorem isSolPc_iff {hd : 0 < d} {Ω : Opens Euc}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)} {Γ₁ Γ₂ Γ₃ : Set Euc} {ν : Euc → Euc}
    {hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν} {hν_meas : Measurable ν}
    {ℱ : Euc → SymmTensor d → SymmTensor d} {F_b : Euc → ℝ} {f₀ f₂ : Euc → Euc}
    {u : ContactSpace hd hΩ Γ₁} :
    IsSolPc hd hΩ Γ₁ Γ₂ Γ₃ ν hν hν_meas ℱ F_b f₀ f₂ u ↔
      u ∈ contactK hd hΩ Γ₁ Γ₃ ν hν hν_meas ∧ ∀ v ∈ contactK hd hΩ Γ₁ Γ₃ ν hν hν_meas,
        (∫ x in ↑Ω, ⟪f₀ x, valueVecEval ((v - u : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) x⟫_ℝ) +
          (∫ x in Γ₂, ⟪f₂ x, traceVecEval (contactTraceL hd hΩ Γ₁ Γ₂ (v - u)) x⟫_ℝ ∂σ∂ ↑Ω) ≤
        (∫ x in ↑Ω, ⟪ℱ x (strainEval (u : SobolevH1Vec Ω) x),
            strainEval (v : SobolevH1Vec Ω) x - strainEval (u : SobolevH1Vec Ω) x⟫_ℝ) +
          ∫ x in Γ₃, F_b x *
            (‖traceVecEval (tangentialCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ v)) x‖ -
             ‖traceVecEval (tangentialCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ u)) x‖)
            ∂σ∂ ↑Ω := Iff.rfl

/-- Penalty contact problem `\mathcal{P}^c_n`. -/
def IsSolPcn (hd : 0 < d) {Ω : Opens Euc} (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc))
    (Γ₁ Γ₂ Γ₃ : Set Euc) (ν : Euc → Euc) (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν)
    (hν_meas : Measurable ν) (ℱ : Euc → SymmTensor d → SymmTensor d) (F_b : Euc → ℝ)
    (f₀ f₂ : Euc → Euc) (jν : Euc → ℝ → ℝ) (lam : ℝ) (u : ContactSpace hd hΩ Γ₁) : Prop :=
  ∀ v : ContactSpace hd hΩ Γ₁,
    (∫ x in ↑Ω, ⟪f₀ x, valueVecEval ((v - u : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) x⟫_ℝ) +
      (∫ x in Γ₂, ⟪f₂ x, traceVecEval (contactTraceL hd hΩ Γ₁ Γ₂ (v - u)) x⟫_ℝ ∂σ∂ ↑Ω) ≤
    (∫ x in ↑Ω, ⟪ℱ x (strainEval (u : SobolevH1Vec Ω) x),
        strainEval (v : SobolevH1Vec Ω) x - strainEval (u : SobolevH1Vec Ω) x⟫_ℝ) +
      (∫ x in Γ₃, F_b x *
        (‖traceVecEval (tangentialCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ v)) x‖ -
         ‖traceVecEval (tangentialCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ u)) x‖)
        ∂σ∂ ↑Ω) +
      lam⁻¹ * ∫ x in Γ₃, TauCeti.clarkeDirDeriv (jν x)
        (normalCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ u) x)
        (normalCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ v) x -
          normalCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ u) x) ∂σ∂ ↑Ω

@[simp, grind =] theorem isSolPcn_iff {hd : 0 < d} {Ω : Opens Euc}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)} {Γ₁ Γ₂ Γ₃ : Set Euc} {ν : Euc → Euc}
    {hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν} {hν_meas : Measurable ν}
    {ℱ : Euc → SymmTensor d → SymmTensor d} {F_b : Euc → ℝ} {f₀ f₂ : Euc → Euc}
    {jν : Euc → ℝ → ℝ} {lam : ℝ} {u : ContactSpace hd hΩ Γ₁} :
    IsSolPcn hd hΩ Γ₁ Γ₂ Γ₃ ν hν hν_meas ℱ F_b f₀ f₂ jν lam u ↔
      ∀ v : ContactSpace hd hΩ Γ₁,
        (∫ x in ↑Ω, ⟪f₀ x, valueVecEval ((v - u : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) x⟫_ℝ) +
          (∫ x in Γ₂, ⟪f₂ x, traceVecEval (contactTraceL hd hΩ Γ₁ Γ₂ (v - u)) x⟫_ℝ ∂σ∂ ↑Ω) ≤
        (∫ x in ↑Ω, ⟪ℱ x (strainEval (u : SobolevH1Vec Ω) x),
            strainEval (v : SobolevH1Vec Ω) x - strainEval (u : SobolevH1Vec Ω) x⟫_ℝ) +
          (∫ x in Γ₃, F_b x *
            (‖traceVecEval (tangentialCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ v)) x‖ -
             ‖traceVecEval (tangentialCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ u)) x‖)
            ∂σ∂ ↑Ω) +
          lam⁻¹ * ∫ x in Γ₃, TauCeti.clarkeDirDeriv (jν x)
            (normalCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ u) x)
            (normalCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ v) x -
              normalCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ u) x) ∂σ∂ ↑Ω := Iff.rfl

end ElasticityAndProblems

/-! ### 4. Nonsmooth Potential, `j_int`, and Integral Clarke Identity -/

section NormalPotentialAndClarke

/-- Admissible normal contact potential `j_ν : Γ₃ × ℝ → ℝ`. -/
def IsAdmissibleNormalPotential (Ω : Opens Euc) (Γ₃ : Set Euc) (c₀ν c₁ν dν : ℝ)
    (jν : Euc → ℝ → ℝ) : Prop :=
  0 ≤ c₀ν ∧ 0 ≤ c₁ν ∧ 0 ≤ dν ∧
    (∀ r : ℝ, AEStronglyMeasurable (fun x ↦ jν x r) ((σ∂ ↑Ω).restrict Γ₃)) ∧
    (∃ e₁ : Euc → ℝ, MemLp e₁ 2 ((σ∂ ↑Ω).restrict Γ₃) ∧
      Integrable (fun x ↦ jν x (e₁ x)) ((σ∂ ↑Ω).restrict Γ₃)) ∧
    (∀ᵐ x ∂((σ∂ ↑Ω).restrict Γ₃), LocallyLipschitz (jν x)) ∧
    (∀ᵐ x ∂((σ∂ ↑Ω).restrict Γ₃),
      ∀ r : ℝ, ∀ ζ ∈ TauCeti.clarkeSubdiff (jν x) r, ‖ζ‖ ≤ c₀ν + c₁ν * |r|) ∧
    (∀ᵐ x ∂((σ∂ ↑Ω).restrict Γ₃), ∀ r : ℝ, TauCeti.clarkeDirDeriv (jν x) r (-r) ≤ dν * (1 + |r|)) ∧
    ∀ᵐ x ∂((σ∂ ↑Ω).restrict Γ₃), IsClarkeRegular (jν x)

@[simp, grind =] theorem isAdmissibleNormalPotential_iff {Ω : Opens Euc} {Γ₃ : Set Euc}
    {c₀ν c₁ν dν : ℝ} {jν : Euc → ℝ → ℝ} :
    IsAdmissibleNormalPotential Ω Γ₃ c₀ν c₁ν dν jν ↔
      0 ≤ c₀ν ∧ 0 ≤ c₁ν ∧ 0 ≤ dν ∧
        (∀ r : ℝ, AEStronglyMeasurable (fun x ↦ jν x r) ((σ∂ ↑Ω).restrict Γ₃)) ∧
        (∃ e₁ : Euc → ℝ, MemLp e₁ 2 ((σ∂ ↑Ω).restrict Γ₃) ∧
          Integrable (fun x ↦ jν x (e₁ x)) ((σ∂ ↑Ω).restrict Γ₃)) ∧
        (∀ᵐ x ∂((σ∂ ↑Ω).restrict Γ₃), LocallyLipschitz (jν x)) ∧
        (∀ᵐ x ∂((σ∂ ↑Ω).restrict Γ₃),
          ∀ r : ℝ, ∀ ζ ∈ TauCeti.clarkeSubdiff (jν x) r, ‖ζ‖ ≤ c₀ν + c₁ν * |r|) ∧
        (∀ᵐ x ∂((σ∂ ↑Ω).restrict Γ₃),
          ∀ r : ℝ, TauCeti.clarkeDirDeriv (jν x) r (-r) ≤ dν * (1 + |r|)) ∧
        ∀ᵐ x ∂((σ∂ ↑Ω).restrict Γ₃), IsClarkeRegular (jν x) := Iff.rfl

/-- Nonpositive cone directional derivative bound for `j_ν` a.e. on `Γ₃`. -/
def IsNormalPotentialNegCone (Ω : Opens Euc) (Γ₃ : Set Euc) (jν : Euc → ℝ → ℝ) : Prop :=
  ∀ᵐ x ∂((σ∂ ↑Ω).restrict Γ₃), ∀ r s : ℝ, s ≤ 0 → TauCeti.clarkeDirDeriv (jν x) r (s - r) ≤ 0

@[simp, grind =] theorem isNormalPotentialNegCone_iff {Ω : Opens Euc} {Γ₃ : Set Euc}
    {jν : Euc → ℝ → ℝ} : IsNormalPotentialNegCone Ω Γ₃ jν ↔
      ∀ᵐ x ∂((σ∂ ↑Ω).restrict Γ₃),
        ∀ r s : ℝ, s ≤ 0 → TauCeti.clarkeDirDeriv (jν x) r (s - r) ≤ 0 := Iff.rfl

/-- Sign-detection for `j_ν`: for a.e. `x ∈ Γ₃`, `j_ν⁰(x, r; s - r) ≥ 0` for `s ≤ 0` forces
`r ≤ 0`. -/
def IsNormalPotentialPosNeg (Ω : Opens Euc) (Γ₃ : Set Euc) (jν : Euc → ℝ → ℝ) : Prop :=
  ∀ᵐ x ∂((σ∂ ↑Ω).restrict Γ₃),
    ∀ r : ℝ, (∀ s : ℝ, s ≤ 0 → 0 ≤ TauCeti.clarkeDirDeriv (jν x) r (s - r)) → r ≤ 0

@[simp, grind =] theorem isNormalPotentialPosNeg_iff {Ω : Opens Euc} {Γ₃ : Set Euc}
    {jν : Euc → ℝ → ℝ} : IsNormalPotentialPosNeg Ω Γ₃ jν ↔
      ∀ᵐ x ∂((σ∂ ↑Ω).restrict Γ₃),
        ∀ r : ℝ, (∀ s : ℝ, s ≤ 0 → 0 ≤ TauCeti.clarkeDirDeriv (jν x) r (s - r)) → r ≤ 0 :=
  Iff.rfl

/-- Constant normal trace surjectivity condition on `Γ₃`. -/
def HasConstantNormalTrace (hd : 0 < d) {Ω : Opens Euc}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)) (Γ₁ Γ₃ : Set Euc) (ν : Euc → Euc)
    (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν) : Prop :=
  ∀ s : ℝ, ∃ v : ContactSpace hd hΩ Γ₁,
    (normalCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ v) : Euc → ℝ) =ᵐ[(σ∂ ↑Ω).restrict Γ₃]
      fun _ ↦ s

@[simp, grind =] theorem hasConstantNormalTrace_iff {hd : 0 < d} {Ω : Opens Euc}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)} {Γ₁ Γ₃ : Set Euc} {ν : Euc → Euc}
    {hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν} {hν_meas : Measurable ν} :
    HasConstantNormalTrace hd hΩ Γ₁ Γ₃ ν hν hν_meas ↔ ∀ s : ℝ, ∃ v : ContactSpace hd hΩ Γ₁,
      (normalCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ v) : Euc → ℝ) =ᵐ[
        (σ∂ ↑Ω).restrict Γ₃] fun _ ↦ s := Iff.rfl

theorem isNormalPotentialNonnegDissip_of_isNormalPotentialNegCone {Ω : Opens Euc} {Γ₃ : Set Euc}
    {jν : Euc → ℝ → ℝ} (h : IsNormalPotentialNegCone Ω Γ₃ jν) :
    ∀ᵐ x ∂((σ∂ ↑Ω).restrict Γ₃), ∀ r : ℝ, TauCeti.clarkeDirDeriv (jν x) r (-r) ≤ 0 * (1 + |r|) :=
  h.mono fun _ hx r ↦ by simpa only [zero_sub, zero_mul] using hx r 0 le_rfl

/-- Integral penalty potential `j(ξ) = ∫_{Γ₃} j_ν(x, ξ_ν(x)) da`. -/
@[expose] def j_int (Ω : Opens Euc) (Γ₃ : Set Euc) (ν : Euc → Euc)
    (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν) (jν : Euc → ℝ → ℝ)
    (ξ : TraceSpace Ω Γ₃) : ℝ := ∫ x in Γ₃, jν x (normalCompL Γ₃ ν hν hν_meas ξ x) ∂σ∂ ↑Ω

theorem j_int_def (Ω : Opens Euc) (Γ₃ : Set Euc) (ν : Euc → Euc)
    (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν) (jν : Euc → ℝ → ℝ)
    (ξ : TraceSpace Ω Γ₃) : j_int Ω Γ₃ ν hν hν_meas jν ξ =
      ∫ x in Γ₃, jν x (normalCompL Γ₃ ν hν hν_meas ξ x) ∂σ∂ ↑Ω := rfl

@[simp, grind =] theorem j_int_apply {Ω : Opens Euc} {Γ₃ : Set Euc} {ν : Euc → Euc}
    {hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν} {hν_meas : Measurable ν} {jν : Euc → ℝ → ℝ}
    (ξ : TraceSpace Ω Γ₃) :
    j_int Ω Γ₃ ν hν hν_meas jν ξ = ∫ x in Γ₃, jν x (normalCompL Γ₃ ν hν hν_meas ξ x) ∂σ∂ ↑Ω := rfl

private lemma abs_sub_le_of_clarkeSubdiff_bound {g : ℝ → ℝ} (hg : LocallyLipschitz g) {c₀ c₁ : ℝ}
    (hc₁ : 0 ≤ c₁) (hbd : ∀ r : ℝ, ∀ ζ ∈ TauCeti.clarkeSubdiff g r, ‖ζ‖ ≤ c₀ + c₁ * |r|)
    (x y : ℝ) : |g y - g x| ≤ (c₀ + c₁ * (|x| + |y|)) * |y - x| := by
  rcases eq_or_ne x y with rfl | hxy; · simp
  obtain ⟨τ, hτ, ζ, hζ, heq⟩ := TauCeti.lebourg_mvt isOpen_univ hg.locallyLipschitzOn
    (subset_univ _) hxy
  have hconv : |x + τ • (y - x)| ≤ |x| + |y| := by
    rw [smul_eq_mul, show x + τ * (y - x) = (1 - τ) * x + τ * y by ring]
    calc |(1 - τ) * x + τ * y| ≤ (1 - τ) * |x| + τ * |y| := by
          simpa only [abs_mul, abs_of_nonneg (by linarith [hτ.2] : 0 ≤ 1 - τ),
            abs_of_nonneg hτ.1.le] using abs_add_le ((1 - τ) * x) (τ * y)
      _ ≤ 1 * |x| + 1 * |y| := add_le_add
          (mul_le_mul_of_nonneg_right (by linarith [hτ.1]) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hτ.2.le (abs_nonneg _))
      _ = |x| + |y| := by ring
  calc |g y - g x| = ‖ζ (y - x)‖ := by rw [heq, Real.norm_eq_abs]
    _ ≤ ‖ζ‖ * ‖y - x‖ := ζ.le_opNorm _
    _ ≤ (c₀ + c₁ * |x + τ • (y - x)|) * |y - x| :=
        mul_le_mul_of_nonneg_right (hbd _ ζ hζ) (abs_nonneg _)
    _ ≤ (c₀ + c₁ * (|x| + |y|)) * |y - x| := by gcongr

private lemma abs_clarkeDirDeriv_le_of_clarkeSubdiff_bound {g : ℝ → ℝ} (hg : LocallyLipschitz g)
    {c₀ c₁ : ℝ} (hbd : ∀ r : ℝ, ∀ ζ ∈ TauCeti.clarkeSubdiff g r, ‖ζ‖ ≤ c₀ + c₁ * |r|) (r v : ℝ) :
    |TauCeti.clarkeDirDeriv g r v| ≤ (c₀ + c₁ * |r|) * |v| := by
  obtain ⟨ζ, hζ, heq⟩ :=
    TauCeti.exists_mem_clarkeSubdiff_apply_eq isOpen_univ hg.locallyLipschitzOn (mem_univ r) v
  calc |TauCeti.clarkeDirDeriv g r v| = ‖ζ v‖ := by rw [← heq, Real.norm_eq_abs]
    _ ≤ ‖ζ‖ * ‖v‖ := ζ.le_opNorm v
    _ ≤ (c₀ + c₁ * |r|) * |v| := mul_le_mul_of_nonneg_right (hbd r ζ hζ) (abs_nonneg _)

theorem integrable_normalPotential_apply {Ω : Opens Euc}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)) {Γ₃ : Set Euc} {c₀ν c₁ν dν : ℝ}
    {jν : Euc → ℝ → ℝ} (hjν : IsAdmissibleNormalPotential Ω Γ₃ c₀ν c₁ν dν jν) {g : Euc → ℝ}
    (hg : MemLp g 2 ((σ∂ ↑Ω).restrict Γ₃)) :
    Integrable (fun x ↦ jν x (g x)) ((σ∂ ↑Ω).restrict Γ₃) := by
  have hfin : IsFiniteMeasure ((σ∂ ↑Ω).restrict Γ₃) :=
    have := isFiniteMeasure_euclideanSurfaceMeasure hΩ; inferInstance
  rcases hjν with ⟨_, hc₁, _, hMeas, ⟨e₁, he₁_mem, he₁_int⟩, hLoc, hBd, _, _⟩
  have hasm := aestronglyMeasurable_caratheodory hMeas (hLoc.mono fun _ hx ↦ hx.continuous)
    hg.aestronglyMeasurable
  have hdiff : Integrable (fun x ↦ (c₀ν + c₁ν * (‖e₁ x‖ + ‖g x‖)) * (g x - e₁ x)) _ :=
    (integrable_inner_of_memLp ((memLp_const c₀ν).add ((he₁_mem.norm.add hg.norm).const_mul c₁ν))
      (hg.sub he₁_mem)).1.congr <| Eventually.of_forall fun _ ↦ by
        dsimp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; rw [Real.inner_apply]
  refine (he₁_int.abs.add hdiff.abs).mono' hasm ?_
  filter_upwards [hLoc, hBd] with x hxL hxB
  rw [Real.norm_eq_abs]
  calc |jν x (g x)| ≤ |jν x (e₁ x)| + |jν x (g x) - jν x (e₁ x)| := by
        simpa [add_sub_cancel] using abs_add_le (jν x (e₁ x)) (jν x (g x) - jν x (e₁ x))
    _ ≤ |jν x (e₁ x)| + |(c₀ν + c₁ν * (‖e₁ x‖ + ‖g x‖)) * (g x - e₁ x)| :=
        add_le_add le_rfl ((abs_sub_le_of_clarkeSubdiff_bound hxL hc₁ hxB (e₁ x) (g x)).trans
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)))

theorem integrable_clarkeDirDeriv_normalPotential {Ω : Opens Euc}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)) {Γ₃ : Set Euc} {c₀ν c₁ν dν : ℝ}
    {jν : Euc → ℝ → ℝ} (hjν : IsAdmissibleNormalPotential Ω Γ₃ c₀ν c₁ν dν jν) {u v : Euc → ℝ}
    (hu : MemLp u 2 ((σ∂ ↑Ω).restrict Γ₃)) (hv : MemLp v 2 ((σ∂ ↑Ω).restrict Γ₃)) :
    Integrable (fun x ↦ TauCeti.clarkeDirDeriv (jν x) (u x) (v x)) ((σ∂ ↑Ω).restrict Γ₃) := by
  let σ₃ := (σ∂ ↑Ω).restrict Γ₃
  have hfin : IsFiniteMeasure σ₃ :=
    have := isFiniteMeasure_euclideanSurfaceMeasure hΩ; inferInstance
  rcases hjν with ⟨hc₀, hc₁, _, hMeas, _, hLoc, hBd, _, hReg⟩
  have hcont := hLoc.mono fun _ hx ↦ hx.continuous
  have hstep : ∀ n : ℕ, AEStronglyMeasurable
      (fun x ↦ (jν x (u x + ((n : ℝ) + 1)⁻¹ * v x) - jν x (u x)) / ((n : ℝ) + 1)⁻¹) σ₃ := fun n ↦
    (((aestronglyMeasurable_caratheodory hMeas hcont
        (hu.aestronglyMeasurable.add (hv.aestronglyMeasurable.const_mul (((n : ℝ) + 1)⁻¹)))).sub
      (aestronglyMeasurable_caratheodory hMeas hcont hu.aestronglyMeasurable)).const_mul
      (((n : ℝ) + 1)⁻¹⁻¹)).congr (Eventually.of_forall fun _ ↦ by
        simp only [Pi.add_apply, Pi.sub_apply, div_eq_inv_mul])
  have hlim : ∀ᵐ x ∂σ₃, Tendsto
      (fun n : ℕ ↦ (jν x (u x + ((n : ℝ) + 1)⁻¹ * v x) - jν x (u x)) / ((n : ℝ) + 1)⁻¹)
      atTop (𝓝 (TauCeti.clarkeDirDeriv (jν x) (u x) (v x))) := by
    filter_upwards [hReg] with x hxReg
    simpa only [Function.comp_def, smul_eq_mul] using ((isClarkeRegular_iff.mp hxReg) (u x)
      (v x)).comp (tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop),
        Eventually.of_forall fun n : ℕ ↦
          Set.mem_Ioi.mpr (inv_pos.mpr (add_pos_of_nonneg_of_pos n.cast_nonneg zero_lt_one))⟩)
  have hbd_int := (integral_growth_mul_abs_le hc₀ hc₁ (hu.toLp _) (hv.toLp _)).1.congr <| by
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hxu hxv; rw [hxu, hxv]
  refine hbd_int.mono' (aestronglyMeasurable_of_tendsto_ae atTop hstep hlim) ?_
  filter_upwards [hLoc, hBd] with x hxL hxB
  rw [Real.norm_eq_abs]; exact abs_clarkeDirDeriv_le_of_clarkeSubdiff_bound hxL hxB (u x) (v x)

private lemma diffQuot_integrable_bound {Ω : Opens Euc}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)) {Γ₃ : Set Euc} {ν : Euc → Euc}
    (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν)
    (c₀ν c₁ν : ℝ) (w η : TraceSpace Ω Γ₃) :
    Integrable (fun x ↦ (c₀ν + c₁ν * (2 * |normalCompL Γ₃ ν hν hν_meas w x| +
        |normalCompL Γ₃ ν hν hν_meas η x|)) * |normalCompL Γ₃ ν hν hν_meas η x|)
      ((σ∂ ↑Ω).restrict Γ₃) := by
  have hfin : IsFiniteMeasure ((σ∂ ↑Ω).restrict Γ₃) :=
    have := isFiniteMeasure_euclideanSurfaceMeasure hΩ; inferInstance
  let N := normalCompL Γ₃ ν hν hν_meas
  have hm : MemLp (fun x ↦ c₀ν + c₁ν * (2 * |N w x| + |N η x|)) 2 _ := (memLp_const c₀ν).add
    (((Lp.memLp (N w)).norm.const_mul 2 |>.add (Lp.memLp (N η)).norm).const_mul c₁ν)
  exact (integrable_inner_of_memLp hm (Lp.memLp (N η)).norm).1.congr <|
    Eventually.of_forall fun _ ↦ by
      dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]; rw [Real.inner_apply]

private lemma diffQuot_aestronglyMeasurable {Ω : Opens Euc} {Γ₃ : Set Euc} {ν : Euc → Euc}
    (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν) {c₀ν c₁ν dν : ℝ}
    {jν : Euc → ℝ → ℝ} (hjν : IsAdmissibleNormalPotential Ω Γ₃ c₀ν c₁ν dν jν)
    (w η : TraceSpace Ω Γ₃) (t : ℝ) :
    AEStronglyMeasurable (fun x ↦ (jν x (normalCompL Γ₃ ν hν hν_meas w x +
        t * normalCompL Γ₃ ν hν hν_meas η x) - jν x (normalCompL Γ₃ ν hν hν_meas w x)) / t)
      ((σ∂ ↑Ω).restrict Γ₃) := by
  let N := normalCompL Γ₃ ν hν hν_meas; have hcont := hjν.2.2.2.2.2.1.mono fun _ hx ↦ hx.continuous
  have h1 := aestronglyMeasurable_caratheodory hjν.2.2.2.1 hcont
    ((Lp.aestronglyMeasurable (N w)).add ((Lp.aestronglyMeasurable (N η)).const_mul t))
  have h2 := aestronglyMeasurable_caratheodory hjν.2.2.2.1 hcont (Lp.aestronglyMeasurable (N w))
  exact ((h1.sub h2).const_mul t⁻¹).congr (Eventually.of_forall fun _ ↦ by
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; rw [div_eq_inv_mul])

private lemma diffQuot_abs_le {Ω : Opens Euc} {Γ₃ : Set Euc} {ν : Euc → Euc}
    (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν) {c₀ν c₁ν dν : ℝ}
    {jν : Euc → ℝ → ℝ} (hjν : IsAdmissibleNormalPotential Ω Γ₃ c₀ν c₁ν dν jν)
    (w η : TraceSpace Ω Γ₃) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∀ᵐ x ∂((σ∂ ↑Ω).restrict Γ₃),
      |(jν x (normalCompL Γ₃ ν hν hν_meas w x + t * normalCompL Γ₃ ν hν hν_meas η x) -
        jν x (normalCompL Γ₃ ν hν hν_meas w x)) / t| ≤
        (c₀ν + c₁ν * (2 * |normalCompL Γ₃ ν hν hν_meas w x| + |normalCompL Γ₃ ν hν hν_meas η x|)) *
          |normalCompL Γ₃ ν hν hν_meas η x| := by
  let N := normalCompL Γ₃ ν hν hν_meas
  filter_upwards [hjν.2.2.2.2.2.1, hjν.2.2.2.2.2.2.1] with x hxL hxB
  rw [abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
  have h1 : |N w x| + |N w x + t * N η x| ≤ 2 * |N w x| + |N η x| := by
    have htη : |t * N η x| ≤ |N η x| := by
      rw [abs_mul, abs_of_pos ht0]; exact mul_le_of_le_one_left (abs_nonneg _) ht1
    linarith [abs_add_le (N w x) (t * N η x)]
  calc |jν x (N w x + t * N η x) - jν x (N w x)|
      ≤ (c₀ν + c₁ν * (|N w x| + |N w x + t * N η x|)) * |N w x + t * N η x - N w x| :=
        abs_sub_le_of_clarkeSubdiff_bound hxL hjν.2.1 hxB (N w x) (N w x + t * N η x)
    _ = (c₀ν + c₁ν * (|N w x| + |N w x + t * N η x|)) * |N η x| * t := by
        rw [add_sub_cancel_left, abs_mul, abs_of_pos ht0]; ring
    _ ≤ (c₀ν + c₁ν * (2 * |N w x| + |N η x|)) * |N η x| * t := by gcongr; exact hjν.2.1

section PotentialAPI
variable {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
  {Γ₃ : Set (EuclideanSpace ℝ (Fin d))}
  {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  (hν : IsBoundaryOutwardNormal (Ω : Set (EuclideanSpace ℝ (Fin d))) ν) (hν_meas : Measurable ν)
  {c₀ν c₁ν dν : ℝ} {jν : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
  (hjν : IsAdmissibleNormalPotential Ω Γ₃ c₀ν c₁ν dν jν)
include hΩ hjν

/-- Global quadratic-growth Lipschitz difference bound for `j_int`. -/
theorem abs_j_int_sub_le (ξ₁ ξ₂ : TraceSpace Ω Γ₃) :
    |j_int Ω Γ₃ ν hν hν_meas jν ξ₁ - j_int Ω Γ₃ ν hν hν_meas jν ξ₂| ≤
      (c₀ν * Real.sqrt (((σ∂ ↑Ω).restrict Γ₃).real univ) + c₁ν * (‖ξ₁‖ + ‖ξ₂‖)) * ‖ξ₁ - ξ₂‖ := by
  let σ₃ := (σ∂ ↑Ω).restrict Γ₃; let N := normalCompL Γ₃ ν hν hν_meas
  have hfin : IsFiniteMeasure σ₃ :=
    have := isFiniteMeasure_euclideanSurfaceMeasure hΩ; inferInstance
  have h1 := integrable_normalPotential_apply hΩ hjν (Lp.memLp (N ξ₁))
  have h2 := integrable_normalPotential_apply hΩ hjν (Lp.memLp (N ξ₂))
  rcases hjν with ⟨hc₀, hc₁, _, _, _, hLoc, hBd, _, _⟩
  have hG₁ := integral_growth_mul_abs_le hc₀ hc₁ (N ξ₁) (N (ξ₁ - ξ₂))
  have hG₂ := integral_growth_mul_abs_le le_rfl hc₁ (N ξ₂) (N (ξ₁ - ξ₂))
  have hle_int : |j_int Ω Γ₃ ν hν hν_meas jν ξ₁ - j_int Ω Γ₃ ν hν hν_meas jν ξ₂| ≤
      ∫ x, (c₀ν + c₁ν * |N ξ₁ x|) * |N (ξ₁ - ξ₂) x| ∂σ₃ +
        ∫ x, (0 + c₁ν * |N ξ₂ x|) * |N (ξ₁ - ξ₂) x| ∂σ₃ := by
    rw [j_int_def, j_int_def, ← integral_sub h1 h2, ← integral_add hG₁.1 hG₂.1]
    refine abs_integral_le_integral_abs.trans
      (integral_mono_ae (h1.sub h2).abs (hG₁.1.add hG₂.1) ?_)
    filter_upwards [hLoc, hBd, Lp.coeFn_sub (N ξ₁) (N ξ₂)] with x hxL hxB hsub
    have hm := abs_sub_le_of_clarkeSubdiff_bound hxL hc₁ hxB (N ξ₂ x) (N ξ₁ x)
    have hNsub : (N (ξ₁ - ξ₂) : Euc → ℝ) x = N ξ₁ x - N ξ₂ x := by rw [map_sub, hsub, Pi.sub_apply]
    rw [add_comm |N ξ₂ x|, ← hNsub] at hm
    calc |jν x (N ξ₁ x) - jν x (N ξ₂ x)|
        ≤ (c₀ν + c₁ν * (|N ξ₁ x| + |N ξ₂ x|)) * |N (ξ₁ - ξ₂) x| := hm
      _ = _ := by ring
  have hN1 := norm_normalCompL_apply_le Γ₃ hν hν_meas ξ₁
  have hN2 := norm_normalCompL_apply_le Γ₃ hν hν_meas ξ₂
  have hNd := norm_normalCompL_apply_le Γ₃ hν hν_meas (ξ₁ - ξ₂)
  calc |j_int Ω Γ₃ ν hν hν_meas jν ξ₁ - j_int Ω Γ₃ ν hν hν_meas jν ξ₂|
      ≤ (c₀ν * Real.sqrt (σ₃.real univ) + c₁ν * (‖N ξ₁‖ + ‖N ξ₂‖)) * ‖N (ξ₁ - ξ₂)‖ := by
        linarith [hG₁.2, hG₂.2]
    _ ≤ _ := mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hN1 hN2) hc₁))
          hNd (norm_nonneg _) (by positivity)

/-- `j_int` is locally Lipschitz on `TraceSpace Ω Γ₃`. -/
theorem locallyLipschitz_j_int : LocallyLipschitz (j_int Ω Γ₃ ν hν hν_meas jν) := fun ξ₀ ↦ by
  let K : ℝ≥0 := ⟨c₀ν * Real.sqrt (((σ∂ ↑Ω).restrict Γ₃).real univ) + c₁ν * (2 * (‖ξ₀‖ + 1)),
    by have := hjν.1; have := hjν.2.1; positivity⟩
  refine ⟨K, ball ξ₀ 1, ball_mem_nhds ξ₀ one_pos,
    LipschitzOnWith.of_dist_le_mul fun ξ₁ h₁ ξ₂ h₂ ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm]
  have hn1 : ‖ξ₁‖ ≤ ‖ξ₀‖ + 1 := by linarith [norm_sub_norm_le ξ₁ ξ₀, mem_ball_iff_norm.mp h₁]
  have hn2 : ‖ξ₂‖ ≤ ‖ξ₀‖ + 1 := by linarith [norm_sub_norm_le ξ₂ ξ₀, mem_ball_iff_norm.mp h₂]
  exact (abs_j_int_sub_le hΩ hν hν_meas hjν ξ₁ ξ₂).trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) hjν.2.1)) (norm_nonneg _))

private lemma j_int_diffQuot_eq_integral (w η : TraceSpace Ω Γ₃) (t : ℝ) :
    (j_int Ω Γ₃ ν hν hν_meas jν (w + t • η) - j_int Ω Γ₃ ν hν hν_meas jν w) / t =
      ∫ x in Γ₃, (jν x (normalCompL Γ₃ ν hν hν_meas w x + t * normalCompL Γ₃ ν hν hν_meas η x) -
          jν x (normalCompL Γ₃ ν hν hν_meas w x)) / t ∂σ∂ ↑Ω := by
  let N := normalCompL Γ₃ ν hν hν_meas
  rw [j_int_def, j_int_def, ← integral_sub (integrable_normalPotential_apply hΩ hjν (Lp.memLp _))
    (integrable_normalPotential_apply hΩ hjν (Lp.memLp _)), div_eq_inv_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (N w) (t • N η), Lp.coeFn_smul t (N η)] with x hadd hsmul
  rw [show N (w + t • η) x = N w x + t * N η x by
    rw [map_add, map_smul, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul], div_eq_inv_mul]

private lemma tendsto_diffQuot_bound_integral {w : ℕ → TraceSpace Ω Γ₃} {ξ η : TraceSpace Ω Γ₃}
    (hw : Tendsto (fun k ↦ normalCompL Γ₃ ν hν hν_meas (w k)) atTop
      (𝓝 (normalCompL Γ₃ ν hν hν_meas ξ))) :
    Tendsto (fun k ↦ ∫ x in Γ₃, (c₀ν + c₁ν * (2 * |normalCompL Γ₃ ν hν hν_meas (w k) x| +
        |normalCompL Γ₃ ν hν hν_meas η x|)) * |normalCompL Γ₃ ν hν hν_meas η x| ∂σ∂ ↑Ω)
      atTop (𝓝 (∫ x in Γ₃, (c₀ν + c₁ν * (2 * |normalCompL Γ₃ ν hν hν_meas ξ x| +
        |normalCompL Γ₃ ν hν hν_meas η x|)) * |normalCompL Γ₃ ν hν hν_meas η x| ∂σ∂ ↑Ω)) := by
  let N := normalCompL Γ₃ ν hν hν_meas; let σ₃ := (σ∂ ↑Ω).restrict Γ₃
  have hB := fun z ↦ diffQuot_integrable_bound hΩ hν hν_meas c₀ν c₁ν z η
  have hc₁ := hjν.2.1; have hw' : Tendsto (fun k ↦ N (w k)) atTop (𝓝 (N ξ)) := hw
  have hlim : Tendsto (fun k ↦ 2 * c₁ν * ‖N (w k) - N ξ‖ * ‖N η‖) atTop (𝓝 0) := by
    simpa [sub_self, norm_zero, mul_zero, zero_mul] using
      (((hw'.sub_const (N ξ)).norm).const_mul (2 * c₁ν)).mul_const ‖N η‖
  refine Metric.tendsto_nhds.2 fun ε hε ↦
    Filter.Eventually.mono ((tendsto_order.1 hlim).2 ε hε) fun k hk ↦ ?_
  rw [Real.dist_eq, ← integral_sub (hB (w k)) (hB ξ)]
  refine (abs_integral_le_integral_abs.trans ((integral_mono_ae ((hB (w k)).sub (hB ξ)).abs
    ((integral_mul_abs_le_norm (N (w k - ξ)) (N η)).1.const_mul (2 * c₁ν)) ?_).trans ?_)).trans_lt
    hk
  · filter_upwards [Lp.coeFn_sub (N (w k)) (N ξ)] with x hsub
    calc |_ - _| = 2 * c₁ν * |(|N (w k) x| - |N ξ x|)| * |N η x| := by
          rw [show (c₀ν + c₁ν * (2 * |N (w k) x| + |N η x|)) * |N η x| -
              (c₀ν + c₁ν * (2 * |N ξ x| + |N η x|)) * |N η x| =
              2 * c₁ν * (|N (w k) x| - |N ξ x|) * |N η x| by ring, abs_mul, abs_mul,
            abs_of_nonneg (by positivity), abs_of_nonneg (abs_nonneg _)]
      _ ≤ 2 * c₁ν * |N (w k) x - N ξ x| * |N η x| := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) (by positivity))
          (abs_nonneg _)
      _ = 2 * c₁ν * (|N (w k - ξ) x| * |N η x|) := by rw [map_sub, hsub, Pi.sub_apply, mul_assoc]
  · rw [integral_const_mul, ← map_sub, mul_assoc (2 * c₁ν)]
    exact mul_le_mul_of_nonneg_left (integral_mul_abs_le_norm (N (w k - ξ)) (N η)).2 (by positivity)

/-- Integral Clarke directional derivative identity for `j_int` when `j_ν` is regular a.e. -/
theorem clarkeDirDeriv_j_int_eq_integral (ξ η : TraceSpace Ω Γ₃) :
    TauCeti.clarkeDirDeriv (j_int Ω Γ₃ ν hν hν_meas jν) ξ η =
      ∫ x in Γ₃, TauCeti.clarkeDirDeriv (jν x) (normalCompL Γ₃ ν hν hν_meas ξ x)
          (normalCompL Γ₃ ν hν hν_meas η x) ∂σ∂ ↑Ω := by
  let σ₃ := (σ∂ ↑Ω).restrict Γ₃
  have hfin : IsFiniteMeasure σ₃ :=
    have := isFiniteMeasure_euclideanSurfaceMeasure hΩ; inferInstance
  let N := normalCompL Γ₃ ν hν hν_meas; let J := j_int Ω Γ₃ ν hν hν_meas jν
  let L := ∫ x, TauCeti.clarkeDirDeriv (jν x) (N ξ x) (N η x) ∂σ₃
  have ht_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hL_le : L ≤ TauCeti.clarkeDirDeriv J ξ η := by
    let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    have ht_pos : ∀ n, 0 < t n := fun n ↦ by dsimp [t]; positivity
    have ht_lim : Tendsto t atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht_inv, Eventually.of_forall ht_pos⟩
    have hint : Tendsto (fun n ↦ (J (ξ + t n • η) - J ξ) / t n) atTop (𝓝 L) := by
      dsimp only [J]; simp_rw [j_int_diffQuot_eq_integral hΩ hν hν_meas hjν ξ η]
      refine tendsto_integral_of_dominated_convergence _
        (fun n ↦ diffQuot_aestronglyMeasurable hν hν_meas hjν ξ η (t n))
        (diffQuot_integrable_bound hΩ hν hν_meas c₀ν c₁ν ξ η)
        (fun n ↦ (diffQuot_abs_le hν hν_meas hjν ξ η (ht_pos n)
          (inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)]))).mono
            fun _ h ↦ (Real.norm_eq_abs _).le.trans h) ?_
      filter_upwards [hjν.2.2.2.2.2.2.2.2] with x hxReg
      simpa only [Function.comp_def, smul_eq_mul] using
        ((isClarkeRegular_iff.mp hxReg) (N ξ x) (N η x)).comp ht_lim
    have hS := TauCeti.bddBelow_and_nonempty_clarkeDirDeriv_upperBounds isOpen_univ
      (locallyLipschitz_j_int hΩ hν hν_meas hjν).locallyLipschitzOn (mem_univ ξ) η
    rw [TauCeti.clarkeDirDeriv_eq_sInf]
    exact le_csInf hS.2 fun a ha ↦
      le_of_tendsto hint ((tendsto_const_nhds.prodMk ht_lim).eventually ha)
  have hle_L : TauCeti.clarkeDirDeriv J ξ η ≤ L := by
    refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
    have hfreq := Filter.frequently_lt_of_lt_limsup (TauCeti.isCoboundedUnder_le_clarkeDirDeriv
      isOpen_univ (locallyLipschitz_j_int hΩ hν hν_meas hjν).locallyLipschitzOn (mem_univ ξ) η) hb
    have hch : ∀ n : ℕ, ∃ p : TraceSpace Ω Γ₃ × ℝ,
        (p.1 ∈ Metric.ball ξ ((n : ℝ) + 1)⁻¹ ∧ p.2 ∈ Ioo 0 ((n : ℝ) + 1)⁻¹) ∧
          b < (J (p.1 + p.2 • η) - J p.1) / p.2 := fun n ↦ by
      have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      obtain ⟨x, hx1, hx2⟩ := (hfreq.and_eventually
        (prod_mem_prod (Metric.ball_mem_nhds ξ hpos) (Ioo_mem_nhdsGT hpos))).exists
      exact ⟨x, hx2, hx1⟩
    choose p hp_mem hp_gt using hch
    let w : ℕ → TraceSpace Ω Γ₃ := fun n ↦ (p n).1; let t : ℕ → ℝ := fun n ↦ (p n).2
    have hw_lim : Tendsto w atTop (𝓝 ξ) := Metric.tendsto_nhds.2 fun ε hε ↦
      ((tendsto_order.1 ht_inv).2 ε hε).mono fun n hn ↦ (Metric.mem_ball.1 (hp_mem n).1).trans hn
    obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
      (tendstoInMeasure_of_tendsto_Lp (N.continuous.tendsto ξ |>.comp hw_lim)).exists_seq_tendsto_ae
    let w' := w ∘ φ; let t' := t ∘ φ
    let B : ℕ → Euc → ℝ := fun k x ↦ (c₀ν + c₁ν * (2 * |N (w' k) x| + |N η x|)) * |N η x|
    let B₀ : Euc → ℝ := fun x ↦ (c₀ν + c₁ν * (2 * |N ξ x| + |N η x|)) * |N η x|
    let F : ℕ → Euc → ℝ := fun k x ↦ (jν x (N (w' k) x + t' k * N η x) - jν x (N (w' k) x)) / t' k
    have ht'_pos : ∀ k, 0 < t' k := fun k ↦ (hp_mem (φ k)).2.1
    have ht'_lim : Tendsto t' atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero
      (fun k ↦ (ht'_pos k).le) (fun k ↦ (hp_mem (φ k)).2.2.le) (ht_inv.comp hφ_mono.tendsto_atTop),
      Eventually.of_forall ht'_pos⟩
    have hB_lim : ∀ᵐ x ∂σ₃, Tendsto (fun k ↦ B k x) atTop (𝓝 (B₀ x)) := hφ_ae.mono fun x hx ↦
      ((by fun_prop : Continuous fun y : ℝ ↦ (c₀ν + c₁ν * (2 * |y| + |N η x|)) * |N η x|).tendsto
        _).comp hx
    have hB_int := fun z ↦ diffQuot_integrable_bound hΩ hν hν_meas c₀ν c₁ν z η
    have hB_int_lim : Tendsto (fun k ↦ ∫ x, B k x ∂σ₃) atTop (𝓝 (∫ x, B₀ x ∂σ₃)) :=
      tendsto_diffQuot_bound_integral hΩ hν hν_meas hjν
        (N.continuous.tendsto ξ |>.comp hw_lim |>.comp hφ_mono.tendsto_atTop)
    have hF_bd : ∀ k, ∀ᵐ x ∂σ₃, |F k x| ≤ B k x := fun k ↦ diffQuot_abs_le hν hν_meas hjν (w' k) η
      (ht'_pos k) (((hp_mem (φ k)).2.2.le).trans (inv_le_one_of_one_le₀
        (by linarith [(φ k).cast_nonneg (α := ℝ)])))
    have hPratt := limsup_integral_le_integral_limsup_of_tendsto_integral
      (fun k ↦ diffQuot_aestronglyMeasurable hν hν_meas hjν (w' k) η (t' k))
      (fun k ↦ (hB_int (w' k)).neg) (fun k ↦ hB_int (w' k)) (hB_int ξ).neg (hB_int ξ)
      (fun k ↦ (hF_bd k).mono fun _ h ↦ (abs_le.1 h).1)
      (fun k ↦ (hF_bd k).mono fun _ h ↦ (abs_le.1 h).2)
      (hB_lim.mono fun _ h ↦ h.neg) hB_lim (by simpa [integral_neg] using hB_int_lim.neg) hB_int_lim
    have hF_lim : ∀ᵐ x ∂σ₃,
        limsup (fun k ↦ F k x) atTop ≤ TauCeti.clarkeDirDeriv (jν x) (N ξ x) (N η x) := by
      filter_upwards [hφ_ae, hjν.2.2.2.2.2.1, ae_all_iff.2 hF_bd, hB_lim] with x hxφ hxL hxbd hxB
      exact Filter.limsup_le_limsup_of_le (hxφ.prodMk ht'_lim) (IsCoboundedUnder.of_frequently_ge
        (a := -B₀ x - 1) (((tendsto_order.1 hxB.neg).1 (-B₀ x - 1) (by linarith)).frequently.mono
          fun k hk ↦ hk.le.trans (abs_le.1 (hxbd k)).1))
        (TauCeti.isBoundedUnder_le_clarkeDirDeriv isOpen_univ hxL.locallyLipschitzOn (mem_univ _) _)
    have hlimsup_int := integrable_limsup_of_ae_le
      (fun k ↦ diffQuot_aestronglyMeasurable hν hν_meas hjν (w' k) η (t' k))
      (hB_int ξ).neg (hB_int ξ) (fun k ↦ (hF_bd k).mono fun _ h ↦ (abs_le.1 h).1)
      (fun k ↦ (hF_bd k).mono fun _ h ↦ (abs_le.1 h).2) (hB_lim.mono fun _ h ↦ h.neg) hB_lim
    have hI_bd : atTop.IsBoundedUnder (· ≤ ·) (fun k ↦ ∫ x, F k x ∂σ₃) :=
      ⟨∫ x, B₀ x ∂σ₃ + 1, ((tendsto_order.1 hB_int_lim).2 (∫ x, B₀ x ∂σ₃ + 1) (by linarith)).mono
        fun k hk ↦ (integral_mono_ae ((hB_int (w' k)).mono'
          (diffQuot_aestronglyMeasurable hν hν_meas hjν (w' k) η (t' k))
          ((hF_bd k).mono fun _ h ↦ (Real.norm_eq_abs _).le.trans h))
          (hB_int (w' k)) ((hF_bd k).mono fun _ h ↦ (abs_le.1 h).2)).trans hk.le⟩
    exact (le_limsup_of_frequently_le (Eventually.of_forall fun k ↦ by
      rw [← j_int_diffQuot_eq_integral hΩ hν hν_meas hjν (w' k) η]
      exact (hp_gt (φ k)).le).frequently hI_bd).trans (hPratt.trans (integral_mono_ae hlimsup_int
        (integrable_clarkeDirDeriv_normalPotential hΩ hjν (Lp.memLp (N ξ)) (Lp.memLp (N η)))
        hF_lim))
  exact le_antisymm hle_L hL_le

/-- Integral penalty potential `j_int` is Clarke regular when `j_ν` is regular a.e. on `Γ₃`. -/
theorem isClarkeRegular_j_int : IsClarkeRegular (j_int Ω Γ₃ ν hν hν_meas jν) := by
  rw [isClarkeRegular_iff]; intro ξ η; let N := normalCompL Γ₃ ν hν hν_meas
  rw [clarkeDirDeriv_j_int_eq_integral hΩ hν hν_meas hjν]
  refine Tendsto.congr' (Filter.Eventually.mono (Ioo_mem_nhdsGT one_pos) fun t _ ↦
    (j_int_diffQuot_eq_integral hΩ hν hν_meas hjν ξ η t).symm)
    (tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun t ↦ diffQuot_aestronglyMeasurable hν hν_meas hjν ξ η t)
      (Filter.Eventually.mono (Ioo_mem_nhdsGT one_pos) fun t ⟨ht0, ht1⟩ ↦
        (diffQuot_abs_le hν hν_meas hjν ξ η ht0 ht1.le).mono
          fun _ h ↦ (Real.norm_eq_abs _).le.trans h)
      (diffQuot_integrable_bound hΩ hν hν_meas c₀ν c₁ν ξ η) ?_)
  filter_upwards [hjν.2.2.2.2.2.2.2.2] with x hxReg
  simpa [smul_eq_mul] using (isClarkeRegular_iff.mp hxReg) (N ξ x) (N η x)

/-- Integral potential `j_int` satisfies the abstract penalty potential bounds `(j)`. -/
theorem isAdmissiblePenaltyPotential_j_int :
    IsAdmissiblePenaltyPotential (c₀ν * Real.sqrt (((σ∂ ↑Ω).restrict Γ₃).real univ)) c₁ν
      (dν * max (((σ∂ ↑Ω).restrict Γ₃).real univ)
        (Real.sqrt (((σ∂ ↑Ω).restrict Γ₃).real univ))) (j_int Ω Γ₃ ν hν hν_meas jν) := by
  let σ₃ := (σ∂ ↑Ω).restrict Γ₃; let N := normalCompL Γ₃ ν hν hν_meas
  have hfin : IsFiniteMeasure σ₃ :=
    have := isFiniteMeasure_euclideanSurfaceMeasure hΩ; inferInstance
  rcases hjν with ⟨hc₀, hc₁, hdν, hMeas, he₁, hLoc, hBd, hDiss, hReg⟩
  have hjν' : IsAdmissibleNormalPotential Ω Γ₃ c₀ν c₁ν dν jν :=
    ⟨hc₀, hc₁, hdν, hMeas, he₁, hLoc, hBd, hDiss, hReg⟩
  refine isAdmissiblePenaltyPotential_iff.mpr ⟨mul_nonneg hc₀ (Real.sqrt_nonneg _), hc₁,
    mul_nonneg hdν (le_trans measureReal_nonneg (le_max_left _ _)),
    locallyLipschitz_j_int hΩ hν hν_meas hjν', fun ξ ζ hζ ↦ ?_, fun ξ ↦ ?_⟩
  · refine ζ.opNorm_le_bound (by positivity) fun η ↦ ?_
    have hdir : ∀ γ : TraceSpace Ω Γ₃, ζ γ ≤ (c₀ν * Real.sqrt (σ₃.real univ) + c₁ν * ‖ξ‖) * ‖γ‖ :=
      fun γ ↦ by
        have hG := integral_growth_mul_abs_le hc₀ hc₁ (N ξ) (N γ)
        refine ((hζ γ).trans_eq (clarkeDirDeriv_j_int_eq_integral hΩ hν hν_meas hjν' ξ γ)).trans
          ((integral_mono_ae (integrable_clarkeDirDeriv_normalPotential hΩ hjν' (Lp.memLp _)
            (Lp.memLp _)) hG.1 (by
              filter_upwards [hLoc, hBd] with x hxL hxB
              exact (le_abs_self _).trans
                (abs_clarkeDirDeriv_le_of_clarkeSubdiff_bound hxL hxB _ _))).trans
            (hG.2.trans (mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left
              (norm_normalCompL_apply_le Γ₃ hν hν_meas ξ) hc₁))
              (norm_normalCompL_apply_le Γ₃ hν hν_meas γ) (norm_nonneg _) (by positivity))))
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by have h := hdir (-η); rwa [ζ.map_neg, norm_neg, neg_le] at h, hdir η⟩
  · rw [clarkeDirDeriv_j_int_eq_integral hΩ hν hν_meas hjν']
    have hN_abs : Integrable (fun x ↦ |N ξ x|) σ₃ := ((Lp.memLp (N ξ)).integrable one_le_two).abs
    have hle : ∫ x, TauCeti.clarkeDirDeriv (jν x) (N ξ x) (N (-ξ) x) ∂σ₃ ≤
        ∫ x, dν * (1 + |N ξ x|) ∂σ₃ := by
      refine integral_mono_ae (integrable_clarkeDirDeriv_normalPotential hΩ hjν' (Lp.memLp _)
        (Lp.memLp _)) (((integrable_const (1 : ℝ)).add hN_abs).const_mul dν) ?_
      filter_upwards [hDiss, Lp.coeFn_neg (N ξ)] with x hx hneg
      rw [show N (-ξ) x = -N ξ x by rw [map_neg, hneg, Pi.neg_apply]]; exact hx (N ξ x)
    have hint_eq : ∫ x, dν * (1 + |N ξ x|) ∂σ₃ = dν * (σ₃.real univ + ∫ x, 1 * |N ξ x| ∂σ₃) := by
      rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) hN_abs, integral_const,
        smul_eq_mul, mul_one]; simp_rw [one_mul]
    have hcs := (integral_const_mul_abs_le zero_le_one (N ξ)).2
    have hNξ := norm_normalCompL_apply_le Γ₃ hν hν_meas ξ
    let M := max (σ₃.real univ) (Real.sqrt (σ₃.real univ)); have hM : 0 ≤ M := le_trans
      measureReal_nonneg (le_max_left _ _)
    calc ∫ x in Γ₃, TauCeti.clarkeDirDeriv (jν x) (N ξ x) (N (-ξ) x) ∂σ∂ ↑Ω
        ≤ dν * (σ₃.real univ + ∫ x, 1 * |N ξ x| ∂σ₃) := hle.trans_eq hint_eq
      _ ≤ dν * (σ₃.real univ + 1 * Real.sqrt (σ₃.real univ) * ‖N ξ‖) := by gcongr
      _ ≤ dν * (M + M * ‖ξ‖) := by
          gcongr; exacts [le_max_left _ _, by simpa only [one_mul] using le_max_right _ _]
      _ = dν * M * (1 + ‖ξ‖) := by ring

end PotentialAPI

/-- Specialization of the integral Clarke identity to `contactTraceL` values. -/
theorem clarkeDirDeriv_j_int_contactTraceL (hd : 0 < d) {Ω : Opens Euc}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)) {Γ₁ Γ₃ : Set Euc} {ν : Euc → Euc}
    (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν) {c₀ν c₁ν dν : ℝ}
    {jν : Euc → ℝ → ℝ} (hjν : IsAdmissibleNormalPotential Ω Γ₃ c₀ν c₁ν dν jν)
    (u v : ContactSpace hd hΩ Γ₁) :
    TauCeti.clarkeDirDeriv (j_int Ω Γ₃ ν hν hν_meas jν)
        (contactTraceL hd hΩ Γ₁ Γ₃ u) (contactTraceL hd hΩ Γ₁ Γ₃ v) =
      ∫ x in Γ₃, TauCeti.clarkeDirDeriv (jν x)
          (normalCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ u) x)
          (normalCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ v) x) ∂σ∂ ↑Ω :=
  clarkeDirDeriv_j_int_eq_integral hΩ hν hν_meas hjν _ _

end NormalPotentialAndClarke
end ContactModules
end Papers.arxiv_2409_16031
