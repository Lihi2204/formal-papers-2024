module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Rachid Assel, Mouez Dimassi,
   "Spectral analysis and best decay rate of the wave propagator on the tadpole graph",
   arXiv:2404.18295 (v1), https://arxiv.org/abs/2404.18295. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2404_18295.EdgeSpaces
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-! # Function Spaces on the Tadpole Graph $\mathcal{R}$
Sec. 2 (`main.tex` L224–250, L377–379, L508–512, L1253–1278): $L^2(\mathcal{R})$,
$\dot{H}^1(\mathcal{R})$, $\mathcal{P}_0$, $\widehat{H}^1(\mathcal{R})$, $H^1(\mathcal{R})$,
$H^{-1}(\mathcal{R})$, $\mathcal{H}$, and Lemma 3.1 (`\label{P1}`). Standard Lean axioms.
Source discrepancies: None. -/
public noncomputable section
namespace Papers.arxiv_2404_18295
open MeasureTheory Set Filter TopologicalSpace intervalIntegral TauCeti
open scoped InnerProductSpace Distributions Topology

/-! ### 1. Graph $L^2$ Space and MetricGraph Evaluation -/

/-- Graph $L^2(\mathcal{R}) = L^2(R_1) \oplus L^2(R_2)$. -/
abbrev L2Graph (L : ℝ) : Type := WithLp 2 (L2R1 × L2R2 L)
namespace L2Graph
variable {L : ℝ}
/-- Component on $R_1$. -/ @[expose] def edge1 (f : L2Graph L) : L2R1 := (WithLp.ofLp f).1
/-- Component on $R_2$. -/ @[expose] def edge2 (f : L2Graph L) : L2R2 L := (WithLp.ofLp f).2
/-- Assemble from edge $L^2$ components. -/
@[expose] def mk (f₁ : L2R1) (f₂ : L2R2 L) : L2Graph L := WithLp.toLp 2 (f₁, f₂)
/-- Bounded projection onto $L^2(R_1)$. -/
def edge1L (L : ℝ) : L2Graph L →L[ℂ] L2R1 := WithLp.fstL 2 ℂ L2R1 (L2R2 L)
/-- Bounded projection onto $L^2(R_2)$. -/
def edge2L (L : ℝ) : L2Graph L →L[ℂ] L2R2 L := WithLp.sndL 2 ℂ L2R1 (L2R2 L)
@[ext] theorem ext {f g : L2Graph L} (h₁ : f.edge1 = g.edge1) (h₂ : f.edge2 = g.edge2) :
    f = g := WithLp.ofLp_injective 2 (Prod.ext h₁ h₂)
@[simp] theorem edge1_mk (f₁ : L2R1) (f₂ : L2R2 L) : (mk f₁ f₂).edge1 = f₁ := by rfl
@[simp] theorem edge2_mk (f₁ : L2R1) (f₂ : L2R2 L) : (mk f₁ f₂).edge2 = f₂ := by rfl
@[simp] theorem edge1_zero : (0 : L2Graph L).edge1 = 0 := by rfl
@[simp] theorem edge2_zero : (0 : L2Graph L).edge2 = 0 := by rfl
@[simp] theorem edge1_add (f g : L2Graph L) : (f + g).edge1 = f.edge1 + g.edge1 := by rfl
@[simp] theorem edge2_add (f g : L2Graph L) : (f + g).edge2 = f.edge2 + g.edge2 := by rfl
@[simp] theorem edge1_sub (f g : L2Graph L) : (f - g).edge1 = f.edge1 - g.edge1 := by rfl
@[simp] theorem edge2_sub (f g : L2Graph L) : (f - g).edge2 = f.edge2 - g.edge2 := by rfl
@[simp] theorem edge1_neg (f : L2Graph L) : (-f).edge1 = -f.edge1 := by rfl
@[simp] theorem edge2_neg (f : L2Graph L) : (-f).edge2 = -f.edge2 := by rfl
@[simp] theorem edge1_smul (c : ℂ) (f : L2Graph L) : (c • f).edge1 = c • f.edge1 := by rfl
@[simp] theorem edge2_smul (c : ℂ) (f : L2Graph L) : (c • f).edge2 = c • f.edge2 := by rfl
@[simp] theorem edge1L_apply (f : L2Graph L) : edge1L L f = f.edge1 := by rfl
@[simp] theorem edge2L_apply (f : L2Graph L) : edge2L L f = f.edge2 := by rfl
theorem inner_eq (f g : L2Graph L) :
    ⟪f, g⟫_ℂ = ⟪f.edge1, g.edge1⟫_ℂ + ⟪f.edge2, g.edge2⟫_ℂ := WithLp.prod_inner_apply f g
theorem norm_sq_eq (f : L2Graph L) : ‖f‖ ^ 2 = ‖f.edge1‖ ^ 2 + ‖f.edge2‖ ^ 2 := by
  simpa [norm_sq_eq_re_inner (𝕜 := ℂ), Complex.add_re] using congrArg Complex.re (inner_eq f f)
theorem norm_edge1_le (f : L2Graph L) : ‖f.edge1‖ ≤ ‖f‖ :=
  le_of_sq_le_sq (by linarith [norm_sq_eq f, sq_nonneg ‖f.edge2‖]) (norm_nonneg _)
theorem norm_edge2_le (f : L2Graph L) : ‖f.edge2‖ ≤ ‖f‖ :=
  le_of_sq_le_sq (by linarith [norm_sq_eq f, sq_nonneg ‖f.edge1‖]) (norm_nonneg _)
end L2Graph

section
variable {L : ℝ} (hL : 0 < L)
/-- Assemble a function on `tadpoleMetricGraph L hL` from vertex, ray, and loop profiles. -/
def tadpoleGraphFun (uV : ℂ) (u₁ u₂ : ℝ → ℂ) : (tadpoleMetricGraph L hL).Point → ℂ :=
  (tadpoleMetricGraph L hL).mkFun (fun _ ↦ uV) (fun _ ↦ u₂) (fun _ ↦ u₁)
theorem tadpoleGraphFun_vertex (uV : ℂ) (u₁ u₂ : ℝ → ℂ) (v : Unit) :
    tadpoleGraphFun hL uV u₁ u₂ (.vertex v) = uV := by rfl
theorem tadpoleGraphFun_edgeMap (uV : ℂ) (u₁ u₂ : ℝ → ℂ) (h0 : u₂ 0 = uV) (hL2 : u₂ L = uV)
    {t : ℝ} (ht : t ∈ Icc 0 L) :
    tadpoleGraphFun hL uV u₁ u₂ ((tadpoleMetricGraph L hL).edgeMap () t) = u₂ t :=
  (tadpoleMetricGraph L hL).mkFun_edgeMap _ _ _ () h0
    (by simpa only [tadpoleMetricGraph_edgeLen] using hL2)
    (by simpa only [tadpoleMetricGraph_edgeLen] using ht)
theorem tadpoleGraphFun_rayMap (uV : ℂ) (u₁ u₂ : ℝ → ℂ) (h0 : u₁ 0 = uV) {t : ℝ} (ht : 0 ≤ t) :
    tadpoleGraphFun hL uV u₁ u₂ ((tadpoleMetricGraph L hL).rayMap () t) = u₁ t :=
  (tadpoleMetricGraph L hL).mkFun_rayMap _ _ _ () h0 ht
end

/-! ### 2. Homogeneous Graph Space $\dot{H}^1(\mathcal{R})$ and Constants $\mathcal{P}_0$ -/

/-- Submodule defining $\dot{H}^1(\mathcal{R})$. -/ def dotH1GraphSubmodule (L : ℝ) :
    Submodule ℂ (DotH1R1 × DotH1R2 L) where
  carrier := { f | DotH1R1.traceZero f.1 = DotH1R2.traceZero L f.2 ∧
    DotH1R1.traceZero f.1 = DotH1R2.traceL L f.2 }
  zero_mem' := ⟨by simp only [Prod.fst_zero, Prod.snd_zero, map_zero],
    by simp only [Prod.fst_zero, Prod.snd_zero, map_zero]⟩
  add_mem' := fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ↦
    ⟨by simp only [Prod.fst_add, Prod.snd_add, map_add, a₁, b₁],
     by simp only [Prod.fst_add, Prod.snd_add, map_add, a₂, b₂]⟩
  smul_mem' c := fun ⟨a₁, a₂⟩ ↦
    ⟨by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, a₁],
     by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, a₂]⟩
/-- Homogeneous Sobolev space $\dot{H}^1(\mathcal{R})$. -/
abbrev DotH1Graph (L : ℝ) : Type := dotH1GraphSubmodule L
instance instAddCommGroupDotH1Graph (L : ℝ) : AddCommGroup (DotH1Graph L) :=
  inferInstanceAs (AddCommGroup (dotH1GraphSubmodule L))
instance instModuleDotH1Graph (L : ℝ) : Module ℂ (DotH1Graph L) :=
  inferInstanceAs (Module ℂ (dotH1GraphSubmodule L))

namespace DotH1Graph
variable {L : ℝ}
/-- Component on $R_1$. -/ def edge1 (f : DotH1Graph L) : DotH1R1 := f.1.1
/-- Component on $R_2$. -/ def edge2 (f : DotH1Graph L) : DotH1R2 L := f.1.2
/-- Assemble $\dot{H}^1(\mathcal{R})$ from vertex-compatible edge components. -/
def mk (f₁ : DotH1R1) (f₂ : DotH1R2 L) (h0 : f₁.traceZero = DotH1R2.traceZero L f₂)
    (hL : f₁.traceZero = DotH1R2.traceL L f₂) : DotH1Graph L := ⟨(f₁, f₂), And.intro h0 hL⟩
/-- Common vertex trace $f(0) = f_1(0) = f_2(0) = f_2(L)$. -/
def trace (f : DotH1Graph L) : ℂ := DotH1R1.traceZero f.edge1
theorem trace_eq_edge1_traceZero (f : DotH1Graph L) : f.trace = DotH1R1.traceZero f.edge1 := by rfl
theorem trace_eq_edge2_traceZero (f : DotH1Graph L) : f.trace = DotH1R2.traceZero L f.edge2 :=
  f.2.1
theorem trace_eq_edge2_traceL (f : DotH1Graph L) : f.trace = DotH1R2.traceL L f.edge2 := f.2.2
@[ext] theorem ext {f g : DotH1Graph L} (h₁ : f.edge1 = g.edge1) (h₂ : f.edge2 = g.edge2) :
    f = g := Subtype.ext (Prod.ext h₁ h₂)
@[simp] theorem edge1_mk (f₁ f₂ h0 hL) : (mk (L := L) f₁ f₂ h0 hL).edge1 = f₁ := by rfl
@[simp] theorem edge2_mk (f₁ f₂ h0 hL) : (mk (L := L) f₁ f₂ h0 hL).edge2 = f₂ := by rfl
@[simp] theorem trace_mk (f₁ f₂ h0 hL) :
    (mk (L := L) f₁ f₂ h0 hL).trace = DotH1R1.traceZero f₁ := by rfl
@[simp] theorem edge1_zero : (0 : DotH1Graph L).edge1 = 0 := by rfl
@[simp] theorem edge2_zero : (0 : DotH1Graph L).edge2 = 0 := by rfl
@[simp] theorem edge1_add (f g : DotH1Graph L) : (f + g).edge1 = f.edge1 + g.edge1 := by rfl
@[simp] theorem edge2_add (f g : DotH1Graph L) : (f + g).edge2 = f.edge2 + g.edge2 := by rfl
@[simp] theorem edge1_sub (f g : DotH1Graph L) : (f - g).edge1 = f.edge1 - g.edge1 := by rfl
@[simp] theorem edge2_sub (f g : DotH1Graph L) : (f - g).edge2 = f.edge2 - g.edge2 := by rfl
@[simp] theorem edge1_neg (f : DotH1Graph L) : (-f).edge1 = -f.edge1 := by rfl
@[simp] theorem edge2_neg (f : DotH1Graph L) : (-f).edge2 = -f.edge2 := by rfl
@[simp] theorem edge1_smul (c : ℂ) (f : DotH1Graph L) : (c • f).edge1 = c • f.edge1 := by rfl
@[simp] theorem edge2_smul (c : ℂ) (f : DotH1Graph L) : (c • f).edge2 = c • f.edge2 := by rfl
@[simp] theorem trace_zero : (0 : DotH1Graph L).trace = 0 := by
  simp only [trace, edge1_zero, map_zero]
@[simp] theorem trace_add (f g : DotH1Graph L) : (f + g).trace = f.trace + g.trace := by
  simp only [trace, edge1_add, map_add]
@[simp] theorem trace_sub (f g : DotH1Graph L) : (f - g).trace = f.trace - g.trace := by
  simp only [trace, edge1_sub, map_sub]
@[simp] theorem trace_neg (f : DotH1Graph L) : (-f).trace = -f.trace := by
  simp only [trace, edge1_neg, map_neg]
@[simp] theorem trace_smul (c : ℂ) (f : DotH1Graph L) : (c • f).trace = c • f.trace := by
  simp only [trace, edge1_smul, map_smul]
/-- Derivative map $\dot{H}^1(\mathcal{R}) \to L^2(\mathcal{R})$. -/
def derivLM (L : ℝ) : DotH1Graph L →ₗ[ℂ] L2Graph L where
  toFun f := L2Graph.mk f.edge1.deriv f.edge2.deriv
  map_add' f g := L2Graph.ext (EdgeDotHm.deriv_add f.edge1 g.edge1)
    (EdgeDotHm.deriv_add f.edge2 g.edge2)
  map_smul' c f := L2Graph.ext (EdgeDotHm.deriv_smul c f.edge1)
    (EdgeDotHm.deriv_smul c f.edge2)
@[simp] theorem derivLM_edge1 (f : DotH1Graph L) : (derivLM L f).edge1 = f.edge1.deriv := by rfl
@[simp] theorem derivLM_edge2 (f : DotH1Graph L) : (derivLM L f).edge2 = f.edge2.deriv := by rfl
end DotH1Graph

private theorem topDerivLM_one_eq_deriv {Ω : Opens ℝ} (u : EdgeDotHm Ω 1) :
    EdgeDotHm.topDerivLM Ω 1 u = u.deriv :=
  Lp.ext <| weakLineDerivOn_unique
    ((u.iterDeriv_zero_index ▸ u.hasWeakLineDerivOn_iterDeriv 0).congr_ae_deriv
      (EdgeDotHm.coeFn_topDerivLM u).symm)
    u.hasWeakLineDerivOn

private def degLT0LM : ℂ →ₗ[ℂ] Polynomial.degreeLT ℂ 1 where
  toFun c := ⟨Polynomial.C c, Polynomial.mem_degreeLT.2
    (lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.2 one_pos))⟩
  map_add' _ _ := Subtype.ext (map_add ..)
  map_smul' c a := Subtype.ext (by simp [Algebra.smul_def])
private def constDotH1Edge (Ω : Opens ℝ) : ℂ →ₗ[ℂ] EdgeDotHm Ω 1 :=
  (polyToEdgeDotHm Ω 0).comp degLT0LM
private theorem constDotH1Edge_coeFn (Ω : Opens ℝ) (c : ℂ) :
    ((constDotH1Edge Ω c).1 : ℝ → ℂ) =ᵐ[volume.restrict (Ω : Set ℝ)] fun _ ↦ c :=
  (coeFn_polyToEdgeDotHm Ω 0 (degLT0LM c)).mono fun _ h ↦ by
    change ((polyToEdgeDotHm Ω 0 (degLT0LM c)).1 : ℝ → ℂ) _ = _ at h
    rw [constDotH1Edge, LinearMap.comp_apply]; simpa [degLT0LM] using h
private theorem constDotH1Edge_deriv (Ω : Opens ℝ) (c : ℂ) : (constDotH1Edge Ω c).deriv = 0 := by
  have hmem : constDotH1Edge Ω c ∈ edgePolySubmodule Ω 0 :=
    mem_edgePolySubmodule_zero_iff.2 ⟨c, constDotH1Edge_coeFn Ω c⟩
  rw [← topDerivLM_one_eq_deriv]
  exact LinearMap.mem_ker.1 (edgePolySubmodule_le_ker Ω 0 hmem)
private theorem constR1_trace (c : ℂ) : DotH1R1.traceZero (constDotH1Edge edgeR1 c) = c := by
  rw [DotH1R1.traceZero_apply]
  exact (DotH1R1.contRep_unique (constDotH1Edge edgeR1 c) continuousOn_const
    (constDotH1Edge_coeFn edgeR1 c) self_mem_Ici).symm
private theorem constR2_contRep {L : ℝ} (hL : 0 < L) (c : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    DotH1R2.contRep (constDotH1Edge (edgeR2 L) c) x = c :=
  (DotH1R2.contRep_unique hL (constDotH1Edge (edgeR2 L) c) continuousOn_const
    (constDotH1Edge_coeFn (edgeR2 L) c) hx).symm
private def constDotH1GraphPos {L : ℝ} (hL : 0 < L) : ℂ →ₗ[ℂ] DotH1Graph L where
  toFun := fun c ↦ DotH1Graph.mk (constDotH1Edge edgeR1 c) (constDotH1Edge (edgeR2 L) c)
    (by
      rw [DotH1R2.traceZero_apply]
      exact (constR1_trace c).trans (constR2_contRep hL c (left_mem_Icc.2 hL.le)).symm)
    (by
      rw [DotH1R2.traceL_apply]
      exact (constR1_trace c).trans (constR2_contRep hL c (right_mem_Icc.2 hL.le)).symm)
  map_add' _ _ := DotH1Graph.ext (map_add ..) (map_add ..)
  map_smul' _ _ := DotH1Graph.ext (map_smul ..) (map_smul ..)
/-- Constant embedding $\mathcal{P}_0 \hookrightarrow \dot{H}^1(\mathcal{R})$. -/
def constDotH1Graph (L : ℝ) : ℂ →ₗ[ℂ] DotH1Graph L :=
  if hL : 0 < L then constDotH1GraphPos hL else 0
theorem constDotH1Graph_trace {L : ℝ} (hL : 0 < L) (c : ℂ) :
    (constDotH1Graph L c).trace = c := by
  rw [constDotH1Graph]; split_ifs
  simp only [constDotH1GraphPos, LinearMap.coe_mk, AddHom.coe_mk, DotH1Graph.trace_mk]
  exact constR1_trace c
theorem constDotH1Graph_edge1_coeFn {L : ℝ} (hL : 0 < L) (c : ℂ) :
    ((constDotH1Graph L c).edge1.1 : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] fun _ ↦ c := by
  rw [constDotH1Graph]; split_ifs
  simp only [constDotH1GraphPos, LinearMap.coe_mk, AddHom.coe_mk, DotH1Graph.edge1_mk]
  exact coe_edgeR1 ▸ constDotH1Edge_coeFn edgeR1 c
theorem constDotH1Graph_edge2_coeFn {L : ℝ} (hL : 0 < L) (c : ℂ) :
    ((constDotH1Graph L c).edge2.1 : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)] fun _ ↦ c := by
  rw [constDotH1Graph]; split_ifs
  simp only [constDotH1GraphPos, LinearMap.coe_mk, AddHom.coe_mk, DotH1Graph.edge2_mk]
  exact coe_edgeR2 L ▸ constDotH1Edge_coeFn (edgeR2 L) c
/-- Submodule of global constants $\mathcal{P}_0 \subset \dot{H}^1(\mathcal{R})$. -/
def graphConstSubmodule (L : ℝ) : Submodule ℂ (DotH1Graph L) :=
  LinearMap.range (constDotH1Graph L)
theorem graphConstSubmodule_le_ker (L : ℝ) :
    graphConstSubmodule L ≤ LinearMap.ker (DotH1Graph.derivLM L) := by
  rintro _ ⟨c, rfl⟩; refine LinearMap.mem_ker.2 (L2Graph.ext ?_ ?_)
  · rw [DotH1Graph.derivLM_edge1, constDotH1Graph]; split_ifs
    · simp only [constDotH1GraphPos, LinearMap.coe_mk, AddHom.coe_mk, DotH1Graph.edge1_mk]
      exact constDotH1Edge_deriv edgeR1 c
    · simp only [LinearMap.zero_apply, DotH1Graph.edge1_zero, EdgeDotHm.deriv_zero]; rfl
  · rw [DotH1Graph.derivLM_edge2, constDotH1Graph]; split_ifs
    · simp only [constDotH1GraphPos, LinearMap.coe_mk, AddHom.coe_mk, DotH1Graph.edge2_mk]
      exact constDotH1Edge_deriv (edgeR2 L) c
    · simp only [LinearMap.zero_apply, DotH1Graph.edge2_zero, EdgeDotHm.deriv_zero]; rfl

private theorem int_Ioo_L2R2 {L : ℝ} (hL : 0 < L) (f : L2R2 L) :
    ∫ t in (0 : ℝ)..L, f t = ∫ t in Ioo 0 L, f t := by
  rw [integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
private def edge2IntegralL2 (L : ℝ) : L2R2 L →L[ℂ] ℂ := if hL : 0 < L then
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ t in (0 : ℝ)..L, f t
      map_add' := fun f g ↦ by
        simp only [int_Ioo_L2R2 hL]
        have hf := (Lp.memLp f).integrableOn_of_subset one_le_two Subset.rfl (by simp)
        have hg := (Lp.memLp g).integrableOn_of_subset one_le_two Subset.rfl (by simp)
        rw [← integral_add hf hg]
        exact MeasureTheory.integral_congr_ae ((Lp.coeFn_add f g).mono fun _ h ↦ h)
      map_smul' := fun c f ↦ by
        simp only [int_Ioo_L2R2 hL, RingHom.id_apply, ← MeasureTheory.integral_smul]
        exact MeasureTheory.integral_congr_ae ((Lp.coeFn_smul c f).mono fun _ h ↦ h) }
    (Real.sqrt L) fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [int_Ioo_L2R2 hL]
      have hsq : (∫ t in Ioo 0 L, ‖f t‖) ^ 2 ≤ volume.real (Ioo 0 L) * ∫ t in Ioo 0 L,
          ‖f t‖ ^ 2 := TauCeti.MeasureTheory.sq_setIntegral_le_measureReal_mul_setIntegral_sq
        _ (Ioo 0 L) (by simp) (Lp.memLp f).norm.integrable_sq
      have hv : volume.real (Ioo 0 L) = L := by simp [Measure.real, hL.le]
      have hle : ∫ t in Ioo 0 L, ‖f t‖ ^ 2 ≤ ‖f‖ ^ 2 :=
        Lp.setIntegral_norm_sq_le_norm_sq f (coe_edgeR2 L).ge
      have hsq2 : (∫ t in Ioo 0 L, ‖f t‖) ^ 2 ≤ L * ‖f‖ ^ 2 := by
        calc
          (∫ t in Ioo 0 L, ‖f t‖) ^ 2 ≤ volume.real (Ioo 0 L) * ∫ t in Ioo 0 L, ‖f t‖ ^ 2 := hsq
          _ = L * ∫ t in Ioo 0 L, ‖f t‖ ^ 2 := by rw [hv]
          _ ≤ L * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_left hle hL.le
      exact (MeasureTheory.norm_integral_le_integral_norm _).trans <|
        (Real.le_sqrt_of_sq_le hsq2).trans_eq
          (by rw [Real.sqrt_mul hL.le, Real.sqrt_sq (norm_nonneg f)])
  else 0
private def zeroMeanFunctional (L : ℝ) : L2Graph L →L[ℂ] ℂ :=
  (edge2IntegralL2 L).comp (L2Graph.edge2L L)
/-- Zero-mean $L^2$ edge submodule $\{(g_1, g_2) \in L^2(\mathcal{R}) : \int_0^L g_2 = 0\}$. -/
def zeroMeanL2GraphSubmodule (L : ℝ) : Submodule ℂ (L2Graph L) :=
  (zeroMeanFunctional L).ker
theorem mem_zeroMeanL2GraphSubmodule_iff {L : ℝ} (hL : 0 < L) {g : L2Graph L} :
    g ∈ zeroMeanL2GraphSubmodule L ↔ ∫ t in (0 : ℝ)..L, g.edge2 t = 0 := by
  change zeroMeanFunctional L g = 0 ↔ _
  simp only [zeroMeanFunctional, ContinuousLinearMap.comp_apply, L2Graph.edge2L_apply]
  rw [edge2IntegralL2]; split_ifs
  rfl
theorem isClosed_zeroMeanL2GraphSubmodule (L : ℝ) :
    IsClosed (zeroMeanL2GraphSubmodule L : Set (L2Graph L)) :=
  (zeroMeanFunctional L).isClosed_ker
instance instCompleteSpaceZeroMeanL2GraphSubmodule (L : ℝ) :
    CompleteSpace (zeroMeanL2GraphSubmodule L) :=
  (isClosed_zeroMeanL2GraphSubmodule L).completeSpace_coe

private theorem integral_zero_of_eq_zero {S : Set ℝ} {f : Lp ℂ 2 (volume.restrict S)}
    (hf : f = 0) {x : ℝ} (hx0 : 0 ≤ x) (hsub : Ioc 0 x ⊆ S) : ∫ t in (0 : ℝ)..x, f t = 0 := by
  rw [integral_of_le hx0]
  refine integral_eq_zero_of_ae (ae_restrict_of_ae_restrict_of_subset hsub ?_)
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict S)] with t ht
  change f t = 0; rw [hf]; exact ht
theorem ker_derivLM_eq_graphConstSubmodule {L : ℝ} (hL : 0 < L) :
    LinearMap.ker (DotH1Graph.derivLM L) = graphConstSubmodule L := by
  refine le_antisymm ?_ (graphConstSubmodule_le_ker L)
  intro f hf; rw [LinearMap.mem_ker] at hf
  have h1d : f.edge1.deriv = 0 := congrArg L2Graph.edge1 hf
  have h2d : f.edge2.deriv = 0 := congrArg L2Graph.edge2 hf
  refine ⟨f.trace, DotH1Graph.ext (EdgeDotHm.ext (AEEqFun.ext ?_))
    (EdgeDotHm.ext (AEEqFun.ext ?_))⟩
  · refine (constDotH1Graph_edge1_coeFn hL f.trace).trans ?_
    filter_upwards [f.edge1.ae_eq_contRep, ae_restrict_mem isOpen_Ioi.measurableSet] with x hrep hx
    have hi : ∫ t in (0 : ℝ)..x, f.edge1.deriv t = 0 :=
      integral_zero_of_eq_zero h1d hx.le Ioc_subset_Ioi_self
    have hsub := f.edge1.contRep_sub_contRep le_rfl hx.le
    rw [hi, sub_eq_zero, ← DotH1R1.traceZero_apply] at hsub
    exact hrep.symm ▸ hsub.symm
  · refine (constDotH1Graph_edge2_coeFn hL f.trace).trans ?_
    filter_upwards [f.edge2.ae_eq_contRep hL, ae_restrict_mem isOpen_Ioo.measurableSet] with x
      hrep hx
    have hi : ∫ t in (0 : ℝ)..x, f.edge2.deriv t = 0 :=
      integral_zero_of_eq_zero h2d hx.1.le (Ioc_subset_Ioo_right hx.2)
    have hsub := f.edge2.contRep_sub_contRep hL (left_mem_Icc.2 hL.le) (Ioo_subset_Icc_self hx)
    rw [hi, sub_eq_zero, ← DotH1R2.traceZero_apply, ← f.trace_eq_edge2_traceZero] at hsub
    exact hrep.symm ▸ hsub.symm
theorem range_derivLM_eq_zeroMeanL2GraphSubmodule {L : ℝ} (hL : 0 < L) :
    LinearMap.range (DotH1Graph.derivLM L) = zeroMeanL2GraphSubmodule L := by
  ext g; rw [LinearMap.mem_range, mem_zeroMeanL2GraphSubmodule_iff hL]; constructor
  · rintro ⟨f, rfl⟩
    change ∫ t in (0 : ℝ)..L, f.edge2.deriv t = 0
    rw [← f.edge2.traceL_sub_traceZero hL, ← f.trace_eq_edge2_traceL,
      ← f.trace_eq_edge2_traceZero, sub_self]
  · intro hg
    obtain ⟨v₁, hv₁'⟩ := surjective_topDerivLM edgeR1 1 g.edge1
    obtain ⟨v₂, hv₂'⟩ := surjective_topDerivLM (edgeR2 L) 1 g.edge2
    have hv₁ : v₁.deriv = g.edge1 := (topDerivLM_one_eq_deriv v₁).symm.trans hv₁'
    have hv₂ : v₂.deriv = g.edge2 := (topDerivLM_one_eq_deriv v₂).symm.trans hv₂'
    let u₁ : DotH1R1 := v₁ - constDotH1Edge edgeR1 (DotH1R1.traceZero v₁)
    let u₂ : DotH1R2 L := v₂ - constDotH1Edge (edgeR2 L) (DotH1R2.traceZero L v₂)
    have hu₁0 : DotH1R1.traceZero u₁ = 0 := by
      dsimp only [u₁]; rw [map_sub, constR1_trace, sub_self]
    have hu₂0 : DotH1R2.traceZero L u₂ = 0 := by
      dsimp only [u₂]; rw [map_sub, DotH1R2.traceZero_apply, DotH1R2.traceZero_apply,
        constR2_contRep hL _ (left_mem_Icc.2 hL.le), sub_self]
    have hu₂d : u₂.deriv = g.edge2 := by
      dsimp only [u₂]; rw [EdgeDotHm.deriv_sub, constDotH1Edge_deriv, sub_zero, hv₂]
    have hu₂L : DotH1R2.traceL L u₂ = 0 := by
      have hs := u₂.traceL_sub_traceZero hL
      rw [hu₂0, sub_zero, hu₂d] at hs; exact hs.trans hg
    have hu₁d : u₁.deriv = g.edge1 := by
      dsimp only [u₁]; rw [EdgeDotHm.deriv_sub, constDotH1Edge_deriv, sub_zero, hv₁]
    refine ⟨DotH1Graph.mk u₁ u₂ (hu₁0.trans hu₂0.symm) (hu₁0.trans hu₂L.symm),
      L2Graph.ext hu₁d hu₂d⟩

/-! ### 3. Quotient Space $\widehat{H}^1(\mathcal{R}) = \dot{H}^1(\mathcal{R}) / \mathcal{P}_0$ -/

/-- Quotient space $\widehat{H}^1(\mathcal{R}) = \dot{H}^1(\mathcal{R}) / \mathcal{P}_0$. -/
abbrev HatH1Graph (L : ℝ) : Type := DotH1Graph L ⧸ graphConstSubmodule L
instance instAddCommGroupHatH1Graph (L : ℝ) : AddCommGroup (HatH1Graph L) :=
  inferInstanceAs (AddCommGroup (DotH1Graph L ⧸ graphConstSubmodule L))
instance instModuleHatH1Graph (L : ℝ) : Module ℂ (HatH1Graph L) :=
  inferInstanceAs (Module ℂ (DotH1Graph L ⧸ graphConstSubmodule L))

namespace HatH1Graph
/-- Quotient projection $\dot{H}^1(\mathcal{R}) \to \widehat{H}^1(\mathcal{R})$. -/
def mk (L : ℝ) : DotH1Graph L →ₗ[ℂ] HatH1Graph L := (graphConstSubmodule L).mkQ
/-- Induced derivative map $\widehat{H}^1(\mathcal{R}) \to L^2(\mathcal{R})$. -/
def derivLM (L : ℝ) : HatH1Graph L →ₗ[ℂ] L2Graph L :=
  (graphConstSubmodule L).liftQ (DotH1Graph.derivLM L) (graphConstSubmodule_le_ker L)
@[simp] theorem derivLM_mk {L : ℝ} (f : DotH1Graph L) :
    derivLM L (mk L f) = DotH1Graph.derivLM L f := by rfl
/-- Linear isomorphism $\widehat{H}^1(\mathcal{R}) \simeq \{(g_1, g_2) : \int_0^L g_2 = 0\}$. -/
def derivEquiv {L : ℝ} (hL : 0 < L) : HatH1Graph L ≃ₗ[ℂ] zeroMeanL2GraphSubmodule L :=
  let d : DotH1Graph L →ₗ[ℂ] zeroMeanL2GraphSubmodule L :=
    (DotH1Graph.derivLM L).codRestrict (zeroMeanL2GraphSubmodule L) fun f ↦
      range_derivLM_eq_zeroMeanL2GraphSubmodule hL ▸ LinearMap.mem_range_self _ f
  have hker : LinearMap.ker d = graphConstSubmodule L := by
    rw [LinearMap.ker_codRestrict, ker_derivLM_eq_graphConstSubmodule hL]
  have hsurj : Function.Surjective d := by
    rintro ⟨g, hg⟩
    obtain ⟨f, hf⟩ := range_derivLM_eq_zeroMeanL2GraphSubmodule hL ▸ hg
    exact ⟨f, Subtype.ext hf⟩
  (Submodule.quotEquivOfEq _ _ hker.symm).trans (d.quotKerEquivOfSurjective hsurj)
@[simp] theorem coe_derivEquiv_apply {L : ℝ} (hL : 0 < L) (q : HatH1Graph L) :
    ((derivEquiv hL q : zeroMeanL2GraphSubmodule L) : L2Graph L) = derivLM L q := by
  induction q using Submodule.Quotient.induction_on; rfl
end HatH1Graph

section
variable (L : ℝ) [Fact (0 < L)]
/-- Inner product core on $\widehat{H}^1(\mathcal{R})$ induced by $f'$. -/
@[expose, instance_reducible] def hatH1GraphCore : InnerProductSpace.Core ℂ (HatH1Graph L) where
  inner x y := ⟪HatH1Graph.derivLM L x, HatH1Graph.derivLM L y⟫_ℂ
  conj_inner_symm _ _ := inner_conj_symm _ _
  re_inner_nonneg _ := inner_self_nonneg
  add_left _ _ _ := by rw [map_add, inner_add_left]
  smul_left _ _ _ := by rw [map_smul, inner_smul_left]
  definite x hx := (HatH1Graph.derivEquiv (Fact.out : 0 < L)).injective <| Subtype.ext <| by
    simpa using inner_self_eq_zero.1 hx
instance instNormedAddCommGroupHatH1Graph : NormedAddCommGroup (HatH1Graph L) :=
  (hatH1GraphCore L).toNormedAddCommGroup
instance instInnerProductSpaceHatH1Graph : InnerProductSpace ℂ (HatH1Graph L) :=
  InnerProductSpace.ofCore (hatH1GraphCore L).toCore
/-- Linear isometry equivalence $\widehat{H}^1(\mathcal{R}) \simeq_{\mathrm{li}} L^2_0$. -/
def HatH1Graph.derivLIE : HatH1Graph L ≃ₗᵢ[ℂ] zeroMeanL2GraphSubmodule L :=
  { HatH1Graph.derivEquiv (Fact.out : 0 < L) with
    norm_map' q := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), Submodule.coe_inner,
        HatH1Graph.coe_derivEquiv_apply]; rfl }
@[simp] theorem HatH1Graph.derivLIE_apply (q : HatH1Graph L) :
    ((HatH1Graph.derivLIE L q : zeroMeanL2GraphSubmodule L) : L2Graph L) = HatH1Graph.derivLM L q :=
  HatH1Graph.coe_derivEquiv_apply (Fact.out : 0 < L) q
instance instCompleteSpaceHatH1Graph : CompleteSpace (HatH1Graph L) :=
  (completeSpace_congr (e := (HatH1Graph.derivLIE L).toEquiv)
    (HatH1Graph.derivLIE L).isometry.isUniformEmbedding).2 inferInstance
end

namespace HatH1Graph
section
variable {L : ℝ} [Fact (0 < L)]
theorem inner_eq (x y : HatH1Graph L) :
    ⟪x, y⟫_ℂ = ⟪derivLM L x, derivLM L y⟫_ℂ := by rfl
@[simp] theorem inner_mk_mk (f g : DotH1Graph L) :
    ⟪mk L f, mk L g⟫_ℂ = ⟪DotH1Graph.derivLM L f, DotH1Graph.derivLM L g⟫_ℂ := by rfl
@[simp] theorem norm_mk (f : DotH1Graph L) : ‖mk L f‖ = ‖DotH1Graph.derivLM L f‖ :=
  ((derivLIE L).norm_map (mk L f)).symm
theorem norm_sq_mk (f : DotH1Graph L) :
    ‖mk L f‖ ^ 2 = ‖f.edge1.deriv‖ ^ 2 + ‖f.edge2.deriv‖ ^ 2 := by
  rw [norm_mk, L2Graph.norm_sq_eq]; rfl
end

private def traceLM (L : ℝ) : DotH1Graph L →ₗ[ℂ] ℂ :=
  DotH1R1.traceZero.comp
    ((LinearMap.fst ℂ DotH1R1 (DotH1R2 L)).comp (dotH1GraphSubmodule L).subtype)
private def repZeroLM (L : ℝ) : DotH1Graph L →ₗ[ℂ] DotH1Graph L :=
  LinearMap.id - (constDotH1Graph L).comp (traceLM L)
/-- Canonical representative in $\dot{H}^1(\mathcal{R})$ vanishing at the vertex ($u(0) = 0$). -/
def repZeroAtOrigin {L : ℝ} (hL : 0 < L) : HatH1Graph L →ₗ[ℂ] DotH1Graph L :=
  (graphConstSubmodule L).liftQ (repZeroLM L) fun _ ⟨c, hc⟩ ↦ LinearMap.mem_ker.2 <| by
    subst hc
    rw [repZeroLM, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      show traceLM L (constDotH1Graph L c) = c from constDotH1Graph_trace hL c, sub_self]
@[simp] theorem mk_repZeroAtOrigin {L : ℝ} (hL : 0 < L) (q : HatH1Graph L) :
    mk L (repZeroAtOrigin hL q) = q := by
  induction q using Submodule.Quotient.induction_on with | _ f =>
  change mk L (f - constDotH1Graph L f.trace) = mk L f
  have hmem : constDotH1Graph L f.trace ∈ graphConstSubmodule L :=
    LinearMap.mem_range.2 ⟨f.trace, rfl⟩
  rw [map_sub, show mk L (constDotH1Graph L f.trace) = 0 from
    (Submodule.Quotient.mk_eq_zero _).2 hmem, sub_zero]
@[simp] theorem repZeroAtOrigin_trace {L : ℝ} (hL : 0 < L) (q : HatH1Graph L) :
    (repZeroAtOrigin hL q).trace = 0 := by
  induction q using Submodule.Quotient.induction_on with | _ f =>
  change (f - constDotH1Graph L f.trace).trace = 0
  rw [DotH1Graph.trace_sub, constDotH1Graph_trace hL, sub_self]
@[simp] theorem derivLM_repZeroAtOrigin {L : ℝ} (hL : 0 < L) (q : HatH1Graph L) :
    DotH1Graph.derivLM L (repZeroAtOrigin hL q) = derivLM L q := by
  have h : mk L (repZeroAtOrigin hL q) = q := mk_repZeroAtOrigin hL q
  simpa only [derivLM_mk] using congrArg (derivLM L) h
/-- Canonical representative in $\dot{H}^1(\mathcal{R})$ with vertex value $u(0) = c$. -/
def repWithTrace {L : ℝ} (hL : 0 < L) (c : ℂ) (q : HatH1Graph L) : DotH1Graph L :=
  repZeroAtOrigin hL q + constDotH1Graph L c
@[simp] theorem mk_repWithTrace {L : ℝ} (hL : 0 < L) (c : ℂ) (q : HatH1Graph L) :
    mk L (repWithTrace hL c q) = q := by
  have hmem : constDotH1Graph L c ∈ graphConstSubmodule L := LinearMap.mem_range.2 ⟨c, rfl⟩
  rw [repWithTrace, map_add, mk_repZeroAtOrigin,
    show mk L (constDotH1Graph L c) = 0 from (Submodule.Quotient.mk_eq_zero _).2 hmem, add_zero]
@[simp] theorem repWithTrace_trace {L : ℝ} (hL : 0 < L) (c : ℂ) (q : HatH1Graph L) :
    (repWithTrace hL c q).trace = c := by
  simp [repWithTrace, constDotH1Graph_trace hL]
end HatH1Graph

/-! ### 4. Inhomogeneous Graph Space $H^1(\mathcal{R})$, Dual $H^{-1}(\mathcal{R})$, Energy Space -/

private theorem h1r1_t0_zero : (0 : H1R1).traceZero = 0 := by
  change DotH1R1.traceZero (H1R1.toDotH1 0) = 0; rw [map_zero, map_zero]
private theorem h1r1_t0_add (a b : H1R1) : (a + b).traceZero = a.traceZero + b.traceZero := by
  change DotH1R1.traceZero (H1R1.toDotH1 (a + b)) = _; rw [map_add, map_add]; rfl
private theorem h1r1_t0_neg (a : H1R1) : (-a).traceZero = -a.traceZero := by
  change DotH1R1.traceZero (H1R1.toDotH1 (-a)) = _; rw [map_neg, map_neg]; rfl
private theorem h1r1_t0_sub (a b : H1R1) : (a - b).traceZero = a.traceZero - b.traceZero := by
  change DotH1R1.traceZero (H1R1.toDotH1 (a - b)) = _; rw [map_sub, map_sub]; rfl
private theorem h1r1_t0_smul (c : ℂ) (a : H1R1) : (c • a).traceZero = c • a.traceZero := by
  change DotH1R1.traceZero (H1R1.toDotH1 (c • a)) = _; rw [map_smul, map_smul]; rfl
private theorem h1r2_t0_zero (L : ℝ) : (0 : H1R2 L).traceZero = 0 := by
  change DotH1R2.traceZero L (H1R2.toDotH1 L 0) = 0; rw [map_zero, map_zero]
private theorem h1r2_t0_add {L : ℝ} (a b : H1R2 L) :
    (a + b).traceZero = a.traceZero + b.traceZero := by
  change DotH1R2.traceZero L (H1R2.toDotH1 L (a + b)) = _; rw [map_add, map_add]; rfl
private theorem h1r2_t0_smul {L : ℝ} (c : ℂ) (a : H1R2 L) :
    (c • a).traceZero = c • a.traceZero := by
  change DotH1R2.traceZero L (H1R2.toDotH1 L (c • a)) = _; rw [map_smul, map_smul]; rfl
private theorem h1r2_tL_zero (L : ℝ) : (0 : H1R2 L).traceL = 0 := by
  change DotH1R2.traceL L (H1R2.toDotH1 L 0) = 0; rw [map_zero, map_zero]
private theorem h1r2_tL_add {L : ℝ} (a b : H1R2 L) :
    (a + b).traceL = a.traceL + b.traceL := by
  change DotH1R2.traceL L (H1R2.toDotH1 L (a + b)) = _; rw [map_add, map_add]; rfl
private theorem h1r2_tL_smul {L : ℝ} (c : ℂ) (a : H1R2 L) :
    (c • a).traceL = c • a.traceL := by
  change DotH1R2.traceL L (H1R2.toDotH1 L (c • a)) = _; rw [map_smul, map_smul]; rfl

/-- Submodule defining $H^1(\mathcal{R})$. -/ def h1GraphSubmodule (L : ℝ) :
    Submodule ℂ (WithLp 2 (H1R1 × H1R2 L)) where
  carrier := { f | (WithLp.ofLp f).1.traceZero = (WithLp.ofLp f).2.traceZero ∧
    (WithLp.ofLp f).1.traceZero = (WithLp.ofLp f).2.traceL }
  zero_mem' := ⟨by simp only [WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero, h1r1_t0_zero,
      h1r2_t0_zero],
    by simp only [WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero, h1r1_t0_zero, h1r2_tL_zero]⟩
  add_mem' := fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ↦
    ⟨by simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, h1r1_t0_add, h1r2_t0_add, a₁, b₁],
     by simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, h1r1_t0_add, h1r2_tL_add, a₂, b₂]⟩
  smul_mem' c := fun ⟨a₁, a₂⟩ ↦
    ⟨by simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, h1r1_t0_smul, h1r2_t0_smul, a₁],
     by simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, h1r1_t0_smul, h1r2_tL_smul, a₂]⟩
/-- Sobolev space $H^1(\mathcal{R})$. -/ abbrev H1Graph (L : ℝ) : Type := h1GraphSubmodule L
instance instNormedAddCommGroupH1Graph (L : ℝ) : NormedAddCommGroup (H1Graph L) :=
  inferInstanceAs (NormedAddCommGroup (h1GraphSubmodule L))
instance instInnerProductSpaceH1Graph (L : ℝ) : InnerProductSpace ℂ (H1Graph L) :=
  inferInstanceAs (InnerProductSpace ℂ (h1GraphSubmodule L))
theorem isClosed_h1GraphSubmodule {L : ℝ} (hL : 0 < L) :
    IsClosed (h1GraphSubmodule L : Set (WithLp 2 (H1R1 × H1R2 L))) := by
  let t1 : WithLp 2 (H1R1 × H1R2 L) →L[ℂ] ℂ :=
    H1R1.traceZeroL.comp (WithLp.fstL 2 ℂ H1R1 (H1R2 L)) -
      (H1R2.traceZeroL hL).comp (WithLp.sndL 2 ℂ H1R1 (H1R2 L))
  let t2 : WithLp 2 (H1R1 × H1R2 L) →L[ℂ] ℂ :=
    H1R1.traceZeroL.comp (WithLp.fstL 2 ℂ H1R1 (H1R2 L)) -
      (H1R2.traceLL hL).comp (WithLp.sndL 2 ℂ H1R1 (H1R2 L))
  have heq : (h1GraphSubmodule L : Set (WithLp 2 (H1R1 × H1R2 L))) =
      (t1.ker : Set _) ∩ (t2.ker : Set _) := by
    ext f; simp [t1, t2, h1GraphSubmodule, sub_eq_zero]
  exact heq ▸ t1.isClosed_ker.inter t2.isClosed_ker
instance instCompleteSpaceH1Graph (L : ℝ) [Fact (0 < L)] : CompleteSpace (H1Graph L) :=
  (isClosed_h1GraphSubmodule (Fact.out : 0 < L)).completeSpace_coe

namespace H1Graph
variable {L : ℝ}
/-- Component on $R_1$. -/ def edge1 (f : H1Graph L) : H1R1 := (WithLp.ofLp f.1).1
/-- Component on $R_2$. -/ def edge2 (f : H1Graph L) : H1R2 L := (WithLp.ofLp f.1).2
/-- Assemble $H^1(\mathcal{R})$ from vertex-compatible edge components. -/
def mk (f₁ : H1R1) (f₂ : H1R2 L) (h0 : f₁.traceZero = f₂.traceZero)
    (hL : f₁.traceZero = f₂.traceL) : H1Graph L := ⟨WithLp.toLp 2 (f₁, f₂), And.intro h0 hL⟩
/-- Common vertex trace $f(0)$. -/ def trace (f : H1Graph L) : ℂ := f.edge1.traceZero
theorem trace_eq_edge1_traceZero (f : H1Graph L) : f.trace = f.edge1.traceZero := by rfl
theorem trace_eq_edge2_traceZero (f : H1Graph L) : f.trace = f.edge2.traceZero := f.2.1
theorem trace_eq_edge2_traceL (f : H1Graph L) : f.trace = f.edge2.traceL := f.2.2
@[ext] theorem ext {f g : H1Graph L} (h₁ : f.edge1 = g.edge1) (h₂ : f.edge2 = g.edge2) :
    f = g := Subtype.ext <| WithLp.ofLp_injective 2 <| Prod.ext h₁ h₂
@[simp] theorem edge1_mk (f₁ f₂ h0 hL) : (mk (L := L) f₁ f₂ h0 hL).edge1 = f₁ := by rfl
@[simp] theorem edge2_mk (f₁ f₂ h0 hL) : (mk (L := L) f₁ f₂ h0 hL).edge2 = f₂ := by rfl
@[simp] theorem trace_mk (f₁ f₂ h0 hL) : (mk (L := L) f₁ f₂ h0 hL).trace = f₁.traceZero := by rfl
@[simp] theorem edge1_zero : (0 : H1Graph L).edge1 = 0 := by rfl
@[simp] theorem edge2_zero : (0 : H1Graph L).edge2 = 0 := by rfl
@[simp] theorem edge1_add (f g : H1Graph L) : (f + g).edge1 = f.edge1 + g.edge1 := by rfl
@[simp] theorem edge2_add (f g : H1Graph L) : (f + g).edge2 = f.edge2 + g.edge2 := by rfl
@[simp] theorem edge1_sub (f g : H1Graph L) : (f - g).edge1 = f.edge1 - g.edge1 := by rfl
@[simp] theorem edge2_sub (f g : H1Graph L) : (f - g).edge2 = f.edge2 - g.edge2 := by rfl
@[simp] theorem edge1_neg (f : H1Graph L) : (-f).edge1 = -f.edge1 := by rfl
@[simp] theorem edge2_neg (f : H1Graph L) : (-f).edge2 = -f.edge2 := by rfl
@[simp] theorem edge1_smul (c : ℂ) (f : H1Graph L) : (c • f).edge1 = c • f.edge1 := by rfl
@[simp] theorem edge2_smul (c : ℂ) (f : H1Graph L) : (c • f).edge2 = c • f.edge2 := by rfl
@[simp] theorem trace_zero : (0 : H1Graph L).trace = 0 := by
  simp only [trace, edge1_zero, h1r1_t0_zero]
@[simp] theorem trace_add (f g : H1Graph L) : (f + g).trace = f.trace + g.trace := by
  simp only [trace, edge1_add, h1r1_t0_add]
@[simp] theorem trace_sub (f g : H1Graph L) : (f - g).trace = f.trace - g.trace := by
  simp only [trace, edge1_sub, h1r1_t0_sub]
@[simp] theorem trace_neg (f : H1Graph L) : (-f).trace = -f.trace := by
  simp only [trace, edge1_neg, h1r1_t0_neg]
@[simp] theorem trace_smul (c : ℂ) (f : H1Graph L) : (c • f).trace = c • f.trace := by
  simp only [trace, edge1_smul, h1r1_t0_smul]
theorem inner_eq (f g : H1Graph L) : ⟪f, g⟫_ℂ = ⟪f.edge1.deriv, g.edge1.deriv⟫_ℂ +
    ⟪f.edge1.val, g.edge1.val⟫_ℂ + ⟪f.edge2.deriv, g.edge2.deriv⟫_ℂ +
    ⟪f.edge2.val, g.edge2.val⟫_ℂ := by
  change ⟪f.1, g.1⟫_ℂ = _
  rw [WithLp.prod_inner_apply, EdgeHm.inner_one_eq, EdgeHm.inner_one_eq]
  change ⟪f.edge1.val, g.edge1.val⟫_ℂ + ⟪f.edge1.deriv, g.edge1.deriv⟫_ℂ +
    (⟪f.edge2.val, g.edge2.val⟫_ℂ + ⟪f.edge2.deriv, g.edge2.deriv⟫_ℂ) = _
  ring
private theorem norm_sq_edges (f : H1Graph L) : ‖f‖ ^ 2 = ‖f.edge1‖ ^ 2 + ‖f.edge2‖ ^ 2 := by
  have he : ⟪f.1, f.1⟫_ℂ = ⟪f.edge1, f.edge1⟫_ℂ + ⟪f.edge2, f.edge2⟫_ℂ :=
    WithLp.prod_inner_apply f.1 f.1
  simpa [norm_sq_eq_re_inner (𝕜 := ℂ), Complex.add_re] using congrArg Complex.re he
/-- Continuous embedding $H^1(\mathcal{R}) \hookrightarrow L^2(\mathcal{R})$. -/
def toL2L (L : ℝ) : H1Graph L →L[ℂ] L2Graph L := LinearMap.mkContinuous
  { toFun := fun f ↦ L2Graph.mk f.edge1.val f.edge2.val
    map_add' := fun _ _ ↦ L2Graph.ext (EdgeHm.val_add _ _) (EdgeHm.val_add _ _)
    map_smul' := fun _ _ ↦ L2Graph.ext (EdgeHm.val_smul _ _) (EdgeHm.val_smul _ _) } 1 fun f ↦ by
  simp only [one_mul, LinearMap.coe_mk, AddHom.coe_mk]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h1 := norm_sq_edges f; have h2 := f.edge1.norm_sq_one_eq; have h3 := f.edge2.norm_sq_one_eq
  rw [L2Graph.norm_sq_eq]; change ‖f.edge1.val‖ ^ 2 + ‖f.edge2.val‖ ^ 2 ≤ ‖f‖ ^ 2
  linarith [sq_nonneg ‖f.edge1.deriv‖, sq_nonneg ‖f.edge2.deriv‖]
/-- Continuous derivative map $H^1(\mathcal{R}) \to L^2(\mathcal{R})$. -/
def derivL2L (L : ℝ) : H1Graph L →L[ℂ] L2Graph L := LinearMap.mkContinuous
  { toFun := fun f ↦ L2Graph.mk f.edge1.deriv f.edge2.deriv
    map_add' := fun _ _ ↦ L2Graph.ext (EdgeHm.deriv_add _ _) (EdgeHm.deriv_add _ _)
    map_smul' := fun _ _ ↦ L2Graph.ext (EdgeHm.deriv_smul _ _) (EdgeHm.deriv_smul _ _) }
  1 fun f ↦ by
  simp only [one_mul, LinearMap.coe_mk, AddHom.coe_mk]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h1 := norm_sq_edges f; have h2 := f.edge1.norm_sq_one_eq; have h3 := f.edge2.norm_sq_one_eq
  rw [L2Graph.norm_sq_eq]; change ‖f.edge1.deriv‖ ^ 2 + ‖f.edge2.deriv‖ ^ 2 ≤ ‖f‖ ^ 2
  linarith [sq_nonneg ‖f.edge1.val‖, sq_nonneg ‖f.edge2.val‖]
@[simp] theorem toL2L_edge1 (f : H1Graph L) : (toL2L L f).edge1 = f.edge1.val := by
  rw [toL2L, LinearMap.mkContinuous_apply]; rfl
@[simp] theorem toL2L_edge2 (f : H1Graph L) : (toL2L L f).edge2 = f.edge2.val := by
  rw [toL2L, LinearMap.mkContinuous_apply]; rfl
@[simp] theorem derivL2L_edge1 (f : H1Graph L) : (derivL2L L f).edge1 = f.edge1.deriv := by
  rw [derivL2L, LinearMap.mkContinuous_apply]; rfl
@[simp] theorem derivL2L_edge2 (f : H1Graph L) : (derivL2L L f).edge2 = f.edge2.deriv := by
  rw [derivL2L, LinearMap.mkContinuous_apply]; rfl
theorem norm_sq_eq (f : H1Graph L) : ‖f‖ ^ 2 = ‖derivL2L L f‖ ^ 2 + ‖toL2L L f‖ ^ 2 := by
  have h1 := norm_sq_edges f
  rw [h1, f.edge1.norm_sq_one_eq, f.edge2.norm_sq_one_eq, L2Graph.norm_sq_eq, L2Graph.norm_sq_eq]
  change ‖f.edge1.val‖ ^ 2 + ‖f.edge1.deriv‖ ^ 2 + (‖f.edge2.val‖ ^ 2 + ‖f.edge2.deriv‖ ^ 2) =
    ‖f.edge1.deriv‖ ^ 2 + ‖f.edge2.deriv‖ ^ 2 + (‖f.edge1.val‖ ^ 2 + ‖f.edge2.val‖ ^ 2)
  ring
/-- Continuous vertex trace $f \mapsto f(0)$ on $H^1(\mathcal{R})$. -/
def traceL (L : ℝ) : H1Graph L →L[ℂ] ℂ :=
  H1R1.traceZeroL.comp ((WithLp.fstL 2 ℂ H1R1 (H1R2 L)).comp (h1GraphSubmodule L).subtypeL)
@[simp] theorem traceL_apply (f : H1Graph L) : traceL L f = f.trace := by
  change H1R1.traceZeroL f.edge1 = f.trace; exact H1R1.traceZeroL_apply f.edge1
/-- Inclusion $H^1(\mathcal{R}) \hookrightarrow \dot{H}^1(\mathcal{R})$. -/
def toDotH1LM (L : ℝ) : H1Graph L →ₗ[ℂ] DotH1Graph L where
  toFun f := DotH1Graph.mk (H1R1.toDotH1 f.edge1) (H1R2.toDotH1 L f.edge2) f.2.1 f.2.2
  map_add' _ _ := DotH1Graph.ext (map_add ..) (map_add ..)
  map_smul' _ _ := DotH1Graph.ext (map_smul ..) (map_smul ..)
@[simp] theorem toDotH1LM_edge1 (f : H1Graph L) :
    (toDotH1LM L f).edge1 = H1R1.toDotH1 f.edge1 := by rfl
@[simp] theorem toDotH1LM_edge2 (f : H1Graph L) :
    (toDotH1LM L f).edge2 = H1R2.toDotH1 L f.edge2 := by rfl
@[simp] theorem toDotH1LM_trace (f : H1Graph L) : (toDotH1LM L f).trace = f.trace := by rfl
/-- Natural map $H^1(\mathcal{R}) \to \widehat{H}^1(\mathcal{R})$. -/
def toHatH1 (L : ℝ) : H1Graph L →ₗ[ℂ] HatH1Graph L := (HatH1Graph.mk L).comp (toDotH1LM L)
@[simp] theorem derivLM_toHatH1 (f : H1Graph L) :
    HatH1Graph.derivLM L (toHatH1 L f) = derivL2L L f :=
  L2Graph.ext (by simp [toHatH1]; rfl) (by simp [toHatH1]; rfl)
theorem norm_toHatH1_le [Fact (0 < L)] (f : H1Graph L) : ‖toHatH1 L f‖ ≤ ‖f‖ :=
  le_of_sq_le_sq (by
    change ‖HatH1Graph.mk L (toDotH1LM L f)‖ ^ 2 ≤ _
    rw [HatH1Graph.norm_mk, show DotH1Graph.derivLM L (toDotH1LM L f) = derivL2L L f from
      L2Graph.ext (by simp; rfl) (by simp; rfl), norm_sq_eq f]
    linarith [sq_nonneg ‖toL2L L f‖]) (norm_nonneg _)
theorem toHatH1_injective {L : ℝ} (hL : 0 < L) : Function.Injective (toHatH1 L) := by
  rw [injective_iff_map_eq_zero]; intro f hf
  obtain ⟨c, hc⟩ := (Submodule.Quotient.mk_eq_zero _).1 hf
  have h1 : (f.edge1.val : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] fun _ ↦ c := by
    have he := congrArg (fun x : DotH1Graph L ↦ (x.edge1.1 : ℝ → ℂ)) hc
    refine (f.edge1.toDotH1_val).symm.trans ?_
    change ((toDotH1LM L f).edge1.1 : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] fun _ ↦ c
    rw [← he]; exact constDotH1Graph_edge1_coeFn hL c
  have hc0 : c = 0 := by
    by_contra hcne
    have hpos : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hcne)
    let T : ℝ := ‖f.edge1.val‖ ^ 2 / ‖c‖ ^ 2 + 1
    have hT0 : 0 < T := by positivity
    have h1_ioo : ∀ᵐ t, t ∈ Ioo 0 T → (f.edge1.val : ℝ → ℂ) t = c :=
      (ae_restrict_iff' measurableSet_Ioo).1
        (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self h1)
    have hI : ∫ _ in Ioo 0 T, ‖c‖ ^ 2 ≤ ∫ t in Ioo 0 T, ‖f.edge1.val t‖ ^ 2 := by
      refine le_of_eq (setIntegral_congr_ae measurableSet_Ioo ?_)
      exact h1_ioo.mono fun t ht hmt ↦ by rw [ht hmt]
    have hle : ∫ t in Ioo 0 T, ‖f.edge1.val t‖ ^ 2 ≤ ‖f.edge1.val‖ ^ 2 :=
      Lp.setIntegral_norm_sq_le_norm_sq f.edge1.val (by simp [coe_edgeR1, Ioo_subset_Ioi_self])
    have hvol : ∫ _ in Ioo 0 T, ‖c‖ ^ 2 = T * ‖c‖ ^ 2 := by
      simp [Measure.real, hT0.le]
    have hstrict : ‖f.edge1.val‖ ^ 2 < T * ‖c‖ ^ 2 := by
      dsimp only [T]; rw [add_mul, div_mul_cancel₀ _ hpos.ne', one_mul]; linarith
    linarith
  have hz : toDotH1LM L f = 0 := by rw [← hc, hc0, map_zero]
  have hz1 : (toDotH1LM L f).edge1 = 0 := by rw [hz]; rfl
  have hz2 : (toDotH1LM L f).edge2 = 0 := by rw [hz]; rfl
  have h1z : f.edge1 = 0 := EdgeHm.ext_one <| Lp.ext <| (f.edge1.toDotH1_val).symm.trans <| by
    change ((toDotH1LM L f).edge1.1 : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] _
    rw [hz1, EdgeHm.val_zero]
    exact (AEEqFun.coeFn_zero (α := ℝ) (β := ℂ) (μ := volume.restrict (Ioi 0))).trans
      (coe_edgeR1 ▸ (Lp.coeFn_zero ℂ 2 _).symm)
  have h2z : f.edge2 = 0 := EdgeHm.ext_one <| Lp.ext <| (f.edge2.toDotH1_val).symm.trans <| by
    change ((toDotH1LM L f).edge2.1 : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)] _
    rw [hz2, EdgeHm.val_zero]
    exact (AEEqFun.coeFn_zero (α := ℝ) (β := ℂ) (μ := volume.restrict (Ioo 0 L))).trans
      (coe_edgeR2 L ▸ (Lp.coeFn_zero ℂ 2 _).symm)
  exact ext h1z h2z
end H1Graph

/-! ### 5. Anti-Dual Space $H^{-1}(\mathcal{R})$ and Energy Space $\mathcal{H}$ -/

/-- Anti-dual space $H^{-1}(\mathcal{R}) = \{\ell : H^1(\mathcal{R}) \to \mathbb{C}$
antilinear, bounded$\}$. -/
abbrev HMinus1Graph (L : ℝ) : Type := H1Graph L →L⋆[ℂ] ℂ
/-- Vertex Dirac delta $\delta : \varphi \mapsto \overline{\varphi_1(0)} \in
H^{-1}(\mathcal{R})$. -/
def deltaVertex (L : ℝ) : HMinus1Graph L :=
  ({ toFun := fun φ ↦ starRingEnd ℂ φ.trace
     map_add' := fun φ ψ ↦ by simp
     map_smul' := fun c φ ↦ by simp } : H1Graph L →ₛₗ[starRingEnd ℂ] ℂ).mkContinuous
    2 fun φ ↦ by
      change ‖starRingEnd ℂ φ.edge1.traceZero‖ ≤ 2 * ‖φ‖
      rw [Complex.norm_conj]
      refine (H1R1.norm_traceZero_le φ.edge1).trans ?_
      have h1 : ‖φ‖ ^ 2 = ‖φ.edge1‖ ^ 2 + ‖φ.edge2‖ ^ 2 := H1Graph.norm_sq_edges φ
      gcongr; exact le_of_sq_le_sq (by linarith [h1, sq_nonneg ‖φ.edge2‖]) (norm_nonneg _)
@[simp] theorem deltaVertex_apply {L : ℝ} (φ : H1Graph L) :
    deltaVertex L φ = starRingEnd ℂ φ.trace := by rfl
/-- Natural continuous linear inclusion $L^2(\mathcal{R}) \hookrightarrow H^{-1}(\mathcal{R})$,
$h \mapsto (\varphi \mapsto \langle \varphi, h \rangle_{L^2(\mathcal{R})})$. -/
def l2ToHMinus1L (L : ℝ) : L2Graph L →L[ℂ] HMinus1Graph L := LinearMap.mkContinuous
  { toFun := fun h ↦ (innerSLFlip (𝕜 := ℂ) h).comp (H1Graph.toL2L L)
    map_add' := fun h₁ h₂ ↦ by ext φ; simp
    map_smul' := fun c h ↦ by ext φ; simp } 1 fun h ↦ by
  simp only [one_mul]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun φ ↦ ?_
  refine (norm_inner_le_norm (H1Graph.toL2L L φ) h).trans ?_
  rw [mul_comm]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg h)
  exact le_of_sq_le_sq (by linarith [φ.norm_sq_eq, sq_nonneg ‖H1Graph.derivL2L L φ‖])
    (norm_nonneg _)
@[simp] theorem l2ToHMinus1L_apply {L : ℝ} (h : L2Graph L) (φ : H1Graph L) :
    l2ToHMinus1L L h φ = ⟪H1Graph.toL2L L φ, h⟫_ℂ := by rfl

/-- Energy Hilbert space $\mathcal{H} = \widehat{H}^1(\mathcal{R}) \times L^2(\mathcal{R})$. -/
abbrev EnergySpace (L : ℝ) : Type := WithLp 2 (HatH1Graph L × L2Graph L)
namespace EnergySpace
variable {L : ℝ}
/-- Displacement component in $\widehat{H}^1(\mathcal{R})$. -/
@[expose] def first (U : EnergySpace L) : HatH1Graph L := (WithLp.ofLp U).1
/-- Velocity component in $L^2(\mathcal{R})$. -/
@[expose] def second (U : EnergySpace L) : L2Graph L := (WithLp.ofLp U).2
/-- Assemble an energy vector $(u, v) \in \mathcal{H}$. -/
@[expose] def mk (u : HatH1Graph L) (v : L2Graph L) : EnergySpace L := WithLp.toLp 2 (u, v)
/-- Bounded projection onto $\widehat{H}^1(\mathcal{R})$. -/
def firstL (L : ℝ) [Fact (0 < L)] : EnergySpace L →L[ℂ] HatH1Graph L :=
  WithLp.fstL 2 ℂ (HatH1Graph L) (L2Graph L)
/-- Bounded projection onto $L^2(\mathcal{R})$. -/
def secondL (L : ℝ) [Fact (0 < L)] : EnergySpace L →L[ℂ] L2Graph L :=
  WithLp.sndL 2 ℂ (HatH1Graph L) (L2Graph L)
@[ext] theorem ext {U V : EnergySpace L} (h₁ : U.first = V.first) (h₂ : U.second = V.second) :
    U = V := WithLp.ofLp_injective 2 (Prod.ext h₁ h₂)
@[simp] theorem first_mk (u : HatH1Graph L) (v : L2Graph L) : (mk u v).first = u := by rfl
@[simp] theorem second_mk (u : HatH1Graph L) (v : L2Graph L) : (mk u v).second = v := by rfl
@[simp] theorem first_zero : (0 : EnergySpace L).first = 0 := by rfl
@[simp] theorem second_zero : (0 : EnergySpace L).second = 0 := by rfl
@[simp] theorem first_add (U V : EnergySpace L) : (U + V).first = U.first + V.first := by rfl
@[simp] theorem second_add (U V : EnergySpace L) : (U + V).second = U.second + V.second := by rfl
@[simp] theorem first_sub (U V : EnergySpace L) : (U - V).first = U.first - V.first := by rfl
@[simp] theorem second_sub (U V : EnergySpace L) : (U - V).second = U.second - V.second := by rfl
@[simp] theorem first_neg (U : EnergySpace L) : (-U).first = -U.first := by rfl
@[simp] theorem second_neg (U : EnergySpace L) : (-U).second = -U.second := by rfl
@[simp] theorem first_smul (c : ℂ) (U : EnergySpace L) : (c • U).first = c • U.first := by rfl
@[simp] theorem second_smul (c : ℂ) (U : EnergySpace L) : (c • U).second = c • U.second := by rfl
@[simp] theorem firstL_apply [Fact (0 < L)] (U : EnergySpace L) : firstL L U = U.first := by rfl
@[simp] theorem secondL_apply [Fact (0 < L)] (U : EnergySpace L) : secondL L U = U.second := by rfl
theorem inner_eq [Fact (0 < L)] (U V : EnergySpace L) :
    ⟪U, V⟫_ℂ = ⟪U.first, V.first⟫_ℂ + ⟪U.second, V.second⟫_ℂ := WithLp.prod_inner_apply U V
theorem norm_sq_eq [Fact (0 < L)] (U : EnergySpace L) :
    ‖U‖ ^ 2 = ‖U.first‖ ^ 2 + ‖U.second‖ ^ 2 := by
  simpa [norm_sq_eq_re_inner (𝕜 := ℂ), Complex.add_re] using congrArg Complex.re (inner_eq U U)
end EnergySpace

/-! ### 6. Density of $H^1(\mathcal{R})$ in $\widehat{H}^1(\mathcal{R})$ (Lemma 3.1) -/

private theorem memLp_cutoff_prod (R : ℝ) {f : ℝ → ℂ} (hf : ContinuousOn f (Ici 0))
    (hsupp : ∀ x, 2 * R ≤ x → f x = 0) : MemLp f 2 (volume.restrict (Ioi 0)) := by
  refine (memLp_two_iff_integrable_sq_norm
    ((hf.aestronglyMeasurable measurableSet_Ici).mono_measure
      (Measure.restrict_mono Ioi_subset_Ici_self le_rfl))).2 ?_
  have hsq : ContinuousOn (fun x ↦ ‖f x‖ ^ 2) (Ici 0) := fun x hx ↦
    ((hf.norm x hx).pow 2)
  have h1 : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) (Ioc 0 (2 * R)) volume :=
    ((hsq.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) (Ici (2 * R)) volume :=
    (integrableOn_zero (μ := volume) (s := Ici (2 * R))).congr_fun
      (fun x hx ↦ by simp [hsupp x hx]) measurableSet_Ici
  exact (h1.union h2).mono_set fun x (hx : 0 < x) ↦
    (le_or_gt x (2 * R)).elim (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr h.le)

private theorem hasWeakLineDerivOn_cutoff_mul (u : DotH1R1) {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η)
    {R : ℝ} (_hR : 1 ≤ R) (hsupp : ∀ x, 2 * R ≤ x → η x = 0)
    (hderiv_supp : ∀ x, 2 * R < x → deriv η x = 0) :
    HasWeakLineDerivOn volume edgeR1 (fun x ↦ (η x : ℂ) * u.contRep x)
      (fun x ↦ (η x : ℂ) * u.deriv x + ((deriv η x : ℝ) : ℂ) * u.contRep x) 1 := by
  have hm0 : MemLp (fun x ↦ (η x : ℂ) * u.contRep x) 2 (volume.restrict (Ioi 0)) :=
    memLp_cutoff_prod R ((Complex.continuous_ofReal.comp hη.continuous).continuousOn.mul
      u.continuousOn_contRep) fun x hx ↦ by simp [hsupp x hx]
  have hm1 : MemLp (fun x ↦ ((deriv η x : ℝ) : ℂ) * u.contRep x) 2
      (volume.restrict (Ioi 0)) := by
    have hc1 : ContinuousOn (fun x ↦ ((deriv η x : ℝ) : ℂ) * u.contRep x) (Ici 0) :=
      (Complex.continuous_ofReal.comp (hη.continuous_deriv le_rfl)).continuousOn.mul
        u.continuousOn_contRep
    refine (memLp_two_iff_integrable_sq_norm
      ((hc1.aestronglyMeasurable measurableSet_Ici).mono_measure
        (Measure.restrict_mono Ioi_subset_Ici_self le_rfl))).2 ?_
    have hsq : ContinuousOn (fun x ↦ ‖((deriv η x : ℝ) : ℂ) * u.contRep x‖ ^ 2) (Ici 0) :=
      fun x hx ↦ (hc1.norm x hx).pow 2
    have h1 : IntegrableOn (fun x ↦ ‖((deriv η x : ℝ) : ℂ) * u.contRep x‖ ^ 2)
        (Ioc 0 (2 * R)) volume :=
      ((hsq.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    have h2 : IntegrableOn (fun x ↦ ‖((deriv η x : ℝ) : ℂ) * u.contRep x‖ ^ 2)
        (Ioi (2 * R)) volume :=
      (integrableOn_zero (μ := volume) (s := Ioi (2 * R))).congr_fun
        (fun x hx ↦ by simp [hderiv_supp x hx]) measurableSet_Ioi
    exact (h1.union h2).mono_set fun x (hx : 0 < x) ↦
      (le_or_gt x (2 * R)).elim (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr h)
  obtain ⟨Mη, hMη⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hη.continuous.continuousOn) : ContinuousOn η (Icc 0 (2 * R)))
  have hud_mem : MemLp (u.deriv : ℝ → ℂ) 2 (volume.restrict (Ioi 0)) := by
    simpa only [coe_edgeR1] using Lp.memLp u.deriv
  have hm2 : MemLp (fun x ↦ (η x : ℂ) * u.deriv x) 2 (volume.restrict (Ioi 0)) := by
    refine (hud_mem.const_smul ((max Mη 1 : ℝ) : ℂ)).norm.mono' ?_ ?_
    · exact ((Complex.continuous_ofReal.comp hη.continuous).aestronglyMeasurable.restrict).mul
        hud_mem.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) isOpen_Ioi.measurableSet] with x hx
      by_cases hle : x ≤ 2 * R
      · have hb := hMη x ⟨hx.le, hle⟩
        have hM1 : ‖((max Mη 1 : ℝ) : ℂ)‖ = max Mη 1 := by
          simp only [Complex.norm_real,
            Real.norm_of_nonneg (le_trans zero_le_one (le_max_right Mη 1))]
        rw [norm_mul, Complex.norm_real]
        calc
          ‖η x‖ * ‖u.deriv x‖ ≤ Mη * ‖u.deriv x‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
          _ ≤ ‖((max Mη 1 : ℝ) : ℂ)‖ * ‖u.deriv x‖ :=
            mul_le_mul_of_nonneg_right ((le_max_left _ _).trans_eq hM1.symm) (norm_nonneg _)
          _ = ‖(((max Mη 1 : ℝ) : ℂ) • (u.deriv : ℝ → ℂ)) x‖ := by
            rw [Pi.smul_apply, smul_eq_mul, norm_mul]
      · rw [hsupp x (le_of_not_ge hle), Complex.ofReal_zero, zero_mul, norm_zero]
        exact norm_nonneg _
  have hloc0 : LocallyIntegrableOn (fun x ↦ (η x : ℂ) * u.contRep x) edgeR1 volume := by
    change LocallyIntegrableOn (fun x ↦ (η x : ℂ) * u.contRep x) (Ioi 0) volume
    rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
    intro K hK hKc
    have : Fact (volume K < ⊤) := ⟨hKc.measure_lt_top⟩
    exact (hm0.mono_measure (Measure.restrict_mono hK le_rfl)).integrable one_le_two
  have hloc1 : LocallyIntegrableOn (fun x ↦ (η x : ℂ) * u.deriv x +
      ((deriv η x : ℝ) : ℂ) * u.contRep x) edgeR1 volume := by
    change LocallyIntegrableOn (fun x ↦ (η x : ℂ) * u.deriv x +
      ((deriv η x : ℝ) : ℂ) * u.contRep x) (Ioi 0) volume
    rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
    intro K hK hKc
    have : Fact (volume K < ⊤) := ⟨hKc.measure_lt_top⟩
    exact ((hm2.add hm1).mono_measure (Measure.restrict_mono hK le_rfl)).integrable one_le_two
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance, hloc0, hloc1, fun φ ↦ ?_⟩
  let K : Set ℝ := tsupport (φ : ℝ → ℝ)
  have hKsub : K ⊆ Ioi 0 := φ.tsupport_subset
  have hKcmp : IsCompact K := φ.hasCompactSupport
  obtain ⟨a, b, ha, hab, hKioo⟩ : ∃ a b : ℝ, 0 < a ∧ a < b ∧ K ⊆ Ioo a b := by
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · exact ⟨1, 2, zero_lt_one, one_lt_two, by simp [hKe]⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := hKcmp.exists_isMinOn hKne (continuousOn_id (s := K))
      obtain ⟨x₁, hx₁, hmax⟩ := hKcmp.exists_isMaxOn hKne (continuousOn_id (s := K))
      have hx₀pos : 0 < x₀ := hKsub hx₀
      have hmin' : ∀ y ∈ K, x₀ ≤ y := fun y hy ↦ hmin hy
      have hmax' : ∀ y ∈ K, y ≤ x₁ := fun y hy ↦ hmax hy
      have hx01 : x₀ ≤ x₁ := hmin' x₁ hx₁
      refine ⟨x₀ / 2, x₁ + 1, by linarith, by linarith, fun x hx ↦
        ⟨by linarith [hmin' x hx], by linarith [hmax' x hx]⟩⟩
  have hIooSub : Ioo a b ⊆ Ioi 0 := fun _ hx ↦ ha.trans hx.1
  have huIoo : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u.1 u.deriv 1 :=
    u.hasWeakLineDerivOn.mono (Ω' := ⟨Ioo a b, isOpen_Ioo⟩) hIooSub
  have huInt : IntegrableOn u.deriv (Ioo a b) volume :=
    (Lp.memLp u.deriv).integrableOn_of_subset one_le_two hIooSub (by simp)
  have huC : ContinuousOn u.contRep (Icc a b) :=
    u.continuousOn_contRep.mono fun _ hx ↦ ha.le.trans hx.1
  have huAe : (u.1 : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] u.contRep :=
    ae_restrict_of_ae_restrict_of_subset hIooSub u.ae_eq_contRep
  let ψ : ℝ → ℝ := fun t ↦ (φ : ℝ → ℝ) t * η t
  have hψcd : ContDiff ℝ 1 ψ := (φ.contDiff.of_le (by simp)).mul hη
  have hφ_out : ∀ t, t ∉ Ioo a b → (φ : ℝ → ℝ) t = 0 ∧ deriv (φ : ℝ → ℝ) t = 0 := by
    intro t ht
    have htK : t ∉ K := fun h ↦ ht (hKioo h)
    have h0 : (φ : ℝ → ℝ) t = 0 := image_eq_zero_of_notMem_tsupport htK
    have hev : (φ : ℝ → ℝ) =ᶠ[𝓝 t] 0 :=
      Filter.eventually_of_mem ((isClosed_tsupport (φ : ℝ → ℝ)).isOpen_compl.mem_nhds htK)
        fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy
    exact ⟨h0, hev.deriv_eq.trans (by simp)⟩
  have hibp := huIoo.integral_deriv_smul_eq_sub huInt huC huAe hab.le hψcd
  have hψa : ψ a = 0 := by simp [ψ, (hφ_out a (by simp)).1]
  have hψb : ψ b = 0 := by simp [ψ, (hφ_out b (by simp)).1]
  simp_rw [hψb, hψa, zero_smul, sub_self, zero_sub] at hibp
  have hderiv_ψ : ∀ t, deriv ψ t = deriv (φ : ℝ → ℝ) t * η t + (φ : ℝ → ℝ) t * deriv η t :=
    fun t ↦ deriv_mul ((φ.contDiff.of_le (by simp)).differentiable one_ne_zero t)
      ((hη.differentiable one_ne_zero) t)
  have hφ_cont : Continuous (φ : ℝ → ℝ) := φ.contDiff.continuous
  have hdφ_cont : Continuous (deriv (φ : ℝ → ℝ)) :=
    (φ.contDiff.of_le (by simp)).continuous_deriv le_rfl
  have hi1 : IntervalIntegrable (fun t ↦ deriv (φ : ℝ → ℝ) t • ((η t : ℂ) * u.contRep t))
      volume a b := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 <|
    ((hdφ_cont.continuousOn.smul ((Complex.continuous_ofReal.comp hη.continuous).continuousOn.mul
      huC)).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hi2 : IntervalIntegrable
      (fun t ↦ (φ : ℝ → ℝ) t • (((deriv η t : ℝ) : ℂ) * u.contRep t)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 <|
      ((hφ_cont.continuousOn.smul ((Complex.continuous_ofReal.comp (hη.continuous_deriv
        le_rfl)).continuousOn.mul huC)).integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self
  have hi3 : IntervalIntegrable (fun t ↦ (φ : ℝ → ℝ) t • ((η t : ℂ) * u.deriv t))
      volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
    obtain ⟨Mψ, hMψ⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hφ_cont.mul hη.continuous).continuousOn : ContinuousOn ψ (Icc a b))
    have hm_bdd : Integrable (fun t ↦ ((ψ t : ℝ) : ℂ) * u.deriv t) (volume.restrict (Ioo a b)) :=
      huInt.bdd_mul (Complex.continuous_ofReal.comp (hφ_cont.mul
        hη.continuous)).aestronglyMeasurable.restrict
        ((ae_restrict_iff' measurableSet_Ioo).2 <| ae_of_all _ fun t ht ↦ by
          rw [Complex.norm_real]; exact hMψ t (Ioo_subset_Icc_self ht))
    refine hm_bdd.congr (ae_of_all _ fun t ↦ by simp [ψ, Complex.real_smul, mul_assoc])
  have hsplit : (∫ t in a..b, deriv ψ t • u.contRep t) =
      (∫ t in a..b, deriv (φ : ℝ → ℝ) t • ((η t : ℂ) * u.contRep t)) +
        ∫ t in a..b, (φ : ℝ → ℝ) t • (((deriv η t : ℝ) : ℂ) * u.contRep t) := by
    rw [← intervalIntegral.integral_add hi1 hi2]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [hderiv_ψ t, add_smul]; simp [Complex.real_smul, mul_assoc]
  have hIoo_eq {F : ℝ → ℂ} (hF : ∀ t, t ∉ Ioo a b → F t = 0) :
      (∫ t in a..b, F t) = ∫ t, F t := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero hF
  have hl1 : ∫ t in a..b, deriv (φ : ℝ → ℝ) t • ((η t : ℂ) * u.contRep t) =
      ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • ((η x : ℂ) * u.contRep x) := by
    rw [hIoo_eq fun t ht ↦ by simp [(hφ_out t ht).2]]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hld : lineDeriv ℝ (φ : ℝ → ℝ) x 1 = deriv (φ : ℝ → ℝ) x := by
      simp [((φ.contDiff.of_le (by simp)).differentiable le_rfl x).hasDerivAt.hasLineDerivAt]
    dsimp only; rw [hld]
  have hl2 : ∫ t in a..b, (φ : ℝ → ℝ) t • (((deriv η t : ℝ) : ℂ) * u.contRep t) =
      ∫ x, (φ : ℝ → ℝ) x • (((deriv η x : ℝ) : ℂ) * u.contRep x) :=
    hIoo_eq fun t ht ↦ by simp [(hφ_out t ht).1]
  have hr : ∫ t in a..b, ψ t • u.deriv t =
      ∫ x, (φ : ℝ → ℝ) x • ((η x : ℂ) * u.deriv x) := by
    rw [hIoo_eq fun t ht ↦ by simp [ψ, (hφ_out t ht).1]]
    exact MeasureTheory.integral_congr_ae
      (ae_of_all _ fun x ↦ by simp [ψ, Complex.real_smul, mul_assoc])
  rw [hsplit, hl1, hl2, hr] at hibp
  have hi_add : Integrable (fun x ↦ (φ : ℝ → ℝ) x • ((η x : ℂ) * u.deriv x)) volume := by
    have hsub : (fun x ↦ (φ : ℝ → ℝ) x • ((η x : ℂ) * u.deriv x)) =
        Set.indicator (Ioo a b) (fun x ↦ (φ : ℝ → ℝ) x • ((η x : ℂ) * u.deriv x)) := by
      ext x; by_cases hx : x ∈ Ioo a b
      · simp [hx]
      · simp [hx, (hφ_out x hx).1]
    rw [hsub]
    exact IntegrableOn.integrable_indicator
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).1 hi3) measurableSet_Ioo
  have hi_add2 : Integrable (fun x ↦ (φ : ℝ → ℝ) x •
      (((deriv η x : ℝ) : ℂ) * u.contRep x)) volume := by
    have hsub : (fun x ↦ (φ : ℝ → ℝ) x • (((deriv η x : ℝ) : ℂ) * u.contRep x)) =
        Set.indicator (Ioo a b)
          (fun x ↦ (φ : ℝ → ℝ) x • (((deriv η x : ℝ) : ℂ) * u.contRep x)) := by
      ext x; by_cases hx : x ∈ Ioo a b
      · simp [hx]
      · simp [hx, (hφ_out x hx).1]
    rw [hsub]
    exact IntegrableOn.integrable_indicator
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).1 hi2) measurableSet_Ioo
  have hsub_ibp := eq_sub_of_add_eq hibp
  rw [hsub_ibp, show (-∫ x, (φ : ℝ → ℝ) x • ((η x : ℂ) * u.deriv x)) -
      (∫ x, (φ : ℝ → ℝ) x • (((deriv η x : ℝ) : ℂ) * u.contRep x)) =
      -((∫ x, (φ : ℝ → ℝ) x • ((η x : ℂ) * u.deriv x)) +
        (∫ x, (φ : ℝ → ℝ) x • (((deriv η x : ℝ) : ℂ) * u.contRep x))) by ring,
    ← integral_add hi_add hi_add2]
  exact congrArg Neg.neg (MeasureTheory.integral_congr_ae
    (ae_of_all _ fun x ↦ by simp only [smul_add]))

/-- **Lemma 3.1 (`\label{P1}`)**: quantitative approximation of $\widehat{H}^1(\mathcal{R})$
by $H^1(\mathcal{R})$ via cutoff $U_R = (\chi_R u_1, u_2)$. -/
theorem exists_h1Graph_norm_sub_lt {L : ℝ} [Fact (0 < L)] (q : HatH1Graph L)
    {ε : ℝ} (hε : 0 < ε) : ∃ f : H1Graph L, ‖H1Graph.toHatH1 L f - q‖ < ε := by
  have hL : 0 < L := Fact.out
  let u : DotH1Graph L := HatH1Graph.repZeroAtOrigin hL q
  let u₁ : DotH1R1 := u.edge1
  let u₂ : DotH1R2 L := u.edge2
  have hu0 : DotH1R1.traceZero u₁ = 0 := HatH1Graph.repZeroAtOrigin_trace hL q
  obtain ⟨χ, hχ, hχ_anti, hχ_nonneg, hχ_zero, hχ_one, _⟩ :=
    TauCeti.exists_contDiff_antitone_cutoff (a := 1) (b := 2) (v := 1) one_lt_two zero_le_one
  have hχ_le_one : ∀ r : ℝ, χ r ≤ 1 := fun r ↦ by
    rcases le_or_gt r 1 with hr | hr
    · exact (hχ_one r hr).le
    · exact (hχ_anti hr.le).trans (hχ_one 1 le_rfl).le
  have hderiv_χ_zero : ∀ r : ℝ, (r < 1 ∨ 2 < r) → deriv χ r = 0 := by
    rintro r (hr | hr)
    · have hev : χ =ᶠ[𝓝 r] fun _ ↦ (1 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds hr) fun s hs ↦ hχ_one s (le_of_lt hs)
      exact hev.deriv_eq.trans (by simp)
    · have hev : χ =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hr) fun s hs ↦ hχ_zero s (le_of_lt hs)
      exact hev.deriv_eq.trans (by simp)
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hχ.continuous_deriv (by simp)).continuousOn : ContinuousOn (deriv χ) (Icc 1 2))
  let C : ℝ := max C₀ 1
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hderiv_χ_le : ∀ r : ℝ, ‖deriv χ r‖ ≤ C := fun r ↦ by
    by_cases h1 : r < 1
    · rw [hderiv_χ_zero r (Or.inl h1), norm_zero]; exact hCpos.le
    · by_cases h2 : 2 < r
      · rw [hderiv_χ_zero r (Or.inr h2), norm_zero]; exact hCpos.le
      · exact (hC₀ r ⟨not_lt.1 h1, not_lt.1 h2⟩).trans (le_max_left _ _)
  let δ : ℝ := (ε / (2 * (1 + Real.sqrt 5 * C))) ^ 2
  have hden : 0 < 2 * (1 + Real.sqrt 5 * C) := by positivity
  have hδ : 0 < δ := sq_pos_of_pos (div_pos hε hden)
  have htend : Tendsto (fun T : ℝ ↦ ∫ t in Ioi T, ‖u₁.deriv t‖ ^ 2) atTop (nhds 0) :=
    tendsto_integral_Ioi_zero (μ := volume) (f := fun t ↦ ‖u₁.deriv t‖ ^ 2) tendsto_id
  obtain ⟨T, hT1, hTδ⟩ : ∃ T ≥ (1 : ℝ), ∫ t in Ioi T, ‖u₁.deriv t‖ ^ 2 < δ := by
    have hev := (htend.eventually (gt_mem_nhds hδ)).and (eventually_ge_atTop (1 : ℝ))
    obtain ⟨T, hT⟩ := hev.exists
    exact ⟨T, hT.2, hT.1⟩
  let R : ℝ := max T (2 * ‖u₁.contRep T‖ ^ 2 / δ + 1)
  have hRT : T ≤ R := le_max_left _ _
  have hR1 : 1 ≤ R := hT1.trans hRT
  have hR0 : 0 < R := by linarith
  have hR_bound : 2 * ‖u₁.contRep T‖ ^ 2 ≤ R * δ := by
    have hR2 : 2 * ‖u₁.contRep T‖ ^ 2 / δ ≤ R := (le_add_of_nonneg_right zero_le_one).trans
      (le_max_right _ _)
    calc
      2 * ‖u₁.contRep T‖ ^ 2 = (2 * ‖u₁.contRep T‖ ^ 2 / δ) * δ := (div_mul_cancel₀ _ hδ.ne').symm
      _ ≤ R * δ := mul_le_mul_of_nonneg_right hR2 hδ.le
  let η : ℝ → ℝ := fun x ↦ χ (x / R)
  have hη : ContDiff ℝ 1 η := (hχ.of_le (by simp)).comp (contDiff_id.div_const R)
  have hη_supp : ∀ x, 2 * R ≤ x → η x = 0 := fun x hx ↦
    hχ_zero (x / R) ((le_div_iff₀ hR0).2 (by linarith))
  have hη_deriv_eq : ∀ x, deriv η x = R⁻¹ * deriv χ (x / R) := fun x ↦ by
    have hd1 : HasDerivAt (fun t ↦ t / R) R⁻¹ x := by
      simpa [one_mul, div_eq_mul_inv] using (hasDerivAt_id x).div_const R
    have hd2 := ((hχ.differentiable (by simp) (x / R)).hasDerivAt.comp x hd1).deriv
    change deriv (χ ∘ fun t ↦ t / R) x = _ at hd2
    exact hd2.trans (mul_comm _ _)
  have hη_deriv_supp : ∀ x, 2 * R < x → deriv η x = 0 := fun x hx ↦ by
    rw [hη_deriv_eq, hderiv_χ_zero (x / R) (Or.inr ((lt_div_iff₀ hR0).2 (by linarith))), mul_zero]
  let g : ℝ → ℂ := fun x ↦ (η x : ℂ) * u₁.contRep x
  let g' : ℝ → ℂ := fun x ↦ (η x : ℂ) * u₁.deriv x + ((deriv η x : ℝ) : ℂ) * u₁.contRep x
  have hg_cont : ContinuousOn g (Ici 0) :=
    (Complex.continuous_ofReal.comp hη.continuous).continuousOn.mul u₁.continuousOn_contRep
  have hm_g : MemLp g 2 (volume.restrict (edgeR1 : Set ℝ)) :=
    coe_edgeR1 ▸ memLp_cutoff_prod R hg_cont fun x hx ↦ by simp [g, hη_supp x hx]
  have hwd := hasWeakLineDerivOn_cutoff_mul u₁ hη hR1 hη_supp hη_deriv_supp
  have hu1d_mem : MemLp (u₁.deriv : ℝ → ℂ) 2 (volume.restrict (edgeR1 : Set ℝ)) :=
    Lp.memLp u₁.deriv
  have hm_g' : MemLp g' 2 (volume.restrict (edgeR1 : Set ℝ)) := by
    have hm1 : MemLp (fun x ↦ ((deriv η x : ℝ) : ℂ) * u₁.contRep x) 2
        (volume.restrict (edgeR1 : Set ℝ)) := by
      rw [coe_edgeR1]
      have hc1 : ContinuousOn (fun x ↦ ((deriv η x : ℝ) : ℂ) * u₁.contRep x) (Ici 0) :=
        (Complex.continuous_ofReal.comp (hη.continuous_deriv le_rfl)).continuousOn.mul
          u₁.continuousOn_contRep
      refine (memLp_two_iff_integrable_sq_norm
        ((hc1.aestronglyMeasurable measurableSet_Ici).mono_measure
          (Measure.restrict_mono Ioi_subset_Ici_self le_rfl))).2 ?_
      have hsq : ContinuousOn (fun x ↦ ‖((deriv η x : ℝ) : ℂ) * u₁.contRep x‖ ^ 2) (Ici 0) :=
        fun x hx ↦ (hc1.norm x hx).pow 2
      have ha : IntegrableOn (fun x ↦ ‖((deriv η x : ℝ) : ℂ) * u₁.contRep x‖ ^ 2)
          (Ioc 0 (2 * R)) volume :=
        ((hsq.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set
          Ioc_subset_Icc_self
      have hb : IntegrableOn (fun x ↦ ‖((deriv η x : ℝ) : ℂ) * u₁.contRep x‖ ^ 2)
          (Ioi (2 * R)) volume :=
        (integrableOn_zero (μ := volume) (s := Ioi (2 * R))).congr_fun
          (fun x hx ↦ by simp [hη_deriv_supp x hx]) measurableSet_Ioi
      exact (ha.union hb).mono_set fun x (hx : 0 < x) ↦
        (le_or_gt x (2 * R)).elim (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr h)
    have hm2 : MemLp (fun x ↦ (η x : ℂ) * u₁.deriv x) 2 (volume.restrict (edgeR1 : Set ℝ)) := by
      refine hu1d_mem.norm.mono'
        (((Complex.continuous_ofReal.comp hη.continuous).aestronglyMeasurable.restrict).mul
          hu1d_mem.aestronglyMeasurable) ?_
      filter_upwards with x
      have hbd : ‖η x‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (hχ_nonneg _)]; exact hχ_le_one _
      simpa [norm_mul, Complex.norm_real] using
        mul_le_mul_of_nonneg_right hbd (norm_nonneg (u₁.deriv x))
    exact hm2.add hm1
  let f₁ : H1R1 := EdgeHm.mkOne hm_g.toLp hm_g'.toLp
    ((hwd.congr_ae hm_g.coeFn_toLp.symm).congr_ae_deriv hm_g'.coeFn_toLp.symm)
  have hf₁_trace : f₁.traceZero = 0 := by
    have hf1v : f₁.val = hm_g.toLp g := EdgeHm.mkOne_val
    have hrep := f₁.contRep_unique hg_cont
      ((f₁.toDotH1_val).symm.trans (f₁.toDotH1_val.trans
        (hf1v ▸ ae_restrict_of_ae_restrict_of_subset coe_edgeR1.ge hm_g.coeFn_toLp)))
      self_mem_Ici
    rw [H1R1.traceZero_eq_contRep_zero, ← hrep]
    have h0 : η 0 = 1 := by simp only [η, zero_div]; exact hχ_one 0 zero_le_one
    simpa [g, h0] using hu0
  let f₂ : H1R2 L := DotH1R2.toH1R2 hL u₂
  have hf₂_0 : f₂.traceZero = 0 := by
    change DotH1R2.traceZero L (H1R2.toDotH1 L (DotH1R2.toH1R2 hL u₂)) = 0
    rw [← DotH1R2.toH1R2_symm_apply hL, LinearEquiv.symm_apply_apply]
    exact u.trace_eq_edge2_traceZero.symm.trans (HatH1Graph.repZeroAtOrigin_trace hL q)
  have hf₂_L : f₂.traceL = 0 := by
    change DotH1R2.traceL L (H1R2.toDotH1 L (DotH1R2.toH1R2 hL u₂)) = 0
    rw [← DotH1R2.toH1R2_symm_apply hL, LinearEquiv.symm_apply_apply]
    exact u.trace_eq_edge2_traceL.symm.trans (HatH1Graph.repZeroAtOrigin_trace hL q)
  let f : H1Graph L := H1Graph.mk f₁ f₂ (hf₁_trace.trans hf₂_0.symm) (hf₁_trace.trans hf₂_L.symm)
  refine ⟨f, ?_⟩
  have hnorm_eq : ‖H1Graph.toHatH1 L f - q‖ = ‖f₁.deriv - u₁.deriv‖ := by
    have hq : q = HatH1Graph.mk L u := (HatH1Graph.mk_repZeroAtOrigin hL q).symm
    have hsub : H1Graph.toHatH1 L f - q = HatH1Graph.mk L (H1Graph.toDotH1LM L f - u) := by
      rw [hq, H1Graph.toHatH1, LinearMap.comp_apply, map_sub]
    have h2 : (H1Graph.toDotH1LM L f - u).edge2.deriv = 0 := by
      simp [f, f₂, u₂, H1Graph.toDotH1LM, DotH1R2.toH1R2_deriv]
    have h1 : (H1Graph.toDotH1LM L f - u).edge1.deriv = f₁.deriv - u₁.deriv := by
      simp [f, u₁, H1Graph.toDotH1LM]
    have hsq : ‖H1Graph.toHatH1 L f - q‖ ^ 2 = ‖f₁.deriv - u₁.deriv‖ ^ 2 := by
      rw [hsub, HatH1Graph.norm_sq_mk, h1, h2]
      simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  rw [hnorm_eq]
  have hmA : MemLp (fun x ↦ ((η x - 1 : ℝ) : ℂ) * u₁.deriv x) 2
      (volume.restrict (edgeR1 : Set ℝ)) := by
    refine hu1d_mem.norm.mono'
      (((Complex.continuous_ofReal.comp
        (hη.continuous.sub continuous_const)).aestronglyMeasurable.restrict).mul
        hu1d_mem.aestronglyMeasurable) ?_
    filter_upwards with x
    have hbd : ‖η x - 1‖ ≤ 1 := by
      rw [Real.norm_of_nonpos (sub_nonpos.2 (hχ_le_one _)), neg_sub, sub_le_self_iff]
      exact hχ_nonneg _
    rw [norm_mul, Complex.norm_real]
    exact mul_le_of_le_one_left (norm_nonneg (u₁.deriv x)) hbd
  have hmB : MemLp (fun x ↦ ((deriv η x : ℝ) : ℂ) * u₁.contRep x) 2
      (volume.restrict (edgeR1 : Set ℝ)) := by
    rw [coe_edgeR1]
    have hc1 : ContinuousOn (fun x ↦ ((deriv η x : ℝ) : ℂ) * u₁.contRep x) (Ici 0) :=
      (Complex.continuous_ofReal.comp (hη.continuous_deriv le_rfl)).continuousOn.mul
        u₁.continuousOn_contRep
    refine (memLp_two_iff_integrable_sq_norm
      ((hc1.aestronglyMeasurable measurableSet_Ici).mono_measure
        (Measure.restrict_mono Ioi_subset_Ici_self le_rfl))).2 ?_
    have hsq : ContinuousOn (fun x ↦ ‖((deriv η x : ℝ) : ℂ) * u₁.contRep x‖ ^ 2) (Ici 0) :=
      fun x hx ↦ (hc1.norm x hx).pow 2
    have ha : IntegrableOn (fun x ↦ ‖((deriv η x : ℝ) : ℂ) * u₁.contRep x‖ ^ 2)
        (Ioc 0 (2 * R)) volume :=
      ((hsq.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    have hb : IntegrableOn (fun x ↦ ‖((deriv η x : ℝ) : ℂ) * u₁.contRep x‖ ^ 2)
        (Ioi (2 * R)) volume :=
      (integrableOn_zero (μ := volume) (s := Ioi (2 * R))).congr_fun
        (fun x hx ↦ by simp [hη_deriv_supp x hx]) measurableSet_Ioi
    exact (ha.union hb).mono_set fun x (hx : 0 < x) ↦
      (le_or_gt x (2 * R)).elim (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr h)
  have hf1d : f₁.deriv = hm_g'.toLp g' := EdgeHm.mkOne_deriv
  have hdecomp : f₁.deriv - u₁.deriv = hmA.toLp _ + hmB.toLp _ := Lp.ext <| by
    filter_upwards [Lp.coeFn_sub f₁.deriv u₁.deriv, hm_g'.coeFn_toLp,
      Lp.coeFn_add (hmA.toLp _) (hmB.toLp _), hmA.coeFn_toLp, hmB.coeFn_toLp] with x hx hg' hadd
      hA hB
    rw [hx, hf1d, Pi.sub_apply, hg', hadd, Pi.add_apply, hA, hB]
    simp only [g', Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have l2_norm_sq (w : Lp ℂ 2 (volume.restrict (edgeR1 : Set ℝ))) :
      ‖w‖ ^ 2 = ∫ x in Ioi 0, ‖w x‖ ^ 2 := by
    have hs : (edgeR1 : Set ℝ) =ᵐ[volume] Ioi (0 : ℝ) := by simp [coe_edgeR1]
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner w w),
      setIntegral_congr_set hs]
    exact MeasureTheory.integral_congr_ae
      (ae_of_all _ fun x ↦ (norm_sq_eq_re_inner (𝕜 := ℂ) (w x)).symm)
  have int_sq_Ioi (w : Lp ℂ 2 (volume.restrict (edgeR1 : Set ℝ))) :
      IntegrableOn (fun t ↦ ‖w t‖ ^ 2) (Ioi 0) volume :=
    IntegrableOn.mono_set (Lp.memLp w).norm.integrable_sq coe_edgeR1.ge
  have hu1d_Ioi : IntegrableOn (fun t ↦ ‖u₁.deriv t‖ ^ 2) (Ioi 0) volume := int_sq_Ioi u₁.deriv
  have hA_sq : ‖hmA.toLp _‖ ^ 2 ≤ δ := by
    rw [l2_norm_sq]
    have hle1 : ∫ x in Ioi 0, ‖(hmA.toLp _ : ℝ → ℂ) x‖ ^ 2 ≤
        ∫ x in Ioi 0, (Ioi R).indicator (fun t ↦ ‖u₁.deriv t‖ ^ 2) x := by
      refine setIntegral_mono_ae_restrict (int_sq_Ioi (hmA.toLp _))
        ((hu1d_Ioi.mono_set (Ioi_subset_Ioi hR0.le)).integrable_indicator
          measurableSet_Ioi).integrableOn ?_
      have hA_ae := ae_restrict_of_ae_restrict_of_subset coe_edgeR1.ge hmA.coeFn_toLp
      filter_upwards [hA_ae, ae_restrict_mem (μ := volume) isOpen_Ioi.measurableSet] with x hx _
      rw [hx]
      by_cases hxR : x ≤ R
      · have h1 : η x = 1 := hχ_one (x / R) ((div_le_one hR0).2 hxR)
        rw [Set.indicator_of_notMem (show x ∉ Ioi R from not_lt.2 hxR), h1, sub_self,
          Complex.ofReal_zero, zero_mul, norm_zero, sq, mul_zero]
      · have hRlt : R < x := lt_of_not_ge hxR
        have hbd : ‖η x - 1‖ ≤ 1 := by
          rw [Real.norm_of_nonpos (sub_nonpos.2 (hχ_le_one _)), neg_sub, sub_le_self_iff]
          exact hχ_nonneg _
        rw [Set.indicator_of_mem hRlt, norm_mul, Complex.norm_real, mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hbd)
    have hind : ∫ x in Ioi 0, (Ioi R).indicator (fun t ↦ ‖u₁.deriv t‖ ^ 2) x =
        ∫ t in Ioi R, ‖u₁.deriv t‖ ^ 2 := by
      rw [setIntegral_indicator measurableSet_Ioi,
        inter_eq_self_of_subset_right (Ioi_subset_Ioi hR0.le)]
    have hmon : ∫ t in Ioi R, ‖u₁.deriv t‖ ^ 2 ≤ ∫ t in Ioi T, ‖u₁.deriv t‖ ^ 2 :=
      setIntegral_mono_set (hu1d_Ioi.mono_set (Ioi_subset_Ioi (by linarith)))
        (ae_of_all _ fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun (t : ℝ) (ht : t ∈ Ioi R) ↦ Ioi_subset_Ioi hRT ht)
    exact hle1.trans (hind.symm ▸ hmon.trans hTδ.le)
  have hB_sq : ‖hmB.toLp _‖ ^ 2 ≤ 5 * C ^ 2 * δ := by
    rw [l2_norm_sq]
    let M : ℝ := 5 * C ^ 2 * δ / R
    have hM0 : 0 ≤ M := by positivity
    have hle1 : ∫ x in Ioi 0, ‖(hmB.toLp _ : ℝ → ℂ) x‖ ^ 2 ≤
        ∫ x in Ioi 0, (Ioo R (2 * R)).indicator (fun _ ↦ M) x := by
      refine setIntegral_mono_ae_restrict (int_sq_Ioi (hmB.toLp _))
        (((integrableOn_const (by simp)).integrable_indicator
          measurableSet_Ioo).integrableOn) ?_
      have hne1 : ∀ᵐ x ∂volume.restrict (Ioi 0), x ≠ R :=
        ae_restrict_of_ae (ae_iff.2 (by simp))
      have hne2 : ∀ᵐ x ∂volume.restrict (Ioi 0), x ≠ 2 * R :=
        ae_restrict_of_ae (ae_iff.2 (by simp))
      have hB_ae := ae_restrict_of_ae_restrict_of_subset coe_edgeR1.ge hmB.coeFn_toLp
      filter_upwards [hB_ae, ae_restrict_mem (μ := volume) isOpen_Ioi.measurableSet, hne1, hne2]
        with x hx _ hxne1 hxne2
      rw [hx]
      by_cases hxR : x < R
      · have hdx : deriv η x = 0 := by
          rw [hη_deriv_eq, hderiv_χ_zero (x / R) (Or.inl ((div_lt_one hR0).2 hxR)), mul_zero]
        rw [Set.indicator_of_notMem (show x ∉ Ioo R (2 * R) from fun h ↦ (hxR.trans h.1).false),
          hdx, Complex.ofReal_zero, zero_mul, norm_zero, sq, mul_zero]
      · by_cases hx2R : 2 * R < x
        · rw [Set.indicator_of_notMem
              (show x ∉ Ioo R (2 * R) from fun h ↦ (hx2R.trans h.2).false),
            hη_deriv_supp x hx2R, Complex.ofReal_zero, zero_mul, norm_zero, sq, mul_zero]
        · have hxIoo : x ∈ Ioo R (2 * R) :=
            ⟨lt_of_le_of_ne (le_of_not_gt hxR) hxne1.symm,
             lt_of_le_of_ne (le_of_not_gt hx2R) hxne2⟩
          rw [Set.indicator_of_mem hxIoo, norm_mul, Complex.norm_real, mul_pow]
          have hT0 : 0 ≤ T := by linarith
          have hTx : T ≤ x := hRT.trans hxIoo.1.le
          have hsub_sq := u₁.norm_contRep_sub_sq_le_setIntegral_Ioi hT0 hTx
          have hxT_bd : (x - T) * ∫ t in Ioi T, ‖u₁.deriv t‖ ^ 2 ≤ (2 * R) * δ :=
            mul_le_mul (by linarith [hxIoo.2]) hTδ.le (setIntegral_nonneg measurableSet_Ioi
              fun _ _ ↦ sq_nonneg _) (by positivity)
          have hcont_sq : ‖u₁.contRep x‖ ^ 2 ≤ 5 * R * δ := by
            have htri : ‖u₁.contRep x‖ ≤ ‖u₁.contRep x - u₁.contRep T‖ + ‖u₁.contRep T‖ := by
              simpa [sub_add_cancel] using
                norm_add_le (u₁.contRep x - u₁.contRep T) (u₁.contRep T)
            have h1 : ‖u₁.contRep x‖ ^ 2 ≤ 2 * ‖u₁.contRep x - u₁.contRep T‖ ^ 2 +
                2 * ‖u₁.contRep T‖ ^ 2 := by
              nlinarith [sq_nonneg (‖u₁.contRep x - u₁.contRep T‖ - ‖u₁.contRep T‖),
                norm_nonneg (u₁.contRep x)]
            linarith [hsub_sq.trans hxT_bd, hR_bound]
          have hd_sq : ‖deriv η x‖ ^ 2 ≤ (R⁻¹) ^ 2 * C ^ 2 := by
            rw [hη_deriv_eq, norm_mul, Real.norm_of_nonneg (inv_nonneg.2 hR0.le), mul_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
              (hderiv_χ_le (x / R)) 2) (sq_nonneg _)
          calc
            ‖deriv η x‖ ^ 2 * ‖u₁.contRep x‖ ^ 2
                ≤ ((R⁻¹) ^ 2 * C ^ 2) * (5 * R * δ) :=
                  mul_le_mul hd_sq hcont_sq (sq_nonneg _) (by positivity)
            _ = M := by dsimp only [M]; field_simp [hR0.ne']
    have hind : ∫ x in Ioi 0, (Ioo R (2 * R)).indicator (fun _ ↦ M) x = 5 * C ^ 2 * δ := by
      have hsub : Ioo R (2 * R) ⊆ Ioi 0 := fun _ hx ↦ hR0.trans hx.1
      rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub,
        setIntegral_const, smul_eq_mul]
      have hvol : volume.real (Ioo R (2 * R)) = R := by
        simp only [Measure.real, Real.volume_Ioo]
        have heq : 2 * R - R = R := by ring
        rw [heq, ENNReal.toReal_ofReal hR0.le]
      rw [hvol]; dsimp only [M]; field_simp [hR0.ne']
    exact hle1.trans hind.le
  have hA : ‖hmA.toLp _‖ ≤ Real.sqrt δ := Real.le_sqrt_of_sq_le hA_sq
  have hB : ‖hmB.toLp _‖ ≤ Real.sqrt 5 * C * Real.sqrt δ := by
    have hrt : Real.sqrt (5 * C ^ 2 * δ) = Real.sqrt 5 * C * Real.sqrt δ := by
      rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_mul (sq_nonneg C),
        Real.sqrt_sq hCpos.le, mul_assoc]
    exact hrt ▸ Real.le_sqrt_of_sq_le hB_sq
  have hrtδ : Real.sqrt δ = ε / (2 * (1 + Real.sqrt 5 * C)) :=
    Real.sqrt_sq (div_pos hε hden).le
  calc
    ‖f₁.deriv - u₁.deriv‖ = ‖hmA.toLp _ + hmB.toLp _‖ := by rw [hdecomp]
    _ ≤ ‖hmA.toLp _‖ + ‖hmB.toLp _‖ := norm_add_le _ _
    _ ≤ Real.sqrt δ + Real.sqrt 5 * C * Real.sqrt δ := add_le_add hA hB
    _ = (1 + Real.sqrt 5 * C) * Real.sqrt δ := by ring
    _ = ε / 2 := by rw [hrtδ]; field_simp [hden.ne']
    _ < ε := half_lt_self hε

/-- **Lemma 3.1 (`\label{P1}`)**: $H^1(\mathcal{R})$ is dense in $\widehat{H}^1(\mathcal{R})$. -/
theorem h1Graph_dense_in_hatH1Graph (L : ℝ) [Fact (0 < L)] :
    DenseRange (H1Graph.toHatH1 L) := Metric.denseRange_iff.2 fun q ε hε ↦ by
  obtain ⟨f, hf⟩ := exists_h1Graph_norm_sub_lt q hε
  exact ⟨f, by simpa [dist_eq_norm, norm_sub_rev] using hf⟩

/-- $H^1(\mathcal{R}) \times L^2(\mathcal{R})$ is dense in the energy space $\mathcal{H}$. -/
theorem h1Graph_prod_l2Graph_dense (L : ℝ) [Fact (0 < L)] :
    Dense { U : EnergySpace L | ∃ f : H1Graph L, U.first = H1Graph.toHatH1 L f } :=
  Metric.dense_iff.2 fun U ε hε ↦ by
    obtain ⟨f, hf⟩ := exists_h1Graph_norm_sub_lt U.first hε
    refine ⟨EnergySpace.mk (H1Graph.toHatH1 L f) U.second, ?_, ⟨f, rfl⟩⟩
    rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le, EnergySpace.norm_sq_eq]
    simpa [sub_self, norm_zero] using (sq_lt_sq₀ (norm_nonneg _) hε.le).2 hf

end Papers.arxiv_2404_18295
