/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Kakol, Arkady Leiderman, "On the
   product of Weak Asplund locally convex spaces", arXiv:2412.10221,
   https://arxiv.org/abs/2412.10221v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.Asplund.AsymptoticSeminorms
public import PaperLib.Analysis.LocallyConvex.Asplund.BanachFactor
public import PaperLib.Analysis.LocallyConvex.Asplund.Defs
public import PaperLib.Analysis.LocallyConvex.Asplund.OpenSurjectionFactor
public import PaperLib.Topology.Baire.SigmaProduct
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Papers.arxiv_2412_10221.SeminormCone
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Section 1: Equivalence of Definitions for Asplund and Weak Asplund Locally Convex Spaces

This module formalizes Section 1 of Jerzy Kąkol and Arkady Leiderman,
*"On the product of Weak Asplund locally convex spaces"* (`arXiv:2412.10221v1`):
- Definitions 1.1–1.4 (`main.tex` lines 167–196): Fréchet and Gâteaux differentiability of
  convex functions on nonempty open convex subsets of locally convex spaces, and the classes
  $\mathrm{ASP}$, $\mathrm{WASP}$, $\mathrm{FDS}$, and $\mathrm{GDS}$.
- Theorem 1.5 (Sharp 1990): every separable Baire real topological
  linear space (not necessarily locally convex) is $\mathrm{WASP}$.
- Theorem 1.6 (Eyland–Sharp 1992): continuous seminorm characterizations
  of $\mathrm{GDS}$, $\mathrm{FDS}$, $\mathrm{WASP}$, and $\mathrm{ASP}$, together with the
  $\ell^2(\mathbb{N})$ counterexample (`exists_discontinuous_seminorm_nowhere_gateaux_lp2`)
  showing that continuity of the seminorm cannot be omitted.
- Proposition 1.7: global continuous convex function characterizations of
  $\mathrm{GDS}$ and $\mathrm{FDS}$.
- Definition and properties of asymptotic seminorms, Theorem 1.8 (Eyland–Sharp 1992), and
  Proposition 1.9: asymptotic seminorm and global continuous convex function characterizations of
  $\mathrm{WASP}$ and $\mathrm{ASP}$ on Baire locally convex spaces.
-/

namespace Papers.arxiv_2412_10221

public section

open Filter Set Topology
open scoped Pointwise NNReal ENNReal

section Definitions

/-- **Definition 1.1**: A convex function $f : D \to \mathbb{R}$ defined on a
nonempty open convex subset $D$ of a locally convex real topological vector space $E$ is
*Fréchet differentiable* (bornologically Fréchet differentiable) at $x_0 \in D$. -/
def IsConvexFrechetDifferentiableAt {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (D : Set E) (f : E → ℝ) (x₀ : E) : Prop :=
  ConvexOn ℝ D f ∧ x₀ ∈ D ∧ BornDifferentiableAt ℝ f x₀

/-- **Definition 1.1 supremum characterization**: $f$ is Fréchet differentiable at $x_0 \in D$ if
and only if there exists $f'(x_0) \in E'$ such that for every nonempty von Neumann bounded subset
$B \subset E$ and every $\varepsilon > 0$, there exists $\delta > 0$ such that for all
$0 < |t| < \delta$, the difference quotients on $B$ are bounded above and have supremum strictly
less than $\varepsilon$. -/
theorem isConvexFrechetDifferentiableAt_iff_csSup {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E]
    {D : Set E} {f : E → ℝ} (hf : ConvexOn ℝ D f) {x₀ : E} (hx₀ : x₀ ∈ D) :
    IsConvexFrechetDifferentiableAt D f x₀ ↔
      ∃ L : StrongDual ℝ E, ∀ (B : Set E), B.Nonempty → Bornology.IsVonNBounded ℝ B →
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < |t| → |t| < δ →
          BddAbove ((fun x ↦ |(f (x₀ + t • x) - f x₀) / t - L x|) '' B) ∧
            sSup ((fun x ↦ |(f (x₀ + t • x) - f x₀) / t - L x|) '' B) < ε := by
  refine ⟨fun ⟨_, _, L, hL⟩ ↦ ⟨L, hasBornFDerivAt_real_iff_csSup.mp hL⟩,
    fun ⟨L, hL⟩ ↦ ⟨hf, hx₀, L, hasBornFDerivAt_real_iff_csSup.mpr hL⟩⟩

/-- **Definition 1.2**: A convex function $f : D \to \mathbb{R}$ defined on a
nonempty open convex subset $D$ of a locally convex real topological vector space $E$ is
*Gâteaux differentiable* at $x_0 \in D$. -/
def IsConvexGateauxDifferentiableAt {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (D : Set E) (f : E → ℝ) (x₀ : E) : Prop :=
  ConvexOn ℝ D f ∧ x₀ ∈ D ∧ TVSGateauxDifferentiableAt ℝ f x₀

/-- **Definition 1.2 $\varepsilon$-$\delta$ characterization**: $f$ is Gâteaux differentiable at
$x_0 \in D$ if and only if there exists $f'(x_0) \in E'$ such that for every $x \in E$ and
$\varepsilon > 0$, there exists $\delta > 0$ with
$|(f(x_0 + t x) - f(x_0))/t - \langle f'(x_0), x \rangle| < \varepsilon$ whenever
$0 < |t| < \delta$. -/
theorem isConvexGateauxDifferentiableAt_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E]
    {D : Set E} {f : E → ℝ} (hf : ConvexOn ℝ D f) {x₀ : E} (hx₀ : x₀ ∈ D) :
    IsConvexGateauxDifferentiableAt D f x₀ ↔
      ∃ L : StrongDual ℝ E, ∀ (x : E) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ t : ℝ, 0 < |t| → |t| < δ → |(f (x₀ + t • x) - f x₀) / t - L x| < ε := by
  refine ⟨fun ⟨_, _, L, hL⟩ ↦ ⟨L, hasTVSGateauxDerivAt_real_iff.mp hL⟩,
    fun ⟨L, hL⟩ ↦ ⟨hf, hx₀, L, hasTVSGateauxDerivAt_real_iff.mpr hL⟩⟩

/-- Every Fréchet differentiability point of a convex function is a Gâteaux differentiability
point. -/
theorem IsConvexFrechetDifferentiableAt.isConvexGateauxDifferentiableAt {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousSMul ℝ E] {D : Set E} {f : E → ℝ} {x₀ : E}
    (h : IsConvexFrechetDifferentiableAt D f x₀) :
    IsConvexGateauxDifferentiableAt D f x₀ :=
  ⟨h.1, h.2.1, h.2.2.tvsGateauxDifferentiableAt⟩

/-- **Definition 1.3 (Asplund / $\mathrm{ASP}$)**: A locally convex space $E$ is
*Asplund* ($\mathrm{ASP}$) if every continuous convex function $f : D \to \mathbb{R}$ on a
nonempty open convex set $D \subset E$ is Fréchet differentiable on a dense $G_\delta$ subset
of $D$. -/
abbrev IsAsplundLCS (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] : Prop :=
  IsAsplundTVS E

/-- **Definition 1.3 (Weak Asplund / $\mathrm{WASP}$)**: A locally convex space
$E$ is *Weak Asplund* ($\mathrm{WASP}$) if every continuous convex function $f : D \to \mathbb{R}$
on a nonempty open convex set $D \subset E$ is Gâteaux differentiable on a dense $G_\delta$ subset
of $D$. -/
abbrev IsWeakAsplundLCS (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] : Prop :=
  IsWeakAsplundTVS E

/-- **Definition 1.4 (Fréchet Differentiability Space / $\mathrm{FDS}$)**: A
locally convex space $E$ is a *Fréchet Differentiability Space* ($\mathrm{FDS}$) if every
continuous convex function $f : D \to \mathbb{R}$ on a nonempty open convex set $D \subset E$ is
Fréchet differentiable on a dense subset of $D$. -/
abbrev IsFrechetDiffLCS (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] : Prop :=
  IsFrechetDiffTVS E

/-- **Definition 1.4 (Gâteaux Differentiability Space / $\mathrm{GDS}$)**: A
locally convex space $E$ is a *Gâteaux Differentiability Space* ($\mathrm{GDS}$) if every
continuous convex function $f : D \to \mathbb{R}$ on a nonempty open convex set $D \subset E$ is
Gâteaux differentiable on a dense subset of $D$. -/
abbrev IsGateauxDiffLCS (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] : Prop :=
  IsGateauxDiffTVS E

/-- Hierarchy among the four classes: $\mathrm{ASP} \implies \mathrm{WASP} \implies \mathrm{GDS}$
and $\mathrm{ASP} \implies \mathrm{FDS} \implies \mathrm{GDS}$. -/
theorem class_hierarchy (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousSMul ℝ E] :
    (IsAsplundLCS E → IsWeakAsplundLCS E) ∧
      (IsAsplundLCS E → IsFrechetDiffLCS E) ∧
      (IsWeakAsplundLCS E → IsGateauxDiffLCS E) ∧
      (IsFrechetDiffLCS E → IsGateauxDiffLCS E) :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

end Definitions

section SharpAndSeminormEquivalences

/-- **Theorem 1.5 (Sharp 1990, Theorem 2.1)**: Every separable Baire real
topological linear space (not necessarily locally convex) is $\mathrm{WASP}$. -/
theorem theorem_sharp (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [TopologicalSpace.SeparableSpace E]
    [BaireSpace E] : IsWeakAsplundLCS E :=
  IsWeakAsplundTVS.of_separableSpace_baireSpace E

/-- **Theorem 1.6 (forward directions (1)–(4), Eyland–Sharp 1992)**:
(1) If $E$ is $\mathrm{GDS}$, every continuous seminorm on $E$ is Gâteaux differentiable on a
    dense subset of $E$.
(2) If $E$ is $\mathrm{FDS}$, every continuous seminorm on $E$ is Fréchet differentiable on a
    dense subset of $E$.
(3) If $E$ is $\mathrm{WASP}$, every continuous seminorm on $E \times \mathbb{R}$ is Gâteaux
    differentiable on a dense $G_\delta$ subset of $E \times \mathbb{R}$.
(4) If $E$ is $\mathrm{ASP}$, every continuous seminorm on $E \times \mathbb{R}$ is Fréchet
    differentiable on a dense $G_\delta$ subset of $E \times \mathbb{R}$. -/
theorem theorem_eq1_forward (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] :
    (IsGateauxDiffLCS E →
      ∀ p : Seminorm ℝ E, Continuous p → Dense {x : E | TVSGateauxDifferentiableAt ℝ p x}) ∧
    (IsFrechetDiffLCS E →
      ∀ p : Seminorm ℝ E, Continuous p → Dense {x : E | BornDifferentiableAt ℝ p x}) ∧
    (IsWeakAsplundLCS E →
      ∀ q : Seminorm ℝ (E × ℝ), Continuous q →
        ∃ G : Set (E × ℝ), IsGδ G ∧ Dense G ∧ ∀ z ∈ G, TVSGateauxDifferentiableAt ℝ q z) ∧
    (IsAsplundLCS E →
      ∀ q : Seminorm ℝ (E × ℝ), Continuous q →
        ∃ G : Set (E × ℝ), IsGδ G ∧ Dense G ∧ ∀ z ∈ G, BornDifferentiableAt ℝ q z) := by
  have h_lift : ∀ (q : Seminorm ℝ (E × ℝ)) (hq : Continuous q) (G₁ : Set E),
      IsGδ G₁ → Dense G₁ →
      ∃ G : Set (E × ℝ), IsGδ G ∧ Dense G ∧ ∀ z ∈ G, z.2 ≠ 0 ∧ z.2⁻¹ • z.1 ∈ G₁ := by
    intro q _ G₁ hG₁_gδ hG₁_dense
    let U₀ : Set (E × ℝ) := Prod.snd ⁻¹' {0}ᶜ
    have hU₀ : IsOpen U₀ := isOpen_ne.preimage continuous_snd
    let scale : E × ℝ → E := fun z ↦ z.2⁻¹ • z.1
    have hscale : ContinuousOn scale U₀ := by
      refine ContinuousOn.smul ?_ continuous_fst.continuousOn
      exact continuous_snd.continuousOn.inv₀ fun z hz ↦ hz
    let G : Set (E × ℝ) := {z : E × ℝ | z.2 ≠ 0 ∧ z.2⁻¹ • z.1 ∈ G₁}
    refine ⟨G, ?_, ?_, fun z hz ↦ hz⟩
    · rcases hG₁_gδ with ⟨T, hTo, hTc, rfl⟩
      have hG_eq : G = U₀ ∩ ⋂₀ ((fun t : Set E ↦ U₀ ∩ (scale ⁻¹' t)) '' T) := by
        ext z
        simp only [G, U₀, scale, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_compl_iff,
          mem_singleton_iff, mem_sInter, mem_image, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂]
        exact ⟨fun ⟨hz2, hzG⟩ ↦ ⟨hz2, fun t ht ↦ ⟨hz2, hzG t ht⟩⟩,
          fun ⟨hz2, hall⟩ ↦ ⟨hz2, fun t ht ↦ (hall t ht).2⟩⟩
      rw [hG_eq]
      refine hU₀.isGδ.inter ⟨_, ?_, hTc.image _, rfl⟩
      rintro _ ⟨t, ht, rfl⟩
      exact hscale.isOpen_inter_preimage hU₀ (hTo t ht)
    · rw [dense_iff_inter_open]
      intro W hWo ⟨⟨x₀, r₀⟩, hx₀W⟩
      obtain ⟨r₁, hr₁, hx₀r₁⟩ : ∃ r₁ : ℝ, r₁ ≠ 0 ∧ (x₀, r₁) ∈ W := by
        by_cases hr₀ : r₀ = 0
        · subst hr₀
          have hW0 : {r : ℝ | (x₀, r) ∈ W} ∈ 𝓝 (0 : ℝ) :=
            (hWo.preimage (Continuous.prodMk_right x₀)).mem_nhds hx₀W
          rcases Metric.nhds_basis_ball.mem_iff.mp hW0 with ⟨δ, hδ, hsub⟩
          refine ⟨δ / 2, (half_pos hδ).ne', hsub ?_⟩
          simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
          exact half_lt_self hδ
        · exact ⟨r₀, hr₀, hx₀W⟩
      let Ux : Set E := {u : E | (r₁ • u, r₁) ∈ W}
      have hUx_open : IsOpen Ux :=
        hWo.preimage ((continuous_const_smul r₁).prodMk continuous_const)
      have hUx_ne : Ux.Nonempty := ⟨r₁⁻¹ • x₀, by
        change (r₁ • (r₁⁻¹ • x₀), r₁) ∈ W
        rwa [smul_inv_smul₀ hr₁]⟩
      obtain ⟨u, huUx, huG₁⟩ := dense_iff_inter_open.mp hG₁_dense Ux hUx_open hUx_ne
      refine ⟨(r₁ • u, r₁), huUx, hr₁, ?_⟩
      change r₁⁻¹ • (r₁ • u) ∈ G₁
      rwa [inv_smul_smul₀ hr₁]
  have hf_conv : ∀ q : Seminorm ℝ (E × ℝ), ConvexOn ℝ Set.univ (fun x : E ↦ q (x, 1)) := by
    intro q
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hpt : (a • x + b • y, (1 : ℝ)) = a • (x, (1 : ℝ)) + b • (y, (1 : ℝ)) := by
      ext
      · rfl
      · change (1 : ℝ) = a * 1 + b * 1; linarith
    dsimp only; rw [hpt]
    exact q.convexOn_univ.2 (mem_univ _) (mem_univ _) ha hb hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hE p hp
    exact isGateauxDiffTVS_iff_forall_univ.mp hE p hp p.convexOn_univ
  · intro hE p hp
    exact isFrechetDiffTVS_iff_forall_univ.mp hE p hp p.convexOn_univ
  · intro hE q hq
    obtain ⟨G₁, hG₁_gδ, hG₁_dense, hG₁_diff⟩ :=
      isWeakAsplundTVS_iff_forall_univ.mp hE (fun x ↦ q (x, 1))
        (hq.comp (Continuous.prodMk_left 1)) (hf_conv q)
    obtain ⟨G, hG_gδ, hG_dense, hG_mem⟩ := h_lift q hq G₁ hG₁_gδ hG₁_dense
    refine ⟨G, hG_gδ, hG_dense, fun z hz ↦ ?_⟩
    obtain ⟨hr, hu⟩ := hG_mem z hz
    have h1 := seminorm_gateaux_at_one q (hG₁_diff _ hu)
    have h2 := (seminorm_gateaux_smul_iff q (z.2⁻¹ • z.1, 1) hr).mpr h1
    have hzeq : z.2 • (z.2⁻¹ • z.1, (1 : ℝ)) = z := by
      ext
      · exact smul_inv_smul₀ hr z.1
      · simp
    rwa [hzeq] at h2
  · intro hE q hq
    obtain ⟨G₁, hG₁_gδ, hG₁_dense, hG₁_diff⟩ :=
      isAsplundTVS_iff_forall_univ.mp hE (fun x ↦ q (x, 1))
        (hq.comp (Continuous.prodMk_left 1)) (hf_conv q)
    obtain ⟨G, hG_gδ, hG_dense, hG_mem⟩ := h_lift q hq G₁ hG₁_gδ hG₁_dense
    refine ⟨G, hG_gδ, hG_dense, fun z hz ↦ ?_⟩
    obtain ⟨hr, hu⟩ := hG_mem z hz
    have h1 := seminorm_born_at_one q (hG₁_diff _ hu)
    have h2 := (seminorm_born_smul_iff q (z.2⁻¹ • z.1, 1) hr).mpr h1
    have hzeq : z.2 • (z.2⁻¹ • z.1, (1 : ℝ)) = z := by
      ext
      · exact smul_inv_smul₀ hr z.1
      · simp
    rwa [hzeq] at h2

/-- **Theorem 1.6 (backward cone reduction for (1)–(2))**: If every
continuous seminorm on $E \times \mathbb{R}$ is Gâteaux (resp. Fréchet) differentiable on a dense
subset of $E \times \mathbb{R}$, then $E$ is $\mathrm{GDS}$ (resp. $\mathrm{FDS}$). -/
theorem theorem_eq1_gds_fds_of_prod_seminorm (E : Type*) [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] :
    ((∀ q : Seminorm ℝ (E × ℝ), Continuous q →
        Dense {z : E × ℝ | TVSGateauxDifferentiableAt ℝ q z}) → IsGateauxDiffLCS E) ∧
    ((∀ q : Seminorm ℝ (E × ℝ), Continuous q →
        Dense {z : E × ℝ | BornDifferentiableAt ℝ q z}) → IsFrechetDiffLCS E) := by
  refine ⟨fun hq ↦ isGateauxDiffTVS_iff_forall_univ.mpr fun f hf_cont hf_conv ↦ ?_,
    fun hq ↦ isFrechetDiffTVS_iff_forall_univ.mpr fun f hf_cont hf_conv ↦ ?_⟩
  · rw [dense_iff_inter_open]
    intro U hUo ⟨x₀, hx₀U⟩
    obtain ⟨p₀, q_h, hp₀_cont, hq_cont, hq_eq⟩ :=
      exists_cone_seminorm_of_convex f hf_cont hf_conv x₀
    let W₀ : Set E := {u : E | p₀ u < 1 / 2}
    have hW₀_open : IsOpen W₀ := isOpen_lt hp₀_cont continuous_const
    let U₀ : Set (E × ℝ) := Prod.snd ⁻¹' Set.Ioi (0 : ℝ)
    have hU₀_open : IsOpen U₀ := isOpen_Ioi.preimage continuous_snd
    let scale : E × ℝ → E := fun z ↦ z.2⁻¹ • z.1
    have hscale : ContinuousOn scale U₀ :=
      (continuous_snd.continuousOn.inv₀ fun _ hz ↦ ne_of_gt hz).smul continuous_fst.continuousOn
    let O : Set (E × ℝ) := U₀ ∩ (scale ⁻¹' (W₀ ∩ ((fun u : E ↦ x₀ + u) ⁻¹' U)))
    have hO_open : IsOpen O :=
      hscale.isOpen_inter_preimage hU₀_open
        (hW₀_open.inter (hUo.preimage (continuous_const_add x₀)))
    have hO_ne : O.Nonempty := ⟨(0, 1), by
      refine ⟨show (0 : ℝ) < 1 from zero_lt_one, ?_, ?_⟩
      · change p₀ ((1 : ℝ)⁻¹ • (0 : E)) < 1 / 2; simp
      · change x₀ + (1 : ℝ)⁻¹ • (0 : E) ∈ U; simpa using hx₀U⟩
    obtain ⟨⟨v, r⟩, ⟨hr, huW₀, huU⟩, hdiff⟩ :=
      dense_iff_inter_open.mp (hq q_h hq_cont) O hO_open hO_ne
    have hr_ne : r ≠ 0 := ne_of_gt hr
    have h1 := (seminorm_gateaux_smul_iff q_h (r⁻¹ • v, 1) hr_ne).mp (by
      have hzeq : r • (r⁻¹ • v, (1 : ℝ)) = (v, r) := by
        ext
        · exact smul_inv_smul₀ hr_ne v
        · simp
      rwa [hzeq])
    let u : E := r⁻¹ • v
    have h2 : TVSGateauxDifferentiableAt ℝ (fun w : E ↦ q_h (w, 1)) u := by
      obtain ⟨L, hL⟩ := h1
      refine ⟨L.comp ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ)), fun w ↦ ?_⟩
      have hLw := hL (w, 0)
      simpa [HasLineDerivAt, Prod.add_def, Prod.smul_def] using hLw
    have h3 : TVSGateauxDifferentiableAt ℝ (fun w : E ↦ f (x₀ + w) - f x₀ + 9 / 2) u :=
      h2.congr_of_isOpen hq_eq hW₀_open huW₀
    have h4 : TVSGateauxDifferentiableAt ℝ (fun w : E ↦ f (x₀ + w)) u := by
      obtain ⟨L₃, hL₃⟩ := h3
      refine ⟨L₃, fun w ↦ ?_⟩
      have hw := hL₃ w
      simpa [HasLineDerivAt, add_sub_add_right_eq_sub] using hw
    refine ⟨x₀ + u, huU, ?_⟩
    obtain ⟨L, hL⟩ := h4
    refine ⟨L, fun w ↦ ?_⟩
    simpa [HasLineDerivAt, add_assoc] using hL w
  · rw [dense_iff_inter_open]
    intro U hUo ⟨x₀, hx₀U⟩
    obtain ⟨p₀, q_h, hp₀_cont, hq_cont, hq_eq⟩ :=
      exists_cone_seminorm_of_convex f hf_cont hf_conv x₀
    let W₀ : Set E := {u : E | p₀ u < 1 / 2}
    have hW₀_open : IsOpen W₀ := isOpen_lt hp₀_cont continuous_const
    let U₀ : Set (E × ℝ) := Prod.snd ⁻¹' Set.Ioi (0 : ℝ)
    have hU₀_open : IsOpen U₀ := isOpen_Ioi.preimage continuous_snd
    let scale : E × ℝ → E := fun z ↦ z.2⁻¹ • z.1
    have hscale : ContinuousOn scale U₀ :=
      (continuous_snd.continuousOn.inv₀ fun _ hz ↦ ne_of_gt hz).smul continuous_fst.continuousOn
    let O : Set (E × ℝ) := U₀ ∩ (scale ⁻¹' (W₀ ∩ ((fun u : E ↦ x₀ + u) ⁻¹' U)))
    have hO_open : IsOpen O :=
      hscale.isOpen_inter_preimage hU₀_open
        (hW₀_open.inter (hUo.preimage (continuous_const_add x₀)))
    have hO_ne : O.Nonempty := ⟨(0, 1), by
      refine ⟨show (0 : ℝ) < 1 from zero_lt_one, ?_, ?_⟩
      · change p₀ ((1 : ℝ)⁻¹ • (0 : E)) < 1 / 2; simp
      · change x₀ + (1 : ℝ)⁻¹ • (0 : E) ∈ U; simpa using hx₀U⟩
    obtain ⟨⟨v, r⟩, ⟨hr, huW₀, huU⟩, hdiff⟩ :=
      dense_iff_inter_open.mp (hq q_h hq_cont) O hO_open hO_ne
    have hr_ne : r ≠ 0 := ne_of_gt hr
    have h1 := (seminorm_born_smul_iff q_h (r⁻¹ • v, 1) hr_ne).mp (by
      have hzeq : r • (r⁻¹ • v, (1 : ℝ)) = (v, r) := by
        ext
        · exact smul_inv_smul₀ hr_ne v
        · simp
      rwa [hzeq])
    let u : E := r⁻¹ • v
    have h2 : BornDifferentiableAt ℝ (fun w : E ↦ q_h (w, 1)) u := by
      obtain ⟨L, hL⟩ := h1
      let emb : E →L[ℝ] E × ℝ := (ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ)
      refine ⟨L.comp emb, fun B hB V hV ↦ ?_⟩
      filter_upwards [hL (emb '' B) (hB.image emb) V hV] with t ht x hx
      have hmem := ht (emb x) (mem_image_of_mem emb hx)
      simpa [emb, Prod.add_def, Prod.smul_def] using hmem
    have h3 : BornDifferentiableAt ℝ (fun w : E ↦ f (x₀ + w) - f x₀ + 9 / 2) u :=
      h2.congr_of_isOpen hq_eq hW₀_open huW₀
    obtain ⟨L, hL⟩ := h3
    have h4 : HasBornFDerivAt (fun w : E ↦ f (x₀ + w)) L u :=
      fun B hB V hV ↦ (hL B hB V hV).mono fun t ht x hx ↦ by
        have heq : t⁻¹ • (f (x₀ + (u + t • x)) - f (x₀ + u)) - L x =
            t⁻¹ • ((fun w : E ↦ f (x₀ + w) - f x₀ + 9 / 2) (u + t • x) -
              (fun w : E ↦ f (x₀ + w) - f x₀ + 9 / 2) u) - L x := by
          dsimp only; congr 2; ring
        exact heq.symm ▸ ht x hx
    refine ⟨x₀ + u, huU, L, fun B hB V hV ↦ (hL B hB V hV).mono fun t ht x hx ↦ ?_⟩
    have heq : t⁻¹ • (f ((x₀ + u) + t • x) - f (x₀ + u)) - L x =
        t⁻¹ • ((fun w : E ↦ f (x₀ + w) - f x₀ + 9 / 2) (u + t • x) -
          (fun w : E ↦ f (x₀ + w) - f x₀ + 9 / 2) u) - L x := by
      dsimp only
      rw [add_assoc x₀ u (t • x)]
      congr 2; ring
    exact heq.symm ▸ ht x hx

private lemma continuous_sSup_Icc {E : Type*} [TopologicalSpace E]
    (g : E → ℝ → ℝ) (hg_cont : Continuous (fun z : E × ℝ ↦ g z.1 z.2))
    (a b : ℝ) (hab : a ≤ b) :
    Continuous (fun x : E ↦ sSup (g x '' Icc a b)) := by
  have hK_ne : (Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
  have hg_cont_s : ∀ x : E, Continuous (g x) := fun x ↦
    hg_cont.comp (Continuous.prodMk_right x)
  have hφ_max : ∀ x : E, ∃ s_x ∈ Icc a b,
      sSup (g x '' Icc a b) = g x s_x ∧ ∀ s ∈ Icc a b, g x s ≤ sSup (g x '' Icc a b) := fun x ↦ by
    obtain ⟨s_x, hs_xK, hmax⟩ := isCompact_Icc.exists_isMaxOn hK_ne (hg_cont_s x).continuousOn
    have hsup : sSup (g x '' Icc a b) = g x s_x :=
      le_antisymm (csSup_le (hK_ne.image _) (Set.forall_mem_image.mpr hmax))
        (le_csSup (isCompact_Icc.image (hg_cont_s x)).bddAbove (Set.mem_image_of_mem _ hs_xK))
    exact ⟨s_x, hs_xK, hsup, fun s hs ↦ hsup ▸ hmax hs⟩
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have h_cover : ∀ s ∈ Icc a b, ∃ (Vs : Set E) (Js : Set ℝ),
      x ∈ Vs ∧ IsOpen Vs ∧ s ∈ Js ∧ IsOpen Js ∧
      ∀ y ∈ Vs, ∀ t ∈ Js, |g y t - g x s| < ε / 2 := by
    intro s _
    have hnhds : {z : E × ℝ | dist (g z.1 z.2) (g x s) < ε / 2} ∈ 𝓝 (x, s) :=
      Metric.tendsto_nhds.mp (hg_cont.tendsto (x, s)) (ε / 2) (half_pos hε)
    rw [nhds_prod_eq] at hnhds
    obtain ⟨p_vj, h_vj_prop, hsub_VJ⟩ :=
      ((nhds_basis_opens x).prod (nhds_basis_opens s)).mem_iff.mp hnhds
    rcases p_vj with ⟨Vs, Js⟩
    rcases h_vj_prop with ⟨⟨hxV, hVo⟩, ⟨hsJ, hJo⟩⟩
    exact ⟨Vs, Js, hxV, hVo, hsJ, hJo, fun y hy t ht ↦ by
      simpa [Real.dist_eq] using hsub_VJ (mk_mem_prod hy ht)⟩
  choose Vs Js hxV hVo hsJ hJo hbound using
    fun s : Icc a b ↦ h_cover (Subtype.val s) (Subtype.property s)
  obtain ⟨F, hF_cov⟩ := isCompact_Icc.elim_finite_subcover (fun s : Icc a b ↦ Js s)
    (fun s ↦ hJo s) (fun s hs ↦ Set.mem_iUnion.mpr ⟨⟨s, hs⟩, hsJ ⟨s, hs⟩⟩)
  let V : Set E := ⋂ i ∈ F, Vs i
  have hVo_all : IsOpen V := isOpen_biInter_finset fun i _ ↦ hVo i
  have hxV_all : x ∈ V := Set.mem_iInter₂.mpr fun i _ ↦ hxV i
  filter_upwards [hVo_all.mem_nhds hxV_all] with y hyV
  rw [Real.dist_eq, abs_lt]
  obtain ⟨sx, hsxK, hφx_eq, hφx_le⟩ := hφ_max x
  obtain ⟨sy, hsyK, hφy_eq, hφy_le⟩ := hφ_max y
  obtain ⟨i, hiF, hsx_Ji⟩ := Set.mem_iUnion₂.mp (hF_cov hsxK)
  obtain ⟨j, hjF, hsy_Jj⟩ := Set.mem_iUnion₂.mp (hF_cov hsyK)
  have hy_Vi : y ∈ Vs i := Set.mem_iInter₂.mp hyV i hiF
  have hy_Vj : y ∈ Vs j := Set.mem_iInter₂.mp hyV j hjF
  have hb1 := abs_lt.mp (hbound i x (hxV i) sx hsx_Ji)
  have hb2 := abs_lt.mp (hbound i y hy_Vi (Subtype.val i) (hsJ i))
  have hb3 := abs_lt.mp (hbound j y hy_Vj sy hsy_Jj)
  have hφy_ge : g y (Subtype.val i) ≤ sSup (g y '' Icc a b) :=
    hφy_le (Subtype.val i) (Subtype.property i)
  have hφx_ge : g x (Subtype.val j) ≤ sSup (g x '' Icc a b) :=
    hφx_le (Subtype.val j) (Subtype.property j)
  constructor <;> linarith

private lemma eylandSharp_prod_real_setup {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E]
    (f : E × ℝ → ℝ) (hf_cont : Continuous f) (hf_conv : ConvexOn ℝ Set.univ f)
    (W : Set (E × ℝ)) (hWo : IsOpen W) (hWne : W.Nonempty) :
    ∃ (U : Set E) (t₁ r M : ℝ) (φ : E → ℝ),
      IsOpen U ∧ U.Nonempty ∧ 0 < r ∧ 0 < M ∧
      U ×ˢ Icc (t₁ - r) (t₁ + r) ⊆ W ∧
      ConvexOn ℝ Set.univ φ ∧ Continuous φ ∧
      (∀ x ∈ U, ∃ s₀ ∈ Ioo (t₁ - r) (t₁ + r),
        φ x = f (x, s₀) - M * (s₀ - t₁) ^ 2 ∧
        ∀ s ∈ Icc (t₁ - r) (t₁ + r), f (x, s) - M * (s - t₁) ^ 2 ≤ φ x) ∧
      (∀ (x : E) (s : ℝ), s ∈ Icc (t₁ - r) (t₁ + r) →
        f (x, s) - M * (s - t₁) ^ 2 ≤ φ x) := by
  rcases hWne with ⟨⟨x₁, t₁⟩, hW₁⟩
  have hO₁ : {z : E × ℝ | dist (f z) (f (x₁, t₁)) < 1} ∈ 𝓝 (x₁, t₁) :=
    Metric.tendsto_nhds.mp (hf_cont.tendsto (x₁, t₁)) 1 zero_lt_one
  have hWO₁ : W ∩ {z : E × ℝ | dist (f z) (f (x₁, t₁)) < 1} ∈ 𝓝 (x₁, t₁) :=
    Filter.inter_mem (hWo.mem_nhds hW₁) hO₁
  rw [nhds_prod_eq] at hWO₁
  obtain ⟨p_nbhd, h_nbhd_prop, hsub⟩ :=
    ((nhds_basis_opens x₁).prod Metric.nhds_basis_ball).mem_iff.mp hWO₁
  rcases p_nbhd with ⟨U, δ⟩
  rcases h_nbhd_prop with ⟨⟨hx₁U, hUo⟩, hδ_pos⟩
  let r : ℝ := δ / 2
  have hr_pos : 0 < r := half_pos hδ_pos
  let M : ℝ := 4 / r ^ 2
  have hM_pos : 0 < M := div_pos (by norm_num) (sq_pos_of_pos hr_pos)
  have hK_ne : (Icc (t₁ - r) (t₁ + r)).Nonempty := ⟨t₁, by linarith, by linarith⟩
  have hK_ball : Icc (t₁ - r) (t₁ + r) ⊆ Metric.ball t₁ δ := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    rcases hs with ⟨hs1, hs2⟩
    dsimp only [r] at hs1 hs2
    constructor <;> linarith
  have hUK_sub : U ×ˢ Icc (t₁ - r) (t₁ + r) ⊆ W ∩ {z : E × ℝ | dist (f z) (f (x₁, t₁)) < 1} :=
    (Set.prod_mono_right hK_ball).trans hsub
  let g : E → ℝ → ℝ := fun x s ↦ f (x, s) - M * (s - t₁) ^ 2
  let φ : E → ℝ := fun x ↦ sSup (g x '' Icc (t₁ - r) (t₁ + r))
  have hg_cont_s : ∀ x : E, Continuous (g x) := fun x ↦
    (hf_cont.comp (Continuous.prodMk_right x)).sub
      (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))
  have hφ_max : ∀ x : E, ∃ s_x ∈ Icc (t₁ - r) (t₁ + r),
      φ x = g x s_x ∧ ∀ s ∈ Icc (t₁ - r) (t₁ + r), g x s ≤ φ x := fun x ↦ by
    obtain ⟨s_x, hs_xK, hmax⟩ := isCompact_Icc.exists_isMaxOn hK_ne (hg_cont_s x).continuousOn
    have hsup : φ x = g x s_x :=
      le_antisymm (csSup_le (hK_ne.image _) (Set.forall_mem_image.mpr hmax))
        (le_csSup (isCompact_Icc.image (hg_cont_s x)).bddAbove (Set.mem_image_of_mem _ hs_xK))
    exact ⟨s_x, hs_xK, hsup, fun s hs ↦ hsup ▸ hmax hs⟩
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    obtain ⟨s, hsK, hφ_eq, _⟩ := hφ_max (a • x + b • y)
    obtain ⟨_, _, _, hle_x⟩ := hφ_max x
    obtain ⟨_, _, _, hle_y⟩ := hφ_max y
    have hpt : (a • x + b • y, s) = a • (x, s) + b • (y, s) := by
      ext
      · rfl
      · change s = a * s + b * s
        calc s = (a + b) * s := by rw [hab, one_mul]
          _ = a * s + b * s := add_mul a b s
    have hf_ab := hf_conv.2 (mem_univ (x, s)) (mem_univ (y, s)) ha hb hab
    rw [← hpt] at hf_ab
    have hquad : M * (s - t₁) ^ 2 = a * (M * (s - t₁) ^ 2) + b * (M * (s - t₁) ^ 2) := by
      calc
        M * (s - t₁) ^ 2 = (a + b) * (M * (s - t₁) ^ 2) := by rw [hab, one_mul]
        _ = a * (M * (s - t₁) ^ 2) + b * (M * (s - t₁) ^ 2) := by ring
    have hgx := hle_x s hsK
    have hgy := hle_y s hsK
    dsimp only [g, smul_eq_mul] at hφ_eq hf_ab hgx hgy
    simp only [smul_eq_mul]
    nlinarith
  have hg_joint : Continuous (fun z : E × ℝ ↦ g z.1 z.2) :=
    hf_cont.sub (continuous_const.mul ((continuous_snd.sub continuous_const).pow 2))
  have hφ_cont : Continuous φ :=
    continuous_sSup_Icc g hg_joint (t₁ - r) (t₁ + r) (by linarith)
  refine ⟨U, t₁, r, M, φ, hUo, ⟨x₁, hx₁U⟩, hr_pos, hM_pos,
    hUK_sub.trans Set.inter_subset_left, hφ_conv, hφ_cont, fun x hxU ↦ ?_,
    fun x s hs ↦ ?_⟩
  · obtain ⟨s₀, hs₀K, hφ_eq, hle_all⟩ := hφ_max x
    have h_at_t₁ : f (x₁, t₁) - 1 < g x t₁ := by
      have ht₁K : t₁ ∈ Icc (t₁ - r) (t₁ + r) := ⟨by linarith, by linarith⟩
      have hdist : dist (f (x, t₁)) (f (x₁, t₁)) < 1 :=
        (hUK_sub (mk_mem_prod hxU ht₁K)).2
      rw [Real.dist_eq, abs_lt] at hdist
      dsimp only [g]
      linarith [show M * (t₁ - t₁) ^ 2 = 0 by ring]
    have h_end_lt : ∀ s ∈ Icc (t₁ - r) (t₁ + r), (s - t₁) ^ 2 = r ^ 2 → g x s < g x t₁ := by
      intro s hsK hsq
      have hdist : dist (f (x, s)) (f (x₁, t₁)) < 1 := (hUK_sub (mk_mem_prod hxU hsK)).2
      rw [Real.dist_eq, abs_lt] at hdist
      have hM4 : M * (s - t₁) ^ 2 = 4 := by
        rw [hsq]
        dsimp only [M]
        exact div_mul_cancel₀ 4 (pow_ne_zero 2 hr_pos.ne')
      dsimp only [g] at h_at_t₁ ⊢
      linarith
    have hs₀_ne_lo : s₀ ≠ t₁ - r := fun h ↦ by
      have hlt := h_end_lt s₀ hs₀K (by rw [h]; ring)
      have hge : g x t₁ ≤ φ x := hle_all t₁ ⟨by linarith, by linarith⟩
      linarith
    have hs₀_ne_hi : s₀ ≠ t₁ + r := fun h ↦ by
      have hlt := h_end_lt s₀ hs₀K (by rw [h]; ring)
      have hge : g x t₁ ≤ φ x := hle_all t₁ ⟨by linarith, by linarith⟩
      linarith
    rcases hs₀K with ⟨hs₀_lo, hs₀_hi⟩
    have hs₀_Ioo : s₀ ∈ Ioo (t₁ - r) (t₁ + r) :=
      ⟨lt_of_le_of_ne hs₀_lo hs₀_ne_lo.symm, lt_of_le_of_ne hs₀_hi hs₀_ne_hi⟩
    exact ⟨s₀, hs₀_Ioo, hφ_eq, hle_all⟩
  · obtain ⟨_, _, _, hle_all⟩ := hφ_max x
    exact hle_all s hs

/-- **Eyland–Sharp 1992, Proposition 3.2 (cited in Section 2, `main.tex:284`)**: For every locally
convex space $E$, if $E$ is $\mathrm{GDS}$ (respectively, $\mathrm{FDS}$), then
$E \times \mathbb{R}$ is $\mathrm{GDS}$ (respectively, $\mathrm{FDS}$). -/
theorem eylandSharp_prod_real (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] :
    (IsGateauxDiffLCS E → IsGateauxDiffLCS (E × ℝ)) ∧
      (IsFrechetDiffLCS E → IsFrechetDiffLCS (E × ℝ)) := by
  refine ⟨fun hE ↦ isGateauxDiffTVS_iff_forall_univ.mpr fun f hf_cont hf_conv ↦ ?_,
    fun hE ↦ isFrechetDiffTVS_iff_forall_univ.mpr fun f hf_cont hf_conv ↦ ?_⟩
  · rw [dense_iff_inter_open]
    intro W hWo hWne
    obtain ⟨U, t₁, r, M, φ, hUo, hUne, hr_pos, _, hUK_sub, hφ_conv, hφ_cont, hmax_prop,
      h_le_global⟩ := eylandSharp_prod_real_setup f hf_cont hf_conv W hWo hWne
    have hφ_dense := isGateauxDiffTVS_iff_forall_univ.mp hE φ hφ_cont hφ_conv
    obtain ⟨x₀, hx₀U, hφ_diff⟩ := dense_iff_inter_open.mp hφ_dense U hUo hUne
    obtain ⟨s₀, hs₀_Ioo, hφ_eq, hle_all⟩ := hmax_prop x₀ hx₀U
    have hx_conv : ConvexOn ℝ Set.univ (fun x : E ↦ f (x, s₀) - M * (s₀ - t₁) ^ 2) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have hpt : (a • x + b • y, s₀) = a • (x, s₀) + b • (y, s₀) := by
        ext
        · rfl
        · change s₀ = a * s₀ + b * s₀
          calc s₀ = (a + b) * s₀ := by rw [hab, one_mul]
            _ = a * s₀ + b * s₀ := add_mul a b s₀
      have hf_ab := hf_conv.2 (mem_univ (x, s₀)) (mem_univ (y, s₀)) ha hb hab
      rw [← hpt] at hf_ab
      dsimp only [smul_eq_mul] at hf_ab ⊢
      nlinarith [show M * (s₀ - t₁) ^ 2 = (a + b) * (M * (s₀ - t₁) ^ 2) by rw [hab, one_mul]]
    have hx_diff0 : TVSGateauxDifferentiableAt ℝ (fun x : E ↦ f (x, s₀) - M * (s₀ - t₁) ^ 2) x₀ :=
      convexOn_tvsGateauxDifferentiableAt_of_le isOpen_univ (mem_univ x₀) hx_conv
        (fun x _ ↦ h_le_global x s₀ (Ioo_subset_Icc_self hs₀_Ioo)) hφ_eq.symm hφ_diff
    obtain ⟨L₁, hL₁⟩ := hx_diff0
    have hL₁' : HasTVSGateauxDerivAt (fun x : E ↦ f (x, s₀)) L₁ x₀ :=
      hasTVSGateauxDerivAt_real_iff.mpr fun v ε hε ↦ by
        obtain ⟨δ, hδ, hs⟩ := hasTVSGateauxDerivAt_real_iff.mp hL₁ v ε hε
        refine ⟨δ, hδ, fun t ht₀ ht ↦ ?_⟩
        have hrew : (f (x₀ + t • v, s₀) - f (x₀, s₀)) / t - L₁ v =
            ((f (x₀ + t • v, s₀) - M * (s₀ - t₁) ^ 2) -
              (f (x₀, s₀) - M * (s₀ - t₁) ^ 2)) / t - L₁ v := by ring
        rw [hrew]; exact hs t ht₀ ht
    have hs_conv : ConvexOn ℝ (Ioo (t₁ - r) (t₁ + r)) (fun s : ℝ ↦ f (x₀, s)) := by
      refine ⟨convex_Ioo _ _, fun s _ s' _ a b ha hb hab ↦ ?_⟩
      have hpt : (x₀, a • s + b • s') = a • (x₀, s) + b • (x₀, s') := by
        ext
        · change x₀ = a • x₀ + b • x₀
          rw [← add_smul, hab, one_smul]
        · rfl
      have hf_ab := hf_conv.2 (mem_univ (x₀, s)) (mem_univ (x₀, s')) ha hb hab
      rw [← hpt] at hf_ab
      exact hf_ab
    have hs_le : ∀ s ∈ Ioo (t₁ - r) (t₁ + r), f (x₀, s) ≤ φ x₀ + M * (s - t₁) ^ 2 := fun s hs ↦ by
      linarith [hle_all s (Ioo_subset_Icc_self hs)]
    have hs_eq : f (x₀, s₀) = φ x₀ + M * (s₀ - t₁) ^ 2 := by linarith
    have hs_diff : TVSGateauxDifferentiableAt ℝ (fun s : ℝ ↦ f (x₀, s)) s₀ :=
      convexOn_tvsGateauxDifferentiableAt_of_le isOpen_Ioo hs₀_Ioo hs_conv hs_le hs_eq
        (quad_bornDifferentiableAt (φ x₀) M t₁ s₀).tvsGateauxDifferentiableAt
    obtain ⟨L₂, hL₂⟩ := hs_diff
    refine ⟨(x₀, s₀), hUK_sub (mk_mem_prod hx₀U (Ioo_subset_Icc_self hs₀_Ioo)),
      ⟨_, convexOn_prod_real_gateaux hf_conv x₀ s₀ hL₁' hL₂⟩⟩
  · rw [dense_iff_inter_open]
    intro W hWo hWne
    obtain ⟨U, t₁, r, M, φ, hUo, hUne, hr_pos, _, hUK_sub, hφ_conv, hφ_cont, hmax_prop,
      h_le_global⟩ := eylandSharp_prod_real_setup f hf_cont hf_conv W hWo hWne
    have hφ_dense := isFrechetDiffTVS_iff_forall_univ.mp hE φ hφ_cont hφ_conv
    obtain ⟨x₀, hx₀U, hφ_diff⟩ := dense_iff_inter_open.mp hφ_dense U hUo hUne
    obtain ⟨s₀, hs₀_Ioo, hφ_eq, hle_all⟩ := hmax_prop x₀ hx₀U
    have hx_conv : ConvexOn ℝ Set.univ (fun x : E ↦ f (x, s₀) - M * (s₀ - t₁) ^ 2) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have hpt : (a • x + b • y, s₀) = a • (x, s₀) + b • (y, s₀) := by
        ext
        · rfl
        · change s₀ = a * s₀ + b * s₀
          calc s₀ = (a + b) * s₀ := by rw [hab, one_mul]
            _ = a * s₀ + b * s₀ := add_mul a b s₀
      have hf_ab := hf_conv.2 (mem_univ (x, s₀)) (mem_univ (y, s₀)) ha hb hab
      rw [← hpt] at hf_ab
      dsimp only [smul_eq_mul] at hf_ab ⊢
      nlinarith [show M * (s₀ - t₁) ^ 2 = (a + b) * (M * (s₀ - t₁) ^ 2) by rw [hab, one_mul]]
    have hx_diff0 : BornDifferentiableAt ℝ (fun x : E ↦ f (x, s₀) - M * (s₀ - t₁) ^ 2) x₀ :=
      convexOn_bornDifferentiableAt_of_le isOpen_univ (mem_univ x₀) hx_conv
        (fun x _ ↦ h_le_global x s₀ (Ioo_subset_Icc_self hs₀_Ioo)) hφ_eq.symm hφ_diff
    obtain ⟨L₁, hL₁⟩ := hx_diff0
    have hL₁' : HasBornFDerivAt (fun x : E ↦ f (x, s₀)) L₁ x₀ :=
      fun B hB V hV ↦ (hL₁ B hB V hV).mono fun t ht x hx ↦ by
        dsimp only at ht
        have hrew : t⁻¹ • (f (x₀ + t • x, s₀) - f (x₀, s₀)) - L₁ x =
            t⁻¹ • ((f (x₀ + t • x, s₀) - M * (s₀ - t₁) ^ 2) -
              (f (x₀, s₀) - M * (s₀ - t₁) ^ 2)) - L₁ x := by
          simp only [smul_eq_mul]; ring
        rw [hrew]
        exact ht x hx
    have hs_conv : ConvexOn ℝ (Ioo (t₁ - r) (t₁ + r)) (fun s : ℝ ↦ f (x₀, s)) := by
      refine ⟨convex_Ioo _ _, fun s _ s' _ a b ha hb hab ↦ ?_⟩
      have hpt : (x₀, a • s + b • s') = a • (x₀, s) + b • (x₀, s') := by
        ext
        · change x₀ = a • x₀ + b • x₀
          rw [← add_smul, hab, one_smul]
        · rfl
      have hf_ab := hf_conv.2 (mem_univ (x₀, s)) (mem_univ (x₀, s')) ha hb hab
      rw [← hpt] at hf_ab
      exact hf_ab
    have hs_le : ∀ s ∈ Ioo (t₁ - r) (t₁ + r), f (x₀, s) ≤ φ x₀ + M * (s - t₁) ^ 2 := fun s hs ↦ by
      linarith [hle_all s (Ioo_subset_Icc_self hs)]
    have hs_eq : f (x₀, s₀) = φ x₀ + M * (s₀ - t₁) ^ 2 := by linarith
    have hs_diff : BornDifferentiableAt ℝ (fun s : ℝ ↦ f (x₀, s)) s₀ :=
      convexOn_bornDifferentiableAt_of_le isOpen_Ioo hs₀_Ioo hs_conv hs_le hs_eq
        (quad_bornDifferentiableAt (φ x₀) M t₁ s₀)
    obtain ⟨L₂, hL₂⟩ := hs_diff
    refine ⟨(x₀, s₀), hUK_sub (mk_mem_prod hx₀U (Ioo_subset_Icc_self hs₀_Ioo)),
      ⟨_, convexOn_prod_real_born hf_conv x₀ s₀ hL₁' hL₂⟩⟩

private lemma kuratowski_open_cone {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousSMul ℝ E] [BaireSpace E]
    {W₁ : Set E} (hW₁_open : IsOpen W₁) {G_q : Set (E × ℝ)}
    (hGq_gδ : IsGδ G_q) (hGq_dense : Dense G_q) :
    ∃ R : Set W₁, IsGδ R ∧ Dense R ∧
      ∀ u ∈ R, ∃ r : ℝ, 0 < r ∧ (r • u.1, r) ∈ G_q := by
  have : BaireSpace W₁ := hW₁_open.baireSpace
  have : BaireSpace (Ioi (0 : ℝ)) := isOpen_Ioi.baireSpace
  rcases isGδ_iff_eq_iInter_nat.mp hGq_gδ with ⟨U_nat, hUo_nat, rfl⟩
  let φ_map : W₁ × Ioi (0 : ℝ) → E × ℝ := fun p ↦ (p.2.1 • p.1.1, p.2.1)
  have hφ_cont : Continuous φ_map :=
    (continuous_snd.subtype_val.smul continuous_fst.subtype_val).prodMk
      continuous_snd.subtype_val
  let P : Set (E × ℝ) := {z : E × ℝ | 0 < z.2 ∧ z.2⁻¹ • z.1 ∈ W₁}
  have hP_open : IsOpen P :=
    ((continuous_snd.continuousOn.inv₀ fun _ hz ↦ ne_of_gt hz).smul
      continuous_fst.continuousOn).isOpen_inter_preimage
        (isOpen_Ioi.preimage continuous_snd) hW₁_open
  let ψ_homeo : W₁ × Ioi (0 : ℝ) ≃ₜ P :=
    { toFun := fun p ↦ ⟨φ_map p, mem_Ioi.mp p.2.2, by
        dsimp only [φ_map]
        rw [inv_smul_smul₀ (ne_of_gt (mem_Ioi.mp p.2.2))]
        exact p.1.2⟩
      invFun := fun z ↦ (⟨z.1.2⁻¹ • z.1.1, z.2.2⟩, ⟨z.1.2, z.2.1⟩)
      left_inv := fun ⟨⟨u, hu⟩, ⟨r, hr⟩⟩ ↦ by
        ext
        · exact inv_smul_smul₀ (ne_of_gt hr) u
        · rfl
      right_inv := fun ⟨⟨v, r⟩, hr, hv⟩ ↦ by
        ext
        · exact smul_inv_smul₀ (ne_of_gt hr) v
        · rfl
      continuous_toFun := hφ_cont.subtype_mk _
      continuous_invFun :=
        ((((continuous_snd.comp continuous_subtype_val).inv₀ fun z : P ↦ ne_of_gt z.2.1).smul
          (continuous_fst.comp continuous_subtype_val)).subtype_mk _).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _) }
  have hφ_open : IsOpenMap φ_map := fun U hUo ↦ by
    have heq : φ_map '' U = Subtype.val '' (ψ_homeo '' U) := by
      ext z
      simp only [mem_image, Subtype.exists, exists_and_right, exists_eq_right]
      refine ⟨?_, fun ⟨_, p, hpU, hpz⟩ ↦ ⟨p, hpU, congrArg Subtype.val hpz⟩⟩
      rintro ⟨p, hpU, rfl⟩
      exact ⟨⟨mem_Ioi.mp p.2.2, by
        dsimp only [φ_map]
        rw [inv_smul_smul₀ (ne_of_gt (mem_Ioi.mp p.2.2))]
        exact p.1.2⟩, p, hpU, rfl⟩
    rw [heq]
    exact hP_open.isOpenMap_subtype_val _ (ψ_homeo.isOpenMap U hUo)
  have hφ_dense : ∀ U : Set (E × ℝ), IsOpen U → Dense U → Dense (φ_map ⁻¹' U) := by
    intro U hUo hUd
    rw [dense_iff_inter_open]
    intro A hAo hAne
    obtain ⟨z, hzA, hzU⟩ := dense_iff_inter_open.mp hUd (φ_map '' A)
      (hφ_open A hAo) (hAne.image φ_map)
    obtain ⟨p, hpA, hpz⟩ := hzA
    exact ⟨p, hpA, by change φ_map p ∈ U; rwa [hpz]⟩
  obtain ⟨ℬ, hℬ_cnt, _, hℬ_basis⟩ := TopologicalSpace.exists_countable_basis (Ioi (0 : ℝ))
  let ℬ' : Set (Set (Ioi (0 : ℝ))) := {B ∈ ℬ | B.Nonempty}
  have hℬ'_cnt : ℬ'.Countable := hℬ_cnt.mono (sep_subset _ _)
  let O : ℕ → ℬ' → Set W₁ := fun n B ↦ Prod.fst '' ((φ_map ⁻¹' U_nat n) ∩ (Set.univ ×ˢ B.1))
  have hO_open : ∀ n B, IsOpen (O n B) := fun n B ↦
    isOpenMap_fst _ (((hUo_nat n).preimage hφ_cont).inter
      (isOpen_univ.prod (hℬ_basis.isOpen B.2.1)))
  have hO_dense : ∀ n B, Dense (O n B) := fun n B ↦ by
    rw [dense_iff_inter_open]
    intro A hAo hAne
    have ht_dense : Dense (U_nat n) := hGq_dense.mono (Set.iInter_subset U_nat n)
    have hW_dense := hφ_dense (U_nat n) (hUo_nat n) ht_dense
    obtain ⟨⟨u, r⟩, ⟨huA, hrB⟩, hmem_W⟩ := dense_iff_inter_open.mp hW_dense (A ×ˢ B.1)
      (hAo.prod (hℬ_basis.isOpen B.2.1)) (hAne.prod B.2.2)
    exact ⟨u, huA, ⟨(u, r), ⟨hmem_W, trivial, hrB⟩, rfl⟩⟩
  have : Countable ℬ' := hℬ'_cnt.to_subtype
  let R : Set W₁ := ⋂ p : ℕ × ℬ', O p.1 p.2
  have hR_gδ : IsGδ R := IsGδ.iInter_of_isOpen fun p ↦ hO_open p.1 p.2
  have hR_dense : Dense R :=
    dense_iInter_of_isOpen (fun p ↦ hO_open p.1 p.2) (fun p ↦ hO_dense p.1 p.2)
  refine ⟨R, hR_gδ, hR_dense, fun u huR ↦ ?_⟩
  let S : ℕ → Set (Ioi (0 : ℝ)) := fun n ↦ {r : Ioi (0 : ℝ) | (u, r) ∈ φ_map ⁻¹' U_nat n}
  have hS_open : ∀ n : ℕ, IsOpen (S n) := fun n ↦
    ((hUo_nat n).preimage hφ_cont).preimage (Continuous.prodMk_right u)
  have hS_dense : ∀ n : ℕ, Dense (S n) := fun n ↦ by
    rw [dense_iff_inter_open]
    intro J hJo ⟨r₀, hr₀J⟩
    obtain ⟨B, hB_ℬ, hr₀B, hBJ⟩ := hℬ_basis.mem_nhds_iff.mp (hJo.mem_nhds hr₀J)
    have huO : u ∈ O n ⟨B, hB_ℬ, ⟨r₀, hr₀B⟩⟩ := Set.mem_iInter.mp huR (n, ⟨B, hB_ℬ, ⟨r₀, hr₀B⟩⟩)
    obtain ⟨⟨u', r⟩, hp_mem, hu_eq⟩ := huO
    dsimp only at hu_eq
    subst hu_eq
    exact ⟨r, hBJ hp_mem.2.2, hp_mem.1⟩
  obtain ⟨r, hr_all⟩ := (dense_iInter_of_isOpen hS_open hS_dense).nonempty
  exact ⟨r.1, r.2, Set.mem_iInter.mpr fun n ↦ Set.mem_iInter.mp hr_all n⟩

private lemma theorem_eq1_backward12 (E : Type*) [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E] :
    ((∀ p : Seminorm ℝ E, Continuous p → Dense {x : E | TVSGateauxDifferentiableAt ℝ p x}) →
      IsGateauxDiffLCS E) ∧
    ((∀ p : Seminorm ℝ E, Continuous p → Dense {x : E | BornDifferentiableAt ℝ p x}) →
      IsFrechetDiffLCS E) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · exact ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩
  · obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne E
    obtain ⟨φ, hφ⟩ := SeparatingDual.exists_eq_one (R := ℝ) (sub_ne_zero.mpr hne)
    let e₀ : E := x₁ - x₂
    let H := LinearMap.ker φ.toLinearMap
    let e : E ≃L[ℝ] H × ℝ :=
      { toFun := fun x ↦ (⟨x - φ x • e₀, by
          simp [H, LinearMap.mem_ker, e₀, hφ]⟩, φ x)
        invFun := fun z ↦ z.1.1 + z.2 • e₀
        left_inv := fun x ↦ by simp
        right_inv := fun ⟨⟨y, hy⟩, r⟩ ↦ by
          have hy0 : φ y = 0 := hy
          ext
          · simp [e₀, hφ, hy0]
          · simp [e₀, hφ, hy0]
        map_add' := fun x y ↦ by
          ext
          · simp [add_smul]; abel
          · simp
        map_smul' := fun r x ↦ by
          ext
          · simp [mul_smul, smul_sub]
          · simp
        continuous_toFun :=
          ((continuous_id.sub (φ.continuous.smul continuous_const)).subtype_mk
            fun x : E ↦ by simp [H, LinearMap.mem_ker, hφ]).prodMk φ.continuous
        continuous_invFun :=
          (continuous_subtype_val.comp continuous_fst).add
            (continuous_snd.smul continuous_const) }
    refine ⟨fun hp ↦ e.isGateauxDiffTVS_iff.mpr ((eylandSharp_prod_real H).1
        ((theorem_eq1_gds_fds_of_prod_seminorm H).1 fun q hq ↦ ?_)),
      fun hp ↦ e.isFrechetDiffTVS_iff.mpr ((eylandSharp_prod_real H).2
        ((theorem_eq1_gds_fds_of_prod_seminorm H).2 fun q hq ↦ ?_))⟩
    · let p : Seminorm ℝ E := q.comp e.toLinearMap
      have hp_cont : Continuous p := hq.comp e.continuous
      have hdense_p := hp p hp_cont
      refine dense_iff_inter_open.mpr fun U hUo hUne ↦ ?_
      obtain ⟨x, hxU, hdiff⟩ := dense_iff_inter_open.mp hdense_p (e ⁻¹' U)
        (hUo.preimage e.continuous) (hUne.preimage e.surjective)
      have hdiff' : TVSGateauxDifferentiableAt ℝ p (e.symm (e x)) := by
        simpa using hdiff
      refine ⟨e x, hxU, ?_⟩
      exact (hdiff'.comp_continuousLinearMap e.symm.toContinuousLinearMap).congr_of_isOpen
        (fun z _ ↦ by change q (e (e.symm z)) = q z; rw [e.apply_symm_apply])
        isOpen_univ (mem_univ (e x))
    · let p : Seminorm ℝ E := q.comp e.toLinearMap
      have hp_cont : Continuous p := hq.comp e.continuous
      have hdense_p := hp p hp_cont
      refine dense_iff_inter_open.mpr fun U hUo hUne ↦ ?_
      obtain ⟨x, hxU, hdiff⟩ := dense_iff_inter_open.mp hdense_p (e ⁻¹' U)
        (hUo.preimage e.continuous) (hUne.preimage e.surjective)
      have hdiff' : BornDifferentiableAt ℝ p (e.symm (e x)) := by
        simpa using hdiff
      refine ⟨e x, hxU, ?_⟩
      exact (hdiff'.comp_continuousLinearMap e.symm.toContinuousLinearMap).congr_of_isOpen
        (fun z _ ↦ by change q (e (e.symm z)) = q z; rw [e.apply_symm_apply])
        isOpen_univ (mem_univ (e x))

private lemma theorem_eq1_backward34 (E : Type*) [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [BaireSpace E] :
    ((∀ q : Seminorm ℝ (E × ℝ), Continuous q →
        ∃ G : Set (E × ℝ), IsGδ G ∧ Dense G ∧ ∀ z ∈ G, TVSGateauxDifferentiableAt ℝ q z) →
      IsWeakAsplundLCS E) ∧
    ((∀ q : Seminorm ℝ (E × ℝ), Continuous q →
        ∃ G : Set (E × ℝ), IsGδ G ∧ Dense G ∧ ∀ z ∈ G, BornDifferentiableAt ℝ q z) →
      IsAsplundLCS E) := by
  refine ⟨fun hq ↦ isWeakAsplundTVS_iff_forall_univ.mpr fun f hf_cont hf_conv ↦ ?_,
    fun hq ↦ isAsplundTVS_iff_forall_univ.mpr fun f hf_cont hf_conv ↦ ?_⟩
  · refine exists_isGδ_dense_subset_of_forall_exists_open
      (Ω := {x : E | TVSGateauxDifferentiableAt ℝ f x}) fun x₀ ↦ ?_
    obtain ⟨p₀, q_h, hp₀_cont, hq_cont, hq_eq⟩ :=
      exists_cone_seminorm_of_convex f hf_cont hf_conv x₀
    let W₁ : Set E := {u : E | p₀ u < 1 / 2}
    have hW₁_open : IsOpen W₁ := isOpen_lt hp₀_cont continuous_const
    have h0W₁ : (0 : E) ∈ W₁ := by simp [W₁]
    obtain ⟨G_q, hGq_gδ, hGq_dense, hGq_diff⟩ := hq q_h hq_cont
    obtain ⟨R, hR_gδ, hR_dense, hR_prop⟩ := kuratowski_open_cone hW₁_open hGq_gδ hGq_dense
    let V : Set E := (fun u : E ↦ x₀ + u) '' W₁
    have hVo : IsOpen V := (Homeomorph.addLeft x₀).isOpenMap W₁ hW₁_open
    have hx₀V : x₀ ∈ V := ⟨0, h0W₁, add_zero x₀⟩
    let eW : W₁ ≃ₜ V :=
      { toFun := fun u ↦ ⟨x₀ + u.1, u.1, u.2, rfl⟩
        invFun := fun v ↦ ⟨-x₀ + v.1, by
          rcases v.2 with ⟨u, huW₁, hvu⟩
          simpa [← hvu] using huW₁⟩
        left_inv := fun u ↦ Subtype.ext (by simp)
        right_inv := fun v ↦ Subtype.ext (by simp)
        continuous_toFun :=
          (continuous_const_add x₀ |>.comp continuous_subtype_val).subtype_mk
            fun u : W₁ ↦ ⟨u.1, u.2, rfl⟩
        continuous_invFun :=
          (continuous_const_add (-x₀) |>.comp continuous_subtype_val).subtype_mk
            fun v : V ↦ by
              rcases v.2 with ⟨u, huW₁, hvu⟩
              simpa [← hvu] using huW₁ }
    refine ⟨V, hVo, hx₀V, eW.symm ⁻¹' R, hR_gδ.preimage eW.symm.continuous,
      hR_dense.preimage eW.symm.isOpenMap, fun v hvR ↦ ?_⟩
    obtain ⟨r, hr_pos, hmem_Gq⟩ := hR_prop (eW.symm v) hvR
    let u : E := (eW.symm v).1
    have huW₁ : u ∈ W₁ := (eW.symm v).2
    have hv_eq : x₀ + u = v.1 := congrArg Subtype.val (eW.apply_symm_apply v)
    have h1 := (seminorm_gateaux_smul_iff q_h (u, 1) (ne_of_gt hr_pos)).mp (by
      have hzeq : r • (u, (1 : ℝ)) = (r • u, r) := by
        ext
        · rfl
        · simp
      rw [hzeq]
      exact hGq_diff (r • u, r) hmem_Gq)
    have h2 : TVSGateauxDifferentiableAt ℝ (fun w : E ↦ q_h (w, 1)) u := by
      obtain ⟨L, hL⟩ := h1
      refine ⟨L.comp ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ)), fun w ↦ ?_⟩
      simpa [HasLineDerivAt, Prod.add_def, Prod.smul_def] using hL (w, 0)
    have h3 : TVSGateauxDifferentiableAt ℝ (fun w : E ↦ f (x₀ + w) - f x₀ + 9 / 2) u :=
      h2.congr_of_isOpen hq_eq (isOpen_lt hp₀_cont continuous_const) huW₁
    obtain ⟨L₃, hL₃⟩ := h3
    rw [← hv_eq]
    refine ⟨L₃, fun w ↦ ?_⟩
    have hw := hL₃ w
    simpa [HasLineDerivAt, add_assoc, add_sub_add_right_eq_sub] using hw
  · refine exists_isGδ_dense_subset_of_forall_exists_open
      (Ω := {x : E | BornDifferentiableAt ℝ f x}) fun x₀ ↦ ?_
    obtain ⟨p₀, q_h, hp₀_cont, hq_cont, hq_eq⟩ :=
      exists_cone_seminorm_of_convex f hf_cont hf_conv x₀
    let W₁ : Set E := {u : E | p₀ u < 1 / 2}
    have hW₁_open : IsOpen W₁ := isOpen_lt hp₀_cont continuous_const
    have h0W₁ : (0 : E) ∈ W₁ := by simp [W₁]
    obtain ⟨G_q, hGq_gδ, hGq_dense, hGq_diff⟩ := hq q_h hq_cont
    obtain ⟨R, hR_gδ, hR_dense, hR_prop⟩ := kuratowski_open_cone hW₁_open hGq_gδ hGq_dense
    let V : Set E := (fun u : E ↦ x₀ + u) '' W₁
    have hVo : IsOpen V := (Homeomorph.addLeft x₀).isOpenMap W₁ hW₁_open
    have hx₀V : x₀ ∈ V := ⟨0, h0W₁, add_zero x₀⟩
    let eW : W₁ ≃ₜ V :=
      { toFun := fun u ↦ ⟨x₀ + u.1, u.1, u.2, rfl⟩
        invFun := fun v ↦ ⟨-x₀ + v.1, by
          rcases v.2 with ⟨u, huW₁, hvu⟩
          simpa [← hvu] using huW₁⟩
        left_inv := fun u ↦ Subtype.ext (by simp)
        right_inv := fun v ↦ Subtype.ext (by simp)
        continuous_toFun :=
          (continuous_const_add x₀ |>.comp continuous_subtype_val).subtype_mk
            fun u : W₁ ↦ ⟨u.1, u.2, rfl⟩
        continuous_invFun :=
          (continuous_const_add (-x₀) |>.comp continuous_subtype_val).subtype_mk
            fun v : V ↦ by
              rcases v.2 with ⟨u, huW₁, hvu⟩
              simpa [← hvu] using huW₁ }
    refine ⟨V, hVo, hx₀V, eW.symm ⁻¹' R, hR_gδ.preimage eW.symm.continuous,
      hR_dense.preimage eW.symm.isOpenMap, fun v hvR ↦ ?_⟩
    obtain ⟨r, hr_pos, hmem_Gq⟩ := hR_prop (eW.symm v) hvR
    let u : E := (eW.symm v).1
    have huW₁ : u ∈ W₁ := (eW.symm v).2
    have hv_eq : x₀ + u = v.1 := congrArg Subtype.val (eW.apply_symm_apply v)
    have h1 := (seminorm_born_smul_iff q_h (u, 1) (ne_of_gt hr_pos)).mp (by
      have hzeq : r • (u, (1 : ℝ)) = (r • u, r) := by
        ext
        · rfl
        · simp
      rw [hzeq]
      exact hGq_diff (r • u, r) hmem_Gq)
    have h2 : BornDifferentiableAt ℝ (fun w : E ↦ q_h (w, 1)) u := by
      obtain ⟨L, hL⟩ := h1
      let emb : E →L[ℝ] E × ℝ := (ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ)
      refine ⟨L.comp emb, fun B hB W₀ hW₀ ↦ ?_⟩
      filter_upwards [hL (emb '' B) (hB.image emb) W₀ hW₀] with t ht x hx
      have hmem := ht (emb x) (mem_image_of_mem emb hx)
      simpa [emb, Prod.add_def, Prod.smul_def] using hmem
    have h3 : BornDifferentiableAt ℝ (fun w : E ↦ f (x₀ + w) - f x₀ + 9 / 2) u :=
      h2.congr_of_isOpen hq_eq (isOpen_lt hp₀_cont continuous_const) huW₁
    obtain ⟨L, hL⟩ := h3
    rw [← hv_eq]
    refine ⟨L, fun B hB W₀ hW₀ ↦ (hL B hB W₀ hW₀).mono fun t ht x hx ↦ ?_⟩
    have heq : t⁻¹ • (f ((x₀ + u) + t • x) - f (x₀ + u)) - L x =
        t⁻¹ • ((fun w : E ↦ f (x₀ + w) - f x₀ + 9 / 2) (u + t • x) -
          (fun w : E ↦ f (x₀ + w) - f x₀ + 9 / 2) u) - L x := by
      dsimp only
      rw [add_assoc x₀ u (t • x)]
      congr 2; ring
    exact heq.symm ▸ ht x hx

/-- **Theorem 1.6 (Eyland–Sharp 1992)**: Let $E$ be a Hausdorff locally
convex space.
(1) $E$ is $\mathrm{GDS}$ if and only if every continuous seminorm on $E$ is Gâteaux differentiable
    on a dense subset of $E$.
(2) $E$ is $\mathrm{FDS}$ if and only if every continuous seminorm on $E$ is Fréchet differentiable
    on a dense subset of $E$.
(3) Assume further that $E$ is Baire. Then $E$ is $\mathrm{WASP}$ if and only if every continuous
    seminorm on $E \times \mathbb{R}$ is Gâteaux differentiable on a dense $G_\delta$ subset of
    $E \times \mathbb{R}$.
(4) Assume further that $E$ is Baire. Then $E$ is $\mathrm{ASP}$ if and only if every continuous
    seminorm on $E \times \mathbb{R}$ is Fréchet differentiable on a dense $G_\delta$ subset of
    $E \times \mathbb{R}$. -/
theorem theorem_eq1 (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] :
    (IsGateauxDiffLCS E ↔
      ∀ p : Seminorm ℝ E, Continuous p → Dense {x : E | TVSGateauxDifferentiableAt ℝ p x}) ∧
    (IsFrechetDiffLCS E ↔
      ∀ p : Seminorm ℝ E, Continuous p → Dense {x : E | BornDifferentiableAt ℝ p x}) ∧
    (BaireSpace E →
      (IsWeakAsplundLCS E ↔
        ∀ q : Seminorm ℝ (E × ℝ), Continuous q →
          ∃ G : Set (E × ℝ), IsGδ G ∧ Dense G ∧ ∀ z ∈ G, TVSGateauxDifferentiableAt ℝ q z)) ∧
    (BaireSpace E →
      (IsAsplundLCS E ↔
        ∀ q : Seminorm ℝ (E × ℝ), Continuous q →
          ∃ G : Set (E × ℝ), IsGδ G ∧ Dense G ∧ ∀ z ∈ G, BornDifferentiableAt ℝ q z)) := by
  obtain ⟨hfwd1, hfwd2, hfwd3, hfwd4⟩ := theorem_eq1_forward E
  obtain ⟨hback1, hback2⟩ := theorem_eq1_backward12 E
  exact ⟨⟨hfwd1, hback1⟩, ⟨hfwd2, hback2⟩,
    fun hBaire ↦ ⟨hfwd3, (theorem_eq1_backward34 E).1⟩,
    fun hBaire ↦ ⟨hfwd4, (theorem_eq1_backward34 E).2⟩⟩

private lemma lp2_standardBasis_linearIndependent :
    LinearIndependent ℝ (fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) n (1 : ℝ)) := by
  let v : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single (2 : ℝ≥0∞) n (1 : ℝ)
  change LinearIndependent ℝ v
  rw [linearIndependent_iff]
  intro g hg
  refine Finsupp.ext fun i ↦ ?_
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  have h0 : (Finsupp.linearCombination ℝ v g) i = 0 := by rw [hg]; rfl
  rw [Finsupp.linearCombination_apply, Finsupp.sum, lp.coeFn_sum, Finset.sum_apply] at h0
  have hterm : ∀ x : ℕ, (g x • v x) i = if x = i then g i else 0 := fun x ↦ by
    dsimp only [v]
    simp only [lp.coeFn_smul, lp.coeFn_single, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hxi : x = i
    · subst hxi; simp
    · simp [hxi, Ne.symm hxi]
  simp_rw [hterm] at h0
  simp only [Finset.sum_ite_eq', Finsupp.mem_support_iff, ne_eq, ite_not] at h0
  by_contra hi
  split_ifs at h0 with hgi
  · exact hi hgi
  · exact hi h0

private lemma exists_nowhere_gateaux_seminorm_of_linearIndependent {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {v : ℕ → E} (hv : LinearIndependent ℝ v) :
    ∃ p : Seminorm ℝ E, ∀ x₀ : E, ¬ TVSGateauxDifferentiableAt ℝ p x₀ := by
  classical
  let ι := ℕ ⊕ Module.Basis.sumExtendIndex hv
  let b : Module.Basis ι ℝ E := Module.Basis.sumExtend hv
  have hb_inl : ∀ n : ℕ, b (.inl n) = v n := fun n ↦ by
    simp [b, Module.Basis.sumExtend]
    rfl
  let p_fun : E → ℝ := fun x ↦ (b.repr x).sum fun _ c ↦ |c|
  let p : Seminorm ℝ E :=
    { toFun := p_fun
      map_zero' := by simp [p_fun]
      add_le' := fun x y ↦ by
        dsimp only [p_fun]
        rw [map_add]
        let s : Finset ι := (b.repr x).support ∪ (b.repr y).support
        have hs_xy : (b.repr x + b.repr y).support ⊆ s := Finsupp.support_add
        have hs_x : (b.repr x).support ⊆ s := Finset.subset_union_left
        have hs_y : (b.repr y).support ⊆ s := Finset.subset_union_right
        rw [Finsupp.sum_of_support_subset _ hs_xy _ (fun _ _ ↦ abs_zero),
          Finsupp.sum_of_support_subset _ hs_x _ (fun _ _ ↦ abs_zero),
          Finsupp.sum_of_support_subset _ hs_y _ (fun _ _ ↦ abs_zero),
          ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ ↦ abs_add_le (b.repr x i) (b.repr y i)
      neg' := fun x ↦ by
        dsimp only [p_fun]
        rw [map_neg]
        simp [Finsupp.sum_neg_index]
      smul' := fun c x ↦ by
        dsimp only [p_fun]
        rw [map_smul, Real.norm_eq_abs, Finsupp.sum_smul_index' (fun _ ↦ abs_zero)]
        simp [abs_mul, Finsupp.mul_sum] }
  refine ⟨p, fun x₀ ⟨L, hL⟩ ↦ ?_⟩
  let used : Finset ℕ := (b.repr x₀).support.preimage Sum.inl Sum.inl_injective.injOn
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset used
  have hn_supp : Sum.inl n ∉ (b.repr x₀).support := by
    simpa [used] using hn
  have hrepr_vn : b.repr (v n) = Finsupp.single (.inl n) 1 := by
    rw [← hb_inl n, Module.Basis.repr_self]
  have hp_line : ∀ t : ℝ, p (x₀ + t • v n) = p x₀ + |t| := fun t ↦ by
    change p_fun (x₀ + t • v n) = p_fun x₀ + |t|
    dsimp only [p_fun]
    rw [map_add, map_smul, hrepr_vn, Finsupp.smul_single, smul_eq_mul, mul_one]
    have hdisj : Disjoint (b.repr x₀).support (Finsupp.single (.inl n) t).support := by
      rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      rcases Finset.mem_singleton.mp (Finsupp.support_single_subset hj₂) with rfl
      exact hn_supp hj₁
    rw [Finsupp.sum_add_index_of_disjoint hdisj]
    simp
  obtain ⟨δ, hδ, hL_w⟩ := hasTVSGateauxDerivAt_real_iff.mp hL (v n) (1 / 2) (by norm_num)
  have ht1 : 0 < |δ / 2| := abs_pos.mpr (half_pos hδ).ne'
  have ht1_lt : |δ / 2| < δ := by rw [abs_of_pos (half_pos hδ)]; exact half_lt_self hδ
  have ht2 : 0 < |-(δ / 2)| := by simpa using ht1
  have ht2_lt : |-(δ / 2)| < δ := by simpa using ht1_lt
  have h1 := hL_w (δ / 2) ht1 ht1_lt
  have h2 := hL_w (-(δ / 2)) ht2 ht2_lt
  rw [hp_line (δ / 2), add_sub_cancel_left, abs_of_pos (half_pos hδ),
    div_self (half_pos hδ).ne'] at h1
  rw [hp_line (-(δ / 2)), add_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ),
    div_neg, div_self (half_pos hδ).ne'] at h2
  obtain ⟨h1a, h1b⟩ := abs_lt.mp h1
  obtain ⟨h2a, h2b⟩ := abs_lt.mp h2
  linarith

/-- **Counterexample to omitting continuity in Theorem 1.6**: On the
separable Hilbert space $E = \ell^2(\mathbb{N})$ (which is $\mathrm{ASP}$, hence $\mathrm{WASP}$,
$\mathrm{FDS}$, and $\mathrm{GDS}$), there exists a (necessarily discontinuous) seminorm $p$ on
$E$ that is nowhere Gâteaux differentiable, and hence nowhere Fréchet differentiable, as well as a
discontinuous seminorm $q$ on $\ell^2(\mathbb{N}) \times \mathbb{R}$ that is nowhere Gâteaux or
Fréchet differentiable. Thus the continuity hypothesis on seminorms (implicit in Eyland–Sharp 1992
via Minkowski gauges of open disks, but omitted in `main.tex` Theorem 1.6) is indispensable. -/
theorem exists_discontinuous_seminorm_nowhere_gateaux_lp2 :
    IsAsplundLCS (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      (∃ p : Seminorm ℝ (lp (fun _ : ℕ ↦ ℝ) 2),
        (∀ x : lp (fun _ : ℕ ↦ ℝ) 2, ¬ TVSGateauxDifferentiableAt ℝ p x) ∧
        (∀ x : lp (fun _ : ℕ ↦ ℝ) 2, ¬ BornDifferentiableAt ℝ p x) ∧
        ¬ Continuous p) ∧
      (∃ q : Seminorm ℝ (lp (fun _ : ℕ ↦ ℝ) 2 × ℝ),
        (∀ z : lp (fun _ : ℕ ↦ ℝ) 2 × ℝ, ¬ TVSGateauxDifferentiableAt ℝ q z) ∧
        (∀ z : lp (fun _ : ℕ ↦ ℝ) 2 × ℝ, ¬ BornDifferentiableAt ℝ q z) ∧
        ¬ Continuous q) := by
  have hasp : IsAsplundLCS (lp (fun _ : ℕ ↦ ℝ) 2) :=
    IsAsplundTVS.of_hilbert (lp (fun _ : ℕ ↦ ℝ) 2)
  obtain ⟨p, h_no_gat⟩ :=
    exists_nowhere_gateaux_seminorm_of_linearIndependent lp2_standardBasis_linearIndependent
  have h_no_born : ∀ x₀ : lp (fun _ : ℕ ↦ ℝ) 2, ¬ BornDifferentiableAt ℝ p x₀ := fun x₀ hb ↦
    h_no_gat x₀ hb.tvsGateauxDifferentiableAt
  have h_not_cont : ¬ Continuous p := by
    intro hp_cont
    have hdense := (theorem_eq1_forward (lp (fun _ : ℕ ↦ ℝ) 2)).1 inferInstance p hp_cont
    obtain ⟨x₀, hx₀⟩ := hdense.nonempty
    exact h_no_gat x₀ hx₀
  let q : Seminorm ℝ (lp (fun _ : ℕ ↦ ℝ) 2 × ℝ) :=
    p.comp (LinearMap.fst ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ℝ)
  have hq_no_gat : ∀ z₀ : lp (fun _ : ℕ ↦ ℝ) 2 × ℝ, ¬ TVSGateauxDifferentiableAt ℝ q z₀ :=
    fun ⟨x₀, _⟩ ⟨L, hL⟩ ↦ by
      apply h_no_gat x₀
      let inlR : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 × ℝ :=
        (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).prod (0 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ)
      refine ⟨L.comp inlR, fun v ↦ ?_⟩
      simpa [q, inlR, HasLineDerivAt] using hL (v, 0)
  have hq_no_born : ∀ z₀ : lp (fun _ : ℕ ↦ ℝ) 2 × ℝ, ¬ BornDifferentiableAt ℝ q z₀ := fun z₀ hb ↦
    hq_no_gat z₀ hb.tvsGateauxDifferentiableAt
  have hq_not_cont : ¬ Continuous q := fun hq_cont ↦
    h_not_cont (hq_cont.comp (Continuous.prodMk_left (0 : ℝ)))
  exact ⟨hasp, ⟨p, h_no_gat, h_no_born, h_not_cont⟩, ⟨q, hq_no_gat, hq_no_born, hq_not_cont⟩⟩

end SharpAndSeminormEquivalences

section AsymptoticSeminormsAndGlobalConvex

/-- **Asymptotic seminorm (Section 1, `main.tex` lines 250–256; Eyland–Sharp 1992)**: A continuous
convex function $f : E \to \mathbb{R}$ on a locally convex space $E$ is an *asymptotic seminorm*
if there exists a seminorm $g$ on $E$ such that:
(a) $\lambda^{-1} f(\lambda x') \to g(x)$ as $x' \to x$ in $E$ and $\lambda \to \infty$; and
(b) $f(x) = f(-x)$ and $f(x) \ge g(x)$ for all $x \in E$.

Note: `main.tex` lines 250–254 omit `ConvexOn ℝ Set.univ f` from the stated definition and line 256
asserts convexity follows; `PaperAsymptoticSeminorm` restores the convexity requirement from
Eyland–Sharp (1992) so that Theorem 1.8 holds. See `exists_preAsymptoticSeminorm_not_convexOn` and
`exists_preAsymptoticSeminorm_nowhere_gateaux_real` for counterexamples without convexity. -/
def PaperAsymptoticSeminorm {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (f : E → ℝ) : Prop :=
  IsAsymptoticSeminorm f

/-- Unfolding `PaperAsymptoticSeminorm` into continuity, convexity, and the asymptotic seminorm
majorant $g$. -/
theorem paperAsymptoticSeminorm_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {f : E → ℝ} :
    PaperAsymptoticSeminorm f ↔
      Continuous f ∧ ConvexOn ℝ Set.univ f ∧
        ∃ g : Seminorm ℝ E,
          (∀ x : E, Tendsto (fun q : E × ℝ ↦ q.2⁻¹ * f (q.2 • q.1)) (𝓝 x ×ˢ atTop) (𝓝 (g x))) ∧
          (∀ x : E, f x = f (-x) ∧ g x ≤ f x) :=
  isAsymptoticSeminorm_iff

/-- Every `PaperAsymptoticSeminorm` is globally convex on $E$ (by the Eyland–Sharp convexity
condition included in `PaperAsymptoticSeminorm`; see `exists_preAsymptoticSeminorm_not_convexOn`
for a non-convex function satisfying the un-convexified conditions of `main.tex` lines 250–254).
-/
theorem PaperAsymptoticSeminorm.convexOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {f : E → ℝ} (hf : PaperAsymptoticSeminorm f) :
    ConvexOn ℝ Set.univ f :=
  ((paperAsymptoticSeminorm_iff).mp hf).2.1

/-- Every continuous seminorm on $E$ is an asymptotic seminorm (`main.tex` line 256, with the
continuity hypothesis required by the continuity clause in the definition of asymptotic seminorms;
see `exists_seminorm_not_paperAsymptoticSeminorm_lp2` for a discontinuous seminorm). -/
theorem seminorm_paperAsymptoticSeminorm {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (p : Seminorm ℝ E) (hp : Continuous p) :
    PaperAsymptoticSeminorm p :=
  p.isAsymptoticSeminorm hp

/-- **Counterexample to `main.tex` line 256 without convexity**: $f(x) = |x| + \cos x + 1$ on
$\mathbb{R}$ satisfies continuity and conditions (a)–(b) of `main.tex` lines 250–254
(`IsPreAsymptoticSeminorm f`, witnessed by $g(x) = |x|$), yet is not convex on $\mathbb{R}$. -/
theorem exists_preAsymptoticSeminorm_not_convexOn :
    ∃ f : ℝ → ℝ, IsPreAsymptoticSeminorm f ∧ ¬ ConvexOn ℝ Set.univ f :=
  ⟨fun x ↦ |x| + Real.cos x + 1,
    isPreAsymptoticSeminorm_abs_add_cos_add_one,
    not_convexOn_abs_add_cos_add_one⟩

/-- **Counterexample to Theorem 1.8 without convexity**: On $\mathbb{R}$ (which is $\mathrm{ASP}$,
hence $\mathrm{WASP}$ and Baire), `takagiPlusAbs` satisfies `IsPreAsymptoticSeminorm` (`main.tex`
lines 250–254), yet is nowhere Gâteaux differentiable and nowhere bornologically Fréchet
differentiable on $\mathbb{R}$. -/
theorem exists_preAsymptoticSeminorm_nowhere_gateaux_real :
    IsAsplundLCS ℝ ∧
      ∃ f : ℝ → ℝ, IsPreAsymptoticSeminorm f ∧
        (∀ x : ℝ, ¬ TVSGateauxDifferentiableAt ℝ f x) ∧
        (∀ x : ℝ, ¬ BornDifferentiableAt ℝ f x) :=
  ⟨inferInstance, takagiPlusAbs,
    isPreAsymptoticSeminorm_takagiPlusAbs,
    not_tvsGateauxDifferentiableAt_takagiPlusAbs,
    not_bornDifferentiableAt_takagiPlusAbs⟩

/-- **Counterexample to omitting continuity in `main.tex` line 256**: There exists a discontinuous
seminorm on $\ell^2(\mathbb{N})$ that is neither an `IsPreAsymptoticSeminorm` nor a
`PaperAsymptoticSeminorm`. -/
theorem exists_seminorm_not_paperAsymptoticSeminorm_lp2 :
    ∃ p : Seminorm ℝ (lp (fun _ : ℕ ↦ ℝ) 2),
      ¬ Continuous p ∧ ¬ IsPreAsymptoticSeminorm p ∧ ¬ PaperAsymptoticSeminorm p := by
  obtain ⟨_, ⟨p, _, _, hp_not_cont⟩, _⟩ :=
    exists_discontinuous_seminorm_nowhere_gateaux_lp2
  exact ⟨p, hp_not_cont, fun hp ↦ hp_not_cont hp.1, fun hp ↦ hp_not_cont hp.continuous⟩

/-- **Proposition 1.7**: Let $E$ be a locally convex space.
(1) $E$ is $\mathrm{GDS}$ iff every globally defined continuous convex function
    $f : E \to \mathbb{R}$ is Gâteaux differentiable on a dense subset of $E$.
(2) $E$ is $\mathrm{FDS}$ iff every globally defined continuous convex function
    $f : E \to \mathbb{R}$ is Fréchet differentiable on a dense subset of $E$. -/
theorem prop_eq2 (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] :
    (IsGateauxDiffLCS E ↔
      ∀ f : E → ℝ, Continuous f → ConvexOn ℝ Set.univ f →
        Dense {x : E | TVSGateauxDifferentiableAt ℝ f x}) ∧
    (IsFrechetDiffLCS E ↔
      ∀ f : E → ℝ, Continuous f → ConvexOn ℝ Set.univ f →
        Dense {x : E | BornDifferentiableAt ℝ f x}) :=
  ⟨isGateauxDiffTVS_iff_forall_univ, isFrechetDiffTVS_iff_forall_univ⟩

/-- **Theorem 1.8 (Eyland–Sharp 1992)**: Let $E$ be a Hausdorff Baire
locally convex space.
(1) $E$ is $\mathrm{WASP}$ iff every asymptotic seminorm on $E$ is Gâteaux differentiable on a
    dense $G_\delta$ subset of $E$.
(2) $E$ is $\mathrm{ASP}$ iff every asymptotic seminorm on $E$ is Fréchet differentiable on a
    dense $G_\delta$ subset of $E$. -/
theorem theorem_eq3 (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] :
    (IsWeakAsplundLCS E ↔
      ∀ f : E → ℝ, PaperAsymptoticSeminorm f →
        ∃ G : Set E, IsGδ G ∧ Dense G ∧ ∀ x ∈ G, TVSGateauxDifferentiableAt ℝ f x) ∧
    (IsAsplundLCS E ↔
      ∀ f : E → ℝ, PaperAsymptoticSeminorm f →
        ∃ G : Set E, IsGδ G ∧ Dense G ∧ ∀ x ∈ G, BornDifferentiableAt ℝ f x) :=
  ⟨isWeakAsplundTVS_iff_forall_isAsymptoticSeminorm,
    isAsplundTVS_iff_forall_isAsymptoticSeminorm⟩

/-- **Proposition 1.9**: Let $E$ be a locally convex space (in particular, a
Baire locally convex space).
(1) $E$ is $\mathrm{WASP}$ iff every continuous convex function $f : E \to \mathbb{R}$ is Gâteaux
    differentiable on a dense $G_\delta$ subset of $E$.
(2) $E$ is $\mathrm{ASP}$ iff every continuous convex function $f : E \to \mathbb{R}$ is Fréchet
    differentiable on a dense $G_\delta$ subset of $E$. -/
theorem prop_eq4 (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] :
    (IsWeakAsplundLCS E ↔
      ∀ f : E → ℝ, Continuous f → ConvexOn ℝ Set.univ f →
        ∃ G : Set E, IsGδ G ∧ Dense G ∧ ∀ x ∈ G, TVSGateauxDifferentiableAt ℝ f x) ∧
    (IsAsplundLCS E ↔
      ∀ f : E → ℝ, Continuous f → ConvexOn ℝ Set.univ f →
        ∃ G : Set E, IsGδ G ∧ Dense G ∧ ∀ x ∈ G, BornDifferentiableAt ℝ f x) :=
  ⟨isWeakAsplundTVS_iff_forall_univ, isAsplundTVS_iff_forall_univ⟩

end AsymptoticSeminormsAndGlobalConvex

end

end Papers.arxiv_2412_10221
