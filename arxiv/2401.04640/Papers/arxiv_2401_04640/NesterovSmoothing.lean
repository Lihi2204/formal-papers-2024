module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavia Chorobura, Ion Necoara, "Coordinate
   descent methods beyond smoothness and separability", arXiv:2401.04640,
   https://arxiv.org/abs/2401.04640. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_04640.Defs
public import PaperLib.Optimization.Minimax.DanskinEnvelope
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Section 2.4: Nesterov's Smoothing

This module formalizes Subsection 2.4 (`sec:Nesterov`) of Chorobura and Necoara, *Coordinate
descent methods beyond smoothness and separability* (`arXiv:2401.04640`), verifying that
Nesterov's smoothing satisfies `IsSmoothApprox` (Assumption 1, `ass1`).

## Main declarations

- `nesterovObj`, `nesterovSmooth`: composite nonsmooth objective `F` (`eq:NSprob`) and its
  Nesterov smoothing `F_γ` (`eq:smNes`).
- `nesterovSmooth_sandwich`: uniform sandwich (`ineq2:NS`) with error constant `D = sSup (d '' Q)`.
- `existsUnique_nesterovArgmax`, `nesterovArgmax_perturbation`: unique maximizer and strong
  concavity perturbation stability.
- `hasGradientAt_nesterovSmooth`: Danskin gradient formula (`grad:NS`).
- `hasBlockLipschitzGradOn_nesterovSmooth`: block Lipschitz constants `L_i(f) + ‖A U_i‖^2 / (γ σ)`
  (`eq:49`).
- `convexOn_nesterovSmooth`, `isSmoothApprox_nesterovSmooth`: convexity and full Assumption 1
  packaging.

## Source correspondence

- `Revision1-COAP.tex`, Section 2.4 (`sec:Nesterov`, lines 500–545).
-/

@[expose] public section

namespace Papers.arxiv_2401_04640

open Filter Set Topology PaperLib.Optimization.FirstOrder
open scoped NNReal RealInnerProductSpace BigOperators

private lemma hasGradientAt_add_euc' {n : ℕ} {f g : Euc n → ℝ} {f' g' x : Euc n}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun z ↦ f z + g z) (f' + g') x := by
  have h : HasFDerivAt (fun z ↦ f z + g z)
      (InnerProductSpace.toDual ℝ (Euc n) f' + InnerProductSpace.toDual ℝ (Euc n) g') x :=
    hf.add hg
  rw [← map_add] at h
  exact h

section NesterovSmoothing

variable {n m N : ℕ}

/-- Composite nonsmooth objective for Nesterov's smoothing (`eq:NSprob`):
`F(x) = f(x) + sup_{u ∈ Q} (⟪A x, u⟫ - φ(u))`. -/
noncomputable def nesterovObj (f : Euc n → ℝ) (A : Euc n →L[ℝ] Euc m)
    (φ : Euc m → ℝ) (Q : Set (Euc m)) (x : Euc n) : ℝ :=
  f x + sSup ((fun u ↦ ⟪A x, u⟫ - φ u) '' Q)

/-- Nesterov's smooth approximation (`eq:smNes`):
`F_γ(x) = f(x) + sup_{u ∈ Q} (⟪A x, u⟫ - φ(u) - γ d(u))`. -/
noncomputable def nesterovSmooth (f : Euc n → ℝ) (A : Euc n →L[ℝ] Euc m)
    (φ d : Euc m → ℝ) (Q : Set (Euc m)) (γ : ℝ) (x : Euc n) : ℝ :=
  f x + sSup ((fun u ↦ ⟪A x, u⟫ - φ u - γ * d u) '' Q)

private lemma strongConcaveOn_nesterovInner {A : Euc n →L[ℝ] Euc m} {φ d : Euc m → ℝ}
    {Q : Set (Euc m)} {σ γ : ℝ} (hφ_conv : ConvexOn ℝ Q φ) (hd_sc : StrongConvexOn Q σ d)
    (hγ : 0 < γ) (x : Euc n) :
    StrongConcaveOn Q (γ * σ) (fun u ↦ ⟪A x, u⟫ - φ u - γ * d u) := by
  rw [Optimization.strongConcaveOn_iff_strongConvexOn_neg, strongConvexOn_iff_convex]
  have hlin : ConvexOn ℝ Q (fun u ↦ -⟪A x, u⟫) :=
    (-(InnerProductSpace.toDual ℝ (Euc m) (A x)).toLinearMap).convexOn hφ_conv.1
  have hsum := (hlin.add hφ_conv).add ((strongConvexOn_iff_convex.1 hd_sc).smul hγ.le)
  convert hsum using 1; funext u; simp only [Pi.neg_apply, Pi.add_apply]; ring

/-- Section 2.4, A.1–A.2 (`ineq2:NS`): uniform sandwich between `nesterovSmooth` and
`nesterovObj` with error constant `DBar = sSup (d '' Q) ≥ 0`. -/
theorem nesterovSmooth_sandwich (f : Euc n → ℝ) (A : Euc n →L[ℝ] Euc m)
    {φ d : Euc m → ℝ} {Q : Set (Euc m)} {γ : ℝ}
    (hQ_ne : Q.Nonempty) (hQ_compact : IsCompact Q)
    (hφ_cont : ContinuousOn φ Q) (hd_cont : ContinuousOn d Q)
    (hd_nonneg : ∀ u ∈ Q, 0 ≤ d u) (hγ : 0 < γ) :
    0 ≤ sSup (d '' Q) ∧
      ∀ x : Euc n,
        nesterovSmooth f A φ d Q γ x ≤ nesterovObj f A φ Q x ∧
        nesterovObj f A φ Q x ≤ nesterovSmooth f A φ d Q γ x + γ * sSup (d '' Q) := by
  set DBar := sSup (d '' Q)
  have hd_bdd : BddAbove (d '' Q) := (hQ_compact.image_of_continuousOn hd_cont).bddAbove
  have hDBar_nn : 0 ≤ DBar := let ⟨u₀, hu₀⟩ := hQ_ne
    (hd_nonneg u₀ hu₀).trans (le_csSup hd_bdd ⟨u₀, hu₀, rfl⟩)
  refine ⟨hDBar_nn, fun x ↦ ?_⟩
  have hcont₁ : ContinuousOn (fun u ↦ ⟪A x, u⟫ - φ u) Q :=
    ((continuous_const.inner continuous_id).continuousOn).sub hφ_cont
  have hbdd₁ : BddAbove ((fun u ↦ ⟪A x, u⟫ - φ u) '' Q) :=
    (hQ_compact.image_of_continuousOn hcont₁).bddAbove
  have hbdd₂ : BddAbove ((fun u ↦ ⟪A x, u⟫ - φ u - γ * d u) '' Q) :=
    (hQ_compact.image_of_continuousOn (hcont₁.sub (continuousOn_const.mul hd_cont))).bddAbove
  unfold nesterovSmooth nesterovObj
  constructor
  · have hle : sSup ((fun u ↦ ⟪A x, u⟫ - φ u - γ * d u) '' Q) ≤
        sSup ((fun u ↦ ⟪A x, u⟫ - φ u) '' Q) := by
      refine csSup_le (hQ_ne.image _) ?_; rintro _ ⟨u, hu, rfl⟩
      exact (by linarith [mul_nonneg hγ.le (hd_nonneg u hu)] :
        ⟪A x, u⟫ - φ u - γ * d u ≤ ⟪A x, u⟫ - φ u).trans (le_csSup hbdd₁ ⟨u, hu, rfl⟩)
    linarith
  · have hle : sSup ((fun u ↦ ⟪A x, u⟫ - φ u) '' Q) ≤
        sSup ((fun u ↦ ⟪A x, u⟫ - φ u - γ * d u) '' Q) + γ * DBar := by
      refine csSup_le (hQ_ne.image _) ?_; rintro _ ⟨u, hu, rfl⟩
      have h1 := le_csSup hbdd₂ ⟨u, hu, rfl⟩
      have h2 := mul_le_mul_of_nonneg_left (le_csSup hd_bdd ⟨u, hu, rfl⟩) hγ.le
      linarith
    linarith

/-- Unique maximizer existence for the Nesterov smoothing dual subproblem (`eq:smNes`). -/
theorem existsUnique_nesterovArgmax (A : Euc n →L[ℝ] Euc m) {φ d : Euc m → ℝ}
    {Q : Set (Euc m)} {σ γ : ℝ}
    (hQ_ne : Q.Nonempty) (hQ_compact : IsCompact Q)
    (hφ_cont : ContinuousOn φ Q) (hφ_conv : ConvexOn ℝ Q φ)
    (hd_cont : ContinuousOn d Q) (hd_sc : StrongConvexOn Q σ d)
    (hσ : 0 < σ) (hγ : 0 < γ) (x : Euc n) :
    ∃! u : Euc m, u ∈ Q ∧ IsMaxOn (fun u ↦ ⟪A x, u⟫ - φ u - γ * d u) Q u :=
  Optimization.existsUnique_isMaxOn_of_strongConcaveOn hQ_ne hQ_compact.isClosed
    ((((continuous_const.inner continuous_id).continuousOn).sub hφ_cont).sub
      (continuousOn_const.mul hd_cont))
    (strongConcaveOn_nesterovInner hφ_conv hd_sc hγ x) (mul_pos hγ hσ)

/-- Derivative-free strong-concavity perturbation inequality for maximizers of the Nesterov
dual subproblem: `(γ σ) ‖u₁ - u₂‖^2 ≤ ⟪A (x₁ - x₂), u₁ - u₂⟫` and
`‖u₁ - u₂‖ ≤ ‖A (x₁ - x₂)‖ / (γ σ)`. -/
theorem nesterovArgmax_perturbation {A : Euc n →L[ℝ] Euc m} {φ d : Euc m → ℝ}
    {Q : Set (Euc m)} {σ γ : ℝ} (hφ_conv : ConvexOn ℝ Q φ) (hd_sc : StrongConvexOn Q σ d)
    (hσ : 0 < σ) (hγ : 0 < γ) {x₁ x₂ : Euc n} {u₁ u₂ : Euc m}
    (hu₁ : u₁ ∈ Q) (hmax₁ : IsMaxOn (fun u ↦ ⟪A x₁, u⟫ - φ u - γ * d u) Q u₁)
    (hu₂ : u₂ ∈ Q) (hmax₂ : IsMaxOn (fun u ↦ ⟪A x₂, u⟫ - φ u - γ * d u) Q u₂) :
    (γ * σ) * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A (x₁ - x₂), u₁ - u₂⟫ ∧
      ‖u₁ - u₂‖ ≤ ‖A (x₁ - x₂)‖ / (γ * σ) := by
  have h1 := Optimization.half_mul_norm_sub_sq_le_sub_of_isMaxOn_strongConcaveOn
    (strongConcaveOn_nesterovInner hφ_conv hd_sc hγ x₁) hmax₁ hu₁ hu₂
  have h2 := Optimization.half_mul_norm_sub_sq_le_sub_of_isMaxOn_strongConcaveOn
    (strongConcaveOn_nesterovInner hφ_conv hd_sc hγ x₂) hmax₂ hu₂ hu₁
  rw [norm_sub_rev u₂ u₁] at h1
  have hquad : (γ * σ) * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A (x₁ - x₂), u₁ - u₂⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]; linarith
  refine ⟨hquad, (le_div_iff₀ (mul_pos hγ hσ)).2 ?_⟩
  have hcs := real_inner_le_norm (A (x₁ - x₂)) (u₁ - u₂)
  by_cases h0 : ‖u₁ - u₂‖ = 0
  · rw [h0, zero_mul]; exact norm_nonneg _
  · have hpos : 0 < ‖u₁ - u₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0); nlinarith

/-- Section 2.4, A.3 (`grad:NS`): Danskin gradient formula for Nesterov's smoothing:
`∇F_γ(x) = ∇f(x) + A^T u_γ(x)` where `u_γ(x)` is the unique maximizer over `Q`. -/
theorem hasGradientAt_nesterovSmooth {f : Euc n → ℝ} {A : Euc n →L[ℝ] Euc m}
    {φ d : Euc m → ℝ} {Q : Set (Euc m)} {σ γ : ℝ}
    (hQ_ne : Q.Nonempty) (hQ_compact : IsCompact Q)
    (hφ_cont : ContinuousOn φ Q) (hφ_conv : ConvexOn ℝ Q φ)
    (hd_cont : ContinuousOn d Q) (hd_sc : StrongConvexOn Q σ d)
    (hσ : 0 < σ) (hγ : 0 < γ) {x : Euc n} (hf_diff : DifferentiableAt ℝ f x)
    {uγx : Euc m} (huγx : uγx ∈ Q)
    (hmax : IsMaxOn (fun u ↦ ⟪A x, u⟫ - φ u - γ * d u) Q uγx) :
    HasGradientAt (nesterovSmooth f A φ d Q γ)
      (gradient f x + ContinuousLinearMap.adjoint A uγx) x := by
  choose uSel huSel_mem huSel_max using fun z ↦
    (existsUnique_nesterovArgmax A hQ_ne hQ_compact hφ_cont hφ_conv hd_cont hd_sc hσ hγ z).exists
  have huSel_x : uSel x = uγx :=
    (existsUnique_nesterovArgmax A hQ_ne hQ_compact hφ_cont hφ_conv hd_cont hd_sc hσ hγ x).unique
      ⟨huSel_mem x, huSel_max x⟩ ⟨huγx, hmax⟩
  have huSel_cont : ContinuousAt uSel x := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / (‖A‖ / (γ * σ) + 1), div_pos hε (by positivity), fun z hz ↦ ?_⟩
    rw [dist_eq_norm] at hz ⊢
    have hp := (nesterovArgmax_perturbation hφ_conv hd_sc hσ hγ
      (huSel_mem z) (huSel_max z) (huSel_mem x) (huSel_max x)).2
    have hlip : ‖uSel z - uSel x‖ ≤ (‖A‖ / (γ * σ)) * ‖z - x‖ := by
      calc ‖uSel z - uSel x‖ ≤ (‖A‖ * ‖z - x‖) / (γ * σ) :=
            hp.trans (div_le_div_of_nonneg_right (A.le_opNorm (z - x)) (mul_pos hγ hσ).le)
        _ = (‖A‖ / (γ * σ)) * ‖z - x‖ := by ring
    calc ‖uSel z - uSel x‖ ≤ (‖A‖ / (γ * σ) + 1) * ‖z - x‖ := by nlinarith [norm_nonneg (z - x)]
      _ < (‖A‖ / (γ * σ) + 1) * (ε / (‖A‖ / (γ * σ) + 1)) :=
          mul_lt_mul_of_pos_left hz (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hd_inner : ∀ p : Euc n × Euc m,
      HasGradientAt (fun z ↦ ⟪A z, p.2⟫ - φ p.2 - γ * d p.2)
        (ContinuousLinearMap.adjoint A p.2) p.1 := fun p ↦ by
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    have hfun : (fun z ↦ ⟪A z, p.2⟫ - φ p.2 - γ * d p.2) =
        fun z ↦ ⟪ContinuousLinearMap.adjoint A p.2, z⟫ - φ p.2 - γ * d p.2 :=
      funext fun z ↦ by rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    rw [hfun]
    exact (((innerSL ℝ (ContinuousLinearMap.adjoint A p.2)).hasFDerivAt.sub_const
      (φ p.2)).sub_const (γ * d p.2))
  have hd_sup : HasGradientAt (fun z ↦ sSup ((fun u ↦ ⟪A z, u⟫ - φ u - γ * d u) '' Q))
      (ContinuousLinearMap.adjoint A (uSel x)) x :=
    Optimization.hasGradientAt_sSup_of_isMaxOn
      (φ := fun z u ↦ ⟪A z, u⟫ - φ u - γ * d u)
      (gx := fun _ u ↦ ContinuousLinearMap.adjoint A u)
      (Eventually.of_forall fun z ↦ ⟨huSel_mem z, huSel_max z⟩)
      huSel_cont (Eventually.of_forall hd_inner)
      ((ContinuousLinearMap.adjoint A).continuous.comp continuous_snd).continuousAt
  rw [huSel_x] at hd_sup
  exact hasGradientAt_add_euc' hf_diff.hasGradientAt hd_sup

/-- Section 2.4, A.3 (`eq:49`): block coordinate-wise Lipschitz gradient of Nesterov's smoothing
with constants `L_i = L_i(f) + ‖A U_i‖^2 / (γ σ)`. -/
theorem hasBlockLipschitzGradOn_nesterovSmooth (P : BlockPartition n N)
    {f : Euc n → ℝ} {Lf : Fin N → ℝ} (A : Euc n →L[ℝ] Euc m)
    {φ d : Euc m → ℝ} {Q : Set (Euc m)} {σ γ : ℝ}
    (hQ_ne : Q.Nonempty) (hQ_compact : IsCompact Q)
    (hφ_cont : ContinuousOn φ Q) (hφ_conv : ConvexOn ℝ Q φ)
    (hd_cont : ContinuousOn d Q) (hd_sc : StrongConvexOn Q σ d)
    (hσ : 0 < σ) (hγ : 0 < γ)
    (hf_lip : P.HasBlockLipschitzGradOn Set.univ f Lf) :
    P.HasBlockLipschitzGradOn Set.univ (nesterovSmooth f A φ d Q γ)
      (fun i ↦ Lf i + ‖A.comp (P.embed i).toContinuousLinearMap‖ ^ 2 / (γ * σ)) := by
  have hγσ : 0 < γ * σ := mul_pos hγ hσ
  choose uSel huSel_mem huSel_max using fun z ↦
    (existsUnique_nesterovArgmax A hQ_ne hQ_compact hφ_cont hφ_conv hd_cont hd_sc hσ hγ z).exists
  have hgrad : ∀ z : Euc n,
      HasGradientAt (nesterovSmooth f A φ d Q γ)
        (gradient f z + ContinuousLinearMap.adjoint A (uSel z)) z := fun z ↦
    hasGradientAt_nesterovSmooth hQ_ne hQ_compact hφ_cont hφ_conv hd_cont hd_sc hσ hγ
      (hf_lip.2.1 z) (huSel_mem z) (huSel_max z)
  refine ⟨fun i ↦ add_pos_of_pos_of_nonneg (hf_lip.1 i) (by positivity),
    fun z ↦ (hgrad z).differentiableAt, fun i x h _ _ ↦ ?_⟩
  let Ai := A.comp (P.embed i).toContinuousLinearMap
  have hsplit : P.proj i (gradient (nesterovSmooth f A φ d Q γ) (x + P.embed i h) -
        gradient (nesterovSmooth f A φ d Q γ) x) =
      P.proj i (gradient f (x + P.embed i h) - gradient f x) +
        P.proj i (ContinuousLinearMap.adjoint A (uSel (x + P.embed i h) - uSel x)) := by
    rw [(hgrad (x + P.embed i h)).gradient, (hgrad x).gradient,
      map_sub, map_sub, map_add, map_add, map_sub, map_sub]; abel
  have hproj_adj : ∀ w : Euc m,
      ‖P.proj i (ContinuousLinearMap.adjoint A w)‖ ≤ ‖Ai‖ * ‖w‖ := fun w ↦ by
    set v := P.proj i (ContinuousLinearMap.adjoint A w)
    have hv_sq : ‖v‖ ^ 2 ≤ ‖Ai‖ * ‖w‖ * ‖v‖ := by
      rw [← real_inner_self_eq_norm_sq, show ⟪v, v⟫ = ⟪w, Ai v⟫ by
        change ⟪P.proj i (ContinuousLinearMap.adjoint A w), v⟫ = ⟪w, A (P.embed i v)⟫
        rw [← P.inner_embed_right, ContinuousLinearMap.adjoint_inner_left]]
      calc ⟪w, Ai v⟫ ≤ ‖w‖ * ‖Ai v‖ := real_inner_le_norm _ _
        _ ≤ ‖w‖ * (‖Ai‖ * ‖v‖) := mul_le_mul_of_nonneg_left (Ai.le_opNorm v) (norm_nonneg w)
        _ = ‖Ai‖ * ‖w‖ * ‖v‖ := by ring
    by_cases hv0 : ‖v‖ = 0
    · rw [hv0]; positivity
    · have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0); nlinarith
  have hu_bound : ‖uSel (x + P.embed i h) - uSel x‖ ≤ (‖Ai‖ / (γ * σ)) * ‖h‖ := by
    have hp := (nesterovArgmax_perturbation hφ_conv hd_sc hσ hγ
      (huSel_mem (x + P.embed i h)) (huSel_max (x + P.embed i h))
      (huSel_mem x) (huSel_max x)).2
    rw [add_sub_cancel_left] at hp
    calc ‖uSel (x + P.embed i h) - uSel x‖ ≤ (‖Ai‖ * ‖h‖) / (γ * σ) :=
          hp.trans (div_le_div_of_nonneg_right (Ai.le_opNorm h) hγσ.le)
      _ = (‖Ai‖ / (γ * σ)) * ‖h‖ := by ring
  have hsecond : ‖P.proj i (ContinuousLinearMap.adjoint A (uSel (x + P.embed i h) - uSel x))‖ ≤
      (‖Ai‖ ^ 2 / (γ * σ)) * ‖h‖ := by
    calc ‖P.proj i (ContinuousLinearMap.adjoint A (uSel (x + P.embed i h) - uSel x))‖
        ≤ ‖Ai‖ * ((‖Ai‖ / (γ * σ)) * ‖h‖) :=
          (hproj_adj _).trans (mul_le_mul_of_nonneg_left hu_bound (norm_nonneg Ai))
      _ = (‖Ai‖ ^ 2 / (γ * σ)) * ‖h‖ := by ring
  rw [hsplit]
  calc _ ≤ ‖P.proj i (gradient f (x + P.embed i h) - gradient f x)‖ +
          ‖P.proj i (ContinuousLinearMap.adjoint A (uSel (x + P.embed i h) - uSel x))‖ :=
        norm_add_le _ _
    _ ≤ Lf i * ‖h‖ + (‖Ai‖ ^ 2 / (γ * σ)) * ‖h‖ :=
        add_le_add (hf_lip.2.2 i x h (Set.mem_univ _) (Set.mem_univ _)) hsecond
    _ = (Lf i + ‖Ai‖ ^ 2 / (γ * σ)) * ‖h‖ := by ring

/-- Section 2.4, A.4: convexity of Nesterov's smoothing as the sum of convex `f` and a
pointwise supremum of affine functions in `x`. -/
theorem convexOn_nesterovSmooth {f : Euc n → ℝ} (A : Euc n →L[ℝ] Euc m)
    {φ d : Euc m → ℝ} {Q : Set (Euc m)} (γ : ℝ)
    (hQ_ne : Q.Nonempty) (hQ_compact : IsCompact Q)
    (hφ_cont : ContinuousOn φ Q) (hd_cont : ContinuousOn d Q)
    (hf_conv : ConvexOn ℝ Set.univ f) :
    ConvexOn ℝ Set.univ (nesterovSmooth f A φ d Q γ) := by
  have hsup_conv : ConvexOn ℝ Set.univ
      (fun x : Euc n ↦ sSup ((fun u ↦ ⟪A x, u⟫ - φ u - γ * d u) '' Q)) := by
    refine ⟨convex_univ, fun x₁ _ x₂ _ a c ha hc hac ↦ ?_⟩
    simp only [smul_eq_mul]
    have hbdd : ∀ x : Euc n, BddAbove ((fun u ↦ ⟪A x, u⟫ - φ u - γ * d u) '' Q) := fun x ↦
      (hQ_compact.image_of_continuousOn
        ((((continuous_const.inner continuous_id).continuousOn).sub hφ_cont).sub
          (continuousOn_const.mul hd_cont))).bddAbove
    refine csSup_le (hQ_ne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have h1 := le_csSup (hbdd x₁) ⟨u, hu, rfl⟩
    have h2 := le_csSup (hbdd x₂) ⟨u, hu, rfl⟩
    have hlin : ⟪A (a • x₁ + c • x₂), u⟫ - φ u - γ * d u =
        a * (⟪A x₁, u⟫ - φ u - γ * d u) + c * (⟪A x₂, u⟫ - φ u - γ * d u) := by
      rw [map_add, map_smul, map_smul, inner_add_left, inner_smul_left, inner_smul_left,
        conj_trivial, conj_trivial]
      have hconst : φ u + γ * d u = (a + c) * (φ u + γ * d u) := by rw [hac, one_mul]
      linarith
    change ⟪A (a • x₁ + c • x₂), u⟫ - φ u - γ * d u ≤ _
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hc)
  exact hf_conv.add hsup_conv

/-- Section 2.4 (`sec:Nesterov`): full verification of Assumption 1 (`IsSmoothApprox`) for
Nesterov's smoothing with `B = id`, `C = id`, `D = sSup (d '' Q)`, and
`L_i = L_i(f) + ‖A U_i‖^2 / (γ σ)`. -/
theorem isSmoothApprox_nesterovSmooth (P : BlockPartition n N)
    {f : Euc n → ℝ} {Lf : Fin N → ℝ} (A : Euc n →L[ℝ] Euc m)
    {φ d : Euc m → ℝ} {Q : Set (Euc m)} {σ γ FStar FγStar : ℝ}
    (hQ_ne : Q.Nonempty) (hQ_compact : IsCompact Q)
    (hφ_cont : ContinuousOn φ Q) (hφ_conv : ConvexOn ℝ Q φ)
    (hd_cont : ContinuousOn d Q) (hd_sc : StrongConvexOn Q σ d)
    (hd_nonneg : ∀ u ∈ Q, 0 ≤ d u) (hσ : 0 < σ) (hγ : 0 < γ)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : P.HasBlockLipschitzGradOn Set.univ f Lf)
    (hFStar_le : ∀ x, FStar ≤ nesterovObj f A φ Q x)
    (hFStar_att : ∃ x₀, nesterovObj f A φ Q x₀ = FStar)
    (hFγStar_le : ∀ x, FγStar ≤ nesterovSmooth f A φ d Q γ x) :
    IsSmoothApprox P (fun x ↦ (nesterovObj f A φ Q x : EReal)) FStar
      (nesterovSmooth f A φ d Q γ) FγStar γ id id (sSup (d '' Q))
      (fun i ↦ Lf i + ‖A.comp (P.embed i).toContinuousLinearMap‖ ^ 2 / (γ * σ)) := by
  have hsand := nesterovSmooth_sandwich f A hQ_ne hQ_compact hφ_cont hd_cont hd_nonneg hγ
  exact
    { gamma_pos := hγ
      ne_bot := fun _ ↦ EReal.coe_ne_bot _
      FStar_le := fun x ↦ EReal.coe_le_coe_iff.2 (hFStar_le x)
      FγStar_le := hFγStar_le
      opt_le := let ⟨x₀, hx₀⟩ := hFStar_att; (hFγStar_le x₀).trans ((hsand.2 x₀).1.trans_eq hx₀)
      D_nonneg := hsand.1
      lower_bound := fun x ↦ EReal.coe_le_coe_iff.2 (hsand.2 x).2
      upper_bound := fun x ↦ EReal.coe_le_coe_iff.2 (hsand.2 x).1
      block_lip := hasBlockLipschitzGradOn_nesterovSmooth P A hQ_ne hQ_compact
        hφ_cont hφ_conv hd_cont hd_sc hσ hγ hf_lip
      convex := convexOn_nesterovSmooth A γ hQ_ne hQ_compact hφ_cont hd_cont hf_conv }

end NesterovSmoothing

end Papers.arxiv_2401_04640
