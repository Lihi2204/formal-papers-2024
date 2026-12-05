module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kananart Kuwaranancharoen, Lei Xin, Shreyas
   Sundaram, "Scalable Distributed Optimization of Multi-Dimensional Functions Despite Byzantine
   Adversaries", arXiv:2403.06502 (v1), https://arxiv.org/abs/2403.06502v1, DOI:
   https://doi.org/10.1109/TSIPN.2024.3379844. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2403_06502.ConvexGeometry
import PaperLib.Analysis.Convex.FenchelRockafellar
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# Convergence Radius, True-Solution Containment, and Section 5.4 Region Geometry

This module formalizes the convergence radius `s*(ξ, ε)`, the finite-sum Moreau–Rockafellar
subdifferential optimality rule and true-solution containment theorem, and the Section 5.4
quadratic condition-number angle bound (with shifted-center counterexample) and `d = 1` region
identities for Kuwaranancharoen, Xin, and Sundaram (`arXiv:2403.06502v1`).

## Main declarations

- `Papers.arxiv_2403_06502.tildeR`, `Papers.arxiv_2403_06502.convRadius`,
  `Papers.arxiv_2403_06502.canonicalConvRadius`: distance `R̃_i := ‖x_i^* - y[∞]‖` and
  convergence radius `s*(ξ, ε)`.
- `Papers.arxiv_2403_06502.bddBelow_convRadius_zero_Ioi`,
  `Papers.arxiv_2403_06502.sInf_convRadius_pos_xi_eq`: lower bound and `ξ → 0+` reduction.
- `Papers.arxiv_2403_06502.exists_subgrad_sum_zero_of_isMinOn_regularObjective`,
  `Papers.arxiv_2403_06502.true_solution_mem_closedBall`,
  `Papers.arxiv_2403_06502.true_solution_mem_canonical_closedBall`: Moreau–Rockafellar sum rule
  and containment `x* ∈ B(y[∞], inf_{ε > 0} s*(0, ε))`.
- `Papers.arxiv_2403_06502.hasGradientAt_half_norm_sq_linear`,
  `Papers.arxiv_2403_06502.quadratic_sec_sup_angle_le_condSq`,
  `Papers.arxiv_2403_06502.shifted_quadratic_sec_sup_angle_le_condSq`,
  `Papers.arxiv_2403_06502.shifted_quadratic_angle_counterexample`: quadratic condition-number
  bound `sec(sup ∠((A^T A)x, x)) ≤ (‖A‖ ‖A^{-1}‖)^2` and nonzero-shift counterexample.
- `Papers.arxiv_2403_06502.subgradAngleBound_eq_zero_of_dim_one`,
  `Papers.arxiv_2403_06502.sInf_canonicalConvRadius_eq_dim_one`,
  `Papers.arxiv_2403_06502.dim_one_region_midpoint`,
  `Papers.arxiv_2403_06502.dim_one_region_endpoints`: `d = 1` region identities.

## Source correspondence

- `contents/sec-result.tex`: `\eqref{def: tilde R_i}`, `\eqref{def: conv radius}`, `thm: true_sol`.
- `contents/sec-supp_proof_true.tex`: proof of `thm: true_sol`.
- `contents/sec-discussion.tex`: Section 5.4 quadratic condition-number bound and `d = 1` regions.

## Formalization Notes

- Section 5.4 (`contents/sec-discussion.tex:27`) extends
  `sec(sup_{x ≠ x_*} ∠(g(x), x - x_*)) ≤ (‖A‖ ‖A^{-1}‖)^2` to
  `f(x) = (1/2) ‖A(x - x_*) + b‖^2` with arbitrary `b ∈ ℝ^d`. When `b ≠ 0`, `x_*` is not the
  minimizer `x_min = x_* - A^{-1} b`, and `∠(∇f(x), x - x_*)` reaches `π` on the segment between
  `x_min` and `x_*` (`shifted_quadratic_angle_counterexample`); centering at `x_min` restores the
  bound (`shifted_quadratic_sec_sup_angle_le_condSq`).
-/

public section

namespace Papers.arxiv_2403_06502

open Topology

/-! ### Convergence radius `s*(ξ, ε)` -/

section ConvergenceRadius

/-- Distance `R̃_i := ‖x_i^* - y[∞]‖` from agent `i`'s local minimizer to the consensus point. -/
noncomputable def tildeR {d : ℕ} (xiStar yInf : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖xiStar - yInf‖

lemma tildeR_def {d : ℕ} (xiStar yInf : EuclideanSpace ℝ (Fin d)) :
    tildeR xiStar yInf = ‖xiStar - yInf‖ := by rfl

@[simp]
theorem tildeR_nonneg {d : ℕ} (xiStar yInf : EuclideanSpace ℝ (Fin d)) :
    0 ≤ tildeR xiStar yInf :=
  norm_nonneg _

/-- Convergence radius `s*(ξ, ε) := max_{i ∈ ℛ} max(R̃_i / cos θ_i(ε), R̃_i + δ_i(ε)) + ξ`. -/
noncomputable def convRadius {V : Type*} {d : ℕ} (A : Set V)
    (xStar : V → EuclideanSpace ℝ (Fin d)) (yInf : EuclideanSpace ℝ (Fin d))
    (δ θ : V → ℝ → ℝ) (ξ ε : ℝ) : ℝ :=
  sSup ((fun i : V ↦ max (tildeR (xStar i) yInf / Real.cos (θ i ε))
    (tildeR (xStar i) yInf + δ i ε)) '' Aᶜ) + ξ

lemma convRadius_def {V : Type*} {d : ℕ} (A : Set V)
    (xStar : V → EuclideanSpace ℝ (Fin d)) (yInf : EuclideanSpace ℝ (Fin d))
    (δ θ : V → ℝ → ℝ) (ξ ε : ℝ) :
    convRadius A xStar yInf δ θ ξ ε =
      sSup ((fun i : V ↦ max (tildeR (xStar i) yInf / Real.cos (θ i ε))
        (tildeR (xStar i) yInf + δ i ε)) '' Aᶜ) + ξ := by rfl

/-- Canonical convergence radius built from the sharpest sublevel radii and angle bounds. -/
noncomputable def canonicalConvRadius {V : Type*} {d : ℕ} (A : Set V)
    (f : V → EuclideanSpace ℝ (Fin d) → ℝ) (xStar : V → EuclideanSpace ℝ (Fin d))
    (yInf : EuclideanSpace ℝ (Fin d)) (ξ ε : ℝ) : ℝ :=
  convRadius A xStar yInf (fun i ε' ↦ sublevelRadius (f i) (xStar i) ε')
    (fun i ε' ↦ subgradAngleBound (f i) (xStar i) ε') ξ ε

lemma canonicalConvRadius_def {V : Type*} {d : ℕ} (A : Set V)
    (f : V → EuclideanSpace ℝ (Fin d) → ℝ) (xStar : V → EuclideanSpace ℝ (Fin d))
    (yInf : EuclideanSpace ℝ (Fin d)) (ξ ε : ℝ) :
    canonicalConvRadius A f xStar yInf ξ ε =
      convRadius A xStar yInf (fun i ε' ↦ sublevelRadius (f i) (xStar i) ε')
        (fun i ε' ↦ subgradAngleBound (f i) (xStar i) ε') ξ ε := by rfl

/-- For finite `V`, nonempty `Aᶜ`, and `δ_i(ε) > 0`, each term in `convRadius` is nonnegative and
`0 ≤ convRadius A xStar yInf δ θ 0 ε` for all `ε > 0`. -/
theorem bddBelow_convRadius_zero_Ioi {V : Type*} [Finite V] {d : ℕ} {A : Set V}
    (hR : Aᶜ.Nonempty) (xStar : V → EuclideanSpace ℝ (Fin d)) (yInf : EuclideanSpace ℝ (Fin d))
    (δ θ : V → ℝ → ℝ) (hδ : ∀ i ∈ Aᶜ, ∀ ε > 0, 0 < δ i ε) :
    BddBelow ((fun ε : ℝ ↦ convRadius A xStar yInf δ θ 0 ε) '' Set.Ioi 0) ∧
      ∀ ε > 0, 0 ≤ convRadius A xStar yInf δ θ 0 ε := by
  have hnonneg : ∀ ε > 0, 0 ≤ convRadius A xStar yInf δ θ 0 ε := fun ε hε ↦ by
    rw [convRadius_def, add_zero]; rcases hR with ⟨i₀, hi₀⟩
    exact le_trans (le_max_of_le_right (add_nonneg (tildeR_nonneg _ _) (hδ i₀ hi₀ ε hε).le))
      (le_csSup (Set.Finite.image _ (Set.toFinite Aᶜ)).bddAbove ⟨i₀, hi₀, rfl⟩)
  exact ⟨⟨0, by rintro _ ⟨ε, hε, rfl⟩; exact hnonneg ε hε⟩, hnonneg⟩

/-- Taking the infimum over both `ξ > 0` and `ε > 0` of `s*(ξ, ε)` coincides with
`inf_{ε > 0} s*(0, ε)`. -/
theorem sInf_convRadius_pos_xi_eq {V : Type*} [Finite V] {d : ℕ} {A : Set V}
    (hR : Aᶜ.Nonempty) (xStar : V → EuclideanSpace ℝ (Fin d)) (yInf : EuclideanSpace ℝ (Fin d))
    (δ θ : V → ℝ → ℝ) (hδ : ∀ i ∈ Aᶜ, ∀ ε > 0, 0 < δ i ε) :
    sInf {r : ℝ | ∃ ξ > 0, ∃ ε > 0, r = convRadius A xStar yInf δ θ ξ ε} =
      sInf ((fun ε : ℝ ↦ convRadius A xStar yInf δ θ 0 ε) '' Set.Ioi 0) := by
  set S : Set ℝ := {r : ℝ | ∃ ξ > 0, ∃ ε > 0, r = convRadius A xStar yInf δ θ ξ ε}
  obtain ⟨⟨m, hm⟩, _⟩ := bddBelow_convRadius_zero_Ioi hR xStar yInf δ θ hδ
  have hadd : ∀ ξ ε, convRadius A xStar yInf δ θ ξ ε =
      convRadius A xStar yInf δ θ 0 ε + ξ := fun ξ ε ↦ by simp only [convRadius_def, add_zero]
  have hS_bdd : BddBelow S :=
    ⟨m, by rintro _ ⟨ξ, hξ, ε, hε, rfl⟩; rw [hadd]; linarith [hm ⟨ε, hε, rfl⟩]⟩
  refine le_antisymm (le_csInf ⟨_, 1, one_pos, rfl⟩ ?_)
    (le_csInf ⟨_, 1, one_pos, 1, one_pos, rfl⟩ ?_)
  · rintro _ ⟨ε, hε, rfl⟩; refine le_of_forall_pos_le_add fun δ' hδ' ↦ ?_
    have hle := csInf_le hS_bdd ⟨δ', hδ', ε, hε, rfl⟩; rwa [hadd] at hle
  · rintro _ ⟨ξ, hξ, ε, hε, rfl⟩; rw [hadd]; linarith [csInf_le ⟨m, hm⟩ ⟨ε, hε, rfl⟩]

end ConvergenceRadius

/-! ### Moreau–Rockafellar finite-sum rule and true-solution containment -/

section TrueSolution

private lemma convex_epigraph_coe {d : ℕ} {fi : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ConvexOn ℝ Set.univ fi) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | (fi p.1 : EReal) ≤ p.2} := by
  simpa only [Set.mem_univ, true_and, EReal.coe_le_coe_iff] using convexOn_iff_convex_epigraph.1 hf

private lemma mem_euclideanSubdiff_finset_sum {ι : Type*} {d : ℕ}
    (s : Finset ι) {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) {x g : EuclideanSpace ℝ (Fin d)}
    (hg : g ∈ euclideanSubdiff (fun z ↦ ∑ i ∈ s, f i z) x) :
    ∃ gi : ι → EuclideanSpace ℝ (Fin d),
      (∀ i ∈ s, gi i ∈ euclideanSubdiff (f i) x) ∧ ∑ i ∈ s, gi i = g := by
  classical
  have hconv_all : ∀ t : Finset ι, (∀ i ∈ t, ConvexOn ℝ Set.univ (f i)) →
      ConvexOn ℝ Set.univ (fun z ↦ ∑ i ∈ t, f i z) := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => intro _; simpa using convexOn_const (0 : ℝ) convex_univ
    | @insert a t hat ih =>
        intro ht; rw [show (fun z ↦ ∑ i ∈ insert a t, f i z) = f a + fun z ↦ ∑ i ∈ t, f i z by
          ext z; simp [Finset.sum_insert hat]]
        exact (ht a (Finset.mem_insert_self a t)).add
          (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on generalizing g with
  | empty =>
      refine ⟨fun _ ↦ 0, fun _ h ↦ False.elim (Finset.notMem_empty _ h), ?_⟩
      simp only [Finset.sum_empty] at hg ⊢
      have h0 := (mem_euclideanSubdiff_iff.mp hg) (x + g)
      simp only [add_sub_cancel_left, real_inner_self_eq_norm_sq, add_le_iff_nonpos_right] at h0
      exact (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖g‖, norm_nonneg g])).symm
  | @insert a s has ih =>
      have hfs : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hconv_s := hconv_all s hfs
      let Fa : EuclideanSpace ℝ (Fin d) → EReal := fun z ↦ (f a z : EReal)
      let Fs : EuclideanSpace ℝ (Fin d) → EReal := fun z ↦ ((∑ i ∈ s, f i z : ℝ) : EReal)
      have hsum_fn : (fun z ↦ ((∑ i ∈ insert a s, f i z : ℝ) : EReal)) = Fa + Fs := by
        ext z; simp [Fa, Fs, Finset.sum_insert has, EReal.coe_add]
      have hqual : ∃ x₀ : EuclideanSpace ℝ (Fin d),
          Fa x₀ ≠ ⊤ ∧ Fs x₀ ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, Fs w ≤ (M : EReal) :=
        ⟨x, EReal.coe_ne_top _, EReal.coe_ne_top _, (∑ i ∈ s, f i x) + 1,
          (((continuous_of_convexOn_univ hconv_s).continuousAt (x := x)).eventually_lt
            continuousAt_const (by linarith)).mono fun _ hw ↦ EReal.coe_le_coe_iff.mpr hw.le⟩
      have hmr := TauCeti.subdifferential_innerₗ_add_eq
        (convex_epigraph_coe (hf a (Finset.mem_insert_self a s))) (convex_epigraph_coe hconv_s)
        (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _) hqual x
      have hg' : g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) (Fa + Fs) x := by
        change g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
          (fun z ↦ ((∑ i ∈ insert a s, f i z : ℝ) : EReal)) x at hg; rwa [← hsum_fn]
      rw [hmr] at hg'; rcases Set.mem_add.mp hg' with ⟨ga, hga, gs, hgs, rfl⟩
      obtain ⟨gi, hgi_mem, hgi_sum⟩ := ih hfs (g := gs) hgs
      refine ⟨Function.update gi a ga, fun i hi ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | his
        · simpa [Function.update_self] using hga
        · have hne : i ≠ a := fun heq ↦ has (heq ▸ his)
          simpa [Function.update_of_ne hne] using hgi_mem i his
      · rw [Finset.sum_insert has, Function.update_self, Finset.sum_update_of_notMem has, hgi_sum]

/-- Finite-sum Moreau–Rockafellar optimality for `regularObjective`: when `V` is finite, `Aᶜ`
is nonempty, every `f_i` (`i ∈ Aᶜ`) is convex on `ℝ^d`, and `xSol` minimizes `regularObjective A f`,
there exist `g_i ∈ ∂f_i(xSol)` for `i ∈ Aᶜ` whose sum vanishes (`∑ᶠ i ∈ Aᶜ, g_i = 0`). -/
theorem exists_subgrad_sum_zero_of_isMinOn_regularObjective {V : Type*} [Finite V] {d : ℕ}
    {A : Set V} (hR : Aᶜ.Nonempty) {f : V → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i ∈ Aᶜ, ConvexOn ℝ Set.univ (f i)) {xSol : EuclideanSpace ℝ (Fin d)}
    (hxSol : IsMinOn (regularObjective A f) Set.univ xSol) :
    ∃ g : V → EuclideanSpace ℝ (Fin d),
      (∀ i ∈ Aᶜ, g i ∈ euclideanSubdiff (f i) xSol) ∧ ∑ᶠ i ∈ Aᶜ, g i = 0 := by
  classical
  have hfin : Aᶜ.Finite := Set.toFinite Aᶜ
  have hcard_pos : (0 : ℝ) < Aᶜ.ncard := Nat.cast_pos.mpr ((Set.ncard_pos hfin).mpr hR)
  have hmin_sum : IsMinOn (fun z ↦ ∑ i ∈ hfin.toFinset, f i z) Set.univ xSol := by
    rw [isMinOn_iff] at hxSol ⊢; intro z _; have hle := hxSol z (Set.mem_univ z)
    simp only [regularObjective_apply, finsum_mem_eq_finite_toFinset_sum _ hfin] at hle
    exact (mul_le_mul_iff_right₀ (inv_pos.mpr hcard_pos)).mp hle
  obtain ⟨gi, hgi_mem, hgi_sum⟩ := mem_euclideanSubdiff_finset_sum hfin.toFinset
    (fun i hi ↦ hf i (hfin.mem_toFinset.mp hi))
    (isMinOn_univ_iff_zero_mem_euclideanSubdiff.mp hmin_sum)
  refine ⟨gi, fun i hi ↦ hgi_mem i (hfin.mem_toFinset.mpr hi), ?_⟩
  rwa [finsum_mem_eq_finite_toFinset_sum _ hfin]

/-- True-solution containment (general `(δ, θ)` form): under `[Finite V]`, `Aᶜ.Nonempty`,
convexity, valid sublevel radii `δ_i(ε)` and subgradient angle bounds `θ_i(ε)` around `x_i^*`
for all `i ∈ Aᶜ` and `ε > 0`, every minimizer `x*` of `regularObjective A f` lies in
`B(y[∞], inf_{ε > 0} convRadius A xStar yInf δ θ 0 ε)`. -/
theorem true_solution_mem_closedBall {V : Type*} [Finite V] {d : ℕ}
    {A : Set V} (hR : Aᶜ.Nonempty) {f : V → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i ∈ Aᶜ, ConvexOn ℝ Set.univ (f i))
    {xStar : V → EuclideanSpace ℝ (Fin d)}
    (yInf : EuclideanSpace ℝ (Fin d)) (δ θ : V → ℝ → ℝ)
    (hδ : ∀ i ∈ Aᶜ, ∀ ε > 0, IsSublevelRadius (f i) (xStar i) ε (δ i ε))
    (hθ : ∀ i ∈ Aᶜ, ∀ ε > 0, IsSubgradAngleBound (f i) (xStar i) ε (θ i ε))
    {xSol : EuclideanSpace ℝ (Fin d)}
    (hxSol : IsMinOn (regularObjective A f) Set.univ xSol) :
    xSol ∈ Metric.closedBall yInf
      (sInf ((fun ε : ℝ ↦ convRadius A xStar yInf δ θ 0 ε) '' Set.Ioi 0)) := by
  classical
  rw [Metric.mem_closedBall, dist_eq_norm]; by_contra hlt; push Not at hlt
  have hT_ne : ((fun ε : ℝ ↦ convRadius A xStar yInf δ θ 0 ε) '' Set.Ioi 0).Nonempty :=
    ⟨convRadius A xStar yInf δ θ 0 1, 1, one_pos, rfl⟩
  obtain ⟨_, ⟨ε, hε, rfl⟩, hrad_lt⟩ := exists_lt_of_csInf_lt hT_ne hlt
  obtain ⟨gi, hgi_mem, hgi_sum⟩ := exists_subgrad_sum_zero_of_isMinOn_regularObjective hR hf hxSol
  have hbdd_i : BddAbove ((fun j : V ↦ max (tildeR (xStar j) yInf / Real.cos (θ j ε))
      (tildeR (xStar j) yInf + δ j ε)) '' Aᶜ) := (Set.Finite.image _ (Set.toFinite Aᶜ)).bddAbove
  have hterm_le : ∀ i ∈ Aᶜ, max (tildeR (xStar i) yInf / Real.cos (θ i ε))
      (tildeR (xStar i) yInf + δ i ε) < ‖xSol - yInf‖ := fun i hi ↦ by
    have hle : max (tildeR (xStar i) yInf / Real.cos (θ i ε))
        (tildeR (xStar i) yInf + δ i ε) ≤ convRadius A xStar yInf δ θ 0 ε := by
      rw [convRadius_def, add_zero]; exact le_csSup hbdd_i ⟨i, hi, rfl⟩
    exact lt_of_le_of_lt hle hrad_lt
  have hnot_sub : ∀ i ∈ Aᶜ, xSol ∉ sublevelSet (f i) (xStar i) ε := fun i hi hmem ↦ by
    have hx_ball := (isSublevelRadius_iff.mp (hδ i hi ε hε)).2 hmem
    rw [Metric.mem_closedBall, dist_eq_norm] at hx_ball
    have hsub := norm_add_le (xSol - xStar i) (xStar i - yInf)
    rw [show (xSol - xStar i) + (xStar i - yInf) = xSol - yInf by abel] at hsub
    linarith [tildeR_def (xStar i) yInf, lt_of_le_of_lt (le_max_right _ _) (hterm_le i hi)]
  have hgi_ne : ∀ i ∈ Aᶜ, gi i ≠ 0 := fun i hi ↦
    (norm_subgrad_ge_of_notMem_sublevelSet (hf i hi) hε (hδ i hi ε hε)
      (hnot_sub i hi) (hgi_mem i hi)).2
  have hx_pos : 0 < ‖xSol - yInf‖ := by
    rcases hR with ⟨i₀, hi₀⟩
    have hδ0 := (isSublevelRadius_iff.mp (hδ i₀ hi₀ ε hε)).1.le
    linarith [tildeR_nonneg (xStar i₀) yInf, lt_of_le_of_lt (le_max_right _ _) (hterm_le i₀ hi₀)]
  have hx_ne : xSol - yInf ≠ 0 := norm_pos_iff.mp hx_pos
  have hang_lt_pi2 : ∀ i ∈ Aᶜ, InnerProductGeometry.angle (gi i) (xSol - yInf) < Real.pi / 2 := by
    intro i hi; rcases isSubgradAngleBound_iff.mp (hθ i hi ε hε) with ⟨hθ_mem, hθ_ub⟩
    have hgrad_ang : InnerProductGeometry.angle (gi i) (xSol - xStar i) ≤ θ i ε := by
      have h1 := hθ_ub xSol (hnot_sub i hi) (gi i) (hgi_mem i hi)
      rwa [show xStar i - xSol = -(xSol - xStar i) from (neg_sub _ _).symm,
        InnerProductGeometry.angle_neg_neg] at h1
    have hcone_ang :
        InnerProductGeometry.angle (xSol - xStar i) (xSol - yInf) < Real.pi / 2 - θ i ε := by
      have hcos_pos : 0 < Real.cos (θ i ε) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_mem.1, Real.pi_pos], hθ_mem.2⟩
      by_cases hR0 : tildeR (xStar i) yInf = 0
      · rw [sub_eq_zero.mp (norm_eq_zero.mp hR0), InnerProductGeometry.angle_self hx_ne]
        exact sub_pos.mpr hθ_mem.2
      · have hR_pos : 0 < tildeR (xStar i) yInf := lt_of_le_of_ne (tildeR_nonneg _ _) (Ne.symm hR0)
        have hsec_lt : tildeR (xStar i) yInf / Real.cos (θ i ε) < ‖xSol - yInf‖ :=
          lt_of_le_of_lt (le_max_left _ _) (hterm_le i hi)
        have hx_notMem : xSol ∉ Metric.closedBall yInf (tildeR (xStar i) yInf) := by
          rw [Metric.mem_closedBall, dist_eq_norm, not_le]
          exact lt_of_le_of_lt (le_div_self hR_pos.le hcos_pos (Real.cos_le_one _)) hsec_lt
        have hle_arcsin := angle_sub_le_arcsin_of_notMem_closedBall (tildeR_nonneg (xStar i) yInf)
          hx_notMem (by rw [Metric.mem_closedBall, dist_eq_norm, tildeR_def])
        have harcsin_lt : Real.arcsin (tildeR (xStar i) yInf / ‖xSol - yInf‖) <
            Real.arcsin (Real.cos (θ i ε)) := Real.arcsin_lt_arcsin
          (by linarith [div_nonneg (tildeR_nonneg (xStar i) yInf) hx_pos.le])
          ((div_lt_iff₀ hx_pos).mpr (by linarith [(div_lt_iff₀ hcos_pos).mp hsec_lt]))
          (Real.cos_le_one _)
        have harcsin_cos : Real.arcsin (Real.cos (θ i ε)) = Real.pi / 2 - θ i ε := by
          rw [← Real.sin_pi_div_two_sub]
          exact Real.arcsin_sin (by linarith [hθ_mem.2, Real.pi_pos])
            (by linarith [hθ_mem.1, Real.pi_pos])
        linarith
    linarith [InnerProductGeometry.angle_le_angle_add_angle (gi i) (xSol - xStar i) (xSol - yInf)]
  have hinner_pos : ∀ i ∈ Aᶜ, 0 < inner ℝ (gi i) (xSol - yInf) := fun i hi ↦ by
    have hcos_pos : 0 < Real.cos (InnerProductGeometry.angle (gi i) (xSol - yInf)) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [InnerProductGeometry.angle_nonneg (gi i) (xSol - yInf),
        Real.pi_pos], hang_lt_pi2 i hi⟩
    rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm (gi i) (xSol - yInf)]
    exact mul_pos hcos_pos (mul_pos (norm_pos_iff.mpr (hgi_ne i hi)) hx_pos)
  have hfin : Aᶜ.Finite := Set.toFinite Aᶜ
  have hsum_inner : inner ℝ (∑ᶠ i ∈ Aᶜ, gi i) (xSol - yInf) =
      ∑ i ∈ hfin.toFinset, inner ℝ (gi i) (xSol - yInf) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin, sum_inner]
  rcases hR with ⟨i₀, hi₀⟩
  have hsum_pos : 0 < ∑ i ∈ hfin.toFinset, inner ℝ (gi i) (xSol - yInf) :=
    Finset.sum_pos' (fun i hi ↦ (hinner_pos i (hfin.mem_toFinset.mp hi)).le)
      ⟨i₀, hfin.mem_toFinset.mpr hi₀, hinner_pos i₀ hi₀⟩
  rw [hgi_sum, inner_zero_left] at hsum_inner; linarith

/-- True-solution containment (canonical form with zero extra `(δ, θ)` binders): under
`[Finite V]`, `0 < d`, `Aᶜ.Nonempty`, `HasConvexBoundedArgmin f`, `HasBoundedSubgradients f L`,
local minimizers `x_i^*`, and any `y[∞] : ℝ^d`, every minimizer `x*` of `regularObjective A f`
lies in `B(y[∞], inf_{ε > 0} canonicalConvRadius A f xStar yInf 0 ε)`. -/
theorem true_solution_mem_canonical_closedBall {V : Type*} [Finite V] {d : ℕ} (hd : 0 < d)
    {A : Set V} (hR : Aᶜ.Nonempty) {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hConv : HasConvexBoundedArgmin f) (hGrad : HasBoundedSubgradients f L)
    {xStar : V → EuclideanSpace ℝ (Fin d)} (hxStar : ∀ i ∈ Aᶜ, IsMinOn (f i) Set.univ (xStar i))
    (yInf : EuclideanSpace ℝ (Fin d)) {xSol : EuclideanSpace ℝ (Fin d)}
    (hxSol : IsMinOn (regularObjective A f) Set.univ xSol) :
    xSol ∈ Metric.closedBall yInf
      (sInf ((fun ε : ℝ ↦ canonicalConvRadius A f xStar yInf 0 ε) '' Set.Ioi 0)) := by
  rw [hasConvexBoundedArgmin_iff] at hConv; rw [hasBoundedSubgradients_iff] at hGrad
  simp_rw [canonicalConvRadius_def]
  exact true_solution_mem_closedBall hR (fun i _ ↦ (hConv i).1) yInf
    (fun i ε' ↦ sublevelRadius (f i) (xStar i) ε') (fun i ε' ↦ subgradAngleBound (f i) (xStar i) ε')
    (fun i hi ε hε ↦ isSublevelRadius_sublevelRadius hd (hConv i).1 (hxStar i hi) (hConv i).2.2 hε)
    (fun i hi ε hε ↦ isSubgradAngleBound_subgradAngleBound (hConv i).1 (hxStar i hi)
      (hConv i).2.2 hGrad.1 (hGrad.2 i) hε) hxSol

end TrueSolution

/-! ### Section 5.4 quadratic condition number and univariate `d = 1` region -/

section DiscussionSection54

/-- Gradient formula for the quadratic form `f(x) = (1/2) ‖A x‖^2`: `∇f(x) = A†(A x)`. -/
theorem hasGradientAt_half_norm_sq_linear {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖A y‖ ^ 2)
      ((ContinuousLinearMap.adjoint A) (A x)) x := by
  have hscale := ((TauCeti.hasFDerivAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin d)) (A x)).comp x
    A.hasFDerivAt).const_smul (1 / 2 : ℝ)
  have hfn : (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) • ‖A y - 0‖ ^ 2) =
      (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖A y‖ ^ 2) := by ext y; simp [smul_eq_mul]
  rw [hasGradientAt_iff_hasFDerivAt, ← hfn]; refine hscale.congr_fderiv ?_; ext v
  simp only [FunLike.coe_smul, ContinuousLinearMap.coe_comp, Pi.smul_apply, Function.comp_apply,
    InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left,
    innerSL_apply_apply, sub_zero, smul_eq_mul]; ring

private lemma opNorm_equiv_pos {d : ℕ} (hd : 0 < d)
    (T : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    0 < ‖(T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 ⟨0, hd⟩
  by_contra hle
  have h0 : ‖(T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ = 0 :=
    le_antisymm (le_of_not_gt hle) (norm_nonneg _)
  have hTe0 : T e₀ = T 0 := by
    simpa [h0] using (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).le_opNorm e₀
  rw [T.injective hTe0, norm_zero] at he₀_norm; norm_num at he₀_norm

/-- Quadratic condition-number sensitivity bound: for `d > 0` and an invertible linear map
`A : ℝ^d ≃L[ℝ] ℝ^d`, the gradient `g(x) = A†(A x)` of `(1/2) ‖A x‖^2` satisfies
`sup_{x ≠ 0} ∠(g(x), x) < π / 2` and `1 / cos(sup_{x ≠ 0} ∠(g(x), x)) ≤ (‖A‖ * ‖A⁻¹‖)^2`. -/
theorem quadratic_sec_sup_angle_le_condSq {d : ℕ} (hd : 0 < d)
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    let Aop : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := A
    let Ainv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := A.symm
    let gradA : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ (ContinuousLinearMap.adjoint Aop) (Aop x)
    let θSup : ℝ := sSup {θ : ℝ | ∃ x : EuclideanSpace ℝ (Fin d),
      x ≠ 0 ∧ θ = InnerProductGeometry.angle (gradA x) x}
    θSup < Real.pi / 2 ∧ 1 / Real.cos θSup ≤ (‖Aop‖ * ‖Ainv‖) ^ 2 := by
  dsimp only
  set Aop : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := A.toContinuousLinearMap
  set Ainv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := A.symm.toContinuousLinearMap
  set gradA : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ (ContinuousLinearMap.adjoint Aop) (Aop x)
  set θSup : ℝ := sSup {θ : ℝ | ∃ x : EuclideanSpace ℝ (Fin d),
    x ≠ 0 ∧ θ = InnerProductGeometry.angle (gradA x) x}
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 ⟨0, hd⟩
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at he₀_norm; norm_num at he₀_norm
  have hAop_pos : 0 < ‖Aop‖ := opNorm_equiv_pos hd A
  have hAinv_pos : 0 < ‖Ainv‖ := opNorm_equiv_pos hd A.symm
  have hκ_ge_one : 1 ≤ ‖Aop‖ * ‖Ainv‖ := by
    have h1 : ‖e₀‖ = ‖Ainv (Aop e₀)‖ := by simp [Aop, Ainv]
    have h2 : ‖Ainv (Aop e₀)‖ ≤ ‖Ainv‖ * (‖Aop‖ * ‖e₀‖) :=
      (Ainv.le_opNorm _).trans (mul_le_mul_of_nonneg_left (Aop.le_opNorm _) (norm_nonneg _))
    rw [he₀_norm] at h1; rw [he₀_norm, mul_one] at h2; linarith [mul_comm ‖Aop‖ ‖Ainv‖]
  have hκ_sq_pos : 0 < (‖Aop‖ * ‖Ainv‖) ^ 2 := by positivity
  have hcos_lb : ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 →
      ((‖Aop‖ * ‖Ainv‖) ^ 2)⁻¹ ≤ Real.cos (InnerProductGeometry.angle (gradA x) x) := by
    intro x hx; have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hAx_lb : ‖x‖ / ‖Ainv‖ ≤ ‖Aop x‖ := by
      have h1 : ‖x‖ = ‖Ainv (Aop x)‖ := by simp [Aop, Ainv]
      exact (div_le_iff₀ hAinv_pos).mpr (by linarith [Ainv.le_opNorm (Aop x)])
    have hinner_eq : inner ℝ (gradA x) x = ‖Aop x‖ ^ 2 := by
      simp only [gradA, ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    have hgrad_pos : 0 < ‖gradA x‖ := norm_pos_iff.mpr fun hg0 ↦ by
      rw [hg0, inner_zero_left] at hinner_eq
      linarith [sq_eq_zero_iff.mp hinner_eq.symm, div_pos hx_pos hAinv_pos]
    have hgrad_le : ‖gradA x‖ ≤ ‖Aop‖ ^ 2 * ‖x‖ := by
      have h1 := (ContinuousLinearMap.adjoint Aop).le_opNorm (Aop x)
      rw [ContinuousLinearMap.adjoint.norm_map Aop] at h1
      calc ‖gradA x‖ ≤ ‖Aop‖ * ‖Aop x‖ := h1
        _ ≤ ‖Aop‖ * (‖Aop‖ * ‖x‖) := mul_le_mul_of_nonneg_left (Aop.le_opNorm x) hAop_pos.le
        _ = ‖Aop‖ ^ 2 * ‖x‖ := by ring
    rw [InnerProductGeometry.cos_angle, hinner_eq]
    calc ((‖Aop‖ * ‖Ainv‖) ^ 2)⁻¹
        = (‖x‖ / ‖Ainv‖) ^ 2 / ((‖Aop‖ ^ 2 * ‖x‖) * ‖x‖) := by
          field_simp [hAop_pos.ne', hAinv_pos.ne', hx_pos.ne']
      _ ≤ ‖Aop x‖ ^ 2 / ((‖Aop‖ ^ 2 * ‖x‖) * ‖x‖) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hAx_lb 2) (by positivity)
      _ ≤ ‖Aop x‖ ^ 2 / (‖gradA x‖ * ‖x‖) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hgrad_pos hx_pos)
            (mul_le_mul_of_nonneg_right hgrad_le hx_pos.le)
  set θ₀ : ℝ := Real.arccos ((‖Aop‖ * ‖Ainv‖) ^ 2)⁻¹
  have hθ₀_lt : θ₀ < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr (inv_pos.mpr hκ_sq_pos)
  have hθSup_le : θSup ≤ θ₀ := csSup_le ⟨_, e₀, he₀_ne, rfl⟩ fun _ ⟨x, hx, h⟩ ↦ by
    have hcalc := Real.arccos_le_arccos (hcos_lb x hx)
    rw [Real.arccos_cos (InnerProductGeometry.angle_nonneg _ _)
      (InnerProductGeometry.angle_le_pi _ _)] at hcalc; exact h ▸ hcalc
  have hθSup_nn : 0 ≤ θSup := Real.sSup_nonneg fun θ hθ ↦ by
    rcases hθ with ⟨_, _, rfl⟩; exact InnerProductGeometry.angle_nonneg _ _
  refine ⟨lt_of_le_of_lt hθSup_le hθ₀_lt, ?_⟩
  have hcos_ge : ((‖Aop‖ * ‖Ainv‖) ^ 2)⁻¹ ≤ Real.cos θSup := by
    have h1 := Real.cos_le_cos_of_nonneg_of_le_pi hθSup_nn
      (by linarith [Real.pi_pos, hθ₀_lt]) hθSup_le
    rwa [Real.cos_arccos (by linarith [inv_pos.mpr hκ_sq_pos])
      (inv_le_one_of_one_le₀ (by nlinarith))] at h1
  calc 1 / Real.cos θSup ≤ 1 / ((‖Aop‖ * ‖Ainv‖) ^ 2)⁻¹ :=
        div_le_div_of_nonneg_left zero_le_one (inv_pos.mpr hκ_sq_pos) hcos_ge
    _ = (‖Aop‖ * ‖Ainv‖) ^ 2 := by rw [one_div, inv_inv]

/-- Shifted quadratic condition-number bound centered at the true minimizer
`xMin := xStar - A⁻¹ b` of `f(x) = (1/2) ‖A(x - xStar) + b‖^2`. -/
theorem shifted_quadratic_sec_sup_angle_le_condSq {d : ℕ} (hd : 0 < d)
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (xStar b : EuclideanSpace ℝ (Fin d)) :
    let Aop : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := A
    let Ainv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := A.symm
    let xMin : EuclideanSpace ℝ (Fin d) := xStar - Ainv b
    let gradShifted : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ (ContinuousLinearMap.adjoint Aop) (Aop (x - xStar) + b)
    let θSup : ℝ := sSup {θ : ℝ | ∃ x : EuclideanSpace ℝ (Fin d),
      x ≠ xMin ∧ θ = InnerProductGeometry.angle (gradShifted x) (x - xMin)}
    (∀ x, HasGradientAt (fun y ↦ (1 / 2 : ℝ) * ‖Aop (y - xStar) + b‖ ^ 2) (gradShifted x) x) ∧
      θSup < Real.pi / 2 ∧ 1 / Real.cos θSup ≤ (‖Aop‖ * ‖Ainv‖) ^ 2 := by
  dsimp only
  set Aop : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := A.toContinuousLinearMap
  set Ainv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := A.symm.toContinuousLinearMap
  set xMin : EuclideanSpace ℝ (Fin d) := xStar - Ainv b
  set gradShifted : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ (ContinuousLinearMap.adjoint Aop) (Aop (x - xStar) + b)
  have hdiff_eq : ∀ y : EuclideanSpace ℝ (Fin d), Aop (y - xStar) + b = Aop (y - xMin) := fun y ↦ by
    rw [show y - xStar = (y - xMin) - Ainv b by simp [xMin]; abel, map_sub]; simp [Aop, Ainv]
  have hgrad_eq : ∀ x, gradShifted x = (ContinuousLinearMap.adjoint Aop) (Aop (x - xMin)) :=
    fun x ↦ by dsimp only [gradShifted]; rw [hdiff_eq x]
  have hhasGrad : ∀ x, HasGradientAt (fun y ↦ (1 / 2 : ℝ) * ‖Aop (y - xStar) + b‖ ^ 2)
      (gradShifted x) x := fun x ↦ by
    rw [show (fun y ↦ (1 / 2 : ℝ) * ‖Aop (y - xStar) + b‖ ^ 2) =
      (fun y ↦ (1 / 2 : ℝ) * ‖Aop (y - xMin)‖ ^ 2) by ext y; rw [hdiff_eq y], hgrad_eq x]
    have hbase := hasGradientAt_half_norm_sq_linear Aop (x - xMin)
    have hsub : HasFDerivAt (fun y ↦ y - xMin) (ContinuousLinearMap.id ℝ _) x := by
      simpa using (hasFDerivAt_id x).sub_const xMin
    rw [hasGradientAt_iff_hasFDerivAt] at hbase ⊢; simpa [Function.comp_def] using hbase.comp x hsub
  have hset_eq : {θ : ℝ | ∃ x : EuclideanSpace ℝ (Fin d),
      x ≠ xMin ∧ θ = InnerProductGeometry.angle (gradShifted x) (x - xMin)} =
      {θ : ℝ | ∃ u : EuclideanSpace ℝ (Fin d), u ≠ 0 ∧
        θ = InnerProductGeometry.angle ((ContinuousLinearMap.adjoint Aop) (Aop u)) u} := by
    ext θ; simp only [Set.mem_ofPred_eq]; refine ⟨
      fun ⟨x, hx, h⟩ ↦ ⟨x - xMin, sub_ne_zero.mpr hx, h ▸ by rw [hgrad_eq x]⟩,
      fun ⟨u, hu, h⟩ ↦ ⟨u + xMin, fun h0 ↦ hu (by simpa using congrArg (· - xMin) h0),
        h ▸ by rw [hgrad_eq (u + xMin), add_sub_cancel_right]⟩⟩
  have hbase := quadratic_sec_sup_angle_le_condSq hd A
  rw [hset_eq]; exact ⟨hhasGrad, hbase.1, hbase.2⟩

/-- Counterexample to measuring `∠(∇f(x), x - x_*)` around `x_*` instead of `x_* - A⁻¹ b` when
`b ≠ 0`: in `d = 2` with `A = I`, `x_* = 0`, `b = e₀`, `x = -(1/2) e₀` gives `∇f(x) = (1/2) e₀`
and `x - x_* = -(1/2) e₀`, so `∠(∇f(x), x - x_*) = π > π / 2`. -/
theorem shifted_quadratic_angle_counterexample :
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
    let A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearEquiv.refl ℝ _
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖A (x - xStar) + b‖ ^ 2
    let gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ (ContinuousLinearMap.adjoint (A : _ →L[ℝ] _)) (A (x - xStar) + b)
    let x : EuclideanSpace ℝ (Fin 2) := (-1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1
    x ≠ xStar ∧ HasGradientAt f (gradF x) x ∧
      InnerProductGeometry.angle (gradF x) (x - xStar) = Real.pi ∧
      Real.pi / 2 < InnerProductGeometry.angle (gradF x) (x - xStar) := by
  dsimp only
  set xStar : EuclideanSpace ℝ (Fin 2) := 0
  set b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  set A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearEquiv.refl ℝ _
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  set x : EuclideanSpace ℝ (Fin 2) := (-1 / 2 : ℝ) • e₀
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  have hx_ne : x ≠ xStar := fun h ↦ by
    have hnorm : ‖x‖ = 1 / 2 := by
      rw [show x = (-1 / 2 : ℝ) • e₀ from rfl, norm_smul, he₀_norm, Real.norm_eq_abs]; norm_num
    rw [h, show xStar = 0 from rfl, norm_zero] at hnorm; norm_num at hnorm
  have hhasGrad := (shifted_quadratic_sec_sup_angle_le_condSq (by decide : 0 < 2) A xStar b).1 x
  have hgrad_eq : (ContinuousLinearMap.adjoint (A : _ →L[ℝ] _)) (A (x - xStar) + b) =
      (1 / 2 : ℝ) • e₀ := by
    have hA : (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := ContinuousLinearEquiv.coe_refl
    rw [hA, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
    simp only [x, xStar, b, A, ContinuousLinearEquiv.refl_apply, sub_zero]; module
  have hang : InnerProductGeometry.angle
      ((ContinuousLinearMap.adjoint (A : _ →L[ℝ] _)) (A (x - xStar) + b)) (x - xStar) =
      Real.pi := by
    rw [hgrad_eq, show x - xStar = -((1 / 2 : ℝ) • e₀) by simp [x, xStar]; module]
    exact InnerProductGeometry.angle_self_neg_of_ne_zero
      (smul_ne_zero (by norm_num) fun h ↦ by rw [h, norm_zero] at he₀_norm; norm_num at he₀_norm)
  exact ⟨hx_ne, hhasGrad, hang, by rw [hang]; linarith [Real.pi_pos]⟩

/-- In dimension `d = 1`, for any function `fi`, reference point `xiStar`, and `ε > 0`, the
canonical subgradient angle bound vanishes: `subgradAngleBound fi xiStar ε = 0`. -/
theorem subgradAngleBound_eq_zero_of_dim_one {fi : EuclideanSpace ℝ (Fin 1) → ℝ}
    {xiStar : EuclideanSpace ℝ (Fin 1)} {ε : ℝ} (hε : 0 < ε) :
    subgradAngleBound fi xiStar ε = 0 := by
  let S : Set ℝ := {θ : ℝ | ∃ x ∉ sublevelSet fi xiStar ε, ∃ g ∈ euclideanSubdiff fi x,
    θ = InnerProductGeometry.angle (-g) (xiStar - x)}
  have hsub : S ⊆ {0} := by
    rintro _ ⟨x, hx, g, hg, rfl⟩; rw [Set.mem_singleton_iff]; rw [mem_sublevelSet_iff, not_le] at hx
    have hne : x ≠ xiStar := by rintro rfl; linarith
    have hsub_ineq := (mem_euclideanSubdiff_iff.mp hg) xiStar
    have hdiff_ne : xiStar - x ≠ 0 := sub_ne_zero.mpr hne.symm
    have hpos : 0 < inner ℝ (-g) (xiStar - x) := by rw [inner_neg_left, real_inner_comm]; linarith
    have hcoord_prod : 0 < (-g).ofLp 0 * (xiStar - x).ofLp 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_one] at hpos
      simpa [RCLike.inner_apply, mul_comm] using hpos
    have hxdiff_ne0 : (xiStar - x).ofLp 0 ≠ 0 :=
      fun h0 ↦ hdiff_ne (by ext i; fin_cases i; exact h0)
    set c : ℝ := (-g).ofLp 0 / (xiStar - x).ofLp 0
    have hc_pos : 0 < c := by
      rw [show c = ((-g).ofLp 0 * (xiStar - x).ofLp 0) / ((xiStar - x).ofLp 0) ^ 2 by
        dsimp only [c]; field_simp [hxdiff_ne0]]
      exact div_pos hcoord_prod (sq_pos_of_ne_zero hxdiff_ne0)
    have hsmul : -g = c • (xiStar - x) := by
      ext i; fin_cases i
      change (-g).ofLp 0 = c * (xiStar - x).ofLp 0; dsimp only [c]; field_simp [hxdiff_ne0]
    rw [hsmul, InnerProductGeometry.angle_smul_left_of_pos _ _ hc_pos,
      InnerProductGeometry.angle_self hdiff_ne]
  rw [subgradAngleBound_def]; change sSup S = 0
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Real.sSup_empty]
  · exact le_antisymm (csSup_le hS fun θ hθ ↦ le_of_eq (Set.mem_singleton_iff.mp (hsub hθ)))
      (Real.sSup_nonneg fun θ hθ ↦ le_of_eq (Set.mem_singleton_iff.mp (hsub hθ)).symm)

private lemma exists_sublevelRadius_le_of_unique_argmin {fi : EuclideanSpace ℝ (Fin 1) → ℝ}
    {xiStar : EuclideanSpace ℝ (Fin 1)} (hf : ConvexOn ℝ Set.univ fi)
    (hmin : IsMinOn fi Set.univ xiStar)
    (huniq : {x : EuclideanSpace ℝ (Fin 1) | IsMinOn fi Set.univ x} = {xiStar})
    {η : ℝ} (hη : 0 < η) : ∃ ε > 0, sublevelRadius fi xiStar ε ≤ η := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := (isCompact_sphere xiStar η).exists_isMinOn ⟨xiStar + η • e₀, by
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, he₀_norm,
      Real.norm_of_nonneg hη.le, mul_one]⟩ (continuous_of_convexOn_univ hf).continuousOn
  have hu₀_ne : u₀ ≠ xiStar := fun h ↦ by
    rw [Metric.mem_sphere, dist_eq_norm, h, sub_self, norm_zero] at hu₀_mem; linarith
  have hgap_pos : 0 < fi u₀ - fi xiStar := by
    by_contra hle; exact hu₀_ne (Set.mem_singleton_iff.mp (huniq ▸
      isMinOn_iff.mpr fun z hz ↦ le_trans (by linarith) (isMinOn_iff.mp hmin z hz)))
  refine ⟨(fi u₀ - fi xiStar) / 2, half_pos hgap_pos, ?_⟩; rw [sublevelRadius_def]
  refine csSup_le ⟨0, xiStar, mem_sublevelSet_iff.mpr (by linarith), by simp⟩ ?_
  rintro _ ⟨x, hx_sub, rfl⟩; rw [mem_sublevelSet_iff] at hx_sub; by_contra hgt; push Not at hgt
  have hx_pos : 0 < ‖x - xiStar‖ := lt_trans hη hgt
  let t : ℝ := ‖x - xiStar‖ / η; have ht_ge : 1 ≤ t := (one_le_div hη).mpr hgt.le
  let v : EuclideanSpace ℝ (Fin 1) := (η / ‖x - xiStar‖) • (x - xiStar)
  have hv_sphere : xiStar + v ∈ Metric.sphere xiStar η := by
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (div_nonneg hη.le hx_pos.le), div_mul_cancel₀ _ hx_pos.ne']
  have htv : xiStar + t • v = x := by
    simp only [t, v, smul_smul]
    rw [show (‖x - xiStar‖ / η) * (η / ‖x - xiStar‖) = 1 by field_simp [hη.ne', hx_pos.ne'],
      one_smul, add_sub_cancel]
  have hcomb : (1 - t⁻¹) • xiStar + t⁻¹ • (xiStar + t • v) = xiStar + v := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]; module
  have hconv := @hf.2 xiStar trivial x trivial (1 - t⁻¹) t⁻¹
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ ht_ge)) (inv_nonneg.mpr (by positivity))
    (sub_add_cancel 1 t⁻¹)
  rw [htv] at hcomb; rw [hcomb] at hconv; simp only [smul_eq_mul] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv (by positivity : 0 ≤ t)
  rw [show t * ((1 - t⁻¹) * fi xiStar + t⁻¹ * fi x) = (t - 1) * fi xiStar + fi x by
    field_simp [(by positivity : t ≠ 0)]] at hmul
  have hu_ge : t * fi u₀ ≤ t * fi (xiStar + v) :=
    mul_le_mul_of_nonneg_left (isMinOn_iff.mp hu₀_min _ hv_sphere) (by positivity)
  linarith [le_trans (le_mul_of_one_le_left hgap_pos.le ht_ge) (by linarith :
    t * (fi u₀ - fi xiStar) ≤ fi x - fi xiStar)]

/-- In dimension `d = 1`, when every regular agent `i ∈ Aᶜ` has a unique minimizer `x_i^*`, the
canonical convergence radius infimum collapses to `max_{i ∈ Aᶜ} ‖x_i^* - y[∞]‖`. -/
theorem sInf_canonicalConvRadius_eq_dim_one {V : Type*} [Finite V] {A : Set V} (hR : Aᶜ.Nonempty)
    {f : V → EuclideanSpace ℝ (Fin 1) → ℝ} (hConv : HasConvexBoundedArgmin f)
    {xStar : V → EuclideanSpace ℝ (Fin 1)}
    (huniq : ∀ i ∈ Aᶜ, {x : EuclideanSpace ℝ (Fin 1) | IsMinOn (f i) Set.univ x} = {xStar i})
    (yInf : EuclideanSpace ℝ (Fin 1)) :
    sInf ((fun ε : ℝ ↦ canonicalConvRadius A f xStar yInf 0 ε) '' Set.Ioi 0) =
      sSup ((fun i : V ↦ ‖xStar i - yInf‖) '' Aᶜ) := by
  classical
  rw [hasConvexBoundedArgmin_iff] at hConv
  have hxStar : ∀ i ∈ Aᶜ, IsMinOn (f i) Set.univ (xStar i) := fun i hi ↦
    show xStar i ∈ {x | IsMinOn (f i) Set.univ x} by rw [huniq i hi]; rfl
  set Rmax : ℝ := sSup ((fun i : V ↦ ‖xStar i - yInf‖) '' Aᶜ)
  have hR_bdd : BddAbove ((fun i : V ↦ ‖xStar i - yInf‖) '' Aᶜ) :=
    (Set.Finite.image _ (Set.toFinite Aᶜ)).bddAbove
  have hrad_ge : ∀ ε > 0, Rmax ≤ canonicalConvRadius A f xStar yInf 0 ε := fun ε hε ↦ by
    rw [canonicalConvRadius_def, convRadius_def, add_zero]
    refine csSup_le (Set.Nonempty.image _ hR) ?_; rintro _ ⟨i, hi, rfl⟩
    have hθ0 := subgradAngleBound_eq_zero_of_dim_one (fi := f i) (xiStar := xStar i) hε
    have hterm_ge : ‖xStar i - yInf‖ ≤ max (tildeR (xStar i) yInf / Real.cos
        (subgradAngleBound (f i) (xStar i) ε))
        (tildeR (xStar i) yInf + sublevelRadius (f i) (xStar i) ε) := by
      rw [hθ0, Real.cos_zero, div_one, tildeR_def]; exact le_max_left _ _
    exact le_trans hterm_ge (le_csSup (Set.Finite.image _ (Set.toFinite Aᶜ)).bddAbove ⟨i, hi, rfl⟩)
  have hrad_bdd : BddBelow ((fun ε : ℝ ↦ canonicalConvRadius A f xStar yInf 0 ε) '' Set.Ioi 0) :=
    ⟨Rmax, by rintro _ ⟨ε, hε, rfl⟩; exact hrad_ge ε hε⟩
  refine le_antisymm ?_
    (le_csInf ⟨_, 1, one_pos, rfl⟩ (by rintro _ ⟨ε, hε, rfl⟩; exact hrad_ge ε hε))
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  let s : Finset V := (Set.toFinite Aᶜ).toFinset
  have hs_ne : s.Nonempty := by
    rcases hR with ⟨i₀, hi₀⟩; exact ⟨i₀, (Set.Finite.mem_toFinset _).mpr hi₀⟩
  choose εi hεi_pos hεi_le using fun i (hi : i ∈ s) ↦
    exists_sublevelRadius_le_of_unique_argmin (hConv i).1
      (hxStar i ((Set.Finite.mem_toFinset _).mp hi))
      (huniq i ((Set.Finite.mem_toFinset _).mp hi)) hη
  let εmin : ℝ := s.inf' hs_ne fun i ↦ if hi : i ∈ s then εi i hi else 1
  have hεmin_pos : 0 < εmin :=
    (Finset.lt_inf'_iff _).mpr fun i hi ↦ by simpa [hi] using hεi_pos i hi
  have hmono : ∀ i ∈ Aᶜ, ∀ {ε₁ ε₂ : ℝ}, 0 < ε₁ → ε₁ ≤ ε₂ →
      sublevelRadius (f i) (xStar i) ε₁ ≤ sublevelRadius (f i) (xStar i) ε₂ := by
    intro i hi ε₁ ε₂ _ hε12; rw [sublevelRadius_def, sublevelRadius_def]
    obtain ⟨M, hM⟩ :=
      (isBounded_sublevelSet ε₂ (hConv i).1 (hxStar i hi) (hConv i).2.2).subset_closedBall (xStar i)
    exact csSup_le_csSup
      ⟨M, fun _ ⟨x, hx, h⟩ ↦ h ▸ by simpa [Metric.mem_closedBall, dist_eq_norm] using hM hx⟩
      ⟨0, xStar i, mem_sublevelSet_iff.mpr (by linarith), by simp⟩ (Set.image_mono
        (fun x hx ↦ mem_sublevelSet_iff.mpr (by linarith [mem_sublevelSet_iff.mp hx])))
  have hle_rad : canonicalConvRadius A f xStar yInf 0 εmin ≤ Rmax + η := by
    rw [canonicalConvRadius_def, convRadius_def, add_zero]
    refine csSup_le (Set.Nonempty.image _ hR) ?_; rintro _ ⟨i, hi, rfl⟩; dsimp only
    have hθ0 := subgradAngleBound_eq_zero_of_dim_one (fi := f i) (xiStar := xStar i) hεmin_pos
    have his : i ∈ s := (Set.Finite.mem_toFinset _).mpr hi
    have hε_le : εmin ≤ εi i his := by
      simpa [his] using Finset.inf'_le (fun j ↦ if hj : j ∈ s then εi j hj else 1) his
    have hδ_le := (hmono i hi hεmin_pos hε_le).trans (hεi_le i his)
    have hRi_le : tildeR (xStar i) yInf ≤ Rmax := by
      rw [tildeR_def]; exact le_csSup hR_bdd ⟨i, hi, rfl⟩
    rw [hθ0, Real.cos_zero, div_one]; exact max_le (by linarith) (by linarith)
  exact le_trans (csInf_le hrad_bdd ⟨εmin, hεmin_pos, rfl⟩) hle_rad

private lemma norm_sub_dim_one_eq_abs (c : ℝ) (z : EuclideanSpace ℝ (Fin 1)) :
    ‖z - WithLp.toLp 2 (fun _ : Fin 1 ↦ c)‖ = |z.ofLp 0 - c| := by
  have hsq : ‖z - WithLp.toLp 2 (fun _ : Fin 1 ↦ c)‖ ^ 2 = (z.ofLp 0 - c) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]

private lemma image_ofLp_closedBall_sSup_dim_one {V : Type*} {A : Set V} (hR : Aᶜ.Nonempty)
    {xStar : V → EuclideanSpace ℝ (Fin 1)} {c r : ℝ}
    (hle : ∀ i ∈ Aᶜ, |(xStar i).ofLp 0 - c| ≤ r) (hatt : ∃ i ∈ Aᶜ, |(xStar i).ofLp 0 - c| = r) :
    (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) '' Metric.closedBall
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ c))
      (sSup ((fun i : V ↦ ‖xStar i - WithLp.toLp 2 (fun _ : Fin 1 ↦ c)‖) '' Aᶜ)) =
      Set.Icc (c - r) (c + r) := by
  have hr : sSup ((fun i : V ↦ ‖xStar i - WithLp.toLp 2 (fun _ : Fin 1 ↦ c)‖) '' Aᶜ) = r := by
    refine le_antisymm (csSup_le (Set.Nonempty.image _ hR) ?_) ?_
    · rintro _ ⟨i, hi, rfl⟩; dsimp only; rw [norm_sub_dim_one_eq_abs]; exact hle i hi
    · rcases hatt with ⟨i₀, hi₀, hi₀_eq⟩
      have hbdd : BddAbove
          ((fun i : V ↦ ‖xStar i - WithLp.toLp 2 (fun _ : Fin 1 ↦ c)‖) '' Aᶜ) :=
        ⟨r, by rintro _ ⟨i, hi, rfl⟩; dsimp only; rw [norm_sub_dim_one_eq_abs]; exact hle i hi⟩
      have hle' := le_csSup hbdd ⟨i₀, hi₀, rfl⟩
      dsimp only at hle'; rwa [norm_sub_dim_one_eq_abs, hi₀_eq] at hle'
  rw [hr]; ext t; simp only [Set.mem_image, Metric.mem_closedBall, dist_eq_norm, Set.mem_Icc]
  refine ⟨fun ⟨z, hz, hzt⟩ ↦ hzt ▸ by
      rw [norm_sub_dim_one_eq_abs, abs_le] at hz; exact ⟨by linarith, by linarith⟩,
    fun ht ↦ ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ t),
      by rw [norm_sub_dim_one_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩, rfl⟩⟩

/-- Univariate `d = 1` best-case midpoint region identity: when `y[∞] = (x̲ + x̄) / 2` and
`r = max_{i ∈ ℛ} |x_i^* - y[∞]|` for `x̲ = inf_{i ∈ ℛ} x_i^*`, `x̄ = sup_{i ∈ ℛ} x_i^*`, the closed
ball `B(y[∞], r)` equals `[x̲, x̄]`. -/
theorem dim_one_region_midpoint {V : Type*} {A : Set V} (hR : Aᶜ.Nonempty)
    {xStar : V → EuclideanSpace ℝ (Fin 1)} {xLo xHi : ℝ}
    (hLo_le : ∀ i ∈ Aᶜ, xLo ≤ (xStar i).ofLp 0) (hle_Hi : ∀ i ∈ Aᶜ, (xStar i).ofLp 0 ≤ xHi)
    (hLo_att : ∃ i ∈ Aᶜ, (xStar i).ofLp 0 = xLo) (hHi_att : ∃ i ∈ Aᶜ, (xStar i).ofLp 0 = xHi) :
    let yInf : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (xLo + xHi) / 2)
    let r : ℝ := sSup ((fun i : V ↦ ‖xStar i - yInf‖) '' Aᶜ)
    (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) '' Metric.closedBall yInf r =
      Set.Icc xLo xHi := by
  dsimp only; rcases hLo_att with ⟨iLo, hiLo, hxLo⟩; rcases hHi_att with ⟨iHi, hiHi, hxHi⟩
  have hLoHi : xLo ≤ xHi := hxLo ▸ hle_Hi iLo hiLo
  rw [image_ofLp_closedBall_sSup_dim_one (r := (xHi - xLo) / 2) hR
    (fun i hi ↦ abs_le.mpr ⟨by linarith [hLo_le i hi], by linarith [hle_Hi i hi]⟩)
    ⟨iHi, hiHi, by rw [hxHi, abs_of_nonneg (by linarith)]; ring⟩]; congr 1 <;> ring

/-- Univariate `d = 1` worst-case endpoint region identities: when `y[∞] = x̲` or `y[∞] = x̄`
with `r = max_{i ∈ ℛ} |x_i^* - y[∞]|`, the closed ball `B(y[∞], r)` equals `[2x̲ - x̄, x̄]` or
`[x̲, 2x̄ - x̲]`, respectively. -/
theorem dim_one_region_endpoints {V : Type*} {A : Set V} (hR : Aᶜ.Nonempty)
    {xStar : V → EuclideanSpace ℝ (Fin 1)} {xLo xHi : ℝ}
    (hLo_le : ∀ i ∈ Aᶜ, xLo ≤ (xStar i).ofLp 0) (hle_Hi : ∀ i ∈ Aᶜ, (xStar i).ofLp 0 ≤ xHi)
    (hLo_att : ∃ i ∈ Aᶜ, (xStar i).ofLp 0 = xLo) (hHi_att : ∃ i ∈ Aᶜ, (xStar i).ofLp 0 = xHi) :
    let yLo : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ xLo)
    let yHi : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ xHi)
    (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) ''
        Metric.closedBall yLo (sSup ((fun i : V ↦ ‖xStar i - yLo‖) '' Aᶜ)) =
      Set.Icc (2 * xLo - xHi) xHi ∧
    (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) ''
        Metric.closedBall yHi (sSup ((fun i : V ↦ ‖xStar i - yHi‖) '' Aᶜ)) =
      Set.Icc xLo (2 * xHi - xLo) := by
  dsimp only; rcases hLo_att with ⟨iLo, hiLo, hxLo⟩; rcases hHi_att with ⟨iHi, hiHi, hxHi⟩
  have hLoHi : xLo ≤ xHi := hxLo ▸ hle_Hi iLo hiLo
  refine ⟨?_, ?_⟩
  · rw [image_ofLp_closedBall_sSup_dim_one (r := xHi - xLo) hR
      (fun i hi ↦ abs_le.mpr ⟨by linarith [hLo_le i hi], by linarith [hle_Hi i hi]⟩)
      ⟨iHi, hiHi, by rw [hxHi, abs_of_nonneg (by linarith)]⟩]; congr 1 <;> ring
  · rw [image_ofLp_closedBall_sSup_dim_one (r := xHi - xLo) hR
      (fun i hi ↦ abs_le.mpr ⟨by linarith [hLo_le i hi], by linarith [hle_Hi i hi]⟩)
      ⟨iLo, hiLo, by rw [hxLo, abs_of_nonpos (by linarith), neg_sub]⟩]; congr 1 <;> ring

end DiscussionSection54

end Papers.arxiv_2403_06502
