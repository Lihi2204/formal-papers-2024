module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Václav Kryštof, "Functions on a convex set which are both ω-semiconvex and ω-semiconcave II",
arXiv:2403.14901 (v1), https://arxiv.org/abs/2403.14901v1. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2403_14901.Defs
public import Papers.arxiv_2403_14901.ModulusCondition
public import Papers.arxiv_2403_14901.PlanarCase

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_14901.Recession

/-!
# Main Theorems on Simultaneous `ω`-Semiconvexity and `ω`-Semiconcavity

Main counterexample theorems in `ℝ^n` (`n ≥ 2`) for open unbounded convex sets containing no
translated cone with nonempty interior, together with concrete intended-domain witnesses and the
Section 5 full-ray erratum example:

1. **Main modulus theorem (`\label{th_main}`)**: for every concave modulus `ω` satisfying condition
   `(*)`, every unbounded open convex set `G ⊆ ℝ^n` (`n ≥ 2`) containing no translated cone admits
   a function that is both `ω`-semiconvex and `ω`-semiconcave on `G` yet outside `C^{1,ω}(G)`
   (`Papers.arxiv_2403_14901.exists_semiconvex_semiconcave_not_memC1Modulus`).
2. **Power modulus theorem (`\label{th_1}`)**: specialization to `ω(t) = t ^ α` for `α ∈ (0, 1)`
   (`Papers.arxiv_2403_14901.exists_semiconvex_semiconcave_not_memC1Alpha`).
3. **Line-derivative and quantitative converse Taylor reformulations (`\label{co_1}`)**:
   `Papers.arxiv_2403_14901.exists_lineDeriv_taylor_not_memC1Modulus` and
   `Papers.arxiv_2403_14901.exists_lineDeriv_taylor_not_memC1Alpha`.
4. **Concrete domain witnesses and shift counterexample**: the parabolic half-domain
   `Papers.arxiv_2403_14901.parabolicHalfDomain` (Case (a) witness and full-ray shift counterexample
   `no_full_ray_shift_of_parabolic_half_domain`) and the 3D slab `slabDomain3D`
   (Case (b) witness in `ℝ³`).

## Main declarations

* `Papers.arxiv_2403_14901.exists_semiconvex_semiconcave_not_memC1Modulus`
* `Papers.arxiv_2403_14901.exists_semiconvex_semiconcave_not_memC1Alpha`
* `Papers.arxiv_2403_14901.exists_lineDeriv_taylor_not_memC1Modulus`
* `Papers.arxiv_2403_14901.exists_lineDeriv_taylor_not_memC1Alpha`
* `Papers.arxiv_2403_14901.parabolicHalfDomain`, `Papers.arxiv_2403_14901.parabolicHalfDomain_def`,
  `mem_parabolicHalfDomain_iff`, `parabolicHalfDomain_satisfies_main_hypotheses`,
  `Papers.arxiv_2403_14901.no_full_ray_shift_of_parabolic_half_domain`
* `slabDomain3D`, `slabDomain3D_def`, `mem_slabDomain3D_iff`,
  `slabDomain3D_satisfies_main_hypotheses`, `mem_recessionCone_slabDomain3D_iff`,
  `Papers.arxiv_2403_14901.slabDomain3D_neg_mem_recessionCone_of_linear`

## Source correspondence

Read against `main.tex` (`arXiv:2403.14901v1`):
* Section 5, `\label{th_main}` (lines 886–912):
  `Papers.arxiv_2403_14901.exists_semiconvex_semiconcave_not_memC1Modulus`.
* Section 1, `\label{th_1}` (lines 73–75) and Section 5, `\label{eq_condition}` (lines 764–772):
  `Papers.arxiv_2403_14901.exists_semiconvex_semiconcave_not_memC1Alpha`.
* Section 1, `\label{co_1}` (lines 84–91): `exists_lineDeriv_taylor_not_memC1Alpha`.
* Section 1, general reformulation of `\label{th_main}` (line 93):
  `Papers.arxiv_2403_14901.exists_lineDeriv_taylor_not_memC1Modulus`.
* Section 5, Case (a) (`\label{eq_set}`, lines 897–900) and Case (b) (lines 903–911):
  `parabolicHalfDomain`, `parabolicHalfDomain_satisfies_main_hypotheses`,
  `no_full_ray_shift_of_parabolic_half_domain`, `slabDomain3D`,
  `Papers.arxiv_2403_14901.slabDomain3D_satisfies_main_hypotheses`,
  `Papers.arxiv_2403_14901.mem_recessionCone_slabDomain3D_iff`,
  `Papers.arxiv_2403_14901.slabDomain3D_neg_mem_recessionCone_of_linear`.
-/

public section

open Filter Set
open scoped Pointwise Topology

namespace Papers.arxiv_2403_14901

/-! ### Main Counterexample Theorems -/

section MainTheorems

/-- For every unbounded open convex set `G ⊆ ℝ^n` (`n ≥ 2`) containing no translated cone with
nonempty interior and every concave modulus `ω` satisfying condition `(*)`, there exists a
function `f : ℝ^n → ℝ` that is both `ω`-semiconvex and `ω`-semiconcave on `G` and does not belong
to `C^{1,ω}(G)`. -/
theorem exists_semiconvex_semiconcave_not_memC1Modulus {n : ℕ} (hn : 2 ≤ n)
    {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG_open : IsOpen G) (hG_conv : Convex ℝ G)
    (hG_unb : ¬ Bornology.IsBounded G) (hG_nocone : ¬ ContainsTranslatedCone G)
    {ω : ℝ → ℝ} (hω : IsModulus ω) (hω_conc : ConcaveOn ℝ (Set.Ici 0) ω)
    (hω_star : HasConditionStar ω) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      IsOmegaSemiconvexOn G ω f ∧ IsOmegaSemiconcaveOn G ω f ∧ ¬ MemC1Modulus G ω f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hG_ne : G.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hG_unb (h ▸ Bornology.isBounded_empty)
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin (k + 2))) :=
    Submodule.span ℝ (Set.recessionCone ℝ G : Set (EuclideanSpace ℝ (Fin (k + 2))))
  have hrank_ge : 1 ≤ Module.finrank ℝ S :=
    one_le_finrank_span_recessionCone hG_open hG_conv hG_unb
  have hrank_le : Module.finrank ℝ S ≤ k + 2 :=
    (Submodule.finrank_le S).trans_eq finrank_euclideanSpace_fin
  have hrank_ne : Module.finrank ℝ S ≠ k + 2 := by
    intro hrank
    obtain ⟨C, b, hC_cone, hC_int, hbC⟩ :=
      (finrank_span_recessionCone_eq_iff hG_open hG_conv hG_ne).mp hrank
    exact hG_nocone ((containsTranslatedCone_iff G).mpr
      ⟨C, b, (isPosCone_iff C).mpr hC_cone, hC_int, hbC⟩)
  have hrank_lt : Module.finrank ℝ S < k + 2 := lt_of_le_of_ne hrank_le hrank_ne
  obtain ⟨L, hL_surj, he0_mem, hrec_eq, hrec_sub⟩ :=
    exists_linear_surj_recessionCone_eq hG_open hG_conv hrank_ge hrank_lt
  have hH_open : IsOpen (L '' G) := L.toContinuousLinearMap.isOpenMap hL_surj G hG_open
  have hH_conv : Convex ℝ (L '' G) := hG_conv.linear_image L
  have hH_ne : (L '' G).Nonempty := hG_ne.image L
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hLG : InCalG 2 ω (L '' G) := by
    by_cases hneg : -e₀ ∈ Set.recessionCone ℝ (L '' G)
    · have hrec_span : (Set.recessionCone ℝ (L '' G) : Set (EuclideanSpace ℝ (Fin 2))) =
          (Submodule.span ℝ ({e₀} : Set (EuclideanSpace ℝ (Fin 2))) :
            Set (EuclideanSpace ℝ (Fin 2))) := by
        refine Subset.antisymm hrec_sub fun v hv ↦ ?_
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
        rw [SetLike.mem_coe]
        rcases le_or_gt 0 c with hc | hc
        · exact PointedCone.smul_mem _ hc he0_mem
        · have heq : c • e₀ = (-c) • (-e₀) := by module
          rw [heq]
          exact PointedCone.smul_mem _ (neg_pos.mpr hc).le hneg
      obtain ⟨Q, b, hQb⟩ :=
        exists_linearEquiv_strip_of_planar_line_recession hH_open hH_conv hH_ne hrec_span
      have hstrip : InCalG 2 ω ((fun p ↦ Q p + b) '' (L '' G)) := by
        rw [hQb]
        exact strip_inCalG hω (liminf_div_pos_of_hasConditionStar hω hω_conc hω_star)
          (tendsto_div_atTop_zero_of_hasConditionStar hω hω_conc hω_star)
      have heq_img : (fun p ↦ Q p + b) '' (L '' G) =
          (fun p ↦ p + b) '' (Q.toLinearMap '' (L '' G)) := by
        ext y
        constructor
        · rintro ⟨p, hp, rfl⟩
          exact ⟨Q p, ⟨p, hp, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          exact ⟨p, hp, rfl⟩
      have hQLG : InCalG 2 ω (Q.toLinearMap '' (L '' G)) :=
        InCalG.of_add_image (heq_img ▸ hstrip)
      have hrec_Q : (Set.recessionCone ℝ (Q.toLinearMap '' (L '' G)) :
            Set (EuclideanSpace ℝ (Fin 2))) =
          Q.toLinearMap '' (Set.recessionCone ℝ (L '' G) : Set (EuclideanSpace ℝ (Fin 2))) :=
        recessionCone_linear_image_eq hH_open hH_conv hH_ne Q.toLinearMap Q.surjective
          fun v _ hQv ↦ by
            have hv0 : v = 0 := Q.injective (by simpa using hQv)
            rw [hv0, neg_zero]
            exact (Set.recessionCone ℝ (L '' G)).zero_mem
      exact inCalG_of_linear_surj hω hω_conc hH_open hH_conv Q.toLinearMap Q.surjective
        hQLG hrec_Q.le
    · obtain ⟨b, x₁, η, hx₁_pos, hη_pos, hη_conc, hη_tendsto, hray, hsub⟩ :=
        exists_concave_envelope_of_planar_ray_recession hH_open hH_conv hH_ne
          he0_mem hneg hrec_sub
      let H' : Set (EuclideanSpace ℝ (Fin 2)) := (fun p ↦ p + b) '' (L '' G)
      have hH'_eq_vadd : H' = b +ᵥ (L '' G) := by
        ext q
        simp only [H', Set.mem_image, Set.mem_vadd_set, vadd_eq_add, add_comm]
      have hH'_open : IsOpen H' := hH'_eq_vadd ▸ hH_open.vadd b
      have hH'_conv : Convex ℝ H' := hH'_eq_vadd ▸ hH_conv.vadd b
      have hη_mono : MonotoneOn η (Set.Ioi 0) :=
        concaveOn_Ioi_monotoneOn hη_conc (fun t ht ↦ (hη_pos t ht).le)
      have hω_pos : ∀ x > 0, 0 < ω x :=
        fun x hx ↦ pos_of_hasConditionStar hω hω_conc hω_star hx
      have hliminf : Filter.liminf (fun x : ℝ ↦ ((ω x / omegaEta η ω x : ℝ) : EReal))
          Filter.atTop = 0 :=
        liminf_div_omegaEta_eq_zero_of_hasConditionStar hω hω_conc hω_star hη_pos hη_mono
          hη_tendsto
      have hH'_inCalG : InCalG 2 ω H' :=
        inCalG_of_ray_subset_planarEtaDomain hH'_open hH'_conv hx₁_pos hη_pos hη_conc
          hω hω_conc hω_pos hliminf hray fun p hp ↦ (mem_planarEtaDomain_iff).mpr (hsub p hp)
      exact InCalG.of_add_image hH'_inCalG
  exact (inCalG_of_linear_surj hω hω_conc hG_open hG_conv L hL_surj hLG hrec_eq.le).not_memC1Modulus

/-- For every unbounded open convex set `G ⊆ ℝ^n` (`n ≥ 2`) containing no translated cone with
nonempty interior and every `α ∈ (0, 1)`, there exists a function `f : ℝ^n → ℝ` that is both
`ω`-semiconvex and `ω`-semiconcave on `G` with `ω(t) = t ^ α` and does not belong to
`C^{1,α}(G)`. -/
theorem exists_semiconvex_semiconcave_not_memC1Alpha {n : ℕ} (hn : 2 ≤ n)
    {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG_open : IsOpen G) (hG_conv : Convex ℝ G)
    (hG_unb : ¬ Bornology.IsBounded G) (hG_nocone : ¬ ContainsTranslatedCone G)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      IsOmegaSemiconvexOn G (fun t : ℝ ↦ t ^ α) f ∧
      IsOmegaSemiconcaveOn G (fun t : ℝ ↦ t ^ α) f ∧
      ¬ MemC1Alpha G α f := by
  obtain ⟨f, hcvx, hcav, hnot⟩ :=
    exists_semiconvex_semiconcave_not_memC1Modulus hn hG_open hG_conv hG_unb hG_nocone
      (IsModulus.rpow hα.1) (IsModulus.concaveOn_rpow ⟨hα.1, hα.2.le⟩) (hasConditionStar_rpow hα)
  exact ⟨f, hcvx, hcav, (memC1Alpha_iff G α f).not.mpr hnot⟩

/-- For every unbounded open convex set `G ⊆ ℝ^n` (`n ≥ 2`) containing no translated cone with
nonempty interior and every concave modulus `ω` satisfying condition `(*)`, there exists a Fréchet
differentiable function `f : ℝ^n → ℝ` whose directional derivatives along all unit-speed lines are
uniformly continuous with modulus `ω`, satisfying `|f(x + h) - f(x) - f'(x)[h]| ≤ ‖h‖ * ω ‖h‖`
for all `x, x + h ∈ G`, yet `f ∉ C^{1,ω}(G)`. -/
theorem exists_lineDeriv_taylor_not_memC1Modulus {n : ℕ} (hn : 2 ≤ n)
    {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG_open : IsOpen G) (hG_conv : Convex ℝ G)
    (hG_unb : ¬ Bornology.IsBounded G) (hG_nocone : ¬ ContainsTranslatedCone G)
    {ω : ℝ → ℝ} (hω : IsModulus ω) (hω_conc : ConcaveOn ℝ (Set.Ici 0) ω)
    (hω_star : HasConditionStar ω) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ x ∈ G, DifferentiableAt ℝ f x) ∧
      (∀ a ∈ G, ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
        (∀ t : ℝ, a + t • v ∈ G → DifferentiableAt ℝ (fun s ↦ f (a + s • v)) t) ∧
          UniformContinuousWithModulusOn (deriv fun s ↦ f (a + s • v))
            {t : ℝ | a + t • v ∈ G} ω) ∧
      (∀ x ∈ G, ∀ h : EuclideanSpace ℝ (Fin n), x + h ∈ G →
        |f (x + h) - f x - fderiv ℝ f x h| ≤ ‖h‖ * ω ‖h‖) ∧
      ¬ MemC1Modulus G ω f := by
  obtain ⟨f₀, hcvx₀, hcav₀, hnot₀⟩ :=
    exists_semiconvex_semiconcave_not_memC1Modulus hn hG_open hG_conv hG_unb hG_nocone
      hω hω_conc hω_star
  obtain ⟨hdiff₀, htaylor₀⟩ :=
    hasFDerivAt_and_taylor_of_isOmegaSemiconvex_semiconcave hG_open hω hcvx₀ hcav₀
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (1 / 2 : ℝ) * f₀ x
  have hf_diff : ∀ x ∈ G, DifferentiableAt ℝ f x :=
    fun x hx ↦ (hdiff₀ x hx).const_mul (1 / 2)
  have hf_fderiv : ∀ x ∈ G, fderiv ℝ f x = (1 / 2 : ℝ) • fderiv ℝ f₀ x := fun x hx ↦
    ((hdiff₀ x hx).hasFDerivAt.const_mul (1 / 2)).fderiv
  have hlines₀ : ∀ a ∈ G, ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
      (∀ t : ℝ, a + t • v ∈ G → DifferentiableAt ℝ (fun s ↦ f₀ (a + s • v)) t) ∧
        UniformContinuousWithModulusOn (deriv fun s ↦ f₀ (a + s • v))
          {t : ℝ | a + t • v ∈ G} (fun t ↦ (2 * 1) * ω t) :=
    fun a _ v hv ↦ lineDeriv_uniformContinuousWithModulusOn_of_taylor hω zero_le_one hdiff₀
      (fun x hx h hh ↦ by simpa only [one_mul] using htaylor₀ x hx h hh) hv
  refine ⟨f, hf_diff, fun a ha v hv ↦ ?_, fun x hx h hh ↦ ?_, fun hmem ↦ ?_⟩
  · obtain ⟨hd_line₀, huc_line₀⟩ := hlines₀ a ha v hv
    refine ⟨fun t ht ↦ (hd_line₀ t ht).const_mul (1 / 2),
      (uniformContinuousWithModulusOn_iff _ _ _).mpr fun s hs t ht ↦ ?_⟩
    have hs_deriv : deriv (fun r ↦ f (a + r • v)) s =
        (1 / 2 : ℝ) * deriv (fun r ↦ f₀ (a + r • v)) s :=
      ((hd_line₀ s hs).hasDerivAt.const_mul (1 / 2)).deriv
    have ht_deriv : deriv (fun r ↦ f (a + r • v)) t =
        (1 / 2 : ℝ) * deriv (fun r ↦ f₀ (a + r • v)) t :=
      ((hd_line₀ t ht).hasDerivAt.const_mul (1 / 2)).deriv
    have hstep := (uniformContinuousWithModulusOn_iff _ _ _).mp huc_line₀ s hs t ht
    rw [Real.dist_eq, hs_deriv, ht_deriv, ← mul_sub, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [Real.dist_eq] at hstep
    linarith
  · have heq : f (x + h) - f x - fderiv ℝ f x h =
        (1 / 2 : ℝ) * (f₀ (x + h) - f₀ x - fderiv ℝ f₀ x h) := by
      rw [hf_fderiv x hx, smul_apply, smul_eq_mul]
      dsimp only [f]
      ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hnn : 0 ≤ ‖h‖ * ω ‖h‖ := mul_nonneg (norm_nonneg h) (hω.nonneg (norm_nonneg h))
    linarith [htaylor₀ x hx h hh]
  · obtain ⟨_, C, hC, huc⟩ := (memC1Modulus_iff G ω f).mp hmem
    refine hnot₀ ((memC1Modulus_iff G ω f₀).mpr ⟨hdiff₀, 2 * C, by linarith, ?_⟩)
    rw [uniformContinuousWithModulusOn_iff]
    intro x hx y hy
    have hstep := (uniformContinuousWithModulusOn_iff _ _ _).mp huc x hx y hy
    have hdiff_eq : fderiv ℝ f₀ x - fderiv ℝ f₀ y = (2 : ℝ) • (fderiv ℝ f x - fderiv ℝ f y) := by
      rw [hf_fderiv x hx, hf_fderiv y hy, ← smul_sub, smul_smul]
      norm_num
    rw [dist_eq_norm, hdiff_eq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [dist_eq_norm] at hstep
    linarith

/-- For every unbounded open convex set `G ⊆ ℝ^n` (`n ≥ 2`) containing no translated cone with
nonempty interior and every `α ∈ (0, 1)`, there exists a Fréchet differentiable function
`f : ℝ^n → ℝ` whose directional derivatives along all unit-speed lines are uniformly continuous
with modulus `t ↦ t ^ α`, satisfying `|f(x + h) - f(x) - f'(x)[h]| ≤ ‖h‖ ^ (1 + α)` for all
`x, x + h ∈ G`, yet `f ∉ C^{1,α}(G)`. -/
theorem exists_lineDeriv_taylor_not_memC1Alpha {n : ℕ} (hn : 2 ≤ n)
    {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG_open : IsOpen G) (hG_conv : Convex ℝ G)
    (hG_unb : ¬ Bornology.IsBounded G) (hG_nocone : ¬ ContainsTranslatedCone G)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ x ∈ G, DifferentiableAt ℝ f x) ∧
      (∀ a ∈ G, ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
        (∀ t : ℝ, a + t • v ∈ G → DifferentiableAt ℝ (fun s ↦ f (a + s • v)) t) ∧
          UniformContinuousWithModulusOn (deriv fun s ↦ f (a + s • v))
            {t : ℝ | a + t • v ∈ G} (fun t : ℝ ↦ t ^ α)) ∧
      (∀ x ∈ G, ∀ h : EuclideanSpace ℝ (Fin n), x + h ∈ G →
        |f (x + h) - f x - fderiv ℝ f x h| ≤ ‖h‖ ^ (1 + α)) ∧
      ¬ MemC1Alpha G α f := by
  obtain ⟨f, hf_diff, hf_lines, hf_taylor, hf_not⟩ :=
    exists_lineDeriv_taylor_not_memC1Modulus hn hG_open hG_conv hG_unb hG_nocone
      (IsModulus.rpow hα.1) (IsModulus.concaveOn_rpow ⟨hα.1, hα.2.le⟩) (hasConditionStar_rpow hα)
  refine ⟨f, hf_diff, hf_lines, fun x hx h hh ↦ ?_, (memC1Alpha_iff G α f).not.mpr hf_not⟩
  have hpow : ‖h‖ * ‖h‖ ^ α = ‖h‖ ^ (1 + α) := by
    rw [Real.rpow_one_add' (norm_nonneg h) (by linarith [hα.1])]
  exact hpow ▸ hf_taylor x hx h hh

end MainTheorems

/-! ### Concrete Intended-Domain Witnesses and Erratum Counterexample -/

section ConcreteDomains

/-- The planar parabolic half-domain `{(x, y) ∈ ℝ² | 0 < y ∧ y² < x}`. -/
def parabolicHalfDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p : EuclideanSpace ℝ (Fin 2) | 0 < p 1 ∧ (p 1) ^ 2 < p 0}

/-- Definitional unfolding of `parabolicHalfDomain`. -/
theorem parabolicHalfDomain_def :
    parabolicHalfDomain = {p : EuclideanSpace ℝ (Fin 2) | 0 < p 1 ∧ (p 1) ^ 2 < p 0} := by
  rfl

@[simp, grind =]
theorem mem_parabolicHalfDomain_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ parabolicHalfDomain ↔ 0 < p 1 ∧ (p 1) ^ 2 < p 0 :=
  Iff.rfl

private lemma mem_recessionCone_parabolicHalfDomain_iff {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ Set.recessionCone ℝ parabolicHalfDomain ↔ 0 ≤ v 0 ∧ v 1 = 0 := by
  constructor
  · intro hv
    let p : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, 1]
    have hp : p ∈ parabolicHalfDomain := by
      rw [mem_parabolicHalfDomain_iff]
      change (0 : ℝ) < 1 ∧ (1 : ℝ) ^ 2 < 2
      norm_num
    have hray : ∀ t : ℝ, 0 ≤ t → 0 < 1 + t * v 1 ∧ (1 + t * v 1) ^ 2 < 2 + t * v 0 := by
      intro t ht
      have hmem := (mem_parabolicHalfDomain_iff).mp (Set.mem_recessionCone.mp hv p hp t ht)
      have hp0 : p 0 = 2 := rfl
      have hp1 : p 1 = 1 := rfl
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp0, hp1] using hmem
    have hv1_nonneg : 0 ≤ v 1 := by
      by_contra hv1
      push Not at hv1
      have hmem := (hray (1 / (-v 1)) (div_nonneg zero_le_one (neg_pos.mpr hv1).le)).1
      have hval : 1 + 1 / (-v 1) * v 1 = 0 := by
        rw [one_div, inv_neg, neg_mul, inv_mul_cancel₀ hv1.ne, add_neg_cancel]
      linarith [hmem, hval]
    have hv1_zero : v 1 = 0 := by
      by_contra hv1
      have hv1_pos : 0 < v 1 := lt_of_le_of_ne hv1_nonneg (Ne.symm hv1)
      let t : ℝ := 1 + (|v 0| + 2) / (v 1) ^ 2
      have ht_ge1 : 1 ≤ t := le_add_of_nonneg_right (div_nonneg (by positivity) (sq_nonneg _))
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
      have hmem := (hray t ht_pos.le).2
      have hv1_sq_pos : 0 < (v 1) ^ 2 := sq_pos_of_pos hv1_pos
      have ht_mul : t * (v 1) ^ 2 = (v 1) ^ 2 + (|v 0| + 2) := by
        dsimp only [t]
        field_simp [hv1_sq_pos.ne']
      have ht_sq : (1 + t * v 1) ^ 2 = 1 + 2 * t * v 1 + t * (t * (v 1) ^ 2) := by ring
      rw [ht_mul] at ht_sq
      have hge1 : 0 ≤ t * (v 1) ^ 2 := mul_nonneg ht_pos.le hv1_sq_pos.le
      have hge2 : t * v 0 ≤ t * |v 0| := mul_le_mul_of_nonneg_left (le_abs_self (v 0)) ht_pos.le
      have hge3 : 0 ≤ 2 * t * v 1 := by positivity
      nlinarith
    have hv0_nonneg : 0 ≤ v 0 := by
      by_contra hv0
      push Not at hv0
      have hmem := (hray (2 / (-v 0)) (div_nonneg (by norm_num) (neg_pos.mpr hv0).le)).2
      have hval : 2 + 2 / (-v 0) * v 0 = 0 := by
        rw [div_neg, neg_mul, div_mul_cancel₀ _ hv0.ne, add_neg_cancel]
      rw [hv1_zero, mul_zero, add_zero, one_pow] at hmem
      linarith [hmem, hval]
    exact ⟨hv0_nonneg, hv1_zero⟩
  · rintro ⟨hv0, hv1⟩
    rw [Set.mem_recessionCone]
    intro p hp t ht
    rw [mem_parabolicHalfDomain_iff] at hp ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv1, mul_zero, add_zero]
    exact ⟨hp.1, lt_of_lt_of_le hp.2 (le_add_of_nonneg_right (mul_nonneg ht hv0))⟩

private lemma isOpen_parabolicHalfDomain : IsOpen parabolicHalfDomain := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have heq : parabolicHalfDomain =
      (p₁ ⁻¹' Set.Ioi (0 : ℝ)) ∩ ((fun p ↦ p₀ p - (p₁ p) ^ 2) ⁻¹' Set.Ioi (0 : ℝ)) := by
    ext p
    simp [mem_parabolicHalfDomain_iff, p₀, p₁, sub_pos]
  rw [heq]
  exact (isOpen_Ioi.preimage p₁.continuous).inter
    (isOpen_Ioi.preimage (p₀.continuous.sub (p₁.continuous.pow 2)))

private lemma convex_parabolicHalfDomain : Convex ℝ parabolicHalfDomain := by
  intro p hp q hq a b ha hb hab
  rw [mem_parabolicHalfDomain_iff] at hp hq ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hq
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simpa using hp
  have hsq : (a * p 1 + b * q 1) ^ 2 ≤ a * (p 1) ^ 2 + b * (q 1) ^ 2 := by
    have hid1 : a * (p 1) ^ 2 + b * (q 1) ^ 2 - (a * p 1 + b * q 1) ^ 2 =
        (a + b) * (a * (p 1) ^ 2 + b * (q 1) ^ 2) - (a * p 1 + b * q 1) ^ 2 := by
      rw [hab, one_mul]
    have hid2 : (a + b) * (a * (p 1) ^ 2 + b * (q 1) ^ 2) - (a * p 1 + b * q 1) ^ 2 =
        a * b * (p 1 - q 1) ^ 2 := by ring
    have hnn : 0 ≤ a * b * (p 1 - q 1) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith
  exact ⟨add_pos (mul_pos ha_pos hp.1) (mul_pos hb_pos hq.1),
    lt_of_le_of_lt hsq (add_lt_add (mul_lt_mul_of_pos_left hp.2 ha_pos)
      (mul_lt_mul_of_pos_left hq.2 hb_pos))⟩

private lemma recessionCone_parabolicHalfDomain_subset_span :
    (Set.recessionCone ℝ parabolicHalfDomain : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (Submodule.span ℝ ({EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} :
        Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro v hv
  obtain ⟨_, hv1⟩ := mem_recessionCone_parabolicHalfDomain_iff.mp (SetLike.mem_coe.mp hv)
  have hveq : v = v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    ext i
    fin_cases i
    · simp
    · simpa using hv1
  rw [hveq]
  exact Submodule.smul_mem _ (v 0) (Submodule.mem_span_singleton_self _)

/-- The parabolic half-domain `parabolicHalfDomain` satisfies all domain hypotheses of the main
theorem in `ℝ²` and falls under Case (a) (`e₀ ∈ rec(G)` and `-e₀ ∉ rec(G)`). -/
theorem parabolicHalfDomain_satisfies_main_hypotheses :
    IsOpen parabolicHalfDomain ∧
    Convex ℝ parabolicHalfDomain ∧
    ¬ Bornology.IsBounded parabolicHalfDomain ∧
    ¬ ContainsTranslatedCone parabolicHalfDomain ∧
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ Set.recessionCone ℝ parabolicHalfDomain ∧
    -(EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∉ Set.recessionCone ℝ parabolicHalfDomain := by
  refine ⟨isOpen_parabolicHalfDomain, convex_parabolicHalfDomain, ?_, ?_, ?_, ?_⟩
  · intro hbdd
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
    let p : EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![max R 0 + 2, 1]
    have hp_mem : p ∈ parabolicHalfDomain := by
      rw [mem_parabolicHalfDomain_iff]
      have hp0 : p 0 = max R 0 + 2 := rfl
      have hp1 : p 1 = 1 := rfl
      rw [hp0, hp1]
      exact ⟨zero_lt_one, by linarith [le_max_right R 0]⟩
    have hnorm : ‖p‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hp_mem
    have hcoord : |p 0| ≤ ‖p‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p (0 : Fin 2)
    have hp0 : p 0 = max R 0 + 2 := rfl
    rw [hp0, abs_of_nonneg (by positivity)] at hcoord
    linarith [le_max_left R 0]
  · intro hcone
    obtain ⟨C, b, hC_cone, hC_int, hbC⟩ := (containsTranslatedCone_iff parabolicHalfDomain).mp hcone
    have hne : parabolicHalfDomain.Nonempty := by
      refine ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, 1], ?_⟩
      rw [mem_parabolicHalfDomain_iff]
      change (0 : ℝ) < 1 ∧ (1 : ℝ) ^ 2 < 2
      norm_num
    have hrank2 := (finrank_span_recessionCone_eq_iff isOpen_parabolicHalfDomain
      convex_parabolicHalfDomain hne).mpr
      ⟨C, b, (isPosCone_iff C).mp hC_cone, hC_int, hbC⟩
    have hle_span :
        Submodule.span ℝ (Set.recessionCone ℝ parabolicHalfDomain :
          Set (EuclideanSpace ℝ (Fin 2))) ≤
          Submodule.span ℝ ({EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} :
            Set (EuclideanSpace ℝ (Fin 2))) :=
      Submodule.span_le.mpr recessionCone_parabolicHalfDomain_subset_span
    have he0_ne : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 := by
      intro h0
      have h := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) h0
      simp at h
    have hrank_le :
        Module.finrank ℝ (Submodule.span ℝ (Set.recessionCone ℝ parabolicHalfDomain :
          Set (EuclideanSpace ℝ (Fin 2)))) ≤ 1 :=
      (Submodule.finrank_mono hle_span).trans_eq (finrank_span_singleton he0_ne)
    omega
  · rw [mem_recessionCone_parabolicHalfDomain_iff]
    simp
  · rw [mem_recessionCone_parabolicHalfDomain_iff]
    simp

/-- For `G = parabolicHalfDomain` and `L = id`, all recession-cone conditions of Case (a) hold,
yet no translation `b` and envelope `η` satisfy `(0, ∞) × {0} ⊆ G + b ⊆ planarEtaDomain η`. -/
theorem no_full_ray_shift_of_parabolic_half_domain :
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
      Set.recessionCone ℝ
        ((LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) '' parabolicHalfDomain) ∧
    (Set.recessionCone ℝ
        ((LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) '' parabolicHalfDomain) :
        Set (EuclideanSpace ℝ (Fin 2))) =
      (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) ''
        (Set.recessionCone ℝ parabolicHalfDomain : Set (EuclideanSpace ℝ (Fin 2))) ∧
    (Set.recessionCone ℝ
        ((LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) '' parabolicHalfDomain) :
        Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (Submodule.span ℝ ({EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} :
        Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) ∧
    -(EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∉
      Set.recessionCone ℝ
        ((LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) '' parabolicHalfDomain) ∧
    ¬ ∃ (b : EuclideanSpace ℝ (Fin 2)) (η : ℝ → ℝ),
      (∀ x > 0, EuclideanSpace.single (0 : Fin 2) x ∈ (fun p ↦ p + b) '' parabolicHalfDomain) ∧
      (fun p ↦ p + b) '' parabolicHalfDomain ⊆ planarEtaDomain η := by
  have hid_img : (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) '' parabolicHalfDomain =
      parabolicHalfDomain := by
    ext p
    simp
  have hid_rec :
      (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) ''
          (Set.recessionCone ℝ parabolicHalfDomain : Set (EuclideanSpace ℝ (Fin 2))) =
        (Set.recessionCone ℝ parabolicHalfDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext p
    simp
  obtain ⟨_, _, _, _, he0, hneg_e0⟩ := parabolicHalfDomain_satisfies_main_hypotheses
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rwa [hid_img]
  · rw [hid_img, hid_rec]
  · rw [hid_img]
    exact recessionCone_parabolicHalfDomain_subset_span
  · rwa [hid_img]
  · rintro ⟨b, η, hray, hsub⟩
    obtain ⟨p₁, hp₁, hp₁_eq⟩ := hray 1 zero_lt_one
    rw [mem_parabolicHalfDomain_iff] at hp₁
    have hp₁_1 : p₁ 1 + b 1 = 0 := by
      have h := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) hp₁_eq
      simpa using h
    have hb1_neg : b 1 < 0 := by linarith [hp₁.1]
    have hb1_sq_pos : 0 < (b 1) ^ 2 := sq_pos_of_neg hb1_neg
    obtain ⟨p₂, hp₂, hp₂_eq⟩ := hray ((b 1) ^ 2 / 2) (half_pos hb1_sq_pos)
    rw [mem_parabolicHalfDomain_iff] at hp₂
    have hp₂_0 : p₂ 0 + b 0 = (b 1) ^ 2 / 2 := by
      have h := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hp₂_eq
      simpa using h
    have hp₂_1 : p₂ 1 + b 1 = 0 := by
      have h := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) hp₂_eq
      simpa using h
    have hp₂_1_sq : (p₂ 1) ^ 2 = (b 1) ^ 2 := by
      rw [show p₂ 1 = -b 1 by linarith]
      ring
    have hb0_neg : b 0 < 0 := by linarith [hp₂.2]
    let r : ℝ := -b 0
    have hr_pos : 0 < r := neg_pos.mpr hb0_neg
    let y : ℝ := min (1 / 2) (r / 2)
    have hy_pos : 0 < y := lt_min (by norm_num) (half_pos hr_pos)
    have hy_sq_lt : y ^ 2 < r / 2 := by
      have hy1 : y ≤ 1 / 2 := min_le_left _ _
      have hy2 : y ≤ r / 2 := min_le_right _ _
      have hmul : y * y ≤ (1 / 2) * (r / 2) := mul_le_mul hy1 hy2 hy_pos.le (by norm_num)
      linarith [show y ^ 2 = y * y by ring]
    let q : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![r / 2, y]
    have hq_mem : q ∈ parabolicHalfDomain := by
      rw [mem_parabolicHalfDomain_iff]
      exact ⟨hy_pos, hy_sq_lt⟩
    have hq_shift := (mem_planarEtaDomain_iff).mp (hsub ⟨q, hq_mem, rfl⟩)
    have hq_shift0 : (q + b) 0 = b 0 / 2 := by
      change r / 2 + b 0 = b 0 / 2
      dsimp only [r]
      ring
    linarith [hq_shift.1]

/-- The open horizontal slab `ℝ² × (0, 1)` in `ℝ³`. -/
def slabDomain3D : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p : EuclideanSpace ℝ (Fin 3) | 0 < p 2 ∧ p 2 < 1}

/-- Definitional unfolding of `slabDomain3D`. -/
theorem slabDomain3D_def :
    slabDomain3D = {p : EuclideanSpace ℝ (Fin 3) | 0 < p 2 ∧ p 2 < 1} := by rfl

@[simp, grind =]
theorem mem_slabDomain3D_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ slabDomain3D ↔ 0 < p 2 ∧ p 2 < 1 :=
  Iff.rfl

/-- The 3D slab `slabDomain3D` satisfies all domain hypotheses of the main theorem. -/
theorem slabDomain3D_satisfies_main_hypotheses :
    IsOpen slabDomain3D ∧
    Convex ℝ slabDomain3D ∧
    ¬ Bornology.IsBounded slabDomain3D ∧
    ¬ ContainsTranslatedCone slabDomain3D := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · let p₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
    have heq : slabDomain3D = (p₂ ⁻¹' Set.Ioi (0 : ℝ)) ∩ (p₂ ⁻¹' Set.Iio (1 : ℝ)) := by
      ext p
      simp [mem_slabDomain3D_iff, p₂]
    rw [heq]
    exact (isOpen_Ioi.preimage p₂.continuous).inter (isOpen_Iio.preimage p₂.continuous)
  · intro p hp q hq a b ha hb hab
    rw [mem_slabDomain3D_iff] at hp hq ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hq
    · exact ⟨by nlinarith [hp.1, hq.1], by nlinarith [hp.2, hq.2]⟩
  · intro hbdd
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
    let p : EuclideanSpace ℝ (Fin 3) :=
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ![max R 0 + 1, 0, 1 / 2]
    have hp_mem : p ∈ slabDomain3D := by
      rw [mem_slabDomain3D_iff]
      change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
      norm_num
    have hnorm : ‖p‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hp_mem
    have hcoord : |p 0| ≤ ‖p‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p (0 : Fin 3)
    have hp0 : p 0 = max R 0 + 1 := rfl
    rw [hp0, abs_of_nonneg (by positivity)] at hcoord
    linarith [le_max_left R 0]
  · intro hcone
    obtain ⟨C, b, hC_cone, ⟨x₀, hx₀⟩, hbC⟩ := (containsTranslatedCone_iff slabDomain3D).mp hcone
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
    let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
    let y : EuclideanSpace ℝ (Fin 3) := x₀ + (r / 2) • e₂
    have hx₀_C : x₀ ∈ C := interior_subset hx₀
    have hy_C : y ∈ C := interior_subset (hr_ball (by
      rw [Metric.mem_ball, dist_eq_norm, show y - x₀ = (r / 2) • e₂ by dsimp [y]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr_pos)]
      have he₂ : ‖e₂‖ = 1 := by simp [e₂]
      rw [he₂, mul_one]
      linarith))
    have hex_nz : ∃ x ∈ C, x 2 ≠ 0 := by
      by_cases hx0 : x₀ 2 = 0
      · refine ⟨y, hy_C, ?_⟩
        have hy2 : y 2 = x₀ 2 + r / 2 := by simp [y, e₂]
        linarith
      · exact ⟨x₀, hx₀_C, hx0⟩
    obtain ⟨x, hx_C, hx_ne⟩ := hex_nz
    rcases lt_or_gt_of_ne hx_ne with hx_neg | hx_pos
    · let l : ℝ := (|b 2| + 2) / (-x 2)
      have hl_pos : 0 < l := div_pos (by positivity) (neg_pos.mpr hx_neg)
      have hmem := (mem_slabDomain3D_iff).mp
        (hbC (l • x) ((isPosCone_iff C).mp hC_cone x hx_C l hl_pos))
      have hval : (b + l • x) 2 = b 2 - (|b 2| + 2) := by
        rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        dsimp only [l]
        rw [div_neg, neg_mul, div_mul_cancel₀ _ hx_ne]
        ring
      linarith [le_abs_self (b 2), hmem.1, hval]
    · let l : ℝ := (|b 2| + 2) / x 2
      have hl_pos : 0 < l := div_pos (by positivity) hx_pos
      have hmem := (mem_slabDomain3D_iff).mp
        (hbC (l • x) ((isPosCone_iff C).mp hC_cone x hx_C l hl_pos))
      have hval : (b + l • x) 2 = b 2 + (|b 2| + 2) := by
        rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        dsimp only [l]
        rw [div_mul_cancel₀ _ hx_ne]
      linarith [neg_abs_le (b 2), hmem.2, hval]

/-- A vector belongs to the recession cone of `slabDomain3D` if and only if its third coordinate
vanishes. -/
theorem mem_recessionCone_slabDomain3D_iff {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ Set.recessionCone ℝ slabDomain3D ↔ v 2 = 0 := by
  constructor
  · intro hv
    let p : EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 0, 1 / 2]
    have hp : p ∈ slabDomain3D := by
      rw [mem_slabDomain3D_iff]
      change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
      norm_num
    by_contra hv_ne
    rcases lt_or_gt_of_ne hv_ne with hv_neg | hv_pos
    · have hmem := (mem_slabDomain3D_iff).mp
        (Set.mem_recessionCone.mp hv p hp (1 / (-v 2))
          (div_nonneg zero_le_one (neg_pos.mpr hv_neg).le))
      have hp2 : p 2 = 1 / 2 := rfl
      have hval : (p + (1 / (-v 2)) • v) 2 = -1 / 2 := by
        rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp2]
        field_simp [(neg_pos.mpr hv_neg).ne']
        ring
      linarith [hmem.1, hval]
    · have hmem := (mem_slabDomain3D_iff).mp
        (Set.mem_recessionCone.mp hv p hp (1 / v 2) (div_nonneg zero_le_one hv_pos.le))
      have hp2 : p 2 = 1 / 2 := rfl
      have hval : (p + (1 / v 2) • v) 2 = 3 / 2 := by
        rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp2]
        field_simp [hv_pos.ne']
        ring
      linarith [hmem.2, hval]
  · intro hv2
    rw [Set.mem_recessionCone]
    intro p hp t _
    rw [mem_slabDomain3D_iff] at hp ⊢
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv2] using hp

/-- Every linear projection `L : ℝ³ →ₗ[ℝ] ℝ²` satisfying `(1, 0) ∈ rec(L(slabDomain3D)) =
L(rec(slabDomain3D))` also satisfies `-(1, 0) ∈ rec(L(slabDomain3D))`, confirming that
`slabDomain3D` falls under Case (b). -/
theorem slabDomain3D_neg_mem_recessionCone_of_linear
    (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (he0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
      Set.recessionCone ℝ (L '' slabDomain3D))
    (hrec : (Set.recessionCone ℝ (L '' slabDomain3D) : Set (EuclideanSpace ℝ (Fin 2))) =
      L '' (Set.recessionCone ℝ slabDomain3D : Set (EuclideanSpace ℝ (Fin 3)))) :
    -(EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∈
      Set.recessionCone ℝ (L '' slabDomain3D) := by
  have he0' : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
      L '' (Set.recessionCone ℝ slabDomain3D : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [← hrec]
    exact he0
  obtain ⟨v, hv_rec, hv_eq⟩ := he0'
  have hv_neg : -v ∈ Set.recessionCone ℝ slabDomain3D := by
    rw [mem_recessionCone_slabDomain3D_iff]
    have hv2 := mem_recessionCone_slabDomain3D_iff.mp (SetLike.mem_coe.mp hv_rec)
    simp [hv2]
  rw [← SetLike.mem_coe, hrec]
  exact ⟨-v, hv_neg, by rw [map_neg, hv_eq]⟩

end ConcreteDomains

end Papers.arxiv_2403_14901
