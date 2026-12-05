module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Luner, Benjamin Grimmer, "Performance
   Estimation for Smooth and Strongly Convex Sets", arXiv:2410.14811,
   https://arxiv.org/abs/2410.14811, DOI: https://doi.org/10.1007/s10107-026-02373-x. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14811.SetInterpolation

import PaperLib.Geometry.Convex.Jung
import Mathlib.Analysis.Convex.Hull

/-!
# Set Interpolation Theory: Sufficiency, Tightness, and Corollaries

Formalization of Theorems 2–3 (`Thm:Interpolation_SuffWithSlack`, `Thm:Interpolation_NoSlack`),
Remark (`Rem:SCSlack`), and Corollaries 1–3 (`Cor:Interp-SC`, `Cor:Interp-Smooth`,
`Cor:ConvexInterp`) from Section 3 of `arXiv:2410.14811`, together
with an errata witness for empty normal-vector index sets (`ι = Empty`).

## Main declarations

- `Papers.arxiv_2410_14811.empty_index_interpConditions_not_interpolable` (errata witness)
- `Papers.arxiv_2410_14811.isSetInterpolable_of_interpConditions_jung`,
  `Papers.arxiv_2410_14811.isSetInterpolable_of_interpConditions_inv_sqrt_two`
  (`Thm:Interpolation_SuffWithSlack`)
- `Papers.arxiv_2410_14811.isSetInterpolable_iff_interpConditions_of_noSlack`
  (`Thm:Interpolation_NoSlack`)
- `Papers.arxiv_2410_14811.regularSimplexVertex`,
  `Papers.arxiv_2410_14811.regularSimplex_interp_gap` (`Rem:SCSlack`)
- `Papers.arxiv_2410_14811.cor_interp_sc`, `Papers.arxiv_2410_14811.cor_interp_smooth`,
  `Papers.arxiv_2410_14811.cor_interp_convex`

## Source correspondence

- `Interpolation.tex`:
  `\label{Thm:Interpolation_SuffWithSlack}`,
  `\label{Cor:ConvexInterp}`.

## Formalization Notes

- `Thm:Interpolation_SuffWithSlack` and `Thm:Interpolation_NoSlack` (`Interpolation.tex`,
  lines 46–52, `arXiv:2410.14811`): when `ι = Empty` and `κ` is nonempty with `δ_k > α⁻¹` (for
  example `α = β = D = ∞` and `δ () = 2` on `ℝ`), conditions `(Interp1)` and `(Interp2)` quantify
  over `ι = Empty` and hold vacuously, while no set in `C_{∞, ∞, ∞}` (singletons) contains a ball
  of radius `2`. Requiring `Nonempty ι ∨ IsEmpty κ` (when `α > 0`) repairs sufficiency; see
  `README.md#formalization-notes`.
-/

public section

open Filter Metric Set
open scoped ENNReal NNReal InnerProductSpace Pointwise Topology

namespace Papers.arxiv_2410_14811

section Sufficiency

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Errata witness (`Thm:Interpolation_SuffWithSlack` / `Thm:Interpolation_NoSlack`)**:
when `ι = Empty` and `κ = Unit` with `δ () = 2` on `ℝ`, `InterpConditions ⊤ ⊤ ⊤ ... lam` holds for
every `lam`, yet no singleton `C ∈ C_{⊤, ⊤, ⊤}` contains `closedBall 0 2`. -/
theorem empty_index_interpConditions_not_interpolable (lam : ℝ) :
    InterpConditions (E := ℝ) ⊤ ⊤ ⊤ Empty.elim Empty.elim (fun _ : Unit ↦ (0 : ℝ))
      (fun _ : Unit ↦ (2 : ℝ)) lam ∧
    ¬ IsSetInterpolable (E := ℝ) ⊤ ⊤ ⊤ Empty.elim Empty.elim (fun _ : Unit ↦ (0 : ℝ))
      (fun _ : Unit ↦ (2 : ℝ)) := by
  constructor
  · rw [interpConditions_def]
    refine ⟨fun _ ↦ 0, ?_⟩
    rw [interpConditionsWith_def]
    refine ⟨fun i ↦ Empty.elim i, fun i ↦ Empty.elim i, fun _ ↦ ?_, Or.inl rfl⟩
    simp [interpSlack_top]
  · rw [isSetInterpolable_iff]
    rintro ⟨C, hC_cls, -, hx⟩
    rw [inSetClass_iff, isStronglyConvexSet_top_iff] at hC_cls
    have hsub := hC_cls.1.2.2.2
    have hball : Metric.closedBall (0 : ℝ) 2 ⊆ C := mem_deltaInterior_iff.1 (hx ())
    have h0 : (0 : ℝ) ∈ C := hball (by simp)
    have h1 : (1 : ℝ) ∈ C := hball (by norm_num)
    have h01 : (0 : ℝ) = 1 := hsub h0 h1
    norm_num at h01

private lemma isSetInterpolable_of_pos_alpha [FiniteDimensional ℝ E] [Nontrivial E]
    {ι κ : Type*} {α β D : ℝ≥0∞} (hα₀ : α ≠ 0) (hαβ : α ≤ β)
    {z v : ι → E} (hv : ∀ i, v i ≠ 0) {x : κ → E} {δ : κ → ℝ} (hδ : ∀ k, 0 ≤ δ k)
    (hι_or_κ : Nonempty ι ∨ IsEmpty κ)
    (hD_ge : D = ⊤ ∨ 2 * β⁻¹.toReal ≤ D.toReal)
    {lam : ℝ}
    (hlam_cond : 2 * α⁻¹ ≤ D ∨
      (0 < lam ∧
        lam ≤ Real.sqrt (((Module.finrank ℝ E : ℝ) + 1) / (2 * (Module.finrank ℝ E : ℝ)))))
    (hInterp : InterpConditions α β D z v x δ lam) :
    IsSetInterpolable α β D z v x δ := by
  have hβ₀ : β ≠ 0 := (pos_iff_ne_zero.2 hα₀ |>.trans_le hαβ).ne'
  set rSm : ℝ := β⁻¹.toReal
  have hrSm_nn : 0 ≤ rSm := ENNReal.toReal_nonneg
  set γ : ℝ≥0∞ := effGamma α β
  rw [interpConditions_def] at hInterp
  obtain ⟨w, hw⟩ := hInterp
  rw [interpConditionsWith_def] at hw
  rcases hw with ⟨hC1, hC2, hC3, hC456⟩
  by_cases hι_ne : Nonempty ι
  · obtain ⟨i₀⟩ := hι_ne
    by_cases hγt : γ = ⊤
    · set c₀ : E := z i₀ - rSm • unitVec (v i₀)
      set C₀ : Set E := {c₀}
      set C : Set E := C₀ + Metric.closedBall (0 : E) rSm
      have hC_eq : C = Metric.closedBall c₀ rSm := by
        ext y
        simp only [C, C₀, Set.mem_add, mem_singleton_iff, Metric.mem_closedBall, dist_eq_norm]
        constructor
        · rintro ⟨a, rfl, u, hu, rfl⟩; simpa using hu
        · intro hy; exact ⟨c₀, rfl, y - c₀, by simpa using hy, add_sub_cancel c₀ y⟩
      have hC_ne : C.Nonempty := ⟨c₀, hC_eq ▸ Metric.mem_closedBall_self hrSm_nn⟩
      have hC_cl : IsClosed C := hC_eq ▸ isClosed_closedBall
      have hC_cv : Convex ℝ C := hC_eq ▸ convex_closedBall c₀ rSm
      have hC_proper : C ≠ Set.univ := by
        intro huniv
        obtain ⟨u, hu⟩ := exists_ne (0 : E)
        have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
        have hmem : c₀ + ((rSm + 1) / ‖u‖) • u ∈ Metric.closedBall c₀ rSm :=
          hC_eq ▸ (huniv ▸ trivial)
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (div_nonneg (by positivity) hun.le),
          div_mul_cancel₀ _ hun.ne'] at hmem
        linarith
      have hC₀_sc : IsStronglyConvexSet γ C₀ := by
        rw [hγt, isStronglyConvexSet_top_iff]
        exact ⟨Set.singleton_nonempty c₀, isClosed_singleton, convex_singleton c₀,
          Set.subsingleton_singleton⟩
      have hC_sc_sm : IsStronglyConvexSet α C ∧ IsSmoothSet β C :=
        (isStronglyConvexSet_and_isSmoothSet_iff hα₀ hαβ hC_ne hC_cl hC_cv hC_proper).2
          ⟨C₀, hC₀_sc, rfl⟩
      have hC_diam : D = ⊤ ∨ (Bornology.IsBounded C ∧ Metric.diam C ≤ D.toReal) := by
        rcases hD_ge with rfl | hD'
        · exact Or.inl rfl
        · right
          refine ⟨hC_eq ▸ isBounded_closedBall, ?_⟩
          have hd : Metric.diam C = Metric.diam C₀ + 2 * rSm :=
            diam_add_closedBall_zero (Set.singleton_nonempty c₀)
              Bornology.isBounded_singleton hrSm_nn
          rw [hd, Metric.diam_singleton, zero_add]
          exact hD'
      rw [isSetInterpolable_def]
      refine ⟨C, by rw [inSetClass_def]; exact ⟨hC_sc_sm.1, hC_sc_sm.2, hC_diam⟩,
        fun i ↦ ?_, fun k ↦ ?_⟩
      · have hzi_eq : z i - rSm • unitVec (v i) = c₀ := by
          have h := hC1 i i₀
          have hγt' : effGamma α β = ⊤ := hγt
          simpa only [hγt', ↓reduceIte] using h
        have hzi_C : z i ∈ C := by
          rw [hC_eq, Metric.mem_closedBall, dist_eq_norm, ← hzi_eq, sub_sub_cancel,
            norm_smul, Real.norm_of_nonneg hrSm_nn, norm_unitVec (hv i), mul_one]
        refine ⟨hzi_C, hzi_C, fun y hy ↦ ?_⟩
        rw [hC_eq, Metric.mem_closedBall, dist_eq_norm] at hy
        have h1 : y - z i = (y - c₀) - rSm • unitVec (v i) := by rw [← hzi_eq]; abel
        rw [h1, inner_sub_right, real_inner_smul_right]
        have h2 : ⟪v i, unitVec (v i)⟫_ℝ = ‖v i‖ := by
          rw [unitVec_def, real_inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp [(norm_pos_iff.2 (hv i)).ne']
        have h3 : ⟪v i, y - c₀⟫_ℝ ≤ ‖v i‖ * rSm :=
          (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
        rw [h2]; nlinarith
      · have hk := hC2 i₀ k
        have hγt' : effGamma α β = ⊤ := hγt
        simp only [hγt', ↓reduceIte] at hk
        rcases hk with ⟨hsk0, hwk_eq⟩
        have hwk_int : w k ∈ deltaInterior (max 0 (δ k - rSm)) C₀ := by
          have h0 : max 0 (δ k - rSm) = 0 := by rw [← interpSlack_def]; exact hsk0
          rw [h0, mem_deltaInterior_iff]
          intro y hy
          rw [Metric.mem_closedBall, dist_le_zero] at hy
          rw [hy, hwk_eq]; exact mem_singleton c₀
        exact mem_deltaInterior_sum_of_slack hrSm_nn (hδ k) hwk_int
          (by simpa only [interpSlack_def] using hC3 k)
    · have hα_lt_β : α < β := by
        by_contra hnot; push Not at hnot
        have hEq : α = β := le_antisymm hαβ hnot
        apply hγt; subst hEq; dsimp only [γ]; rw [effGamma_def, tsub_self, ENNReal.inv_zero]
      have hαi_t : α⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hα₀
      have hβi_lt : β⁻¹ < α⁻¹ := ENNReal.inv_lt_inv.2 hα_lt_β
      have hsub_t : α⁻¹ - β⁻¹ ≠ ⊤ := ne_top_of_le_ne_top hαi_t tsub_le_self
      have hγ₀ : γ ≠ 0 := by dsimp only [γ]; rw [effGamma_def]; exact ENNReal.inv_ne_zero.2 hsub_t
      have hγpos : 0 < γ.toReal := ENNReal.toReal_pos hγ₀ hγt
      have hγt' : effGamma α β ≠ ⊤ := hγt
      set rγ : ℝ := γ.toReal⁻¹
      have hrγ_pos : 0 < rγ := inv_pos.2 hγpos
      have hrγ_eq : γ⁻¹.toReal = rγ := ENNReal.toReal_inv γ
      let Y : Set E :=
        {y : E | (∀ i : ι, ‖(z i - rSm • unitVec (v i)) - y‖ ≤ rγ) ∧
                 (∀ k : κ, ‖w k - y‖ ≤ rγ - interpSlack β (δ k))}
      have hy_mem : ∀ i : ι, z i - rSm • unitVec (v i) - rγ • unitVec (v i) ∈ Y := by
        intro i
        refine ⟨fun j ↦ ?_, fun k ↦ ?_⟩
        · have h1 := hC1 i j
          simp only [hγt', ↓reduceIte] at h1
          have hnorm := (norm_sub_smul_le_iff_quad hγpos (norm_unitVec (hv i))).2 h1
          rwa [norm_sub_rev] at hnorm
        · have h2 := hC2 i k
          simp only [hγt', ↓reduceIte] at h2
          rcases h2 with ⟨hsk_le, hquad⟩
          have hsk_le' : interpSlack β (δ k) ≤ rγ := by
            rcases hsk_le with h0 | hle
            · exact absurd h0 hγ₀
            · rwa [hrγ_eq] at hle
          have hnorm := (norm_sub_smul_le_sub_iff_quad hγpos hsk_le' (norm_unitVec (hv i))).2 hquad
          rwa [norm_sub_rev] at hnorm
      let C₀ : Set E := ⋂ y : Y, Metric.closedBall (y : E) rγ
      have hzi_in_C₀ : ∀ i : ι, z i - rSm • unitVec (v i) ∈ C₀ := fun i ↦
        mem_iInter.2 fun ⟨y, hy⟩ ↦ by
          rw [Metric.mem_closedBall, dist_eq_norm]; exact hy.1 i
      have hwk_in_C₀ : ∀ k : κ, w k ∈ deltaInterior (max 0 (δ k - rSm)) C₀ := fun k ↦ by
        rw [mem_deltaInterior_iff]
        intro q hq
        rw [Metric.mem_closedBall, dist_eq_norm] at hq
        refine mem_iInter.2 fun ⟨y, hy⟩ ↦ ?_
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hyk : ‖w k - y‖ ≤ rγ - max 0 (δ k - rSm) := by
          simpa only [interpSlack_def] using hy.2 k
        calc ‖q - y‖ = ‖(q - w k) + (w k - y)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖q - w k‖ + ‖w k - y‖ := norm_add_le _ _
          _ ≤ max 0 (δ k - rSm) + (rγ - max 0 (δ k - rSm)) := add_le_add hq hyk
          _ = rγ := by ring
      have hC₀_ne : C₀.Nonempty := ⟨z i₀ - rSm • unitVec (v i₀), hzi_in_C₀ i₀⟩
      have hC₀_sc : IsStronglyConvexSet γ C₀ :=
        isStronglyConvexSet_iInter_closedBall hγ₀ hγt hC₀_ne
      have hC₀_sc' := hC₀_sc
      rw [isStronglyConvexSet_def] at hC₀_sc'
      rcases hC₀_sc' with ⟨-, hC₀_cl, hC₀_cv, _⟩
      have hC₀_bdd : Bornology.IsBounded C₀ :=
        isBounded_closedBall.subset fun p hp ↦
          mem_iInter.1 hp ⟨z i₀ - rSm • unitVec (v i₀) - rγ • unitVec (v i₀), hy_mem i₀⟩
      let C : Set E := C₀ + Metric.closedBall (0 : E) rSm
      have hC_ne : C.Nonempty :=
        ⟨z i₀ - rSm • unitVec (v i₀), z i₀ - rSm • unitVec (v i₀), hzi_in_C₀ i₀,
          0, Metric.mem_closedBall_self hrSm_nn, add_zero _⟩
      have hC_comp : IsCompact C :=
        (Metric.isCompact_of_isClosed_isBounded hC₀_cl hC₀_bdd).add (isCompact_closedBall 0 rSm)
      have hC_cl : IsClosed C := hC_comp.isClosed
      have hC_cv : Convex ℝ C := hC₀_cv.add (convex_closedBall 0 rSm)
      have hC_bdd : Bornology.IsBounded C := hC_comp.isBounded
      have hC_proper : C ≠ Set.univ := by
        intro huniv
        obtain ⟨R, hR⟩ := hC_bdd.subset_closedBall (0 : E)
        obtain ⟨u, hu⟩ := exists_ne (0 : E)
        have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
        have hmem : ((max R 0 + 1) / ‖u‖) • u ∈ Metric.closedBall (0 : E) R :=
          hR (huniv ▸ trivial)
        rw [mem_closedBall_zero_iff, norm_smul,
          Real.norm_of_nonneg (div_nonneg (by positivity) hun.le),
          div_mul_cancel₀ _ hun.ne'] at hmem
        linarith [le_max_left R 0]
      have hC_sc_sm : IsStronglyConvexSet α C ∧ IsSmoothSet β C :=
        (isStronglyConvexSet_and_isSmoothSet_iff hα₀ hαβ hC_ne hC_cl hC_cv hC_proper).2
          ⟨C₀, hC₀_sc, rfl⟩
      have hC_diam : D = ⊤ ∨ (Bornology.IsBounded C ∧ Metric.diam C ≤ D.toReal) := by
        by_cases hDt : D = ⊤
        · exact Or.inl hDt
        · right
          rcases hC456 with hD_eq | ⟨h4, h5, h6⟩
          · exact absurd hD_eq hDt
          refine ⟨hC_bdd, ?_⟩
          have hd_eq : Metric.diam C = Metric.diam C₀ + 2 * rSm :=
            diam_add_closedBall_zero hC₀_ne hC₀_bdd hrSm_nn
          have hC₀_diam_rγ : Metric.diam C₀ ≤ 2 * rγ := by
            have hsub :
                C₀ ⊆ Metric.closedBall (z i₀ - rSm • unitVec (v i₀) - rγ • unitVec (v i₀)) rγ :=
              fun p hp ↦ mem_iInter.1 hp ⟨_, hy_mem i₀⟩
            exact Metric.diam_le_of_subset_closedBall hrγ_pos.le hsub
          have hr_sum : rγ + rSm = α.toReal⁻¹ := by
            dsimp only [rγ, rSm]
            rw [← ENNReal.toReal_inv]
            dsimp only [γ]
            rw [effGamma_def, inv_inv,
              ENNReal.toReal_sub_of_le hβi_lt.le hαi_t, ENNReal.toReal_inv]
            ring
          by_cases hbig : 2 * rγ ≤ D.toReal - 2 * rSm
          · linarith
          · push Not at hbig
            rcases hlam_cond with h2α_le | ⟨hlam_pos, hlam_le⟩
            · exfalso
              have hmul_ne : (2 : ℝ≥0∞) * α⁻¹ ≠ ⊤ :=
                ENNReal.mul_ne_top ENNReal.ofNat_ne_top hαi_t
              have h2α : 2 * α.toReal⁻¹ ≤ D.toReal := by
                have htr := (ENNReal.toReal_le_toReal hmul_ne hDt).2 h2α_le
                simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_inv] using htr
              linarith
            · set D₀ : ℝ := D.toReal - 2 * rSm
              have hD₀_nn : 0 ≤ D₀ := by
                rcases hD_ge with hD_eq | hD'
                · exact absurd hD_eq hDt
                · exact sub_nonneg.2 hD'
              let X : Set E :=
                (⋃ i : ι, {z i - rSm • unitVec (v i)}) ∪
                  (⋃ k : κ, Metric.closedBall (w k) (interpSlack β (δ k)))
              have hX_ne : X.Nonempty := ⟨z i₀ - rSm • unitVec (v i₀),
                Or.inl (mem_iUnion.2 ⟨i₀, mem_singleton _⟩)⟩
              have hX_dist : ∀ a ∈ X, ∀ b ∈ X, dist a b ≤ lam * D₀ := by
                intro a ha b hb
                rw [dist_eq_norm]
                rcases ha with ha | ha <;> rcases hb with hb | hb
                · rcases mem_iUnion.1 ha with ⟨i, rfl⟩
                  rcases mem_iUnion.1 hb with ⟨j, rfl⟩
                  exact h4 i j
                · rcases mem_iUnion.1 ha with ⟨i, rfl⟩
                  rcases mem_iUnion.1 hb with ⟨k, hk⟩
                  rw [Metric.mem_closedBall, dist_eq_norm] at hk
                  have h5' := h5 i k
                  calc ‖(z i - rSm • unitVec (v i)) - b‖
                      = ‖((z i - rSm • unitVec (v i)) - w k) + (w k - b)‖ := by
                          rw [sub_add_sub_cancel]
                    _ ≤ ‖(z i - rSm • unitVec (v i)) - w k‖ + ‖w k - b‖ := norm_add_le _ _
                    _ ≤ (lam * D₀ - interpSlack β (δ k)) + interpSlack β (δ k) :=
                          add_le_add h5' (by rwa [norm_sub_rev])
                    _ = lam * D₀ := by ring
                · rcases mem_iUnion.1 ha with ⟨k, hk⟩
                  rcases mem_iUnion.1 hb with ⟨j, rfl⟩
                  rw [Metric.mem_closedBall, dist_eq_norm] at hk
                  have h5' := h5 j k
                  rw [norm_sub_rev]
                  calc ‖(z j - rSm • unitVec (v j)) - a‖
                      = ‖((z j - rSm • unitVec (v j)) - w k) + (w k - a)‖ := by
                          rw [sub_add_sub_cancel]
                    _ ≤ ‖(z j - rSm • unitVec (v j)) - w k‖ + ‖w k - a‖ := norm_add_le _ _
                    _ ≤ (lam * D₀ - interpSlack β (δ k)) + interpSlack β (δ k) :=
                          add_le_add h5' (by rwa [norm_sub_rev])
                    _ = lam * D₀ := by ring
                · rcases mem_iUnion.1 ha with ⟨k, hk⟩
                  rcases mem_iUnion.1 hb with ⟨l, hl⟩
                  rw [Metric.mem_closedBall, dist_eq_norm] at hk hl
                  have h6' := h6 k l
                  have htri : ‖a - b‖ ≤ ‖a - w k‖ + ‖w k - w l‖ + ‖w l - b‖ := by
                    calc ‖a - b‖ = ‖(a - w k) + ((w k - w l) + (w l - b))‖ := by abel_nf
                      _ ≤ ‖a - w k‖ + ‖(w k - w l) + (w l - b)‖ := norm_add_le _ _
                      _ ≤ ‖a - w k‖ + (‖w k - w l‖ + ‖w l - b‖) := by
                            linarith [norm_add_le (w k - w l) (w l - b)]
                      _ = ‖a - w k‖ + ‖w k - w l‖ + ‖w l - b‖ := by ring
                  have hlb : ‖w l - b‖ ≤ interpSlack β (δ l) := by rwa [norm_sub_rev]
                  linarith
              have hX_bdd : Bornology.IsBounded X :=
                Metric.isBounded_iff.2 ⟨lam * D₀, hX_dist⟩
              have hX_diam : Metric.diam X ≤ lam * D₀ :=
                Metric.diam_le_of_forall_dist_le (mul_nonneg hlam_pos.le hD₀_nn) hX_dist
              set q : E := Metric.circumcenter hX_ne hX_bdd
              set dR : ℝ := (Module.finrank ℝ E : ℝ)
              have hd_pos : 0 < dR := Nat.cast_pos.2 Module.finrank_pos
              have hJung := Metric.subset_closedBall_circumcenter_jung hX_ne hX_bdd
              have hrad_le : Real.sqrt (dR / (2 * (dR + 1))) * Metric.diam X ≤ D₀ / 2 := by
                have hprod : Real.sqrt (dR / (2 * (dR + 1))) *
                    Real.sqrt ((dR + 1) / (2 * dR)) = 1 / 2 := by
                  rw [← Real.sqrt_mul (by positivity)]
                  have h1 : dR / (2 * (dR + 1)) * ((dR + 1) / (2 * dR)) = (1 / 2) ^ 2 := by
                    field_simp [hd_pos.ne', (by positivity : dR + 1 ≠ 0)]
                  rw [h1, Real.sqrt_sq (by norm_num)]
                calc Real.sqrt (dR / (2 * (dR + 1))) * Metric.diam X
                    ≤ Real.sqrt (dR / (2 * (dR + 1))) * (lam * D₀) :=
                        mul_le_mul_of_nonneg_left hX_diam (Real.sqrt_nonneg _)
                  _ ≤ Real.sqrt (dR / (2 * (dR + 1))) *
                        (Real.sqrt ((dR + 1) / (2 * dR)) * D₀) :=
                        mul_le_mul_of_nonneg_left
                          (mul_le_mul_of_nonneg_right hlam_le hD₀_nn) (Real.sqrt_nonneg _)
                  _ = (Real.sqrt (dR / (2 * (dR + 1))) *
                        Real.sqrt ((dR + 1) / (2 * dR))) * D₀ := by ring
                  _ = D₀ / 2 := by rw [hprod]; ring
              have hX_in_q : X ⊆ Metric.closedBall q (D₀ / 2) :=
                hJung.trans (Metric.closedBall_subset_closedBall hrad_le)
              have hq_ball_Y : Metric.closedBall q (rγ - D₀ / 2) ⊆ Y := by
                intro y hy
                rw [Metric.mem_closedBall, dist_eq_norm] at hy
                refine ⟨fun i ↦ ?_, fun k ↦ ?_⟩
                · have hi : z i - rSm • unitVec (v i) ∈ Metric.closedBall q (D₀ / 2) :=
                    hX_in_q (Or.inl (mem_iUnion.2 ⟨i, mem_singleton _⟩))
                  rw [Metric.mem_closedBall, dist_eq_norm] at hi
                  calc ‖(z i - rSm • unitVec (v i)) - y‖
                      = ‖((z i - rSm • unitVec (v i)) - q) + (q - y)‖ := by rw [sub_add_sub_cancel]
                    _ ≤ ‖(z i - rSm • unitVec (v i)) - q‖ + ‖q - y‖ := norm_add_le _ _
                    _ ≤ D₀ / 2 + (rγ - D₀ / 2) := add_le_add hi (by rwa [norm_sub_rev])
                    _ = rγ := by ring
                · have hk : Metric.closedBall (w k) (interpSlack β (δ k)) ⊆
                      Metric.closedBall q (D₀ / 2) :=
                    (Subset.trans (subset_iUnion _ k) subset_union_right).trans hX_in_q
                  have hsk_nn : 0 ≤ interpSlack β (δ k) := by
                    rw [interpSlack_def]; exact le_max_left 0 _
                  obtain ⟨_, hdist_wq⟩ :=
                    closedBall_subset_closedBall_center_dist hsk_nn hk
                  calc ‖w k - y‖ = ‖(w k - q) + (q - y)‖ := by rw [sub_add_sub_cancel]
                    _ ≤ ‖w k - q‖ + ‖q - y‖ := norm_add_le _ _
                    _ ≤ (D₀ / 2 - interpSlack β (δ k)) + (rγ - D₀ / 2) :=
                          add_le_add (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev])
                    _ = rγ - interpSlack β (δ k) := by ring
              have hC₀_in_q : C₀ ⊆ Metric.closedBall q (D₀ / 2) := by
                intro p hp
                rw [Metric.mem_closedBall, dist_eq_norm]
                by_cases hpq : p = q
                · rw [hpq, sub_self, norm_zero]; positivity
                · have hpos : 0 < ‖p - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hpq)
                  set u : E := ‖p - q‖⁻¹ • (p - q)
                  have hu1 : ‖u‖ = 1 := by
                    dsimp only [u]
                    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
                      inv_mul_cancel₀ hpos.ne']
                  set y : E := q - (rγ - D₀ / 2) • u
                  have hy_Y : y ∈ Y := hq_ball_Y <| by
                    rw [Metric.mem_closedBall, dist_eq_norm,
                      show y - q = -(rγ - D₀ / 2) • u by dsimp only [y]; module,
                      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith),
                      hu1, mul_one]
                  have hpy : p ∈ Metric.closedBall y rγ := mem_iInter.1 hp ⟨y, hy_Y⟩
                  rw [Metric.mem_closedBall, dist_eq_norm] at hpy
                  have hnorm : ‖p - y‖ = ‖p - q‖ + (rγ - D₀ / 2) := by
                    have h1 : p - y = (1 + (rγ - D₀ / 2) * ‖p - q‖⁻¹) • (p - q) := by
                      dsimp only [y, u]; module
                    have hc_nn : 0 ≤ 1 + (rγ - D₀ / 2) * ‖p - q‖⁻¹ := by
                      linarith [mul_nonneg (show 0 ≤ rγ - D₀ / 2 by linarith)
                        (inv_nonneg.2 hpos.le)]
                    rw [h1, norm_smul, Real.norm_of_nonneg hc_nn, add_mul, one_mul,
                      mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
                  rw [hnorm] at hpy
                  linarith
              have hC₀_diam : Metric.diam C₀ ≤ D₀ := by
                calc Metric.diam C₀ ≤ 2 * (D₀ / 2) :=
                      Metric.diam_le_of_subset_closedBall (by positivity) hC₀_in_q
                  _ = D₀ := by ring
              linarith
      rw [isSetInterpolable_def]
      refine ⟨C, by rw [inSetClass_def]; exact ⟨hC_sc_sm.1, hC_sc_sm.2, hC_diam⟩,
        fun i ↦ ?_, fun k ↦ ?_⟩
      · have hzi_C : z i ∈ C := ⟨z i - rSm • unitVec (v i), hzi_in_C₀ i,
          rSm • unitVec (v i), by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hrSm_nn,
              norm_unitVec (hv i), mul_one], sub_add_cancel _ _⟩
        refine ⟨hzi_C, hzi_C, fun y hy ↦ ?_⟩
        rcases Set.mem_add.1 hy with ⟨p, hp, u, hu, rfl⟩
        rw [mem_closedBall_zero_iff] at hu
        have hp_Bi : p ∈ Metric.closedBall (z i - rSm • unitVec (v i) - rγ • unitVec (v i)) rγ :=
          mem_iInter.1 hp ⟨_, hy_mem i⟩
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hp_Bi
        have hquad := (norm_sub_smul_le_iff_quad hγpos (norm_unitVec (hv i))).1 hp_Bi
        have hnp : ⟪unitVec (v i), p - (z i - rSm • unitVec (v i))⟫_ℝ ≤ 0 := by
          nlinarith [sq_nonneg ‖z i - rSm • unitVec (v i) - p‖]
        have hnu : ⟪unitVec (v i), u⟫_ℝ ≤ rSm := by
          calc ⟪unitVec (v i), u⟫_ℝ ≤ ‖unitVec (v i)‖ * ‖u‖ := real_inner_le_norm _ _
            _ ≤ 1 * rSm := by
                rw [norm_unitVec (hv i)]; exact mul_le_mul_of_nonneg_left hu zero_le_one
            _ = rSm := one_mul rSm
        have hnn : ⟪unitVec (v i), unitVec (v i)⟫_ℝ = 1 := by
          rw [real_inner_self_eq_norm_sq, norm_unitVec (hv i)]; norm_num
        have htotal : ⟪unitVec (v i), (p + u) - z i⟫_ℝ ≤ 0 := by
          have h1 : (p + u) - z i =
              (p - (z i - rSm • unitVec (v i))) + u - rSm • unitVec (v i) := by
            abel
          rw [h1, inner_sub_right, inner_add_right, real_inner_smul_right, hnn, mul_one]
          linarith
        have hpos_v : 0 < ‖v i‖ := norm_pos_iff.2 (hv i)
        have hv_eq : v i = ‖v i‖ • unitVec (v i) := by
          rw [unitVec_def, smul_inv_smul₀ hpos_v.ne']
        rw [hv_eq, real_inner_smul_left]
        exact mul_nonpos_of_nonneg_of_nonpos hpos_v.le htotal
      · exact mem_deltaInterior_sum_of_slack hrSm_nn (hδ k) (hwk_in_C₀ k)
          (by simpa only [interpSlack_def] using hC3 k)
  · have hι_empty : IsEmpty ι := not_nonempty_iff.1 hι_ne
    have hκ_empty : IsEmpty κ := hι_or_κ.resolve_left hι_ne
    set C : Set E := Metric.closedBall (0 : E) rSm
    have hC_ne : C.Nonempty := ⟨0, Metric.mem_closedBall_self hrSm_nn⟩
    have hC_cl : IsClosed C := isClosed_closedBall
    have hC_cv : Convex ℝ C := convex_closedBall 0 rSm
    have hC_proper : C ≠ Set.univ := by
      intro huniv
      obtain ⟨u, hu⟩ := exists_ne (0 : E)
      have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
      have hmem : ((rSm + 1) / ‖u‖) • u ∈ C := huniv ▸ trivial
      rw [mem_closedBall_zero_iff, norm_smul,
        Real.norm_of_nonneg (div_nonneg (by positivity) hun.le),
        div_mul_cancel₀ _ hun.ne'] at hmem
      linarith
    have hC_sc_sm : IsStronglyConvexSet α C ∧ IsSmoothSet β C := by
      refine (isStronglyConvexSet_and_isSmoothSet_iff hα₀ hαβ hC_ne hC_cl hC_cv hC_proper).2 ?_
      refine ⟨{0}, ?_, ?_⟩
      · rw [isStronglyConvexSet_def]
        refine ⟨Set.singleton_nonempty 0, isClosed_singleton, convex_singleton 0, ?_⟩
        by_cases h1 : effGamma α β = ⊤
        · simp only [h1, ↓reduceIte]; exact Set.subsingleton_singleton
        · by_cases h2 : effGamma α β = 0
          · simp only [h2, ENNReal.zero_ne_top, ↓reduceIte]
          · simp only [h1, h2, ↓reduceIte]
            intro z hz n _ hn1 y hy
            have hy0 : y = 0 := mem_singleton_iff.1 hy
            have hz0 : z = 0 :=
              mem_singleton_iff.1 ((isClosed_singleton (x := (0 : E))).closure_eq ▸ hz.1)
            rw [hy0, hz0, Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel,
              norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg), hn1, mul_one]
      · ext y
        simp only [Set.mem_add, mem_singleton_iff, mem_closedBall_zero_iff, exists_eq_left,
          zero_add, exists_eq_right, C, rSm]
    have hC_diam : D = ⊤ ∨ (Bornology.IsBounded C ∧ Metric.diam C ≤ D.toReal) := by
      rcases hD_ge with rfl | hD'
      · exact Or.inl rfl
      · exact Or.inr ⟨isBounded_closedBall,
          (Metric.diam_le_of_subset_closedBall hrSm_nn Subset.rfl).trans hD'⟩
    rw [isSetInterpolable_def]
    exact ⟨C, by rw [inSetClass_def]; exact ⟨hC_sc_sm.1, hC_sc_sm.2, hC_diam⟩,
      fun i ↦ hι_empty.elim i, fun k ↦ hκ_empty.elim k⟩

private lemma isSetInterpolable_of_zero_alpha [FiniteDimensional ℝ E] [Nontrivial E]
    {ι κ : Type*} {β D : ℝ≥0∞} (hβ₀ : β ≠ 0)
    {z v : ι → E} (hv : ∀ i, v i ≠ 0) {x : κ → E} {δ : κ → ℝ} (hδ : ∀ k, 0 ≤ δ k)
    (hD_ge : D = ⊤ ∨ 2 * β⁻¹.toReal ≤ D.toReal)
    (hInterp : InterpConditions 0 β D z v x δ 1) :
    IsSetInterpolable 0 β D z v x δ := by
  set rSm : ℝ := β⁻¹.toReal
  have hrSm_nn : 0 ≤ rSm := ENNReal.toReal_nonneg
  have hγ0 : effGamma 0 β = 0 := effGamma_zero hβ₀
  rw [interpConditions_def] at hInterp
  obtain ⟨w, hw⟩ := hInterp
  rw [interpConditionsWith_def] at hw
  rcases hw with ⟨hC1, hC2, hC3, hC456⟩
  by_cases hne_data : Nonempty ι ∨ Nonempty κ
  · let X : Set E :=
      (⋃ i : ι, {z i - rSm • unitVec (v i)}) ∪
        (⋃ k : κ, Metric.closedBall (w k) (interpSlack β (δ k)))
    have hX_ne : X.Nonempty := by
      rcases hne_data with ⟨⟨i₀⟩⟩ | ⟨⟨k₀⟩⟩
      · exact ⟨z i₀ - rSm • unitVec (v i₀), Or.inl (mem_iUnion.2 ⟨i₀, mem_singleton _⟩)⟩
      · have hsk_nn : 0 ≤ interpSlack β (δ k₀) := by rw [interpSlack_def]; exact le_max_left 0 _
        exact ⟨w k₀, Or.inr (mem_iUnion.2 ⟨k₀, Metric.mem_closedBall_self hsk_nn⟩)⟩
    let C₀ : Set E := closure (convexHull ℝ X)
    have hC₀_ne : C₀.Nonempty := (hX_ne.mono (subset_convexHull ℝ X)).closure
    have hC₀_cl : IsClosed C₀ := isClosed_closure
    have hC₀_cv : Convex ℝ C₀ := (convex_convexHull ℝ X).closure
    have hX_sub : X ⊆ C₀ := (subset_convexHull ℝ X).trans subset_closure
    let C : Set E := C₀ + Metric.closedBall (0 : E) rSm
    have hC_ne : C.Nonempty := by
      obtain ⟨p₀, hp₀⟩ := hC₀_ne
      exact ⟨p₀, p₀, hp₀, 0, Metric.mem_closedBall_self hrSm_nn, add_zero p₀⟩
    have hC_cl : IsClosed C := by
      rw [← isSeqClosed_iff_isClosed]
      intro u a hu hua
      choose c hc b hb hcb using fun n ↦ Set.mem_add.1 (hu n)
      obtain ⟨b₀, hb₀, φ, hφ, hbφ⟩ := (isCompact_closedBall (0 : E) rSm).tendsto_subseq hb
      have hcφ : Tendsto (c ∘ φ) atTop (𝓝 (a - b₀)) := by
        have h1 : c ∘ φ = fun n ↦ u (φ n) - b (φ n) := funext fun n ↦ eq_sub_of_add_eq (hcb (φ n))
        rw [h1]; exact (hua.comp hφ.tendsto_atTop).sub hbφ
      exact ⟨a - b₀, hC₀_cl.mem_of_tendsto hcφ (Eventually.of_forall fun n ↦ hc (φ n)),
        b₀, hb₀, sub_add_cancel a b₀⟩
    have hC_cv : Convex ℝ C := hC₀_cv.add (convex_closedBall 0 rSm)
    have hC_sc : IsStronglyConvexSet 0 C := isStronglyConvexSet_zero_iff.2 ⟨hC_ne, hC_cl, hC_cv⟩
    have hiff := (isSmoothSet_tfae hβ₀ hC_ne hC_cl hC_cv).out 1 3
    have hC_sm : IsSmoothSet β C := hiff.2 ⟨C₀, hC₀_ne, hC₀_cl, hC₀_cv, rfl⟩
    have hC_diam : D = ⊤ ∨ (Bornology.IsBounded C ∧ Metric.diam C ≤ D.toReal) := by
      by_cases hDt : D = ⊤
      · exact Or.inl hDt
      · right
        rcases hC456 with hD_eq | ⟨h4, h5, h6⟩
        · exact absurd hD_eq hDt
        set D₀ : ℝ := D.toReal - 2 * rSm
        have hD₀_nn : 0 ≤ D₀ := by
          rcases hD_ge with hD_eq | hD'
          · exact absurd hD_eq hDt
          · exact sub_nonneg.2 hD'
        have hX_dist : ∀ a ∈ X, ∀ b ∈ X, ‖a - b‖ ≤ D₀ := by
          intro a ha b hb
          rcases ha with ha | ha <;> rcases hb with hb | hb
          · rcases mem_iUnion.1 ha with ⟨i, rfl⟩
            rcases mem_iUnion.1 hb with ⟨j, rfl⟩
            simpa only [one_mul] using h4 i j
          · rcases mem_iUnion.1 ha with ⟨i, rfl⟩
            rcases mem_iUnion.1 hb with ⟨k, hk⟩
            rw [Metric.mem_closedBall, dist_eq_norm] at hk
            have h5' : ‖(z i - rSm • unitVec (v i)) - w k‖ ≤ D₀ - interpSlack β (δ k) := by
              simpa only [one_mul] using h5 i k
            calc ‖(z i - rSm • unitVec (v i)) - b‖
                = ‖((z i - rSm • unitVec (v i)) - w k) + (w k - b)‖ := by rw [sub_add_sub_cancel]
              _ ≤ ‖(z i - rSm • unitVec (v i)) - w k‖ + ‖w k - b‖ := norm_add_le _ _
              _ ≤ (D₀ - interpSlack β (δ k)) + interpSlack β (δ k) :=
                    add_le_add h5' (by rwa [norm_sub_rev])
              _ = D₀ := by ring
          · rcases mem_iUnion.1 ha with ⟨k, hk⟩
            rcases mem_iUnion.1 hb with ⟨j, rfl⟩
            rw [Metric.mem_closedBall, dist_eq_norm] at hk
            have h5' : ‖(z j - rSm • unitVec (v j)) - w k‖ ≤ D₀ - interpSlack β (δ k) := by
              simpa only [one_mul] using h5 j k
            rw [norm_sub_rev]
            calc ‖(z j - rSm • unitVec (v j)) - a‖
                = ‖((z j - rSm • unitVec (v j)) - w k) + (w k - a)‖ := by rw [sub_add_sub_cancel]
              _ ≤ ‖(z j - rSm • unitVec (v j)) - w k‖ + ‖w k - a‖ := norm_add_le _ _
              _ ≤ (D₀ - interpSlack β (δ k)) + interpSlack β (δ k) :=
                    add_le_add h5' (by rwa [norm_sub_rev])
              _ = D₀ := by ring
          · rcases mem_iUnion.1 ha with ⟨k, hk⟩
            rcases mem_iUnion.1 hb with ⟨l, hl⟩
            rw [Metric.mem_closedBall, dist_eq_norm] at hk hl
            have h6' : ‖w k - w l‖ ≤ D₀ - interpSlack β (δ k) - interpSlack β (δ l) := by
              simpa only [one_mul] using h6 k l
            have htri : ‖a - b‖ ≤ ‖a - w k‖ + ‖w k - w l‖ + ‖w l - b‖ := by
              calc ‖a - b‖ = ‖(a - w k) + ((w k - w l) + (w l - b))‖ := by abel_nf
                _ ≤ ‖a - w k‖ + ‖(w k - w l) + (w l - b)‖ := norm_add_le _ _
                _ ≤ ‖a - w k‖ + (‖w k - w l‖ + ‖w l - b‖) := by
                      linarith [norm_add_le (w k - w l) (w l - b)]
                _ = ‖a - w k‖ + ‖w k - w l‖ + ‖w l - b‖ := by ring
            have hlb : ‖w l - b‖ ≤ interpSlack β (δ l) := by rwa [norm_sub_rev]
            linarith
        obtain ⟨hhull_bdd, hhull_diam⟩ := diam_convexHull_le hD₀_nn hX_dist
        have hC₀_bdd : Bornology.IsBounded C₀ := hhull_bdd.closure
        have hC₀_diam : Metric.diam C₀ ≤ D₀ := by
          simpa only [C₀, Metric.diam_closure] using hhull_diam
        have hC_bdd : Bornology.IsBounded C := by
          obtain ⟨R, hR⟩ := hC₀_bdd.subset_closedBall (0 : E)
          refine isBounded_closedBall (x := (0 : E)) (r := R + rSm) |>.subset ?_
          rintro _ ⟨a, ha, u, hu, rfl⟩
          rw [mem_closedBall_zero_iff] at hu ⊢
          exact (norm_add_le a u).trans
            (add_le_add (by simpa [mem_closedBall_zero_iff] using hR ha) hu)
        have hd_eq : Metric.diam C = Metric.diam C₀ + 2 * rSm :=
          diam_add_closedBall_zero hC₀_ne hC₀_bdd hrSm_nn
        exact ⟨hC_bdd, by linarith⟩
    rw [isSetInterpolable_def]
    refine ⟨C, by rw [inSetClass_def]; exact ⟨hC_sc, hC_sm, hC_diam⟩, fun i ↦ ?_, fun k ↦ ?_⟩
    · have hzi_C₀ : z i - rSm • unitVec (v i) ∈ C₀ :=
        hX_sub (Or.inl (mem_iUnion.2 ⟨i, mem_singleton _⟩))
      have hzi_C : z i ∈ C := ⟨z i - rSm • unitVec (v i), hzi_C₀, rSm • unitVec (v i), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hrSm_nn,
          norm_unitVec (hv i), mul_one], sub_add_cancel _ _⟩
      refine ⟨hzi_C, hzi_C, fun y hy ↦ ?_⟩
      rcases Set.mem_add.1 hy with ⟨p, hp, u, hu, rfl⟩
      rw [mem_closedBall_zero_iff] at hu
      have hhalf_X : X ⊆ {q : E | ⟪unitVec (v i), q - (z i - rSm • unitVec (v i))⟫_ℝ ≤ 0} := by
        intro q hq
        change ⟪unitVec (v i), q - (z i - rSm • unitVec (v i))⟫_ℝ ≤ 0
        rcases hq with hq | hq
        · rcases mem_iUnion.1 hq with ⟨j, rfl⟩
          have h1 := hC1 i j
          simpa only [hγ0, ENNReal.zero_ne_top, ↓reduceIte, ENNReal.toReal_zero, zero_div,
            zero_mul, add_zero] using h1
        · rcases mem_iUnion.1 hq with ⟨k, hk⟩
          rw [Metric.mem_closedBall, dist_eq_norm] at hk
          have h2 := hC2 i k
          simp only [hγ0, ENNReal.zero_ne_top, ↓reduceIte, ENNReal.toReal_zero, zero_div,
            zero_mul, add_zero] at h2
          have hnn : ⟪unitVec (v i), unitVec (v i)⟫_ℝ = 1 := by
            rw [real_inner_self_eq_norm_sq, norm_unitVec (hv i)]; norm_num
          have hcs : ⟪unitVec (v i), q - w k⟫_ℝ ≤ interpSlack β (δ k) := by
            calc ⟪unitVec (v i), q - w k⟫_ℝ ≤ ‖unitVec (v i)‖ * ‖q - w k‖ := real_inner_le_norm _ _
              _ ≤ 1 * interpSlack β (δ k) := by
                  rw [norm_unitVec (hv i)]; exact mul_le_mul_of_nonneg_left hk zero_le_one
              _ = interpSlack β (δ k) := one_mul _
          have h1 : q - (z i - rSm • unitVec (v i)) =
              (q - w k) + ((w k + interpSlack β (δ k) • unitVec (v i)) -
                (z i - rSm • unitVec (v i))) - interpSlack β (δ k) • unitVec (v i) := by abel
          rw [h1, inner_sub_right, inner_add_right, real_inner_smul_right, hnn, mul_one]
          linarith [h2.2]
      have hhalf_cv :
          Convex ℝ {q : E | ⟪unitVec (v i), q - (z i - rSm • unitVec (v i))⟫_ℝ ≤ 0} := by
        intro q₁ hq₁ q₂ hq₂ a b ha hb hab
        change ⟪unitVec (v i), (a • q₁ + b • q₂) - (z i - rSm • unitVec (v i))⟫_ℝ ≤ 0
        have h1 : (a • q₁ + b • q₂) - (z i - rSm • unitVec (v i)) =
            a • (q₁ - (z i - rSm • unitVec (v i))) + b • (q₂ - (z i - rSm • unitVec (v i))) := by
          calc (a • q₁ + b • q₂) - (z i - rSm • unitVec (v i))
              = (a • q₁ + b • q₂) - (a + b) • (z i - rSm • unitVec (v i)) := by rw [hab, one_smul]
            _ = a • (q₁ - (z i - rSm • unitVec (v i))) +
                  b • (q₂ - (z i - rSm • unitVec (v i))) := by module
        rw [h1, inner_add_right, real_inner_smul_right, real_inner_smul_right]
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hq₁)
          (mul_nonpos_of_nonneg_of_nonpos hb hq₂)
      have hhalf_cl : IsClosed {q : E | ⟪unitVec (v i), q - (z i - rSm • unitVec (v i))⟫_ℝ ≤ 0} :=
        isClosed_le (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const
      have hnp : ⟪unitVec (v i), p - (z i - rSm • unitVec (v i))⟫_ℝ ≤ 0 :=
        closure_minimal (convexHull_min hhalf_X hhalf_cv) hhalf_cl hp
      have hnu : ⟪unitVec (v i), u⟫_ℝ ≤ rSm := by
        calc ⟪unitVec (v i), u⟫_ℝ ≤ ‖unitVec (v i)‖ * ‖u‖ := real_inner_le_norm _ _
          _ ≤ 1 * rSm := by
              rw [norm_unitVec (hv i)]; exact mul_le_mul_of_nonneg_left hu zero_le_one
          _ = rSm := one_mul rSm
      have hnn : ⟪unitVec (v i), unitVec (v i)⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, norm_unitVec (hv i)]; norm_num
      have htotal : ⟪unitVec (v i), (p + u) - z i⟫_ℝ ≤ 0 := by
        have h1 : (p + u) - z i = (p - (z i - rSm • unitVec (v i))) + u - rSm • unitVec (v i) := by
          abel
        rw [h1, inner_sub_right, inner_add_right, real_inner_smul_right, hnn, mul_one]
        linarith
      have hpos_v : 0 < ‖v i‖ := norm_pos_iff.2 (hv i)
      have hv_eq : v i = ‖v i‖ • unitVec (v i) := by
        rw [unitVec_def, smul_inv_smul₀ hpos_v.ne']
      rw [hv_eq, real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos hpos_v.le htotal
    · have hwk_int : w k ∈ deltaInterior (max 0 (δ k - rSm)) C₀ := by
        rw [mem_deltaInterior_iff, ← interpSlack_def]
        exact (Subset.trans (subset_iUnion _ k) subset_union_right).trans hX_sub
      exact mem_deltaInterior_sum_of_slack hrSm_nn (hδ k) hwk_int
        (by simpa only [interpSlack_def] using hC3 k)
  · push Not at hne_data
    have hι_empty : IsEmpty ι := hne_data.1
    have hκ_empty : IsEmpty κ := hne_data.2
    set C : Set E := Metric.closedBall (0 : E) rSm
    have hC_ne : C.Nonempty := ⟨0, Metric.mem_closedBall_self hrSm_nn⟩
    have hC_cl : IsClosed C := isClosed_closedBall
    have hC_cv : Convex ℝ C := convex_closedBall 0 rSm
    have hC_sc : IsStronglyConvexSet 0 C := isStronglyConvexSet_zero_iff.2 ⟨hC_ne, hC_cl, hC_cv⟩
    have hiff := (isSmoothSet_tfae hβ₀ hC_ne hC_cl hC_cv).out 1 3
    have hC_sm : IsSmoothSet β C :=
      hiff.2 ⟨{0}, Set.singleton_nonempty 0, isClosed_singleton, convex_singleton 0, by
        ext y
        simp only [Set.mem_add, mem_singleton_iff, mem_closedBall_zero_iff, exists_eq_left,
          zero_add, exists_eq_right, C, rSm]⟩
    have hC_diam : D = ⊤ ∨ (Bornology.IsBounded C ∧ Metric.diam C ≤ D.toReal) := by
      rcases hD_ge with rfl | hD'
      · exact Or.inl rfl
      · exact Or.inr ⟨isBounded_closedBall,
          (Metric.diam_le_of_subset_closedBall hrSm_nn Subset.rfl).trans hD'⟩
    rw [isSetInterpolable_def]
    exact ⟨C, by rw [inSetClass_def]; exact ⟨hC_sc, hC_sm, hC_diam⟩,
      fun i ↦ hι_empty.elim i, fun k ↦ hκ_empty.elim k⟩

/-- **Theorem 2 (`Thm:Interpolation_SuffWithSlack`, dimension-dependent Jung constant)**:
if `InterpConditions α β D z v x δ √((d + 1) / (2 d))` holds (`0 ≤ α ≤ β ≤ ∞`, `β > 0`,
`D = ⊤ ∨ 2 / β ≤ D`, and `α > 0 → Nonempty ι ∨ IsEmpty κ`), then the data is
`C_{α, β, D}`-interpolable. -/
theorem isSetInterpolable_of_interpConditions_jung [FiniteDimensional ℝ E] [Nontrivial E]
    {ι κ : Type*} {α β D : ℝ≥0∞} (hβ₀ : β ≠ 0) (hαβ : α ≤ β)
    {z v : ι → E} (hv : ∀ i, v i ≠ 0) {x : κ → E} {δ : κ → ℝ} (hδ : ∀ k, 0 ≤ δ k)
    (hD_ge : D = ⊤ ∨ 2 * β⁻¹.toReal ≤ D.toReal)
    (hι_or_κ : α = 0 ∨ Nonempty ι ∨ IsEmpty κ)
    (hInterp : InterpConditions α β D z v x δ
      (Real.sqrt (((Module.finrank ℝ E : ℝ) + 1) / (2 * (Module.finrank ℝ E : ℝ))))) :
    IsSetInterpolable α β D z v x δ := by
  have hd_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.2 Module.finrank_pos
  have hlam_pos : 0 < Real.sqrt (((Module.finrank ℝ E : ℝ) + 1) / (2 * (Module.finrank ℝ E : ℝ))) :=
    Real.sqrt_pos.2 (by positivity)
  have hlam_le_one :
      Real.sqrt (((Module.finrank ℝ E : ℝ) + 1) / (2 * (Module.finrank ℝ E : ℝ))) ≤ 1 := by
    refine Real.sqrt_le_one.2 ?_
    rw [div_le_one (by positivity)]
    have hd1 : (1 : ℝ) ≤ Module.finrank ℝ E := Nat.one_le_cast.2 Module.finrank_pos
    linarith
  by_cases hα₀ : α = 0
  · subst hα₀
    exact isSetInterpolable_of_zero_alpha hβ₀ hv hδ hD_ge
      (interpConditions_mono_lam hlam_le_one hD_ge hInterp)
  · exact isSetInterpolable_of_pos_alpha hα₀ hαβ hv hδ (hι_or_κ.resolve_left hα₀) hD_ge
      (Or.inr ⟨hlam_pos, le_rfl⟩) hInterp

/-- **Theorem 2 (`Thm:Interpolation_SuffWithSlack`, dimension-free `1 / √2` bound)**:
if `InterpConditions α β D z v x δ (1 / √2)` holds, then the data is `C_{α, β, D}`-interpolable. -/
theorem isSetInterpolable_of_interpConditions_inv_sqrt_two [FiniteDimensional ℝ E] [Nontrivial E]
    {ι κ : Type*} {α β D : ℝ≥0∞} (hβ₀ : β ≠ 0) (hαβ : α ≤ β)
    {z v : ι → E} (hv : ∀ i, v i ≠ 0) {x : κ → E} {δ : κ → ℝ} (hδ : ∀ k, 0 ≤ δ k)
    (hD_ge : D = ⊤ ∨ 2 * β⁻¹.toReal ≤ D.toReal)
    (hι_or_κ : α = 0 ∨ Nonempty ι ∨ IsEmpty κ)
    (hInterp : InterpConditions α β D z v x δ (1 / Real.sqrt 2)) :
    IsSetInterpolable α β D z v x δ := by
  have hd_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.2 Module.finrank_pos
  have hle : 1 / Real.sqrt 2 ≤
      Real.sqrt (((Module.finrank ℝ E : ℝ) + 1) / (2 * (Module.finrank ℝ E : ℝ))) := by
    rw [show 1 / Real.sqrt 2 = Real.sqrt (1 / 2) by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_div_iff₀ zero_lt_two (by positivity)]
    linarith
  exact isSetInterpolable_of_interpConditions_jung hβ₀ hαβ hv hδ hD_ge hι_or_κ
    (interpConditions_mono_lam hle hD_ge hInterp)

/-- **Theorem 3 (`Thm:Interpolation_NoSlack`)**:
if `α = 0` or `2 / α ≤ D` (i.e., `2 * α⁻¹ ≤ D` in `ℝ≥0∞`, covering `D = ⊤`, `α = ⊤`, and
`2 * α.toReal⁻¹ ≤ D.toReal`), then observation data is `C_{α, β, D}`-interpolable if and only if
`InterpConditions α β D z v x δ 1` holds. -/
theorem isSetInterpolable_iff_interpConditions_of_noSlack [FiniteDimensional ℝ E] [Nontrivial E]
    {ι κ : Type*} {α β D : ℝ≥0∞} (hβ₀ : β ≠ 0) (hαβ : α ≤ β)
    {z v : ι → E} (hv : ∀ i, v i ≠ 0) {x : κ → E} {δ : κ → ℝ} (hδ : ∀ k, 0 ≤ δ k)
    (hD_ge : D = ⊤ ∨ 2 * β⁻¹.toReal ≤ D.toReal)
    (hι_or_κ : α = 0 ∨ Nonempty ι ∨ IsEmpty κ)
    (hNoSlack : α = 0 ∨ 2 * α⁻¹ ≤ D) :
    IsSetInterpolable α β D z v x δ ↔ InterpConditions α β D z v x δ 1 := by
  refine ⟨interpConditions_of_isSetInterpolable hβ₀ hαβ hv hδ, fun hInterp ↦ ?_⟩
  rcases hNoSlack with rfl | h2α_le
  · exact isSetInterpolable_of_zero_alpha hβ₀ hv hδ hD_ge hInterp
  · by_cases hα₀ : α = 0
    · subst hα₀; exact isSetInterpolable_of_zero_alpha hβ₀ hv hδ hD_ge hInterp
    · exact isSetInterpolable_of_pos_alpha hα₀ hαβ hv hδ (hι_or_κ.resolve_left hα₀) hD_ge
        (Or.inl h2α_le) hInterp

end Sufficiency

section TightnessRemark

/-- Centered vertices of the regular `d`-simplex in `EuclideanSpace ℝ (Fin (d + 1))`
(`Rem:SCSlack`): `z_i` has coordinate `d / (d + 1)` at index `i` and `-1 / (d + 1)` elsewhere. -/
noncomputable def regularSimplexVertex (d : ℕ) (i : Fin (d + 1)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 fun j : Fin (d + 1) ↦
    if j = i then (d : ℝ) / ((d : ℝ) + 1) else -(1 : ℝ) / ((d : ℝ) + 1)

private lemma regularSimplexVertex_norm_sq {d : ℕ} (hd : 1 ≤ d) (i : Fin (d + 1)) :
    ‖regularSimplexVertex d i‖ ^ 2 = (d : ℝ) / ((d : ℝ) + 1) := by
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  rw [EuclideanSpace.norm_sq_eq]
  have hsum : ∑ j : Fin (d + 1), ‖(regularSimplexVertex d i).ofLp j‖ ^ 2 =
      ((d : ℝ) / ((d : ℝ) + 1)) ^ 2 + (d : ℝ) * (-(1 : ℝ) / ((d : ℝ) + 1)) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp only [regularSimplexVertex, ↓reduceIte, Real.norm_eq_abs, sq_abs]
    · have hcard : (Finset.univ.erase i).card = d := by simp
      calc ∑ j ∈ Finset.univ.erase i, ‖(regularSimplexVertex d i).ofLp j‖ ^ 2
          = ∑ _j ∈ Finset.univ.erase i, (-(1 : ℝ) / ((d : ℝ) + 1)) ^ 2 := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hne : j ≠ i := (Finset.mem_erase.1 hj).1
              simp only [regularSimplexVertex, hne, ↓reduceIte, Real.norm_eq_abs, sq_abs]
        _ = (d : ℝ) * (-(1 : ℝ) / ((d : ℝ) + 1)) ^ 2 := by
              rw [Finset.sum_const, hcard, nsmul_eq_mul]
  rw [hsum]
  field_simp [hd1.ne']

private lemma regularSimplexVertex_dist_sq {d : ℕ} {i j : Fin (d + 1)} (hij : i ≠ j) :
    ‖regularSimplexVertex d i - regularSimplexVertex d j‖ ^ 2 = 2 := by
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ k : Fin (d + 1),
      ‖(regularSimplexVertex d i - regularSimplexVertex d j).ofLp k‖ ^ 2 =
        if k = i then 1 else if k = j then 1 else 0 := fun k ↦ by
    change ‖(regularSimplexVertex d i).ofLp k - (regularSimplexVertex d j).ofLp k‖ ^ 2 = _
    by_cases hki : k = i
    · subst hki
      have hne : k ≠ j := hij
      simp only [regularSimplexVertex, ↓reduceIte, hne, Real.norm_eq_abs, sq_abs]
      have h1 : (d : ℝ) / ((d : ℝ) + 1) - -(1 : ℝ) / ((d : ℝ) + 1) = 1 := by
        field_simp [hd1.ne']; ring
      rw [h1, one_pow]
    · by_cases hkj : k = j
      · subst hkj
        simp only [regularSimplexVertex, hki, ↓reduceIte, Real.norm_eq_abs, sq_abs]
        have h1 : -(1 : ℝ) / ((d : ℝ) + 1) - (d : ℝ) / ((d : ℝ) + 1) = -1 := by
          field_simp [hd1.ne']; ring
        rw [h1]; norm_num
      · simp [regularSimplexVertex, hki, hkj]
  simp_rw [hterm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)]
  have hji : j ≠ i := hij.symm
  simp only [hji, ↓reduceIte]
  have hrest : ∑ x ∈ (Finset.univ.erase i).erase j,
      (if x = i then (1 : ℝ) else if x = j then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hxj : x ≠ j := (Finset.mem_erase.1 hx).1
    have hxi : x ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1
    simp [hxi, hxj]
  rw [hrest]; norm_num

/-- **Remark (`Rem:SCSlack`, tightness of the `√((d + 1) / (2 d))` gap)**:
for every `d ≥ 2`, take the `d + 1` vertices `z_i = regularSimplexVertex d i` of the centered
regular `d`-simplex in `EuclideanSpace ℝ (Fin (d + 1))` with outward unit normals
`v_i = unitVec (z_i)`, `κ = Empty`, `α = √((d + 1) / d)`, `β = ⊤`, and `D = √2`. Then:
1. `S ∈ Interp(α, ⊤, √2; 1)` (`InterpConditions` holds with `λ = 1`).
2. `closedBall 0 α⁻¹` is the unique `α`-strongly convex set interpolating `S`.
3. Consequently, `S` is **not** `C_{α, ⊤, √2}`-interpolable (confirming the `√((d + 1) / (2 d))`
   gap between `Thm:Interpolation_Necc` and `Thm:Interpolation_SuffWithSlack`). -/
theorem regularSimplex_interp_gap {d : ℕ} (hd : 2 ≤ d) :
    let z : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) := regularSimplexVertex d
    let v : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) := fun i ↦ unitVec (z i)
    let α : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (((d : ℝ) + 1) / (d : ℝ)))
    let D : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt 2)
    InterpConditions α ⊤ D z v Empty.elim Empty.elim 1 ∧
      (∀ C : Set (EuclideanSpace ℝ (Fin (d + 1))),
        IsStronglyConvexSet α C →
        (∀ i, z i ∈ C ∧ v i ∈ Optimization.normalCone C (z i)) →
        C = Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) α.toReal⁻¹) ∧
      ¬ IsSetInterpolable α ⊤ D z v Empty.elim Empty.elim := by
  intro z v α D
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hα_val_pos : 0 < Real.sqrt (((d : ℝ) + 1) / (d : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hα_toReal : α.toReal = Real.sqrt (((d : ℝ) + 1) / (d : ℝ)) :=
    ENNReal.toReal_ofReal hα_val_pos.le
  have hα₀ : α ≠ 0 := by
    intro h0; have := congrArg ENNReal.toReal h0; rw [hα_toReal, ENNReal.toReal_zero] at this
    linarith
  have hαt : α ≠ ⊤ := ENNReal.ofReal_ne_top
  have hr_eq : α.toReal⁻¹ = Real.sqrt ((d : ℝ) / ((d : ℝ) + 1)) := by
    rw [hα_toReal, ← Real.sqrt_inv, inv_div]
  have hr_pos : 0 < α.toReal⁻¹ := inv_pos.2 (hα_toReal ▸ hα_val_pos)
  have hz_norm : ∀ i : Fin (d + 1), ‖z i‖ = α.toReal⁻¹ := fun i ↦ by
    have hsq := regularSimplexVertex_norm_sq (by omega : 1 ≤ d) i
    rw [hr_eq, ← Real.sqrt_sq (norm_nonneg (z i)), hsq]
  have hz_ne : ∀ i : Fin (d + 1), z i ≠ 0 := fun i h0 ↦ by
    have := hz_norm i; rw [h0, norm_zero] at this; linarith
  have hv_norm : ∀ i : Fin (d + 1), ‖v i‖ = 1 := fun i ↦ norm_unitVec (hz_ne i)
  have hunit_v : ∀ i : Fin (d + 1), unitVec (v i) = v i := fun i ↦ by
    rw [unitVec_def, hv_norm i, inv_one, one_smul]
  have hzi_center : ∀ i : Fin (d + 1), z i - α.toReal⁻¹ • unitVec (v i) = 0 := fun i ↦ by
    rw [hunit_v i, show v i = ‖z i‖⁻¹ • z i from unitVec_def (z i), ← hz_norm i, smul_inv_smul₀
      (norm_pos_iff.2 (hz_ne i)).ne', sub_self]
  have hD_toReal : D.toReal = Real.sqrt 2 := ENNReal.toReal_ofReal (Real.sqrt_nonneg 2)
  have hPart1 : InterpConditions α ⊤ D z v Empty.elim Empty.elim 1 := by
    rw [interpConditions_def]
    refine ⟨Empty.elim, ?_⟩
    rw [interpConditionsWith_def]
    refine ⟨fun i j ↦ ?_, fun _ k ↦ Empty.elim k, fun k ↦ Empty.elim k, Or.inr ?_⟩
    · simp only [effGamma_top, hαt, ↓reduceIte, ENNReal.inv_top, ENNReal.toReal_zero,
        zero_smul, sub_zero]
      rw [← norm_sub_smul_le_iff_quad (hα_toReal ▸ hα_val_pos) (by rw [hunit_v i]; exact hv_norm i),
        hzi_center i, zero_sub, norm_neg, hz_norm j]
    · refine ⟨fun i j ↦ ?_, fun _ k ↦ Empty.elim k, fun k _ ↦ Empty.elim k⟩
      simp only [ENNReal.inv_top, ENNReal.toReal_zero, zero_smul, sub_zero, mul_zero,
        one_mul, hD_toReal]
      by_cases hij : i = j
      · subst hij; rw [sub_self, norm_zero]; exact Real.sqrt_nonneg 2
      · rw [← Real.sqrt_sq (norm_nonneg (z i - z j)), regularSimplexVertex_dist_sq hij]
  have hsum_z : ∑ i : Fin (d + 1), z i = 0 := by
    apply PiLp.ext
    intro k
    have hsum_coord : (∑ i : Fin (d + 1), z i).ofLp k = ∑ i : Fin (d + 1), (z i).ofLp k := by
      simp
    rw [hsum_coord]
    change (∑ i : Fin (d + 1),
      if k = i then (d : ℝ) / ((d : ℝ) + 1) else -(1 : ℝ) / ((d : ℝ) + 1)) = 0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    simp only [↓reduceIte]
    have hrest : ∑ i ∈ Finset.univ.erase k,
        (if k = i then (d : ℝ) / ((d : ℝ) + 1) else -(1 : ℝ) / ((d : ℝ) + 1)) =
        (d : ℝ) * (-(1 : ℝ) / ((d : ℝ) + 1)) := by
      have hcard : (Finset.univ.erase k).card = d := by simp
      calc ∑ i ∈ Finset.univ.erase k,
            (if k = i then (d : ℝ) / ((d : ℝ) + 1) else -(1 : ℝ) / ((d : ℝ) + 1))
          = ∑ _i ∈ Finset.univ.erase k, -(1 : ℝ) / ((d : ℝ) + 1) := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hne : k ≠ i := (Finset.mem_erase.1 hi).1.symm
              simp [hne]
        _ = (d : ℝ) * (-(1 : ℝ) / ((d : ℝ) + 1)) := by
              rw [Finset.sum_const, hcard, nsmul_eq_mul]
    rw [hrest]; field_simp [hd1_pos.ne']; ring
  have hunique_ball : ∀ y : EuclideanSpace ℝ (Fin (d + 1)),
      (∀ i : Fin (d + 1), ‖z i - y‖ ≤ α.toReal⁻¹) → y = 0 := by
    intro y hy
    have hsum_sq : ∑ i : Fin (d + 1), ‖z i - y‖ ^ 2 ≤ ((d : ℝ) + 1) * (α.toReal⁻¹) ^ 2 := by
      calc ∑ i : Fin (d + 1), ‖z i - y‖ ^ 2
          ≤ ∑ _i : Fin (d + 1), (α.toReal⁻¹) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hy i) 2
        _ = ((d : ℝ) + 1) * (α.toReal⁻¹) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_add, Nat.cast_one]
    have hsum_expand : ∑ i : Fin (d + 1), ‖z i - y‖ ^ 2 =
        ((d : ℝ) + 1) * (α.toReal⁻¹) ^ 2 + ((d : ℝ) + 1) * ‖y‖ ^ 2 := by
      have hterm : ∀ i : Fin (d + 1),
          ‖z i - y‖ ^ 2 = (α.toReal⁻¹) ^ 2 - 2 * ⟪z i, y⟫_ℝ + ‖y‖ ^ 2 := fun i ↦ by
        rw [norm_sub_sq_real, hz_norm i]
      calc ∑ i : Fin (d + 1), ‖z i - y‖ ^ 2
          = ∑ i : Fin (d + 1), ((α.toReal⁻¹) ^ 2 - 2 * ⟪z i, y⟫_ℝ + ‖y‖ ^ 2) :=
              Finset.sum_congr rfl fun i _ ↦ hterm i
        _ = (∑ _i : Fin (d + 1), (α.toReal⁻¹) ^ 2) - 2 * (∑ i : Fin (d + 1), ⟪z i, y⟫_ℝ) +
              (∑ _i : Fin (d + 1), ‖y‖ ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = ((d : ℝ) + 1) * (α.toReal⁻¹) ^ 2 + ((d : ℝ) + 1) * ‖y‖ ^ 2 := by
              rw [← sum_inner, hsum_z, inner_zero_left, mul_zero, sub_zero,
                Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hy0 : ‖y‖ ^ 2 ≤ 0 := by nlinarith
    exact norm_eq_zero.1 (by nlinarith [norm_nonneg y])
  have hPart2 : ∀ C : Set (EuclideanSpace ℝ (Fin (d + 1))),
      IsStronglyConvexSet α C →
      (∀ i, z i ∈ C ∧ v i ∈ Optimization.normalCone C (z i)) →
      C = Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) α.toReal⁻¹ := by
    intro C hC_sc hzv
    have hC_sc' := hC_sc
    rw [isStronglyConvexSet_iff_of_pos_ne_top hα₀ hαt] at hC_sc'
    rcases hC_sc' with ⟨hC_ne, hC_cl, hC_cv, hC_ball⟩
    have hz0_front : z 0 ∈ frontier C := by
      refine ⟨hC_cl.closure_eq.symm ▸ (hzv 0).1, fun hint ↦ ?_⟩
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
      have hp : z 0 + (ε / 2) • v 0 ∈ C := hball <| by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (half_pos hε).le, hv_norm 0, mul_one]
        exact half_lt_self hε
      have hineq := (hzv 0).2.2 _ hp
      rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hv_norm 0] at hineq
      linarith
    have hC_sub : C ⊆ Metric.closedBall 0 α.toReal⁻¹ := by
      have h := hC_ball (z 0) hz0_front (v 0) (hzv 0).2 (hv_norm 0)
      have h0 : z 0 - α.toReal⁻¹ • v 0 = 0 := by rw [← hunit_v 0]; exact hzi_center 0
      rwa [h0] at h
    have hC_proper : C ≠ Set.univ := by
      intro huniv
      have hmem : ((α.toReal⁻¹ + 1) • v 0) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1)))
          α.toReal⁻¹ := hC_sub (huniv ▸ trivial)
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
        hv_norm 0, mul_one] at hmem
      linarith
    obtain ⟨C₀, hC₀_ne, -, -, hC₀_eq⟩ :=
      (isStronglyConvexSet_iff_exists_add_eq_closedBall hα₀ hαt hC_ne hC_cl hC_cv hC_proper).1 hC_sc
    have hC₀_zero : C₀ = {0} := by
      refine Subset.antisymm (fun c hc ↦ ?_) ?_
      · have hneg : -c = 0 := hunique_ball (-c) fun i ↦ by
          have hm : c + z i ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) α.toReal⁻¹ :=
            hC₀_eq ▸ ⟨c, hc, z i, (hzv i).1, rfl⟩
          rw [mem_closedBall_zero_iff] at hm
          rw [sub_neg_eq_add, add_comm (z i) c]
          exact hm
        rw [mem_singleton_iff]; exact neg_eq_zero.1 hneg
      · obtain ⟨c₀, hc₀⟩ := hC₀_ne
        have hneg : -c₀ = 0 := hunique_ball (-c₀) fun i ↦ by
          have hm : c₀ + z i ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) α.toReal⁻¹ :=
            hC₀_eq ▸ ⟨c₀, hc₀, z i, (hzv i).1, rfl⟩
          rw [mem_closedBall_zero_iff] at hm
          rw [sub_neg_eq_add, add_comm (z i) c₀]
          exact hm
        rw [neg_eq_zero.1 hneg] at hc₀
        exact Set.singleton_subset_iff.2 hc₀
    rw [hC₀_zero] at hC₀_eq
    have hEq : ({0} : Set (EuclideanSpace ℝ (Fin (d + 1)))) + C = C := by ext y; simp
    exact hEq.symm.trans hC₀_eq
  refine ⟨hPart1, hPart2, fun hInt ↦ ?_⟩
  rw [isSetInterpolable_iff] at hInt
  obtain ⟨C, hC_cls, hzv, -⟩ := hInt
  rw [inSetClass_iff] at hC_cls
  have hC_eq : C = Metric.closedBall 0 α.toReal⁻¹ := hPart2 C hC_cls.1 hzv
  rcases hC_cls.2.2 with hD_top | ⟨hC_bdd, hC_diam⟩
  · exact ENNReal.ofReal_ne_top hD_top
  · have hpos : z 0 ∈ C := (hzv 0).1
    have hneg : -z 0 ∈ C := by
      rw [hC_eq, mem_closedBall_zero_iff, norm_neg, hz_norm 0]
    have hdist := Metric.dist_le_diam_of_mem hC_bdd hpos hneg
    rw [dist_eq_norm, sub_neg_eq_add, show z 0 + z 0 = (2 : ℝ) • z 0 by module, norm_smul,
      Real.norm_of_nonneg (by norm_num), hz_norm 0] at hdist
    rw [hD_toReal] at hC_diam
    have hle : 2 * Real.sqrt ((d : ℝ) / ((d : ℝ) + 1)) ≤ Real.sqrt 2 := by
      rw [← hr_eq]; exact hdist.trans hC_diam
    have hsq : (2 * Real.sqrt ((d : ℝ) / ((d : ℝ) + 1))) ^ 2 ≤ (Real.sqrt 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle 2
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)] at hsq
    have hmul : 4 * (d : ℝ) ≤ 2 * ((d : ℝ) + 1) := by
      have h1 : (2 : ℝ) ^ 2 * ((d : ℝ) / ((d : ℝ) + 1)) ≤ 2 := hsq
      rw [show (2 : ℝ) ^ 2 * ((d : ℝ) / ((d : ℝ) + 1)) = (4 * (d : ℝ)) / ((d : ℝ) + 1) by ring,
        div_le_iff₀ hd1_pos] at h1
      linarith
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.2 hd
    linarith

end TightnessRemark

section Corollaries

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Corollary 1 (`Cor:Interp-SC`)**:
strongly convex set interpolation (`β = ∞`, `0 < α < ∞`) with no auxiliary variables `w_k`.
Necessity holds for `λ = 1`, and sufficiency holds for `λ = 1 / √2` (when `Nonempty ι ∨ IsEmpty κ`).
-/
theorem cor_interp_sc [FiniteDimensional ℝ E] [Nontrivial E]
    {ι κ : Type*} {α D : ℝ≥0∞} (hα₀ : α ≠ 0) (hαt : α ≠ ⊤)
    {z v : ι → E} (hv : ∀ i, v i ≠ 0) {x : κ → E} {δ : κ → ℝ} (hδ : ∀ k, 0 ≤ δ k) :
    (IsSetInterpolable α ⊤ D z v x δ →
      (∀ i j : ι, ‖z i - α.toReal⁻¹ • unitVec (v i) - z j‖ ≤ α.toReal⁻¹) ∧
      (∀ (i : ι) (k : κ), ‖z i - α.toReal⁻¹ • unitVec (v i) - x k‖ ≤ α.toReal⁻¹ - δ k) ∧
      (D = ⊤ ∨
        ((∀ i j : ι, ‖z i - z j‖ ≤ D.toReal) ∧
         (∀ (i : ι) (k : κ), ‖z i - x k‖ ≤ D.toReal - δ k) ∧
         (∀ k l : κ, ‖x k - x l‖ ≤ D.toReal - δ k - δ l)))) ∧
    ((Nonempty ι ∨ IsEmpty κ) →
      (∀ i j : ι, ‖z i - α.toReal⁻¹ • unitVec (v i) - z j‖ ≤ α.toReal⁻¹) →
      (∀ (i : ι) (k : κ), ‖z i - α.toReal⁻¹ • unitVec (v i) - x k‖ ≤ α.toReal⁻¹ - δ k) →
      (D = ⊤ ∨
        ((∀ i j : ι, ‖z i - z j‖ ≤ (1 / Real.sqrt 2) * D.toReal) ∧
         (∀ (i : ι) (k : κ), ‖z i - x k‖ ≤ (1 / Real.sqrt 2) * D.toReal - δ k) ∧
         (∀ k l : κ, ‖x k - x l‖ ≤ (1 / Real.sqrt 2) * D.toReal - δ k - δ l))) →
      IsSetInterpolable α ⊤ D z v x δ) := by
  have hαpos : 0 < α.toReal := ENNReal.toReal_pos hα₀ hαt
  have hsk : ∀ k : κ, interpSlack ⊤ (δ k) = δ k := fun k ↦ by
    rw [interpSlack_top, max_eq_right (hδ k)]
  constructor
  · intro hInt
    have hC := interpConditions_of_isSetInterpolable ENNReal.top_ne_zero le_top hv hδ hInt
    rw [interpConditions_def] at hC
    obtain ⟨w, hw⟩ := hC
    rw [interpConditionsWith_def] at hw
    rcases hw with ⟨h1, h2, h3, h456⟩
    have hwx : ∀ k : κ, w k = x k := fun k ↦ by
      have hk := h3 k
      rw [ENNReal.inv_top, ENNReal.toReal_zero, hsk k] at hk
      have h0 : ‖x k - w k‖ ≤ 0 := by linarith
      exact (sub_eq_zero.1 (norm_le_zero_iff.1 h0)).symm
    refine ⟨fun i j ↦ ?_, fun i k ↦ ?_, ?_⟩
    · have hij := h1 i j
      simp only [effGamma_top, hαt, ↓reduceIte, ENNReal.inv_top, ENNReal.toReal_zero,
        zero_smul, sub_zero] at hij
      exact (norm_sub_smul_le_iff_quad hαpos (norm_unitVec (hv i))).2 hij
    · have hik := h2 i k
      simp only [effGamma_top, hαt, hα₀, false_or, ↓reduceIte, ENNReal.inv_top, ENNReal.toReal_zero,
        zero_smul, sub_zero, hsk k, hwx k, ENNReal.toReal_inv] at hik
      exact (norm_sub_smul_le_sub_iff_quad hαpos hik.1 (norm_unitVec (hv i))).2 hik.2
    · rcases h456 with rfl | ⟨h4, h5, h6⟩
      · exact Or.inl rfl
      · right
        refine ⟨fun i j ↦ ?_, fun i k ↦ ?_, fun k l ↦ ?_⟩
        · simpa only [ENNReal.inv_top, ENNReal.toReal_zero, zero_smul, sub_zero, mul_zero,
            one_mul] using h4 i j
        · simpa only [ENNReal.inv_top, ENNReal.toReal_zero, zero_smul, sub_zero, mul_zero,
            one_mul, hwx k, hsk k] using h5 i k
        · simpa only [ENNReal.inv_top, ENNReal.toReal_zero, mul_zero, sub_zero, one_mul,
            hwx k, hwx l, hsk k, hsk l] using h6 k l
  · intro hι_κ h1 h2 h456
    have hD_ge : D = ⊤ ∨ 2 * (⊤ : ℝ≥0∞)⁻¹.toReal ≤ D.toReal := by
      simp [ENNReal.toReal_nonneg]
    refine isSetInterpolable_of_interpConditions_inv_sqrt_two ENNReal.top_ne_zero le_top hv hδ
      hD_ge (Or.inr hι_κ) ?_
    rw [interpConditions_def]
    refine ⟨x, ?_⟩
    rw [interpConditionsWith_def]
    refine ⟨fun i j ↦ ?_, fun i k ↦ ?_, fun k ↦ ?_, ?_⟩
    · simp only [effGamma_top, hαt, ↓reduceIte, ENNReal.inv_top, ENNReal.toReal_zero,
        zero_smul, sub_zero]
      exact (norm_sub_smul_le_iff_quad hαpos (norm_unitVec (hv i))).1 (h1 i j)
    · simp only [effGamma_top, hαt, ↓reduceIte, ENNReal.inv_top, ENNReal.toReal_zero,
        zero_smul, sub_zero, hsk k, ENNReal.toReal_inv]
      have hle : δ k ≤ α.toReal⁻¹ := by
        linarith [h2 i k, norm_nonneg (z i - α.toReal⁻¹ • unitVec (v i) - x k)]
      exact ⟨Or.inr hle, (norm_sub_smul_le_sub_iff_quad hαpos hle (norm_unitVec (hv i))).1 (h2 i k)⟩
    · simp [hsk k]
    · rcases h456 with rfl | ⟨h4, h5, h6⟩
      · exact Or.inl rfl
      · right
        refine ⟨fun i j ↦ ?_, fun i k ↦ ?_, fun k l ↦ ?_⟩
        · simpa only [ENNReal.inv_top, ENNReal.toReal_zero, zero_smul, sub_zero, mul_zero] using
            h4 i j
        · simpa only [ENNReal.inv_top, ENNReal.toReal_zero, zero_smul, sub_zero, mul_zero,
            hsk k] using h5 i k
        · simpa only [ENNReal.inv_top, ENNReal.toReal_zero, mul_zero, sub_zero,
            hsk k, hsk l] using h6 k l

/-- **Corollary 2 (`Cor:Interp-Smooth`)**:
`β`-smooth convex set interpolation (`α = 0`, `0 < β ≤ ∞`, `λ = 1`). -/
theorem cor_interp_smooth [FiniteDimensional ℝ E] [Nontrivial E]
    {ι κ : Type*} {β D : ℝ≥0∞} (hβ₀ : β ≠ 0)
    {z v : ι → E} (hv : ∀ i, v i ≠ 0) {x : κ → E} {δ : κ → ℝ} (hδ : ∀ k, 0 ≤ δ k)
    (hD_ge : D = ⊤ ∨ 2 * β⁻¹.toReal ≤ D.toReal) :
    IsSetInterpolable 0 β D z v x δ ↔
      ∃ w : κ → E,
        (∀ i j : ι,
          ⟪unitVec (v i), (z j - β⁻¹.toReal • unitVec (v j)) -
            (z i - β⁻¹.toReal • unitVec (v i))⟫_ℝ ≤ 0) ∧
        (∀ (i : ι) (k : κ),
          ⟪unitVec (v i), (w k + interpSlack β (δ k) • unitVec (v i)) -
            (z i - β⁻¹.toReal • unitVec (v i))⟫_ℝ ≤ 0) ∧
        (∀ k : κ, ‖x k - w k‖ ≤ β⁻¹.toReal - δ k + interpSlack β (δ k)) ∧
        (D = ⊤ ∨
          ((∀ i j : ι,
              ‖(z i - β⁻¹.toReal • unitVec (v i)) - (z j - β⁻¹.toReal • unitVec (v j))‖ ≤
                D.toReal - 2 * β⁻¹.toReal) ∧
           (∀ (i : ι) (k : κ),
              ‖(z i - β⁻¹.toReal • unitVec (v i)) - w k‖ ≤
                D.toReal - 2 * β⁻¹.toReal - interpSlack β (δ k)) ∧
           (∀ k l : κ,
              ‖w k - w l‖ ≤
                D.toReal - 2 * β⁻¹.toReal - interpSlack β (δ k) - interpSlack β (δ l)))) := by
  rw [isSetInterpolable_iff_interpConditions_of_noSlack hβ₀ (zero_le (a := β)) hv hδ hD_ge
    (Or.inl rfl) (Or.inl rfl), interpConditions_def]
  have hγ0 : effGamma 0 β = 0 := effGamma_zero hβ₀
  refine exists_congr fun w ↦ ?_
  simp only [interpConditionsWith_def, hγ0, ENNReal.zero_ne_top, ↓reduceIte, ENNReal.toReal_zero,
    zero_div, zero_mul, add_zero, true_or, true_and, one_mul]

/-- **Corollary 3 (`Cor:ConvexInterp`)**:
general convex set interpolation (`α = 0`, `β = ∞`, `λ = 1`) with no auxiliary variables `w_k`. -/
theorem cor_interp_convex [FiniteDimensional ℝ E] [Nontrivial E]
    {ι κ : Type*} {D : ℝ≥0∞}
    {z v : ι → E} (hv : ∀ i, v i ≠ 0) {x : κ → E} {δ : κ → ℝ} (hδ : ∀ k, 0 ≤ δ k) :
    IsSetInterpolable 0 ⊤ D z v x δ ↔
      (∀ i j : ι, ⟪unitVec (v i), z j - z i⟫_ℝ ≤ 0) ∧
      (∀ (i : ι) (k : κ), ⟪unitVec (v i), (x k + δ k • unitVec (v i)) - z i⟫_ℝ ≤ 0) ∧
      (D = ⊤ ∨
        ((∀ i j : ι, ‖z i - z j‖ ≤ D.toReal) ∧
         (∀ (i : ι) (k : κ), ‖z i - x k‖ ≤ D.toReal - δ k) ∧
         (∀ k l : κ, ‖x k - x l‖ ≤ D.toReal - δ k - δ l))) := by
  have hD_ge : D = ⊤ ∨ 2 * (⊤ : ℝ≥0∞)⁻¹.toReal ≤ D.toReal := by simp [ENNReal.toReal_nonneg]
  have hsk : ∀ k : κ, interpSlack ⊤ (δ k) = δ k := fun k ↦ by
    rw [interpSlack_top, max_eq_right (hδ k)]
  rw [cor_interp_smooth ENNReal.top_ne_zero hv hδ hD_ge]
  constructor
  · rintro ⟨w, h1, h2, h3, h456⟩
    have hwx : ∀ k : κ, w k = x k := fun k ↦ by
      have hk := h3 k
      rw [ENNReal.inv_top, ENNReal.toReal_zero, hsk k] at hk
      exact (sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))).symm
    refine ⟨fun i j ↦ by simpa using h1 i j,
      fun i k ↦ by simpa [hwx k, hsk k] using h2 i k, ?_⟩
    rcases h456 with rfl | ⟨h4, h5, h6⟩
    · exact Or.inl rfl
    · right
      exact ⟨fun i j ↦ by simpa using h4 i j,
        fun i k ↦ by simpa [hwx k, hsk k] using h5 i k,
        fun k l ↦ by simpa [hwx k, hwx l, hsk k, hsk l] using h6 k l⟩
  · rintro ⟨h1, h2, h456⟩
    refine ⟨x, fun i j ↦ by simpa using h1 i j,
      fun i k ↦ by simpa [hsk k] using h2 i k,
      fun k ↦ by simp [hsk k], ?_⟩
    rcases h456 with rfl | ⟨h4, h5, h6⟩
    · exact Or.inl rfl
    · right
      exact ⟨fun i j ↦ by simpa using h4 i j,
        fun i k ↦ by simpa [hsk k] using h5 i k,
        fun k l ↦ by simpa [hsk k, hsk l] using h6 k l⟩

end Corollaries

end Papers.arxiv_2410_14811
