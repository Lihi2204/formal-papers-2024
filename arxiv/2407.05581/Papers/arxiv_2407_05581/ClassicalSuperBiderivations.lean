module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liu Shiyuan, Liu Dong, Zhao Yueqiang,
   "Symmetric Biderivations on Complex Semisimple Lie Algebras", arXiv:2407.05581,
   https://arxiv.org/abs/2407.05581v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05581.ClassicalSuperStructure
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.Algebra.Lie.Submodule.Decomposition
import TauCeti.Algebra.Lie.Weights.Central

/-!
# Symmetric Super-Biderivations on Classical Simple Lie Superalgebras (`arXiv:2407.05581` §4.6)

Formalizes the Corollary of Section 4.6 of Shiyuan Liu, Dong Liu, and Yueqiang Zhao,
*Symmetric Biderivations on Complex Semisimple Lie Algebras*, `arXiv:2407.05581`
(`main.tex`, lines 797–801), proving that every super-symmetric
biderivation on a finite-dimensional complex classical simple Lie superalgebra is zero.

Building on `Papers.arxiv_2407_05581.ClassicalSuperStructure`, we show that every nonzero
central-weight piece of `Z_{ℒ 1}([ℒ 0, ℒ 0])` vanishes, yielding `Z_{ℒ 1}([ℒ 0, ℒ 0]) = ⊥`, so
the main theorem of Section 4.6 (`symmetric_superBiderivation_eq_zero`) applies.

## Main declarations

- `Papers.arxiv_2407_05581.maxTrivSubmodule_derivedSeries_even_odd_eq_bot`: vanishing of the
  odd invariants `Z_{ℒ 1}([ℒ 0, ℒ 0]) = ⊥` for finite-dimensional complex classical simple Lie
  superalgebras.
- `Papers.arxiv_2407_05581.symmetric_superBiderivation_classicalSimple_eq_zero`: Corollary of
  Section 4.6 (`main.tex` lines 799–801).

## Source correspondence

- Section 4.6 (`main.tex`, lines 797–801):
  - Verification of odd-invariant hypothesis: `maxTrivSubmodule_derivedSeries_even_odd_eq_bot`
  - Corollary: `symmetric_superBiderivation_classicalSimple_eq_zero`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_05581

open LieAlgebra LieModule TauCeti Superalgebra

open scoped Papers.arxiv_2407_05581

/-! ### Vanishing of odd invariants under `[ℒ 0, ℒ 0]` -/

section KacInvariants

private theorem bracket_Z_Z_mem_center {L : Type*} [AddCommGroup L] [Module ℂ L]
    [FiniteDimensional ℂ L] (ℒ : ZMod 2 → Submodule ℂ L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra ℂ ℒ] [LieAlgebra.HasCentralRadical ℂ ↥(ℒ 0)]
    {u v : ↥(ℒ 1)} (hu : u ∈ oddMaxTrivFull ℒ) (hv : v ∈ oddMaxTrivFull ℒ) :
    ∃ c ∈ LieAlgebra.center ℂ ↥(ℒ 0), LieSuperalgebra.bracket ℒ u.1 v.1 = c.1 := by
  have hmem0 : LieSuperalgebra.bracket ℒ u.1 v.1 ∈ ℒ 0 := by
    simpa only [show (1 : ZMod 2) + 1 = 0 by decide] using
      LieSuperalgebra.bracket_mem_grading u.2 v.2
  refine ⟨⟨LieSuperalgebra.bracket ℒ u.1 v.1, hmem0⟩, ?_, rfl⟩
  refine mem_center_of_forall_derivedSeries_lie_eq_zero ℒ fun y hy ↦ Subtype.ext ?_
  have hjac := LieSuperalgebra.bracket_jacobi v.1 (ℒ := ℒ) y.2 u.2
  have hyu : LieSuperalgebra.bracket ℒ y.1 u.1 = 0 :=
    congrArg Subtype.val ((mem_oddMaxTrivFull_iff.mp hu) ⟨y, hy⟩)
  have hyv : LieSuperalgebra.bracket ℒ y.1 v.1 = 0 :=
    congrArg Subtype.val ((mem_oddMaxTrivFull_iff.mp hv) ⟨y, hy⟩)
  rw [hyu, hyv, map_zero, show LieSuperalgebra.bracket ℒ u.1 0 = 0 from map_zero _,
    smul_zero, add_zero] at hjac
  exact hjac

private theorem bracket_eq_zero_of_centralWeight_add_ne_zero {L : Type*} [AddCommGroup L]
    [Module ℂ L] (ℒ : ZMod 2 → Submodule ℂ L) [DirectSum.Decomposition ℒ] [LieSuperalgebra ℂ ℒ]
    (α β : Module.Dual ℂ (LieAlgebra.center ℂ ↥(ℒ 0))) (hαβ : α + β ≠ 0) {u v : ↥(ℒ 1)}
    (hu : ∀ c : LieAlgebra.center ℂ ↥(ℒ 0), ⁅(c : ↥(ℒ 0)), u⁆ = α c • u)
    (hv : ∀ c : LieAlgebra.center ℂ ↥(ℒ 0), ⁅(c : ↥(ℒ 0)), v⁆ = β c • v) :
    LieSuperalgebra.bracket ℒ u.1 v.1 = 0 := by
  have hmem0 : LieSuperalgebra.bracket ℒ u.1 v.1 ∈ ℒ 0 := by
    simpa only [show (1 : ZMod 2) + 1 = 0 by decide] using
      LieSuperalgebra.bracket_mem_grading u.2 v.2
  have hne : ∃ c : LieAlgebra.center ℂ ↥(ℒ 0), α c + β c ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hαβ (LinearMap.ext fun c ↦ hcon c)
  obtain ⟨c, hc⟩ := hne
  let h₀ : ↥(ℒ 0) := ⟨LieSuperalgebra.bracket ℒ u.1 v.1, hmem0⟩
  have hc_comm : LieSuperalgebra.bracket ℒ c.1.1 h₀.1 = 0 := by
    change (⁅c.1, h₀⁆ : ↥(ℒ 0)).1 = 0
    rw [← lie_skew]
    simp [(LieModule.mem_maxTrivSubmodule ℂ ↥(ℒ 0) ↥(ℒ 0) c).mp c.2 h₀]
  have hjac := LieSuperalgebra.bracket_jacobi v.1 (ℒ := ℒ) c.1.2 u.2
  have hcu : LieSuperalgebra.bracket ℒ c.1.1 u.1 = α c • u.1 := congrArg Subtype.val (hu c)
  have hcv : LieSuperalgebra.bracket ℒ c.1.1 v.1 = β c • v.1 := congrArg Subtype.val (hv c)
  rw [show LieSuperalgebra.bracket ℒ c.1.1 (LieSuperalgebra.bracket ℒ u.1 v.1) = 0 from hc_comm,
    hcu, hcv, koszulSign_zero_left, one_smul, map_smul, LinearMap.smul_apply, map_smul,
    ← add_smul] at hjac
  have hinv := congrArg (fun a : L ↦ (α c + β c)⁻¹ • a) hjac.symm
  simpa [smul_smul, inv_mul_cancel₀ hc] using hinv

private theorem odd_alpha_bracket_neg_alpha_eq_zero {L : Type*} [AddCommGroup L] [Module ℂ L]
    [FiniteDimensional ℂ L] (ℒ : ZMod 2 → Submodule ℂ L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra ℂ ℒ] [IsClassicalSimpleLieSuperalgebra ℂ ℒ]
    {W_full : LieSubmodule ℂ ↥(ℒ 0) ↥(ℒ 1)} (hcompl : IsCompl (oddMaxTrivFull ℒ) W_full)
    (kZ : ℕ) (U₀ : Fin kZ → LieSubmodule ℂ ↥(ℒ 0) (oddMaxTrivFull ℒ))
    (hU₀_int : DirectSum.IsInternal (fun i ↦ (U₀ i).toSubmodule))
    (ξ : Fin kZ → Module.Dual ℂ (LieAlgebra.center ℂ ↥(ℒ 0)))
    (hU₀_wt : ∀ i, ∀ x ∈ U₀ i, (x : ↥(ℒ 1)) ∈ centralWeightSub ℒ (oddMaxTrivFull ℒ) (ξ i))
    (α : Module.Dual ℂ (LieAlgebra.center ℂ ↥(ℒ 0))) (hα : α ≠ 0) :
    ∀ u ∈ centralWeightSub ℒ (oddMaxTrivFull ℒ) α,
      ∀ v ∈ centralWeightSub ℒ (oddMaxTrivFull ℒ) (-α),
      LieSuperalgebra.bracket ℒ u.1 v.1 = 0 := by
  have _instRed : LieAlgebra.HasCentralRadical ℂ ↥(ℒ 0) :=
    hasCentralRadical_even_of_isClassicalSimple ℒ
  have h_self_zero {u : ↥(ℒ 1)} (hu : u ∈ centralWeightSub ℒ (oddMaxTrivFull ℒ) α) :
      LieSuperalgebra.bracket ℒ u.1 u.1 = 0 := by
    have h2α : α + α ≠ 0 := by
      intro h0
      apply hα
      ext c
      have := LinearMap.congr_fun h0 c
      simp only [LinearMap.add_apply, LinearMap.zero_apply] at this
      have h2 : (2 : ℂ) * α c = 0 := by linear_combination this
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    have huw := (mem_centralWeightSub_iff.mp hu).2
    exact bracket_eq_zero_of_centralWeight_add_ne_zero ℒ α α h2α huw huw
  have h_dual_vanish {u v : ↥(ℒ 1)} (hu : u ∈ centralWeightSub ℒ (oddMaxTrivFull ℒ) α)
      (_hv : v ∈ centralWeightSub ℒ (oddMaxTrivFull ℒ) (-α)) :
      ∀ {h₀ : ↥(ℒ 0)} (hh₀ : h₀ ∈ LieAlgebra.center ℂ ↥(ℒ 0)),
        LieSuperalgebra.bracket ℒ u.1 v.1 = h₀.1 → α ⟨h₀, hh₀⟩ • u.1 = 0 := by
    intro h₀ hh₀ hbr
    have hcyc := LieSuperalgebra.bracket_jacobi_cyclic ℒ u.2 v.2 u.2
    have hvu : LieSuperalgebra.bracket ℒ v.1 u.1 = LieSuperalgebra.bracket ℒ u.1 v.1 := by
      rw [LieSuperalgebra.bracket_skew v.2 u.2, koszulSign_one_one, Units.smul_def]
      simp
    rw [h_self_zero hu, map_zero, smul_zero, hvu, koszulSign_one_one, Units.smul_def] at hcyc
    simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, add_zero] at hcyc
    have h2 : (2 : ℂ) • LieSuperalgebra.bracket ℒ u.1 (LieSuperalgebra.bracket ℒ u.1 v.1) = 0 := by
      rw [two_smul]
      exact neg_eq_zero.mp (by simpa [neg_add_rev] using hcyc)
    have h1 : LieSuperalgebra.bracket ℒ u.1 (LieSuperalgebra.bracket ℒ u.1 v.1) = 0 := by
      have h2' := congrArg (fun a : L ↦ (2 : ℂ)⁻¹ • a) h2
      simpa [smul_smul] using h2'
    rw [hbr, LieSuperalgebra.bracket_skew_of_mem_zero_right ℒ u.1 h₀.2] at h1
    have hact : LieSuperalgebra.bracket ℒ h₀.1 u.1 = α ⟨h₀, hh₀⟩ • u.1 :=
      congrArg Subtype.val ((mem_centralWeightSub_iff.mp hu).2 ⟨h₀, hh₀⟩)
    rw [hact, neg_eq_zero] at h1
    exact h1
  intro u hu v hv
  have huZ := (mem_centralWeightSub_iff.mp hu).1
  have huW := (mem_centralWeightSub_iff.mp hu).2
  have hvZ := (mem_centralWeightSub_iff.mp hv).1
  have hvW := (mem_centralWeightSub_iff.mp hv).2
  obtain ⟨h₀, hh₀, hbr⟩ := bracket_Z_Z_mem_center ℒ huZ hvZ
  have hcent : LieSuperalgebra.bracket ℒ u.1 v.1 ∈ LieSuperalgebra.centerSubmodule ℒ := by
    rw [LieSuperalgebra.mem_centerSubmodule_iff]
    intro y
    rw [← proj_zero_add_proj_one ℒ y, map_add]
    have hy0 : LieSuperalgebra.bracket ℒ (LieSuperalgebra.bracket ℒ u.1 v.1) (proj ℒ 0 y) = 0 := by
      rw [hbr, LieSuperalgebra.bracket_skew_of_mem_zero_right ℒ _ (proj_mem ℒ 0 y)]
      exact neg_eq_zero.mpr (congrArg Subtype.val
        ((LieModule.mem_maxTrivSubmodule ℂ ↥(ℒ 0) ↥(ℒ 0) h₀).mp hh₀
          ⟨proj ℒ 0 y, proj_mem ℒ 0 y⟩))
    let y₁ : ↥(ℒ 1) := ⟨proj ℒ 1 y, proj_mem ℒ 1 y⟩
    have hy_decomp : y₁ ∈ oddMaxTrivFull ℒ ⊔ W_full := by rw [hcompl.sup_eq_top]; trivial
    obtain ⟨yZ, hyZ, yW, hyW, hy_eq⟩ := (LieSubmodule.mem_sup _ _ _).mp hy_decomp
    have h_on_Z : ∀ z ∈ oddMaxTrivFull ℒ,
        LieSuperalgebra.bracket ℒ (LieSuperalgebra.bracket ℒ u.1 v.1) z.1 = 0 := by
      intro z hz
      let zsub : oddMaxTrivFull ℒ := ⟨z, hz⟩
      have hz_sum := (DirectSum.IsInternal.sum_lieModuleProjection_apply hU₀_int zsub).symm
      have hz_val : z = ∑ i : Fin kZ, ((hU₀_int.lieModuleProjection i zsub).1 : ↥(ℒ 1)) := by
        simpa using congrArg Subtype.val hz_sum
      rw [show z.1 = ∑ i : Fin kZ, ((hU₀_int.lieModuleProjection i zsub).1 : ↥(ℒ 1)).1 by
        simpa [Submodule.coe_sum] using congrArg Subtype.val hz_val]
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hm : hU₀_int.lieModuleProjection i zsub ∈ U₀ i := by
        rw [← DirectSum.IsInternal.lieModuleProjection_range hU₀_int i]
        exact ⟨zsub, rfl⟩
      let wi : ↥(ℒ 1) := (hU₀_int.lieModuleProjection i zsub).1
      have hwi : wi ∈ centralWeightSub ℒ (oddMaxTrivFull ℒ) (ξ i) := hU₀_wt i _ hm
      have hwiZ := (mem_centralWeightSub_iff.mp hwi).1
      have hwiW := (mem_centralWeightSub_iff.mp hwi).2
      have hcyc := LieSuperalgebra.bracket_jacobi_cyclic ℒ u.2 v.2 wi.2
      have hwu : LieSuperalgebra.bracket ℒ wi.1 u.1 = LieSuperalgebra.bracket ℒ u.1 wi.1 := by
        rw [LieSuperalgebra.bracket_skew wi.2 u.2, koszulSign_one_one, Units.smul_def]
        simp
      have huvw : LieSuperalgebra.bracket ℒ u.1 (LieSuperalgebra.bracket ℒ v.1 wi.1) = 0 := by
        by_cases hξ : ξ i = α
        · have hwi' : wi ∈ centralWeightSub ℒ (oddMaxTrivFull ℒ) α := hξ ▸ hwi
          obtain ⟨c₁, hc₁, hbr₁⟩ := bracket_Z_Z_mem_center ℒ hwiZ hvZ
          have hvan := h_dual_vanish hwi' hv hc₁ hbr₁
          have hvw_eq : LieSuperalgebra.bracket ℒ v.1 wi.1 = c₁.1 := by
            rw [← hbr₁, LieSuperalgebra.bracket_skew v.2 wi.2, koszulSign_one_one, Units.smul_def]
            simp
          rw [hvw_eq, LieSuperalgebra.bracket_skew_of_mem_zero_right ℒ u.1 c₁.2]
          have hact : LieSuperalgebra.bracket ℒ c₁.1 u.1 = α ⟨c₁, hc₁⟩ • u.1 :=
            congrArg Subtype.val (huW ⟨c₁, hc₁⟩)
          rw [hact]
          by_cases hu0 : u.1 = 0
          · simp [hu0]
          · have hαc₁ : α ⟨c₁, hc₁⟩ = 0 := by
              by_contra hne
              have hwi0 : wi.1 = 0 := by
                have := congrArg (fun a : L ↦ (α ⟨c₁, hc₁⟩)⁻¹ • a) hvan
                simpa [smul_smul, inv_mul_cancel₀ hne] using this
              rw [hwi0, map_zero, LinearMap.zero_apply] at hbr₁
              have hc₁0 : (⟨c₁, hc₁⟩ : LieAlgebra.center ℂ ↥(ℒ 0)) = 0 :=
                Subtype.ext (Subtype.ext hbr₁.symm)
              rw [hc₁0, map_zero] at hne
              exact hne rfl
            simp [hαc₁]
        · have hne_dual : -α + ξ i ≠ 0 := by
            intro h0
            apply hξ
            ext c
            have h0c := LinearMap.congr_fun h0 c
            simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.zero_apply] at h0c
            exact (eq_of_neg_add_eq_zero h0c).symm
          rw [bracket_eq_zero_of_centralWeight_add_ne_zero ℒ (-α) (ξ i) hne_dual hvW hwiW,
            map_zero]
      have hvuw : LieSuperalgebra.bracket ℒ v.1 (LieSuperalgebra.bracket ℒ wi.1 u.1) = 0 := by
        rw [hwu]
        by_cases hξ : ξ i = -α
        · have hwi' : wi ∈ centralWeightSub ℒ (oddMaxTrivFull ℒ) (-α) := hξ ▸ hwi
          obtain ⟨c₁, hc₁, hbr₁⟩ := bracket_Z_Z_mem_center ℒ huZ hwiZ
          have hvan := h_dual_vanish hu hwi' hc₁ hbr₁
          rw [hbr₁, LieSuperalgebra.bracket_skew_of_mem_zero_right ℒ v.1 c₁.2]
          have hact : LieSuperalgebra.bracket ℒ c₁.1 v.1 = (-α) ⟨c₁, hc₁⟩ • v.1 :=
            congrArg Subtype.val (hvW ⟨c₁, hc₁⟩)
          rw [hact]
          by_cases hv0 : v.1 = 0
          · simp [hv0]
          · have hαc₁ : α ⟨c₁, hc₁⟩ = 0 := by
              by_contra hne
              have hu0 : u.1 = 0 := by
                have := congrArg (fun a : L ↦ (α ⟨c₁, hc₁⟩)⁻¹ • a) hvan
                simpa [smul_smul, inv_mul_cancel₀ hne] using this
              rw [hu0, map_zero, LinearMap.zero_apply] at hbr₁
              have hc₁0 : (⟨c₁, hc₁⟩ : LieAlgebra.center ℂ ↥(ℒ 0)) = 0 :=
                Subtype.ext (Subtype.ext hbr₁.symm)
              rw [hc₁0, map_zero] at hne
              exact hne rfl
            simp [hαc₁]
        · have hne_dual : α + ξ i ≠ 0 := by
            intro h0
            apply hξ
            ext c
            have h0c := LinearMap.congr_fun h0 c
            simp only [LinearMap.add_apply, LinearMap.zero_apply] at h0c
            exact eq_neg_of_add_eq_zero_right h0c
          rw [bracket_eq_zero_of_centralWeight_add_ne_zero ℒ α (ξ i) hne_dual huW hwiW,
            map_zero]
      rw [huvw, hvuw, smul_zero, zero_add, zero_add, koszulSign_one_one, Units.smul_def,
        Units.val_neg, Units.val_one, neg_smul, one_smul, neg_eq_zero,
        LieSuperalgebra.bracket_skew wi.2 (by rw [hbr]; exact h₀.2),
        show koszulSign 1 0 = 1 by decide, one_smul, neg_eq_zero] at hcyc
      exact hcyc
    have h_on_W : LieSuperalgebra.bracket ℒ (LieSuperalgebra.bracket ℒ u.1 v.1) yW.1 = 0 := by
      have hcyc := LieSuperalgebra.bracket_jacobi_cyclic ℒ u.2 v.2 yW.2
      have hyu : LieSuperalgebra.bracket ℒ yW.1 u.1 = LieSuperalgebra.bracket ℒ u.1 yW.1 := by
        rw [LieSuperalgebra.bracket_skew yW.2 u.2, koszulSign_one_one, Units.smul_def]; simp
      obtain ⟨d₁, hd₁, hbr₁⟩ := bracket_Z_W_mem_derivedSeries ℒ hcompl v hvZ yW hyW
      obtain ⟨d₂, hd₂, hbr₂⟩ := bracket_Z_W_mem_derivedSeries ℒ hcompl u huZ yW hyW
      have h1 : LieSuperalgebra.bracket ℒ u.1 (LieSuperalgebra.bracket ℒ v.1 yW.1) = 0 := by
        rw [hbr₁, LieSuperalgebra.bracket_skew_of_mem_zero_right ℒ u.1 d₁.2]
        exact neg_eq_zero.mpr (congrArg Subtype.val ((mem_oddMaxTrivFull_iff.mp huZ) ⟨d₁, hd₁⟩))
      have h2 : LieSuperalgebra.bracket ℒ v.1 (LieSuperalgebra.bracket ℒ yW.1 u.1) = 0 := by
        rw [hyu, hbr₂, LieSuperalgebra.bracket_skew_of_mem_zero_right ℒ v.1 d₂.2]
        exact neg_eq_zero.mpr (congrArg Subtype.val ((mem_oddMaxTrivFull_iff.mp hvZ) ⟨d₂, hd₂⟩))
      rw [h1, h2, smul_zero, zero_add, zero_add, koszulSign_one_one, Units.smul_def,
        Units.val_neg, Units.val_one, neg_smul, one_smul, neg_eq_zero,
        LieSuperalgebra.bracket_skew yW.2 (by rw [hbr]; exact h₀.2),
        show koszulSign 1 0 = 1 by decide, one_smul, neg_eq_zero] at hcyc
      exact hcyc
    have hy_sum : y₁.1 = yZ.1 + yW.1 := congrArg Subtype.val hy_eq.symm
    change LieSuperalgebra.bracket ℒ (LieSuperalgebra.bracket ℒ u.1 v.1) (proj ℒ 0 y) +
      LieSuperalgebra.bracket ℒ (LieSuperalgebra.bracket ℒ u.1 v.1) y₁.1 = 0
    rw [hy0, zero_add, hy_sum, map_add, h_on_Z yZ hyZ, h_on_W, add_zero]
  rwa [centerSubmodule_eq_bot_of_isSimple ℒ, Submodule.mem_bot] at hcent

private theorem centralWeightSub_oddMaxTrivFull_eq_bot_of_ne_zero {L : Type*} [AddCommGroup L]
    [Module ℂ L] [FiniteDimensional ℂ L] (ℒ : ZMod 2 → Submodule ℂ L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra ℂ ℒ] [IsClassicalSimpleLieSuperalgebra ℂ ℒ]
    {W_full : LieSubmodule ℂ ↥(ℒ 0) ↥(ℒ 1)} (hcompl : IsCompl (oddMaxTrivFull ℒ) W_full)
    (kZ : ℕ) (U₀ : Fin kZ → LieSubmodule ℂ ↥(ℒ 0) (oddMaxTrivFull ℒ))
    (hU₀_int : DirectSum.IsInternal (fun i ↦ (U₀ i).toSubmodule))
    (ξ : Fin kZ → Module.Dual ℂ (LieAlgebra.center ℂ ↥(ℒ 0)))
    (hU₀_wt : ∀ i, ∀ x ∈ U₀ i, (x : ↥(ℒ 1)) ∈ centralWeightSub ℒ (oddMaxTrivFull ℒ) (ξ i))
    (kW : ℕ) (V₀ : Fin kW → LieSubmodule ℂ ↥(ℒ 0) W_full)
    (hV₀_int : DirectSum.IsInternal (fun j ↦ (V₀ j).toSubmodule))
    (η : Fin kW → Module.Dual ℂ (LieAlgebra.center ℂ ↥(ℒ 0)))
    (hV₀_wt : ∀ j, ∀ x ∈ V₀ j, (x : ↥(ℒ 1)) ∈ centralWeightSub ℒ W_full (η j))
    (α : Module.Dual ℂ (LieAlgebra.center ℂ ↥(ℒ 0))) (hα : α ≠ 0) :
    centralWeightSub ℒ (oddMaxTrivFull ℒ) α = ⊥ := by
  have _instRed : LieAlgebra.HasCentralRadical ℂ ↥(ℒ 0) :=
    hasCentralRadical_even_of_isClassicalSimple ℒ
  have hZW_other : ∀ (γ : Module.Dual ℂ (LieAlgebra.center ℂ ↥(ℒ 0))), γ ≠ -α →
      ∀ u ∈ centralWeightSub ℒ (oddMaxTrivFull ℒ) α,
      ∀ y ∈ centralWeightSub ℒ W_full γ, LieSuperalgebra.bracket ℒ u.1 y.1 = 0 := by
    intro γ hγα u hu y hy
    have hne : α + γ ≠ 0 := by
      intro h0
      apply hγα
      ext c
      have h0c := LinearMap.congr_fun h0 c
      simp only [LinearMap.add_apply, LinearMap.zero_apply] at h0c
      exact eq_neg_of_add_eq_zero_right h0c
    exact bracket_eq_zero_of_centralWeight_add_ne_zero ℒ α γ hne
      (mem_centralWeightSub_iff.mp hu).2 (mem_centralWeightSub_iff.mp hy).2
  let Zα := centralWeightSub ℒ (oddMaxTrivFull ℒ) α
  let Wneg := centralWeightSub ℒ W_full (-α)
  let s₀ : Submodule ℂ L :=
    Submodule.span ℂ {x : L | ∃ u ∈ Zα, ∃ w ∈ Wneg, LieSuperalgebra.bracket ℒ u.1 w.1 = x}
  have hs₀_even : s₀ ≤ ℒ 0 := by
    rw [Submodule.span_le]
    rintro _ ⟨u, _, w, _, rfl⟩
    exact SetLike.mem_coe.mpr (by simpa only [show (1 : ZMod 2) + 1 = 0 by decide] using
      LieSuperalgebra.bracket_mem_grading u.2 w.2)
  have hs₀_ideal : ∀ x ∈ ℒ 0, ∀ a ∈ s₀, LieSuperalgebra.bracket ℒ x a ∈ s₀ := by
    intro x hx a ha
    induction ha using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨u, hu, w, hw, rfl⟩ := h
      have hjac := LieSuperalgebra.bracket_jacobi w.1 (ℒ := ℒ) hx u.2
      rw [koszulSign_zero_left, one_smul] at hjac
      rw [hjac]
      exact Submodule.add_mem _
        (Submodule.subset_span ⟨⟨LieSuperalgebra.bracket ℒ x u.1, _⟩, Zα.lie_mem (x := ⟨x, hx⟩) hu,
          w, hw, rfl⟩)
        (Submodule.subset_span ⟨u, hu, ⟨LieSuperalgebra.bracket ℒ x w.1, _⟩,
          Wneg.lie_mem (x := ⟨x, hx⟩) hw, rfl⟩)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul c _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  have hs₀_ideal_right : ∀ a ∈ s₀, ∀ x ∈ ℒ 0, LieSuperalgebra.bracket ℒ a x ∈ s₀ :=
    fun a ha x hx ↦ by
      rw [LieSuperalgebra.bracket_skew_of_mem_zero_right ℒ a hx]
      exact Submodule.neg_mem _ (hs₀_ideal x hx a ha)
  have hs₀_kill_Z : ∀ x ∈ s₀, ∀ z ∈ oddMaxTrivFull ℒ,
      LieSuperalgebra.bracket ℒ x z.1 = 0 := by
    intro x hx z hz
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨u, hu, w, hw, rfl⟩ := h
      obtain ⟨d, hd, hbr⟩ := bracket_Z_W_mem_derivedSeries ℒ hcompl
        u (mem_centralWeightSub_iff.mp hu).1 w (mem_centralWeightSub_iff.mp hw).1
      rw [hbr]
      exact congrArg Subtype.val ((mem_oddMaxTrivFull_iff.mp hz) ⟨d, hd⟩)
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
    | smul c _ _ ha => rw [map_smul, LinearMap.smul_apply, ha, smul_zero]
  have hs₀_kill_W_other : ∀ {γ : Module.Dual ℂ (LieAlgebra.center ℂ ↥(ℒ 0))}, γ ≠ -α →
      ∀ x ∈ s₀, ∀ y ∈ centralWeightSub ℒ W_full γ, LieSuperalgebra.bracket ℒ x y.1 = 0 := by
    intro γ hγα x hx y hy
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨u, hu, w, hw, rfl⟩ := h
      have hwy_mem : LieSuperalgebra.bracket ℒ w.1 y.1 ∈ ℒ 0 := by
        simpa only [show (1 : ZMod 2) + 1 = 0 by decide] using
          LieSuperalgebra.bracket_mem_grading w.2 y.2
      have hleft := LieSuperalgebra.bracket_bracket_left ℒ y.1 u.2 w.2
      rw [koszulSign_one_one, Units.smul_def] at hleft
      simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, sub_neg_eq_add] at hleft
      rw [hZW_other γ hγα u hu y hy, map_zero, add_zero] at hleft
      have hbr0 : LieSuperalgebra.bracket ℒ u.1 w.1 ∈ ℒ 0 := by
        simpa only [show (1 : ZMod 2) + 1 = 0 by decide] using
          LieSuperalgebra.bracket_mem_grading u.2 w.2
      let lhs : ↥(ℒ 1) :=
        ⟨LieSuperalgebra.bracket ℒ (LieSuperalgebra.bracket ℒ u.1 w.1) y.1,
          by simpa only [zero_add] using LieSuperalgebra.bracket_mem_grading hbr0 y.2⟩
      have hlhs : lhs =
          -⁅(⟨LieSuperalgebra.bracket ℒ w.1 y.1, hwy_mem⟩ : ↥(ℒ 0)), u⁆ := by
        apply Subtype.ext
        change LieSuperalgebra.bracket ℒ (LieSuperalgebra.bracket ℒ u.1 w.1) y.1 =
          -LieSuperalgebra.bracket ℒ (LieSuperalgebra.bracket ℒ w.1 y.1) u.1
        rw [hleft, LieSuperalgebra.bracket_skew_of_mem_zero_right ℒ u.1 hwy_mem]
      have h_in_Z : lhs ∈ oddMaxTrivFull ℒ :=
        hlhs ▸ neg_mem ((oddMaxTrivFull ℒ).lie_mem (mem_centralWeightSub_iff.mp hu).1)
      have h_in_W : lhs ∈ W_full :=
        W_full.lie_mem (x := ⟨LieSuperalgebra.bracket ℒ u.1 w.1, hbr0⟩)
          (mem_centralWeightSub_iff.mp hy).1
      have hbot : lhs ∈ oddMaxTrivFull ℒ ⊓ W_full := ⟨h_in_Z, h_in_W⟩
      rw [hcompl.inf_eq_bot, LieSubmodule.mem_bot] at hbot
      exact congrArg Subtype.val hbot
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
    | smul c _ _ ha => rw [map_smul, LinearMap.smul_apply, ha, smul_zero]
  let s₁ : Submodule ℂ L :=
    Submodule.span ℂ {v : L | ∃ x ∈ s₀, ∃ w ∈ Wneg, LieSuperalgebra.bracket ℒ x w.1 = v}
  have hs₁_odd : s₁ ≤ ℒ 1 := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, w, _, rfl⟩
    exact SetLike.mem_coe.mpr (by simpa only [zero_add] using
      LieSuperalgebra.bracket_mem_grading (hs₀_even hx) w.2)
  have hs₁_in_W : ∀ v ∈ s₁, ∃ hv : v ∈ ℒ 1, (⟨v, hv⟩ : ↥(ℒ 1)) ∈ Wneg := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨x, hx, w, hw, rfl⟩ := h
      exact ⟨by simpa only [zero_add] using LieSuperalgebra.bracket_mem_grading (hs₀_even hx) w.2,
        Wneg.lie_mem (x := ⟨x, hs₀_even hx⟩) hw⟩
    | zero => exact ⟨Submodule.zero_mem _, Wneg.zero_mem⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨ha1, haW⟩ := ha
      obtain ⟨hb1, hbW⟩ := hb
      exact ⟨add_mem ha1 hb1, Wneg.add_mem haW hbW⟩
    | smul c _ _ ha =>
      obtain ⟨ha1, haW⟩ := ha
      exact ⟨Submodule.smul_mem _ c ha1, Wneg.smul_mem c haW⟩
  have hI_ideal : IsGradedIdeal ℒ (s₀ ⊔ s₁) := by
    refine isGradedIdeal_of_parts ℒ hs₀_even hs₁_odd hs₀_ideal ?_ ?_ ?_
    · intro y hy v hv
      induction hv using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨x, hx, w, hw, rfl⟩ := h
        have hjac := LieSuperalgebra.bracket_jacobi w.1 (ℒ := ℒ) hy (hs₀_even hx)
        rw [koszulSign_zero_left, one_smul] at hjac
        rw [hjac]
        exact Submodule.add_mem _
          (Submodule.subset_span ⟨LieSuperalgebra.bracket ℒ y x, hs₀_ideal y hy x hx, w, hw, rfl⟩)
          (Submodule.subset_span ⟨x, hx, ⟨LieSuperalgebra.bracket ℒ y w.1,
            by simpa only [zero_add] using LieSuperalgebra.bracket_mem_grading hy w.2⟩,
            Wneg.lie_mem (x := ⟨y, hy⟩) hw, rfl⟩)
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | smul c _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
    · intro y hy a ha
      have hy_decomp : (⟨y, hy⟩ : ↥(ℒ 1)) ∈ oddMaxTrivFull ℒ ⊔ W_full := by
        rw [hcompl.sup_eq_top]; trivial
      obtain ⟨yZ, hyZ, yW, hyW, hy_eq⟩ := (LieSubmodule.mem_sup _ _ _).mp hy_decomp
      have hy_val : y = yZ.1 + yW.1 := congrArg Subtype.val hy_eq.symm
      rw [hy_val, map_add, LinearMap.add_apply]
      have ha_yZ : LieSuperalgebra.bracket ℒ yZ.1 a = 0 := by
        rw [LieSuperalgebra.bracket_skew_of_mem_zero_right ℒ yZ.1 (hs₀_even ha),
          hs₀_kill_Z a ha yZ hyZ, neg_zero]
      rw [ha_yZ, zero_add]
      let yWsub : W_full := ⟨yW, hyW⟩
      have hyW_sum := (DirectSum.IsInternal.sum_lieModuleProjection_apply hV₀_int yWsub).symm
      have hyW_val : yW.1 =
          ∑ j : Fin kW, ((hV₀_int.lieModuleProjection j yWsub).1 : ↥(ℒ 1)).1 := by
        simpa [Submodule.coe_sum] using
          congrArg (fun a : W_full ↦ (a.1 : ↥(ℒ 1)).1) hyW_sum
      rw [hyW_val, map_sum, LinearMap.sum_apply]
      refine sum_mem fun j _ ↦ ?_
      have hm : hV₀_int.lieModuleProjection j yWsub ∈ V₀ j := by
        rw [← DirectSum.IsInternal.lieModuleProjection_range hV₀_int j]
        exact ⟨yWsub, rfl⟩
      let wj : ↥(ℒ 1) := (hV₀_int.lieModuleProjection j yWsub).1
      have hwj : wj ∈ centralWeightSub ℒ W_full (η j) := hV₀_wt j _ hm
      rw [LieSuperalgebra.bracket_skew_of_mem_zero_right ℒ wj.1 (hs₀_even ha)]
      refine Submodule.neg_mem _ ?_
      by_cases hη : η j = -α
      · exact Submodule.subset_span ⟨a, ha, wj,
          by change wj ∈ centralWeightSub ℒ W_full (-α); rw [← hη]; exact hwj, rfl⟩
      · rw [hs₀_kill_W_other hη a ha wj hwj]
        exact Submodule.zero_mem _
    · intro y hy b hb
      have hy_decomp : (⟨y, hy⟩ : ↥(ℒ 1)) ∈ oddMaxTrivFull ℒ ⊔ W_full := by
        rw [hcompl.sup_eq_top]; trivial
      obtain ⟨yZ, hyZ, yW, hyW, hy_eq⟩ := (LieSubmodule.mem_sup _ _ _).mp hy_decomp
      have hy_val : y = yZ.1 + yW.1 := congrArg Subtype.val hy_eq.symm
      rw [hy_val, map_add, LinearMap.add_apply]
      have h_Z_part : LieSuperalgebra.bracket ℒ yZ.1 b ∈ s₀ := by
        let yZsub : oddMaxTrivFull ℒ := ⟨yZ, hyZ⟩
        have hyZ_sum := (DirectSum.IsInternal.sum_lieModuleProjection_apply hU₀_int yZsub).symm
        have hyZ_val : yZ.1 =
            ∑ i : Fin kZ, ((hU₀_int.lieModuleProjection i yZsub).1 : ↥(ℒ 1)).1 := by
          simpa [Submodule.coe_sum] using
            congrArg (fun a : oddMaxTrivFull ℒ ↦ (a.1 : ↥(ℒ 1)).1) hyZ_sum
        rw [hyZ_val, map_sum, LinearMap.sum_apply]
        refine sum_mem fun i _ ↦ ?_
        have hm : hU₀_int.lieModuleProjection i yZsub ∈ U₀ i := by
          rw [← DirectSum.IsInternal.lieModuleProjection_range hU₀_int i]
          exact ⟨yZsub, rfl⟩
        let ui : ↥(ℒ 1) := (hU₀_int.lieModuleProjection i yZsub).1
        have hui : ui ∈ centralWeightSub ℒ (oddMaxTrivFull ℒ) (ξ i) := hU₀_wt i _ hm
        have huiZ := (mem_centralWeightSub_iff.mp hui).1
        have huiW := (mem_centralWeightSub_iff.mp hui).2
        induction hb using Submodule.span_induction with
        | mem _ h =>
          obtain ⟨x, hx, w, hw, rfl⟩ := h
          have hjac := LieSuperalgebra.bracket_jacobi w.1 (ℒ := ℒ) (hs₀_even hx) ui.2
          have hxu : LieSuperalgebra.bracket ℒ x ui.1 = 0 := hs₀_kill_Z x hx ui huiZ
          rw [hxu, map_zero, LinearMap.zero_apply, zero_add, koszulSign_zero_left, one_smul]
            at hjac
          rw [← hjac]
          by_cases hξ : ξ i = α
          · exact hs₀_ideal x (hs₀_even hx) _ (Submodule.subset_span
              ⟨ui, by change ui ∈ centralWeightSub ℒ (oddMaxTrivFull ℒ) α; rw [← hξ]; exact hui,
                w, hw, rfl⟩)
          · have hne_dual : ξ i + (-α) ≠ 0 := by
              intro h0
              apply hξ
              ext c
              have h0c := LinearMap.congr_fun h0 c
              simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.zero_apply] at h0c
              exact eq_of_sub_eq_zero h0c
            rw [bracket_eq_zero_of_centralWeight_add_ne_zero ℒ (ξ i) (-α) hne_dual
              huiW (mem_centralWeightSub_iff.mp hw).2, map_zero]
            exact Submodule.zero_mem _
        | zero => rw [map_zero]; exact Submodule.zero_mem _
        | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
        | smul c _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
      refine Submodule.add_mem _ h_Z_part ?_
      let yWsub : W_full := ⟨yW, hyW⟩
      have hyW_sum := (DirectSum.IsInternal.sum_lieModuleProjection_apply hV₀_int yWsub).symm
      have hyW_val : yW.1 =
          ∑ j : Fin kW, ((hV₀_int.lieModuleProjection j yWsub).1 : ↥(ℒ 1)).1 := by
        simpa [Submodule.coe_sum] using
          congrArg (fun a : W_full ↦ (a.1 : ↥(ℒ 1)).1) hyW_sum
      rw [hyW_val, map_sum, LinearMap.sum_apply]
      refine sum_mem fun j _ ↦ ?_
      have hm : hV₀_int.lieModuleProjection j yWsub ∈ V₀ j := by
        rw [← DirectSum.IsInternal.lieModuleProjection_range hV₀_int j]
        exact ⟨yWsub, rfl⟩
      let wj : ↥(ℒ 1) := (hV₀_int.lieModuleProjection j yWsub).1
      have hwj : wj ∈ centralWeightSub ℒ W_full (η j) := hV₀_wt j _ hm
      clear h_Z_part
      by_cases hη : η j = α
      · have hα_ne_neg : α ≠ -α := by
          intro h0
          apply hα
          ext c
          have := LinearMap.congr_fun h0 c
          simp only [LinearMap.neg_apply] at this
          have h2 : (2 : ℂ) * α c = 0 := by linear_combination this
          exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
        have hwj' : wj ∈ centralWeightSub ℒ W_full α := hη ▸ hwj
        induction hb using Submodule.span_induction with
        | mem _ h =>
          obtain ⟨x, hx, w, hw, rfl⟩ := h
          have hjac := LieSuperalgebra.bracket_jacobi w.1 (ℒ := ℒ) (hs₀_even hx) wj.2
          have hxw : LieSuperalgebra.bracket ℒ x wj.1 = 0 :=
            hs₀_kill_W_other hα_ne_neg x hx wj hwj'
          rw [hxw, map_zero, LinearMap.zero_apply, zero_add, koszulSign_zero_left, one_smul]
            at hjac
          rw [← hjac]
          have hbr_mem0 : LieSuperalgebra.bracket ℒ wj.1 w.1 ∈ ℒ 0 := by
            simpa only [show (1 : ZMod 2) + 1 = 0 by decide] using
              LieSuperalgebra.bracket_mem_grading wj.2 w.2
          exact hs₀_ideal_right x hx _ hbr_mem0
        | zero => rw [map_zero]; exact Submodule.zero_mem _
        | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
        | smul c _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
      · obtain ⟨_, hbWneg⟩ := hs₁_in_W b hb
        have hne_dual : η j + (-α) ≠ 0 := by
          intro h0
          apply hη
          ext c
          have h0c := LinearMap.congr_fun h0 c
          simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.zero_apply] at h0c
          exact eq_of_sub_eq_zero h0c
        rw [bracket_eq_zero_of_centralWeight_add_ne_zero ℒ (η j) (-α) hne_dual
          (mem_centralWeightSub_iff.mp hwj).2 (mem_centralWeightSub_iff.mp hbWneg).2]
        exact Submodule.zero_mem _
  have hs₀_bot : s₀ = ⊥ := by
    by_cases hZα : Zα = ⊥
    · rw [eq_bot_iff, Submodule.span_le]
      rintro _ ⟨u, hu, _, _, rfl⟩
      have hu0 : u = 0 := by rwa [hZα, LieSubmodule.mem_bot] at hu
      simp [hu0]
    · have hne_bot : ∃ u₀ : ↥(ℒ 1), u₀ ∈ Zα ∧ u₀ ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hZα ((LieSubmodule.eq_bot_iff Zα).mpr hcon)
      obtain ⟨u₀, hu₀, hu₀_ne⟩ := hne_bot
      have hI_ne_top : s₀ ⊔ s₁ ≠ ⊤ := by
        intro htop
        have hmem : u₀.1 ∈ s₀ ⊔ s₁ := by rw [htop]; trivial
        obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hmem
        have ha0 : a = 0 := by
          have ha_proj : proj ℒ 0 u₀.1 = a := by
            rw [← hab, map_add, proj_of_mem_same ℒ (hs₀_even ha),
              proj_of_mem_ne ℒ (hs₁_odd hb) (by decide), add_zero]
          have hu_proj : proj ℒ 0 u₀.1 = 0 := proj_of_mem_ne ℒ u₀.2 (by decide)
          exact ha_proj.symm.trans hu_proj
        have hb_eq : b = u₀.1 := by rw [ha0, zero_add] at hab; exact hab
        obtain ⟨hb1, hbWneg⟩ := hs₁_in_W b hb
        have hu_in_W : u₀ ∈ W_full := by
          have : (⟨b, hb1⟩ : ↥(ℒ 1)) = u₀ := Subtype.ext hb_eq
          exact this ▸ (mem_centralWeightSub_iff.mp hbWneg).1
        have hbot : u₀ ∈ oddMaxTrivFull ℒ ⊓ W_full :=
          ⟨(mem_centralWeightSub_iff.mp hu₀).1, hu_in_W⟩
        rw [hcompl.inf_eq_bot, LieSubmodule.mem_bot] at hbot
        exact hu₀_ne hbot
      have hI_bot : s₀ ⊔ s₁ = ⊥ :=
        (IsSimpleLieSuperalgebra.eq_bot_or_eq_top _ hI_ideal).resolve_right hI_ne_top
      exact le_bot_iff.mp (le_sup_left.trans hI_bot.le)
  have hZα_kill_odd : ∀ u ∈ Zα, ∀ y ∈ ℒ 1, LieSuperalgebra.bracket ℒ u.1 y = 0 := by
    intro u hu y hy
    have hy_decomp : (⟨y, hy⟩ : ↥(ℒ 1)) ∈ oddMaxTrivFull ℒ ⊔ W_full := by
      rw [hcompl.sup_eq_top]; trivial
    obtain ⟨yZ, hyZ, yW, hyW, hy_eq⟩ := (LieSubmodule.mem_sup _ _ _).mp hy_decomp
    have hy_val : y = yZ.1 + yW.1 := congrArg Subtype.val hy_eq.symm
    rw [hy_val, map_add]
    have hZ_part : LieSuperalgebra.bracket ℒ u.1 yZ.1 = 0 := by
      let yZsub : oddMaxTrivFull ℒ := ⟨yZ, hyZ⟩
      have hyZ_sum := (DirectSum.IsInternal.sum_lieModuleProjection_apply hU₀_int yZsub).symm
      have hyZ_val : yZ.1 =
          ∑ i : Fin kZ, ((hU₀_int.lieModuleProjection i yZsub).1 : ↥(ℒ 1)).1 := by
        simpa [Submodule.coe_sum] using
          congrArg (fun a : oddMaxTrivFull ℒ ↦ (a.1 : ↥(ℒ 1)).1) hyZ_sum
      rw [hyZ_val, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hm : hU₀_int.lieModuleProjection i yZsub ∈ U₀ i := by
        rw [← DirectSum.IsInternal.lieModuleProjection_range hU₀_int i]
        exact ⟨yZsub, rfl⟩
      let ui : ↥(ℒ 1) := (hU₀_int.lieModuleProjection i yZsub).1
      have hui : ui ∈ centralWeightSub ℒ (oddMaxTrivFull ℒ) (ξ i) := hU₀_wt i _ hm
      by_cases hξ : ξ i = -α
      · exact odd_alpha_bracket_neg_alpha_eq_zero ℒ hcompl kZ U₀ hU₀_int ξ hU₀_wt α hα u hu ui
          (hξ ▸ hui)
      · have hne_dual : α + ξ i ≠ 0 := by
          intro h0
          apply hξ
          ext c
          have h0c := LinearMap.congr_fun h0 c
          simp only [LinearMap.add_apply, LinearMap.zero_apply] at h0c
          exact eq_neg_of_add_eq_zero_right h0c
        exact bracket_eq_zero_of_centralWeight_add_ne_zero ℒ α (ξ i) hne_dual
          (mem_centralWeightSub_iff.mp hu).2 (mem_centralWeightSub_iff.mp hui).2
    have hW_part : LieSuperalgebra.bracket ℒ u.1 yW.1 = 0 := by
      let yWsub : W_full := ⟨yW, hyW⟩
      have hyW_sum := (DirectSum.IsInternal.sum_lieModuleProjection_apply hV₀_int yWsub).symm
      have hyW_val : yW.1 =
          ∑ j : Fin kW, ((hV₀_int.lieModuleProjection j yWsub).1 : ↥(ℒ 1)).1 := by
        simpa [Submodule.coe_sum] using
          congrArg (fun a : W_full ↦ (a.1 : ↥(ℒ 1)).1) hyW_sum
      rw [hyW_val, map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hm : hV₀_int.lieModuleProjection j yWsub ∈ V₀ j := by
        rw [← DirectSum.IsInternal.lieModuleProjection_range hV₀_int j]
        exact ⟨yWsub, rfl⟩
      let wj : ↥(ℒ 1) := (hV₀_int.lieModuleProjection j yWsub).1
      have hwj : wj ∈ centralWeightSub ℒ W_full (η j) := hV₀_wt j _ hm
      by_cases hη : η j = -α
      · have hmem : LieSuperalgebra.bracket ℒ u.1 wj.1 ∈ s₀ :=
          Submodule.subset_span ⟨u, hu, wj, by
            change wj ∈ centralWeightSub ℒ W_full (-α); rw [← hη]; exact hwj, rfl⟩
        rwa [hs₀_bot, Submodule.mem_bot] at hmem
      · exact hZW_other (η j) hη u hu wj hwj
    rw [hZ_part, hW_part, add_zero]
  let Zα_amb : Submodule ℂ L := Zα.toSubmodule.map (ℒ 1).subtype
  have hZα_ideal : IsGradedIdeal ℒ Zα_amb := by
    rw [← bot_sup_eq Zα_amb]
    refine isGradedIdeal_of_parts ℒ (I₀ := ⊥) (I₁ := Zα_amb) bot_le ?_ ?_ ?_ ?_ ?_
    · rintro _ ⟨u, _, rfl⟩; exact u.2
    · rintro _ _ _ h; simp only [Submodule.mem_bot] at h; simp [h]
    · rintro x hx _ ⟨u, hu, rfl⟩
      exact ⟨⁅(⟨x, hx⟩ : ↥(ℒ 0)), u⁆, Zα.lie_mem hu, rfl⟩
    · rintro _ _ _ h; simp only [Submodule.mem_bot] at h; simp [h]
    · rintro y hy _ ⟨u, hu, rfl⟩
      change LieSuperalgebra.bracket ℒ y u.1 ∈ (⊥ : Submodule ℂ L)
      rw [LieSuperalgebra.bracket_skew hy u.2, koszulSign_one_one, Units.smul_def, Units.val_neg,
        Units.val_one, neg_smul, one_smul, neg_neg, hZα_kill_odd u hu y hy]
      exact Submodule.zero_mem _
  have hZα_ne_top : Zα_amb ≠ ⊤ := by
    intro htop
    have h1top : ℒ 1 = ⊤ := top_unique fun y _ ↦ by
      have hy : y ∈ Zα_amb := by rw [htop]; trivial
      obtain ⟨u, _, rfl⟩ := hy
      exact u.2
    have h0bot : ℒ 0 = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have hx1 : x ∈ ℒ 1 := by rw [h1top]; trivial
      rw [Submodule.mem_bot]
      exact eq_zero_of_mem_of_mem_add_one ℒ (i := 0) hx (by simpa only [zero_add] using hx1)
    have hnt := nontrivial_even_of_isSimple ℒ
    obtain ⟨x, hx0⟩ := exists_ne (0 : ↥(ℒ 0))
    have hx_val : x.1 = 0 := (Submodule.mem_bot ℂ).mp (by rw [← h0bot]; exact x.2)
    exact hx0 (Subtype.ext hx_val)
  have hZα_bot : Zα_amb = ⊥ :=
    (IsSimpleLieSuperalgebra.eq_bot_or_eq_top Zα_amb hZα_ideal).resolve_right hZα_ne_top
  rw [eq_bot_iff]
  intro u hu
  rw [LieSubmodule.mem_bot]
  have hu_amb : (u : L) ∈ Zα_amb := ⟨u, hu, rfl⟩
  rw [hZα_bot, Submodule.mem_bot] at hu_amb
  exact Subtype.ext hu_amb

/-- For any finite-dimensional complex classical simple Lie superalgebra `(L, ℒ)`, the odd
invariants under `[ℒ 0, ℒ 0]` vanish: `Z_{ℒ 1}([ℒ 0, ℒ 0]) = ⊥`. -/
theorem maxTrivSubmodule_derivedSeries_even_odd_eq_bot {L : Type*} [AddCommGroup L] [Module ℂ L]
    [FiniteDimensional ℂ L] (ℒ : ZMod 2 → Submodule ℂ L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra ℂ ℒ] [IsClassicalSimpleLieSuperalgebra ℂ ℒ] :
    LieModule.maxTrivSubmodule ℂ (LieAlgebra.derivedSeries ℂ ↥(ℒ 0) 1) ↥(ℒ 1) = ⊥ := by
  have _instRed : LieAlgebra.HasCentralRadical ℂ ↥(ℒ 0) :=
    hasCentralRadical_even_of_isClassicalSimple ℒ
  obtain ⟨W_full, hcompl⟩ :=
    (complementedLattice_iff (LieSubmodule ℂ ↥(ℒ 0) ↥(ℒ 1))).mp inferInstance (oddMaxTrivFull ℒ)
  have _instCompZ : ComplementedLattice (LieSubmodule ℂ ↥(ℒ 0) (oddMaxTrivFull ℒ)) :=
    complementedLattice_lieSubmodule_sub (oddMaxTrivFull ℒ)
  have _instCompW : ComplementedLattice (LieSubmodule ℂ ↥(ℒ 0) W_full) :=
    complementedLattice_lieSubmodule_sub W_full
  obtain ⟨kZ, U₀, hU₀_int, hU₀_irr⟩ :=
    TauCeti.exists_isInternal_isIrreducible (K := ℂ) (L := ↥(ℒ 0)) (M := oddMaxTrivFull ℒ)
  obtain ⟨kW, V₀, hV₀_int, hV₀_irr⟩ :=
    TauCeti.exists_isInternal_isIrreducible (K := ℂ) (L := ↥(ℒ 0)) (M := W_full)
  have hU₀_ex (i : Fin kZ) : ∃ ξ : Module.Dual ℂ (LieAlgebra.center ℂ ↥(ℒ 0)),
      ∀ x ∈ U₀ i, (x : ↥(ℒ 1)) ∈ centralWeightSub ℒ (oddMaxTrivFull ℒ) ξ := by
    have _instI : LieModule.IsIrreducible ℂ ↥(ℒ 0) (U₀ i) := hU₀_irr i
    obtain ⟨ξ, hξ⟩ := TauCeti.exists_centralWeight_of_isIrreducible ℂ ↥(ℒ 0) (U₀ i)
    refine ⟨ξ, fun x hx ↦ mem_centralWeightSub_iff.mpr ⟨x.2, fun c ↦ ?_⟩⟩
    exact congrArg (fun a : U₀ i ↦ (a.1 : ↥(ℒ 1))) (hξ c ⟨x, hx⟩)
  have hV₀_ex (j : Fin kW) : ∃ η : Module.Dual ℂ (LieAlgebra.center ℂ ↥(ℒ 0)),
      ∀ x ∈ V₀ j, (x : ↥(ℒ 1)) ∈ centralWeightSub ℒ W_full η := by
    have _instJ : LieModule.IsIrreducible ℂ ↥(ℒ 0) (V₀ j) := hV₀_irr j
    obtain ⟨η, hη⟩ := TauCeti.exists_centralWeight_of_isIrreducible ℂ ↥(ℒ 0) (V₀ j)
    refine ⟨η, fun x hx ↦ mem_centralWeightSub_iff.mpr ⟨x.2, fun c ↦ ?_⟩⟩
    exact congrArg (fun a : V₀ j ↦ (a.1 : ↥(ℒ 1))) (hη c ⟨x, hx⟩)
  choose ξ hU₀_wt using hU₀_ex
  choose η hV₀_wt using hV₀_ex
  have hZ_bot : oddMaxTrivFull ℒ = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    have hv_sum := (DirectSum.IsInternal.sum_lieModuleProjection_apply hU₀_int ⟨v, hv⟩).symm
    have hv_eq : v = ∑ i : Fin kZ, ((hU₀_int.lieModuleProjection i ⟨v, hv⟩).1 : ↥(ℒ 1)) := by
      simpa using congrArg Subtype.val hv_sum
    rw [hv_eq, LieSubmodule.mem_bot]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hm : hU₀_int.lieModuleProjection i ⟨v, hv⟩ ∈ U₀ i := by
      rw [← DirectSum.IsInternal.lieModuleProjection_range hU₀_int i]
      exact ⟨⟨v, hv⟩, rfl⟩
    have hcw : (hU₀_int.lieModuleProjection i ⟨v, hv⟩ : oddMaxTrivFull ℒ).1 ∈
        centralWeightSub ℒ (oddMaxTrivFull ℒ) (ξ i) :=
      hU₀_wt i _ hm
    have hbot : centralWeightSub ℒ (oddMaxTrivFull ℒ) (ξ i) = ⊥ := by
      by_cases hξ0 : ξ i = 0
      · rw [hξ0]
        exact centralWeightSub_oddMaxTrivFull_zero_eq_bot ℒ
      · exact centralWeightSub_oddMaxTrivFull_eq_bot_of_ne_zero ℒ hcompl kZ U₀ hU₀_int ξ hU₀_wt
          kW V₀ hV₀_int η hV₀_wt (ξ i) hξ0
    rwa [hbot, LieSubmodule.mem_bot] at hcw
  rw [eq_bot_iff]
  intro v hv
  have hv' : v ∈ oddMaxTrivFull ℒ :=
    mem_oddMaxTrivFull_iff.mpr ((LieModule.mem_maxTrivSubmodule ℂ _ _ v).mp hv)
  rwa [hZ_bot] at hv'

end KacInvariants

/-! ### Section 4.6 Corollary: Classical simple Lie superalgebras -/

section Corollary

/-- **Section 4.6 Corollary (`main.tex` lines 799–801)**: every super-symmetric biderivation
on a finite-dimensional complex classical simple Lie superalgebra `(L, ℒ)` is zero. -/
theorem symmetric_superBiderivation_classicalSimple_eq_zero
    {L : Type*} [AddCommGroup L] [Module ℂ L] [FiniteDimensional ℂ L]
    (ℒ : ZMod 2 → Submodule ℂ L) [DirectSum.Decomposition ℒ] [LieSuperalgebra ℂ ℒ]
    [IsClassicalSimpleLieSuperalgebra ℂ ℒ]
    {d : ZMod 2} {δ : L →ₗ[ℂ] L →ₗ[ℂ] L}
    (hδ : IsSymmetricSuperBiderivation ℒ d δ) : δ = 0 := by
  have _instRed : LieAlgebra.HasCentralRadical ℂ ↥(ℒ 0) :=
    hasCentralRadical_even_of_isClassicalSimple ℒ
  have hperf : LieSuperalgebra.derivedSubmodule ℒ = ⊤ := derivedSubmodule_eq_top_of_isSimple ℒ
  have hbot : LieModule.maxTrivSubmodule ℂ (LieAlgebra.derivedSeries ℂ ↥(ℒ 0) 1) ↥(ℒ 1) = ⊥ :=
    maxTrivSubmodule_derivedSeries_even_odd_eq_bot ℒ
  have hcent_dim : Module.finrank ℂ
      (LieModule.maxTrivSubmodule ℂ (LieAlgebra.derivedSeries ℂ ↥(ℒ 0) 1) ↥(ℒ 1)) ≤ 1 := by
    rw [hbot, Module.finrank_zero_of_subsingleton]
    exact zero_le_one
  exact symmetric_superBiderivation_eq_zero ℒ hperf hcent_dim hδ

end Corollary

end Papers.arxiv_2407_05581
