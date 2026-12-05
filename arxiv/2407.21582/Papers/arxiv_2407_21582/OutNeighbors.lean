module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Kuzma, Sushil Singla, "Non-linear
   classification of finite-dimensional simple $C^*$-algebras", arXiv:2407.21582,
   https://arxiv.org/abs/2407.21582. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.OrthoDigraph
public import Papers.arxiv_2407_21582.BhatiaSemrl

/-!
# Outgoing Neighborhoods and Maximal Chains (Section 3: Lemmas 3.3–3.6)

This module formalizes the outgoing-neighborhood comparison criterion and maximal chain length
theory from Section 3 of Bojan Kuzma and Sushil Singla, *Non-linear classification of
finite-dimensional simple $C^*$-algebras* (`arXiv:2407.21582`), proved under standard Lean axioms:

- **Lemma 3.3**: Characterization of outgoing-neighborhood inclusion
  `A₁^⊥ ⊆ A₂^⊥` for loopless vertices across all three ortho-digraphs (`Γ₀`, `Γ`, `Γ̂₀`) and all
  four simple matrix $C^*$-algebra models (`M_n(ℝ)` over `ℝ`, `M_n(ℂ)` over `ℂ`, `M_n(ℂ)` over `ℝ`,
  and `M_n(ℍ)` over `ℝ`) via `M_0(A₁) ⊆ M_0(A₂)` and scalar proportionality on `M_0(A₁)`.
- **Corollary 3.4**: Characterization of outgoing-neighborhood equality
  `A₁^⊥ = A₂^⊥` via `M_0(A₁) = M_0(A₂)` and scalar proportionality on `M_0(A₁)`.
- **Lemma 3.5**: Every chain of loopless vertices in `Γ₀`, `Γ`, or `Γ̂₀` of
  `M_n(𝕂)` (`𝕂 ∈ {ℝ, ℂ, ℍ}`) has finite cardinality `m ≤ n`, and when `m = n` the `𝕂`-dimension
  of `M_0(A_i)` equals `i` (`1 ≤ i ≤ n`).
- Right `ℍ`-module norm-attaining subspace `quatNormAttainingRightSubmodule`, dimension
  formula `finrank_quatPiLp_right` (`finiteDimensional_quatPiLp_right`), strict-inclusion
  monotonicity lemmas `ssubset_normAttainingSubmodule_of_rclike`,
  `ssubset_normAttainingSubmodule_of_complex_real`, and
  `ssubset_quatNormAttainingRightSubmodule`, positivity bounds
  `finrank_normAttainingSubmodule_pos` and `finrank_quatNormAttainingRightSubmodule_pos`, gap
  lemma `exists_gap_of_strictMono_lt`, scalar-unitary characterizations of `M_0(A) = ⊤`
  (`IsNonzeroScalarUnitary`, `isNonzeroScalarUnitary_rclike_iff_normAttainingSubmodule_eq_top`,
  `isNonzeroScalarUnitary_complex_real_iff_normAttainingSubmodule_eq_top`,
  `isNonzeroScalarUnitary_quat_iff_quatNormAttainingRightSubmodule_eq_top`), and unitary
  bi-multiplication linear isometries (`unitaryBiMulLinearIsometryRCLike`,
  `unitaryBiMulLinearIsometryQuat`).

## Formalization Notes

None in Lemmas 3.3–3.6.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_21582

open Quaternion
open scoped ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization Matrix

/-! ### Section 1: James's hyperplane lemma and abstract operator out-neighborhood inclusion -/

section AbstractOutNeighbor

private theorem norm_apply_eq_one_of_ker_subset_birkhoff {𝔽 E : Type*} [RCLike 𝔽]
    [NormedAddCommGroup E] [NormedSpace 𝔽 E] {f : StrongDual 𝔽 E} {x : E}
    (hf : ‖f‖ = 1) (hx : ‖x‖ = 1)
    (hker : ∀ y : E, f y = 0 → NormedSpace.IsBirkhoffOrthogonal 𝔽 x y) :
    ‖f x‖ = 1 := by
  have hfx_ne : f x ≠ 0 := fun h0 ↦ by
    have hxx : x = 0 := NormedSpace.isBirkhoffOrthogonal_self_iff_eq_zero.mp (hker x h0)
    rw [hxx, norm_zero] at hx
    exact zero_ne_one hx
  have hfx_pos : 0 < ‖f x‖ := norm_pos_iff.mpr hfx_ne
  refine le_antisymm ?_ ?_
  · calc ‖f x‖ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
      _ = 1 := by rw [hf, hx, mul_one]
  · rw [← hf]
    refine ContinuousLinearMap.opNorm_le_bound f (norm_nonneg (f x)) fun y ↦ ?_
    by_cases hfy : f y = 0
    · rw [hfy, norm_zero]
      exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · have hfy_pos : 0 < ‖f y‖ := norm_pos_iff.mpr hfy
      let z : E := y - (f y / f x) • x
      have hfz : f z = 0 := by
        simp only [z, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfx_ne, sub_self]
      have horth := (NormedSpace.isBirkhoffOrthogonal_def.mp (hker z hfz)) (f x / f y)
      have hcancel : (f x / f y) * (f y / f x) = 1 := by field_simp [hfx_ne, hfy]
      have hcomb : x + (f x / f y) • z = (f x / f y) • y := by
        simp only [z, smul_sub, smul_smul, hcancel, one_smul]
        abel
      rw [hx, hcomb, norm_smul, norm_div] at horth
      have hmul := mul_le_mul_of_nonneg_left horth (le_of_lt hfy_pos)
      rw [mul_one, ← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hfy_pos)] at hmul
      exact hmul

private theorem cauchy_schwarz_unit_eq_smul {𝔽 H : Type*} [RCLike 𝔽]
    [NormedAddCommGroup H] [InnerProductSpace 𝔽 H] {v w : H}
    (hv : ‖v‖ = 1) (hw : ‖w‖ ≤ 1) (hinner : ‖⟪v, w⟫_𝔽‖ = 1) :
    ‖w‖ = 1 ∧ ∃ α : 𝔽, ‖α‖ = 1 ∧ v = α • w := by
  have hw_ge : 1 ≤ ‖w‖ := by
    calc (1 : ℝ) = ‖⟪v, w⟫_𝔽‖ := hinner.symm
      _ ≤ ‖v‖ * ‖w‖ := norm_inner_le_norm v w
      _ = ‖w‖ := by rw [hv, one_mul]
  have hw1 : ‖w‖ = 1 := le_antisymm hw hw_ge
  let α : 𝔽 := ⟪w, v⟫_𝔽
  have hα_conj : α = star ⟪v, w⟫_𝔽 := (inner_conj_symm w v).symm
  have hα_norm : ‖α‖ = 1 := by rw [hα_conj, RCLike.star_def, RCLike.norm_conj, hinner]
  have hdiff : ‖v - α • w‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := 𝔽), inner_smul_right, norm_smul, hv, hw1, hα_norm, mul_one]
    have hprod : α * ⟪v, w⟫_𝔽 = 1 := by
      rw [hα_conj, RCLike.star_def, RCLike.conj_mul, hinner]
      norm_num
    rw [hprod, RCLike.one_re]
    ring
  have hv_eq : v = α • w := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
  exact ⟨hw1, α, hα_norm, hv_eq⟩

private theorem outNeighborSet_subset_iff_abstract {𝔽 E H : Type*} [RCLike 𝔽]
    [NormedAddCommGroup E] [NormedSpace 𝔽 E] [NormedAddCommGroup H] [InnerProductSpace 𝔽 H]
    (act : E →ₗ[𝔽] (H →ₗ[𝔽] H))
    (hbound : ∀ (A : E) (u : H), ‖act A u‖ ≤ ‖A‖ * ‖u‖)
    (hatt : ∀ A : E, ∃ u : H, ‖u‖ = 1 ∧ ‖act A u‖ = ‖A‖)
    (hfunc : ∀ u v : H, ∃ f : StrongDual 𝔽 E, ‖f‖ = ‖u‖ * ‖v‖ ∧ ∀ B : E, f B = ⟪v, act B u⟫_𝔽)
    (hbj : ∀ A B : E, NormedSpace.IsBirkhoffOrthogonal 𝔽 A B ↔
      ∃ u : H, ‖u‖ = 1 ∧ ‖act A u‖ = ‖A‖ ∧ ⟪act A u, act B u⟫_𝔽 = 0)
    (hadd_att : ∀ (A : E) {x y : H}, ‖act A x‖ = ‖A‖ * ‖x‖ → ‖act A y‖ = ‖A‖ * ‖y‖ →
      ‖act A (x + y)‖ = ‖A‖ * ‖x + y‖)
    {A₁ A₂ : E} (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0) :
    (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet A₁ ⊆
        (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet A₂ ↔
      (∀ u : H, ‖act A₁ u‖ = ‖A₁‖ * ‖u‖ → ‖act A₂ u‖ = ‖A₂‖ * ‖u‖) ∧
        ∃ α : 𝔽, α ≠ 0 ∧ ∀ u : H, ‖act A₁ u‖ = ‖A₁‖ * ‖u‖ → act A₁ u = α • act A₂ u := by
  constructor
  · intro hsub
    have hn₁ : 0 < ‖A₁‖ := norm_pos_iff.mpr hA₁
    have hn₂ : 0 < ‖A₂‖ := norm_pos_iff.mpr hA₂
    let c₁ : 𝔽 := ((‖A₁‖⁻¹ : ℝ) : 𝔽)
    let c₂ : 𝔽 := ((‖A₂‖⁻¹ : ℝ) : 𝔽)
    have hc₁_ne : c₁ ≠ 0 := by simp [c₁, hn₁.ne']
    have hc₂_ne : c₂ ≠ 0 := by simp [c₂, hn₂.ne']
    let A₁' : E := c₁ • A₁
    let A₂' : E := c₂ • A₂
    have hA₁'_norm : ‖A₁'‖ = 1 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hn₁), inv_mul_cancel₀ hn₁.ne']
    have hA₂'_norm : ‖A₂'‖ = 1 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hn₂), inv_mul_cancel₀ hn₂.ne']
    have hsub' : ∀ B : E, NormedSpace.IsBirkhoffOrthogonal 𝔽 A₁' B →
        NormedSpace.IsBirkhoffOrthogonal 𝔽 A₂' B := fun B hB ↦ by
      rw [NormedSpace.isBirkhoffOrthogonal_smul_left_iff hc₁_ne] at hB
      rw [NormedSpace.isBirkhoffOrthogonal_smul_left_iff hc₂_ne]
      have hmem1 : B ∈ (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet A₁ := by
        rwa [Digraph.mem_outNeighborSet_iff, NormedSpace.spatialOrthoDigraph_adj]
      have hmem2 := hsub hmem1
      rwa [Digraph.mem_outNeighborSet_iff, NormedSpace.spatialOrthoDigraph_adj] at hmem2
    have hatt₁_iff : ∀ x : H, ‖act A₁' x‖ = ‖x‖ ↔ ‖act A₁ x‖ = ‖A₁‖ * ‖x‖ := fun x ↦ by
      have h1 : ‖act A₁' x‖ = ‖A₁‖⁻¹ * ‖act A₁ x‖ := by
        simp only [A₁', map_smul, LinearMap.smul_apply, norm_smul, c₁, RCLike.norm_ofReal,
          abs_of_pos (inv_pos.mpr hn₁)]
      rw [h1]
      exact ⟨fun h ↦ by have := congrArg (‖A₁‖ * ·) h; rwa [← mul_assoc,
        mul_inv_cancel₀ hn₁.ne', one_mul] at this,
        fun h ↦ by rw [h, ← mul_assoc, inv_mul_cancel₀ hn₁.ne', one_mul]⟩
    have hatt₂_iff : ∀ x : H, ‖act A₂' x‖ = ‖x‖ ↔ ‖act A₂ x‖ = ‖A₂‖ * ‖x‖ := fun x ↦ by
      have h1 : ‖act A₂' x‖ = ‖A₂‖⁻¹ * ‖act A₂ x‖ := by
        simp only [A₂', map_smul, LinearMap.smul_apply, norm_smul, c₂, RCLike.norm_ofReal,
          abs_of_pos (inv_pos.mpr hn₂)]
      rw [h1]
      exact ⟨fun h ↦ by have := congrArg (‖A₂‖ * ·) h; rwa [← mul_assoc,
        mul_inv_cancel₀ hn₂.ne', one_mul] at this,
        fun h ↦ by rw [h, ← mul_assoc, inv_mul_cancel₀ hn₂.ne', one_mul]⟩
    have hunit_step : ∀ u : H, ‖u‖ = 1 → ‖act A₁' u‖ = 1 →
        ‖act A₂' u‖ = 1 ∧ ∃ α : 𝔽, ‖α‖ = 1 ∧ act A₁' u = α • act A₂' u := by
      intro u hu hu₁
      obtain ⟨f, hf_norm, hf_apply⟩ := hfunc u (act A₁' u)
      have hf1 : ‖f‖ = 1 := by rw [hf_norm, hu, hu₁, mul_one]
      have hker : ∀ B : E, f B = 0 → NormedSpace.IsBirkhoffOrthogonal 𝔽 A₂' B := fun B hB ↦
        hsub' B ((hbj A₁' B).mpr ⟨u, hu, hu₁.trans hA₁'_norm.symm, by rwa [← hf_apply]⟩)
      have hfA₂ : ‖f A₂'‖ = 1 := norm_apply_eq_one_of_ker_subset_birkhoff hf1 hA₂'_norm hker
      rw [hf_apply] at hfA₂
      have hw_le : ‖act A₂' u‖ ≤ 1 := by
        calc ‖act A₂' u‖ ≤ ‖A₂'‖ * ‖u‖ := hbound A₂' u
          _ = 1 := by rw [hA₂'_norm, hu, mul_one]
      exact cauchy_schwarz_unit_eq_smul hu₁ hw_le hfA₂
    have hvec_step : ∀ x : H, x ≠ 0 → ‖act A₁' x‖ = ‖x‖ →
        ‖act A₂' x‖ = ‖x‖ ∧ ∃ γ : 𝔽, ‖γ‖ = 1 ∧ act A₁' x = γ • act A₂' x := by
      intro x hx hx₁
      have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let s : 𝔽 := ((‖x‖⁻¹ : ℝ) : 𝔽)
      let u : H := s • x
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hxn), inv_mul_cancel₀ hxn.ne']
      have hu₁ : ‖act A₁' u‖ = 1 := by
        simp only [u, map_smul, norm_smul, s, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hxn),
          hx₁, inv_mul_cancel₀ hxn.ne']
      obtain ⟨hu₂, γ, hγ, hrel⟩ := hunit_step u hu hu₁
      have hx₂ : ‖act A₂' x‖ = ‖x‖ := by
        simp only [u, map_smul, norm_smul, s, RCLike.norm_ofReal,
          abs_of_pos (inv_pos.mpr hxn)] at hu₂
        have := congrArg (‖x‖ * ·) hu₂
        rwa [← mul_assoc, mul_inv_cancel₀ hxn.ne', one_mul, mul_one] at this
      have hs_ne : s ≠ 0 := by simp [s, hxn.ne']
      have hrel' : act A₁' x = γ • act A₂' x := by
        simp only [u, map_smul, smul_comm γ s] at hrel
        exact smul_right_injective H hs_ne hrel
      exact ⟨hx₂, γ, hγ, hrel'⟩
    have hM_incl : ∀ x : H, ‖act A₁ x‖ = ‖A₁‖ * ‖x‖ → ‖act A₂ x‖ = ‖A₂‖ * ‖x‖ := by
      intro x hx
      rcases eq_or_ne x 0 with rfl | hx0
      · simp
      · exact (hatt₂_iff x).mp (hvec_step x hx0 ((hatt₁_iff x).mpr hx)).1
    obtain ⟨u₀, hu₀_norm, hu₀_att⟩ := hatt A₁'
    rw [hA₁'_norm] at hu₀_att
    obtain ⟨hu₀_att₂, α₀, hα₀_norm, hα₀_eq⟩ := hunit_step u₀ hu₀_norm hu₀_att
    have hα₀_ne : α₀ ≠ 0 := fun h0 ↦ by simp [h0] at hα₀_norm
    have hconst : ∀ x : H, ‖act A₁' x‖ = ‖x‖ → act A₁' x = α₀ • act A₂' x := by
      intro x hx₁
      rcases eq_or_ne x 0 with rfl | hx0
      · simp
      · obtain ⟨hx₂, γ, _, hγ_eq⟩ := hvec_step x hx0 hx₁
        by_cases hdep : ∃ c : 𝔽, x = c • u₀
        · obtain ⟨c, rfl⟩ := hdep
          rw [(act A₁').map_smul, hα₀_eq, (act A₂').map_smul, smul_comm c α₀]
        · have hsum_ne : x + u₀ ≠ 0 := fun h0 ↦
            hdep ⟨-1, by rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left h0⟩
          have hu₀_att1 : ‖act A₁ u₀‖ = ‖A₁‖ * ‖u₀‖ :=
            (hatt₁_iff u₀).mp (by rw [hu₀_norm]; exact hu₀_att)
          have hsum_att : ‖act A₁' (x + u₀)‖ = ‖x + u₀‖ :=
            (hatt₁_iff (x + u₀)).mpr (hadd_att A₁ ((hatt₁_iff x).mp hx₁) hu₀_att1)
          obtain ⟨_, δ, _, hδ_eq⟩ := hvec_step (x + u₀) hsum_ne hsum_att
          have hlin : (γ - δ) • act A₂' x + (α₀ - δ) • act A₂' u₀ = 0 := by
            rw [(act A₁').map_add, (act A₂').map_add, hγ_eq, hα₀_eq, smul_add] at hδ_eq
            rw [sub_smul, sub_smul]
            have h0 := sub_eq_zero.mpr hδ_eq
            abel_nf at h0 ⊢
            exact h0
          have hγδ : γ = δ := by
            by_contra hne
            have hsub_ne : γ - δ ≠ 0 := sub_ne_zero.mpr hne
            let c : 𝔽 := -(γ - δ)⁻¹ * (α₀ - δ)
            have hact_dep : act A₂' x = c • act A₂' u₀ := by
              have h1 : (γ - δ) • act A₂' x = -((α₀ - δ) • act A₂' u₀) :=
                eq_neg_of_add_eq_zero_left hlin
              have h2 := congrArg ((γ - δ)⁻¹ • ·) h1
              simpa [c, smul_smul, inv_mul_cancel₀ hsub_ne] using h2
            have hcu₀_att : ‖act A₁ ((-c) • u₀)‖ = ‖A₁‖ * ‖(-c) • u₀‖ := by
              rw [map_smul, norm_smul, norm_smul, hu₀_att1]
              ring
            have hy_att₁ : ‖act A₁ (x + (-c) • u₀)‖ = ‖A₁‖ * ‖x + (-c) • u₀‖ :=
              hadd_att A₁ ((hatt₁_iff x).mp hx₁) hcu₀_att
            have hy_att₂ : ‖act A₂' (x + (-c) • u₀)‖ = ‖x + (-c) • u₀‖ :=
              (hatt₂_iff _).mpr (hM_incl _ hy_att₁)
            have hy_zero : act A₂' (x + (-c) • u₀) = 0 := by
              rw [(act A₂').map_add, (act A₂').map_smul, hact_dep, ← add_smul,
                add_neg_cancel, zero_smul]
            rw [hy_zero, norm_zero] at hy_att₂
            have hx_eq : x = c • u₀ := by
              have h0 : x + (-c) • u₀ = 0 := norm_eq_zero.mp hy_att₂.symm
              rw [neg_smul, ← sub_eq_add_neg] at h0
              exact sub_eq_zero.mp h0
            exact hdep ⟨c, hx_eq⟩
          subst hγδ
          rw [sub_self, zero_smul, zero_add] at hlin
          have hau₀_ne : act A₂' u₀ ≠ 0 := by
            intro h0; rw [h0, norm_zero] at hu₀_att₂; exact zero_ne_one hu₀_att₂
          have hα₀_eq_γ : α₀ = γ := sub_eq_zero.mp ((smul_eq_zero.mp hlin).resolve_right hau₀_ne)
          rw [hα₀_eq_γ, hγ_eq]
    let α : 𝔽 := ((‖A₁‖ / ‖A₂‖ : ℝ) : 𝔽) * α₀
    have hα_ne : α ≠ 0 := mul_ne_zero (by simp [hn₁.ne', hn₂.ne']) hα₀_ne
    refine ⟨hM_incl, α, hα_ne, fun u hu ↦ ?_⟩
    have hrel' := hconst u ((hatt₁_iff u).mpr hu)
    simp only [A₁', A₂', map_smul, LinearMap.smul_apply] at hrel'
    have hmul := congrArg (((‖A₁‖ : ℝ) : 𝔽) • ·) hrel'
    simp only [c₁, c₂, smul_smul] at hmul
    have h1 : ((‖A₁‖ : ℝ) : 𝔽) * ((‖A₁‖⁻¹ : ℝ) : 𝔽) = 1 := by
      rw [← RCLike.ofReal_mul, mul_inv_cancel₀ hn₁.ne', RCLike.ofReal_one]
    have h2 : ((‖A₁‖ : ℝ) : 𝔽) * (α₀ * ((‖A₂‖⁻¹ : ℝ) : 𝔽)) = α := by
      simp only [α, div_eq_mul_inv, RCLike.ofReal_mul]
      ring
    rwa [h1, one_smul, h2] at hmul
  · rintro ⟨hM_incl, α, hα_ne, hprop⟩ B hB
    rw [Digraph.mem_outNeighborSet_iff, NormedSpace.spatialOrthoDigraph_adj] at hB ⊢
    obtain ⟨u, hu_norm, hu_att₁, hinner₁⟩ := (hbj A₁ B).mp hB
    have hu_att₁' : ‖act A₁ u‖ = ‖A₁‖ * ‖u‖ := by rw [hu_norm, mul_one]; exact hu_att₁
    have hu_att₂ : ‖act A₂ u‖ = ‖A₂‖ := by
      have h := hM_incl u hu_att₁'
      rwa [hu_norm, mul_one] at h
    have hact_eq : act A₁ u = α • act A₂ u := hprop u hu_att₁'
    rw [hact_eq, inner_smul_left] at hinner₁
    have hconj_ne : starRingEnd 𝔽 α ≠ 0 := by simpa using hα_ne
    have hinner₂ : ⟪act A₂ u, act B u⟫_𝔽 = 0 := (mul_eq_zero.mp hinner₁).resolve_left hconj_ne
    exact (hbj A₂ B).mpr ⟨u, hu_norm, hu_att₂, hinner₂⟩

end AbstractOutNeighbor

/-! ### Section 2: Lemma 3.3 and Corollary 3.4 across all models and ortho-digraphs -/

section Lemma33AndCorollary34

section RCLikeModel

private theorem exists_unit_norm_attaining_fin {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    (open scoped Matrix.Norms.L2Operator in
      ∃ u : EuclideanSpace 𝕜 (Fin n), ‖u‖ = 1 ∧ ‖Matrix.toEuclideanLin A u‖ = ‖A‖) := by
  open scoped Matrix.Norms.L2Operator in
  have hsphere : IsCompact (Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1) :=
    isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1).Nonempty :=
    ⟨EuclideanSpace.single 0 (1 : 𝕜), by simp⟩
  obtain ⟨u, hu_mem, hu_max⟩ := hsphere.exists_isMaxOn hne
    (Matrix.toEuclideanLin A).toContinuousLinearMap.continuous.norm.continuousOn
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu_mem
  refine ⟨u, hu_norm, le_antisymm ?_ ?_⟩
  · simpa [hu_norm, Matrix.l2_opNorm_def] using
      (Matrix.toEuclideanLin A).toContinuousLinearMap.le_opNorm u
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    change ‖Matrix.toEuclideanLin A x‖ ≤ ‖Matrix.toEuclideanLin A u‖ * ‖x‖
    by_cases hx : x = 0
    · simp [hx]
    · have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let y : EuclideanSpace 𝕜 (Fin n) := (‖x‖⁻¹ : ℝ) • x
      have hy_mem : y ∈ Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1 := by
        simp [y, norm_smul, inv_mul_cancel₀ hxp.ne']
      have hle : ‖Matrix.toEuclideanLin A y‖ ≤ ‖Matrix.toEuclideanLin A u‖ := hu_max hy_mem
      have hsc : ‖Matrix.toEuclideanLin A y‖ = ‖x‖⁻¹ * ‖Matrix.toEuclideanLin A x‖ := by
        have : Matrix.toEuclideanLin A y = ((‖x‖⁻¹ : ℝ) : 𝕜) • Matrix.toEuclideanLin A x := by
          simp only [y, RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul]
        rw [this, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hxp)]
      rw [hsc] at hle
      have hmul := mul_le_mul_of_nonneg_left hle hxp.le
      rwa [← mul_assoc, mul_inv_cancel₀ hxp.ne', one_mul, mul_comm] at hmul


open scoped Matrix.Norms.L2Operator

/-- **Lemma 3.3** (`\label{lem1}`, spatial ortho-digraph `Γ₀`) for `M_n(𝕜)` over `[RCLike 𝕜]`
(`ℝ` or `ℂ`): for nonzero matrices `A₁, A₂`, `A₁^⊥ ⊆ A₂^⊥` iff `M_0(A₁) ⊆ M_0(A₂)` and there
exists `α ≠ 0` in `𝕜` such that `A₁ u = α • A₂ u` for all `u ∈ M_0(A₁)`. -/
theorem lemma_3_3_rclike_spatial {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]
    {A₁ A₂ : Matrix (Fin n) (Fin n) 𝕜} (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0) :
    (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet A₁ ⊆
        (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet A₂ ↔
      normAttainingSet A₁ ⊆ normAttainingSet A₂ ∧
        ∃ α : 𝕜, α ≠ 0 ∧ ∀ u ∈ normAttainingSet A₁,
          Matrix.toEuclideanLin A₁ u = α • Matrix.toEuclideanLin A₂ u := by
  have h := outNeighborSet_subset_iff_abstract
    (Matrix.toEuclideanLin (𝕜 := 𝕜) (m := Fin n) (n := Fin n)).toLinearMap
    (fun A u ↦ by
      change ‖Matrix.toEuclideanLin A u‖ ≤ ‖A‖ * ‖u‖
      rw [Matrix.l2_opNorm_def]
      exact (Matrix.toEuclideanLin A).toContinuousLinearMap.le_opNorm u)
    (fun A ↦ exists_unit_norm_attaining_fin A)
    (fun u v ↦ ⟨matrixFunctional u v, norm_matrixFunctional u v,
      fun B ↦ matrixFunctional_apply u v B⟩)
    (fun A B ↦ by
      rw [proposition_3_2_rclike A B]
      refine exists_congr fun u ↦ and_congr_right fun hu_norm ↦ ?_
      rw [mem_normAttainingSet_iff, hu_norm, mul_one, matrixFunctional_apply]
      rfl)
    (fun A {x y} hx hy ↦ (mem_normAttainingSubmodule_iff (A := A)).mp
      ((normAttainingSubmodule A).add_mem
        ((mem_normAttainingSubmodule_iff (A := A)).mpr hx)
        ((mem_normAttainingSubmodule_iff (A := A)).mpr hy)))
    hA₁ hA₂
  rw [h]
  refine and_congr ?_ (exists_congr fun α ↦ and_congr_right fun _ ↦ forall_congr' fun u ↦ ?_)
  · rw [Set.subset_def]
    exact forall_congr' fun u ↦ by simp only [mem_normAttainingSet_iff]; rfl
  · rw [mem_normAttainingSet_iff]; rfl

/-- **Lemma 3.3** (`\label{lem1}`, projective ortho-digraph `Γ`) for `M_n(𝕜)` over `[RCLike 𝕜]`. -/
theorem lemma_3_3_rclike_projective {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]
    {A₁ A₂ : Matrix (Fin n) (Fin n) 𝕜} (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0) :
    (NormedSpace.projectiveOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet
        (Projectivization.mk 𝕜 A₁ hA₁) ⊆
      (NormedSpace.projectiveOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet
        (Projectivization.mk 𝕜 A₂ hA₂) ↔
      normAttainingSet A₁ ⊆ normAttainingSet A₂ ∧
        ∃ α : 𝕜, α ≠ 0 ∧ ∀ u ∈ normAttainingSet A₁,
          Matrix.toEuclideanLin A₁ u = α • Matrix.toEuclideanLin A₂ u := by
  rw [NormedSpace.projectiveOrthoDigraph_outNeighborSet_mk_subset_iff hA₁ hA₂]
  exact lemma_3_3_rclike_spatial hA₁ hA₂

/-- **Lemma 3.3** (`\label{lem1}`, reduced ortho-digraph `Γ̂₀`) for `M_n(𝕜)` over `[RCLike 𝕜]`. -/
theorem lemma_3_3_rclike_reduced {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]
    {A₁ A₂ : Matrix (Fin n) (Fin n) 𝕜} (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0) :
    (NormedSpace.reducedOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet ⟦A₁⟧ ⊆
        (NormedSpace.reducedOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet ⟦A₂⟧ ↔
      normAttainingSet A₁ ⊆ normAttainingSet A₂ ∧
        ∃ α : 𝕜, α ≠ 0 ∧ ∀ u ∈ normAttainingSet A₁,
          Matrix.toEuclideanLin A₁ u = α • Matrix.toEuclideanLin A₂ u := by
  rw [NormedSpace.reducedOrthoDigraph_outNeighborSet_mk_subset_iff]
  exact lemma_3_3_rclike_spatial hA₁ hA₂

/-- **Corollary 3.4** (`\label{cor1}`, spatial ortho-digraph `Γ₀`) for `M_n(𝕜)` over
`[RCLike 𝕜]`. -/
theorem corollary_3_4_rclike_spatial {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]
    {A₁ A₂ : Matrix (Fin n) (Fin n) 𝕜} (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0) :
    (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet A₁ =
        (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet A₂ ↔
      normAttainingSet A₁ = normAttainingSet A₂ ∧
        ∃ α : 𝕜, α ≠ 0 ∧ ∀ u ∈ normAttainingSet A₁,
          Matrix.toEuclideanLin A₁ u = α • Matrix.toEuclideanLin A₂ u := by
  rw [Set.Subset.antisymm_iff, lemma_3_3_rclike_spatial hA₁ hA₂, lemma_3_3_rclike_spatial hA₂ hA₁]
  constructor
  · rintro ⟨⟨h12, α, hα, hprop⟩, ⟨h21, _⟩⟩
    exact ⟨Set.Subset.antisymm h12 h21, α, hα, hprop⟩
  · rintro ⟨heq, α, hα, hprop⟩
    refine ⟨⟨heq.subset, α, hα, hprop⟩, ⟨heq.symm.subset, α⁻¹, inv_ne_zero hα, fun u hu ↦ ?_⟩⟩
    have h1 := hprop u (heq.symm ▸ hu)
    rw [h1, inv_smul_smul₀ hα]

/-- **Corollary 3.4** (`\label{cor1}`, projective ortho-digraph `Γ`) for `M_n(𝕜)` over
`[RCLike 𝕜]`. -/
theorem corollary_3_4_rclike_projective {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]
    {A₁ A₂ : Matrix (Fin n) (Fin n) 𝕜} (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0) :
    (NormedSpace.projectiveOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet
        (Projectivization.mk 𝕜 A₁ hA₁) =
      (NormedSpace.projectiveOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet
        (Projectivization.mk 𝕜 A₂ hA₂) ↔
      normAttainingSet A₁ = normAttainingSet A₂ ∧
        ∃ α : 𝕜, α ≠ 0 ∧ ∀ u ∈ normAttainingSet A₁,
          Matrix.toEuclideanLin A₁ u = α • Matrix.toEuclideanLin A₂ u := by
  rw [NormedSpace.projectiveOrthoDigraph_outNeighborSet_mk_eq_iff hA₁ hA₂]
  exact corollary_3_4_rclike_spatial hA₁ hA₂

/-- **Corollary 3.4** (`\label{cor1}`, reduced ortho-digraph `Γ̂₀`) for `M_n(𝕜)` over
`[RCLike 𝕜]`. -/
theorem corollary_3_4_rclike_reduced {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]
    {A₁ A₂ : Matrix (Fin n) (Fin n) 𝕜} (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0) :
    (NormedSpace.reducedOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet ⟦A₁⟧ =
        (NormedSpace.reducedOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet ⟦A₂⟧ ↔
      normAttainingSet A₁ = normAttainingSet A₂ ∧
        ∃ α : 𝕜, α ≠ 0 ∧ ∀ u ∈ normAttainingSet A₁,
          Matrix.toEuclideanLin A₁ u = α • Matrix.toEuclideanLin A₂ u := by
  rw [NormedSpace.reducedOrthoDigraph_outNeighborSet_mk_eq_iff]
  exact corollary_3_4_rclike_spatial hA₁ hA₂

end RCLikeModel

section ComplexOverRealModel

open scoped Matrix.Norms.L2Operator

private def complexRealMatrixAct (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin 2)) where
  toFun A :=
    { toFun := fun y ↦
        complexPiLpToRealEquiv (Fin n)
          (Matrix.toEuclideanLin A ((complexPiLpToRealEquiv (Fin n)).symm y))
      map_add' := fun y₁ y₂ ↦ by simp [map_add]
      map_smul' := fun r y ↦ by
        simp only [RingHom.id_apply, map_smul]
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul,
          ← RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul] }
  map_add' A₁ A₂ := by ext y p; simp [map_add]
  map_smul' r A := by
    ext y : 1
    have hsmul : ∀ u : EuclideanSpace ℂ (Fin n),
        Matrix.toEuclideanLin (r • A) u = r • Matrix.toEuclideanLin A u := fun u ↦ by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r A, map_smul, LinearMap.smul_apply,
        ← RCLike.real_smul_eq_coe_smul (K := ℂ)]
    change (complexPiLpToRealEquiv (Fin n))
        (Matrix.toEuclideanLin (r • A) ((complexPiLpToRealEquiv (Fin n)).symm y)) =
      r • (complexPiLpToRealEquiv (Fin n))
        (Matrix.toEuclideanLin A ((complexPiLpToRealEquiv (Fin n)).symm y))
    rw [hsmul, map_smul]

/-- **Lemma 3.3** (`\label{lem1}`, spatial ortho-digraph `Γ₀`) for `M_n(ℂ)` viewed as a real
$C^*$-algebra: for nonzero `A₁, A₂`, `A₁^⊥ ⊆ A₂^⊥` over `ℝ` iff `M_0(A₁) ⊆ M_0(A₂)` and there
exists `α ∈ ℝ \ {0}` such that `A₁ u = α • A₂ u` for all `u ∈ M_0(A₁)`. -/
theorem lemma_3_3_complex_real_spatial {n : ℕ} [NeZero n]
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ} (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0) :
    (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet A₁ ⊆
        (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet A₂ ↔
      normAttainingSet A₁ ⊆ normAttainingSet A₂ ∧
        ∃ α : ℝ, α ≠ 0 ∧ ∀ u ∈ normAttainingSet A₁,
          Matrix.toEuclideanLin A₁ u = α • Matrix.toEuclideanLin A₂ u := by
  let e := complexPiLpToRealEquiv (Fin n)
  have hact_apply : ∀ (A : Matrix (Fin n) (Fin n) ℂ) (y : EuclideanSpace ℝ (Fin n × Fin 2)),
      complexRealMatrixAct n A y = e (Matrix.toEuclideanLin A (e.symm y)) := fun _ _ ↦ rfl
  have hact_norm : ∀ (A : Matrix (Fin n) (Fin n) ℂ) (y : EuclideanSpace ℝ (Fin n × Fin 2)),
      ‖complexRealMatrixAct n A y‖ = ‖Matrix.toEuclideanLin A (e.symm y)‖ := fun A y ↦
    e.norm_map _
  have hatt : ∀ A : Matrix (Fin n) (Fin n) ℂ,
      ∃ y : EuclideanSpace ℝ (Fin n × Fin 2), ‖y‖ = 1 ∧ ‖complexRealMatrixAct n A y‖ = ‖A‖ := by
    intro A
    obtain ⟨u, hu_norm, hu_att⟩ := exists_unit_norm_attaining_fin A
    exact ⟨e u, by rw [e.norm_map, hu_norm], by rw [hact_norm, e.symm_apply_apply, hu_att]⟩
  have h := outNeighborSet_subset_iff_abstract (complexRealMatrixAct n)
    (fun A y ↦ by
      have hy_norm : ‖y‖ = ‖e.symm y‖ := (e.symm.norm_map y).symm
      rw [hact_norm, hy_norm, Matrix.l2_opNorm_def]
      exact (Matrix.toEuclideanLin A).toContinuousLinearMap.le_opNorm (e.symm y))
    hatt
    (fun y w ↦ ⟨complexMatrixRealFunctional (e.symm y) (e.symm w),
      by rw [norm_complexMatrixRealFunctional, e.symm.norm_map, e.symm.norm_map],
      fun B ↦ by
        rw [complexMatrixRealFunctional_apply, hact_apply, ← inner_complexPiLpToRealEquiv,
          e.apply_symm_apply]⟩)
    (fun A B ↦ by
      rw [proposition_3_2_complex_real A B]
      constructor
      · rintro ⟨u, hu_norm, hu_att, hu_ker⟩
        refine ⟨e u, by rw [e.norm_map, hu_norm], ?_, ?_⟩
        · rw [hact_norm, e.symm_apply_apply, mem_normAttainingSet_iff.mp hu_att, hu_norm, mul_one]
        · rw [hact_apply, hact_apply, e.symm_apply_apply, inner_complexPiLpToRealEquiv]
          rw [complexMatrixRealFunctional_apply] at hu_ker
          exact hu_ker
      · rintro ⟨y, hy_norm, hy_att, hy_ker⟩
        refine ⟨e.symm y, by rw [e.symm.norm_map, hy_norm], ?_, ?_⟩
        · rw [mem_normAttainingSet_iff, e.symm.norm_map, hy_norm, mul_one, ← hact_norm]
          exact hy_att
        · rw [complexMatrixRealFunctional_apply, ← inner_complexPiLpToRealEquiv]
          exact hy_ker)
    (fun A {x y} hx hy ↦ by
      rw [hact_norm, ← e.symm.norm_map] at hx hy ⊢
      rw [map_add]
      exact (mem_normAttainingSubmodule_iff (A := A)).mp
        ((normAttainingSubmodule A).add_mem
          ((mem_normAttainingSubmodule_iff (A := A)).mpr hx)
          ((mem_normAttainingSubmodule_iff (A := A)).mpr hy)))
    hA₁ hA₂
  rw [h]
  constructor
  · rintro ⟨hM, α, hα, hprop⟩
    refine ⟨fun u hu ↦ ?_, α, hα, fun u hu ↦ ?_⟩
    · rw [mem_normAttainingSet_iff] at hu ⊢
      have h1 := hM (e u) (by rw [hact_norm, e.symm_apply_apply, e.norm_map]; exact hu)
      rwa [hact_norm, e.symm_apply_apply, e.norm_map] at h1
    · rw [mem_normAttainingSet_iff] at hu
      have h1 := hprop (e u) (by rw [hact_norm, e.symm_apply_apply, e.norm_map]; exact hu)
      rw [hact_apply, hact_apply, e.symm_apply_apply, ← map_smul] at h1
      exact e.injective h1
  · rintro ⟨hM, α, hα, hprop⟩
    refine ⟨fun y hy ↦ ?_, α, hα, fun y hy ↦ ?_⟩
    · rw [hact_norm, ← e.symm.norm_map] at hy ⊢
      exact mem_normAttainingSet_iff.mp (hM (mem_normAttainingSet_iff.mpr hy))
    · rw [hact_norm, ← e.symm.norm_map] at hy
      rw [hact_apply, hact_apply, hprop (e.symm y) (mem_normAttainingSet_iff.mpr hy), map_smul]

/-- **Lemma 3.3** (`\label{lem1}`, projective ortho-digraph `Γ`) for `M_n(ℂ)` over `ℝ`. -/
theorem lemma_3_3_complex_real_projective {n : ℕ} [NeZero n]
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ} (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0) :
    (NormedSpace.projectiveOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet
        (Projectivization.mk ℝ A₁ hA₁) ⊆
      (NormedSpace.projectiveOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet
        (Projectivization.mk ℝ A₂ hA₂) ↔
      normAttainingSet A₁ ⊆ normAttainingSet A₂ ∧
        ∃ α : ℝ, α ≠ 0 ∧ ∀ u ∈ normAttainingSet A₁,
          Matrix.toEuclideanLin A₁ u = α • Matrix.toEuclideanLin A₂ u := by
  rw [NormedSpace.projectiveOrthoDigraph_outNeighborSet_mk_subset_iff hA₁ hA₂]
  exact lemma_3_3_complex_real_spatial hA₁ hA₂

/-- **Lemma 3.3** (`\label{lem1}`, reduced ortho-digraph `Γ̂₀`) for `M_n(ℂ)` over `ℝ`. -/
theorem lemma_3_3_complex_real_reduced {n : ℕ} [NeZero n]
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ} (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0) :
    (NormedSpace.reducedOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet ⟦A₁⟧ ⊆
        (NormedSpace.reducedOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet ⟦A₂⟧ ↔
      normAttainingSet A₁ ⊆ normAttainingSet A₂ ∧
        ∃ α : ℝ, α ≠ 0 ∧ ∀ u ∈ normAttainingSet A₁,
          Matrix.toEuclideanLin A₁ u = α • Matrix.toEuclideanLin A₂ u := by
  rw [NormedSpace.reducedOrthoDigraph_outNeighborSet_mk_subset_iff]
  exact lemma_3_3_complex_real_spatial hA₁ hA₂

/-- **Corollary 3.4** (`\label{cor1}`, spatial ortho-digraph `Γ₀`) for `M_n(ℂ)` over `ℝ`. -/
theorem corollary_3_4_complex_real_spatial {n : ℕ} [NeZero n]
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ} (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0) :
    (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet A₁ =
        (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet A₂ ↔
      normAttainingSet A₁ = normAttainingSet A₂ ∧
        ∃ α : ℝ, α ≠ 0 ∧ ∀ u ∈ normAttainingSet A₁,
          Matrix.toEuclideanLin A₁ u = α • Matrix.toEuclideanLin A₂ u := by
  rw [Set.Subset.antisymm_iff, lemma_3_3_complex_real_spatial hA₁ hA₂,
    lemma_3_3_complex_real_spatial hA₂ hA₁]
  constructor
  · rintro ⟨⟨h12, α, hα, hprop⟩, ⟨h21, _⟩⟩
    exact ⟨Set.Subset.antisymm h12 h21, α, hα, hprop⟩
  · rintro ⟨heq, α, hα, hprop⟩
    refine ⟨⟨heq.subset, α, hα, hprop⟩, ⟨heq.symm.subset, α⁻¹, inv_ne_zero hα, fun u hu ↦ ?_⟩⟩
    have h1 := hprop u (heq.symm ▸ hu)
    rw [h1, inv_smul_smul₀ hα]

/-- **Corollary 3.4** (`\label{cor1}`, projective ortho-digraph `Γ`) for `M_n(ℂ)` over `ℝ`. -/
theorem corollary_3_4_complex_real_projective {n : ℕ} [NeZero n]
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ} (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0) :
    (NormedSpace.projectiveOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet
        (Projectivization.mk ℝ A₁ hA₁) =
      (NormedSpace.projectiveOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet
        (Projectivization.mk ℝ A₂ hA₂) ↔
      normAttainingSet A₁ = normAttainingSet A₂ ∧
        ∃ α : ℝ, α ≠ 0 ∧ ∀ u ∈ normAttainingSet A₁,
          Matrix.toEuclideanLin A₁ u = α • Matrix.toEuclideanLin A₂ u := by
  rw [NormedSpace.projectiveOrthoDigraph_outNeighborSet_mk_eq_iff hA₁ hA₂]
  exact corollary_3_4_complex_real_spatial hA₁ hA₂

/-- **Corollary 3.4** (`\label{cor1}`, reduced ortho-digraph `Γ̂₀`) for `M_n(ℂ)` over `ℝ`. -/
theorem corollary_3_4_complex_real_reduced {n : ℕ} [NeZero n]
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ} (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0) :
    (NormedSpace.reducedOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet ⟦A₁⟧ =
        (NormedSpace.reducedOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet ⟦A₂⟧ ↔
      normAttainingSet A₁ = normAttainingSet A₂ ∧
        ∃ α : ℝ, α ≠ 0 ∧ ∀ u ∈ normAttainingSet A₁,
          Matrix.toEuclideanLin A₁ u = α • Matrix.toEuclideanLin A₂ u := by
  rw [NormedSpace.reducedOrthoDigraph_outNeighborSet_mk_eq_iff]
  exact corollary_3_4_complex_real_spatial hA₁ hA₂

end ComplexOverRealModel

section QuatModel

open scoped Matrix.Norms.QuatL2Operator

private def quatMatrixAct (n : ℕ) :
    Matrix (Fin n) (Fin n) ℍ[ℝ] →ₗ[ℝ]
      ((PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) →ₗ[ℝ] (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])) where
  toFun A :=
    { toFun := fun u ↦ WithLp.toLp 2 (A *ᵥ u.ofLp)
      map_add' := fun u₁ u₂ ↦ PiLp.ext fun i ↦ by
        change (A *ᵥ (u₁.ofLp + u₂.ofLp)) i = (A *ᵥ u₁.ofLp) i + (A *ᵥ u₂.ofLp) i
        rw [Matrix.mulVec_add]; rfl
      map_smul' := fun r u ↦ PiLp.ext fun i ↦ by
        change (A *ᵥ (r • u.ofLp)) i = r • (A *ᵥ u.ofLp) i
        simp [Matrix.mulVec, dotProduct, Finset.smul_sum] }
  map_add' A₁ A₂ := by
    ext u : 1
    refine PiLp.ext fun i ↦ ?_
    change ((A₁ + A₂) *ᵥ u.ofLp) i = (A₁ *ᵥ u.ofLp) i + (A₂ *ᵥ u.ofLp) i
    rw [Matrix.add_mulVec]; rfl
  map_smul' r A := by
    ext u : 1
    refine PiLp.ext fun i ↦ ?_
    change ((r • A) *ᵥ u.ofLp) i = r • (A *ᵥ u.ofLp) i
    simp [Matrix.mulVec, dotProduct, Finset.smul_sum]

/-- **Lemma 3.3** (`\label{lem1}`, spatial ortho-digraph `Γ₀`) for `M_n(ℍ)` over `ℝ`: for nonzero
`A₁, A₂`, `A₁^⊥ ⊆ A₂^⊥` iff `M_0(A₁) ⊆ M_0(A₂)` and there exists `α ∈ ℝ \ {0}` such that
`A₁ *ᵥ u = α • (A₂ *ᵥ u)` for all `u ∈ M_0(A₁)`. -/
theorem lemma_3_3_quat_spatial {n : ℕ} [NeZero n]
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0) :
    (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet A₁ ⊆
        (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet A₂ ↔
      quatNormAttainingSet A₁ ⊆ quatNormAttainingSet A₂ ∧
        ∃ α : ℝ, α ≠ 0 ∧ ∀ u ∈ quatNormAttainingSet A₁,
          A₁ *ᵥ u.ofLp = α • (A₂ *ᵥ u.ofLp) := by
  have h := outNeighborSet_subset_iff_abstract (quatMatrixAct n)
    (fun A u ↦ Matrix.quatL2OpNorm_mulVec A u)
    (fun A ↦ Matrix.exists_norm_mulVec_eq_quatL2OpNorm A)
    (fun u v ↦ ⟨quatMatrixRealFunctional u v, norm_quatMatrixRealFunctional u v,
      fun B ↦ quatMatrixRealFunctional_eq_inner u v B⟩)
    (fun A B ↦ by
      rw [proposition_3_2_quat A B]
      refine exists_congr fun u ↦ and_congr_right fun hu_norm ↦ ?_
      rw [mem_quatNormAttainingSet_iff, hu_norm, mul_one, quatMatrixRealFunctional_eq_inner]
      rfl)
    (fun A {x y} hx hy ↦ (mem_quatNormAttainingSubmodule_iff (A := A)).mp
      ((quatNormAttainingSubmodule A).add_mem
        ((mem_quatNormAttainingSubmodule_iff (A := A)).mpr hx)
        ((mem_quatNormAttainingSubmodule_iff (A := A)).mpr hy)))
    hA₁ hA₂
  rw [h]
  refine and_congr ?_ (exists_congr fun α ↦ and_congr_right fun _ ↦ forall_congr' fun u ↦ ?_)
  · rw [Set.subset_def]
    exact forall_congr' fun u ↦ by
      dsimp [quatMatrixAct]
      rw [← mem_quatNormAttainingSet_iff, ← mem_quatNormAttainingSet_iff]
  · dsimp [quatMatrixAct]
    rw [← mem_quatNormAttainingSet_iff]
    refine imp_congr_right fun _ ↦ ?_
    constructor
    · intro heq
      funext i
      exact congrArg (fun v : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ] ↦ v.ofLp i) heq
    · intro heq
      refine PiLp.ext fun i ↦ ?_
      exact congrArg (fun f : Fin n → ℍ[ℝ] ↦ f i) heq

/-- **Lemma 3.3** (`\label{lem1}`, projective ortho-digraph `Γ`) for `M_n(ℍ)` over `ℝ`. -/
theorem lemma_3_3_quat_projective {n : ℕ} [NeZero n]
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0) :
    (NormedSpace.projectiveOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet
        (Projectivization.mk ℝ A₁ hA₁) ⊆
      (NormedSpace.projectiveOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet
        (Projectivization.mk ℝ A₂ hA₂) ↔
      quatNormAttainingSet A₁ ⊆ quatNormAttainingSet A₂ ∧
        ∃ α : ℝ, α ≠ 0 ∧ ∀ u ∈ quatNormAttainingSet A₁,
          A₁ *ᵥ u.ofLp = α • (A₂ *ᵥ u.ofLp) := by
  rw [NormedSpace.projectiveOrthoDigraph_outNeighborSet_mk_subset_iff hA₁ hA₂]
  exact lemma_3_3_quat_spatial hA₁ hA₂

/-- **Lemma 3.3** (`\label{lem1}`, reduced ortho-digraph `Γ̂₀`) for `M_n(ℍ)` over `ℝ`. -/
theorem lemma_3_3_quat_reduced {n : ℕ} [NeZero n]
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0) :
    (NormedSpace.reducedOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet ⟦A₁⟧ ⊆
        (NormedSpace.reducedOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet ⟦A₂⟧ ↔
      quatNormAttainingSet A₁ ⊆ quatNormAttainingSet A₂ ∧
        ∃ α : ℝ, α ≠ 0 ∧ ∀ u ∈ quatNormAttainingSet A₁,
          A₁ *ᵥ u.ofLp = α • (A₂ *ᵥ u.ofLp) := by
  rw [NormedSpace.reducedOrthoDigraph_outNeighborSet_mk_subset_iff]
  exact lemma_3_3_quat_spatial hA₁ hA₂

/-- **Corollary 3.4** (`\label{cor1}`, spatial ortho-digraph `Γ₀`) for `M_n(ℍ)` over `ℝ`. -/
theorem corollary_3_4_quat_spatial {n : ℕ} [NeZero n]
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0) :
    (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet A₁ =
        (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet A₂ ↔
      quatNormAttainingSet A₁ = quatNormAttainingSet A₂ ∧
        ∃ α : ℝ, α ≠ 0 ∧ ∀ u ∈ quatNormAttainingSet A₁,
          A₁ *ᵥ u.ofLp = α • (A₂ *ᵥ u.ofLp) := by
  rw [Set.Subset.antisymm_iff, lemma_3_3_quat_spatial hA₁ hA₂, lemma_3_3_quat_spatial hA₂ hA₁]
  constructor
  · rintro ⟨⟨h12, α, hα, hprop⟩, ⟨h21, _⟩⟩
    exact ⟨Set.Subset.antisymm h12 h21, α, hα, hprop⟩
  · rintro ⟨heq, α, hα, hprop⟩
    refine ⟨⟨heq.subset, α, hα, hprop⟩, ⟨heq.symm.subset, α⁻¹, inv_ne_zero hα, fun u hu ↦ ?_⟩⟩
    have h1 := hprop u (heq.symm ▸ hu)
    rw [h1, inv_smul_smul₀ hα]

/-- **Corollary 3.4** (`\label{cor1}`, projective ortho-digraph `Γ`) for `M_n(ℍ)` over `ℝ`. -/
theorem corollary_3_4_quat_projective {n : ℕ} [NeZero n]
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0) :
    (NormedSpace.projectiveOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet
        (Projectivization.mk ℝ A₁ hA₁) =
      (NormedSpace.projectiveOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet
        (Projectivization.mk ℝ A₂ hA₂) ↔
      quatNormAttainingSet A₁ = quatNormAttainingSet A₂ ∧
        ∃ α : ℝ, α ≠ 0 ∧ ∀ u ∈ quatNormAttainingSet A₁,
          A₁ *ᵥ u.ofLp = α • (A₂ *ᵥ u.ofLp) := by
  rw [NormedSpace.projectiveOrthoDigraph_outNeighborSet_mk_eq_iff hA₁ hA₂]
  exact corollary_3_4_quat_spatial hA₁ hA₂

/-- **Corollary 3.4** (`\label{cor1}`, reduced ortho-digraph `Γ̂₀`) for `M_n(ℍ)` over `ℝ`. -/
theorem corollary_3_4_quat_reduced {n : ℕ} [NeZero n]
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0) :
    (NormedSpace.reducedOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet ⟦A₁⟧ =
        (NormedSpace.reducedOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet ⟦A₂⟧ ↔
      quatNormAttainingSet A₁ = quatNormAttainingSet A₂ ∧
        ∃ α : ℝ, α ≠ 0 ∧ ∀ u ∈ quatNormAttainingSet A₁,
          A₁ *ᵥ u.ofLp = α • (A₂ *ᵥ u.ofLp) := by
  rw [NormedSpace.reducedOrthoDigraph_outNeighborSet_mk_eq_iff]
  exact corollary_3_4_quat_spatial hA₁ hA₂

end QuatModel

end Lemma33AndCorollary34

/-! ### Section 3: Right `ℍ`-submodule `M_0(A)`, Lemma 3.5, and Corollary 3.6 -/

section ChainsAndMaximalChains

section RightQuatSubmodule

open scoped Matrix.Norms.QuatL2Operator

/-- The norm-attaining set `M_0(A)` of `A ∈ M_n(ℍ)` as a right `ℍ`-submodule (`ℍ[ℝ]ᵐᵒᵖ`-submodule)
of `ℍ^n`. -/
def quatNormAttainingRightSubmodule {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) : Submodule ℍ[ℝ]ᵐᵒᵖ (PiLp 2 fun _ : n ↦ ℍ[ℝ]) where
  carrier := quatNormAttainingSet A
  zero_mem' := by
    rw [← coe_quatNormAttainingSubmodule]
    exact (quatNormAttainingSubmodule A).zero_mem
  add_mem' {x y} hx hy := by
    rw [← coe_quatNormAttainingSubmodule] at hx hy ⊢
    exact (quatNormAttainingSubmodule A).add_mem hx hy
  smul_mem' q {u} hu := quatNormAttainingSet_mul_right A hu (MulOpposite.unop q)

@[simp]
theorem coe_quatNormAttainingRightSubmodule {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) :
    (quatNormAttainingRightSubmodule A : Set (PiLp 2 fun _ : n ↦ ℍ[ℝ])) =
      quatNormAttainingSet A := by
  ext x; rfl

@[simp]
theorem mem_quatNormAttainingRightSubmodule_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℍ[ℝ]} {u : PiLp 2 fun _ : n ↦ ℍ[ℝ]} :
    u ∈ quatNormAttainingRightSubmodule A ↔ ‖WithLp.toLp 2 (A *ᵥ u.ofLp)‖ = ‖A‖ * ‖u‖ := by
  simp only [← SetLike.mem_coe, coe_quatNormAttainingRightSubmodule, mem_quatNormAttainingSet_iff]

private def quatPiLpRightLinearEquiv (n : ℕ) :
    (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin n → ℍ[ℝ]ᵐᵒᵖ) where
  toFun x i := MulOpposite.op (x.ofLp i)
  invFun f := WithLp.toLp 2 fun i ↦ MulOpposite.unop (f i)
  left_inv _ := PiLp.ext fun _ ↦ rfl
  right_inv _ := funext fun _ ↦ rfl
  map_add' _ _ := funext fun _ ↦ rfl
  map_smul' _ _ := funext fun _ ↦ rfl

/-- `ℍ^n` (`PiLp 2`) is finite-dimensional as a right `ℍ`-module (`ℍ[ℝ]ᵐᵒᵖ`-module). -/
theorem finiteDimensional_quatPiLp_right (n : ℕ) :
    FiniteDimensional ℍ[ℝ]ᵐᵒᵖ (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :=
  Module.Finite.equiv (quatPiLpRightLinearEquiv n).symm

theorem finrank_quatPiLp_right (n : ℕ) :
    Module.finrank ℍ[ℝ]ᵐᵒᵖ (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) = n := by
  rw [(quatPiLpRightLinearEquiv n).finrank_eq, Module.finrank_fin_fun]

end RightQuatSubmodule

section StrictMonoNatArithmetic

private theorem strictMono_fin_bound_and_eq {m n : ℕ} {d : Fin m → ℕ}
    (hpos : ∀ i : Fin m, 1 ≤ d i) (hle : ∀ i : Fin m, d i ≤ n)
    (hmono : StrictMono d) :
    m ≤ n ∧ (m = n → ∀ i : Fin m, d i = i.1 + 1) := by
  have hge : ∀ k : ℕ, (hk : k < m) → k + 1 ≤ d ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; exact hpos ⟨0, hk⟩
    | succ k ih =>
      intro hk
      have hk' : k < m := Nat.lt_of_succ_lt hk
      have hprev := ih hk'
      have hlt : d ⟨k, hk'⟩ < d ⟨k + 1, hk⟩ := hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      omega
  have hm_le : m ≤ n := by
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · exact Nat.zero_le n
    · have h1 := hge (m - 1) (Nat.sub_lt hm_pos Nat.one_pos)
      have h2 := hle ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩
      omega
  refine ⟨hm_le, fun hmn ⟨i, hi⟩ ↦ ?_⟩
  subst hmn
  dsimp only
  have hlow := hge i hi
  by_contra hne
  have hge2 : i + 2 ≤ d ⟨i, hi⟩ := by omega
  have hshift : ∀ r : ℕ, (hr : i + r < m) → i + r + 2 ≤ d ⟨i + r, hr⟩ := by
    intro r
    induction r with
    | zero => intro hr; simpa using hge2
    | succ r ih =>
      intro hr
      have hr' : i + r < m := by omega
      have hprev := ih hr'
      have hlt : d ⟨i + r, hr'⟩ < d ⟨i + (r + 1), hr⟩ := hmono (Fin.mk_lt_mk.mpr (by omega))
      omega
  have hr_lt : i + (m - 1 - i) < m := by omega
  have hm1_lt : m - 1 < m := by omega
  have hend := hshift (m - 1 - i) hr_lt
  have hidx : (⟨i + (m - 1 - i), hr_lt⟩ : Fin m) = ⟨m - 1, hm1_lt⟩ := by
    ext; dsimp; omega
  rw [hidx] at hend
  have hub := hle ⟨m - 1, hm1_lt⟩
  omega

theorem exists_gap_of_strictMono_lt {m n : ℕ} (hm_pos : 0 < m) (hmn : m < n)
    {d : Fin m → ℕ} (_hmono : StrictMono d) (hd0 : d ⟨0, hm_pos⟩ = 1)
    (hdlast : d ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩ = n) :
    ∃ (k : ℕ) (hk : k + 1 < m), d ⟨k, Nat.lt_of_succ_lt hk⟩ + 1 < d ⟨k + 1, hk⟩ := by
  by_contra hnogap
  push Not at hnogap
  have hstep : ∀ k : ℕ, (hk : k < m) → d ⟨k, hk⟩ ≤ k + 1 := by
    intro k
    induction k with
    | zero => intro hk; simp [hd0]
    | succ k ih =>
      intro hk
      have h1 := ih (Nat.lt_of_succ_lt hk)
      have h2 := hnogap k hk
      omega
  have hlast := hstep (m - 1) (Nat.sub_lt hm_pos Nat.one_pos)
  rw [hdlast] at hlast
  omega

end StrictMonoNatArithmetic

section ChainLengthLemmas

/-- Strict inclusion `A₁^⊥ ⊂ A₂^⊥` in `Γ₀` of `M_n(𝕜)` over `[RCLike 𝕜]` forces strict inclusion
`M_0(A₁) < M_0(A₂)` of norm-attaining subspaces. -/
theorem ssubset_normAttainingSubmodule_of_rclike {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]
    {A₁ A₂ : Matrix (Fin n) (Fin n) 𝕜} (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0)
    (hss : (open scoped Matrix.Norms.L2Operator in
      (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet A₁ ⊂
        (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet A₂)) :
    (open scoped Matrix.Norms.L2Operator in
      normAttainingSubmodule A₁ < normAttainingSubmodule A₂) := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨hsub, hne⟩ := Set.ssubset_iff_subset_ne.mp hss
  obtain ⟨hM_sub, α, hα, hprop⟩ := (lemma_3_3_rclike_spatial hA₁ hA₂).mp hsub
  have hle : normAttainingSubmodule A₁ ≤ normAttainingSubmodule A₂ := by
    rw [← SetLike.coe_subset_coe, coe_normAttainingSubmodule, coe_normAttainingSubmodule]
    exact hM_sub
  refine lt_of_le_of_ne hle fun hEq ↦ hne ?_
  have hset : normAttainingSet A₁ = normAttainingSet A₂ := by
    rw [← coe_normAttainingSubmodule, ← coe_normAttainingSubmodule, hEq]
  exact (corollary_3_4_rclike_spatial hA₁ hA₂).mpr ⟨hset, α, hα, hprop⟩

/-- Strict inclusion `A₁^⊥ ⊂ A₂^⊥` in `Γ₀` of `M_n(ℂ)` over `ℝ` forces strict inclusion
`M_0(A₁) < M_0(A₂)` of norm-attaining subspaces. -/
theorem ssubset_normAttainingSubmodule_of_complex_real {n : ℕ} [NeZero n]
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ} (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0)
    (hss : (open scoped Matrix.Norms.L2Operator in
      (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet A₁ ⊂
        (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet A₂)) :
    (open scoped Matrix.Norms.L2Operator in
      normAttainingSubmodule A₁ < normAttainingSubmodule A₂) := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨hsub, hne⟩ := Set.ssubset_iff_subset_ne.mp hss
  obtain ⟨hM_sub, α, hα, hprop⟩ := (lemma_3_3_complex_real_spatial hA₁ hA₂).mp hsub
  have hle : normAttainingSubmodule A₁ ≤ normAttainingSubmodule A₂ := by
    rw [← SetLike.coe_subset_coe, coe_normAttainingSubmodule, coe_normAttainingSubmodule]
    exact hM_sub
  refine lt_of_le_of_ne hle fun hEq ↦ hne ?_
  have hset : normAttainingSet A₁ = normAttainingSet A₂ := by
    rw [← coe_normAttainingSubmodule, ← coe_normAttainingSubmodule, hEq]
  exact (corollary_3_4_complex_real_spatial hA₁ hA₂).mpr ⟨hset, α, hα, hprop⟩

/-- Strict inclusion `A₁^⊥ ⊂ A₂^⊥` in `Γ₀` of `M_n(ℍ)` over `ℝ` forces strict inclusion
`M_0(A₁) < M_0(A₂)` of right `ℍ`-module norm-attaining subspaces. -/
theorem ssubset_quatNormAttainingRightSubmodule {n : ℕ} [NeZero n]
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0)
    (hss : (open scoped Matrix.Norms.QuatL2Operator in
      (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet A₁ ⊂
        (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet A₂)) :
    (open scoped Matrix.Norms.QuatL2Operator in
      quatNormAttainingRightSubmodule A₁ < quatNormAttainingRightSubmodule A₂) := by
  open scoped Matrix.Norms.QuatL2Operator in
  obtain ⟨hsub, hne⟩ := Set.ssubset_iff_subset_ne.mp hss
  obtain ⟨hM_sub, α, hα, hprop⟩ := (lemma_3_3_quat_spatial hA₁ hA₂).mp hsub
  have hle : quatNormAttainingRightSubmodule A₁ ≤ quatNormAttainingRightSubmodule A₂ := by
    rw [← SetLike.coe_subset_coe, coe_quatNormAttainingRightSubmodule,
      coe_quatNormAttainingRightSubmodule]
    exact hM_sub
  refine lt_of_le_of_ne hle fun hEq ↦ hne ?_
  have hset : quatNormAttainingSet A₁ = quatNormAttainingSet A₂ := by
    rw [← coe_quatNormAttainingRightSubmodule, ← coe_quatNormAttainingRightSubmodule, hEq]
  exact (corollary_3_4_quat_spatial hA₁ hA₂).mpr ⟨hset, α, hα, hprop⟩

theorem finrank_normAttainingSubmodule_pos {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) 𝕜} (_ : A ≠ 0) :
    (open scoped Matrix.Norms.L2Operator in 1 ≤ Module.finrank 𝕜 (normAttainingSubmodule A)) := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨u, hu_norm, hu_att'⟩ := exists_unit_norm_attaining_fin A
  have hu_att : u ∈ normAttainingSubmodule A := by
    rw [mem_normAttainingSubmodule_iff, hu_norm, mul_one]; exact hu_att'
  have hu_ne : (⟨u, hu_att⟩ : normAttainingSubmodule A) ≠ 0 := fun h0 ↦ by
    have : u = 0 := congrArg Subtype.val h0
    rw [this, norm_zero] at hu_norm
    exact zero_ne_one hu_norm
  have : Nontrivial (normAttainingSubmodule A) := ⟨⟨⟨u, hu_att⟩, 0, hu_ne⟩⟩
  exact Nat.succ_le_of_lt Module.finrank_pos

theorem finrank_quatNormAttainingRightSubmodule_pos {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℍ[ℝ]} :
    (open scoped Matrix.Norms.QuatL2Operator in
      1 ≤ Module.finrank ℍ[ℝ]ᵐᵒᵖ (quatNormAttainingRightSubmodule A)) := by
  open scoped Matrix.Norms.QuatL2Operator in
  obtain ⟨u, hu_norm, hu_att⟩ := Matrix.exists_norm_mulVec_eq_quatL2OpNorm A
  have hu_mem : u ∈ quatNormAttainingRightSubmodule A := by
    rw [mem_quatNormAttainingRightSubmodule_iff, hu_norm, mul_one]
    exact hu_att
  have hu_ne : (⟨u, hu_mem⟩ : quatNormAttainingRightSubmodule A) ≠ 0 := fun h0 ↦ by
    have : u = 0 := congrArg Subtype.val h0
    rw [this, norm_zero] at hu_norm
    exact zero_ne_one hu_norm
  have : Nontrivial (quatNormAttainingRightSubmodule A) := ⟨⟨⟨u, hu_mem⟩, 0, hu_ne⟩⟩
  have := finiteDimensional_quatPiLp_right n
  exact Nat.succ_le_of_lt Module.finrank_pos

/-- **Lemma 3.5** for `M_n(𝕜)` over `[RCLike 𝕜]` (`ℝ` or `ℂ`): any ordered chain
`A : Fin m → M_n(𝕜)` of nonzero matrices with strictly increasing out-neighborhoods satisfies
`m ≤ n`, and if `m = n`, then `finrank_𝕜 M_0(A i) = i + 1` for all `i : Fin m`. -/
theorem lemma_3_5_rclike {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} [NeZero n]
    (A : Fin m → Matrix (Fin n) (Fin n) 𝕜) (hA : ∀ i, A i ≠ 0)
    (hchain : ∀ i j : Fin m, i < j →
      (open scoped Matrix.Norms.L2Operator in
        (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (A i) ⊂
          (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (A j))) :
    m ≤ n ∧ (m = n → ∀ i : Fin m,
      (open scoped Matrix.Norms.L2Operator in
        Module.finrank 𝕜 (normAttainingSubmodule (A i)) = i.1 + 1)) := by
  open scoped Matrix.Norms.L2Operator in
  refine strictMono_fin_bound_and_eq
    (fun i ↦ finrank_normAttainingSubmodule_pos (hA i))
    (fun i ↦ (Submodule.finrank_le (normAttainingSubmodule (A i))).trans_eq
      (finrank_euclideanSpace_fin (𝕜 := 𝕜) (n := n)))
    (fun i j hij ↦ Submodule.finrank_lt_finrank_of_lt
      (ssubset_normAttainingSubmodule_of_rclike (hA i) (hA j) (hchain i j hij)))

/-- **Lemma 3.5** for `M_n(ℂ)` viewed over `ℝ`: any ordered chain
`A : Fin m → M_n(ℂ)` of nonzero matrices with strictly increasing real out-neighborhoods satisfies
`m ≤ n`, and if `m = n`, then `finrank_ℂ M_0(A i) = i + 1` for all `i : Fin m`. -/
theorem lemma_3_5_complex_real {n m : ℕ} [NeZero n]
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ i, A i ≠ 0)
    (hchain : ∀ i j : Fin m, i < j →
      (open scoped Matrix.Norms.L2Operator in
        (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet (A i) ⊂
          (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet (A j))) :
    m ≤ n ∧ (m = n → ∀ i : Fin m,
      (open scoped Matrix.Norms.L2Operator in
        Module.finrank ℂ (normAttainingSubmodule (A i)) = i.1 + 1)) := by
  open scoped Matrix.Norms.L2Operator in
  refine strictMono_fin_bound_and_eq
    (fun i ↦ finrank_normAttainingSubmodule_pos (hA i))
    (fun i ↦ (Submodule.finrank_le (normAttainingSubmodule (A i))).trans_eq
      (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := n)))
    (fun i j hij ↦ Submodule.finrank_lt_finrank_of_lt
      (ssubset_normAttainingSubmodule_of_complex_real (hA i) (hA j) (hchain i j hij)))

/-- **Lemma 3.5** for `M_n(ℍ)` over `ℝ`: any ordered chain `A : Fin m → M_n(ℍ)`
of nonzero matrices with strictly increasing out-neighborhoods satisfies `m ≤ n`, and if `m = n`,
then the right `ℍ`-dimension `finrank_{ℍᵐᵒᵖ} M_0(A i)` equals `i + 1` for all `i : Fin m`. -/
theorem lemma_3_5_quat {n m : ℕ} [NeZero n]
    (A : Fin m → Matrix (Fin n) (Fin n) ℍ[ℝ]) (hA : ∀ i, A i ≠ 0)
    (hchain : ∀ i j : Fin m, i < j →
      (open scoped Matrix.Norms.QuatL2Operator in
        (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet (A i) ⊂
          (NormedSpace.spatialOrthoDigraph ℝ
            (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet (A j))) :
    m ≤ n ∧ (m = n → ∀ i : Fin m,
      (open scoped Matrix.Norms.QuatL2Operator in
        Module.finrank ℍ[ℝ]ᵐᵒᵖ (quatNormAttainingRightSubmodule (A i)) = i.1 + 1)) := by
  open scoped Matrix.Norms.QuatL2Operator in
  have := finiteDimensional_quatPiLp_right n
  refine strictMono_fin_bound_and_eq
    (fun _ ↦ finrank_quatNormAttainingRightSubmodule_pos)
    (fun i ↦ (Submodule.finrank_le (quatNormAttainingRightSubmodule (A i))).trans_eq
      (finrank_quatPiLp_right n))
    (fun i j hij ↦ Submodule.finrank_lt_finrank_of_lt
      (ssubset_quatNormAttainingRightSubmodule (hA i) (hA j) (hchain i j hij)))

end ChainLengthLemmas

/-! ### Section 5: Scalar multiples of unitaries and `M_0(A) = ⊤` -/

section ScalarUnitary

/-- A matrix `A ∈ M_n(R)` is a nonzero `𝔽`-scalar multiple of a unitary matrix in `U_n(R)`. -/
def IsNonzeroScalarUnitary (𝔽 : Type*) {R : Type*} {n : ℕ}
    [Semiring 𝔽] [Ring R] [StarRing R] [SMul 𝔽 (Matrix (Fin n) (Fin n) R)]
    (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ (c : 𝔽) (U : unitary (Matrix (Fin n) (Fin n) R)), c ≠ 0 ∧ A = c • U.1

theorem isNonzeroScalarUnitary_def (𝔽 : Type*) {R : Type*} {n : ℕ}
    [Semiring 𝔽] [Ring R] [StarRing R] [SMul 𝔽 (Matrix (Fin n) (Fin n) R)]
    (A : Matrix (Fin n) (Fin n) R) :
    IsNonzeroScalarUnitary 𝔽 A =
      ∃ (c : 𝔽) (U : unitary (Matrix (Fin n) (Fin n) R)), c ≠ 0 ∧ A = c • U.1 := by rfl

@[simp]
theorem isNonzeroScalarUnitary_iff {𝔽 R : Type*} {n : ℕ}
    [Semiring 𝔽] [Ring R] [StarRing R] [SMul 𝔽 (Matrix (Fin n) (Fin n) R)]
    {A : Matrix (Fin n) (Fin n) R} :
    IsNonzeroScalarUnitary 𝔽 A ↔
      ∃ (c : 𝔽) (U : unitary (Matrix (Fin n) (Fin n) R)), c ≠ 0 ∧ A = c • U.1 := by
  exact Iff.rfl

section RCLikeUnitary

open scoped Matrix.Norms.L2Operator

private theorem unitary_mul_toEuclideanLin_norm {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (U : unitary (Matrix (Fin n) (Fin n) 𝕜)) (x : EuclideanSpace 𝕜 (Fin n)) :
    ‖Matrix.toEuclideanLin U.1 x‖ = ‖x‖ := by
  let T := Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin n)
  have hUU : U.1ᴴ * U.1 = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact U.2.1
  have hcomp : T U.1ᴴ (T U.1 x) = x := by
    change Matrix.toEuclideanLin U.1ᴴ (Matrix.toEuclideanLin U.1 x) = x
    ext i
    change (U.1ᴴ *ᵥ (U.1 *ᵥ x.ofLp)) i = x.ofLp i
    rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  have h1 : ⟪T U.1 x, T U.1 x⟫_𝕜 = ⟪x, x⟫_𝕜 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, Matrix.star_eq_conjTranspose, hcomp]
  have hre := congrArg RCLike.re h1
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
    ← RCLike.ofReal_pow, RCLike.ofReal_re, RCLike.ofReal_re] at hre
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hre

/-- Over `[RCLike 𝕜]`, a nonzero matrix `A ∈ M_n(𝕜)` is a nonzero `𝕜`-scalar multiple of a unitary
matrix iff `M_0(A) = ⊤`. -/
theorem isNonzeroScalarUnitary_rclike_iff_normAttainingSubmodule_eq_top
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A ≠ 0) :
    IsNonzeroScalarUnitary 𝕜 A ↔ normAttainingSubmodule A = ⊤ := by
  constructor
  · rintro ⟨c, U, _, rfl⟩
    have hU_norm : ‖(U.1 : Matrix (Fin n) (Fin n) 𝕜)‖ = 1 := CStarRing.norm_coe_unitary U
    ext x
    simp only [Submodule.mem_top, mem_normAttainingSubmodule_iff, map_smul,
      LinearMap.smul_apply, norm_smul, hU_norm, mul_one, unitary_mul_toEuclideanLin_norm]
  · intro htop
    have hn : 0 < ‖A‖ := norm_pos_iff.mpr hA
    let U₀ : Matrix (Fin n) (Fin n) 𝕜 := ((‖A‖⁻¹ : ℝ) : 𝕜) • A
    have hker : Aᴴ * A - ((‖A‖ ^ 2 : ℝ) : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜) = 0 := by
      have hset : normAttainingSet A = Set.univ := by
        rw [← coe_normAttainingSubmodule, htop]; ext u; simp
      rw [lemma_3_1_rclike] at hset
      apply Matrix.toEuclideanLin.injective
      rw [map_zero]
      refine LinearMap.ext fun x ↦ LinearMap.mem_ker.mp ?_
      have hx : x ∈ (LinearMap.ker (Matrix.toEuclideanLin
          (Aᴴ * A - ((‖A‖ ^ 2 : ℝ) : 𝕜) • 1)) : Set _) := by rw [hset]; trivial
      exact hx
    have hAA : Aᴴ * A = ((‖A‖ ^ 2 : ℝ) : 𝕜) • 1 := sub_eq_zero.mp hker
    have hU₀_left : star U₀ * U₀ = 1 := by
      rw [Matrix.star_eq_conjTranspose]
      simp only [U₀, Matrix.conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hAA]
      have h1 : ((‖A‖⁻¹ : ℝ) : 𝕜) * (((‖A‖⁻¹ : ℝ) : 𝕜) * ((‖A‖ ^ 2 : ℝ) : 𝕜)) = 1 := by
        rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
        have : ‖A‖⁻¹ * (‖A‖⁻¹ * ‖A‖ ^ 2) = 1 := by field_simp [hn.ne']
        rw [this, RCLike.ofReal_one]
      rw [h1, one_smul]
    have hU₀_right : U₀ * star U₀ = 1 := mul_eq_one_comm.mp hU₀_left
    refine ⟨((‖A‖ : ℝ) : 𝕜), ⟨U₀, Unitary.mem_iff.mpr ⟨hU₀_left, hU₀_right⟩⟩,
      by simp [hn.ne'], ?_⟩
    simp only [U₀, smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hn.ne',
      RCLike.ofReal_one, one_smul]

/-- For `M_n(ℂ)` viewed over `ℝ`, a nonzero matrix `A ∈ M_n(ℂ)` is a nonzero `ℝ`-scalar multiple
of a unitary matrix iff `M_0(A) = ⊤`. -/
theorem isNonzeroScalarUnitary_complex_real_iff_normAttainingSubmodule_eq_top
    {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℂ} (hA : A ≠ 0) :
    IsNonzeroScalarUnitary ℝ A ↔ normAttainingSubmodule A = ⊤ := by
  constructor
  · rintro ⟨r, U, _, rfl⟩
    have hU_norm : ‖(U.1 : Matrix (Fin n) (Fin n) ℂ)‖ = 1 := CStarRing.norm_coe_unitary U
    ext x
    have hsmul : r • (U.1 : Matrix (Fin n) (Fin n) ℂ) = (r : ℂ) • U.1 :=
      RCLike.real_smul_eq_coe_smul (K := ℂ) r U.1
    simp only [Submodule.mem_top, mem_normAttainingSubmodule_iff, hsmul, map_smul,
      LinearMap.smul_apply, norm_smul, hU_norm, mul_one, unitary_mul_toEuclideanLin_norm]
  · intro htop
    have hn : 0 < ‖A‖ := norm_pos_iff.mpr hA
    obtain ⟨c, U, _, hEq⟩ :=
      (isNonzeroScalarUnitary_rclike_iff_normAttainingSubmodule_eq_top hA).mpr htop
    have hnorm_c : ‖c‖ = ‖A‖ := by
      have := (congrArg norm hEq).symm
      rwa [norm_smul, CStarRing.norm_coe_unitary U, mul_one] at this
    let phase : ℂ := ((‖A‖⁻¹ : ℝ) : ℂ) * c
    have hphase_unit : phase * star phase = 1 := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [phase, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
        hnorm_c, inv_mul_cancel₀ hn.ne', one_pow, Complex.ofReal_one]
    let W : Matrix (Fin n) (Fin n) ℂ := phase • U.1
    have hW_mem : W ∈ unitary (Matrix (Fin n) (Fin n) ℂ) := by
      rw [Unitary.mem_iff]
      have h1 : star W * W = 1 := by
        dsimp [W]
        rw [StarModule.star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          mul_comm (star phase) phase, hphase_unit, one_smul, U.2.1]
      exact ⟨h1, mul_eq_one_comm.mp h1⟩
    refine ⟨‖A‖, ⟨W, hW_mem⟩, hn.ne', ?_⟩
    have hw_eq : (‖A‖ : ℝ) • W = c • U.1 := by
      ext i j
      simp [W, phase, Complex.real_smul, ← mul_assoc,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hn.ne')]
    rw [hw_eq]
    exact hEq

/-- Unitary bi-multiplication `X ↦ U X Vᴴ` as an `𝔽`-linear isometry of `M_n(𝕜)` in the `ℓ²`
operator norm. -/
@[expose]
def unitaryBiMulLinearIsometryRCLike {𝕜 𝔽 : Type*} [RCLike 𝕜] [RCLike 𝔽] {n : ℕ}
    [NormedSpace 𝔽 (Matrix (Fin n) (Fin n) 𝕜)]
    (hsmul_mul : ∀ (c : 𝔽) (X Y : Matrix (Fin n) (Fin n) 𝕜),
      c • (X * Y) = X * (c • Y) ∧ (c • X) * Y = c • (X * Y))
    (U V : unitary (Matrix (Fin n) (Fin n) 𝕜)) :
    Matrix (Fin n) (Fin n) 𝕜 ≃ₗᵢ[𝔽] Matrix (Fin n) (Fin n) 𝕜 where
  toFun X := U.1 * X * V.1ᴴ
  invFun Y := U.1ᴴ * Y * V.1
  left_inv X := by
    have hUU : U.1ᴴ * U.1 = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact U.2.1
    have hVV : V.1ᴴ * V.1 = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact V.2.1
    calc U.1ᴴ * (U.1 * X * V.1ᴴ) * V.1
        = (U.1ᴴ * U.1) * X * (V.1ᴴ * V.1) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [hUU, hVV, Matrix.one_mul, Matrix.mul_one]
  right_inv Y := by
    have hUU : U.1 * U.1ᴴ = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact U.2.2
    have hVV : V.1 * V.1ᴴ = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact V.2.2
    calc U.1 * (U.1ᴴ * Y * V.1) * V.1ᴴ
        = (U.1 * U.1ᴴ) * Y * (V.1 * V.1ᴴ) := by simp only [Matrix.mul_assoc]
      _ = Y := by rw [hUU, hVV, Matrix.one_mul, Matrix.mul_one]
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    simp only [RingHom.id_apply]
    rw [← (hsmul_mul c U.1 X).1, (hsmul_mul c (U.1 * X) V.1ᴴ).2]
  norm_map' X := by
    have hnorm_mul : ∀ (W : unitary (Matrix (Fin n) (Fin n) 𝕜)) (M : Matrix (Fin n) (Fin n) 𝕜),
        ‖W.1 * M‖ = ‖M‖ := fun W M ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [sq, sq, ← Matrix.l2_opNorm_conjTranspose_mul_self,
        ← Matrix.l2_opNorm_conjTranspose_mul_self]
      have hWW : W.1ᴴ * W.1 = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact W.2.1
      have : (W.1 * M)ᴴ * (W.1 * M) = Mᴴ * M := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Mᴴ, ← Matrix.mul_assoc W.1ᴴ, hWW,
          Matrix.one_mul]
      rw [this]
    have hnorm_right : ∀ (M : Matrix (Fin n) (Fin n) 𝕜) (W : unitary (Matrix (Fin n) (Fin n) 𝕜)),
        ‖M * W.1‖ = ‖M‖ := fun M W ↦ by
      rw [← Matrix.l2_opNorm_conjTranspose (M * W.1), Matrix.conjTranspose_mul]
      have hstar : W.1ᴴ = (star W : unitary (Matrix (Fin n) (Fin n) 𝕜)).1 := rfl
      rw [hstar, hnorm_mul (star W) Mᴴ, Matrix.l2_opNorm_conjTranspose]
    change ‖U.1 * X * V.1ᴴ‖ = ‖X‖
    have hVstar : V.1ᴴ = (star V : unitary (Matrix (Fin n) (Fin n) 𝕜)).1 := rfl
    rw [hVstar, hnorm_right _ (star V), hnorm_mul U X]

end RCLikeUnitary

section QuatUnitary

open scoped Matrix.Norms.QuatL2Operator

/-- For `M_n(ℍ)` over `ℝ`, a nonzero matrix `A ∈ M_n(ℍ)` is a nonzero `ℝ`-scalar multiple of a
unitary matrix iff `M_0(A) = ⊤`. -/
theorem isNonzeroScalarUnitary_quat_iff_quatNormAttainingRightSubmodule_eq_top
    {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hA : A ≠ 0) :
    IsNonzeroScalarUnitary ℝ A ↔ quatNormAttainingRightSubmodule A = ⊤ := by
  constructor
  · rintro ⟨r, U, _, rfl⟩
    have hU_norm : ‖(U.1 : Matrix (Fin n) (Fin n) ℍ[ℝ])‖ = 1 :=
      Matrix.quatL2OpNorm_unitary_eq_one U
    have hU_vec : ∀ x : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ],
        ‖WithLp.toLp 2 (U.1 *ᵥ x.ofLp)‖ = ‖x‖ := fun x ↦ by
      refine le_antisymm (by simpa [hU_norm] using Matrix.quatL2OpNorm_mulVec U.1 x) ?_
      have hUU : U.1ᴴ * U.1 = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact U.2.1
      have hx : x = WithLp.toLp 2 (U.1ᴴ *ᵥ (WithLp.toLp 2 (U.1 *ᵥ x.ofLp)).ofLp) :=
        PiLp.ext fun i ↦ by
          change x.ofLp i = (U.1ᴴ *ᵥ (U.1 *ᵥ x.ofLp)) i
          rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
      have hU' : ‖U.1ᴴ‖ = 1 := by rw [Matrix.quatL2OpNorm_conjTranspose, hU_norm]
      conv_lhs => rw [hx]
      simpa [hU'] using Matrix.quatL2OpNorm_mulVec U.1ᴴ (WithLp.toLp 2 (U.1 *ᵥ x.ofLp))
    ext x
    have hsmul : WithLp.toLp 2 ((r • U.1) *ᵥ x.ofLp) = r • WithLp.toLp 2 (U.1 *ᵥ x.ofLp) :=
      PiLp.ext fun i ↦ by
        change ((r • U.1) *ᵥ x.ofLp) i = r • (U.1 *ᵥ x.ofLp) i
        simp [Matrix.mulVec, dotProduct, Finset.smul_sum]
    simp only [Submodule.mem_top, mem_quatNormAttainingRightSubmodule_iff,
      hsmul, norm_smul, hU_norm, mul_one, hU_vec]
  · intro htop
    have hn : 0 < ‖A‖ := norm_pos_iff.mpr hA
    let U₀ : Matrix (Fin n) (Fin n) ℍ[ℝ] := (‖A‖⁻¹ : ℝ) • A
    have hAA : Aᴴ * A = ((‖A‖ ^ 2 : ℝ) : ℍ[ℝ]) • 1 := by
      let M : Matrix (Fin n) (Fin n) ℍ[ℝ] := Aᴴ * A - ((‖A‖ ^ 2 : ℝ) : ℍ[ℝ]) • 1
      have hM0 : M = 0 := Matrix.ext fun r c ↦ by
        have hmem : WithLp.toLp 2 (Pi.single c (1 : ℍ[ℝ])) ∈ quatNormAttainingSet A := by
          rw [← coe_quatNormAttainingRightSubmodule, htop]; trivial
        have hv := congrFun ((lemma_3_1_quat A _).mp hmem) r
        simpa [M, Matrix.mulVec_single] using hv
      exact sub_eq_zero.mp hM0
    have hsmul1 : ((‖A‖ ^ 2 : ℝ) : ℍ[ℝ]) • (1 : Matrix (Fin n) (Fin n) ℍ[ℝ]) =
        (‖A‖ ^ 2 : ℝ) • 1 := by
      refine Matrix.ext fun r c ↦ ?_
      simp only [Matrix.smul_apply, Matrix.one_apply]
      split_ifs <;> simp [Algebra.smul_def]
    have hU₀_left : star U₀ * U₀ = 1 := by
      rw [Matrix.star_eq_conjTranspose]
      have hc1 : ∀ (s : ℝ) (X Y : Matrix (Fin n) (Fin n) ℍ[ℝ]), (s • X) * Y = s • (X * Y) :=
        fun s X Y ↦ Matrix.ext fun i j ↦ by simp [Matrix.mul_apply, Finset.smul_sum]
      have hc2 : ∀ (s : ℝ) (X Y : Matrix (Fin n) (Fin n) ℍ[ℝ]), X * (s • Y) = s • (X * Y) :=
        fun s X Y ↦ Matrix.ext fun i j ↦ by simp [Matrix.mul_apply, Finset.smul_sum]
      have hcs : U₀ᴴ = (‖A‖⁻¹ : ℝ) • Aᴴ := Matrix.ext fun i j ↦ by
        simp [U₀, Matrix.conjTranspose_apply]
      rw [hcs, hc1, hc2, smul_smul, hAA, hsmul1, smul_smul]
      have : ‖A‖⁻¹ * ‖A‖⁻¹ * ‖A‖ ^ 2 = 1 := by field_simp [hn.ne']
      rw [this, one_smul]
    have hU₀_right : U₀ * star U₀ = 1 := by
      apply Matrix.toComplexBlockMatrix_injective
      have h1 : (Matrix.toComplexBlockMatrix U₀)ᴴ * Matrix.toComplexBlockMatrix U₀ = 1 := by
        rw [← Matrix.toComplexBlockMatrix_conjTranspose, ← Matrix.toComplexBlockMatrix_mul,
          ← Matrix.star_eq_conjTranspose, hU₀_left, Matrix.toComplexBlockMatrix_one]
      have h2 : Matrix.toComplexBlockMatrix U₀ * (Matrix.toComplexBlockMatrix U₀)ᴴ = 1 :=
        mul_eq_one_comm.mp h1
      rw [← Matrix.toComplexBlockMatrix_conjTranspose, ← Matrix.toComplexBlockMatrix_mul,
        ← Matrix.star_eq_conjTranspose, ← Matrix.toComplexBlockMatrix_one] at h2
      exact h2
    refine ⟨‖A‖, ⟨U₀, Unitary.mem_iff.mpr ⟨hU₀_left, hU₀_right⟩⟩, hn.ne', ?_⟩
    simp [U₀, smul_smul, mul_inv_cancel₀ hn.ne']

/-- Unitary bi-multiplication `X ↦ U X Vᴴ` as an `ℝ`-linear isometry of `M_n(ℍ)` in the
quaternionic `ℓ²` operator norm. -/
@[expose]
def unitaryBiMulLinearIsometryQuat {n : ℕ}
    (U V : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) :
    Matrix (Fin n) (Fin n) ℍ[ℝ] ≃ₗᵢ[ℝ] Matrix (Fin n) (Fin n) ℍ[ℝ] where
  toFun X := U.1 * X * V.1ᴴ
  invFun Y := U.1ᴴ * Y * V.1
  left_inv X := by
    have hUU : U.1ᴴ * U.1 = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact U.2.1
    have hVV : V.1ᴴ * V.1 = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact V.2.1
    calc U.1ᴴ * (U.1 * X * V.1ᴴ) * V.1
        = (U.1ᴴ * U.1) * X * (V.1ᴴ * V.1) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [hUU, hVV, Matrix.one_mul, Matrix.mul_one]
  right_inv Y := by
    have hUU : U.1 * U.1ᴴ = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact U.2.2
    have hVV : V.1 * V.1ᴴ = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact V.2.2
    calc U.1 * (U.1ᴴ * Y * V.1) * V.1ᴴ
        = (U.1 * U.1ᴴ) * Y * (V.1 * V.1ᴴ) := by simp only [Matrix.mul_assoc]
      _ = Y := by rw [hUU, hVV, Matrix.one_mul, Matrix.mul_one]
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' r X := by
    have hc1 : ∀ (s : ℝ) (Y Z : Matrix (Fin n) (Fin n) ℍ[ℝ]), (s • Y) * Z = s • (Y * Z) :=
      fun s Y Z ↦ Matrix.ext fun i j ↦ by simp [Matrix.mul_apply, Finset.smul_sum]
    have hc2 : ∀ (s : ℝ) (Y Z : Matrix (Fin n) (Fin n) ℍ[ℝ]), Y * (s • Z) = s • (Y * Z) :=
      fun s Y Z ↦ Matrix.ext fun i j ↦ by simp [Matrix.mul_apply, Finset.smul_sum]
    simp only [RingHom.id_apply]
    rw [hc2, hc1]
  norm_map' X := by
    change ‖U.1 * X * V.1ᴴ‖ = ‖X‖
    have hVstar : V.1ᴴ = (star V : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])).1 := rfl
    rw [hVstar, Matrix.quatL2OpNorm_mul_unitary, Matrix.quatL2OpNorm_unitary_mul]

end QuatUnitary

end ScalarUnitary

end ChainsAndMaximalChains

end Papers.arxiv_2407_21582
