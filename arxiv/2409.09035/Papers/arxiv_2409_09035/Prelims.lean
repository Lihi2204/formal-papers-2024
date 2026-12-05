module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oskar Kędzierski, "The Reverse Order Law and the Riccati Equation", arXiv:2409.09035 (v1),
https://arxiv.org/abs/2409.09035. Original paper copyright (c) 2024 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2409.09035/README.md. -/

public import Papers.arxiv_2409_09035.Companion

import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Invariant Eigenspace Decomposition and Equal-Rank Identities

Formalizes the invariant-subspace eigenspace decomposition and equal-rank lemma from Section 3
(`prelim.tex`) of Oskar Kędzierski, *The Reverse Order Law and the Riccati Equation*
(`arXiv:2409.09035v1`, <https://arxiv.org/abs/2409.09035>):

1. **Invariant-subspace eigenspace decomposition** (`\label{lem:decomp}`, `prelim.tex:76-81`):
   `mem_biSup_inf_eigenspace` and `invariant_subspace_riccatiCompanion_eigenspace_finrank`.
2. **Equal ranks** (`\label{lem:equal_ranks}`, `prelim.tex:97-100`): `rank_pinv_mul_pinv` and
   `equal_ranks`.
3. **Concrete `2 × 3` witness**: `riccatiCompanion_two_three_witness`.

## Source correspondence

- `prelim.tex`:
  - `\label{lem:decomp}` (`prelim.tex:76-81`): `mem_biSup_inf_eigenspace`,
    `invariant_subspace_riccatiCompanion_eigenspace_finrank`.
  - `\label{lem:equal_ranks}` (`prelim.tex:97-100`): `rank_pinv_mul_pinv`, `equal_ranks`.
-/

@[expose] public section

open scoped ComplexOrder Matrix
open Matrix

namespace Papers.arxiv_2409_09035

/-! ### 4. Invariant Subspace Eigenspace Decomposition -/

section InvariantDecomposition

/-- If `V` is an `f`-invariant submodule and `x ∈ V` lies in the finite sum of eigenspaces
`⨆ μ ∈ S, f.eigenspace μ`, then `x` lies in `⨆ μ ∈ S, V ⊓ f.eigenspace μ`. -/
theorem mem_biSup_inf_eigenspace {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (f : Module.End K E) {V : Submodule K E} (hV : ∀ x ∈ V, f x ∈ V)
    (S : Finset K) {x : E} (hx : x ∈ V ⊓ ⨆ μ ∈ S, f.eigenspace μ) :
    x ∈ ⨆ μ ∈ S, V ⊓ f.eigenspace μ := by
  classical
  induction S using Finset.induction_on generalizing x with
  | empty =>
      rcases hx with ⟨_, hxS⟩
      simp only [Finset.notMem_empty, iSup_false, iSup_bot] at hxS
      have hx0 : x = 0 := hxS; subst hx0; exact Submodule.zero_mem _
  | insert ν S hν ih =>
      rcases hx with ⟨hxV, hxS⟩
      rw [Finset.iSup_insert] at hxS ⊢
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hxS
      have hfy : f y = ν • y := Module.End.mem_eigenspace_iff.mp hy
      let x' : E := f (y + z) - ν • (y + z)
      have hx'V : x' ∈ V := V.sub_mem (hV _ hxV) (V.smul_mem ν hxV)
      have hx'eq : x' = f z - ν • z := by dsimp only [x']; rw [map_add, hfy, smul_add]; abel
      obtain ⟨v, hv⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hz
      have hx'S : x' ∈ ⨆ μ ∈ S, f.eigenspace μ := by
        rw [hx'eq, ← hv, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Submodule.sum_mem _ fun μ hμ ↦ ?_
        have hvμ : f (v μ).1 - ν • (v μ).1 = (μ - ν) • (v μ).1 := by
          rw [Module.End.mem_eigenspace_iff.mp (v μ).2, sub_smul]
        rw [hvμ]
        exact Submodule.smul_mem _ _
          (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ (v μ).2))
      obtain ⟨u, hsum⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp (ih ⟨hx'V, hx'S⟩)
      let z' : E := ∑ μ ∈ S, (μ - ν)⁻¹ • (u μ).1
      have hz'inf : z' ∈ ⨆ μ ∈ S, V ⊓ f.eigenspace μ :=
        Submodule.sum_mem _ fun μ hμ ↦ Submodule.smul_mem _ _
          (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ (u μ).2))
      have hz'S : z' ∈ ⨆ μ ∈ S, f.eigenspace μ :=
        (iSup₂_mono (f := fun μ (_ : μ ∈ S) ↦ V ⊓ f.eigenspace μ) fun _ _ ↦ inf_le_right) hz'inf
      have hz'V : z' ∈ V := (iSup₂_le (f := fun μ (_ : μ ∈ S) ↦ V ⊓ f.eigenspace μ)
        fun _ _ ↦ inf_le_left) hz'inf
      have hfz' : f z' - ν • z' = x' := by
        dsimp only [z']
        rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, ← hsum]
        refine Finset.sum_congr rfl fun μ hμ ↦ ?_
        have hμne : μ - ν ≠ 0 := sub_ne_zero.mpr (fun h ↦ hν (h ▸ hμ))
        have huE : f (u μ).1 = μ • (u μ).1 := Module.End.mem_eigenspace_iff.mp (u μ).2.2
        calc f ((μ - ν)⁻¹ • (u μ).1) - ν • ((μ - ν)⁻¹ • (u μ).1)
            = (μ - ν)⁻¹ • (f (u μ).1 - ν • (u μ).1) := by rw [map_smul, smul_sub, smul_comm]
          _ = (μ - ν)⁻¹ • ((μ - ν) • (u μ).1) := by rw [huE, sub_smul]
          _ = (u μ).1 := by rw [smul_smul, inv_mul_cancel₀ hμne, one_smul]
      have hzz' : z - z' ∈ f.eigenspace ν := Module.End.mem_eigenspace_iff.mpr (sub_eq_zero.mp (by
        calc f (z - z') - ν • (z - z')
            = (f z - ν • z) - (f z' - ν • z') := by rw [map_sub, smul_sub]; abel
          _ = 0 := by rw [← hx'eq, hfz', sub_self]))
      have hz_eq : z = z' := sub_eq_zero.mp
        ((Submodule.disjoint_def.mp (f.eigenspaces_iSupIndep.disjoint_biSup hν)) _ hzz'
          (Submodule.sub_mem _ hz hz'S))
      have hyV : y ∈ V := by
        rw [show y = (y + z) - z from (add_sub_cancel_right y z).symm]
        exact V.sub_mem hxV (hz_eq ▸ hz'V)
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨hyV, hy⟩)
        (Submodule.mem_sup_right (hz_eq ▸ hz'inf))

private lemma sq_eq_of_pm_sq_eq {𝕜 : Type*} [RCLike 𝕜] {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {μ : 𝕜} (h1 : μ = ((a ^ 2 : ℝ) : 𝕜) ∨ μ = -((a ^ 2 : ℝ) : 𝕜))
    (h2 : μ = ((b ^ 2 : ℝ) : 𝕜) ∨ μ = -((b ^ 2 : ℝ) : 𝕜)) : a ^ 2 = b ^ 2 := by
  rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
  · exact RCLike.ofReal_injective h2
  · have hpos : a ^ 2 + b ^ 2 = 0 := RCLike.ofReal_injective (K := 𝕜) (by
      rw [RCLike.ofReal_add, RCLike.ofReal_zero, h2, neg_add_cancel])
    linarith [pow_pos ha 2, pow_pos hb 2]
  · have hpos : a ^ 2 + b ^ 2 = 0 := RCLike.ofReal_injective (K := 𝕜) (by
      rw [RCLike.ofReal_add, RCLike.ofReal_zero, ← h2, add_neg_cancel])
    linarith [pow_pos ha 2, pow_pos hb 2]
  · exact RCLike.ofReal_injective (neg_inj.mp h2)

private lemma svd_sigma_eq_of_mem_eigenspace_riccatiCompanion {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜} (hD : D.IsUnitarySVD W)
    {s : ℝ} (hs : 0 < s) {μ : 𝕜} (hμ : μ = ((s ^ 2 : ℝ) : 𝕜) ∨ μ = -((s ^ 2 : ℝ) : 𝕜))
    {u : Fin m ⊕ Fin n → 𝕜} (hu0 : u ≠ 0)
    (huE : u ∈ Module.End.eigenspace (riccatiCompanion W).mulVecLin μ) :
    ∃ i : Fin (min m n), 0 < D.σ i ∧ D.σ i = s ∧
      (W * Wᴴ) *ᵥ (fun j ↦ u (Sum.inl j)) = ((s ^ 2 : ℝ) : 𝕜) • (fun j ↦ u (Sum.inl j)) := by
  have hs2_ne : ((s ^ 2 : ℝ) : 𝕜) ≠ 0 := by
    simpa only [ne_eq, RCLike.ofReal_eq_zero, sq_eq_zero_iff] using hs.ne'
  have hμ0 : μ ≠ 0 := by rcases hμ with rfl | rfl <;> [exact hs2_ne; exact neg_ne_zero.mpr hs2_ne]
  obtain ⟨i, hi_pos, hi_pm, hWW_u, _⟩ :=
    riccatiCompanion_nonzero_eigenpair hD (Module.End.mem_eigenspace_iff.mp huE) hu0 hμ0
  have hsq : D.σ i ^ 2 = s ^ 2 := (sq_eq_of_pm_sq_eq hs hi_pos hμ hi_pm).symm
  refine ⟨i, hi_pos, (sq_eq_sq₀ hi_pos.le hs.le).mp hsq, ?_⟩
  simpa only [hsq] using hWW_u

private lemma iSupIndep_riccatiCompanion_blocks {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (W : Matrix (Fin m) (Fin n) 𝕜) (V : Submodule 𝕜 (Fin m ⊕ Fin n → 𝕜))
    (Spos : Finset ℝ) (hSpos : ∀ s ∈ Spos, 0 < s) :
    iSupIndep (fun k : Option Spos ↦
      match k with
      | none => V ⊓ Module.End.eigenspace (riccatiCompanion W).mulVecLin 0
      | some s =>
          V ⊓ Module.End.eigenspace (riccatiCompanion W).mulVecLin ((s.1 ^ 2 : ℝ) : 𝕜) ⊔
            V ⊓ Module.End.eigenspace (riccatiCompanion W).mulVecLin (-((s.1 ^ 2 : ℝ) : 𝕜))) := by
  let M := (riccatiCompanion W).mulVecLin
  let Sset : Option Spos → Set 𝕜
    | none => {0}
    | some s => {((s.1 ^ 2 : ℝ) : 𝕜), -((s.1 ^ 2 : ℝ) : 𝕜)}
  have hSset_disj : ∀ ⦃k₁ k₂ : Option Spos⦄, k₁ ≠ k₂ → Disjoint (Sset k₁) (Sset k₂) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_iff]
    intro μ ⟨h1, h2⟩
    have hneq0 : ∀ s ∈ Spos, μ = ((s ^ 2 : ℝ) : 𝕜) ∨ μ = -((s ^ 2 : ℝ) : 𝕜) → μ ≠ 0 := by
      intro s hs hμ h0
      rcases hμ with h | h
      · exact (pow_pos (hSpos s hs) 2).ne' (RCLike.ofReal_eq_zero.mp (h.symm.trans h0))
      · exact (pow_pos (hSpos s hs) 2).ne'
          (RCLike.ofReal_eq_zero.mp (neg_eq_zero.mp (h.symm.trans h0)))
    cases k₁ with
    | none => cases k₂ with | none => exact hne rfl | some s₂ => exact hneq0 s₂.1 s₂.2 h2 h1
    | some s₁ =>
        cases k₂ with
        | none => exact hneq0 s₁.1 s₁.2 h1 h2
        | some s₂ =>
            have hs₁ := hSpos s₁.1 s₁.2; have hs₂ := hSpos s₂.1 s₂.2
            exact hne (congrArg some (Subtype.ext
              ((sq_eq_sq₀ hs₁.le hs₂.le).mp (sq_eq_of_pm_sq_eq hs₁ hs₂ h1 h2))))
  let C : Option Spos → Submodule 𝕜 (Fin m ⊕ Fin n → 𝕜)
    | none => V ⊓ Module.End.eigenspace M 0
    | some s => V ⊓ Module.End.eigenspace M ((s.1 ^ 2 : ℝ) : 𝕜) ⊔
        V ⊓ Module.End.eigenspace M (-((s.1 ^ 2 : ℝ) : 𝕜))
  have hC_sub : ∀ k, C k ≤ ⨆ μ ∈ Sset k, Module.End.eigenspace M μ := by
    intro k
    cases k with
    | none => simp only [C, Sset, iSup_iSup_eq_left, Set.mem_singleton_iff]; exact inf_le_right
    | some s =>
        refine sup_le ?_ ?_
        · exact le_trans inf_le_right (le_biSup (fun μ ↦ Module.End.eigenspace M μ)
            (Set.mem_insert _ _))
        · exact le_trans inf_le_right (le_biSup (fun μ ↦ Module.End.eigenspace M μ)
            (Set.mem_insert_of_mem _ rfl))
  rw [iSupIndep_def]; intro k
  have hC_rest : (⨆ j ≠ k, C j) ≤ ⨆ μ ∈ ⋃ j ≠ k, Sset j, Module.End.eigenspace M μ :=
    iSup₂_le fun j hjk ↦ le_trans (hC_sub j) (iSup₂_le fun _ hμ ↦
      le_biSup (fun μ ↦ Module.End.eigenspace M μ) (Set.mem_iUnion₂.mpr ⟨j, hjk, hμ⟩))
  have hfin : (Sset k).Finite := by cases k <;> simp [Sset, Set.toFinite]
  exact ((Module.End.eigenspaces_iSupIndep M).disjoint_biSup_biSup'
    (Set.disjoint_iUnion₂_right.mpr fun _ hjk ↦ hSset_disj hjk.symm) hfin).mono
    (hC_sub k) hC_rest

private lemma injective_sq_option {𝕜 : Type*} [RCLike 𝕜] (Spos : Finset ℝ)
    (hSpos : ∀ s ∈ Spos, 0 < s) :
    Function.Injective (fun k : Option Spos ↦
      match k with | none => (0 : 𝕜) | some s => ((s.1 ^ 2 : ℝ) : 𝕜)) := by
  intro k₁ k₂ hk
  cases k₁ with
  | none =>
      cases k₂ with
      | none => rfl
      | some s₂ => exact absurd (RCLike.ofReal_eq_zero.mp
          (show ((s₂.1 ^ 2 : ℝ) : 𝕜) = 0 from hk.symm)) (pow_pos (hSpos s₂.1 s₂.2) 2).ne'
  | some s₁ =>
      cases k₂ with
      | none => exact absurd (RCLike.ofReal_eq_zero.mp
          (show ((s₁.1 ^ 2 : ℝ) : 𝕜) = 0 from hk)) (pow_pos (hSpos s₁.1 s₁.2) 2).ne'
      | some s₂ => exact congrArg some (Subtype.ext ((sq_eq_sq₀ (hSpos s₁.1 s₁.2).le
          (hSpos s₂.1 s₂.2).le).mp (RCLike.ofReal_injective hk)))

/-- If `V` is an invariant `m`-dimensional subspace of `riccatiCompanion W` projecting
surjectively onto `Fin m → 𝕜`, then `V` is the supremum of its eigenspace intersections, the
`(± s ^ 2)` eigenspace dimensions inside `V` sum to the `(s ^ 2)`-eigenspace dimension of
`W * Wᴴ`, and the `0`-eigenspace inside `V` has dimension `m - W.rank`. -/
theorem invariant_subspace_riccatiCompanion_eigenspace_finrank {𝕜 : Type*} [RCLike 𝕜]
    {m n : ℕ} (W : Matrix (Fin m) (Fin n) 𝕜)
    {V : Submodule 𝕜 (Fin m ⊕ Fin n → 𝕜)}
    (hV_inv : ∀ w ∈ V, (riccatiCompanion W) *ᵥ w ∈ V)
    (hV_dim : Module.finrank 𝕜 V = m)
    (hV_surj : Submodule.map (LinearMap.funLeft 𝕜 𝕜 Sum.inl) V = ⊤) :
    (⨆ μ : 𝕜, V ⊓ Module.End.eigenspace (riccatiCompanion W).mulVecLin μ = V) ∧
      (∀ s : ℝ, 0 < s →
        Module.finrank 𝕜
            ↥(V ⊓ Module.End.eigenspace (riccatiCompanion W).mulVecLin ((s ^ 2 : ℝ) : 𝕜)) +
          Module.finrank 𝕜
            ↥(V ⊓ Module.End.eigenspace (riccatiCompanion W).mulVecLin (-((s ^ 2 : ℝ) : 𝕜))) =
          Module.finrank 𝕜 (Module.End.eigenspace (W * Wᴴ).mulVecLin ((s ^ 2 : ℝ) : 𝕜))) ∧
      Module.finrank 𝕜 ↥(V ⊓ Module.End.eigenspace (riccatiCompanion W).mulVecLin 0) =
        m - W.rank := by
  classical
  let M := (riccatiCompanion W).mulVecLin
  have hV_decomp : ⨆ μ : 𝕜, V ⊓ Module.End.eigenspace M μ = V := by
    refine le_antisymm (iSup_le fun _ ↦ inf_le_left) fun x hxV ↦ ?_
    have hx_top : x ∈ ⨆ μ : 𝕜, Module.End.eigenspace M μ := by
      rw [iSup_eigenspace_riccatiCompanion_eq_top]; trivial
    obtain ⟨S, hxS⟩ := Submodule.mem_iSup_iff_exists_finset.mp hx_top
    have hx_inf : x ∈ ⨆ μ ∈ S, V ⊓ Module.End.eigenspace M μ :=
      mem_biSup_inf_eigenspace M
        (fun w hw ↦ by simpa only [M, mulVecLin_apply] using hV_inv w hw) S ⟨hxV, hxS⟩
    exact (iSup₂_le fun μ _ ↦ le_iSup (fun μ ↦ V ⊓ Module.End.eigenspace M μ) μ) hx_inf
  obtain ⟨D, hD⟩ := exists_unitarySVD W
  let Spos : Finset ℝ := (Finset.univ.filter fun i : Fin (min m n) ↦ 0 < D.σ i).image D.σ
  have hSpos_pos : ∀ s ∈ Spos, 0 < s := fun s hs ↦ by
    rcases Finset.mem_image.mp hs with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2
  let π : (Fin m ⊕ Fin n → 𝕜) →ₗ[𝕜] (Fin m → 𝕜) := LinearMap.funLeft 𝕜 𝕜 Sum.inl
  let C : Option Spos → Submodule 𝕜 (Fin m ⊕ Fin n → 𝕜)
    | none => V ⊓ Module.End.eigenspace M 0
    | some s => V ⊓ Module.End.eigenspace M ((s.1 ^ 2 : ℝ) : 𝕜) ⊔
        V ⊓ Module.End.eigenspace M (-((s.1 ^ 2 : ℝ) : 𝕜))
  let μB : Option Spos → 𝕜 | none => 0 | some s => ((s.1 ^ 2 : ℝ) : 𝕜)
  let B : Option Spos → Submodule 𝕜 (Fin m → 𝕜) :=
    fun k ↦ Module.End.eigenspace (W * Wᴴ).mulVecLin (μB k)
  let A : Option Spos → Submodule 𝕜 (Fin m → 𝕜) := fun k ↦ Submodule.map π (C k)
  have hC_iSup : ⨆ k, C k = V := by
    refine le_antisymm (iSup_le fun k ↦ ?_) ?_
    · cases k with | none => exact inf_le_left | some _ => exact sup_le inf_le_left inf_le_left
    · rw [← hV_decomp]
      refine iSup_le fun μ w ⟨hwV, hwE⟩ ↦ ?_
      by_cases hw0 : w = 0
      · rw [hw0]; exact Submodule.zero_mem _
      · by_cases hμ : μ = 0
        · subst hμ; exact Submodule.mem_iSup_of_mem none ⟨hwV, hwE⟩
        · obtain ⟨i, hi_pos, hμ_pm, _⟩ :=
            riccatiCompanion_nonzero_eigenpair hD (Module.End.mem_eigenspace_iff.mp hwE) hw0 hμ
          have hi_mem : D.σ i ∈ Spos :=
            Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_pos⟩, rfl⟩
          refine Submodule.mem_iSup_of_mem (some ⟨D.σ i, hi_mem⟩) ?_
          rcases hμ_pm with rfl | rfl
          · exact Submodule.mem_sup_left ⟨hwV, hwE⟩
          · exact Submodule.mem_sup_right ⟨hwV, hwE⟩
  have hC_indep : iSupIndep C := iSupIndep_riccatiCompanion_blocks W V Spos hSpos_pos
  have hB_indep : iSupIndep B :=
    (Module.End.eigenspaces_iSupIndep (W * Wᴴ).mulVecLin).comp (injective_sq_option Spos hSpos_pos)
  have hAB : ∀ k, A k ≤ B k := by
    intro k
    cases k with
    | none =>
        rintro y ⟨w, ⟨_, hwE⟩, rfl⟩
        have hker : w ∈ LinearMap.ker M := by rwa [← Module.End.eigenspace_zero M]
        change π w ∈ Module.End.eigenspace (W * Wᴴ).mulVecLin 0
        rw [eigenspace_mul_conjTranspose_zero_eq_ker W]
        exact ((ker_riccatiCompanion_eq W w).mp hker).1
    | some s =>
        have hs : 0 < s.1 := hSpos_pos s.1 s.2
        rintro y ⟨w, hwC, rfl⟩
        have hsub : ∀ {μ : 𝕜} {u : Fin m ⊕ Fin n → 𝕜},
            (μ = ((s.1 ^ 2 : ℝ) : 𝕜) ∨ μ = -((s.1 ^ 2 : ℝ) : 𝕜)) →
            u ∈ V ⊓ Module.End.eigenspace M μ →
            π u ∈ Module.End.eigenspace (W * Wᴴ).mulVecLin ((s.1 ^ 2 : ℝ) : 𝕜) := by
          intro μ u hμ ⟨_, huE⟩
          by_cases hu0 : u = 0
          · rw [hu0, map_zero]; exact Submodule.zero_mem _
          · obtain ⟨_, _, _, hWW⟩ :=
              svd_sigma_eq_of_mem_eigenspace_riccatiCompanion hD hs hμ hu0 huE
            exact Module.End.mem_eigenspace_iff.mpr hWW
        obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hwC
        rw [map_add]; exact Submodule.add_mem _ (hsub (Or.inl rfl) hu₁) (hsub (Or.inr rfl) hu₂)
  have hA_top : ⨆ k, A k = ⊤ := by
    have : ⨆ k, A k = Submodule.map π (⨆ k, C k) := by simp only [A, Submodule.map_iSup]
    rw [this, hC_iSup, hV_surj]
  have hAB_eq : A = B := (hB_indep.le_iff_eq_of_iSup_eq_top hA_top).mp hAB
  have hB_top : ⨆ k, B k = ⊤ := by rw [← hAB_eq, hA_top]
  have hsumB : ∑ k : Option Spos, Module.finrank 𝕜 (B k) = m := by
    rw [← TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hB_indep, hB_top, finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hsumC : ∑ k : Option Spos, Module.finrank 𝕜 (C k) = m := by
    rw [← TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hC_indep, hC_iSup, hV_dim]
  have hBC_eq : ∀ k : Option Spos, Module.finrank 𝕜 (B k) = Module.finrank 𝕜 (C k) :=
    fun k ↦ ((Finset.sum_eq_sum_iff_of_le (fun j _ ↦ by
      rw [← hAB_eq]; exact Submodule.finrank_map_le π (C j))).mp (hsumB.trans hsumC.symm)) k
      (Finset.mem_univ k)
  have hzero : Module.finrank 𝕜 ↥(V ⊓ Module.End.eigenspace M 0) = m - W.rank := by
    have hker0 : B none = LinearMap.ker Wᴴ.mulVecLin := eigenspace_mul_conjTranspose_zero_eq_ker W
    rw [(hBC_eq none).symm, LinearEquiv.finrank_eq (LinearEquiv.ofEq (B none) _ hker0)]
    have hrk := Wᴴ.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ← Matrix.rank, rank_conjTranspose]
      at hrk
    omega
  refine ⟨hV_decomp, ?_, hzero⟩
  intro s hs
  by_cases hs_mem : s ∈ Spos
  · have hs_eq := (hBC_eq (some ⟨s, hs_mem⟩)).symm
    dsimp only [C, B, μB] at hs_eq
    have hdisj : Disjoint (V ⊓ Module.End.eigenspace M ((s ^ 2 : ℝ) : 𝕜))
        (V ⊓ Module.End.eigenspace M (-((s ^ 2 : ℝ) : 𝕜))) := by
      have hne : ((s ^ 2 : ℝ) : 𝕜) ≠ -((s ^ 2 : ℝ) : 𝕜) := fun heq ↦ by
        have hsum : s ^ 2 + s ^ 2 = 0 := RCLike.ofReal_injective (K := 𝕜) (by
          rw [RCLike.ofReal_add, RCLike.ofReal_zero]; nth_rw 2 [heq]; rw [add_neg_cancel])
        linarith [pow_pos hs 2]
      exact ((Module.End.eigenspaces_iSupIndep M).pairwiseDisjoint hne).mono
        inf_le_right inf_le_right
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (V ⊓ Module.End.eigenspace M ((s ^ 2 : ℝ) : 𝕜))
      (V ⊓ Module.End.eigenspace M (-((s ^ 2 : ℝ) : 𝕜)))
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hsup; rw [← hsup, hs_eq]
  · have hrhs : Module.finrank 𝕜 (Module.End.eigenspace (W * Wᴴ).mulVecLin ((s ^ 2 : ℝ) : 𝕜)) =
        0 := by
      rw [hD.finrank_eigenspace_mul_conjTranspose_eq_card hs, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro i _ hσs
      exact hs_mem (Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hσs.symm ▸ hs⟩, hσs⟩)
    have hbot : ∀ {μ : 𝕜}, (μ = ((s ^ 2 : ℝ) : 𝕜) ∨ μ = -((s ^ 2 : ℝ) : 𝕜)) →
        V ⊓ Module.End.eigenspace M μ = ⊥ := fun hμ ↦ by
      rw [eq_bot_iff]; intro w ⟨_, hwE⟩; rw [Submodule.mem_bot]; by_contra hw0
      obtain ⟨i, hi_pos, hσs, _⟩ :=
        svd_sigma_eq_of_mem_eigenspace_riccatiCompanion hD hs hμ hw0 hwE
      exact hs_mem (Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_pos⟩, hσs⟩)
    rw [hbot (Or.inl rfl), hbot (Or.inr rfl), finrank_bot, hrhs]


/-- For compatible matrices `A, B` over `[RCLike 𝕜]`, `(B.pinv * A.pinv).rank = (A * B).rank`. -/
theorem rank_pinv_mul_pinv {𝕜 m k n : Type*} [RCLike 𝕜] [Fintype m] [Fintype k] [Fintype n]
    (A : Matrix m k 𝕜) (B : Matrix k n 𝕜) :
    (B.pinv * A.pinv).rank = (A * B).rank := by
  have hA1 : A.pinv * A * Aᴴ = Aᴴ := by
    calc A.pinv * A * Aᴴ = (A.pinv * A)ᴴ * Aᴴ := by rw [(isHermitian_pinv_mul A).eq]
      _ = (A * (A.pinv * A))ᴴ := (conjTranspose_mul _ _).symm
      _ = (A * A.pinv * A)ᴴ := by rw [Matrix.mul_assoc]
      _ = Aᴴ := by rw [mul_pinv_mul_self]
  have hB1 : Bᴴ * B * B.pinv = Bᴴ := by
    calc Bᴴ * B * B.pinv = Bᴴ * (B * B.pinv) := Matrix.mul_assoc _ _ _
      _ = Bᴴ * (B * B.pinv)ᴴ := by rw [(isHermitian_mul_pinv B).eq]
      _ = (B * B.pinv * B)ᴴ := (conjTranspose_mul _ _).symm
      _ = Bᴴ := by rw [mul_pinv_mul_self]
  have h1 : Bᴴ * Aᴴ = (Bᴴ * B) * (B.pinv * A.pinv) * (A * Aᴴ) := by
    calc Bᴴ * Aᴴ = (Bᴴ * B * B.pinv) * (A.pinv * A * Aᴴ) := by rw [hB1, hA1]
      _ = (Bᴴ * B) * (B.pinv * A.pinv) * (A * Aᴴ) := by simp only [Matrix.mul_assoc]
  have hA2 : A.pinv = Aᴴ * Aᴴ.pinv * A.pinv := by
    calc A.pinv = A.pinv * A * A.pinv := (pinv_mul_self_mul_pinv A).symm
      _ = (A.pinv * A)ᴴ * A.pinv := by rw [(isHermitian_pinv_mul A).eq]
      _ = Aᴴ * A.pinvᴴ * A.pinv := by rw [conjTranspose_mul]
      _ = Aᴴ * Aᴴ.pinv * A.pinv := by rw [pinv_conjTranspose]
  have hB2 : B.pinv = B.pinv * Bᴴ.pinv * Bᴴ := by
    calc B.pinv = B.pinv * (B * B.pinv) := by rw [← Matrix.mul_assoc, pinv_mul_self_mul_pinv]
      _ = B.pinv * (B * B.pinv)ᴴ := by rw [(isHermitian_mul_pinv B).eq]
      _ = B.pinv * B.pinvᴴ * Bᴴ := by rw [conjTranspose_mul, Matrix.mul_assoc]
      _ = B.pinv * Bᴴ.pinv * Bᴴ := by rw [pinv_conjTranspose]
  have h2 : B.pinv * A.pinv = (B.pinv * Bᴴ.pinv) * (Bᴴ * Aᴴ) * (Aᴴ.pinv * A.pinv) := by
    calc B.pinv * A.pinv = (B.pinv * Bᴴ.pinv * Bᴴ) * (Aᴴ * Aᴴ.pinv * A.pinv) := by
          nth_rw 1 [hB2, hA2]
      _ = (B.pinv * Bᴴ.pinv) * (Bᴴ * Aᴴ) * (Aᴴ.pinv * A.pinv) := by
          simp only [Matrix.mul_assoc]
  have hle1 : (Bᴴ * Aᴴ).rank ≤ (B.pinv * A.pinv).rank := by
    rw [h1]; exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  have hle2 : (B.pinv * A.pinv).rank ≤ (Bᴴ * Aᴴ).rank := by
    rw [h2]; exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  have hct : (Bᴴ * Aᴴ).rank = (A * B).rank := by rw [← conjTranspose_mul, rank_conjTranspose]
  exact (le_antisymm hle2 hle1).trans hct

/-- Equal-rank identities for `B.pinv * A.pinv`, `A * B`, `(A * B)ᴴ`, and `(A * B).pinv`. -/
theorem equal_ranks {𝕜 m k n : Type*} [RCLike 𝕜] [Fintype m] [Fintype k] [Fintype n]
    (A : Matrix m k 𝕜) (B : Matrix k n 𝕜) :
    (B.pinv * A.pinv).rank = (A * B).rank ∧
      (A * B).rank = (A * B)ᴴ.rank ∧
      (A * B)ᴴ.rank = (A * B).pinv.rank :=
  ⟨rank_pinv_mul_pinv A B, (rank_conjTranspose (A * B)).symm,
    (rank_conjTranspose (A * B)).trans (rank_pinv (A * B)).symm⟩

end InvariantDecomposition

/-! ### 5. Concrete Non-Square Witness -/

section Witness

/-- Non-trivial `2 × 3` complex verification of `riccatiCompanion`, nonzero eigenpairs at
`± 4`, the kernel characterization `ker_riccatiCompanion_eq`, and `riccati_pow_periodicity`
for a non-pseudoinverse Riccati solution `X`. -/
theorem riccatiCompanion_two_three_witness :
    let W : Matrix (Fin 2) (Fin 3) ℂ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 * Complex.I else 0
    let X : Matrix (Fin 3) (Fin 2) ℂ :=
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then (1 / 2 : ℂ) * Complex.I
        else if i = 2 ∧ j = 1 then 1 else 0
    let wPos : Fin 2 ⊕ Fin 3 → ℂ := Sum.elim ![1, 0] ![-Complex.I / 2, 0, 0]
    let wNeg : Fin 2 ⊕ Fin 3 → ℂ := Sum.elim ![1, 0] ![Complex.I / 2, 0, 0]
    let wKer : Fin 2 ⊕ Fin 3 → ℂ := Sum.elim ![0, 1] ![0, 1, 1]
    (riccatiCompanion W) (Sum.inl 0) (Sum.inr 0) = 8 * Complex.I ∧
      (riccatiCompanion W) (Sum.inr 0) (Sum.inl 0) = -2 * Complex.I ∧
      wPos ≠ 0 ∧ (riccatiCompanion W) *ᵥ wPos = (4 : ℂ) • wPos ∧
      wNeg ≠ 0 ∧ (riccatiCompanion W) *ᵥ wNeg = (-4 : ℂ) • wNeg ∧
      wKer ≠ 0 ∧ wKer ∈ LinearMap.ker (riccatiCompanion W).mulVecLin ∧
      X * W * Wᴴ * W * X = Wᴴ ∧ X ≠ W.pinv ∧
      (∀ N : ℕ, (X * W) ^ N * Wᴴ * (W * X) ^ N = Wᴴ) := by
  intro W X wPos wNeg wKer
  have h12 : (riccatiCompanion W) (Sum.inl 0) (Sum.inr 0) = 8 * Complex.I := by
    simp [W, riccatiCompanion_apply, Matrix.mul_apply, conjTranspose_apply, Complex.ext_iff]
    norm_num
  have h21 : (riccatiCompanion W) (Sum.inr 0) (Sum.inl 0) = -2 * Complex.I := by
    simp [W, riccatiCompanion_apply, conjTranspose_apply]
  have hwPos0 : wPos ≠ 0 := fun h ↦ by have h0 := congrFun h (Sum.inl 0); simp [wPos] at h0
  have hwPos_eig : (riccatiCompanion W) *ᵥ wPos = (4 : ℂ) • wPos := by
    ext (i | j)
    · fin_cases i
      · simp [wPos, W, mulVec, dotProduct, Matrix.mul_apply, conjTranspose_apply, Complex.ext_iff]
        norm_num
      · simp [wPos, W, mulVec, dotProduct, Matrix.mul_apply, conjTranspose_apply]
    · fin_cases j
      · simp [wPos, W, mulVec, dotProduct, conjTranspose_apply, Complex.ext_iff]; norm_num
      · simp [wPos, W, mulVec, dotProduct, conjTranspose_apply]
      · simp [wPos, W, mulVec, dotProduct, conjTranspose_apply]
  have hwNeg0 : wNeg ≠ 0 := fun h ↦ by have h0 := congrFun h (Sum.inl 0); simp [wNeg] at h0
  have hwNeg_eig : (riccatiCompanion W) *ᵥ wNeg = (-4 : ℂ) • wNeg := by
    ext (i | j)
    · fin_cases i
      · simp [wNeg, W, mulVec, dotProduct, Matrix.mul_apply, conjTranspose_apply, Complex.ext_iff]
        norm_num
      · simp [wNeg, W, mulVec, dotProduct, Matrix.mul_apply, conjTranspose_apply]
    · fin_cases j
      · simp [wNeg, W, mulVec, dotProduct, conjTranspose_apply, Complex.ext_iff]; norm_num
      · simp [wNeg, W, mulVec, dotProduct, conjTranspose_apply]
      · simp [wNeg, W, mulVec, dotProduct, conjTranspose_apply]
  have hwKer0 : wKer ≠ 0 := fun h ↦ by have h0 := congrFun h (Sum.inl 1); simp [wKer] at h0
  have hwKer_mem : wKer ∈ LinearMap.ker (riccatiCompanion W).mulVecLin := by
    rw [ker_riccatiCompanion_eq]
    constructor
    · rw [LinearMap.mem_ker, mulVecLin_apply]
      ext j; fin_cases j <;>
        simp [wKer, W, Matrix.mulVec, dotProduct, conjTranspose_apply, Fin.sum_univ_two]
    · rw [LinearMap.mem_ker, mulVecLin_apply]
      ext i; fin_cases i <;> simp [wKer, W, Matrix.mulVec, dotProduct]
  have hric : X * W * Wᴴ * W * X = Wᴴ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W, X, Matrix.mul_apply, conjTranspose_apply, Complex.ext_iff]
  have hne_pinv : X ≠ W.pinv := by
    intro heq
    have h21_eq := congrArg (fun M : Matrix (Fin 3) (Fin 2) ℂ ↦ M 2 1) heq
    have hpinv_21 : W.pinv 2 1 = 0 := by
      have hP : IsMoorePenroseInverse W
          (Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -(1 / 2 : ℂ) * Complex.I else 0) := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> ext a b
        · fin_cases a <;> fin_cases b <;> simp [W, Matrix.mul_apply, Complex.ext_iff]
        · fin_cases a <;> fin_cases b <;> simp [W, Matrix.mul_apply, Complex.ext_iff]
        · fin_cases a <;> fin_cases b <;> simp [W, Matrix.mul_apply, conjTranspose_apply]
        · fin_cases a <;> fin_cases b <;> simp [W, Matrix.mul_apply, conjTranspose_apply]
      rw [← hP.eq_pinv]; simp
    simp [X, hpinv_21] at h21_eq
  exact ⟨h12, h21, hwPos0, hwPos_eig, hwNeg0, hwNeg_eig, hwKer0, hwKer_mem,
    hric, hne_pinv, riccati_pow_periodicity hric⟩

end Witness

end Papers.arxiv_2409_09035
