module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Boglárka Gehér, András
   Imolay, László Lovász, Balázs Maga, Tamás Schwarcz, "Matroid products via submodular
   coupling", arXiv:2411.02197, https://arxiv.org/abs/2411.02197, DOI:
   https://doi.org/10.19086/aic.2026.11. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2411_02197.MatroidAmalgam

import Mathlib.Data.Set.Card

/-!
# MatroidCoupling Fiber Isomorphisms and Universal Rank-$r$ Projection Powers

This module formalizes the fiber-restriction matroid isomorphisms of `matroidCoupling` and the
universal rank-$r$ projection powers on $[n]^{N_{r,n}}$ from Section 3.3.1 of Kristóf Bérczi,
Boglárka Gehér, András Imolay, László Lovász, Balázs Maga, and Tamás Schwarcz, *Matroid Products
via Submodular Coupling* (`arXiv:2411.02197v3`), under standard Lean axioms.

## Main declarations

* `matroidCoupling_rk_prod_of_subset_base`, `matroidCoupling_isBase_prod`,
  `matroidCouplingRestrictRightIso`, `matroidCouplingRestrictLeftIso`,
  `exists_matroid_coupling_of_isBase`, `exists_matroid_coupling`: base-rectangle multiplicativity,
  base preservation, fiber-restriction bundled isomorphisms, and existence of matroid couplings.
* `rankMatroidSetoid`, `isoClassCount`, `isoClassCount_eq_zero_iff`,
  `exists_matroid_over_pow_isoClassCount`, `exists_matroid_over_pow_isoClassCount_of_card`: number
  $N_{r,n}$ of isomorphism classes of rank-$r$ matroids on $n$ elements and universal rank-$r$
  projection powers over $[n]^{N_{r,n}}$.

## Source correspondence

In `coupling_aic.tex` (`arXiv:2411.02197v3`, Section 3.3.1, `\label{sec:local}`):
* Corollary 3.7 (`\label{cor:matroid}`):
  `matroidCoupling_rk_prod_of_subset_base`, `matroidCoupling_isBase_prod`,
  `matroidCouplingRestrictRightIso`, `matroidCouplingRestrictLeftIso`,
  `exists_matroid_coupling_of_isBase`, `exists_matroid_coupling` (building on `matroidCoupling`,
  `matroidCoupling_rk_eq_sInf`, and `isMatroidCoupling_matroidCoupling` in `MatroidAmalgam`).
* Remark 3.9: `rankMatroidSetoid`, `isoClassCount`,
  `isoClassCount_eq_zero_iff`, `exists_matroid_over_pow_isoClassCount`,
  `exists_matroid_over_pow_isoClassCount_of_card`.
-/

public section

namespace Papers.arxiv_2411_02197

open Set Function Matroid

/-! ### 1. Base-Rectangle Multiplicativity and Fiber Isomorphisms of `matroidCoupling` -/

section MatroidCouplingProperties
variable {S₁ S₂ : Type*}

/-- Base-rectangle multiplicativity: whenever $Y_1 \subseteq B_1$ or $Y_2 \subseteq B_2$ for
$Y_1 \subseteq M_1.E$ and $Y_2 \subseteq M_2.E$, `matroidCoupling M₁ M₂ hB₁ hB₂` satisfies
$r(Y_1 \times Y_2) = r_1(Y_1) \cdot r_2(Y_2)$. -/
theorem matroidCoupling_rk_prod_of_subset_base (M₁ : Matroid S₁) (M₂ : Matroid S₂)
    [M₁.Finite] [M₂.Finite] {B₁ : Set S₁} {B₂ : Set S₂}
    (hB₁ : M₁.IsBase B₁) (hB₂ : M₂.IsBase B₂)
    {Y₁ : Set S₁} {Y₂ : Set S₂} (hY₁ : Y₁ ⊆ M₁.E) (hY₂ : Y₂ ⊆ M₂.E)
    (hsub : Y₁ ⊆ B₁ ∨ Y₂ ⊆ B₂) :
    (matroidCoupling M₁ M₂ hB₁ hB₂).rk (Y₁ ×ˢ Y₂) = M₁.rk Y₁ * M₂.rk Y₂ := by
  have hamalg := matroidCoupling_restrict_isAmalgam M₁ M₂ hB₁ hB₂
  let T : Set (S₁ × S₂) := (M₁.E ×ˢ B₂) ∪ (B₁ ×ˢ M₂.E)
  rcases hsub with hY₁B | hY₂B
  · have hsub_col : Y₁ ×ˢ Y₂ ⊆ (colCopyMatroid B₁ M₂).E := by
      rw [colCopyMatroid_ground]; exact prod_mono hY₁B hY₂
    have hsub_T : Y₁ ×ˢ Y₂ ⊆ T := by
      rw [colCopyMatroid_ground] at hsub_col; exact hsub_col.trans subset_union_right
    rw [← restrict_rk_eq (matroidCoupling M₁ M₂ hB₁ hB₂) hsub_T,
      hamalg.rk_restrict_right hsub_col, colCopyMatroid_rk_eq hB₁.finite]
    have hY₁fin : Y₁.Finite := M₁.set_finite Y₁ hY₁
    have hsum : ∑ e₁ ∈ hB₁.finite.toFinset, M₂.rk (xSlice (Y₁ ×ˢ Y₂) e₁) =
        ∑ _ ∈ hY₁fin.toFinset, M₂.rk Y₂ := by
      classical
      have hsub_fin : hY₁fin.toFinset ⊆ hB₁.finite.toFinset := fun x hx ↦
        hB₁.finite.mem_toFinset.mpr (hY₁B (hY₁fin.mem_toFinset.mp hx))
      rw [← Finset.sum_subset hsub_fin]
      · refine Finset.sum_congr rfl fun e₁ he₁ ↦ ?_
        rw [xSlice_prod_of_mem (hY₁fin.mem_toFinset.mp he₁)]
      · intro e₁ _ he₁n
        rw [xSlice_prod_of_notMem (fun h ↦ he₁n (hY₁fin.mem_toFinset.mpr h)), M₂.rk_empty]
    rw [hsum, Finset.sum_const, smul_eq_mul, ← ncard_coe_finset, hY₁fin.coe_toFinset,
      ← (hB₁.indep.subset hY₁B).rk_eq_ncard]
  · have hsub_row : Y₁ ×ˢ Y₂ ⊆ (rowCopyMatroid M₁ B₂).E := by
      rw [rowCopyMatroid_ground]; exact prod_mono hY₁ hY₂B
    have hsub_T : Y₁ ×ˢ Y₂ ⊆ T := by
      rw [rowCopyMatroid_ground] at hsub_row; exact hsub_row.trans subset_union_left
    rw [← restrict_rk_eq (matroidCoupling M₁ M₂ hB₁ hB₂) hsub_T,
      hamalg.rk_restrict_left hsub_row, rowCopyMatroid_rk_eq hB₂.finite]
    have hY₂fin : Y₂.Finite := M₂.set_finite Y₂ hY₂
    have hsum : ∑ e₂ ∈ hB₂.finite.toFinset, M₁.rk (ySlice (Y₁ ×ˢ Y₂) e₂) =
        ∑ _ ∈ hY₂fin.toFinset, M₁.rk Y₁ := by
      classical
      have hsub_fin : hY₂fin.toFinset ⊆ hB₂.finite.toFinset := fun y hy ↦
        hB₂.finite.mem_toFinset.mpr (hY₂B (hY₂fin.mem_toFinset.mp hy))
      rw [← Finset.sum_subset hsub_fin]
      · refine Finset.sum_congr rfl fun e₂ he₂ ↦ ?_
        rw [ySlice_prod_of_mem (hY₂fin.mem_toFinset.mp he₂)]
      · intro e₂ _ he₂n
        rw [ySlice_prod_of_notMem (fun h ↦ he₂n (hY₂fin.mem_toFinset.mpr h)), M₁.rk_empty]
    rw [hsum, Finset.sum_const, smul_eq_mul, ← ncard_coe_finset, hY₂fin.coe_toFinset,
      ← (hB₂.indep.subset hY₂B).rk_eq_ncard, mul_comm]

/-- The product of bases $B_1 \times B_2$ is a base of `matroidCoupling M₁ M₂ hB₁ hB₂`. -/
theorem matroidCoupling_isBase_prod (M₁ : Matroid S₁) (M₂ : Matroid S₂) [M₁.Finite] [M₂.Finite]
    {B₁ : Set S₁} {B₂ : Set S₂} (hB₁ : M₁.IsBase B₁) (hB₂ : M₂.IsBase B₂) :
    (matroidCoupling M₁ M₂ hB₁ hB₂).IsBase (B₁ ×ˢ B₂) := by
  have hamalg := matroidCoupling_restrict_isAmalgam M₁ M₂ hB₁ hB₂
  let T : Set (S₁ × S₂) := (M₁.E ×ˢ B₂) ∪ (B₁ ×ˢ M₂.E)
  have hsub_row : B₁ ×ˢ B₂ ⊆ (rowCopyMatroid M₁ B₂).E := by
    rw [rowCopyMatroid_ground]; exact prod_mono_left hB₁.subset_ground
  have hsub_T : B₁ ×ˢ B₂ ⊆ T := by
    rw [rowCopyMatroid_ground] at hsub_row; exact hsub_row.trans subset_union_left
  have hind_row : (rowCopyMatroid M₁ B₂).Indep (B₁ ×ˢ B₂) := by
    rw [rowCopyMatroid_indep_iff]
    exact ⟨prod_mono_left hB₁.subset_ground,
      fun e₂ he₂ ↦ by rw [ySlice_prod_of_mem he₂]; exact hB₁.indep⟩
  have hind : (matroidCoupling M₁ M₂ hB₁ hB₂).Indep (B₁ ×ˢ B₂) := by
    have h1 : (((matroidCoupling M₁ M₂ hB₁ hB₂) ↾ T) ↾ (rowCopyMatroid M₁ B₂).E).Indep
        (B₁ ×ˢ B₂) := by rwa [hamalg.restrict_left]
    rw [restrict_indep_iff] at h1
    exact (restrict_indep_iff.mp h1.1).1
  obtain ⟨B, hB, hBB⟩ := hind.exists_isBase_superset
  have hcoupl := isMatroidCoupling_matroidCoupling M₁ M₂ hB₁ hB₂
  have hrank : (matroidCoupling M₁ M₂ hB₁ hB₂).rank = (B₁ ×ˢ B₂).ncard := by
    rw [← rk_ground, matroidCoupling_ground,
      (isMatroidCoupling_iff.mp hcoupl).2.1 M₁.E Subset.rfl, rk_ground, rk_ground,
      ← hB₁.ncard_eq_rank, ← hB₂.ncard_eq_rank, ncard_prod]
  exact (eq_of_subset_of_ncard_le hBB (by rw [hB.ncard_eq_rank, hrank]) hB.finite) ▸ hB

/-- Bundled isomorphism $((M \upharpoonright (M_1.E \times \{y\})) \simeq M_1)$ via first
projection $(x, y) \mapsto x$ for any $y \in B_2$, where $M$ is
`matroidCoupling M₁ M₂ hB₁ hB₂`. -/
noncomputable def matroidCouplingRestrictRightIso (M₁ : Matroid S₁) (M₂ : Matroid S₂)
    [M₁.Finite] [M₂.Finite] {B₁ : Set S₁} {B₂ : Set S₂}
    (hB₁ : M₁.IsBase B₁) (hB₂ : M₂.IsBase B₂) {y : S₂} (hy : y ∈ B₂) :
    ((matroidCoupling M₁ M₂ hB₁ hB₂) ↾ (M₁.E ×ˢ {y})).Iso M₁ :=
  let R : Set (S₁ × S₂) := M₁.E ×ˢ {y}
  let f : ((matroidCoupling M₁ M₂ hB₁ hB₂) ↾ R).E ≃ M₁.E :=
    { toFun := fun p ↦ ⟨p.1.1, p.2.1⟩
      invFun := fun x ↦ ⟨(x.1, y), ⟨x.2, rfl⟩⟩
      left_inv := fun ⟨⟨x, y'⟩, ⟨_, hy'⟩⟩ ↦ by
        ext <;> [rfl; exact (mem_singleton_iff.mp hy').symm]
      right_inv := fun _ ↦ by ext; rfl }
  Iso.ofForallIndep f fun I ↦ by
    let J : Set (S₁ × S₂) := (↑) '' I
    let K : Set S₁ := (↑) '' (f '' I)
    have hamalg := matroidCoupling_restrict_isAmalgam M₁ M₂ hB₁ hB₂
    have hR_row : R ⊆ (rowCopyMatroid M₁ B₂).E := by
      rw [rowCopyMatroid_ground]; exact prod_mono_right (singleton_subset_iff.mpr hy)
    have hR_T : R ⊆ (M₁.E ×ˢ B₂) ∪ (B₁ ×ˢ M₂.E) := by
      rw [rowCopyMatroid_ground] at hR_row; exact hR_row.trans subset_union_left
    have hres_eq : (matroidCoupling M₁ M₂ hB₁ hB₂) ↾ R = (rowCopyMatroid M₁ B₂) ↾ R := by
      rw [← hamalg.restrict_left, restrict_restrict_eq _ hR_row, restrict_restrict_eq _ hR_T]
    have hsubR : J ⊆ R := by rintro _ ⟨p, _, rfl⟩; exact p.2
    change ((matroidCoupling M₁ M₂ hB₁ hB₂) ↾ R).Indep J ↔ M₁.Indep K
    rw [hres_eq, restrict_indep_iff, and_iff_left hsubR, rowCopyMatroid_indep_iff,
      and_iff_right (hsubR.trans (by rwa [← rowCopyMatroid_ground]))]
    have hslice_eq : ySlice J y = K := by
      ext x
      simp only [J, K, mem_ySlice_iff, mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨p, hpI, hval⟩
        exact ⟨f p, ⟨p, hpI, rfl⟩, congrArg Prod.fst hval⟩
      · rintro ⟨_, ⟨p, hpI, rfl⟩, rfl⟩
        have hy_eq : p.1.2 = y := mem_singleton_iff.mp p.2.2
        exact ⟨p, hpI, Prod.ext rfl hy_eq⟩
    refine ⟨fun h ↦ hslice_eq ▸ h y hy, fun h e₂ _ ↦ ?_⟩
    by_cases he₂ : e₂ = y
    · subst he₂; rwa [hslice_eq]
    · have hempty : ySlice J e₂ = ∅ := by
        ext x
        simp only [J, mem_ySlice_iff, mem_image, mem_empty_iff_false, iff_false]
        rintro ⟨⟨⟨a, b⟩, ⟨_, hb⟩⟩, _, hpair⟩
        exact he₂ ((Prod.mk.inj hpair).2.symm.trans (mem_singleton_iff.mp hb))
      rw [hempty]
      exact M₁.empty_indep

/-- Bundled isomorphism $((M \upharpoonright (\{x\} \times M_2.E)) \simeq M_2)$ via second
projection $(x, y) \mapsto y$ for any $x \in B_1$, where $M$ is
`matroidCoupling M₁ M₂ hB₁ hB₂`. -/
noncomputable def matroidCouplingRestrictLeftIso (M₁ : Matroid S₁) (M₂ : Matroid S₂)
    [M₁.Finite] [M₂.Finite] {B₁ : Set S₁} {B₂ : Set S₂}
    (hB₁ : M₁.IsBase B₁) (hB₂ : M₂.IsBase B₂) {x : S₁} (hx : x ∈ B₁) :
    ((matroidCoupling M₁ M₂ hB₁ hB₂) ↾ ({x} ×ˢ M₂.E)).Iso M₂ :=
  let R : Set (S₁ × S₂) := {x} ×ˢ M₂.E
  let f : ((matroidCoupling M₁ M₂ hB₁ hB₂) ↾ R).E ≃ M₂.E :=
    { toFun := fun p ↦ ⟨p.1.2, p.2.2⟩
      invFun := fun y ↦ ⟨(x, y.1), ⟨rfl, y.2⟩⟩
      left_inv := fun ⟨⟨x', y⟩, ⟨hx', _⟩⟩ ↦ by
        ext <;> [exact (mem_singleton_iff.mp hx').symm; rfl]
      right_inv := fun _ ↦ by ext; rfl }
  Iso.ofForallIndep f fun I ↦ by
    let J : Set (S₁ × S₂) := (↑) '' I
    let K : Set S₂ := (↑) '' (f '' I)
    have hamalg := matroidCoupling_restrict_isAmalgam M₁ M₂ hB₁ hB₂
    have hR_col : R ⊆ (colCopyMatroid B₁ M₂).E := by
      rw [colCopyMatroid_ground]; exact prod_mono_left (singleton_subset_iff.mpr hx)
    have hR_T : R ⊆ (M₁.E ×ˢ B₂) ∪ (B₁ ×ˢ M₂.E) := by
      rw [colCopyMatroid_ground] at hR_col; exact hR_col.trans subset_union_right
    have hres_eq : (matroidCoupling M₁ M₂ hB₁ hB₂) ↾ R = (colCopyMatroid B₁ M₂) ↾ R := by
      rw [← hamalg.restrict_right, restrict_restrict_eq _ hR_col, restrict_restrict_eq _ hR_T]
    have hsubR : J ⊆ R := by rintro _ ⟨p, _, rfl⟩; exact p.2
    change ((matroidCoupling M₁ M₂ hB₁ hB₂) ↾ R).Indep J ↔ M₂.Indep K
    rw [hres_eq, restrict_indep_iff, and_iff_left hsubR, colCopyMatroid_indep_iff,
      and_iff_right (hsubR.trans (by rwa [← colCopyMatroid_ground]))]
    have hslice_eq : xSlice J x = K := by
      ext y
      simp only [J, K, mem_xSlice_iff, mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨p, hpI, hval⟩
        exact ⟨f p, ⟨p, hpI, rfl⟩, congrArg Prod.snd hval⟩
      · rintro ⟨_, ⟨p, hpI, rfl⟩, rfl⟩
        have hx_eq : p.1.1 = x := mem_singleton_iff.mp p.2.1
        exact ⟨p, hpI, Prod.ext hx_eq rfl⟩
    refine ⟨fun h ↦ hslice_eq ▸ h x hx, fun h e₁ _ ↦ ?_⟩
    by_cases he₁ : e₁ = x
    · subst he₁; rwa [hslice_eq]
    · have hempty : xSlice J e₁ = ∅ := by
        ext y
        simp only [J, mem_xSlice_iff, mem_image, mem_empty_iff_false, iff_false]
        rintro ⟨⟨⟨a, b⟩, ⟨ha, _⟩⟩, _, hpair⟩
        exact he₁ ((Prod.mk.inj hpair).1.symm.trans (mem_singleton_iff.mp ha))
      rw [hempty]
      exact M₂.empty_indep

/-- Existence of a matroid coupling locally multiplicative on subsets of chosen bases $B_1$ and
$B_2$: any two finite matroids $M_1, M_2$ with bases $B_1, B_2$ admit a finite coupling $M$ on
$M_1.E \times M_2.E$ satisfying $r(Y_1 \times Y_2) = r_1(Y_1) \cdot r_2(Y_2)$ whenever
$Y_1 \subseteq B_1$ or $Y_2 \subseteq B_2$. -/
theorem exists_matroid_coupling_of_isBase (M₁ : Matroid S₁) (M₂ : Matroid S₂)
    [M₁.Finite] [M₂.Finite] {B₁ : Set S₁} {B₂ : Set S₂}
    (hB₁ : M₁.IsBase B₁) (hB₂ : M₂.IsBase B₂) :
    ∃ M : Matroid (S₁ × S₂), M.Finite ∧ IsMatroidCoupling M M₁ M₂ ∧
      M.IsBase (B₁ ×ˢ B₂) ∧
      ∀ Y₁ ⊆ M₁.E, ∀ Y₂ ⊆ M₂.E, (Y₁ ⊆ B₁ ∨ Y₂ ⊆ B₂) → M.rk (Y₁ ×ˢ Y₂) = M₁.rk Y₁ * M₂.rk Y₂ :=
  ⟨matroidCoupling M₁ M₂ hB₁ hB₂, inferInstance,
    isMatroidCoupling_matroidCoupling M₁ M₂ hB₁ hB₂,
    matroidCoupling_isBase_prod M₁ M₂ hB₁ hB₂,
    fun _ hY₁ _ hY₂ hsub ↦ matroidCoupling_rk_prod_of_subset_base M₁ M₂ hB₁ hB₂ hY₁ hY₂ hsub⟩

/-- Any two finite matroids $M_1$ and $M_2$ admit a finite matroid coupling on
$M_1.E \times M_2.E$. -/
theorem exists_matroid_coupling (M₁ : Matroid S₁) (M₂ : Matroid S₂) [M₁.Finite] [M₂.Finite] :
    ∃ M : Matroid (S₁ × S₂), M.Finite ∧ IsMatroidCoupling M M₁ M₂ := by
  obtain ⟨B₁, hB₁⟩ := M₁.exists_isBase
  obtain ⟨B₂, hB₂⟩ := M₂.exists_isBase
  exact ⟨matroidCoupling M₁ M₂ hB₁ hB₂, inferInstance,
    isMatroidCoupling_matroidCoupling M₁ M₂ hB₁ hB₂⟩

end MatroidCouplingProperties

/-! ### 2. Isomorphism Class Counts and Iterated Matroid Couplings -/

section IsoClassProduct

/-- Equivalence relation of matroid isomorphism on the subtype of rank-$r$ matroids on `Fin n`
whose ground set is `Set.univ`. -/
def rankMatroidSetoid (r n : ℕ) :
    Setoid {M : Matroid (Fin n) // M.E = univ ∧ M.rank = r} where
  r M₁ M₂ := M₁.1.IsIso M₂.1
  iseqv := ⟨fun M ↦ M.1.isIso_refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

private instance instFiniteRankMatroidSubtype (r n : ℕ) :
    Finite {M : Matroid (Fin n) // M.E = univ ∧ M.rank = r} :=
  Finite.of_injective (fun M : {M : Matroid (Fin n) // M.E = univ ∧ M.rank = r} ↦ M.1.Indep)
    fun M₁ M₂ h ↦ Subtype.ext <| ext_indep (M₁.2.1.trans M₂.2.1.symm) fun I _ ↦
      iff_of_eq (congrFun h I)

private instance instFiniteRankMatroidQuotient (r n : ℕ) :
    Finite (Quotient (rankMatroidSetoid r n)) :=
  Quotient.finite (rankMatroidSetoid r n)

/-- The number $N_{r,n}$ of isomorphism classes of rank-$r$ matroids on an $n$-element ground
set. -/
noncomputable def isoClassCount (r n : ℕ) : ℕ :=
  Nat.card (Quotient (rankMatroidSetoid r n))

lemma isoClassCount_def (r n : ℕ) :
    isoClassCount r n = Nat.card (Quotient (rankMatroidSetoid r n)) := by rfl

/-- $N_{r,n} = 0$ if and only if $n < r$. -/
theorem isoClassCount_eq_zero_iff (r n : ℕ) : isoClassCount r n = 0 ↔ n < r := by
  rw [isoClassCount_def, Nat.card_eq_zero]
  simp only [not_infinite_iff_finite.mpr inferInstance, or_false]
  refine ⟨fun hempty ↦ ?_, fun hlt ↦ ⟨fun q ↦ ?_⟩⟩
  · by_contra! hle
    exact hempty.false (Quotient.mk (rankMatroidSetoid r n)
      ⟨unif r n, unif_ground r n, by rw [unif_rank_eq, min_eq_right hle]⟩)
  · obtain ⟨⟨M, hME, hMr⟩, _⟩ := Quotient.exists_rep q
    have _ : M.Finite := ⟨hME ▸ finite_univ⟩
    have hle : M.rank ≤ n := by
      have h1 : M.rank = M.rk univ := by rw [← hME, rk_ground]
      rw [h1]
      exact (rk_le_ncard finite_univ).trans_eq (by simp)
    omega

private def finConsEquiv (k n : ℕ) : (Fin n × (Fin k → Fin n)) ≃ (Fin (k + 1) → Fin n) :=
  Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin n)

private lemma mapEquiv_rk_eq_symm_image {α β : Type*} (M : Matroid α) (e : α ≃ β) (X : Set β) :
    (M.mapEquiv e).rk X = M.rk (e.symm '' X) := by
  suffices h : (M.mapEquiv e).eRk X = M.eRk (e.symm '' X) by rw [rk_def, rk_def, h]
  refine le_antisymm (eRk_le_iff.mpr fun I hIX hI ↦ ?_) (eRk_le_iff.mpr fun I hIX hI ↦ ?_)
  · rw [mapEquiv_indep_iff] at hI
    rw [← e.symm.injective.encard_image I]
    exact hI.encard_le_eRk_of_subset (image_mono hIX)
  · have hI' : (M.mapEquiv e).Indep (e '' I) := by
      simpa [mapEquiv_indep_iff, Equiv.symm_image_image] using hI
    have hsub : e '' I ⊆ X := by
      simpa [Equiv.image_symm_image] using image_mono (f := e) hIX
    rw [← e.injective.encard_image I]
    exact hI'.encard_le_eRk_of_subset hsub

private lemma mapEquiv_restrict_eq {α β : Type*} (M : Matroid α) (e : α ≃ β) (R : Set α) :
    (M ↾ R).mapEquiv e = (M.mapEquiv e) ↾ (e '' R) := by
  refine ext_indep (by simp) fun I _ ↦ ?_
  rw [mapEquiv_indep_iff, restrict_indep_iff, restrict_indep_iff, mapEquiv_indep_iff,
    e.symm_image_subset]

private def isoOfEq {α : Type*} {M₁ M₂ : Matroid α} (h : M₁ = M₂) : M₁.Iso M₂ :=
  h ▸ Iso.refl M₁

private lemma exists_multi_matroid_coupling :
    ∀ {k r n : ℕ} (Ms : Fin k → Matroid (Fin n)),
      (∀ i, (Ms i).E = univ ∧ (Ms i).rank = r) →
      ∃ (M : Matroid (Fin k → Fin n)) (B : Set (Fin k → Fin n)),
        M.E = univ ∧ M.IsBase B ∧ M.rank = r ^ k ∧
        (∀ (i : Fin k) (X : Set (Fin n)), M.rk {x | x i ∈ X} = r ^ (k - 1) * (Ms i).rk X) ∧
        (B.Nonempty → ∀ i : Fin k, ∃ b ∈ B,
          (M ↾ {x | ∀ j ≠ i, x j = b j}).IsIso (Ms i))
  | 0, r, n, _, _ => by
      refine ⟨freeOn univ, univ, freeOn_ground, freeOn_isBase_iff.mpr rfl, ?_,
        fun i ↦ Fin.elim0 i, fun _ i ↦ Fin.elim0 i⟩
      have hc : (univ : Set (Fin 0 → Fin n)).ncard = 1 := by simp
      rw [← rk_ground, freeOn_ground, (freeOn_indep Subset.rfl).rk_eq_ncard, hc, pow_zero]
  | k + 1, r, n, Ms, hMs => by
      obtain ⟨M_tail, B_tail, hEt, hBt, hrt, hproj_t, hiso_t⟩ :=
        exists_multi_matroid_coupling (fun j : Fin k ↦ Ms j.succ) (fun j ↦ hMs j.succ)
      have _ : (Ms 0).Finite := ⟨(hMs 0).1 ▸ finite_univ⟩
      have _ : M_tail.Finite := ⟨hEt ▸ finite_univ⟩
      obtain ⟨B₀, hB₀⟩ := (Ms 0).exists_isBase
      let C := matroidCoupling (Ms 0) M_tail hB₀ hBt
      have hCE : C.E = univ := by rw [matroidCoupling_ground, (hMs 0).1, hEt, univ_prod_univ]
      have hCB : C.IsBase (B₀ ×ˢ B_tail) := matroidCoupling_isBase_prod (Ms 0) M_tail hB₀ hBt
      have hcoupl := isMatroidCoupling_iff.mp
        (isMatroidCoupling_matroidCoupling (Ms 0) M_tail hB₀ hBt)
      let e := finConsEquiv k n
      let M := C.mapEquiv e
      have hME : M.E = univ := by
        rw [mapEquiv_ground_eq, hCE, image_univ, Equiv.range_eq_univ]
      have hMB : M.IsBase (e '' (B₀ ×ˢ B_tail)) := by
        rw [mapEquiv_isBase_iff, e.symm_image_image]
        exact hCB
      have hMr : M.rank = r ^ (k + 1) := by
        have hCrank : C.rank = r ^ (k + 1) := by
          rw [← rk_ground, matroidCoupling_ground, hcoupl.2.1 (Ms 0).E Subset.rfl,
            rk_ground, rk_ground, (hMs 0).2, hrt, pow_succ']
        rw [(Iso.ofEquiv (M := C) (f := e) rfl).rank_eq.symm, hCrank]
      refine ⟨M, e '' (B₀ ×ˢ B_tail), hME, hMB, hMr, ?_, ?_⟩
      · intro i X
        rw [Nat.add_sub_cancel, mapEquiv_rk_eq_symm_image]
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · have hpre : e.symm '' {x : Fin (k + 1) → Fin n | x 0 ∈ X} = X ×ˢ univ := by
            ext ⟨a, f⟩
            simp only [mem_image, mem_ofPred_eq, mem_prod, mem_univ, and_true]
            refine ⟨?_, fun ha ↦ ⟨e (a, f), by simpa [e, finConsEquiv] using ha,
              e.symm_apply_apply (a, f)⟩⟩
            rintro ⟨g, hg, hgf⟩
            have hga : g 0 = a := by
              have := congrArg (fun x ↦ x 0) (e.eq_symm_apply.mp hgf.symm).symm
              simpa [e, finConsEquiv] using this
            exact hga ▸ hg
          rw [hpre, ← hEt, hcoupl.2.1 X (by rw [(hMs 0).1]; exact subset_univ X),
            rk_ground, hrt, mul_comm]
        · have hpre : e.symm '' {x : Fin (k + 1) → Fin n | x j.succ ∈ X} =
              univ ×ˢ {f : Fin k → Fin n | f j ∈ X} := by
            ext ⟨a, f⟩
            simp only [mem_image, mem_ofPred_eq, mem_prod, mem_univ, true_and]
            refine ⟨?_, fun hf ↦ ⟨e (a, f), by simpa [e, finConsEquiv] using hf,
              e.symm_apply_apply (a, f)⟩⟩
            rintro ⟨g, hg, hgf⟩
            have hgf_j : g j.succ = f j := by
              have := congrArg (fun x ↦ x j.succ) (e.eq_symm_apply.mp hgf.symm).symm
              simpa [e, finConsEquiv] using this
            exact hgf_j ▸ hg
          rw [hpre, ← (hMs 0).1, hcoupl.2.2 _ (by rw [hEt]; exact subset_univ _),
            rk_ground, (hMs 0).2, hproj_t j X]
          rcases k with _ | k'
          · exact Fin.elim0 j
          · simp only [Nat.add_sub_cancel, pow_succ', mul_assoc]
      · rintro ⟨_, ⟨⟨a₀, f₀⟩, ⟨ha₀, hf₀⟩, rfl⟩⟩ i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · refine ⟨e (a₀, f₀), ⟨(a₀, f₀), ⟨ha₀, hf₀⟩, rfl⟩, ?_⟩
          let S_C : Set (Fin n × (Fin k → Fin n)) := (Ms 0).E ×ˢ {f₀}
          have himg_S : e '' S_C = {x : Fin (k + 1) → Fin n | ∀ m ≠ 0, x m = e (a₀, f₀) m} := by
            ext g
            simp only [S_C, (hMs 0).1, mem_image, mem_prod, mem_univ, mem_singleton_iff,
              true_and, mem_ofPred_eq]
            refine ⟨?_, fun hg ↦ ⟨(g 0, f₀), rfl, ?_⟩⟩
            · rintro ⟨⟨a, f⟩, rfl, rfl⟩ m hm0
              obtain ⟨m', rfl⟩ := Fin.eq_succ_of_ne_zero hm0
              simp [e, finConsEquiv]
            · funext idx
              refine Fin.cases (by simp [e, finConsEquiv]) (fun m' ↦ ?_) idx
              have := hg m'.succ (Fin.succ_ne_zero m')
              simpa [e, finConsEquiv] using this.symm
          have hmap : (C ↾ S_C).mapEquiv e =
              M ↾ {x : Fin (k + 1) → Fin n | ∀ m ≠ 0, x m = e (a₀, f₀) m} := by
            rw [mapEquiv_restrict_eq, himg_S]
          have hiso1 : (M ↾ {x : Fin (k + 1) → Fin n | ∀ m ≠ 0, x m = e (a₀, f₀) m}).Iso
              (C ↾ S_C) :=
            (Iso.ofEquiv hmap).symm
          have hiso2 : (C ↾ S_C).Iso (Ms 0) :=
            matroidCouplingRestrictRightIso (Ms 0) M_tail hB₀ hBt hf₀
          exact ⟨hiso1.trans hiso2⟩
        · obtain ⟨b_t, hb_t, ⟨iso_t⟩⟩ := hiso_t ⟨f₀, hf₀⟩ j
          refine ⟨e (a₀, b_t), ⟨(a₀, b_t), ⟨ha₀, hb_t⟩, rfl⟩, ?_⟩
          let R_t : Set (Fin k → Fin n) := {f | ∀ m ≠ j, f m = b_t m}
          let S_C : Set (Fin n × (Fin k → Fin n)) := {a₀} ×ˢ M_tail.E
          let iso_left : (C ↾ S_C).Iso M_tail :=
            matroidCouplingRestrictLeftIso (Ms 0) M_tail hB₀ hBt ha₀
          have hRt_sub : R_t ⊆ M_tail.E := by rw [hEt]; exact subset_univ _
          have hsymm_img : iso_left.symm.image R_t = {a₀} ×ˢ R_t := by
            ext ⟨a, f⟩
            simp only [Iso.image_def, Iso.symm_toEquiv, mem_image, mem_preimage,
              iso_left, matroidCouplingRestrictLeftIso, Iso.ofForallIndep_toEquiv,
              Equiv.coe_fn_symm_mk, mem_prod, mem_singleton_iff, R_t, mem_ofPred_eq]
            refine ⟨?_, fun ⟨ha, hf⟩ ↦ ?_⟩
            · rintro ⟨q, ⟨⟨g, hgE⟩, hgf, hqg⟩, hqa⟩
              have hval : (a₀, g) = (a, f) := by
                have h1 : (q : Fin n × (Fin k → Fin n)) = (a, f) := hqa
                have h2 : ((⟨(a₀, g), ⟨rfl, hgE⟩⟩ : (C ↾ S_C).E) : Fin n × (Fin k → Fin n)) =
                    (q : Fin n × (Fin k → Fin n)) := congrArg Subtype.val hqg
                exact h2.trans h1
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hval
              exact ⟨rfl, hgf⟩
            · exact ⟨⟨(a, f), ⟨ha, hRt_sub hf⟩⟩, ⟨⟨f, hRt_sub hf⟩, hf,
                Subtype.ext (Prod.ext ha.symm rfl)⟩, rfl⟩
          have hiso_CRt : (C ↾ ({a₀} ×ˢ R_t)).Iso (M_tail ↾ R_t) := by
            have hres_C : (C ↾ S_C) ↾ ({a₀} ×ˢ R_t) = C ↾ ({a₀} ×ˢ R_t) :=
              restrict_restrict_eq C (prod_mono_right hRt_sub)
            let iso₁ := iso_left.restrict (iso_left.symm.image_subset_ground R_t)
            have heq₁ : (C ↾ S_C) ↾ iso_left.symm.image R_t = C ↾ ({a₀} ×ˢ R_t) := by
              rw [hsymm_img, hres_C]
            have heq₂ : M_tail ↾ iso_left.image (iso_left.symm.image R_t) = M_tail ↾ R_t := by
              rw [iso_left.image_symm_image hRt_sub]
            exact (isoOfEq heq₁.symm).trans (iso₁.trans (isoOfEq heq₂))
          have himg_M : e '' ({a₀} ×ˢ R_t) =
              {x : Fin (k + 1) → Fin n | ∀ m ≠ j.succ, x m = e (a₀, b_t) m} := by
            ext g
            simp only [mem_image, mem_prod, mem_singleton_iff, R_t, mem_ofPred_eq]
            refine ⟨?_, fun hg ↦ ⟨(a₀, fun m' ↦ g m'.succ), ⟨rfl, fun m' hm' ↦ ?_⟩, ?_⟩⟩
            · rintro ⟨⟨a, f⟩, ⟨rfl, hf⟩, rfl⟩ m hm
              refine Fin.cases (fun _ ↦ by simp [e, finConsEquiv]) (fun m' hm' ↦ ?_) m hm
              have hmj : m' ≠ j := fun h ↦ hm' (congrArg Fin.succ h)
              simpa [e, finConsEquiv] using hf m' hmj
            · have := hg m'.succ (fun h ↦ hm' (Fin.succ_injective _ h))
              simpa [e, finConsEquiv] using this
            · funext idx
              refine Fin.cases ?_ (fun m' ↦ by simp [e, finConsEquiv]) idx
              have := hg 0 (Fin.succ_ne_zero j).symm
              simpa [e, finConsEquiv] using this.symm
          have hmap : (C ↾ ({a₀} ×ˢ R_t)).mapEquiv e =
              M ↾ {x : Fin (k + 1) → Fin n | ∀ m ≠ j.succ, x m = e (a₀, b_t) m} := by
            rw [mapEquiv_restrict_eq, himg_M]
          have hiso_MC : (M ↾ {x : Fin (k + 1) → Fin n | ∀ m ≠ j.succ, x m = e (a₀, b_t) m}).Iso
              (C ↾ ({a₀} ×ˢ R_t)) :=
            (Iso.ofEquiv hmap).symm
          exact ⟨hiso_MC.trans (hiso_CRt.trans iso_t)⟩

/-- Universal rank-$r$ projection power over $[n]^{N_{r,n}}$: for all $r, n \in \mathbb{N}$, there
exists a matroid $M$ on $\mathrm{Fin}(N_{r,n}) \to \mathrm{Fin}(n)$ with ground set `Set.univ` and
rank $r^{N_{r,n}}$ such that every rank-$r$ matroid $M'$ on `Fin n` with `M'.E = univ` is a
coordinate projection of $M$ up to a permutation of `Fin n`, and when $n > 0$, arises as an
isomorphic coordinate fiber restriction of $M$. -/
theorem exists_matroid_over_pow_isoClassCount (r n : ℕ) :
    ∃ M : Matroid (Fin (isoClassCount r n) → Fin n),
      M.E = univ ∧ M.rank = r ^ isoClassCount r n ∧
      ∀ M' : Matroid (Fin n), M'.E = univ → M'.rank = r →
        ∃ (i : Fin (isoClassCount r n)) (σ : Fin n ≃ Fin n),
          (∀ X : Set (Fin n),
            M.rk {x | x i ∈ σ '' X} = r ^ (isoClassCount r n - 1) * M'.rk X) ∧
          (0 < n → ∃ b : Fin (isoClassCount r n) → Fin n,
            (M ↾ {x | ∀ j ≠ i, x j = b j}).IsIso M') := by
  classical
  let Q := Quotient (rankMatroidSetoid r n)
  let eqv : Fin (isoClassCount r n) ≃ Q := (Finite.equivFin Q).symm
  let Ms : Fin (isoClassCount r n) → Matroid (Fin n) := fun i ↦ (Quotient.out (eqv i)).1
  have hMs : ∀ i, (Ms i).E = univ ∧ (Ms i).rank = r := fun i ↦ (Quotient.out (eqv i)).2
  obtain ⟨M, B, hME, hMB, hMr, hproj, hiso⟩ := exists_multi_matroid_coupling Ms hMs
  refine ⟨M, hME, hMr, fun M' hM'E hM'r ↦ ?_⟩
  let q : Q := Quotient.mk (rankMatroidSetoid r n) ⟨M', hM'E, hM'r⟩
  let i : Fin (isoClassCount r n) := eqv.symm q
  have hq_eq : eqv i = q := eqv.apply_symm_apply q
  have hiso_i : (Ms i).IsIso M' := Quotient.exact (Quotient.out_eq (eqv i) |>.trans hq_eq)
  obtain ⟨e_iso⟩ := hiso_i.symm
  let σ : Fin n ≃ Fin n :=
    { toFun := fun x ↦ (e_iso.toEquiv ⟨x, by rw [hM'E]; trivial⟩).1
      invFun := fun y ↦ (e_iso.toEquiv.symm ⟨y, by rw [(hMs i).1]; trivial⟩).1
      left_inv := fun x ↦ congrArg Subtype.val
        (e_iso.toEquiv.symm_apply_apply ⟨x, by rw [hM'E]; trivial⟩)
      right_inv := fun y ↦ congrArg Subtype.val
        (e_iso.toEquiv.apply_symm_apply ⟨y, by rw [(hMs i).1]; trivial⟩) }
  refine ⟨i, σ, fun X ↦ ?_, fun hn ↦ ?_⟩
  · have himg : σ '' X = e_iso.image X := by
      ext y
      simp only [σ, Equiv.coe_fn_mk, Iso.image_def, mem_image, mem_preimage]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨e_iso.toEquiv ⟨x, by rw [hM'E]; trivial⟩,
          ⟨⟨x, by rw [hM'E]; trivial⟩, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨p, hpX, rfl⟩, rfl⟩
        exact ⟨p.1, hpX, rfl⟩
    rw [himg, hproj i (e_iso.image X), e_iso.rk_image (by rw [hM'E]; exact subset_univ X)]
  · rcases eq_or_ne r 0 with rfl | hr0
    · let b₀ : Fin (isoClassCount 0 n) → Fin n := fun _ ↦ ⟨0, hn⟩
      refine ⟨b₀, ?_⟩
      have hNpos : 0 < isoClassCount 0 n :=
        Nat.pos_of_ne_zero fun hz ↦ Nat.not_lt_zero n ((isoClassCount_eq_zero_iff 0 n).mp hz)
      have hMr0 : M.rank = 0 := by rw [hMr, zero_pow hNpos.ne']
      have _ : M.Finite := ⟨hME ▸ finite_univ⟩
      have _ : M'.Finite := ⟨hM'E ▸ finite_univ⟩
      let R : Set (Fin (isoClassCount 0 n) → Fin n) := {x | ∀ j ≠ i, x j = b₀ j}
      let g : (M ↾ R).E ≃ M'.E :=
        { toFun := fun p ↦ ⟨p.1 i, by rw [hM'E]; trivial⟩
          invFun := fun y ↦ ⟨Function.update b₀ i y.1,
            by rw [restrict_ground_eq]; exact fun j hj ↦ Function.update_of_ne hj y.1 b₀⟩
          left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| funext fun j ↦ by
            have hxR : x ∈ R := by rwa [restrict_ground_eq] at hx
            by_cases hji : j = i
            · subst hji; exact Function.update_self i (x i) b₀
            · exact (Function.update_of_ne hji (x i) b₀).trans (hxR j hji).symm
          right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (Function.update_self i y b₀) }
      refine ⟨Iso.ofForallIndep g fun I ↦ ?_⟩
      have hindM : ∀ S : Set (Fin (isoClassCount 0 n) → Fin n), M.Indep S ↔ S = ∅ := fun S ↦ by
        refine ⟨fun hS ↦ ?_, fun hS ↦ hS ▸ M.empty_indep⟩
        have hc : S.ncard = 0 := Nat.eq_zero_of_le_zero
          (hS.rk_eq_ncard ▸ (M.rk_le_rank S).trans_eq hMr0)
        exact (ncard_eq_zero (toFinite S)).mp hc
      have hindM' : ∀ S : Set (Fin n), M'.Indep S ↔ S = ∅ := fun S ↦ by
        refine ⟨fun hS ↦ ?_, fun hS ↦ hS ▸ M'.empty_indep⟩
        have hc : S.ncard = 0 := Nat.eq_zero_of_le_zero
          (hS.rk_eq_ncard ▸ (M'.rk_le_rank S).trans_eq hM'r)
        exact (ncard_eq_zero (toFinite S)).mp hc
      have hsubR : ((↑) '' I : Set (Fin (isoClassCount 0 n) → Fin n)) ⊆ R := by
        rintro _ ⟨p, _, rfl⟩; exact p.2
      rw [restrict_indep_iff, and_iff_left hsubR, hindM, hindM']
      simp only [image_eq_empty]
    · have hB_ne : B.Nonempty := by
        have hpos : 0 < B.ncard := by
          rw [hMB.ncard_eq_rank, hMr]
          exact pow_pos (Nat.pos_of_ne_zero hr0) _
        exact nonempty_of_ncard_ne_zero hpos.ne'
      obtain ⟨b, _, hiso_b⟩ := hiso hB_ne i
      exact ⟨b, hiso_b.trans hiso_i⟩

/-- Coordinate-free variant of `exists_matroid_over_pow_isoClassCount`: the matroid $M$ on
$[n]^{N_{r,n}}$ of rank $r^{N_{r,n}}$ contains every rank-$r$ matroid $M''$ on any $n$-element
ground set (`M''.E.ncard = n`) as an isomorphic coordinate projection and (when $n > 0$) fiber
restriction. -/
theorem exists_matroid_over_pow_isoClassCount_of_card (r n : ℕ) :
    ∃ M : Matroid (Fin (isoClassCount r n) → Fin n),
      M.E = univ ∧ M.rank = r ^ isoClassCount r n ∧
      ∀ {α : Type*} (M'' : Matroid α), M''.Finite → M''.E.ncard = n → M''.rank = r →
        ∃ (i : Fin (isoClassCount r n)) (φ : M''.E ≃ Fin n),
          (∀ X ⊆ M''.E,
            M.rk {x | x i ∈ φ '' (Subtype.val ⁻¹' X)} =
              r ^ (isoClassCount r n - 1) * M''.rk X) ∧
          (0 < n → ∃ b : Fin (isoClassCount r n) → Fin n,
            (M ↾ {x | ∀ j ≠ i, x j = b j}).IsIso M'') := by
  obtain ⟨M, hME, hMr, hprop⟩ := exists_matroid_over_pow_isoClassCount r n
  refine ⟨M, hME, hMr, fun {α} M'' hfin hcard hrk ↦ ?_⟩
  let _ : M''.Finite := hfin
  let _ : Fintype ↥M''.E := M''.ground_finite.fintype
  have hcard_sub : Fintype.card ↥M''.E = n := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hcard
  let τ : ↥M''.E ≃ Fin n := Fintype.equivFinOfCardEq hcard_sub
  let M' : Matroid (Fin n) := (M''.restrictSubtype M''.E).mapEquiv τ
  have hM'E : M'.E = univ := by
    rw [mapEquiv_ground_eq, restrictSubtype_ground, image_univ, Equiv.range_eq_univ]
  let g : M''.E ≃ M'.E :=
    { toFun := fun x ↦ ⟨τ x, by rw [hM'E]; trivial⟩
      invFun := fun y ↦ τ.symm y.1
      left_inv := fun x ↦ τ.symm_apply_apply x
      right_inv := fun y ↦ Subtype.ext (τ.apply_symm_apply y.1) }
  let hiso_sub : M''.Iso M' :=
    Iso.ofForallIndep g fun I ↦ by
      have himg : τ.symm '' ((↑) '' (g '' I)) = I := by
        ext x
        simp only [g, Equiv.coe_fn_mk, mem_image]
        exact ⟨fun ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, h⟩ ↦ (τ.symm_apply_apply z ▸ h) ▸ hz,
          fun hx ↦ ⟨τ x, ⟨⟨τ x, _⟩, ⟨x, hx, rfl⟩, rfl⟩, τ.symm_apply_apply x⟩⟩
      rw [mapEquiv_indep_iff, himg, restrictSubtype_indep_iff]
  have hM'r : M'.rank = r := hiso_sub.rank_eq.symm.trans hrk
  obtain ⟨i, σ, hproj, hiso⟩ := hprop M' hM'E hM'r
  refine ⟨i, τ.trans σ, fun X hX ↦ ?_, fun hn ↦ ?_⟩
  · have himg_eq : (τ.trans σ) '' (Subtype.val ⁻¹' X) = σ '' (hiso_sub.image X) := by
      ext y
      simp only [Equiv.coe_trans, image_comp, Iso.image_def, hiso_sub, g,
        Iso.ofForallIndep_toEquiv, Equiv.coe_fn_mk, mem_image]
      constructor
      · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨τ x, ⟨⟨τ x, by rw [hM'E]; trivial⟩, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
        exact ⟨τ x, ⟨x, hx, rfl⟩, rfl⟩
    rw [himg_eq, hproj (hiso_sub.image X), hiso_sub.rk_image hX]
  · obtain ⟨b, hb⟩ := hiso hn
    exact ⟨b, hb.trans ⟨hiso_sub.symm⟩⟩

end IsoClassProduct

end Papers.arxiv_2411_02197
