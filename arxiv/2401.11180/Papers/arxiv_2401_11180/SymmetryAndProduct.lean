module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liao Qianfen, Liu Weijun, "Generalized
   Cayley graphs and perfect code", arXiv:2401.11180, https://arxiv.org/abs/2401.11180. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GeneralizedCayley
public import Papers.arxiv_2401_11180.SubsetPerfectCode

import TauCeti.Algebra.Group.Prod

/-!
# Conjugation Symmetries and Direct Products of Generalized Cayley Perfect Codes

Formalization of the symmetry and direct-product results of Section 2 of Liao Qianfen and Liu
Weijun, *Generalized Cayley graphs and perfect code* (`arXiv:2401.11180`), over canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- **Fixed-subgroup conjugation and automorphism transport**:
  `Papers.«arxiv-2401.11180».isPerfectCode_inv_conj_iff_of_mem_fixedSubgroup`,
  `Papers.«arxiv-2401.11180».isPerfectCode_inv_conj_of_mem_fixedSubgroup`,
  `Papers.«arxiv-2401.11180».isGenCayleySubset_inv_conj_and_isPerfectCode_of_mem_fixedSubgroup`,
  `Papers.«arxiv-2401.11180».IsSubgroupPerfectCode.inv_conj_of_mem_fixedSubgroup`,
  `Papers.«arxiv-2401.11180».conj_sq_eq_one`,
  `Papers.«arxiv-2401.11180».isPerfectCode_aut_iff`,
  `Papers.«arxiv-2401.11180».isPerfectCode_aut_subgroup_iff`,
  `Papers.«arxiv-2401.11180».isGenCayleySubset_conj_and_isPerfectCode_aut`,
  `Papers.«arxiv-2401.11180».IsSubgroupPerfectCode.map_aut`,
  `Papers.«arxiv-2401.11180».isGenCayleySubset_and_isPerfectCode_conj_inv_conj`,
  `Papers.«arxiv-2401.11180».IsSubgroupPerfectCode.map_aut_inv_conj`.
- **Direct-product automorphism sets and transversals**:
  `Papers.«arxiv-2401.11180».prodCongr_sq_eq_one`,
  `Papers.«arxiv-2401.11180».genCayleyInvolutiveSet_prodCongr`,
  `Papers.«arxiv-2401.11180».genCayleyInvolutiveSet_prodCongr_eq_sdiff_omegaSet`,
  `Papers.«arxiv-2401.11180».isComplement_prod`.
- **Direct-product perfect codes and total perfect codes**:
  `Papers.«arxiv-2401.11180».isPerfectCode_subgroup_prod_union_axes`,
  `Papers.«arxiv-2401.11180».IsSubgroupPerfectCode.prod`,
  `Papers.«arxiv-2401.11180».genCayley_prod_adj_iff`,
  `Papers.«arxiv-2401.11180».isTotalPerfectCode_prod_of_isTotalPerfectCode`,
  `Papers.«arxiv-2401.11180».isTotalPerfectCode_subgroup_prod`,
  `Papers.«arxiv-2401.11180».IsSubgroupTotalPerfectCode.prod`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.11180`):
- Proposition 2.10 (`\label{pro2.10}`, `main.tex:225-248`):
  `isPerfectCode_inv_conj_iff_of_mem_fixedSubgroup`,
  `isPerfectCode_inv_conj_of_mem_fixedSubgroup`,
  `isGenCayleySubset_inv_conj_and_isPerfectCode_of_mem_fixedSubgroup`,
  `IsSubgroupPerfectCode.inv_conj_of_mem_fixedSubgroup`.
- Proposition 2.11 (`\label{pro2.11}`, `main.tex:250-276`):
  `conj_sq_eq_one`, `isPerfectCode_aut_iff`, `isPerfectCode_aut_subgroup_iff`,
  `isGenCayleySubset_conj_and_isPerfectCode_aut`, `IsSubgroupPerfectCode.map_aut`.
- Proposition 2.12 (`\label{pro2.12}`, `main.tex:280-283`, repaired):
  `isGenCayleySubset_and_isPerfectCode_conj_inv_conj`,
  `IsSubgroupPerfectCode.map_aut_inv_conj`.
- Lemma 2.13 and product sets (`\label{lem2.13}`, `main.tex:285-323`):
  `prodCongr_sq_eq_one`, `genCayleyInvolutiveSet_prodCongr`,
  `genCayleyInvolutiveSet_prodCongr_eq_sdiff_omegaSet`, together with `MulAut.omegaSet_prodCongr`,
  `MulAut.antiFixedSet_prodCongr`, `MulAut.IsGenCayleySubset.prod`, and
  `MulAut.IsGenCayleySubset.prod_union_axes` from
  `PaperLib.Combinatorics.SimpleGraph.GeneralizedCayley`.
- Section 2 subgroup perfect code product (`main.tex:325-337`):
  `isComplement_prod`, `isPerfectCode_subgroup_prod_union_axes`, `IsSubgroupPerfectCode.prod`.
- Section 2 total perfect code product (`main.tex:340-343`, repaired):
  `genCayley_prod_adj_iff`, `isTotalPerfectCode_prod_of_isTotalPerfectCode`,
  `isTotalPerfectCode_subgroup_prod`, `IsSubgroupTotalPerfectCode.prod`.

## Formalization notes

1. Proposition 2.12 (`main.tex:280-283`) asserts that $H^\beta$ is a perfect code of
   $GC(G, g^{-1} S^\beta g, \alpha^\beta)$ for $g \in \Fix_{\alpha^\beta}(G)$, omitting the
   conjugation of $H^\beta$ by $g$. When $g$ does not normalize $H^\beta$, $H^\beta$ need not be
   a perfect code of $GC(G, g^{-1} S^\beta g, \alpha^\beta)$; the repaired conclusion replaces
   $H^\beta$ with $g^{-1} H^\beta g$.
2. The second product proposition (`main.tex:340-343`) assumes that $H_1$ and $H_2$ are
   subgroup perfect codes rather than subgroup total perfect codes. Since
   $GC(G_1 \times G_2, S_1 \times S_2, \bar{\alpha})$ is the tensor product of
   $GC(G_1, S_1, \alpha_1)$ and $GC(G_2, S_2, \alpha_2)$, a perfect code (which is an independent
   set) leaves every vertex in $H_1 \times H_2$ without neighbors in $H_1 \times H_2$. The
   repaired theorems assume `IsTotalPerfectCode` (respectively `IsSubgroupTotalPerfectCode`) on
   each factor.
-/

public section

namespace Papers.arxiv_2401_11180

open SimpleGraph

/-! ### 1. Conjugation and Automorphism Symmetries of Perfect Codes -/

section Symmetries

variable {G : Type*} [Group G]

private lemma image_conj_inv_eq (g : G) (S : Set G) :
    (MulAut.conj g⁻¹ : G → G) '' S = (fun x ↦ g⁻¹ * x * g) '' S := by
  ext y
  simp

private lemma coe_map_conj_inv (g : G) (H : Subgroup G) :
    ((H.map (MulAut.conj g⁻¹ : G →* G) : Subgroup G) : Set G) =
      (fun x ↦ g⁻¹ * x * g) '' (H : Set G) := by
  rw [Subgroup.coe_map]
  exact image_conj_inv_eq g (H : Set G)

/-- Conjugating both the connection set `S` and a subset `X` by `g⁻¹ · g` for an element
`g ∈ TauCeti.fixedSubgroup (α : G →* G)` preserves and reflects the perfect-code property in
`genCayley S α`. This strictly generalizes the subgroup fixed-point conjugation symmetry to
arbitrary subsets `X` and arbitrary automorphisms `α : MulAut G` without assuming `α ^ 2 = 1`. -/
theorem isPerfectCode_inv_conj_iff_of_mem_fixedSubgroup {α : MulAut G} (S X : Set G) {g : G}
    (hg : g ∈ TauCeti.fixedSubgroup (α : G →* G)) :
    (genCayley ((fun x ↦ g⁻¹ * x * g) '' S) α).IsPerfectCode ((fun x ↦ g⁻¹ * x * g) '' X) ↔
      (genCayley S α).IsPerfectCode X := by
  have hgInv : g⁻¹ ∈ TauCeti.fixedSubgroup (α : G →* G) :=
    (TauCeti.fixedSubgroup (α : G →* G)).inv_mem hg
  let e : genCayley S α ≃g genCayley ((MulAut.conj g⁻¹ : G → G) '' S) α :=
    (genCayleyMulLeftIso ((MulAut.conj g⁻¹ : G → G) '' S) α hgInv).comp
      (genCayleyMulRightIso S α hg)
  have heImg : (e : G → G) '' X = (fun x ↦ g⁻¹ * x * g) '' X :=
    Set.image_congr fun x _ ↦ (mul_assoc g⁻¹ x g).symm
  rw [← image_conj_inv_eq g S, ← heImg]
  exact e.isPerfectCode_image_iff

/-- If a subgroup `H ≤ G` is a perfect code of `genCayley S α` and `g ∈ TauCeti.fixedSubgroup α`,
then `g⁻¹ H g` (`H.map (MulAut.conj g⁻¹ : G →* G)`) is a perfect code of
`genCayley ((fun x ↦ g⁻¹ * x * g) '' S) α`. This strictly generalizes the involutive setting to
arbitrary automorphisms `α : MulAut G` without assuming `α ^ 2 = 1`. -/
theorem isPerfectCode_inv_conj_of_mem_fixedSubgroup {α : MulAut G} (S : Set G) {H : Subgroup G}
    {g : G} (hg : g ∈ TauCeti.fixedSubgroup (α : G →* G))
    (hH : (genCayley S α).IsPerfectCode (H : Set G)) :
    (genCayley ((fun x ↦ g⁻¹ * x * g) '' S) α).IsPerfectCode
      ((H.map (MulAut.conj g⁻¹ : G →* G) : Subgroup G) : Set G) := by
  rw [coe_map_conj_inv g H]
  exact (isPerfectCode_inv_conj_iff_of_mem_fixedSubgroup S (H : Set G) hg).mpr hH

/-- Conjugating an `α`-generalized Cayley subset `S` and subgroup perfect code `H` by
`g ∈ TauCeti.fixedSubgroup (α : G →* G)` yields an `α`-generalized Cayley subset `g⁻¹ S g`
and subgroup perfect code `g⁻¹ H g`. This strictly generalizes the paper statement to arbitrary
automorphisms `α : MulAut G` without assuming `α ^ 2 = 1`. -/
theorem isGenCayleySubset_inv_conj_and_isPerfectCode_of_mem_fixedSubgroup {α : MulAut G}
    {S : Set G} (hs : MulAut.IsGenCayleySubset α S) {H : Subgroup G}
    (hH : (genCayley S α).IsPerfectCode (H : Set G)) {g : G}
    (hg : g ∈ TauCeti.fixedSubgroup (α : G →* G)) :
    MulAut.IsGenCayleySubset α ((fun x ↦ g⁻¹ * x * g) '' S) ∧
      (genCayley ((fun x ↦ g⁻¹ * x * g) '' S) α).IsPerfectCode
        ((H.map (MulAut.conj g⁻¹ : G →* G) : Subgroup G) : Set G) :=
  ⟨hs.inv_conj_of_mem_fixedSubgroup hg, isPerfectCode_inv_conj_of_mem_fixedSubgroup S hg hH⟩

/-- Conjugating a subgroup perfect code `H` with respect to `α` by an element
`g ∈ TauCeti.fixedSubgroup (α : G →* G)` yields a subgroup perfect code `g⁻¹ H g` with respect
to `α`. -/
theorem IsSubgroupPerfectCode.inv_conj_of_mem_fixedSubgroup {α : MulAut G} {H : Subgroup G}
    (hH : IsSubgroupPerfectCode α H) {g : G}
    (hg : g ∈ TauCeti.fixedSubgroup (α : G →* G)) :
    IsSubgroupPerfectCode α (H.map (MulAut.conj g⁻¹ : G →* G)) := by
  obtain ⟨S, hs, hpc⟩ := isSubgroupPerfectCode_iff.mp hH
  obtain ⟨hs', hpc'⟩ :=
    isGenCayleySubset_inv_conj_and_isPerfectCode_of_mem_fixedSubgroup hs hpc hg
  exact isSubgroupPerfectCode_iff.mpr ⟨_, hs', hpc'⟩

/-- Conjugating an involutory automorphism `α` (`α ^ 2 = 1`) by any `β : MulAut G` produces an
involutory automorphism `β * α * β⁻¹`. -/
theorem conj_sq_eq_one {α : MulAut G} (hα : α ^ 2 = 1) (β : MulAut G) :
    (β * α * β⁻¹) ^ 2 = 1 := by
  rw [sq]
  calc (β * α * β⁻¹) * (β * α * β⁻¹)
      = β * (α * (β⁻¹ * β) * α) * β⁻¹ := by simp only [mul_assoc]
    _ = β * (α * α) * β⁻¹ := by simp [mul_assoc]
    _ = 1 := by rw [← sq, hα, mul_one, mul_inv_cancel]

/-- Automorphism transport of perfect codes: `β '' X` is a perfect code of
`genCayley (β '' S) (β * α * β⁻¹)` iff `X` is a perfect code of `genCayley S α`. This holds
for arbitrary `α β : MulAut G` without assuming `α ^ 2 = 1`. -/
theorem isPerfectCode_aut_iff (α β : MulAut G) (S X : Set G) :
    (genCayley ((β : G → G) '' S) (β * α * β⁻¹)).IsPerfectCode ((β : G → G) '' X) ↔
      (genCayley S α).IsPerfectCode X := by
  have heImg : (genCayleyAutIso S α β : G → G) '' X = (β : G → G) '' X :=
    Set.image_congr fun x _ ↦ genCayleyAutIso_apply S α β x
  rw [← heImg]
  exact (genCayleyAutIso S α β).isPerfectCode_image_iff

/-- Subgroup form of automorphism transport for perfect codes: `H.map (β : G →* G)` is a perfect
code of `genCayley (β '' S) (β * α * β⁻¹)` iff `H` is a perfect code of `genCayley S α`. -/
theorem isPerfectCode_aut_subgroup_iff (α β : MulAut G) (S : Set G) (H : Subgroup G) :
    (genCayley ((β : G → G) '' S) (β * α * β⁻¹)).IsPerfectCode
        ((H.map (β : G →* G) : Subgroup G) : Set G) ↔
      (genCayley S α).IsPerfectCode (H : Set G) := by
  rw [Subgroup.coe_map]
  exact isPerfectCode_aut_iff α β S (H : Set G)

/-- Transporting an `α`-generalized Cayley subset `S` and subgroup perfect code `H` along any
automorphism `β : MulAut G` yields a `(β * α * β⁻¹)`-generalized Cayley subset `β '' S` and
subgroup perfect code `H.map (β : G →* G)`. This strictly generalizes the paper statement to
arbitrary automorphisms `α : MulAut G` without assuming `α ^ 2 = 1`. -/
theorem isGenCayleySubset_conj_and_isPerfectCode_aut {α : MulAut G} {S : Set G}
    (hs : MulAut.IsGenCayleySubset α S) {H : Subgroup G}
    (hH : (genCayley S α).IsPerfectCode (H : Set G)) (β : MulAut G) :
    MulAut.IsGenCayleySubset (β * α * β⁻¹) ((β : G → G) '' S) ∧
      (genCayley ((β : G → G) '' S) (β * α * β⁻¹)).IsPerfectCode
        ((H.map (β : G →* G) : Subgroup G) : Set G) :=
  ⟨hs.image_conj β, (isPerfectCode_aut_subgroup_iff α β S H).mpr hH⟩

/-- Transporting a subgroup perfect code `H` with respect to `α` along `β : MulAut G` yields a
subgroup perfect code `H.map (β : G →* G)` with respect to `β * α * β⁻¹`. -/
theorem IsSubgroupPerfectCode.map_aut {α : MulAut G} {H : Subgroup G}
    (hH : IsSubgroupPerfectCode α H) (β : MulAut G) :
    IsSubgroupPerfectCode (β * α * β⁻¹) (H.map (β : G →* G)) := by
  obtain ⟨S, hs, hpc⟩ := isSubgroupPerfectCode_iff.mp hH
  obtain ⟨hs', hpc'⟩ := isGenCayleySubset_conj_and_isPerfectCode_aut hs hpc β
  exact isSubgroupPerfectCode_iff.mpr ⟨_, hs', hpc'⟩

/-- Repaired symmetry combining automorphism transport and fixed-point conjugation: for any
`β : MulAut G` and `g ∈ TauCeti.fixedSubgroup ((β * α * β⁻¹ : MulAut G) : G →* G)`,
`g⁻¹ (β '' S) g` is a `(β * α * β⁻¹)`-generalized Cayley subset and
`(H.map (β : G →* G)).map (MulAut.conj g⁻¹ : G →* G)` (`g⁻¹ H^β g`, repairing the source text's
omission of conjugation by `g`) is a perfect code of
`genCayley ((fun x ↦ g⁻¹ * x * g) '' (β '' S)) (β * α * β⁻¹)`. This also strictly generalizes the
statement to arbitrary automorphisms `α : MulAut G` without assuming `α ^ 2 = 1`. -/
theorem isGenCayleySubset_and_isPerfectCode_conj_inv_conj {α : MulAut G} {S : Set G}
    (hs : MulAut.IsGenCayleySubset α S) {H : Subgroup G}
    (hH : (genCayley S α).IsPerfectCode (H : Set G)) (β : MulAut G) {g : G}
    (hg : g ∈ TauCeti.fixedSubgroup ((β * α * β⁻¹ : MulAut G) : G →* G)) :
    MulAut.IsGenCayleySubset (β * α * β⁻¹)
        ((fun x ↦ g⁻¹ * x * g) '' ((β : G → G) '' S)) ∧
      (genCayley ((fun x ↦ g⁻¹ * x * g) '' ((β : G → G) '' S)) (β * α * β⁻¹)).IsPerfectCode
        (((H.map (β : G →* G)).map (MulAut.conj g⁻¹ : G →* G) : Subgroup G) : Set G) := by
  obtain ⟨hsβ, hHβ⟩ := isGenCayleySubset_conj_and_isPerfectCode_aut hs hH β
  exact isGenCayleySubset_inv_conj_and_isPerfectCode_of_mem_fixedSubgroup hsβ hHβ hg

/-- Combined automorphism transport and fixed-point conjugation for `IsSubgroupPerfectCode`. -/
theorem IsSubgroupPerfectCode.map_aut_inv_conj {α : MulAut G} {H : Subgroup G}
    (hH : IsSubgroupPerfectCode α H) (β : MulAut G) {g : G}
    (hg : g ∈ TauCeti.fixedSubgroup ((β * α * β⁻¹ : MulAut G) : G →* G)) :
    IsSubgroupPerfectCode (β * α * β⁻¹)
      ((H.map (β : G →* G)).map (MulAut.conj g⁻¹ : G →* G)) :=
  (hH.map_aut β).inv_conj_of_mem_fixedSubgroup hg

end Symmetries

/-! ### 2. Product Automorphisms and Product Generalized Cayley Subsets -/

section ProductSets

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]

/-- The product automorphism `α₁.prodCongr α₂` is an involution whenever `α₁` and `α₂` are
involutions. -/
theorem prodCongr_sq_eq_one {α₁ : MulAut G₁} {α₂ : MulAut G₂}
    (hα₁ : α₁ ^ 2 = 1) (hα₂ : α₂ ^ 2 = 1) :
    (α₁.prodCongr α₂) ^ 2 = 1 := by
  rw [MulAut.sq_eq_one_iff_forall]
  rintro ⟨x₁, x₂⟩
  simp [MulEquiv.prodCongr_apply, MulAut.apply_apply_of_sq_eq_one hα₁ x₁,
    MulAut.apply_apply_of_sq_eq_one hα₂ x₂]

/-- The involutive generalized Cayley generator set of `α₁.prodCongr α₂` equals the product of
the anti-fixed sets minus the product of the omega sets. -/
theorem genCayleyInvolutiveSet_prodCongr (α₁ : MulAut G₁) (α₂ : MulAut G₂) :
    MulAut.genCayleyInvolutiveSet (α₁.prodCongr α₂) =
      (MulAut.antiFixedSet α₁ ×ˢ MulAut.antiFixedSet α₂) \
        (MulAut.omegaSet α₁ ×ˢ MulAut.omegaSet α₂) := by
  rw [MulAut.genCayleyInvolutiveSet_def, MulAut.antiFixedSet_prodCongr, MulAut.omegaSet_prodCongr]

/-- Equivalent form expressing `MulAut.genCayleyInvolutiveSet (α₁.prodCongr α₂)` as
`(antiFixedSet α₁ ×ˢ antiFixedSet α₂) \ omegaSet (α₁.prodCongr α₂)`. -/
theorem genCayleyInvolutiveSet_prodCongr_eq_sdiff_omegaSet
    (α₁ : MulAut G₁) (α₂ : MulAut G₂) :
    MulAut.genCayleyInvolutiveSet (α₁.prodCongr α₂) =
      (MulAut.antiFixedSet α₁ ×ˢ MulAut.antiFixedSet α₂) \
        MulAut.omegaSet (α₁.prodCongr α₂) := by
  rw [MulAut.genCayleyInvolutiveSet_def, MulAut.antiFixedSet_prodCongr]

end ProductSets

/-! ### 3. Direct Products of Subgroup Perfect Codes and Total Perfect Codes -/

section ProductCodes

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]

/-- Products of right (or left) coset complements are complements in the direct product group. -/
theorem isComplement_prod {H₁ T₁ : Set G₁} {H₂ T₂ : Set G₂}
    (h₁ : Subgroup.IsComplement H₁ T₁) (h₂ : Subgroup.IsComplement H₂ T₂) :
    Subgroup.IsComplement (H₁ ×ˢ H₂) (T₁ ×ˢ T₂) := by
  rw [Subgroup.isComplement_iff_existsUnique_mul_inv_mem]
  rintro ⟨g₁, g₂⟩
  obtain ⟨⟨t₁, ht₁⟩, hgt₁, ht₁_uniq⟩ :=
    Subgroup.isComplement_iff_existsUnique_mul_inv_mem.mp h₁ g₁
  obtain ⟨⟨t₂, ht₂⟩, hgt₂, ht₂_uniq⟩ :=
    Subgroup.isComplement_iff_existsUnique_mul_inv_mem.mp h₂ g₂
  refine ⟨⟨(t₁, t₂), ⟨ht₁, ht₂⟩⟩, ⟨hgt₁, hgt₂⟩, ?_⟩
  rintro ⟨⟨s₁, s₂⟩, ⟨hs₁, hs₂⟩⟩ ⟨hgs₁, hgs₂⟩
  have heq₁ : s₁ = t₁ := congrArg Subtype.val (ht₁_uniq ⟨s₁, hs₁⟩ hgs₁)
  have heq₂ : s₂ = t₂ := congrArg Subtype.val (ht₂_uniq ⟨s₂, hs₂⟩ hgs₂)
  exact Subtype.ext (Prod.ext heq₁ heq₂)

private lemma insert_one_prod_union_axes (S₁ : Set G₁) (S₂ : Set G₂) :
    insert (1 : G₁ × G₂) ((S₁ ×ˢ S₂) ∪ ({1} ×ˢ S₂) ∪ (S₁ ×ˢ {1})) =
      (insert (1 : G₁) S₁) ×ˢ (insert (1 : G₂) S₂) := by
  ext ⟨x₁, x₂⟩
  simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
    Prod.ext_iff, Prod.fst_one, Prod.snd_one]
  tauto

private lemma coe_subgroup_prod (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) :
    ((H₁.prod H₂ : Subgroup (G₁ × G₂)) : Set (G₁ × G₂)) = (H₁ : Set G₁) ×ˢ (H₂ : Set G₂) :=
  rfl

private lemma map_prodCongr_subgroup_prod (α₁ : MulAut G₁) (α₂ : MulAut G₂)
    (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) :
    (H₁.prod H₂).map ((α₁.prodCongr α₂ : MulAut (G₁ × G₂)) : G₁ × G₂ →* G₁ × G₂) =
      (H₁.map (α₁ : G₁ →* G₁)).prod (H₂.map (α₂ : G₂ →* G₂)) := by
  ext ⟨x₁, x₂⟩
  simp only [Subgroup.mem_map, Subgroup.mem_prod, Prod.exists, MonoidHom.coe_ofClass,
    MulEquiv.prodCongr_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨a₁, a₂, ⟨ha₁, ha₂⟩, rfl, rfl⟩
    exact ⟨⟨a₁, ha₁, rfl⟩, ⟨a₂, ha₂, rfl⟩⟩
  · rintro ⟨⟨a₁, ha₁, rfl⟩, ⟨a₂, ha₂, rfl⟩⟩
    exact ⟨a₁, a₂, ⟨ha₁, ha₂⟩, rfl, rfl⟩

/-- If `H₁` is a subgroup perfect code of `genCayley S₁ α₁` and `H₂` is a subgroup perfect code
of `genCayley S₂ α₂` (for involutions `α₁, α₂` and generalized Cayley subsets `S₁, S₂`), then
`H₁.prod H₂` is a subgroup perfect code of
`genCayley ((S₁ ×ˢ S₂) ∪ ({1} ×ˢ S₂) ∪ (S₁ ×ˢ {1})) (α₁.prodCongr α₂)`. -/
theorem isPerfectCode_subgroup_prod_union_axes {α₁ : MulAut G₁} {α₂ : MulAut G₂}
    (hα₁ : α₁ ^ 2 = 1) (hα₂ : α₂ ^ 2 = 1) {S₁ : Set G₁} {S₂ : Set G₂}
    (hs₁ : MulAut.IsGenCayleySubset α₁ S₁) (hs₂ : MulAut.IsGenCayleySubset α₂ S₂)
    {H₁ : Subgroup G₁} {H₂ : Subgroup G₂}
    (hH₁ : (genCayley S₁ α₁).IsPerfectCode (H₁ : Set G₁))
    (hH₂ : (genCayley S₂ α₂).IsPerfectCode (H₂ : Set G₂)) :
    (genCayley ((S₁ ×ˢ S₂) ∪ ({1} ×ˢ S₂) ∪ (S₁ ×ˢ {1})) (α₁.prodCongr α₂)).IsPerfectCode
      ((H₁.prod H₂ : Subgroup (G₁ × G₂)) : Set (G₁ × G₂)) := by
  obtain ⟨hmap₁, hcomp₁⟩ := (isPerfectCode_subgroup_iff hα₁ hs₁ H₁).mp hH₁
  obtain ⟨hmap₂, hcomp₂⟩ := (isPerfectCode_subgroup_iff hα₂ hs₂ H₂).mp hH₂
  refine (isPerfectCode_subgroup_iff (prodCongr_sq_eq_one hα₁ hα₂)
    (hs₁.prod_union_axes hs₂) (H₁.prod H₂)).mpr ⟨?_, ?_⟩
  · rw [map_prodCongr_subgroup_prod, hmap₁, hmap₂]
  · rw [coe_subgroup_prod, insert_one_prod_union_axes]
    exact isComplement_prod hcomp₁ hcomp₂

/-- Direct product closure of `IsSubgroupPerfectCode` for involutions `α₁ ^ 2 = 1` and
`α₂ ^ 2 = 1`. -/
theorem IsSubgroupPerfectCode.prod {α₁ : MulAut G₁} {α₂ : MulAut G₂}
    (hα₁ : α₁ ^ 2 = 1) (hα₂ : α₂ ^ 2 = 1) {H₁ : Subgroup G₁} {H₂ : Subgroup G₂}
    (hH₁ : IsSubgroupPerfectCode α₁ H₁) (hH₂ : IsSubgroupPerfectCode α₂ H₂) :
    IsSubgroupPerfectCode (α₁.prodCongr α₂) (H₁.prod H₂) := by
  obtain ⟨S₁, hs₁, hpc₁⟩ := isSubgroupPerfectCode_iff.mp hH₁
  obtain ⟨S₂, hs₂, hpc₂⟩ := isSubgroupPerfectCode_iff.mp hH₂
  exact isSubgroupPerfectCode_iff.mpr ⟨_, hs₁.prod_union_axes hs₂,
    isPerfectCode_subgroup_prod_union_axes hα₁ hα₂ hs₁ hs₂ hpc₁ hpc₂⟩

/-- Adjacency in `genCayley (S₁ ×ˢ S₂) (α₁.prodCongr α₂)` (for involutions `α₁, α₂` and
generalized Cayley subsets `S₁, S₂`) is conjunction of factor adjacencies in `genCayley S₁ α₁`
and `genCayley S₂ α₂`. -/
theorem genCayley_prod_adj_iff {α₁ : MulAut G₁} {α₂ : MulAut G₂}
    (hα₁ : α₁ ^ 2 = 1) (hα₂ : α₂ ^ 2 = 1) {S₁ : Set G₁} {S₂ : Set G₂}
    (hs₁ : MulAut.IsGenCayleySubset α₁ S₁) (hs₂ : MulAut.IsGenCayleySubset α₂ S₂)
    (u v : G₁ × G₂) :
    (genCayley (S₁ ×ˢ S₂) (α₁.prodCongr α₂)).Adj u v ↔
      (genCayley S₁ α₁).Adj u.1 v.1 ∧ (genCayley S₂ α₂).Adj u.2 v.2 := by
  rw [genCayley_adj_of_isGenCayleySubset (prodCongr_sq_eq_one hα₁ hα₂) (hs₁.prod hs₂),
    genCayley_adj_of_isGenCayleySubset hα₁ hs₁,
    genCayley_adj_of_isGenCayleySubset hα₂ hs₂,
    MulEquiv.prodCongr_apply, Prod.inv_mk, Prod.mk_mul_mk, Set.mem_prod]

/-- Repaired total-perfect-code product theorem for arbitrary subsets: if `X₁` is a total perfect
code of `genCayley S₁ α₁` and `X₂` is a total perfect code of `genCayley S₂ α₂` (for involutions
`α₁, α₂` and generalized Cayley subsets `S₁, S₂`), then `X₁ ×ˢ X₂` is a total perfect code of
`genCayley (S₁ ×ˢ S₂) (α₁.prodCongr α₂)`. -/
theorem isTotalPerfectCode_prod_of_isTotalPerfectCode {α₁ : MulAut G₁} {α₂ : MulAut G₂}
    (hα₁ : α₁ ^ 2 = 1) (hα₂ : α₂ ^ 2 = 1) {S₁ : Set G₁} {S₂ : Set G₂}
    (hs₁ : MulAut.IsGenCayleySubset α₁ S₁) (hs₂ : MulAut.IsGenCayleySubset α₂ S₂)
    {X₁ : Set G₁} {X₂ : Set G₂}
    (hX₁ : (genCayley S₁ α₁).IsTotalPerfectCode X₁)
    (hX₂ : (genCayley S₂ α₂).IsTotalPerfectCode X₂) :
    (genCayley (S₁ ×ˢ S₂) (α₁.prodCongr α₂)).IsTotalPerfectCode (X₁ ×ˢ X₂) := by
  rw [isTotalPerfectCode_iff]
  rintro ⟨u₁, u₂⟩
  obtain ⟨c₁, ⟨hc₁, hadj₁⟩, hc₁_uniq⟩ := hX₁.existsUnique_adj u₁
  obtain ⟨c₂, ⟨hc₂, hadj₂⟩, hc₂_uniq⟩ := hX₂.existsUnique_adj u₂
  refine ⟨(c₁, c₂), ⟨⟨hc₁, hc₂⟩,
    (genCayley_prod_adj_iff hα₁ hα₂ hs₁ hs₂ (u₁, u₂) (c₁, c₂)).mpr ⟨hadj₁, hadj₂⟩⟩, ?_⟩
  rintro ⟨d₁, d₂⟩ ⟨⟨hd₁, hd₂⟩, hadj⟩
  obtain ⟨hadj₁', hadj₂'⟩ :=
    (genCayley_prod_adj_iff hα₁ hα₂ hs₁ hs₂ (u₁, u₂) (d₁, d₂)).mp hadj
  exact Prod.ext (hc₁_uniq d₁ ⟨hd₁, hadj₁'⟩) (hc₂_uniq d₂ ⟨hd₂, hadj₂'⟩)

/-- Repaired subgroup total-perfect-code product theorem: if `H₁` is a total perfect code of
`genCayley S₁ α₁` and `H₂` is a total perfect code of `genCayley S₂ α₂`, then `H₁.prod H₂` is a
total perfect code of `genCayley (S₁ ×ˢ S₂) (α₁.prodCongr α₂)`. -/
theorem isTotalPerfectCode_subgroup_prod {α₁ : MulAut G₁} {α₂ : MulAut G₂}
    (hα₁ : α₁ ^ 2 = 1) (hα₂ : α₂ ^ 2 = 1) {S₁ : Set G₁} {S₂ : Set G₂}
    (hs₁ : MulAut.IsGenCayleySubset α₁ S₁) (hs₂ : MulAut.IsGenCayleySubset α₂ S₂)
    {H₁ : Subgroup G₁} {H₂ : Subgroup G₂}
    (hH₁ : (genCayley S₁ α₁).IsTotalPerfectCode (H₁ : Set G₁))
    (hH₂ : (genCayley S₂ α₂).IsTotalPerfectCode (H₂ : Set G₂)) :
    (genCayley (S₁ ×ˢ S₂) (α₁.prodCongr α₂)).IsTotalPerfectCode
      ((H₁.prod H₂ : Subgroup (G₁ × G₂)) : Set (G₁ × G₂)) := by
  rw [coe_subgroup_prod]
  exact isTotalPerfectCode_prod_of_isTotalPerfectCode hα₁ hα₂ hs₁ hs₂ hH₁ hH₂

/-- Direct product closure of `IsSubgroupTotalPerfectCode` for involutions `α₁ ^ 2 = 1` and
`α₂ ^ 2 = 1`. -/
theorem IsSubgroupTotalPerfectCode.prod {α₁ : MulAut G₁} {α₂ : MulAut G₂}
    (hα₁ : α₁ ^ 2 = 1) (hα₂ : α₂ ^ 2 = 1) {H₁ : Subgroup G₁} {H₂ : Subgroup G₂}
    (hH₁ : IsSubgroupTotalPerfectCode α₁ H₁) (hH₂ : IsSubgroupTotalPerfectCode α₂ H₂) :
    IsSubgroupTotalPerfectCode (α₁.prodCongr α₂) (H₁.prod H₂) := by
  obtain ⟨S₁, hs₁, hpc₁⟩ := isSubgroupTotalPerfectCode_iff.mp hH₁
  obtain ⟨S₂, hs₂, hpc₂⟩ := isSubgroupTotalPerfectCode_iff.mp hH₂
  exact isSubgroupTotalPerfectCode_iff.mpr ⟨S₁ ×ˢ S₂, hs₁.prod hs₂,
    isTotalPerfectCode_subgroup_prod hα₁ hα₂ hs₁ hs₂ hpc₁ hpc₂⟩

end ProductCodes

end Papers.arxiv_2401_11180
