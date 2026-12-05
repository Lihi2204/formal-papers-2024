module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vsevolod F. Lev, "Quotient sets in
   nonabelian groups", arXiv:2404.06887, https://arxiv.org/abs/2404.06887. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06887.Sufficiency

import Mathlib.Tactic.Linarith

/-!
# Coset Decomposition, Symmetric Two-Coset Collapse, and Proper-Subset Witnesses

This module formalizes the coset-symmetry remark in Section 1, Case 1 and Case 2 of the Section 4
necessity argument, the compiling disproofs of the unamended main theorem in `DihedralGroup 4` and
`DihedralGroup 0`, and proper-subset nonabelian witnesses for all three small quotient-set branches
in V. F. Lev's paper *Quotient sets in nonabelian groups* (`arXiv:2404.06887`):

1. **Conjugate-subgroup left/right coset symmetry**: For any subgroup $H \le G$ and $g \in G$, the
   left coset $g H$ equals the right coset $(g H g^{-1}) g$ of the conjugate subgroup
   $g H g^{-1}$, and $H g = g (g^{-1} H g)$, preserving finiteness and cardinality.
2. **Section 4 Case 2 symmetric two-coset collapse**: If $S \subseteq a H \cup b H$ is a symmetric
   subset ($S^{-1} = S$) containing $1$ with $|S| > \frac{9}{5} |H|$ for a finite subgroup
   $H \le G$, then $S$ is densely contained in an index-two overgroup $K \le G$ of size
   $|K| = 2 |H|$ with $|S| > \frac{3}{5} |K|$.
3. **Section 4 Case 1 coset decomposition and single-coset collapse**: Under $|A^{-1} A| <
   \frac{5}{3} |A|$ and a subset $S \subseteq x H$ with $1 \in S$, $|A| < |S|$,
   $S^{-1} S \subseteq A^{-1} A$, $|S| > \frac{3}{5} |H|$, and $2 r(g) \le |A|$ off $S$, one first
   obtains $S \subseteq H = S^{-1} S \subseteq A^{-1} A$ and $|A| < |H|$; partitioning $A$ into
   left $H$-coset slices and counting cross-coset multiplication fibers eliminates $\ge 3$ cosets
   and $2$ cosets, forcing $A \subseteq c H$ for some $c \in A$ with $|A| > \frac{3}{5} |H|$.
4. **Disproofs of the unamended classification and proper-subset nonabelian witnesses**: Compiling
   counterexamples to the unamended two-branch theorem in $D_8 = \mathrm{DihedralGroup}\, 4$ and
   $D_\infty = \mathrm{DihedralGroup}\, 0$, together with concrete nonabelian witnesses where $A$
   is a strict subset of its covering coset(s) in each of the three structural branches.

## Main declarations

* `Subgroup.leftCoset_eq_rightCoset_conj`, `Subgroup.rightCoset_eq_leftCoset_conj_inv`,
  `Subgroup.finite_map_conj`, `Subgroup.ncard_map_conj`: left/right coset duality via conjugate
  subgroups and preservation of finiteness and `.ncard`.
* `Set.exists_subgroup_subset_of_subset_two_leftCosets_of_inv_eq_self`: symmetric two-coset
  collapse into a subgroup of cardinality $2 |H|$.
* `Set.subset_and_inv_mul_self_eq_and_subset_of_subset_leftCoset`,
  `Set.exists_subset_leftCoset_of_ncard_lt_of_subset_leftCoset`: Section 4 Case 1 subgroup-quotient
  identities and single-coset collapse via coset-slice fiber counting.
* `DihedralGroup.not_exists_leftCoset_or_normalizer_two_cosets_of_lt_five_thirds_four`,
  `DihedralGroup.not_exists_leftCoset_or_normalizer_two_cosets_of_lt_five_thirds_zero`:
  disproofs of the unamended two-branch classification in `DihedralGroup 4` and `DihedralGroup 0`.
* `Set.exists_nonabelian_proper_subset_leftCoset_lt_five_thirds`,
  `Set.exists_nonabelian_proper_subset_normalizer_two_leftCosets_lt_five_thirds`,
  `Set.exists_nonabelian_proper_subset_selfInv_doubleCoset_lt_five_thirds`: concrete proper-subset
  nonabelian witnesses for all three small quotient-set branches.

## Source correspondence

* `main.tex`, left/right coset symmetry remark (lines 144–146):
  `Subgroup.leftCoset_eq_rightCoset_conj`, `Subgroup.rightCoset_eq_leftCoset_conj_inv`,
  `Subgroup.finite_map_conj`, `Subgroup.ncard_map_conj`.
* `main.tex`, `\label{s:proof}` Case 2 (lines 538–548):
  `Set.exists_subgroup_subset_of_subset_two_leftCosets_of_inv_eq_self`.
* `main.tex`, `\label{s:proof}` Case 1, `\label{e:HQ1}`, and
  `\label{e:halfH}` (lines 494–537):
  `Set.subset_and_inv_mul_self_eq_and_subset_of_subset_leftCoset`,
  `Set.exists_subset_leftCoset_of_ncard_lt_of_subset_leftCoset`.
* `main.tex`, `\label{t:main}` (lines 121–134):
  `DihedralGroup.not_exists_leftCoset_or_normalizer_two_cosets_of_lt_five_thirds_four`,
  `DihedralGroup.not_exists_leftCoset_or_normalizer_two_cosets_of_lt_five_thirds_zero`,
  `Set.exists_nonabelian_proper_subset_leftCoset_lt_five_thirds`,
  `Set.exists_nonabelian_proper_subset_normalizer_two_leftCosets_lt_five_thirds`,
  `Set.exists_nonabelian_proper_subset_selfInv_doubleCoset_lt_five_thirds`.
-/

public section

open MulOpposite
open scoped Finset Pointwise

namespace Papers.arxiv_2404_06887

/-! ### 1. Conjugate-subgroup left/right coset symmetry -/

namespace Subgroup

open _root_.Subgroup

section ConjCosetSymmetry

variable {G : Type*} [Group G]

/-- Every left coset `g • H` equals the right coset `MulOpposite.op g • (g H g⁻¹)` of the conjugate
subgroup `H.map (MulAut.conj g).toMonoidHom`. -/
theorem leftCoset_eq_rightCoset_conj (H : Subgroup G) (g : G) :
    g • (H : Set G) = op g • ((H.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) := by
  ext x
  rw [mem_leftCoset_iff, mem_rightCoset_iff, SetLike.mem_coe, SetLike.mem_coe, mem_map]
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · intro hx
    refine ⟨g⁻¹ * x, hx, ?_⟩
    group
  · rintro ⟨h, hh, hEq⟩
    have hx : g⁻¹ * x = h := by
      calc
        g⁻¹ * x = g⁻¹ * (x * g⁻¹) * g := by group
        _ = g⁻¹ * (g * h * g⁻¹) * g := by rw [← hEq]
        _ = h := by group
    exact hx ▸ hh

/-- Every right coset `MulOpposite.op g • H` equals the left coset `g • (g⁻¹ H g)` of the conjugate
subgroup `H.map (MulAut.conj g⁻¹).toMonoidHom`. -/
theorem rightCoset_eq_leftCoset_conj_inv (H : Subgroup G) (g : G) :
    op g • (H : Set G) = g • ((H.map (MulAut.conj g⁻¹).toMonoidHom : Subgroup G) : Set G) := by
  ext x
  rw [mem_rightCoset_iff, mem_leftCoset_iff, SetLike.mem_coe, SetLike.mem_coe, mem_map]
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  constructor
  · intro hx
    refine ⟨x * g⁻¹, hx, ?_⟩
    group
  · rintro ⟨h, hh, hEq⟩
    have hx : x * g⁻¹ = h := by
      calc
        x * g⁻¹ = g * (g⁻¹ * x) * g⁻¹ := by group
        _ = g * (g⁻¹ * h * g) * g⁻¹ := by rw [← hEq]
        _ = h := by group
    exact hx ▸ hh

/-- Conjugating a subgroup with finite carrier preserves finiteness of the carrier set. -/
theorem finite_map_conj {H : Subgroup G} (hH : (H : Set G).Finite) (g : G) :
    ((H.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G).Finite := by
  rw [coe_map]
  exact hH.image _

/-- Conjugating a subgroup preserves `.ncard` of the carrier set. -/
theorem ncard_map_conj (H : Subgroup G) (g : G) :
    ((H.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G).ncard = (H : Set G).ncard := by
  rw [coe_map]
  exact Set.ncard_image_of_injective _ (MulAut.conj g).injective

end ConjCosetSymmetry

end Subgroup

/-! ### 2. Section 4 Case 2: symmetric two-coset subgroup collapse -/

namespace Set

open _root_.Set

section CaseTwoCollapse

variable {G : Type*} [Group G]

private lemma finite_leftCoset_of_finite {H : Subgroup G} (hH : (H : Set G).Finite) (g : G) :
    (g • (H : Set G)).Finite := by
  rw [← image_smul]
  exact hH.image _

private lemma ncard_leftCoset_eq (H : Subgroup G) (g : G) :
    (g • (H : Set G)).ncard = (H : Set G).ncard := by
  rw [← image_smul]
  exact ncard_image_of_injective _ (MulAction.injective g)

private lemma inv_leftCoset_eq_rightCoset_inv (H : Subgroup G) (g : G) :
    (g • (H : Set G))⁻¹ = op g⁻¹ • (H : Set G) := by
  ext x
  rw [mem_inv, mem_leftCoset_iff, mem_rightCoset_iff, inv_inv, SetLike.mem_coe, SetLike.mem_coe]
  have hrew : g⁻¹ * x⁻¹ = (x * g)⁻¹ := by group
  rw [hrew, H.inv_mem_iff]

/-- If `H ≤ G` is a finite subgroup and `S ⊆ a • H ∪ b • H` satisfies `1 ∈ S`, `S⁻¹ = S`, and
`(9 / 5) * H.ncard < S.ncard`, then there exists a finite subgroup `K ≤ G` of cardinality
`2 * H.ncard` such that `S ⊆ K` and `(3 / 5) * K.ncard < S.ncard`. -/
theorem exists_subgroup_subset_of_subset_two_leftCosets_of_inv_eq_self
    {S : Set G} {H : Subgroup G} {a b : G}
    (hH : (H : Set G).Finite) (h1 : (1 : G) ∈ S) (hinv : S⁻¹ = S)
    (hsub : S ⊆ a • (H : Set G) ∪ b • (H : Set G))
    (hgt : (9 / 5 : ℝ) * (H : Set G).ncard < S.ncard) :
    ∃ K : Subgroup G, (K : Set G).Finite ∧ S ⊆ (K : Set G) ∧
      (3 / 5 : ℝ) * (K : Set G).ncard < S.ncard ∧
      (K : Set G).ncard = 2 * (H : Set G).ncard := by
  have hH_pos : 0 < (H : Set G).ncard := (ncard_pos hH).mpr ⟨1, H.one_mem⟩
  have h95_nat : 9 * (H : Set G).ncard < 5 * S.ncard := by
    have hreal : ((9 * (H : Set G).ncard : ℕ) : ℝ) < ((5 * S.ncard : ℕ) : ℝ) := by
      push_cast; linarith
    exact Nat.cast_lt.mp hreal
  have hex_g : ∃ g : G, S ⊆ (H : Set G) ∪ g • (H : Set G) := by
    rcases hsub h1 with h1a | h1b
    · have ha_eq : a • (H : Set G) = (H : Set G) := by
        have haH : a⁻¹ * 1 ∈ H := (mem_leftCoset_iff a).mp h1a
        simpa using (leftCoset_eq_iff H).mpr haH
      exact ⟨b, by rwa [ha_eq] at hsub⟩
    · have hb_eq : b • (H : Set G) = (H : Set G) := by
        have hbH : b⁻¹ * 1 ∈ H := (mem_leftCoset_iff b).mp h1b
        simpa using (leftCoset_eq_iff H).mpr hbH
      exact ⟨a, by rw [hb_eq, union_comm] at hsub; exact hsub⟩
  obtain ⟨g, hSg⟩ := hex_g
  have hg_notMem : g ∉ H := by
    intro hgH
    have hg_eq : g • (H : Set G) = (H : Set G) := by
      have hg1 : g⁻¹ * 1 ∈ H := by simpa using H.inv_mem hgH
      simpa using (leftCoset_eq_iff H).mpr hg1
    have hSH : S ⊆ (H : Set G) := by
      refine hSg.trans ?_
      rw [hg_eq, union_self]
    have hle : S.ncard ≤ (H : Set G).ncard := ncard_le_ncard hSH hH
    omega
  let B₁ : Set G := S \ (H : Set G)
  have hB₁_left : B₁ ⊆ g • (H : Set G) := by
    rintro x ⟨hxS, hxH⟩
    exact (hSg hxS).resolve_left hxH
  have hB₁_inv : B₁⁻¹ = B₁ := by
    ext x
    rw [mem_inv, mem_sdiff, mem_sdiff, SetLike.mem_coe, SetLike.mem_coe, H.inv_mem_iff]
    refine and_congr_left' ?_
    rw [← mem_inv, hinv]
  have hB₁_right : B₁ ⊆ op g⁻¹ • (H : Set G) := by
    rw [← hB₁_inv, ← inv_leftCoset_eq_rightCoset_inv]
    exact inv_subset_inv.mpr hB₁_left
  have hB₁_inter : B₁ ⊆ (g • (H : Set G)) ∩ (op g⁻¹ • (H : Set G)) :=
    subset_inter hB₁_left hB₁_right
  have hfin_left : (g • (H : Set G)).Finite := finite_leftCoset_of_finite hH g
  have hS_fin : S.Finite := (hH.union hfin_left).subset hSg
  have hS_le_add : S.ncard ≤ B₁.ncard + (H : Set G).ncard := by
    have hcov : S ⊆ B₁ ∪ (H : Set G) := fun x hx ↦ by
      by_cases hxH : x ∈ (H : Set G)
      · exact Or.inr hxH
      · exact Or.inl ⟨hx, hxH⟩
    exact (ncard_le_ncard hcov ((hS_fin.subset sdiff_subset).union hH)).trans
      (ncard_union_le B₁ (H : Set G))
  have hinter_le : B₁.ncard ≤ ((g • (H : Set G)) ∩ (op g⁻¹ • (H : Set G))).ncard :=
    ncard_le_ncard hB₁_inter (hfin_left.subset inter_subset_left)
  have hcoset_eq : g • (H : Set G) = op g⁻¹ • (H : Set G) := by
    rcases Subgroup.leftCoset_eq_rightCoset_or_two_mul_ncard_inter_le hH g g⁻¹ with hEq | hle
    · exact hEq
    · omega
  obtain ⟨hgN, -, hleft_inv⟩ := Subgroup.leftCoset_eq_rightCoset_iff.mp hcoset_eq
  have hgsq : g ^ 2 ∈ H := by
    have hmem : g⁻¹ ∈ g • (H : Set G) :=
      hleft_inv.symm ▸ mem_own_leftCoset H.toSubmonoid g⁻¹
    have hinv2 : g⁻¹ * g⁻¹ ∈ H := (mem_leftCoset_iff g).mp hmem
    have hrew : (g⁻¹ * g⁻¹)⁻¹ = g ^ 2 := by group
    exact hrew ▸ H.inv_mem hinv2
  refine ⟨Subgroup.unionLeftCosetSubgroup H hgN hgsq,
    Subgroup.finite_unionLeftCosetSubgroup hH, ?_, ?_,
    Subgroup.ncard_unionLeftCosetSubgroup hH hg_notMem⟩
  · rwa [Subgroup.coe_unionLeftCosetSubgroup]
  · rw [Subgroup.ncard_unionLeftCosetSubgroup hH hg_notMem]
    have hH_pos_real : (0 : ℝ) < ((H : Set G).ncard : ℝ) := Nat.cast_pos.mpr hH_pos
    push_cast
    linarith

end CaseTwoCollapse

/-! ### 3. Section 4 Case 1: coset decomposition and single-coset collapse -/

section CaseOneCollapse

variable {G : Type*} [Group G]

/-- If `H ≤ G` is a finite subgroup and `S ⊆ x • H` satisfies `1 ∈ S`, `A.ncard < S.ncard`,
`S⁻¹ * S ⊆ A⁻¹ * A`, and `(3 / 5) * H.ncard < S.ncard`, then `S ⊆ H`, `S⁻¹ * S = H`,
`H ⊆ A⁻¹ * A`, and `A.ncard < H.ncard`. -/
theorem subset_and_inv_mul_self_eq_and_subset_of_subset_leftCoset
    {A S : Set G} {H : Subgroup G} {x : G}
    (hH : (H : Set G).Finite) (h1 : (1 : G) ∈ S) (hS_gt_A : A.ncard < S.ncard)
    (hSS_sub : S⁻¹ * S ⊆ A⁻¹ * A) (hS_coset : S ⊆ x • (H : Set G))
    (hS_dense : (3 / 5 : ℝ) * (H : Set G).ncard < S.ncard) :
    S ⊆ (H : Set G) ∧ S⁻¹ * S = (H : Set G) ∧ (H : Set G) ⊆ A⁻¹ * A ∧
      A.ncard < (H : Set G).ncard := by
  have hx_eq : x • (H : Set G) = (H : Set G) := by
    have hxH : x⁻¹ * 1 ∈ H := (mem_leftCoset_iff x).mp (hS_coset h1)
    simpa using (leftCoset_eq_iff H).mpr hxH
  have hS_H : S ⊆ (H : Set G) := hx_eq ▸ hS_coset
  have hSS_eq : S⁻¹ * S = (H : Set G) :=
    (inv_mul_self_eq_and_ncard_lt_five_thirds_of_subset_leftCoset hH hS_coset hS_dense).1
  have hH_sub_Q : (H : Set G) ⊆ A⁻¹ * A := hSS_eq ▸ hSS_sub
  have hA_lt_H : A.ncard < (H : Set G).ncard :=
    hS_gt_A.trans_le (ncard_le_ncard hS_H hH)
  exact ⟨hS_H, hSS_eq, hH_sub_Q, hA_lt_H⟩

private lemma not_two_cosets_of_subset_leftCoset
    {A S : Set G} {H : Subgroup G} {c₁ c₂ : G}
    (hA : A.Finite) (hQ_nat : 3 * (A⁻¹ * A).ncard < 5 * A.ncard)
    (hH : (H : Set G).Finite) (hS_H : S ⊆ (H : Set G)) (hH_sub_Q : (H : Set G) ⊆ A⁻¹ * A)
    (hS_gt_A : A.ncard < S.ncard)
    (hS_low : ∀ g ∈ (A⁻¹ * A) \ S, 2 * A⁻¹.convolution A g ≤ A.ncard)
    (hc₁ : c₁ ∈ A)
    (hdisj_cosets : Disjoint (A ∩ (c₁ • (H : Set G))) (A ∩ (c₂ • (H : Set G))))
    (hcov : A = (A ∩ (c₁ • (H : Set G))) ∪ (A ∩ (c₂ • (H : Set G))))
    (hle : (A ∩ (c₁ • (H : Set G))).ncard ≤ (A ∩ (c₂ • (H : Set G))).ncard) :
    False := by
  classical
  let A₁ : Set G := A ∩ (c₁ • (H : Set G))
  let A₂ : Set G := A ∩ (c₂ • (H : Set G))
  have hA₁_fin : A₁.Finite := hA.subset inter_subset_left
  have hA₂_fin : A₂.Finite := hA.subset inter_subset_left
  have hQ_fin : (A⁻¹ * A).Finite := hA.inv.mul hA
  have hsum_A : A₁.ncard + A₂.ncard = A.ncard := by
    rw [← ncard_union_eq hdisj_cosets hA₁_fin hA₂_fin, ← hcov]
  have hc₁_mem : c₁ ∈ A₁ := ⟨hc₁, mem_own_leftCoset H.toSubmonoid c₁⟩
  have hA₁_pos : 0 < A₁.ncard := (ncard_pos hA₁_fin).mpr ⟨c₁, hc₁_mem⟩
  have hshift_sub : c₁⁻¹ • A₂ ⊆ (A⁻¹ * A) \ (H : Set G) := by
    rintro _ ⟨b, hbA₂, rfl⟩
    refine ⟨mul_mem_mul (inv_mem_inv.mpr hc₁) hbA₂.1, fun hmemH ↦ ?_⟩
    have hb_coset : b ∈ c₁ • (H : Set G) := (mem_leftCoset_iff c₁).mpr hmemH
    exact hdisj_cosets.le_bot ⟨⟨hbA₂.1, hb_coset⟩, hbA₂⟩
  have hH_add_A₂_le_Q : (H : Set G).ncard + A₂.ncard ≤ (A⁻¹ * A).ncard := by
    have hdisj_HQ : Disjoint (H : Set G) (c₁⁻¹ • A₂) :=
      disjoint_left.mpr fun _ hxH hx2 ↦ (hshift_sub hx2).2 hxH
    have hfin_shift : (c₁⁻¹ • A₂).Finite := by rw [← image_smul]; exact hA₂_fin.image _
    have hcard_shift : (c₁⁻¹ • A₂).ncard = A₂.ncard := by
      rw [← image_smul]; exact ncard_image_of_injective A₂ (MulAction.injective c₁⁻¹)
    rw [← hcard_shift, ← ncard_union_eq hdisj_HQ hH hfin_shift]
    exact ncard_le_ncard (union_subset hH_sub_Q (hshift_sub.trans sdiff_subset)) hQ_fin
  have hA_lt_H : A.ncard < (H : Set G).ncard := hS_gt_A.trans_le (ncard_le_ncard hS_H hH)
  -- Establish the two-slice bounds `3 * A₂.ncard < 2 * A.ncard` and `A₂.ncard < 2 * A₁.ncard`.
  have hhalfH : 3 * A₂.ncard < 2 * A.ncard ∧ A₂.ncard < 2 * A₁.ncard := by omega
  let B₁ : Finset G := hA₁_fin.toFinset
  let B₂ : Finset G := hA₂_fin.toFinset
  have hB₁_card : #B₁ = A₁.ncard := by rw [← ncard_coe_finset, Finite.coe_toFinset]
  have hB₂_card : #B₂ = A₂.ncard := by rw [← ncard_coe_finset, Finite.coe_toFinset]
  have hdisj_B : Disjoint B₁ B₂ := by
    rw [← Finset.disjoint_coe, Finite.coe_toFinset, Finite.coe_toFinset]
    exact hdisj_cosets
  let T : Finset (G × G) := (B₁ ×ˢ B₂) ∪ (B₂ ×ˢ B₁)
  have hdisj_prod : Disjoint (B₁ ×ˢ B₂) (B₂ ×ˢ B₁) := by
    rw [Finset.disjoint_left]
    rintro ⟨u, _⟩ huv₁ huv₂
    exact Finset.disjoint_left.mp hdisj_B (Finset.mem_product.mp huv₁).1
      (Finset.mem_product.mp huv₂).1
  have hT_card : #T = 2 * A₁.ncard * A₂.ncard := by
    rw [Finset.card_union_of_disjoint hdisj_prod, Finset.card_product, Finset.card_product,
      hB₁_card, hB₂_card]
    ring
  let φ : G × G → G := fun uv ↦ uv.1⁻¹ * uv.2
  let I : Finset G := T.image φ
  have hI_sub : (I : Set G) ⊆ (A⁻¹ * A) \ S := by
    rintro z hz
    obtain ⟨⟨u, v⟩, huvT, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    have hnotH_of_slices : ∀ {x y : G} {d : G},
        x ∈ A ∩ (d • (H : Set G)) → y ∈ A → y ∉ A ∩ (d • (H : Set G)) → x⁻¹ * y ∉ H := by
      intro x y d hx hyA hy_not hxyH
      have hx_d : d⁻¹ * x ∈ H := (mem_leftCoset_iff d).mp hx.2
      have hy_d : d⁻¹ * y ∈ H := by
        have hrew : d⁻¹ * y = (d⁻¹ * x) * (x⁻¹ * y) := by group
        exact hrew ▸ H.mul_mem hx_d hxyH
      exact hy_not ⟨hyA, (mem_leftCoset_iff d).mpr hy_d⟩
    rcases Finset.mem_union.mp huvT with huv | huv
    · obtain ⟨hu₁, hv₂⟩ := Finset.mem_product.mp huv
      have huA₁ : u ∈ A₁ := (Finite.mem_toFinset hA₁_fin).mp hu₁
      have hvA₂ : v ∈ A₂ := (Finite.mem_toFinset hA₂_fin).mp hv₂
      have hv_notA₁ : v ∉ A₁ := fun hv ↦ hdisj_cosets.le_bot ⟨hv, hvA₂⟩
      refine ⟨mul_mem_mul (inv_mem_inv.mpr huA₁.1) hvA₂.1, fun hzS ↦ ?_⟩
      exact hnotH_of_slices huA₁ hvA₂.1 hv_notA₁ (hS_H hzS)
    · obtain ⟨hu₂, hv₁⟩ := Finset.mem_product.mp huv
      have huA₂ : u ∈ A₂ := (Finite.mem_toFinset hA₂_fin).mp hu₂
      have hvA₁ : v ∈ A₁ := (Finite.mem_toFinset hA₁_fin).mp hv₁
      have hv_notA₂ : v ∉ A₂ := fun hv ↦ hdisj_cosets.le_bot ⟨hvA₁, hv⟩
      refine ⟨mul_mem_mul (inv_mem_inv.mpr huA₂.1) hvA₁.1, fun hzS ↦ ?_⟩
      exact hnotH_of_slices huA₂ hvA₁.1 hv_notA₂ (hS_H hzS)
  have hI_add_S_le_Q : #I + S.ncard ≤ (A⁻¹ * A).ncard := by
    have hdisj_IS : Disjoint (I : Set G) S :=
      disjoint_left.mpr fun _ hxI hxS ↦ (hI_sub hxI).2 hxS
    have hS_fin : S.Finite := hH.subset hS_H
    rw [← ncard_coe_finset I, ← ncard_union_eq hdisj_IS I.finite_toSet hS_fin]
    exact ncard_le_ncard (union_subset (hI_sub.trans sdiff_subset) (hS_H.trans hH_sub_Q)) hQ_fin
  have hfiber_two : ∀ z ∈ I, 2 * #(T.filter fun uv ↦ φ uv = z) ≤ A.ncard := by
    intro z hzI
    have hz_mem : z ∈ (A⁻¹ * A) \ S := hI_sub (Finset.mem_coe.mpr hzI)
    have hfib_le : #(T.filter fun uv ↦ φ uv = z) ≤ A⁻¹.convolution A z := by
      rw [inv_convolution_self_apply, ← ncard_coe_finset]
      refine ncard_le_ncard ?_ ((hA.prod hA).subset fun _ h ↦ h.1)
      rintro ⟨u, v⟩ huv
      obtain ⟨huvT, huvz⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp huv)
      rcases Finset.mem_union.mp huvT with h12 | h21
      · obtain ⟨hu, hv⟩ := Finset.mem_product.mp h12
        exact ⟨⟨((Finite.mem_toFinset hA₁_fin).mp hu).1,
          ((Finite.mem_toFinset hA₂_fin).mp hv).1⟩, huvz⟩
      · obtain ⟨hu, hv⟩ := Finset.mem_product.mp h21
        exact ⟨⟨((Finite.mem_toFinset hA₂_fin).mp hu).1,
          ((Finite.mem_toFinset hA₁_fin).mp hv).1⟩, huvz⟩
    exact (Nat.mul_le_mul_left 2 hfib_le).trans (hS_low z hz_mem)
  have hfour_le : 4 * A₁.ncard * A₂.ncard ≤ #I * A.ncard := by
    have hmaps : ∀ uv ∈ T, φ uv ∈ I := fun _ huv ↦ Finset.mem_image_of_mem φ huv
    have hsum_T := Finset.card_eq_sum_card_fiberwise hmaps
    calc
      4 * A₁.ncard * A₂.ncard = 2 * #T := by rw [hT_card]; ring
      _ = ∑ z ∈ I, 2 * #(T.filter fun uv ↦ φ uv = z) := by rw [hsum_T, Finset.mul_sum]
      _ ≤ ∑ _z ∈ I, A.ncard := Finset.sum_le_sum hfiber_two
      _ = #I * A.ncard := by rw [Finset.sum_const, smul_eq_mul]
  have h3I_lt : 3 * #I < 2 * A.ncard := by omega
  have hA_pos : 0 < A.ncard := by omega
  have hsix_lt : 6 * A₁.ncard * A₂.ncard < (A₁.ncard + A₂.ncard) ^ 2 := by
    have h12_lt : 2 * (6 * A₁.ncard * A₂.ncard) < 2 * (A₁.ncard + A₂.ncard) ^ 2 :=
      calc
        2 * (6 * A₁.ncard * A₂.ncard) = 3 * (4 * A₁.ncard * A₂.ncard) := by ring
        _ ≤ 3 * (#I * A.ncard) := Nat.mul_le_mul_left 3 hfour_le
        _ = (3 * #I) * A.ncard := by ring
        _ < (2 * A.ncard) * A.ncard := Nat.mul_lt_mul_of_pos_right h3I_lt hA_pos
        _ = 2 * A.ncard ^ 2 := by ring
        _ = 2 * (A₁.ncard + A₂.ncard) ^ 2 := by rw [hsum_A]
    exact Nat.lt_of_mul_lt_mul_left h12_lt
  have hZ :
      6 * (A₁.ncard : ℤ) * (A₂.ncard : ℤ) < ((A₁.ncard : ℤ) + (A₂.ncard : ℤ)) ^ 2 := by
    exact_mod_cast hsix_lt
  have hx1 : (1 : ℤ) ≤ A₁.ncard := Int.ofNat_le.mpr hA₁_pos
  have hxy : (A₁.ncard : ℤ) ≤ A₂.ncard := Int.ofNat_le.mpr hle
  have hy2x : (A₂.ncard : ℤ) < 2 * A₁.ncard := by exact_mod_cast hhalfH.2
  have hid :
      6 * (A₁.ncard : ℤ) * (A₂.ncard : ℤ) - ((A₁.ncard : ℤ) + (A₂.ncard : ℤ)) ^ 2 =
        (A₂.ncard : ℤ) * (2 * (A₁.ncard : ℤ) - A₂.ncard) +
          (A₁.ncard : ℤ) * (2 * (A₂.ncard : ℤ) - A₁.ncard) := by
    ring
  have hpos1 : 0 < (A₂.ncard : ℤ) * (2 * (A₁.ncard : ℤ) - A₂.ncard) :=
    mul_pos (by omega) (by omega)
  have hpos2 : 0 < (A₁.ncard : ℤ) * (2 * (A₂.ncard : ℤ) - A₁.ncard) :=
    mul_pos (by omega) (by omega)
  linarith

/-- Single-coset collapse from bounded off-subgroup representation counts: if `A` is a finite
subset of a group `G` with `(A⁻¹ * A).ncard < (5 / 3) * A.ncard`, `H ≤ G` is a finite subgroup,
and `S ⊆ x • H` satisfies `1 ∈ S`, `A.ncard < S.ncard`, `S⁻¹ * S ⊆ A⁻¹ * A`,
`∀ g ∈ (A⁻¹ * A) \ S, 2 * A⁻¹.convolution A g ≤ A.ncard`, and `(3 / 5) * H.ncard < S.ncard`, then
there exists `c ∈ A` such that `A ⊆ c • H` and `(3 / 5) * H.ncard < A.ncard`. -/
theorem exists_subset_leftCoset_of_ncard_lt_of_subset_leftCoset
    {A S : Set G} {H : Subgroup G} {x : G}
    (hA : A.Finite) (hQ : ((A⁻¹ * A).ncard : ℝ) < (5 / 3 : ℝ) * A.ncard)
    (hH : (H : Set G).Finite) (h1 : (1 : G) ∈ S) (hS_gt_A : A.ncard < S.ncard)
    (hSS_sub : S⁻¹ * S ⊆ A⁻¹ * A)
    (hS_low : ∀ g ∈ (A⁻¹ * A) \ S, 2 * A⁻¹.convolution A g ≤ A.ncard)
    (hS_coset : S ⊆ x • (H : Set G))
    (hS_dense : (3 / 5 : ℝ) * (H : Set G).ncard < S.ncard) :
    ∃ c ∈ A, A ⊆ c • (H : Set G) ∧ (3 / 5 : ℝ) * (H : Set G).ncard < A.ncard := by
  classical
  obtain ⟨hS_H, -, hH_sub_Q, hA_lt_H⟩ :=
    subset_and_inv_mul_self_eq_and_subset_of_subset_leftCoset
      hH h1 hS_gt_A hSS_sub hS_coset hS_dense
  have hQ_nat : 3 * (A⁻¹ * A).ncard < 5 * A.ncard := by
    have hreal : ((3 * (A⁻¹ * A).ncard : ℕ) : ℝ) < ((5 * A.ncard : ℕ) : ℝ) := by
      push_cast; linarith
    exact Nat.cast_lt.mp hreal
  have hA_pos : 0 < A.ncard := by omega
  have hQ_fin : (A⁻¹ * A).Finite := hA.inv.mul hA
  let A₀ : Finset G := hA.toFinset
  have hA₀_card : #A₀ = A.ncard := by rw [← ncard_coe_finset, Finite.coe_toFinset]
  let slice : G → Finset G := fun a ↦ A₀.filter fun z ↦ z ∈ a • (H : Set G)
  have hcoe_slice : ∀ a : G, (slice a : Set G) = A ∩ (a • (H : Set G)) := by
    intro a
    ext z
    simp only [slice, A₀, Finset.coe_filter, Finite.mem_toFinset, mem_ofPred_eq, mem_inter_iff]
  let 𝒞 : Finset (Finset G) := A₀.image slice
  have hA₀_ne : A₀.Nonempty := Finset.card_pos.mp (hA₀_card.symm ▸ hA_pos)
  have h𝒞_ne : 𝒞.Nonempty := hA₀_ne.image slice
  have h𝒞_disj : (𝒞 : Set (Finset G)).PairwiseDisjoint id := by
    intro U hU V hV hUV
    obtain ⟨a₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hU)
    obtain ⟨a₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hV)
    by_contra hndisj
    obtain ⟨z, hz₁, hz₂⟩ := Finset.not_disjoint_iff.mp hndisj
    have hcoset₁ : a₁ • (H : Set G) = z • (H : Set G) :=
      (leftCoset_eq_iff H).mpr ((mem_leftCoset_iff a₁).mp (Finset.mem_filter.mp hz₁).2)
    have hcoset₂ : a₂ • (H : Set G) = z • (H : Set G) :=
      (leftCoset_eq_iff H).mpr ((mem_leftCoset_iff a₂).mp (Finset.mem_filter.mp hz₂).2)
    apply hUV
    ext w
    simp only [slice, Finset.mem_filter, hcoset₁, hcoset₂]
  have h𝒞_biUnion : 𝒞.biUnion id = A₀ := by
    ext z
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨U, hU, hzU⟩
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hU
      exact (Finset.mem_filter.mp hzU).1
    · intro hzA₀
      refine ⟨slice z, Finset.mem_image_of_mem slice hzA₀, ?_⟩
      exact Finset.mem_filter.mpr ⟨hzA₀, mem_own_leftCoset H.toSubmonoid z⟩
  obtain ⟨B₁, hB₁_mem, hB₁_min⟩ := Finset.exists_min_image 𝒞 Finset.card h𝒞_ne
  obtain ⟨c₁, hc₁_A₀, hB₁_eq⟩ := Finset.mem_image.mp hB₁_mem
  have hc₁_A : c₁ ∈ A := (Finite.mem_toFinset hA).mp hc₁_A₀
  have hmul_min : #𝒞 * #B₁ ≤ A.ncard := by
    rw [← hA₀_card, ← h𝒞_biUnion, Finset.card_biUnion h𝒞_disj]
    calc
      #𝒞 * #B₁ = ∑ _U ∈ 𝒞, #B₁ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ U ∈ 𝒞, #U := Finset.sum_le_sum hB₁_min
  let A₁ : Set G := A ∩ (c₁ • (H : Set G))
  have hA₁_fin : A₁.Finite := hA.subset inter_subset_left
  have hB₁_card : #B₁ = A₁.ncard := by
    rw [← ncard_coe_finset, ← hB₁_eq, hcoe_slice]
  have hH_add_sdiff_le_Q : (H : Set G).ncard + (A.ncard - A₁.ncard) ≤ (A⁻¹ * A).ncard := by
    have hshift_sub : c₁⁻¹ • (A \ A₁) ⊆ (A⁻¹ * A) \ (H : Set G) := by
      rintro _ ⟨b, ⟨hbA, hbnot⟩, rfl⟩
      refine ⟨mul_mem_mul (inv_mem_inv.mpr hc₁_A) hbA, fun hmemH ↦ ?_⟩
      exact hbnot ⟨hbA, (mem_leftCoset_iff c₁).mpr hmemH⟩
    have hdisj_HQ : Disjoint (H : Set G) (c₁⁻¹ • (A \ A₁)) :=
      disjoint_left.mpr fun _ hxH hx2 ↦ (hshift_sub hx2).2 hxH
    have hfin_sdiff : (A \ A₁).Finite := hA.subset sdiff_subset
    have hfin_shift : (c₁⁻¹ • (A \ A₁)).Finite := by rw [← image_smul]; exact hfin_sdiff.image _
    have hcard_shift : (c₁⁻¹ • (A \ A₁)).ncard = A.ncard - A₁.ncard := by
      have hsdiff : (A \ A₁).ncard + A₁.ncard = A.ncard :=
        ncard_sdiff_add_ncard_of_subset (inter_subset_left : A₁ ⊆ A) hA
      rw [← image_smul, ncard_image_of_injective _ (MulAction.injective c₁⁻¹)]
      omega
    rw [← hcard_shift, ← ncard_union_eq hdisj_HQ hH hfin_shift]
    exact ncard_le_ncard (union_subset hH_sub_Q (hshift_sub.trans sdiff_subset)) hQ_fin
  have hA₁_le_A : A₁.ncard ≤ A.ncard := ncard_le_ncard inter_subset_left hA
  have h𝒞_le_two : #𝒞 ≤ 2 := by
    by_contra hgt2
    have h3_le : 3 * A₁.ncard ≤ A.ncard := by
      calc
        3 * A₁.ncard = 3 * #B₁ := by rw [hB₁_card]
        _ ≤ #𝒞 * #B₁ := Nat.mul_le_mul_right #B₁ (by omega)
        _ ≤ A.ncard := hmul_min
    omega
  have h𝒞_pos : 1 ≤ #𝒞 := Finset.card_pos.mpr h𝒞_ne
  rcases eq_or_lt_of_le h𝒞_pos with h𝒞_one | h𝒞_gt_one
  · have h𝒞_eq : 𝒞 = {B₁} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hB₁_mem, fun U hU ↦ by
        obtain ⟨W, hW⟩ := Finset.card_eq_one.mp h𝒞_one.symm
        rw [hW] at hU hB₁_mem
        exact (Finset.mem_singleton.mp hU).trans (Finset.mem_singleton.mp hB₁_mem).symm⟩
    have hA₀_eq : A₀ = B₁ := by rw [← h𝒞_biUnion, h𝒞_eq, Finset.singleton_biUnion, id_eq]
    have hA_sub : A ⊆ c₁ • (H : Set G) := by
      have hA_eq : A = A₁ := by
        rw [← Finite.coe_toFinset hA]
        change (A₀ : Set G) = A₁
        rw [hA₀_eq, ← hB₁_eq, hcoe_slice]
      exact hA_eq ▸ inter_subset_right
    have hH_le_Q : ((H : Set G).ncard : ℝ) ≤ ((A⁻¹ * A).ncard : ℝ) :=
      Nat.cast_le.mpr (ncard_le_ncard hH_sub_Q hQ_fin)
    exact ⟨c₁, hc₁_A, hA_sub, by linarith⟩
  · exfalso
    have h𝒞_two : #𝒞 = 2 := by omega
    have herase_one : #(𝒞.erase B₁) = 1 := by
      rw [Finset.card_erase_of_mem hB₁_mem, h𝒞_two]
    obtain ⟨B₂, hB₂_erase⟩ := Finset.card_eq_one.mp herase_one
    have hB₂_mem_erase : B₂ ∈ 𝒞.erase B₁ := hB₂_erase ▸ Finset.mem_singleton_self B₂
    have hB₂_ne : B₂ ≠ B₁ := (Finset.mem_erase.mp hB₂_mem_erase).1
    have hB₂_mem : B₂ ∈ 𝒞 := (Finset.mem_erase.mp hB₂_mem_erase).2
    obtain ⟨c₂, -, hB₂_eq⟩ := Finset.mem_image.mp hB₂_mem
    have h𝒞_pair : 𝒞 = {B₁, B₂} := by
      rw [← Finset.insert_erase hB₁_mem, hB₂_erase]
    have hdisj_B₁₂ : Disjoint B₁ B₂ := h𝒞_disj hB₁_mem hB₂_mem hB₂_ne.symm
    have hdisj_slices : Disjoint (A ∩ (c₁ • (H : Set G))) (A ∩ (c₂ • (H : Set G))) := by
      rw [← hcoe_slice c₁, ← hcoe_slice c₂, hB₁_eq, hB₂_eq, Finset.disjoint_coe]
      exact hdisj_B₁₂
    have hcov_slices : A = (A ∩ (c₁ • (H : Set G))) ∪ (A ∩ (c₂ • (H : Set G))) := by
      rw [← hcoe_slice c₁, ← hcoe_slice c₂, hB₁_eq, hB₂_eq, ← Finset.coe_union,
        ← Finite.coe_toFinset hA]
      congr 1
      change A₀ = B₁ ∪ B₂
      rw [← h𝒞_biUnion, h𝒞_pair]
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
        id_eq]
      constructor
      · rintro ⟨U, rfl | rfl, hw⟩
        · exact Or.inl hw
        · exact Or.inr hw
      · rintro (hw | hw)
        · exact ⟨B₁, Or.inl rfl, hw⟩
        · exact ⟨B₂, Or.inr rfl, hw⟩
    have hle_slices :
        (A ∩ (c₁ • (H : Set G))).ncard ≤ (A ∩ (c₂ • (H : Set G))).ncard := by
      rw [← hcoe_slice c₁, ← hcoe_slice c₂, hB₁_eq, hB₂_eq, ncard_coe_finset, ncard_coe_finset]
      exact hB₁_min B₂ hB₂_mem
    exact not_two_cosets_of_subset_leftCoset hA hQ_nat hH hS_H hH_sub_Q hS_gt_A hS_low
      hc₁_A hdisj_slices hcov_slices hle_slices

end CaseOneCollapse

end Set

/-! ### 4. Disproofs of the unamended two-branch classification and proper-subset witnesses -/

namespace DihedralGroup

open _root_.DihedralGroup

/-- In `DihedralGroup 4`, `selfInvQuotientSet 4` is finite and satisfies
`((selfInvQuotientSet 4)⁻¹ * selfInvQuotientSet 4).ncard < (5 / 3) * (selfInvQuotientSet 4).ncard`,
yet admits neither a finite subgroup `H` and element `a` with `selfInvQuotientSet 4 ⊆ a • H` and
`(3 / 5) * H.ncard < (selfInvQuotientSet 4).ncard` nor a finite subgroup `H` and elements `a, b`
with `(a⁻¹ * b) ^ 2 ∉ H`, `a⁻¹ * b ∈ Subgroup.normalizer H`,
`selfInvQuotientSet 4 ⊆ a • H ∪ b • H`, and `(9 / 5) * H.ncard < (selfInvQuotientSet 4).ncard`.
-/
theorem not_exists_leftCoset_or_normalizer_two_cosets_of_lt_five_thirds_four :
    (selfInvQuotientSet 4).Finite ∧
    (((selfInvQuotientSet 4)⁻¹ * selfInvQuotientSet 4).ncard : ℝ) <
      (5 / 3 : ℝ) * (selfInvQuotientSet 4).ncard ∧
    (¬ ∃ (H : Subgroup (DihedralGroup 4)) (a : DihedralGroup 4),
      (H : Set (DihedralGroup 4)).Finite ∧
        selfInvQuotientSet 4 ⊆ a • (H : Set (DihedralGroup 4)) ∧
        (3 / 5 : ℝ) * (H : Set (DihedralGroup 4)).ncard < (selfInvQuotientSet 4).ncard) ∧
    (¬ ∃ (H : Subgroup (DihedralGroup 4)) (a b : DihedralGroup 4),
      (H : Set (DihedralGroup 4)).Finite ∧
        (a⁻¹ * b) ^ 2 ∉ H ∧
        a⁻¹ * b ∈ Subgroup.normalizer (H : Set (DihedralGroup 4)) ∧
        selfInvQuotientSet 4 ⊆
          a • (H : Set (DihedralGroup 4)) ∪ b • (H : Set (DihedralGroup 4)) ∧
        (9 / 5 : ℝ) * (H : Set (DihedralGroup 4)).ncard < (selfInvQuotientSet 4).ncard) := by
  have h2 : (2 : ZMod 4) ≠ 0 := by decide
  obtain ⟨-, -, -, -, -, hno1, hno2⟩ :=
    not_exists_leftCoset_or_normalizer_two_cosets_of_le_three_mul_four
  refine ⟨finite_selfInvQuotientSet 4, ?_, hno1, hno2⟩
  rw [ncard_inv_mul_self_selfInvQuotientSet h2, ncard_selfInvQuotientSet h2]
  norm_num

/-- In `DihedralGroup 0`, `selfInvQuotientSet 0` is finite and satisfies
`((selfInvQuotientSet 0)⁻¹ * selfInvQuotientSet 0).ncard < (5 / 3) * (selfInvQuotientSet 0).ncard`,
yet admits neither a finite subgroup `H` and element `a` with `selfInvQuotientSet 0 ⊆ a • H` and
`(3 / 5) * H.ncard < (selfInvQuotientSet 0).ncard` nor a finite subgroup `H` and elements `a, b`
with `(a⁻¹ * b) ^ 2 ∉ H`, `a⁻¹ * b ∈ Subgroup.normalizer H`,
`selfInvQuotientSet 0 ⊆ a • H ∪ b • H`, and `(9 / 5) * H.ncard < (selfInvQuotientSet 0).ncard`.
-/
theorem not_exists_leftCoset_or_normalizer_two_cosets_of_lt_five_thirds_zero :
    (selfInvQuotientSet 0).Finite ∧
    (((selfInvQuotientSet 0)⁻¹ * selfInvQuotientSet 0).ncard : ℝ) <
      (5 / 3 : ℝ) * (selfInvQuotientSet 0).ncard ∧
    (¬ ∃ (H : Subgroup (DihedralGroup 0)) (a : DihedralGroup 0),
      (H : Set (DihedralGroup 0)).Finite ∧
        selfInvQuotientSet 0 ⊆ a • (H : Set (DihedralGroup 0)) ∧
        (3 / 5 : ℝ) * (H : Set (DihedralGroup 0)).ncard < (selfInvQuotientSet 0).ncard) ∧
    (¬ ∃ (H : Subgroup (DihedralGroup 0)) (a b : DihedralGroup 0),
      (H : Set (DihedralGroup 0)).Finite ∧
        (a⁻¹ * b) ^ 2 ∉ H ∧
        a⁻¹ * b ∈ Subgroup.normalizer (H : Set (DihedralGroup 0)) ∧
        selfInvQuotientSet 0 ⊆
          a • (H : Set (DihedralGroup 0)) ∪ b • (H : Set (DihedralGroup 0)) ∧
        (9 / 5 : ℝ) * (H : Set (DihedralGroup 0)).ncard < (selfInvQuotientSet 0).ncard) := by
  have h2 : (2 : ZMod 0) ≠ 0 := by decide
  obtain ⟨-, -, -, -, -, hno1, hno2⟩ :=
    not_exists_leftCoset_or_normalizer_two_cosets_of_le_three_mul_zero
  refine ⟨finite_selfInvQuotientSet 0, ?_, hno1, hno2⟩
  rw [ncard_inv_mul_self_selfInvQuotientSet h2, ncard_selfInvQuotientSet h2]
  norm_num

end DihedralGroup

namespace Set

open _root_.Set

private def permThreeUnitSubgroupFive :
    Subgroup (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)) where
  carrier := univ ×ˢ {(1 : Multiplicative (ZMod 5))}
  one_mem' := ⟨trivial, rfl⟩
  mul_mem' := fun {_ _} hx hy ↦ ⟨trivial, by
    have hx2 : _ = (1 : Multiplicative (ZMod 5)) := hx.2
    have hy2 : _ = (1 : Multiplicative (ZMod 5)) := hy.2
    change _ * _ = 1; rw [hx2, hy2, mul_one]⟩
  inv_mem' := fun {_} hx ↦ ⟨trivial, by
    have hx2 : _ = (1 : Multiplicative (ZMod 5)) := hx.2
    change _⁻¹ = 1; rw [hx2, inv_one]⟩

private def reflectionProdThreeSubgroup :
    Subgroup (DihedralGroup 4 × Multiplicative (ZMod 3)) where
  carrier := (DihedralGroup.reflectionSubgroup 4 : Set (DihedralGroup 4)) ×ˢ univ
  one_mem' := ⟨(DihedralGroup.reflectionSubgroup 4).one_mem, trivial⟩
  mul_mem' := fun {_ _} hx hy ↦ ⟨(DihedralGroup.reflectionSubgroup 4).mul_mem hx.1 hy.1, trivial⟩
  inv_mem' := fun {_} hx ↦ ⟨(DihedralGroup.reflectionSubgroup 4).inv_mem hx.1, trivial⟩

private lemma disjoint_one_smul_leftCoset_of_notMem {G : Type*} [Group G] {H : Subgroup G}
    {b : G} (hb : b ∉ H) :
    Disjoint ((1 : G) • (H : Set G)) (b • (H : Set G)) := by
  rw [one_smul, disjoint_left]
  intro x hxH hxb
  have hbx : b⁻¹ * x ∈ H := (mem_leftCoset_iff b).mp hxb
  have hrew : b = x * (b⁻¹ * x)⁻¹ := by group
  exact hb (hrew ▸ H.mul_mem hxH (H.inv_mem hbx))

/-- Concrete proper-subset nonabelian witness for the single-coset branch in
`Equiv.Perm (Fin 3)`: taking `H = ⊤` (nonabelian of order `6`), `a = 1`, and `A = univ \ {1}` of
cardinality `5` gives `A ⊂ a • H`, `(3 / 5) * H.ncard < A.ncard`, `A⁻¹ * A = H`, and
`(A⁻¹ * A).ncard < (5 / 3) * A.ncard`. -/
theorem exists_nonabelian_proper_subset_leftCoset_lt_five_thirds :
    ∃ (H : Subgroup (Equiv.Perm (Fin 3))) (a : Equiv.Perm (Fin 3)) (A : Set (Equiv.Perm (Fin 3))),
      (∃ h₁ ∈ H, ∃ h₂ ∈ H, h₁ * h₂ ≠ h₂ * h₁) ∧
      (H : Set (Equiv.Perm (Fin 3))).Finite ∧
      (H : Set (Equiv.Perm (Fin 3))).ncard = 6 ∧
      A.Finite ∧ A.ncard = 5 ∧
      A ⊂ a • (H : Set (Equiv.Perm (Fin 3))) ∧
      (3 / 5 : ℝ) * (H : Set (Equiv.Perm (Fin 3))).ncard < A.ncard ∧
      A⁻¹ * A = (H : Set (Equiv.Perm (Fin 3))) ∧
      ((A⁻¹ * A).ncard : ℝ) < (5 / 3 : ℝ) * A.ncard := by
  let H : Subgroup (Equiv.Perm (Fin 3)) := ⊤
  let A : Set (Equiv.Perm (Fin 3)) := univ \ {1}
  have hH_coe : (H : Set (Equiv.Perm (Fin 3))) = univ := rfl
  have hH_fin : (H : Set (Equiv.Perm (Fin 3))).Finite := finite_univ
  have hH_card : (H : Set (Equiv.Perm (Fin 3))).ncard = 6 := by
    rw [hH_coe, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rfl
  have hnonab : ∃ h₁ ∈ H, ∃ h₂ ∈ H, h₁ * h₂ ≠ h₂ * h₁ :=
    ⟨Equiv.swap 0 1, trivial, Equiv.swap 0 2, trivial, by decide⟩
  have hA_fin : A.Finite := finite_univ.subset sdiff_subset
  have hA_card : A.ncard = 5 := by
    have hsdiff := ncard_sdiff_add_ncard_of_subset (subset_univ ({1} : Set (Equiv.Perm (Fin 3))))
      finite_univ
    have huniv : (univ : Set (Equiv.Perm (Fin 3))).ncard = 6 := hH_card
    rw [ncard_singleton, huniv] at hsdiff
    exact Nat.add_right_cancel hsdiff
  have hA_ssub : A ⊂ (1 : Equiv.Perm (Fin 3)) • (H : Set (Equiv.Perm (Fin 3))) := by
    rw [one_smul, hH_coe]
    exact ⟨sdiff_subset, fun h ↦ (h (mem_univ (1 : Equiv.Perm (Fin 3)))).2 rfl⟩
  have hA_gt : (3 / 5 : ℝ) * (H : Set (Equiv.Perm (Fin 3))).ncard < A.ncard := by
    rw [hH_card, hA_card]; norm_num
  obtain ⟨hAA, hQ_lt⟩ :=
    inv_mul_self_eq_and_ncard_lt_five_thirds_of_subset_leftCoset hH_fin hA_ssub.subset hA_gt
  exact ⟨H, 1, A, hnonab, hH_fin, hH_card, hA_fin, hA_card, hA_ssub, hA_gt, hAA, hQ_lt⟩

/-- Concrete proper-subset nonabelian witness for the normalizer two-coset branch in
`Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)`: taking `H = ⊤ × ⊥` (nonabelian of order `6`),
`a = 1`, `b = (1, Multiplicative.ofAdd 1)`, and `A = (a • H ∪ b • H) \ {(1, 1)}` of cardinality
`11` gives `A ⊂ a • H ∪ b • H`, `(9 / 5) * H.ncard < A.ncard`, `(a⁻¹ * b) ^ 2 ∉ H`,
`a⁻¹ * b ∈ Subgroup.normalizer H`, `(A⁻¹ * A).ncard = 18`, and
`(A⁻¹ * A).ncard < (5 / 3) * A.ncard`. -/
theorem exists_nonabelian_proper_subset_normalizer_two_leftCosets_lt_five_thirds :
    ∃ (H : Subgroup (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)))
      (a b : Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))
      (A : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))),
      (∃ h₁ ∈ H, ∃ h₂ ∈ H, h₁ * h₂ ≠ h₂ * h₁) ∧
      (H : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))).Finite ∧
      (H : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))).ncard = 6 ∧
      A.Finite ∧ A.ncard = 11 ∧
      A ⊂ a • (H : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))) ∪
        b • (H : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))) ∧
      (9 / 5 : ℝ) * (H : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))).ncard < A.ncard ∧
      (a⁻¹ * b) ^ 2 ∉ H ∧
      a⁻¹ * b ∈ Subgroup.normalizer
        (H : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))) ∧
      (A⁻¹ * A).ncard = 18 ∧
      ((A⁻¹ * A).ncard : ℝ) < (5 / 3 : ℝ) * A.ncard := by
  let G₁ := Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)
  let H : Subgroup G₁ := permThreeUnitSubgroupFive
  let a : G₁ := 1
  let b : G₁ := (1, Multiplicative.ofAdd 1)
  let U : Set G₁ := a • (H : Set G₁) ∪ b • (H : Set G₁)
  let A : Set G₁ := U \ {(1, 1)}
  have hH_coe : (H : Set G₁) = univ ×ˢ {1} := rfl
  have hH_fin : (H : Set G₁).Finite := finite_univ.prod (finite_singleton 1)
  have huniv_perm : (univ : Set (Equiv.Perm (Fin 3))).ncard = 6 := by
    rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  have hH_card : (H : Set G₁).ncard = 6 := by
    rw [hH_coe, ncard_prod, huniv_perm, ncard_singleton]
  have hnonab : ∃ h₁ ∈ H, ∃ h₂ ∈ H, h₁ * h₂ ≠ h₂ * h₁ :=
    ⟨(Equiv.swap 0 1, 1), ⟨trivial, rfl⟩, (Equiv.swap 0 2, 1), ⟨trivial, rfl⟩, by decide⟩
  have hdisj : Disjoint (a • (H : Set G₁)) (b • (H : Set G₁)) :=
    disjoint_one_smul_leftCoset_of_notMem fun hbH ↦
      (by decide : Multiplicative.ofAdd (1 : ZMod 5) ≠ 1) hbH.2
  have hU_fin : U.Finite :=
    (finite_leftCoset_of_finite hH_fin a).union (finite_leftCoset_of_finite hH_fin b)
  have hU_card : U.ncard = 12 := by
    rw [ncard_union_eq hdisj (finite_leftCoset_of_finite hH_fin a)
      (finite_leftCoset_of_finite hH_fin b), ncard_leftCoset_eq, ncard_leftCoset_eq, hH_card]
  have h1_mem_U : ((1 : Equiv.Perm (Fin 3)), (1 : Multiplicative (ZMod 5))) ∈ U :=
    Or.inl (by change ((1 : G₁) ∈ (1 : G₁) • (H : Set G₁)); rw [one_smul]; exact H.one_mem)
  have hA_fin : A.Finite := hU_fin.subset sdiff_subset
  have hA_card : A.ncard = 11 := by
    have hsdiff := ncard_sdiff_add_ncard_of_subset (singleton_subset_iff.mpr h1_mem_U) hU_fin
    rw [ncard_singleton, hU_card] at hsdiff
    exact Nat.add_right_cancel hsdiff
  have hA_ssub : A ⊂ U := ⟨sdiff_subset, fun h ↦ (h h1_mem_U).2 rfl⟩
  have hA_gt : (9 / 5 : ℝ) * (H : Set G₁).ncard < A.ncard := by
    rw [hH_card, hA_card]; norm_num
  have hsq : (a⁻¹ * b) ^ 2 ∉ H := by
    intro hmem
    exact (by decide : ((a⁻¹ * b) ^ 2).2 ≠ 1) hmem.2
  have hnorm : a⁻¹ * b ∈ Subgroup.normalizer (H : Set G₁) := by
    have hab : a⁻¹ * b = b := by simp [a]
    rw [hab, Subgroup.mem_normalizer_iff]
    rintro ⟨σ, z⟩
    change (σ, z) ∈ univ ×ˢ {(1 : Multiplicative (ZMod 5))} ↔
      (1 * σ * 1⁻¹, b.2 * z * b.2⁻¹) ∈ univ ×ˢ {(1 : Multiplicative (ZMod 5))}
    simp only [mem_prod, mem_univ, mem_singleton_iff, true_and, mul_right_comm _ z,
      mul_inv_cancel, one_mul]
  have hQ_lt :=
    (ncard_inv_mul_self_lt_five_thirds_and_eq_union_doubleCoset_of_mem_normalizer
      hH_fin hA_ssub.subset hnorm hsq hA_gt).1
  have hQ_card : (A⁻¹ * A).ncard = 18 := by
    rw [ncard_inv_mul_self_eq_three_mul_of_mem_normalizer hH_fin hA_ssub.subset hnorm hsq hA_gt,
      hH_card]
  exact ⟨H, a, b, A, hnonab, hH_fin, hH_card, hA_fin, hA_card, hA_ssub, hA_gt, hsq, hnorm,
    hQ_card, hQ_lt⟩

/-- Concrete proper-subset nonabelian witness for the self-inverse double-coset branch in
`DihedralGroup 4 × Multiplicative (ZMod 3)`: taking `H` with carrier
`reflectionSubgroup 4 ×ˢ univ` of cardinality `6`, `a = 1`, `b = (sr 1, 1)`, and
`A = (a • H ∪ b • H) \ {(r 0, 1)}` of cardinality `11` gives `A ⊂ a • H ∪ b • H`,
`(9 / 5) * H.ncard < A.ncard`, `a⁻¹ * b ∉ Subgroup.normalizer H`,
`(doubleCoset (a⁻¹ * b) H H).ncard = 12 = 2 * H.ncard`,
`doubleCoset (a⁻¹ * b) H H = doubleCoset (b⁻¹ * a) H H`, `(A⁻¹ * A).ncard = 18`, and
`(A⁻¹ * A).ncard < (5 / 3) * A.ncard`. -/
theorem exists_nonabelian_proper_subset_selfInv_doubleCoset_lt_five_thirds :
    ∃ (H : Subgroup (DihedralGroup 4 × Multiplicative (ZMod 3)))
      (a b : DihedralGroup 4 × Multiplicative (ZMod 3))
      (A : Set (DihedralGroup 4 × Multiplicative (ZMod 3))),
      (∃ g₁ g₂ : DihedralGroup 4 × Multiplicative (ZMod 3), g₁ * g₂ ≠ g₂ * g₁) ∧
      (H : Set (DihedralGroup 4 × Multiplicative (ZMod 3))).Finite ∧
      (H : Set (DihedralGroup 4 × Multiplicative (ZMod 3))).ncard = 6 ∧
      A.Finite ∧ A.ncard = 11 ∧
      A ⊂ a • (H : Set (DihedralGroup 4 × Multiplicative (ZMod 3))) ∪
        b • (H : Set (DihedralGroup 4 × Multiplicative (ZMod 3))) ∧
      (9 / 5 : ℝ) * (H : Set (DihedralGroup 4 × Multiplicative (ZMod 3))).ncard < A.ncard ∧
      a⁻¹ * b ∉ Subgroup.normalizer
        (H : Set (DihedralGroup 4 × Multiplicative (ZMod 3))) ∧
      (DoubleCoset.doubleCoset (a⁻¹ * b)
        (H : Set (DihedralGroup 4 × Multiplicative (ZMod 3))) H).ncard = 12 ∧
      (DoubleCoset.doubleCoset (a⁻¹ * b)
        (H : Set (DihedralGroup 4 × Multiplicative (ZMod 3))) H).ncard =
        2 * (H : Set (DihedralGroup 4 × Multiplicative (ZMod 3))).ncard ∧
      DoubleCoset.doubleCoset (a⁻¹ * b)
        (H : Set (DihedralGroup 4 × Multiplicative (ZMod 3))) H =
        DoubleCoset.doubleCoset (b⁻¹ * a)
          (H : Set (DihedralGroup 4 × Multiplicative (ZMod 3))) H ∧
      (A⁻¹ * A).ncard = 18 ∧
      ((A⁻¹ * A).ncard : ℝ) < (5 / 3 : ℝ) * A.ncard := by
  let G₂ := DihedralGroup 4 × Multiplicative (ZMod 3)
  let H : Subgroup G₂ := reflectionProdThreeSubgroup
  let a : G₂ := 1
  let b : G₂ := (DihedralGroup.sr 1, 1)
  let U : Set G₂ := a • (H : Set G₂) ∪ b • (H : Set G₂)
  let A : Set G₂ := U \ {(DihedralGroup.r 0, 1)}
  have h2 : (2 : ZMod 4) ≠ 0 := by decide
  have hH_coe :
      (H : Set G₂) = (DihedralGroup.reflectionSubgroup 4 : Set (DihedralGroup 4)) ×ˢ univ :=
    rfl
  have hH_fin : (H : Set G₂).Finite :=
    (DihedralGroup.finite_reflectionSubgroup 4).prod finite_univ
  have huniv_zmod3 : (univ : Set (Multiplicative (ZMod 3))).ncard = 3 := by
    rw [ncard_univ, Nat.card_eq_fintype_card]; rfl
  have hH_card : (H : Set G₂).ncard = 6 := by
    rw [hH_coe, ncard_prod, DihedralGroup.ncard_reflectionSubgroup 4, huniv_zmod3]
  have hnonab : ∃ g₁ g₂ : G₂, g₁ * g₂ ≠ g₂ * g₁ :=
    ⟨(DihedralGroup.r 1, 1), (DihedralGroup.sr 0, 1), by decide⟩
  have hsr1_notMem : b ∉ H := by
    intro hbH
    rcases DihedralGroup.mem_reflectionSubgroup_iff.mp hbH.1 with h | h
    · cases h
    · exact (by decide : (1 : ZMod 4) ≠ 0) (DihedralGroup.sr.inj h)
  have hdisj : Disjoint (a • (H : Set G₂)) (b • (H : Set G₂)) :=
    disjoint_one_smul_leftCoset_of_notMem hsr1_notMem
  have hU_fin : U.Finite :=
    (finite_leftCoset_of_finite hH_fin a).union (finite_leftCoset_of_finite hH_fin b)
  have hU_card : U.ncard = 12 := by
    rw [ncard_union_eq hdisj (finite_leftCoset_of_finite hH_fin a)
      (finite_leftCoset_of_finite hH_fin b), ncard_leftCoset_eq, ncard_leftCoset_eq, hH_card]
  have h1_mem_U : (DihedralGroup.r 0, (1 : Multiplicative (ZMod 3))) ∈ U :=
    Or.inl (by change ((1 : G₂) ∈ (1 : G₂) • (H : Set G₂)); rw [one_smul]; exact H.one_mem)
  have hA_fin : A.Finite := hU_fin.subset sdiff_subset
  have hA_card : A.ncard = 11 := by
    have hsdiff := ncard_sdiff_add_ncard_of_subset (singleton_subset_iff.mpr h1_mem_U) hU_fin
    rw [ncard_singleton, hU_card] at hsdiff
    exact Nat.add_right_cancel hsdiff
  have hA_ssub : A ⊂ U := ⟨sdiff_subset, fun h ↦ (h h1_mem_U).2 rfl⟩
  have hA_gt : (9 / 5 : ℝ) * (H : Set G₂).ncard < A.ncard := by
    rw [hH_card, hA_card]; norm_num
  have hab_eq : a⁻¹ * b = b := by simp [a]
  have hba_eq : b⁻¹ * a = b := by decide
  have hnot_norm : a⁻¹ * b ∉ Subgroup.normalizer (H : Set G₂) := by
    rw [hab_eq]
    intro hnorm
    apply DihedralGroup.sr_one_notMem_normalizer_reflectionSubgroup h2
    rw [Subgroup.mem_normalizer_iff]
    intro d
    have hd := Subgroup.mem_normalizer_iff.mp hnorm (d, 1)
    exact ⟨fun hdH ↦ (hd.mp ⟨hdH, trivial⟩).1, fun hdH ↦ (hd.mpr ⟨hdH, trivial⟩).1⟩
  have hdc_prod :
      DoubleCoset.doubleCoset (a⁻¹ * b) (H : Set G₂) H =
        (DoubleCoset.doubleCoset (DihedralGroup.sr 1)
          (DihedralGroup.reflectionSubgroup 4 : Set (DihedralGroup 4))
          (DihedralGroup.reflectionSubgroup 4)) ×ˢ univ := by
    rw [hab_eq]
    ext ⟨d, z⟩
    rw [DoubleCoset.mem_doubleCoset, mem_prod, DoubleCoset.mem_doubleCoset]
    simp only [mem_univ, and_true]
    constructor
    · rintro ⟨⟨u₁, z₁⟩, hu₁, ⟨u₂, z₂⟩, hu₂, hEq⟩
      exact ⟨u₁, hu₁.1, u₂, hu₂.1, congrArg Prod.fst hEq⟩
    · rintro ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      refine ⟨(u₁, z), ⟨hu₁, trivial⟩, (u₂, 1), ⟨hu₂, trivial⟩, Prod.ext rfl ?_⟩
      change (z : Multiplicative (ZMod 3)) = z * 1 * 1
      simp
  have hdc_card12 : (DoubleCoset.doubleCoset (a⁻¹ * b) (H : Set G₂) H).ncard = 12 := by
    rw [hdc_prod, ncard_prod, DihedralGroup.ncard_doubleCoset_sr_one_reflectionSubgroup h2,
      huniv_zmod3]
  have hdc_card_two :
      (DoubleCoset.doubleCoset (a⁻¹ * b) (H : Set G₂) H).ncard = 2 * (H : Set G₂).ncard := by
    rw [hdc_card12, hH_card]
  have hdc_symm :
      DoubleCoset.doubleCoset (a⁻¹ * b) (H : Set G₂) H =
        DoubleCoset.doubleCoset (b⁻¹ * a) (H : Set G₂) H := by
    rw [hab_eq, hba_eq]
  obtain ⟨hQ_lt, -, -, hQ_three⟩ :=
    ncard_inv_mul_self_lt_five_thirds_and_eq_union_selfInv_doubleCoset
      hH_fin hA_ssub.subset hdc_card_two hdc_symm hA_gt
  have hQ_card18 : (A⁻¹ * A).ncard = 18 := by rw [hQ_three, hH_card]
  exact ⟨H, a, b, A, hnonab, hH_fin, hH_card, hA_fin, hA_card, hA_ssub, hA_gt, hnot_norm,
    hdc_card12, hdc_card_two, hdc_symm, hQ_card18, hQ_lt⟩

end Set

end Papers.arxiv_2404_06887
