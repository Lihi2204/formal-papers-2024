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

public import PaperLib.Combinatorics.Additive.KempermanWehn
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2404_06887.DihedralCounterexample

/-!
# Coset, Double-Coset, Normalizer, and Representation-Count Preliminaries

This module develops the group-theoretic and additive-combinatorial preliminaries for quotient sets
$A^{-1} A$ in arbitrary (not necessarily commutative or finite) groups:

* **Double-coset union and equality characterizations**: descriptions of subsets $S \subseteq G$
  that are unions of $(H, H)$-double cosets via two-sided multiplication stability
  $H S = S \wedge S H = S$ and via $S = H T H$, together with the elementwise equality criterion
  $H a H = H b H \iff \exists h_1 \in H,\, \exists h_2 \in H,\, b = h_1 a h_2$, inversion, and
  finiteness of $(H, H)$-double cosets.
* **Self-quotient representation counts**: properties of the representation-count function
  $r(g) = A^{-1}.\mathrm{convolution}\, A\, g = |\{(a, b) \in A \times A : a^{-1} b = g\}|$,
  including support on $A^{-1} A$, inversion symmetry $r(g^{-1}) = r(g)$, normalization
  $r(1) = |A|$, upper bound $r(g) \le |A|$, equality characterization $r(g) = |A| \iff A g = A$,
  and identification of $\{g \in G : A g = A\}$ as the maximal subgroup $H$ for which $A$ is a
  union of left $H$-cosets.
* **Left-right coset intersection dichotomy and normalizer criteria**: for any finite subgroup
  $H \le G$ and $a, b \in G$, either $a H = H b$ or $2 |a H \cap H b| \le |H|$; and for any
  subgroup $H \le G$ (without finiteness), $g \in N(H) \iff g H = H g$ and
  $a H = H b \iff a \in N(H) \wedge b \in N(H) \wedge a H = b H$.
* **Subgroup criterion for $H \cup g H$ (Note 1 disproof and sharp repair)**: disproof of the
  unamended claim in `DihedralGroup n` for $(2 : \mathrm{ZMod}\, n) \ne 0$, explicit subgroup
  constructor `Subgroup.unionLeftCosetSubgroup` when $g \in N(H)$ and $g^2 \in H$, and the exact
  characterization $(\exists K \le G,\, K = H \cup g H) \iff g \in N(H) \wedge g^2 \in H$ for
  $g \notin H$.
* **Double-coset multiplication fibers and cardinality**: for finite $H \le G$ and
  $z \in H g H$, the fiber $\{(x, y) \in H \times H : x g y = z\}$ has cardinality
  $|H g \cap g H|$; consequently $|H g H| \cdot |H g \cap g H| = |H|^2$, $|H| \mid |H g H|$, and
  $|H g H| = |H| \iff g \in N(H)$.
* **Pigeonhole (box) principles**: if $|A| < r(g_1) + r(g_2)$ for finite $A \subseteq G$, then
  $g_1^{-1} g_2 \in A^{-1} A$; if $X, Y \subseteq H$ for a finite subgroup $H \le G$ satisfy
  $|H| < |X| + |Y|$, then $X^{-1} Y = H$.

## Main declarations

* `DoubleCoset.exists_iUnion_doubleCoset_iff_mul_eq`,
  `DoubleCoset.exists_iUnion_doubleCoset_iff_exists_mul`,
  `DoubleCoset.doubleCoset_eq_doubleCoset_iff`, `DoubleCoset.inv_doubleCoset_self`,
  `DoubleCoset.finite_doubleCoset`: double-coset union, stability, equality, inversion, and
  finiteness API.
* `Set.inv_convolution_self_apply`, `Set.inv_convolution_self_pos_iff`,
  `Set.inv_convolution_self_inv`, `Set.inv_convolution_self_one`,
  `Set.inv_convolution_self_le_ncard`, `Set.inv_convolution_self_eq_ncard_iff`,
  `Set.op_smul_eq_self_iff_mul_singleton_eq`,
  `Set.exists_subgroup_coe_eq_setOf_op_smul_eq_self`: properties of the representation-count
  function $A^{-1}.\mathrm{convolution}\, A$ and the right-translation stabilizer subgroup.
* `Subgroup.leftCoset_eq_rightCoset_or_two_mul_ncard_inter_le`,
  `Subgroup.leftCoset_eq_rightCoset_or_ncard_inter_le`: left-right coset intersection bound.
* `Subgroup.mem_normalizer_iff_leftCoset_eq_rightCoset`,
  `Subgroup.leftCoset_eq_rightCoset_iff`: normalizer characterizations of $g H = H g$ and
  $a H = H b$.
* `DihedralGroup.not_exists_subgroup_coe_eq_union_sr_one_coset`,
  `Subgroup.unionLeftCosetSubgroup`, `Subgroup.unionLeftCosetSubgroup_def`,
  `Subgroup.coe_unionLeftCosetSubgroup`, `Subgroup.mem_unionLeftCosetSubgroup_iff`,
  `Subgroup.finite_unionLeftCosetSubgroup`, `Subgroup.ncard_unionLeftCosetSubgroup`,
  `Subgroup.exists_subgroup_coe_eq_union_leftCoset_iff`,
  `Subgroup.exists_subgroup_coe_eq_union_leftCoset_iff_of_mem_normalizer`: dihedral counterexample
  and sharp normalizer-repaired subgroup characterization for $H \cup g H$.
* `DoubleCoset.ncard_mul_fiber_eq_ncard_rightCoset_inter_leftCoset`,
  `DoubleCoset.ncard_doubleCoset_mul_ncard_rightCoset_inter_leftCoset`,
  `DoubleCoset.ncard_dvd_ncard_doubleCoset`,
  `DoubleCoset.ncard_doubleCoset_eq_ncard_iff_mem_normalizer`: fiber count, product-size formula,
  divisibility, and normalizer collapse characterization for $|H g H|$.
* `Set.inv_mul_mem_inv_mul_self_of_ncard_lt_add_convolution`,
  `Subgroup.inv_mul_eq_coe_of_ncard_lt_add`: representation-count and subgroup box principles.

## Source correspondence

* `main.tex`, unlabeled double-coset lemma (lines 174–181):
  `DoubleCoset.iUnion_quotToDoubleCoset` and `DoubleCoset.disjoint_out` (Mathlib), together with
  `DoubleCoset.exists_iUnion_doubleCoset_iff_mul_eq`,
  `DoubleCoset.exists_iUnion_doubleCoset_iff_exists_mul`,
  `DoubleCoset.doubleCoset_eq_doubleCoset_iff`, `DoubleCoset.inv_doubleCoset_self`,
  `DoubleCoset.finite_doubleCoset`.
* `main.tex`, normalizer definition (lines 183–184) and
  `\label{l:sub}` (lines 210–214):
  `Subgroup.mem_normalizer_iff_leftCoset_eq_rightCoset`, `Subgroup.leftCoset_eq_rightCoset_iff`
  (generalizing `\label{l:sub}` from finite subgroups to arbitrary subgroups).
* `main.tex`, representation-count properties (lines 186–192):
  `Set.inv_convolution_self_apply`, `Set.inv_convolution_self_pos_iff`,
  `Set.inv_convolution_self_inv`, `Set.inv_convolution_self_one`,
  `Set.inv_convolution_self_le_ncard`, `Set.inv_convolution_self_eq_ncard_iff`,
  `Set.op_smul_eq_self_iff_mul_singleton_eq`, `Set.exists_subgroup_coe_eq_setOf_op_smul_eq_self`.
* `main.tex`, `\label{l:leftright}` (lines 198–201):
  `Subgroup.leftCoset_eq_rightCoset_or_two_mul_ncard_inter_le`,
  `Subgroup.leftCoset_eq_rightCoset_or_ncard_inter_le`.
* `main.tex`, `\label{l:H2}` (lines 223–226):
  `DihedralGroup.not_exists_subgroup_coe_eq_union_sr_one_coset`,
  `Subgroup.exists_subgroup_coe_eq_union_leftCoset_iff`,
  `Subgroup.exists_subgroup_coe_eq_union_leftCoset_iff_of_mem_normalizer`,
  `Subgroup.unionLeftCosetSubgroup`, `Subgroup.ncard_unionLeftCosetSubgroup`.
* `main.tex`, unlabeled double-coset size lemma (lines 236–240):
  `DoubleCoset.ncard_mul_fiber_eq_ncard_rightCoset_inter_leftCoset`,
  `DoubleCoset.ncard_doubleCoset_mul_ncard_rightCoset_inter_leftCoset`,
  `DoubleCoset.ncard_dvd_ncard_doubleCoset`,
  `DoubleCoset.ncard_doubleCoset_eq_ncard_iff_mem_normalizer`.
* `main.tex`, `\label{l:box}` (lines 248–252):
  `Set.inv_mul_mem_inv_mul_self_of_ncard_lt_add_convolution` (omitting redundant `A.Nonempty`,
  which follows from `A.ncard < A⁻¹.convolution A g₁ + A⁻¹.convolution A g₂`),
  `Subgroup.inv_mul_eq_coe_of_ncard_lt_add`.
* `main.tex`, `\label{t:KW}` (lines 272–275):
  `Set.ncard_add_ncard_le_ncard_mul_add_convolution` and
  `Set.ncard_add_ncard_sub_convolution_le_ncard_mul`
  (`PaperLib.Combinatorics.Additive.KempermanWehn`).
-/

public section

open MulOpposite
open scoped Finset Pointwise

namespace Papers.arxiv_2404_06887

/-! ### 1. Double-coset unions, stability, equality, inversion, and finiteness -/

namespace DoubleCoset

open _root_.DoubleCoset

section Basic

variable {G : Type*} [Group G]

private lemma mul_mul_coe_eq_biUnion_doubleCoset (H : Subgroup G) (T : Set G) :
    (H : Set G) * T * (H : Set G) = ⋃ g ∈ T, doubleCoset g (H : Set G) H := by
  ext x
  simp only [Set.mem_iUnion, mem_doubleCoset, SetLike.mem_coe]
  constructor
  · rintro ⟨_, ⟨h₁, hh₁, g, hg, rfl⟩, h₂, hh₂, rfl⟩
    exact ⟨g, hg, h₁, hh₁, h₂, hh₂, rfl⟩
  · rintro ⟨g, hg, h₁, hh₁, h₂, hh₂, rfl⟩
    exact ⟨h₁ * g, ⟨h₁, hh₁, g, hg, rfl⟩, h₂, hh₂, rfl⟩

/-- A subset `S` of a group `G` is a union of `(H, H)`-double cosets if and only if it is stable
under both left and right pointwise multiplication by `H`. -/
theorem exists_iUnion_doubleCoset_iff_mul_eq (H : Subgroup G) {S : Set G} :
    (∃ T : Set G, S = ⋃ g ∈ T, doubleCoset g (H : Set G) H) ↔
      (H : Set G) * S = S ∧ S * (H : Set G) = S := by
  constructor
  · rintro ⟨T, rfl⟩
    rw [← mul_mul_coe_eq_biUnion_doubleCoset]
    refine ⟨?_, ?_⟩
    · rw [← mul_assoc, ← mul_assoc, coe_mul_coe]
    · rw [mul_assoc, coe_mul_coe]
  · rintro ⟨hL, hR⟩
    refine ⟨S, ?_⟩
    rw [← mul_mul_coe_eq_biUnion_doubleCoset, hL, hR]

/-- A subset `S` of a group `G` is a union of `(H, H)`-double cosets if and only if `S = H * T * H`
for some subset `T ⊆ G`. -/
theorem exists_iUnion_doubleCoset_iff_exists_mul (H : Subgroup G) {S : Set G} :
    (∃ T : Set G, S = ⋃ g ∈ T, doubleCoset g (H : Set G) H) ↔
      ∃ T : Set G, S = (H : Set G) * T * (H : Set G) := by
  simp_rw [mul_mul_coe_eq_biUnion_doubleCoset]

/-- Two `(H, H)`-double cosets `H a H` and `H b H` coincide if and only if `b = h₁ * a * h₂` for
some `h₁, h₂ ∈ H`. -/
theorem doubleCoset_eq_doubleCoset_iff (H : Subgroup G) {a b : G} :
    doubleCoset a (H : Set G) H = doubleCoset b (H : Set G) H ↔
      ∃ h₁ ∈ H, ∃ h₂ ∈ H, b = h₁ * a * h₂ := by
  constructor
  · intro h
    exact mem_doubleCoset.mp (h ▸ mem_doubleCoset_self H H b)
  · rintro ⟨h₁, hh₁, h₂, hh₂, rfl⟩
    exact (doubleCoset_eq_of_mem (mem_doubleCoset.mpr ⟨h₁, hh₁, h₂, hh₂, rfl⟩)).symm

/-- Pointwise inversion maps the `(H, H)`-double coset of `g` to that of `g⁻¹`. -/
theorem inv_doubleCoset_self (H : Subgroup G) (g : G) :
    (doubleCoset g (H : Set G) H)⁻¹ = doubleCoset g⁻¹ (H : Set G) H := by
  rw [doubleCoset, doubleCoset, mul_inv_rev, mul_inv_rev, Set.inv_singleton, inv_coe_set,
    ← mul_assoc]

/-- If the subgroup `H` has finite carrier, then every `(H, H)`-double coset `H g H` is finite. -/
theorem finite_doubleCoset {H : Subgroup G} (hH : (H : Set G).Finite) (g : G) :
    (doubleCoset g (H : Set G) H).Finite :=
  (hH.mul (Set.finite_singleton g)).mul hH

end Basic

end DoubleCoset

/-! ### 2. Self-quotient representation counts via `Set.convolution` -/

namespace Set

open _root_.Set

section RepresentationCount

variable {G : Type*} [Group G]

/-- For a subset `A` of a group `G` and `g : G`, `A⁻¹.convolution A g` counts the pairs
`(a, b) ∈ A ×ˢ A` satisfying `a⁻¹ * b = g`. -/
theorem inv_convolution_self_apply (A : Set G) (g : G) :
    A⁻¹.convolution A g = {ab ∈ A ×ˢ A | ab.1⁻¹ * ab.2 = g}.ncard := by
  rw [convolution_apply]
  refine BijOn.ncard_eq (f := fun uv ↦ (uv.1⁻¹, uv.2)) ⟨?_, ?_, ?_⟩
  · rintro ⟨u, b⟩ ⟨⟨hu, hb⟩, hub⟩
    exact ⟨⟨mem_inv.mp hu, hb⟩, by simpa using hub⟩
  · rintro ⟨u₁, b₁⟩ _ ⟨u₂, b₂⟩ _ hEq
    obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
    exact Prod.ext (inv_injective h1) h2
  · rintro ⟨a, b⟩ ⟨⟨ha, hb⟩, hab⟩
    exact ⟨(a⁻¹, b), ⟨⟨inv_mem_inv.mpr ha, hb⟩, hab⟩, by simp⟩

/-- For a finite subset `A` of a group `G`, `0 < A⁻¹.convolution A g` holds if and only if
`g ∈ A⁻¹ * A`. -/
theorem inv_convolution_self_pos_iff {A : Set G} {g : G} (hA : A.Finite) :
    0 < A⁻¹.convolution A g ↔ g ∈ A⁻¹ * A :=
  convolution_pos_of_right hA

/-- Symmetry under inversion: `A⁻¹.convolution A g⁻¹ = A⁻¹.convolution A g`. -/
theorem inv_convolution_self_inv (A : Set G) (g : G) :
    A⁻¹.convolution A g⁻¹ = A⁻¹.convolution A g := by
  rw [convolution_inv, inv_inv]

/-- At the group identity, `A⁻¹.convolution A 1` equals `A.ncard`. -/
@[simp]
theorem inv_convolution_self_one (A : Set G) :
    A⁻¹.convolution A 1 = A.ncard := by
  rw [← ncard_inter_smul_inv, one_smul, inter_self, ← image_inv_eq_inv]
  exact ncard_image_of_injective A inv_injective

/-- For a finite subset `A` of a group `G`, `A⁻¹.convolution A g ≤ A.ncard`. -/
theorem inv_convolution_self_le_ncard {A : Set G} {g : G} (hA : A.Finite) :
    A⁻¹.convolution A g ≤ A.ncard :=
  convolution_le_ncard_right hA

private lemma ncard_op_smul_inter_self (A : Set G) (g : G) :
    ((op g • A) ∩ A).ncard = A⁻¹.convolution A g := by
  rw [convolution_apply]
  refine BijOn.ncard_eq (f := fun b ↦ (g * b⁻¹, b)) ⟨?_, ?_, ?_⟩
  · rintro b ⟨hb_smul, hbA⟩
    obtain ⟨a, haA, rfl⟩ := mem_smul_set.mp hb_smul
    rw [op_smul_eq_mul] at hbA ⊢
    refine ⟨⟨?_, hbA⟩, ?_⟩
    · rw [mem_inv, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel, mul_one]
      exact haA
    · dsimp
      rw [inv_mul_cancel_right]
  · intro b₁ _ b₂ _ hEq
    exact congrArg Prod.snd hEq
  · rintro ⟨u, b⟩ ⟨⟨hu, hb⟩, hub⟩
    dsimp at hub
    refine ⟨b, ⟨?_, hb⟩, ?_⟩
    · refine ⟨u⁻¹, mem_inv.mp hu, ?_⟩
      dsimp
      rw [← hub, inv_mul_cancel_left]
    · dsimp
      rw [← hub, mul_inv_cancel_right]

/-- Right translation `MulOpposite.op g • A = A` is equivalent to `A * {g} = A`. -/
theorem op_smul_eq_self_iff_mul_singleton_eq {A : Set G} {g : G} :
    op g • A = A ↔ A * ({g} : Set G) = A := by
  rw [mul_singleton]
  rfl

/-- For a finite subset `A` of a group `G`, `A⁻¹.convolution A g = A.ncard` holds if and only if
`A` is invariant under right translation by `g` (`MulOpposite.op g • A = A`). -/
theorem inv_convolution_self_eq_ncard_iff {A : Set G} {g : G} (hA : A.Finite) :
    A⁻¹.convolution A g = A.ncard ↔ op g • A = A := by
  rw [← ncard_op_smul_inter_self]
  constructor
  · intro hEq
    have hinter : (op g • A) ∩ A = A :=
      eq_of_subset_of_ncard_le inter_subset_right hEq.ge hA
    have hsub : A ⊆ op g • A := inter_eq_right.mp hinter
    have hfin_smul : (op g • A).Finite := by
      rw [← image_smul]
      exact hA.image _
    have hncard_smul : (op g • A).ncard = A.ncard := by
      rw [← image_smul]
      exact ncard_image_of_injective A (MulAction.injective (op g))
    exact (eq_of_subset_of_ncard_le hsub hncard_smul.le hfin_smul).symm
  · intro hfix
    rw [hfix, inter_self]

/-- For a finite subset `A` of a group `G`, the right-translation stabilizer
`{g : G | MulOpposite.op g • A = A}` is the carrier of the unique maximal subgroup `H ≤ G` such
that `A` is a union of left `H`-cosets. -/
theorem exists_subgroup_coe_eq_setOf_op_smul_eq_self {A : Set G} (hA : A.Finite) :
    ∃ H : Subgroup G,
      (H : Set G) = {g : G | op g • A = A} ∧
        ∀ K : Subgroup G, (∃ T : Set G, A = ⋃ t ∈ T, t • (K : Set G)) ↔ K ≤ H := by
  let H : Subgroup G :=
    { carrier := {g : G | op g • A = A}
      one_mem' := one_smul Gᵐᵒᵖ A
      mul_mem' := by
        intro x y hx hy
        change op (x * y) • A = A
        rw [op_mul, mul_smul, hx, hy]
      inv_mem' := by
        intro g hg
        change op g⁻¹ • A = A
        rw [← inv_convolution_self_eq_ncard_iff hA, inv_convolution_self_inv,
          inv_convolution_self_eq_ncard_iff hA]
        exact hg }
  refine ⟨H, rfl, fun K ↦ ?_⟩
  constructor
  · rintro ⟨T, rfl⟩ g hgK
    change op g • (⋃ t ∈ T, t • (K : Set G)) = ⋃ t ∈ T, t • (K : Set G)
    ext x
    simp only [mem_smul_set_iff_inv_smul_mem, mem_iUnion]
    refine exists_congr fun t ↦ exists_congr fun _ ↦ ?_
    rw [smul_eq_mul, smul_eq_mul, ← op_inv, op_smul_eq_mul, ← mul_assoc,
      SetLike.mem_coe, SetLike.mem_coe, K.mul_mem_cancel_right (K.inv_mem hgK)]
  · intro hKH
    refine ⟨A, Subset.antisymm
      (fun a ha ↦ mem_iUnion₂.mpr ⟨a, ha, mem_own_leftCoset K.toSubmonoid a⟩) ?_⟩
    refine iUnion₂_subset fun a ha x hx ↦ ?_
    obtain ⟨k, hkK, rfl⟩ := mem_smul_set.mp hx
    have hfix : op k • A = A := hKH hkK
    rw [← hfix]
    exact smul_mem_smul_set ha

end RepresentationCount

end Set

/-! ### 3. Left-right coset intersection bound and normalizer characterizations -/

namespace Subgroup

open _root_.Subgroup

section CosetsAndNormalizer

variable {G : Type*} [Group G]

private lemma smul_inf_comap_conj_eq_leftCoset_inter_rightCoset (H : Subgroup G) (g : G) :
    g • ((H ⊓ H.comap (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) =
      (g • (H : Set G)) ∩ (op g • (H : Set G)) := by
  ext x
  rw [mem_leftCoset_iff, Set.mem_inter_iff, mem_leftCoset_iff, mem_rightCoset_iff,
    SetLike.mem_coe, mem_inf, mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    SetLike.mem_coe, SetLike.mem_coe]
  refine and_congr_right' ?_
  rw [← mul_assoc, mul_inv_cancel, one_mul]

private lemma ncard_leftCoset_inter_rightCoset_dvd {H : Subgroup G} (g : G) :
    ((g • (H : Set G)) ∩ (op g • (H : Set G))).ncard ∣ (H : Set G).ncard := by
  let L : Subgroup G := H ⊓ H.comap (MulAut.conj g).toMonoidHom
  have hEq : ((g • (H : Set G)) ∩ (op g • (H : Set G))).ncard = (L : Set G).ncard := by
    rw [← smul_inf_comap_conj_eq_leftCoset_inter_rightCoset, ← Set.image_smul]
    exact Set.ncard_image_of_injective _ (MulAction.injective g)
  rw [hEq, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Subgroup.card_dvd_of_le inf_le_left

/-- For any finite subgroup `H ≤ G` and elements `a, b : G`, either the cosets `a • H` and
`MulOpposite.op b • H` coincide, or `2 * ((a • H) ∩ (MulOpposite.op b • H)).ncard ≤ H.ncard`. -/
theorem leftCoset_eq_rightCoset_or_two_mul_ncard_inter_le {H : Subgroup G}
    (hH : (H : Set G).Finite) (a b : G) :
    a • (H : Set G) = op b • (H : Set G) ∨
      2 * ((a • (H : Set G)) ∩ (op b • (H : Set G))).ncard ≤ (H : Set G).ncard := by
  rcases ((a • (H : Set G)) ∩ (op b • (H : Set G))).eq_empty_or_nonempty with hemp | ⟨g, hgA, hgB⟩
  · right
    rw [hemp, Set.ncard_empty, mul_zero]
    exact Nat.zero_le _
  · have ha : a • (H : Set G) = g • (H : Set G) :=
      (leftCoset_eq_iff H).mpr ((mem_leftCoset_iff a).mp hgA)
    have hb : op b • (H : Set G) = op g • (H : Set G) :=
      (rightCoset_eq_iff H).mpr ((mem_rightCoset_iff b).mp hgB)
    rw [ha, hb]
    obtain ⟨k, hk⟩ := ncard_leftCoset_inter_rightCoset_dvd (H := H) g
    have hH_pos : 0 < (H : Set G).ncard := (Set.ncard_pos hH).mpr ⟨1, H.one_mem⟩
    have hk_ne : k ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hk
      exact Nat.ne_of_gt hH_pos hk
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hk_ne) with rfl | hk_gt
    · left
      rw [mul_one] at hk
      have hfin_left : (g • (H : Set G)).Finite := by
        rw [← Set.image_smul]
        exact hH.image _
      have hfin_right : (op g • (H : Set G)).Finite := by
        rw [← Set.image_smul]
        exact hH.image _
      have hncard_left : (g • (H : Set G)).ncard = (H : Set G).ncard := by
        rw [← Set.image_smul]
        exact Set.ncard_image_of_injective _ (MulAction.injective g)
      have hncard_right : (op g • (H : Set G)).ncard = (H : Set G).ncard := by
        rw [← Set.image_smul]
        exact Set.ncard_image_of_injective _ (MulAction.injective (op g))
      have hinter_eq : (g • (H : Set G)) ∩ (op g • (H : Set G)) = g • (H : Set G) :=
        Set.eq_of_subset_of_ncard_le Set.inter_subset_left (hncard_left.trans hk).le hfin_left
      have hsub : g • (H : Set G) ⊆ op g • (H : Set G) := Set.inter_eq_left.mp hinter_eq
      exact Set.eq_of_subset_of_ncard_le hsub (hncard_right.trans hncard_left.symm).le hfin_right
    · right
      calc
        2 * ((g • (H : Set G)) ∩ (op g • (H : Set G))).ncard
          = ((g • (H : Set G)) ∩ (op g • (H : Set G))).ncard * 2 := mul_comm _ _
        _ ≤ ((g • (H : Set G)) ∩ (op g • (H : Set G))).ncard * k :=
          Nat.mul_le_mul_left _ hk_gt
        _ = (H : Set G).ncard := hk.symm

/-- Real-cast formulation of `Subgroup.leftCoset_eq_rightCoset_or_two_mul_ncard_inter_le`: for any
finite subgroup `H ≤ G` and `a, b : G`, either `a • H = MulOpposite.op b • H` or
`(((a • H) ∩ (MulOpposite.op b • H)).ncard : ℝ) ≤ (1 / 2 : ℝ) * H.ncard`. -/
theorem leftCoset_eq_rightCoset_or_ncard_inter_le {H : Subgroup G}
    (hH : (H : Set G).Finite) (a b : G) :
    a • (H : Set G) = op b • (H : Set G) ∨
      (((a • (H : Set G)) ∩ (op b • (H : Set G))).ncard : ℝ) ≤
        (1 / 2 : ℝ) * (H : Set G).ncard := by
  rcases leftCoset_eq_rightCoset_or_two_mul_ncard_inter_le hH a b with hEq | hle
  · exact Or.inl hEq
  · right
    have hreal : (2 : ℝ) * (((a • (H : Set G)) ∩ (op b • (H : Set G))).ncard : ℝ) ≤
        ((H : Set G).ncard : ℝ) := by
      exact_mod_cast hle
    have hmul := mul_le_mul_of_nonneg_left hreal (by norm_num : (0 : ℝ) ≤ 1 / 2)
    simpa [← mul_assoc] using hmul

/-- An element `g : G` belongs to `Subgroup.normalizer (H : Set G)` if and only if its left and
right `H`-cosets coincide (`g • H = MulOpposite.op g • H`). -/
theorem mem_normalizer_iff_leftCoset_eq_rightCoset {H : Subgroup G} {g : G} :
    g ∈ normalizer (H : Set G) ↔ g • (H : Set G) = op g • (H : Set G) := by
  rw [mem_normalizer_iff, Set.ext_iff]
  constructor
  · intro hg x
    rw [mem_leftCoset_iff, mem_rightCoset_iff, SetLike.mem_coe, SetLike.mem_coe, hg (g⁻¹ * x),
      mul_inv_cancel_left]
  · intro h x
    have hx := h (g * x)
    rw [mem_leftCoset_iff, mem_rightCoset_iff, SetLike.mem_coe, SetLike.mem_coe,
      inv_mul_cancel_left] at hx
    exact hx

/-- For any subgroup `H ≤ G` and elements `a, b : G`, the left coset `a • H` equals the right coset
`MulOpposite.op b • H` if and only if both `a` and `b` normalize `H` and `a • H = b • H`. -/
theorem leftCoset_eq_rightCoset_iff {H : Subgroup G} {a b : G} :
    a • (H : Set G) = op b • (H : Set G) ↔
      a ∈ normalizer (H : Set G) ∧ b ∈ normalizer (H : Set G) ∧
        a • (H : Set G) = b • (H : Set G) := by
  constructor
  · intro hab
    have hb_mem : b ∈ a • (H : Set G) := hab.symm ▸ mem_own_rightCoset H.toSubmonoid b
    have habH : a⁻¹ * b ∈ H := (mem_leftCoset_iff a).mp hb_mem
    have hleft : a • (H : Set G) = b • (H : Set G) := (leftCoset_eq_iff H).mpr habH
    have hbN : b ∈ normalizer (H : Set G) :=
      mem_normalizer_iff_leftCoset_eq_rightCoset.mpr (hleft.symm.trans hab)
    have ha_eq : a = b * (a⁻¹ * b)⁻¹ := by group
    have haN : a ∈ normalizer (H : Set G) := by
      rw [ha_eq]
      exact (normalizer (H : Set G)).mul_mem hbN (le_normalizer (H.inv_mem habH))
    exact ⟨haN, hbN, hleft⟩
  · rintro ⟨_, hbN, hleft⟩
    exact hleft.trans (mem_normalizer_iff_leftCoset_eq_rightCoset.mp hbN)

end CosetsAndNormalizer

end Subgroup

/-! ### 4. Subgroup criterion for `H ∪ g • H`: dihedral counterexample and sharp repair -/

namespace DihedralGroup

open _root_.DihedralGroup

/-- Counterexample in `DihedralGroup n` for `(2 : ZMod n) ≠ 0`: the reflection `sr 1` lies outside
`reflectionSubgroup n` and satisfies `(sr 1) ^ 2 ∈ reflectionSubgroup n`, yet the union
`reflectionSubgroup n ∪ (sr 1) • reflectionSubgroup n` is not the carrier of any subgroup of
`DihedralGroup n`. -/
theorem not_exists_subgroup_coe_eq_union_sr_one_coset {n : ℕ} (h2 : (2 : ZMod n) ≠ 0) :
    (sr 1 : DihedralGroup n) ∉ reflectionSubgroup n ∧
      (sr 1 : DihedralGroup n) ^ 2 ∈ reflectionSubgroup n ∧
      ¬ ∃ K : Subgroup (DihedralGroup n),
        (K : Set (DihedralGroup n)) =
          (reflectionSubgroup n : Set (DihedralGroup n)) ∪
            (sr 1 : DihedralGroup n) • (reflectionSubgroup n : Set (DihedralGroup n)) := by
  have h10 : (1 : ZMod n) ≠ 0 := by
    intro h1
    apply h2
    rw [← one_add_one_eq_two, h1, add_zero]
  refine ⟨?_, sr_one_sq_mem_reflectionSubgroup n, ?_⟩
  · rw [mem_reflectionSubgroup_iff]
    rintro (h | h)
    · cases h
    · exact h10 (sr.inj h)
  · rintro ⟨K, hK⟩
    rw [← selfInvQuotientSet_eq_union_leftCoset] at hK
    have hrm1 : (r (-1) : DihedralGroup n) ∈ K := by
      rw [← SetLike.mem_coe, hK, mem_selfInvQuotientSet_iff]
      exact Or.inr (Or.inr (Or.inr rfl))
    have hr1 : (r 1 : DihedralGroup n) ∈ (K : Set (DihedralGroup n)) := by
      simpa using K.inv_mem hrm1
    rw [hK, mem_selfInvQuotientSet_iff] at hr1
    rcases hr1 with h | h | h | h
    · exact h10 (r.inj h)
    · cases h
    · cases h
    · apply h2
      have hsum : (1 : ZMod n) + 1 = -1 + 1 := congrArg (· + 1) (r.inj h)
      rwa [one_add_one_eq_two, neg_add_cancel] at hsum

end DihedralGroup

namespace Subgroup

open _root_.Subgroup

section UnionLeftCoset

variable {G : Type*} [Group G]

/-- Given a subgroup `H ≤ G` and an element `g : G` in `Subgroup.normalizer (H : Set G)` satisfying
`g ^ 2 ∈ H`, the union `H ∪ g • H` forms a subgroup of `G`. -/
def unionLeftCosetSubgroup (H : Subgroup G) {g : G}
    (hgN : g ∈ normalizer (H : Set G)) (hgsq : g ^ 2 ∈ H) : Subgroup G where
  carrier := (H : Set G) ∪ g • (H : Set G)
  one_mem' := Or.inl H.one_mem
  mul_mem' := by
    have hconj_inv : ∀ h ∈ H, g⁻¹ * h * g ∈ H := fun h hh ↦ by
      simpa using (mem_normalizer_iff.mp ((normalizer (H : Set G)).inv_mem hgN) h).mp hh
    rintro x y (hx | hx) (hy | hy)
    · exact Or.inl (H.mul_mem hx hy)
    · right
      obtain ⟨h₂, hh₂, rfl⟩ := Set.mem_smul_set.mp hy
      rw [smul_eq_mul, mem_leftCoset_iff, SetLike.mem_coe]
      have hrew : g⁻¹ * (x * (g * h₂)) = g⁻¹ * x * g * h₂ := by group
      rw [hrew]
      exact H.mul_mem (hconj_inv x hx) hh₂
    · right
      obtain ⟨h₁, hh₁, rfl⟩ := Set.mem_smul_set.mp hx
      rw [smul_eq_mul, mul_assoc]
      exact mem_leftCoset g (H.mul_mem hh₁ hy)
    · left
      obtain ⟨h₁, hh₁, rfl⟩ := Set.mem_smul_set.mp hx
      obtain ⟨h₂, hh₂, rfl⟩ := Set.mem_smul_set.mp hy
      rw [smul_eq_mul, smul_eq_mul]
      have hrew : g * h₁ * (g * h₂) = g ^ 2 * (g⁻¹ * h₁ * g) * h₂ := by group
      rw [hrew]
      exact H.mul_mem (H.mul_mem hgsq (hconj_inv h₁ hh₁)) hh₂
  inv_mem' := by
    have hconj_inv : ∀ h ∈ H, g⁻¹ * h * g ∈ H := fun h hh ↦ by
      simpa using (mem_normalizer_iff.mp ((normalizer (H : Set G)).inv_mem hgN) h).mp hh
    rintro x (hx | hx)
    · exact Or.inl (H.inv_mem hx)
    · right
      obtain ⟨h, hh, rfl⟩ := Set.mem_smul_set.mp hx
      rw [smul_eq_mul, mem_leftCoset_iff, SetLike.mem_coe]
      have hrew : g⁻¹ * (g * h)⁻¹ = g⁻¹ * h⁻¹ * g * (g ^ 2)⁻¹ := by group
      rw [hrew]
      exact H.mul_mem (hconj_inv h⁻¹ (H.inv_mem hh)) (H.inv_mem hgsq)

/-- Definitional carrier identity for `Subgroup.unionLeftCosetSubgroup`. -/
theorem unionLeftCosetSubgroup_def (H : Subgroup G) {g : G}
    (hgN : g ∈ normalizer (H : Set G)) (hgsq : g ^ 2 ∈ H) :
    (unionLeftCosetSubgroup H hgN hgsq).carrier = (H : Set G) ∪ g • (H : Set G) := by
  rfl

@[simp, norm_cast]
theorem coe_unionLeftCosetSubgroup (H : Subgroup G) {g : G}
    (hgN : g ∈ normalizer (H : Set G)) (hgsq : g ^ 2 ∈ H) :
    (unionLeftCosetSubgroup H hgN hgsq : Set G) = (H : Set G) ∪ g • (H : Set G) := by
  rfl

@[simp, grind =]
theorem mem_unionLeftCosetSubgroup_iff {H : Subgroup G} {g : G}
    {hgN : g ∈ normalizer (H : Set G)} {hgsq : g ^ 2 ∈ H} {x : G} :
    x ∈ unionLeftCosetSubgroup H hgN hgsq ↔ x ∈ H ∨ x ∈ g • (H : Set G) := by
  rfl

/-- If `H` has finite carrier, then `Subgroup.unionLeftCosetSubgroup H hgN hgsq` has finite
carrier. -/
theorem finite_unionLeftCosetSubgroup {H : Subgroup G} {g : G}
    {hgN : g ∈ normalizer (H : Set G)} {hgsq : g ^ 2 ∈ H} (hH : (H : Set G).Finite) :
    (unionLeftCosetSubgroup H hgN hgsq : Set G).Finite := by
  rw [coe_unionLeftCosetSubgroup]
  refine hH.union ?_
  rw [← Set.image_smul]
  exact hH.image _

/-- When `H` is finite and `g ∉ H`, `Subgroup.unionLeftCosetSubgroup H hgN hgsq` has cardinality
`2 * (H : Set G).ncard`. -/
theorem ncard_unionLeftCosetSubgroup {H : Subgroup G} {g : G}
    {hgN : g ∈ normalizer (H : Set G)} {hgsq : g ^ 2 ∈ H}
    (hH : (H : Set G).Finite) (hg : g ∉ H) :
    (unionLeftCosetSubgroup H hgN hgsq : Set G).ncard = 2 * (H : Set G).ncard := by
  rw [coe_unionLeftCosetSubgroup]
  have hfin_coset : (g • (H : Set G)).Finite := by
    rw [← Set.image_smul]
    exact hH.image _
  have hdisj : Disjoint (H : Set G) (g • (H : Set G)) := by
    rw [Set.disjoint_left]
    intro x hxH hxgH
    have hgx : g⁻¹ * x ∈ H := (mem_leftCoset_iff g).mp hxgH
    have hg_eq : g = x * (g⁻¹ * x)⁻¹ := by group
    exact hg (hg_eq ▸ H.mul_mem hxH (H.inv_mem hgx))
  rw [Set.ncard_union_eq hdisj hH hfin_coset, ← Set.image_smul,
    Set.ncard_image_of_injective _ (MulAction.injective g), two_mul]

/-- Sharp subgroup characterization for `H ∪ g • H`: given a subgroup `H ≤ G` and `g ∉ H`, the set
`H ∪ g • H` is the carrier of a subgroup of `G` if and only if `g ∈ Subgroup.normalizer (H : Set G)`
and `g ^ 2 ∈ H`. -/
theorem exists_subgroup_coe_eq_union_leftCoset_iff {H : Subgroup G} {g : G} (hg : g ∉ H) :
    (∃ K : Subgroup G, (K : Set G) = (H : Set G) ∪ g • (H : Set G)) ↔
      g ∈ normalizer (H : Set G) ∧ g ^ 2 ∈ H := by
  constructor
  · rintro ⟨K, hK⟩
    have hHK : (H : Set G) ⊆ (K : Set G) := hK ▸ Set.subset_union_left
    have hgK : g ∈ K := by
      rw [← SetLike.mem_coe, hK]
      exact Or.inr (mem_own_leftCoset H.toSubmonoid g)
    have hgsq : g ^ 2 ∈ H := by
      have hginv : g⁻¹ ∈ (H : Set G) ∪ g • (H : Set G) := hK ▸ K.inv_mem hgK
      rcases hginv with hginvH | hginv_coset
      · exact False.elim (hg (H.inv_mem_iff.mp hginvH))
      · have hinv2 : g⁻¹ * g⁻¹ ∈ H := (mem_leftCoset_iff g).mp hginv_coset
        have hsq_eq : (g⁻¹ * g⁻¹)⁻¹ = g ^ 2 := by group
        exact hsq_eq ▸ H.inv_mem hinv2
    have hconj_fwd : ∀ h ∈ H, g * h * g⁻¹ ∈ H := by
      intro h hh
      have hmem : g * h * g⁻¹ ∈ (H : Set G) ∪ g • (H : Set G) :=
        hK ▸ K.mul_mem (K.mul_mem hgK (hHK hh)) (K.inv_mem hgK)
      rcases hmem with hh' | hcoset
      · exact hh'
      · have hhg : g⁻¹ * (g * h * g⁻¹) ∈ H := (mem_leftCoset_iff g).mp hcoset
        have hginvH : g⁻¹ ∈ H := by
          have heq : g⁻¹ = h⁻¹ * (g⁻¹ * (g * h * g⁻¹)) := by group
          exact heq ▸ H.mul_mem (H.inv_mem hh) hhg
        exact False.elim (hg (H.inv_mem_iff.mp hginvH))
    refine ⟨mem_normalizer_iff.mpr fun h ↦ ⟨hconj_fwd h, fun hconj ↦ ?_⟩, hgsq⟩
    have hhK : h ∈ (H : Set G) ∪ g • (H : Set G) := by
      have heq : h = g⁻¹ * (g * h * g⁻¹) * g := by group
      rw [heq]
      exact hK ▸ K.mul_mem (K.mul_mem (K.inv_mem hgK) (hHK hconj)) hgK
    rcases hhK with hhH | hh_coset
    · exact hhH
    · obtain ⟨u, huH, rfl⟩ := Set.mem_smul_set.mp hh_coset
      rw [smul_eq_mul] at hconj
      have hgu : g * u * g⁻¹ ∈ H := hconj_fwd u huH
      have hg_eq : g = (g * (g * u) * g⁻¹) * (g * u * g⁻¹)⁻¹ := by group
      exact False.elim (hg (hg_eq ▸ H.mul_mem hconj (H.inv_mem hgu)))
  · rintro ⟨hgN, hgsq⟩
    exact ⟨unionLeftCosetSubgroup H hgN hgsq, coe_unionLeftCosetSubgroup H hgN hgsq⟩

/-- Normalizer-guarded subgroup characterization for `H ∪ g • H`: when `g ∉ H` and
`g ∈ Subgroup.normalizer (H : Set G)`, the union `H ∪ g • H` is the carrier of a subgroup of `G`
if and only if `g ^ 2 ∈ H`. -/
theorem exists_subgroup_coe_eq_union_leftCoset_iff_of_mem_normalizer {H : Subgroup G} {g : G}
    (hg : g ∉ H) (hgN : g ∈ normalizer (H : Set G)) :
    (∃ K : Subgroup G, (K : Set G) = (H : Set G) ∪ g • (H : Set G)) ↔ g ^ 2 ∈ H :=
  (exists_subgroup_coe_eq_union_leftCoset_iff hg).trans (and_iff_right hgN)

end UnionLeftCoset

end Subgroup

/-! ### 5. Double-coset multiplication fibers, size formula, and normalizer collapse -/

namespace DoubleCoset

open _root_.DoubleCoset

section Cardinality

variable {G : Type*} [Group G]

/-- For a finite subgroup `H ≤ G` and any element `z ∈ doubleCoset g H H`, the multiplication fiber
`{xy ∈ H ×ˢ H | xy.1 * g * xy.2 = z}` has cardinality `((MulOpposite.op g • H) ∩ (g • H)).ncard`. -/
theorem ncard_mul_fiber_eq_ncard_rightCoset_inter_leftCoset {H : Subgroup G}
    (hH : (H : Set G).Finite) {g z : G} (hz : z ∈ doubleCoset g (H : Set G) H) :
    {xy ∈ (H : Set G) ×ˢ (H : Set G) | xy.1 * g * xy.2 = z}.ncard =
      ((op g • (H : Set G)) ∩ (g • (H : Set G))).ncard := by
  classical
  obtain ⟨h₀, hh₀, k₀, hk₀, hzeq⟩ := mem_doubleCoset.mp hz
  let F₀ : Finset G := hH.toFinset
  have hfiber :
      {xy ∈ (H : Set G) ×ˢ (H : Set G) | xy.1 * g * xy.2 = z} =
        (((F₀ ×ˢ F₀).filter fun xy ↦ xy.1 * g * xy.2 = z : Finset (G × G)) : Set (G × G)) := by
    ext ⟨x, y⟩
    simp only [F₀, Set.mem_ofPred_eq, Set.mem_prod, SetLike.mem_coe, Finset.coe_filter,
      Finset.mem_product, Set.Finite.mem_toFinset]
  have hinter :
      (op g • (H : Set G)) ∩ (g • (H : Set G)) =
        (((op g • F₀) ∩ (g • F₀) : Finset G) : Set G) := by
    simp only [F₀, Finset.coe_inter, Finset.coe_smul_finset, Set.Finite.coe_toFinset]
  rw [hfiber, hinter, Set.ncard_coe_finset, Set.ncard_coe_finset]
  refine Finset.card_bij' (fun xy _ ↦ h₀⁻¹ * xy.1 * g)
    (fun w _ ↦ (h₀ * (w * g⁻¹), (g⁻¹ * w)⁻¹ * k₀)) ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ hxy
    simp only [F₀, Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset,
      SetLike.mem_coe] at hxy
    obtain ⟨⟨hxH, hyH⟩, hxy_eq⟩ := hxy
    rw [Finset.mem_inter, ← Finset.mem_coe, ← Finset.mem_coe, Finset.coe_smul_finset,
      Finset.coe_smul_finset]
    dsimp only [F₀]
    rw [Set.Finite.coe_toFinset]
    refine ⟨?_, ?_⟩
    · rw [mem_rightCoset_iff, mul_inv_cancel_right]
      exact H.mul_mem (H.inv_mem hh₀) hxH
    · rw [mem_leftCoset_iff]
      have hrew : g⁻¹ * (h₀⁻¹ * x * g) = k₀ * y⁻¹ := by
        apply mul_right_cancel (b := y)
        calc
          g⁻¹ * (h₀⁻¹ * x * g) * y = g⁻¹ * h₀⁻¹ * (x * g * y) := by group
          _ = g⁻¹ * h₀⁻¹ * (h₀ * g * k₀) := by rw [hxy_eq, hzeq]
          _ = k₀ * y⁻¹ * y := by group
      rw [hrew]
      exact H.mul_mem hk₀ (H.inv_mem hyH)
  · intro w hw
    rw [Finset.mem_inter, ← Finset.mem_coe, ← Finset.mem_coe, Finset.coe_smul_finset,
      Finset.coe_smul_finset] at hw
    dsimp only [F₀] at hw
    rw [Set.Finite.coe_toFinset, mem_rightCoset_iff, mem_leftCoset_iff] at hw
    obtain ⟨hwR, hwL⟩ := hw
    simp only [F₀, Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset, SetLike.mem_coe]
    refine ⟨⟨H.mul_mem hh₀ hwR, H.mul_mem (H.inv_mem hwL) hk₀⟩, ?_⟩
    rw [hzeq]
    group
  · rintro ⟨x, y⟩ hxy
    simp only [Finset.mem_filter] at hxy
    have hxy_eq : x * g * y = h₀ * g * k₀ := hxy.2.trans hzeq
    ext
    · dsimp
      group
    · dsimp
      calc
        (g⁻¹ * (h₀⁻¹ * x * g))⁻¹ * k₀ = g⁻¹ * x⁻¹ * (h₀ * g * k₀) := by group
        _ = g⁻¹ * x⁻¹ * (x * g * y) := by rw [← hxy_eq]
        _ = y := by group
  · intro w _
    group

/-- Double-coset product size formula: for any finite subgroup `H ≤ G` and `g : G`,
`(doubleCoset g H H).ncard * ((MulOpposite.op g • H) ∩ (g • H)).ncard = H.ncard ^ 2`. -/
theorem ncard_doubleCoset_mul_ncard_rightCoset_inter_leftCoset {H : Subgroup G}
    (hH : (H : Set G).Finite) (g : G) :
    (doubleCoset g (H : Set G) H).ncard *
        ((op g • (H : Set G)) ∩ (g • (H : Set G))).ncard =
      (H : Set G).ncard ^ 2 := by
  classical
  let F₀ : Finset G := hH.toFinset
  let D : Finset G := (finite_doubleCoset hH g).toFinset
  have hmaps : ∀ xy ∈ F₀ ×ˢ F₀, xy.1 * g * xy.2 ∈ D := by
    rintro ⟨x, y⟩ hxy
    simp only [F₀, D, Finset.mem_product, Set.Finite.mem_toFinset, SetLike.mem_coe] at hxy ⊢
    exact mem_doubleCoset.mpr ⟨x, hxy.1, y, hxy.2, rfl⟩
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  have hF₀ : #F₀ = (H : Set G).ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hD : #D = (doubleCoset g (H : Set G) H).ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hconst : ∀ z ∈ D,
      #((F₀ ×ˢ F₀).filter fun xy ↦ xy.1 * g * xy.2 = z) =
        ((op g • (H : Set G)) ∩ (g • (H : Set G))).ncard := by
    intro z hz
    have hz_mem : z ∈ doubleCoset g (H : Set G) H := (Set.Finite.mem_toFinset _).mp hz
    rw [← ncard_mul_fiber_eq_ncard_rightCoset_inter_leftCoset hH hz_mem, ← Set.ncard_coe_finset]
    congr 1
    ext ⟨x, y⟩
    simp only [F₀, Finset.coe_filter, Finset.mem_product, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq, Set.mem_prod, SetLike.mem_coe]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, Finset.card_product, hF₀, hD,
    ← sq] at hsum
  exact hsum.symm

/-- For any finite subgroup `H ≤ G` and `g : G`, `(H : Set G).ncard` divides
`(doubleCoset g (H : Set G) H).ncard`. -/
theorem ncard_dvd_ncard_doubleCoset {H : Subgroup G} (hH : (H : Set G).Finite) (g : G) :
    (H : Set G).ncard ∣ (doubleCoset g (H : Set G) H).ncard := by
  have hdvd : ((op g • (H : Set G)) ∩ (g • (H : Set G))).ncard ∣ (H : Set G).ncard := by
    rw [Set.inter_comm]
    exact Subgroup.ncard_leftCoset_inter_rightCoset_dvd g
  obtain ⟨k, hk⟩ := hdvd
  have hfin_inter : ((op g • (H : Set G)) ∩ (g • (H : Set G))).Finite := by
    refine Set.Finite.inter_of_right ?_ _
    rw [← Set.image_smul]
    exact hH.image _
  have hI_pos : 0 < ((op g • (H : Set G)) ∩ (g • (H : Set G))).ncard :=
    (Set.ncard_pos hfin_inter).mpr
      ⟨g, mem_own_rightCoset H.toSubmonoid g, mem_own_leftCoset H.toSubmonoid g⟩
  have hprod := ncard_doubleCoset_mul_ncard_rightCoset_inter_leftCoset hH g
  have hmul :
      (doubleCoset g (H : Set G) H).ncard *
          ((op g • (H : Set G)) ∩ (g • (H : Set G))).ncard =
        ((H : Set G).ncard * k) * ((op g • (H : Set G)) ∩ (g • (H : Set G))).ncard := by
    calc
      (doubleCoset g (H : Set G) H).ncard *
          ((op g • (H : Set G)) ∩ (g • (H : Set G))).ncard
        = (H : Set G).ncard ^ 2 := hprod
      _ = (H : Set G).ncard * (H : Set G).ncard := sq _
      _ = (H : Set G).ncard *
            (((op g • (H : Set G)) ∩ (g • (H : Set G))).ncard * k) := by
          nth_rw 2 [hk]
      _ = ((H : Set G).ncard * k) *
            ((op g • (H : Set G)) ∩ (g • (H : Set G))).ncard := by ring
  exact ⟨k, Nat.eq_of_mul_eq_mul_right hI_pos hmul⟩

/-- For a finite subgroup `H ≤ G` and `g : G`, `(doubleCoset g H H).ncard = H.ncard` holds if and
only if `g ∈ Subgroup.normalizer (H : Set G)`. -/
theorem ncard_doubleCoset_eq_ncard_iff_mem_normalizer {H : Subgroup G}
    (hH : (H : Set G).Finite) (g : G) :
    (doubleCoset g (H : Set G) H).ncard = (H : Set G).ncard ↔
      g ∈ Subgroup.normalizer (H : Set G) := by
  have hsub_left : g • (H : Set G) ⊆ doubleCoset g (H : Set G) H := by
    rintro _ ⟨h, hh, rfl⟩
    exact mem_doubleCoset.mpr ⟨1, H.one_mem, h, hh, by simp [smul_eq_mul]⟩
  have hsub_right : op g • (H : Set G) ⊆ doubleCoset g (H : Set G) H := by
    rintro _ ⟨h, hh, rfl⟩
    exact mem_doubleCoset.mpr ⟨h, hh, 1, H.one_mem, by simp⟩
  have hncard_left : (g • (H : Set G)).ncard = (H : Set G).ncard := by
    rw [← Set.image_smul]
    exact Set.ncard_image_of_injective _ (MulAction.injective g)
  have hncard_right : (op g • (H : Set G)).ncard = (H : Set G).ncard := by
    rw [← Set.image_smul]
    exact Set.ncard_image_of_injective _ (MulAction.injective (op g))
  constructor
  · intro hcard
    have hfin_dc : (doubleCoset g (H : Set G) H).Finite := finite_doubleCoset hH g
    have heq_left : g • (H : Set G) = doubleCoset g (H : Set G) H :=
      Set.eq_of_subset_of_ncard_le hsub_left (hcard.trans hncard_left.symm).le hfin_dc
    have heq_right : op g • (H : Set G) = doubleCoset g (H : Set G) H :=
      Set.eq_of_subset_of_ncard_le hsub_right (hcard.trans hncard_right.symm).le hfin_dc
    exact Subgroup.mem_normalizer_iff_leftCoset_eq_rightCoset.mpr (heq_left.trans heq_right.symm)
  · intro hgN
    have hdc_eq : doubleCoset g (H : Set G) H = op g • (H : Set G) := by
      refine Set.Subset.antisymm ?_ hsub_right
      intro x hx
      obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := mem_doubleCoset.mp hx
      rw [mem_rightCoset_iff, SetLike.mem_coe]
      have hconj : g * h₂ * g⁻¹ ∈ H := (Subgroup.mem_normalizer_iff.mp hgN h₂).mp hh₂
      have hrew : h₁ * g * h₂ * g⁻¹ = h₁ * (g * h₂ * g⁻¹) := by group
      exact hrew ▸ H.mul_mem hh₁ hconj
    rw [hdc_eq, hncard_right]

end Cardinality

end DoubleCoset

/-! ### 6. Representation-count and subgroup box principles -/

namespace Set

open _root_.Set

section BoxPrinciple

variable {G : Type*} [Group G]

/-- Representation-count box principle: if `A` is a finite subset of a group `G` and `g₁, g₂ : G`
satisfy `A.ncard < A⁻¹.convolution A g₁ + A⁻¹.convolution A g₂`, then `g₁⁻¹ * g₂ ∈ A⁻¹ * A`
(nonemptiness of `A` follows automatically from the strict inequality). -/
theorem inv_mul_mem_inv_mul_self_of_ncard_lt_add_convolution {A : Set G} (hA : A.Finite)
    {g₁ g₂ : G} (h : A.ncard < A⁻¹.convolution A g₁ + A⁻¹.convolution A g₂) :
    g₁⁻¹ * g₂ ∈ A⁻¹ * A := by
  let S₁ : Set G := A⁻¹ ∩ (g₁ • A⁻¹)
  let S₂ : Set G := A⁻¹ ∩ (g₂ • A⁻¹)
  have hfin_inv : A⁻¹.Finite := hA.inv
  have hncard_inv : A⁻¹.ncard = A.ncard := by
    rw [← image_inv_eq_inv]
    exact ncard_image_of_injective A inv_injective
  have hS₁_card : S₁.ncard = A⁻¹.convolution A g₁ := ncard_inter_smul_inv A⁻¹ A g₁
  have hS₂_card : S₂.ncard = A⁻¹.convolution A g₂ := ncard_inter_smul_inv A⁻¹ A g₂
  have hunion_le : (S₁ ∪ S₂).ncard ≤ A.ncard := by
    rw [← hncard_inv]
    exact ncard_le_ncard (union_subset inter_subset_left inter_subset_left) hfin_inv
  have hsum :=
    ncard_union_add_ncard_inter S₁ S₂ (hfin_inv.subset inter_subset_left)
      (hfin_inv.subset inter_subset_left)
  have hinter_pos : 0 < (S₁ ∩ S₂).ncard := by omega
  have hfin_inter : (S₁ ∩ S₂).Finite :=
    (hfin_inv.subset inter_subset_left).subset inter_subset_left
  obtain ⟨u, ⟨_, hu₁⟩, ⟨_, hu₂⟩⟩ := (ncard_pos hfin_inter).mp hinter_pos
  rw [mem_smul_set_iff_inv_smul_mem, smul_eq_mul, mem_inv, mul_inv_rev, inv_inv] at hu₁ hu₂
  have hprod : (u⁻¹ * g₁)⁻¹ * (u⁻¹ * g₂) = g₁⁻¹ * g₂ := by group
  exact hprod ▸ mul_mem_mul (inv_mem_inv.mpr hu₁) hu₂

end BoxPrinciple

end Set

namespace Subgroup

open _root_.Subgroup

section BoxPrinciple

variable {G : Type*} [Group G]

/-- Subgroup box principle: if `H ≤ G` is a finite subgroup and `X, Y ⊆ H` satisfy
`(H : Set G).ncard < X.ncard + Y.ncard`, then `X⁻¹ * Y = H`. -/
theorem inv_mul_eq_coe_of_ncard_lt_add {H : Subgroup G} (hH : (H : Set G).Finite)
    {X Y : Set G} (hX : X ⊆ H) (hY : Y ⊆ H)
    (hgt : (H : Set G).ncard < X.ncard + Y.ncard) :
    X⁻¹ * Y = (H : Set G) := by
  refine Set.Subset.antisymm ?_ fun z hz ↦ ?_
  · have hXinv : X⁻¹ ⊆ (H : Set G) := by
      simpa only [inv_coe_set] using Set.inv_subset_inv.mpr hX
    exact mul_subset hXinv hY
  · let Y' : Set G := op z⁻¹ • Y
    have hY'_sub : Y' ⊆ (H : Set G) := by
      rintro _ ⟨y, hy, rfl⟩
      exact H.mul_mem (hY hy) (H.inv_mem hz)
    have hY'_card : Y'.ncard = Y.ncard := by
      change (op z⁻¹ • Y).ncard = Y.ncard
      rw [← Set.image_smul]
      exact Set.ncard_image_of_injective Y (MulAction.injective (op z⁻¹))
    have hunion_le : (X ∪ Y').ncard ≤ (H : Set G).ncard :=
      Set.ncard_le_ncard (Set.union_subset hX hY'_sub) hH
    have hsum := Set.ncard_union_add_ncard_inter X Y' (hH.subset hX) (hH.subset hY'_sub)
    have hinter_pos : 0 < (X ∩ Y').ncard := by omega
    have hfin_inter : (X ∩ Y').Finite := (hH.subset hX).subset Set.inter_subset_left
    obtain ⟨x, hxX, hxY'⟩ := (Set.ncard_pos hfin_inter).mp hinter_pos
    obtain ⟨y, hyY, hyx⟩ := Set.mem_smul_set.mp hxY'
    rw [op_smul_eq_mul] at hyx
    have hprod : x⁻¹ * y = z := by
      calc
        x⁻¹ * y = (y * z⁻¹)⁻¹ * y := by rw [hyx]
        _ = z := by group
    exact hprod ▸ Set.mul_mem_mul (Set.inv_mem_inv.mpr hxX) hyY

end BoxPrinciple

end Subgroup

end Papers.arxiv_2404_06887
