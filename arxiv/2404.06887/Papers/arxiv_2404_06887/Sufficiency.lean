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

public import Papers.arxiv_2404_06887.CosetPreliminaries

import Mathlib.Tactic.Linarith

/-!
# Sufficiency, Two-Coset Classification, and Threshold Sharpness for Quotient Sets

This module formalizes Section 3 ("Proof of Theorem 1: sufficiency") and the threshold-sharpness
remark in Section 1 of V. F. Lev's paper *Quotient sets in nonabelian groups* (`arXiv:2404.06887`),
with compiling dihedral disproofs and sharp repairs for the two-coset structural lemma:

1. **Single-coset sufficiency**: For finite $H \le G$ and $A \subseteq a H$ with
   $|A| > \frac{3}{5} |H|$, $A^{-1} A = H$ and $|A^{-1} A| < \frac{5}{3} |A|$.
2. **Normalizer two-coset sufficiency (`\label{p:NH}`)**: For finite $H \le G$ and
   $A \subseteq a H \cup b H$ with $a^{-1} b \in N(H)$, $(a^{-1} b)^2 \notin H$, and
   $|A| > \frac{9}{5} |H|$, $|A^{-1} A| < \frac{5}{3} |A|$ and $A^{-1} A$ is the disjoint union of
   $H$, $H (a^{-1} b) H$, and $H (b^{-1} a) H$, each of size $|H|$ ($|A^{-1} A| = 3 |H|$).
3. **Self-inverse double-coset sufficiency**: For finite $H \le G$ and $A \subseteq a H \cup b H$
   with $|H (a^{-1} b) H| = 2 |H|$, $H (a^{-1} b) H = H (b^{-1} a) H$, and $|A| > \frac{9}{5} |H|$,
   $|A^{-1} A| < \frac{5}{3} |A|$ and $A^{-1} A = H \sqcup H (a^{-1} b) H$ has size $3 |H|$.
4. **Dihedral disproofs and sharp repair of `\label{l:NH}`**: Counterexamples in `DihedralGroup 0`
   and `DihedralGroup 4` refuting the unamended lemma, the hypothesis-free three-way classification
   for $|A| > \frac{9}{5} |H|$ and $|A^{-1} A| \le 3 |H|$, and its two-branch corollary.
5. **Sharpness of $\frac{5}{3}$**: For finite $H \le G$ and $g \in N(H)$ with $g^i \notin H$
   ($1 \le i \le 4$), $A = g^{-1} H \cup H \cup H g$ has $|A^{-1} A| = 5 |H| = \frac{5}{3} |A|$ and
   fails all three small quotient-set branches, witnessed in $\mathrm{Sym}_3 \times C_5$.

## Main declarations

* `Set.inv_mul_self_eq_and_ncard_lt_five_thirds_of_subset_leftCoset`: single-coset sufficiency.
* `Set.ncard_inv_mul_self_lt_five_thirds_and_eq_union_doubleCoset_of_mem_normalizer`,
  `Set.ncard_inv_mul_self_eq_three_mul_of_mem_normalizer`: normalizer two-coset sufficiency and
  disjoint double-coset union of size $3 |H|$.
* `Set.ncard_inv_mul_self_lt_five_thirds_and_eq_union_selfInv_doubleCoset`: self-inverse
  double-coset sufficiency and disjoint union $A^{-1} A = H \sqcup H (a^{-1} b) H$.
* `DihedralGroup.not_exists_leftCoset_or_normalizer_two_cosets_of_le_three_mul_zero`,
  `DihedralGroup.not_exists_leftCoset_or_normalizer_two_cosets_of_le_three_mul_four`:
  counterexamples in $D_\infty$ and $D_8$.
* `Set.subset_two_leftCosets_trichotomy_of_ncard_inv_mul_self_le_three_mul`,
  `Set.subset_two_leftCosets_dichotomy_of_not_selfInv_doubleCoset`: sharp three-way classification
  and two-branch corollary for dense subsets of $a H \cup b H$ with $|A^{-1} A| \le 3 |H|$.
* `Set.ncard_inv_mul_self_eq_five_thirds_of_three_cosets`,
  `Set.exists_nonabelian_three_cosets_eq_five_thirds`: threshold sharpness and nonabelian witness.

## Source correspondence

* `main.tex`, single-coset sufficiency (lines 287–292) and
  `\label{t:main}` (lines 121–134):
  `Set.inv_mul_self_eq_and_ncard_lt_five_thirds_of_subset_leftCoset`.
* `main.tex`, `\label{p:NH}` (lines 295–301) and `\label{t:main}`
  (lines 121–134):
  `Set.ncard_inv_mul_self_lt_five_thirds_and_eq_union_doubleCoset_of_mem_normalizer`,
  `Set.ncard_inv_mul_self_eq_three_mul_of_mem_normalizer`,
  `Set.ncard_inv_mul_self_lt_five_thirds_and_eq_union_selfInv_doubleCoset`.
* `main.tex`, `\label{l:NH}` (lines 329–353):
  `DihedralGroup.not_exists_leftCoset_or_normalizer_two_cosets_of_le_three_mul_zero`,
  `DihedralGroup.not_exists_leftCoset_or_normalizer_two_cosets_of_le_three_mul_four`,
  `Set.subset_two_leftCosets_trichotomy_of_ncard_inv_mul_self_le_three_mul`,
  `Set.subset_two_leftCosets_dichotomy_of_not_selfInv_doubleCoset`.
* `main.tex`, threshold $\frac{5}{3}$ remark (lines 136–142):
  `Set.ncard_inv_mul_self_eq_five_thirds_of_three_cosets`,
  `Set.exists_nonabelian_three_cosets_eq_five_thirds`.
-/

public section

open MulOpposite
open scoped Finset Pointwise

namespace Papers.arxiv_2404_06887

/-! ### 1. Sufficiency of the single-coset and normalizer two-coset conditions -/

namespace Set

open _root_.Set

section Sufficiency

variable {G : Type*} [Group G]

private lemma finite_leftCoset {H : Subgroup G} (hH : (H : Set G).Finite) (g : G) :
    (g • (H : Set G)).Finite := by
  rw [← image_smul]; exact hH.image _

private lemma finite_rightCoset {H : Subgroup G} (hH : (H : Set G).Finite) (g : G) :
    (op g • (H : Set G)).Finite := by
  rw [← image_smul]; exact hH.image _

private lemma ncard_leftCoset (H : Subgroup G) (g : G) :
    (g • (H : Set G)).ncard = (H : Set G).ncard := by
  rw [← image_smul]; exact ncard_image_of_injective _ (MulAction.injective g)

private lemma ncard_pos_coe_subgroup {H : Subgroup G} (hH : (H : Set G).Finite) :
    0 < (H : Set G).ncard :=
  (ncard_pos hH).mpr ⟨1, H.one_mem⟩

private lemma inv_smul_mul_smul (S T : Set G) (a b : G) :
    (a • S)⁻¹ * (b • T) = S⁻¹ * ((a⁻¹ * b) • T) := by
  ext z
  simp only [mem_mul, mem_inv, mem_smul_set, smul_eq_mul]
  constructor
  · rintro ⟨u, ⟨s, hs, hus⟩, v, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨s⁻¹, by simpa using hs, (a⁻¹ * b) * t, ⟨t, ht, rfl⟩, ?_⟩
    have hu : u = s⁻¹ * a⁻¹ := inv_injective (by simpa [mul_inv_rev] using hus.symm)
    rw [hu]; group
  · rintro ⟨u, hu, _, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨(a * u⁻¹)⁻¹, ⟨u⁻¹, hu, (inv_inv _).symm⟩, b * t, ⟨t, ht, rfl⟩, by group⟩

/-- If `H ≤ G` is a finite subgroup and `A ⊆ a • H` satisfies `(3 / 5) * H.ncard < A.ncard`, then
`A⁻¹ * A = H` and `(A⁻¹ * A).ncard < (5 / 3) * A.ncard`. -/
theorem inv_mul_self_eq_and_ncard_lt_five_thirds_of_subset_leftCoset
    {H : Subgroup G} (hH : (H : Set G).Finite)
    {A : Set G} {a : G} (hA_sub : A ⊆ a • (H : Set G))
    (hA_gt : (3 / 5 : ℝ) * (H : Set G).ncard < A.ncard) :
    A⁻¹ * A = (H : Set G) ∧ ((A⁻¹ * A).ncard : ℝ) < (5 / 3 : ℝ) * A.ncard := by
  let X : Set G := a⁻¹ • A
  have hX_sub : X ⊆ (H : Set G) := by
    rintro _ ⟨x, hxA, rfl⟩
    obtain ⟨h, hhH, rfl⟩ := mem_smul_set.mp (hA_sub hxA)
    simpa [smul_eq_mul] using hhH
  have hX_card : X.ncard = A.ncard := by
    change (a⁻¹ • A).ncard = A.ncard
    rw [← image_smul]; exact ncard_image_of_injective A (MulAction.injective a⁻¹)
  have hH_pos : (0 : ℝ) < ((H : Set G).ncard : ℝ) :=
    Nat.cast_pos.mpr (ncard_pos_coe_subgroup hH)
  have hgt_real : ((H : Set G).ncard : ℝ) < ((X.ncard + X.ncard : ℕ) : ℝ) := by
    push_cast; rw [hX_card]; linarith
  have hXX : X⁻¹ * X = (H : Set G) :=
    Subgroup.inv_mul_eq_coe_of_ncard_lt_add hH hX_sub hX_sub (Nat.cast_lt.mp hgt_real)
  have hAA : A⁻¹ * A = (H : Set G) := by
    have haX : a • X = A := smul_inv_smul a A
    rw [← haX, inv_smul_mul_smul, inv_mul_cancel, one_smul, hXX]
  exact ⟨hAA, by rw [hAA]; linarith⟩

private lemma two_leftCosets_slice_decomp {H : Subgroup G} (hH : (H : Set G).Finite)
    {A : Set G} {a b : G} (hA_sub : A ⊆ a • (H : Set G) ∪ b • (H : Set G))
    (hA_gt : (9 / 5 : ℝ) * (H : Set G).ncard < A.ncard) :
    let X : Set G := (a⁻¹ • A) ∩ (H : Set G)
    let Y : Set G := (b⁻¹ • A) ∩ (H : Set G)
    A.Finite ∧ a⁻¹ * b ∉ H ∧ X ⊆ (H : Set G) ∧ Y ⊆ (H : Set G) ∧
      X.ncard + Y.ncard = A.ncard ∧
      9 * (H : Set G).ncard < 5 * (X.ncard + Y.ncard) ∧
      4 * (H : Set G).ncard ^ 2 < 5 * (X.ncard * Y.ncard) ∧
      A⁻¹ * A = (H : Set G) ∪ (X⁻¹ * ((a⁻¹ * b) • Y)) ∪ (Y⁻¹ * ((b⁻¹ * a) • X)) := by
  intro X Y
  have hA_fin : A.Finite :=
    ((finite_leftCoset hH a).union (finite_leftCoset hH b)).subset hA_sub
  have hH_pos : 0 < (H : Set G).ncard := ncard_pos_coe_subgroup hH
  have h95_nat : 9 * (H : Set G).ncard < 5 * A.ncard := by
    have h95_real : ((9 * (H : Set G).ncard : ℕ) : ℝ) < ((5 * A.ncard : ℕ) : ℝ) := by
      push_cast; linarith
    exact Nat.cast_lt.mp h95_real
  have hdisj_cosets : Disjoint (a • (H : Set G)) (b • (H : Set G)) := by
    by_contra hndisj
    obtain ⟨z, hza, hzb⟩ := not_disjoint_iff.mp hndisj
    have ha_eq : a • (H : Set G) = z • (H : Set G) :=
      (leftCoset_eq_iff H).mpr ((mem_leftCoset_iff a).mp hza)
    have hb_eq : b • (H : Set G) = z • (H : Set G) :=
      (leftCoset_eq_iff H).mpr ((mem_leftCoset_iff b).mp hzb)
    have hsub1 : A ⊆ a • (H : Set G) := by
      refine hA_sub.trans ?_; rw [hb_eq, ← ha_eq, union_self]
    have hle : A.ncard ≤ (H : Set G).ncard :=
      (ncard_le_ncard hsub1 (finite_leftCoset hH a)).trans_eq (ncard_leftCoset H a)
    omega
  have hab_notMem : a⁻¹ * b ∉ H := fun hab ↦
    hdisj_cosets.le_bot ⟨(mem_leftCoset_iff a).mpr hab, mem_own_leftCoset H.toSubmonoid b⟩
  have haX : a • X = A ∩ (a • (H : Set G)) := by
    ext z
    rw [mem_smul_set_iff_inv_smul_mem, mem_inter_iff, mem_inter_iff,
      mem_smul_set_iff_inv_smul_mem, mem_smul_set_iff_inv_smul_mem, inv_inv, smul_inv_smul]
  have hbY : b • Y = A ∩ (b • (H : Set G)) := by
    ext z
    rw [mem_smul_set_iff_inv_smul_mem, mem_inter_iff, mem_inter_iff,
      mem_smul_set_iff_inv_smul_mem, mem_smul_set_iff_inv_smul_mem, inv_inv, smul_inv_smul]
  have hA_eq : A = a • X ∪ b • Y := by
    rw [haX, hbY, ← inter_union_distrib_left]; exact (inter_eq_left.mpr hA_sub).symm
  have hX_sub : X ⊆ (H : Set G) := inter_subset_right
  have hY_sub : Y ⊆ (H : Set G) := inter_subset_right
  have hdisj_XY : Disjoint (a • X) (b • Y) :=
    hdisj_cosets.mono (smul_set_mono hX_sub) (smul_set_mono hY_sub)
  have haX_card : (a • X).ncard = X.ncard := by
    rw [← image_smul]; exact ncard_image_of_injective X (MulAction.injective a)
  have hbY_card : (b • Y).ncard = Y.ncard := by
    rw [← image_smul]; exact ncard_image_of_injective Y (MulAction.injective b)
  have hXY_card : X.ncard + Y.ncard = A.ncard := by
    rw [← haX_card, ← hbY_card,
      ← ncard_union_eq hdisj_XY (hA_fin.subset (haX ▸ inter_subset_left))
          (hA_fin.subset (hbY ▸ inter_subset_left)), ← hA_eq]
  have h95_XY : 9 * (H : Set G).ncard < 5 * (X.ncard + Y.ncard) := by omega
  have hX_le : X.ncard ≤ (H : Set G).ncard := ncard_le_ncard hX_sub hH
  have hY_le : Y.ncard ≤ (H : Set G).ncard := ncard_le_ncard hY_sub hH
  have hprod_gt : 4 * (H : Set G).ncard ^ 2 < 5 * (X.ncard * Y.ncard) := by
    have hZ : 4 * ((H : Set G).ncard : ℤ) ^ 2 < 5 * ((X.ncard : ℤ) * (Y.ncard : ℤ)) := by
      have hxle : (X.ncard : ℤ) ≤ (H : Set G).ncard := Int.ofNat_le.mpr hX_le
      have hyle : (Y.ncard : ℤ) ≤ (H : Set G).ncard := Int.ofNat_le.mpr hY_le
      have hsumZ : 9 * ((H : Set G).ncard : ℤ) < 5 * ((X.ncard : ℤ) + (Y.ncard : ℤ)) := by
        exact_mod_cast h95_XY
      have hposZ : (1 : ℤ) ≤ (H : Set G).ncard := Int.ofNat_le.mpr hH_pos
      have hid :
          5 * ((X.ncard : ℤ) * (Y.ncard : ℤ)) - 4 * ((H : Set G).ncard : ℤ) ^ 2 =
            ((H : Set G).ncard : ℤ) *
              (5 * ((X.ncard : ℤ) + (Y.ncard : ℤ)) - 9 * ((H : Set G).ncard : ℤ)) +
            5 * (((H : Set G).ncard : ℤ) - X.ncard) * (((H : Set G).ncard : ℤ) - Y.ncard) := by
        ring
      have hterm1 : 1 ≤ ((H : Set G).ncard : ℤ) *
          (5 * ((X.ncard : ℤ) + (Y.ncard : ℤ)) - 9 * ((H : Set G).ncard : ℤ)) := by
        simpa only [one_mul] using mul_le_mul hposZ (by omega) (by omega) (by omega)
      have hterm2 :
          0 ≤ 5 * (((H : Set G).ncard : ℤ) - X.ncard) * (((H : Set G).ncard : ℤ) - Y.ncard) :=
        mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
      linarith
    exact_mod_cast hZ
  have hXX : X⁻¹ * X = (H : Set G) :=
    Subgroup.inv_mul_eq_coe_of_ncard_lt_add hH hX_sub hX_sub (by omega)
  have hYY : Y⁻¹ * Y = (H : Set G) :=
    Subgroup.inv_mul_eq_coe_of_ncard_lt_add hH hY_sub hY_sub (by omega)
  have hAA :
      A⁻¹ * A = (H : Set G) ∪ (X⁻¹ * ((a⁻¹ * b) • Y)) ∪ (Y⁻¹ * ((b⁻¹ * a) • X)) := by
    conv_lhs => rw [hA_eq]
    rw [union_inv, union_mul, mul_union, mul_union, inv_smul_mul_smul, inv_smul_mul_smul,
      inv_smul_mul_smul, inv_smul_mul_smul, inv_mul_cancel, inv_mul_cancel, one_smul, one_smul,
      hXX, hYY]
    ext z; simp only [mem_union]; tauto
  exact ⟨hA_fin, hab_notMem, hX_sub, hY_sub, hXY_card, h95_XY, hprod_gt, hAA⟩

private lemma disjoint_coe_doubleCoset_of_notMem {H : Subgroup G} {g : G} (hg : g ∉ H) :
    Disjoint (H : Set G) (DoubleCoset.doubleCoset g (H : Set G) H) := by
  rw [disjoint_left]
  intro x hxH hxD
  obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hxD
  have heq : g = h₁⁻¹ * (h₁ * g * h₂) * h₂⁻¹ := by group
  exact hg (heq ▸ H.mul_mem (H.mul_mem (H.inv_mem hh₁) hxH) (H.inv_mem hh₂))

private lemma inv_mul_smul_subset_doubleCoset {H : Subgroup G} {X Y : Set G}
    (hX : X ⊆ (H : Set G)) (hY : Y ⊆ (H : Set G)) (g : G) :
    X⁻¹ * (g • Y) ⊆ DoubleCoset.doubleCoset g (H : Set G) H := by
  rintro _ ⟨u, hu, v, hv, rfl⟩
  dsimp only
  obtain ⟨y, hy, rfl⟩ := mem_smul_set.mp hv
  exact DoubleCoset.mem_doubleCoset.mpr
    ⟨u, H.inv_mem_iff.mp (hX (mem_inv.mp hu)), y, hY hy, by simp [smul_eq_mul, mul_assoc]⟩

private lemma doubleCoset_eq_leftCoset_of_mem_normalizer {H : Subgroup G} {g : G}
    (hgN : g ∈ Subgroup.normalizer (H : Set G)) :
    DoubleCoset.doubleCoset g (H : Set G) H = g • (H : Set G) := by
  refine Subset.antisymm ?_ ?_
  · intro x hx
    obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
    rw [mem_leftCoset_iff, SetLike.mem_coe]
    have hginv : g⁻¹ ∈ Subgroup.normalizer (H : Set G) :=
      (Subgroup.normalizer (H : Set G)).inv_mem hgN
    have hconj : g⁻¹ * h₁ * g ∈ H := by
      simpa using (Subgroup.mem_normalizer_iff.mp hginv h₁).mp hh₁
    have hrew : g⁻¹ * (h₁ * g * h₂) = (g⁻¹ * h₁ * g) * h₂ := by group
    exact hrew ▸ H.mul_mem hconj hh₂
  · rintro _ ⟨h, hh, rfl⟩
    exact DoubleCoset.mem_doubleCoset.mpr ⟨1, H.one_mem, h, hh, by simp [smul_eq_mul]⟩

private lemma inv_mul_smul_eq_doubleCoset_of_mem_normalizer {H : Subgroup G}
    (hH : (H : Set G).Finite) {X Y : Set G} (hX : X ⊆ (H : Set G)) (hY : Y ⊆ (H : Set G))
    (hgt : (H : Set G).ncard < X.ncard + Y.ncard) {g : G}
    (hgN : g ∈ Subgroup.normalizer (H : Set G)) :
    X⁻¹ * (g • Y) = DoubleCoset.doubleCoset g (H : Set G) H := by
  refine Subset.antisymm (inv_mul_smul_subset_doubleCoset hX hY g) ?_
  rw [doubleCoset_eq_leftCoset_of_mem_normalizer hgN]
  let Y' : Set G := (fun y ↦ g * y * g⁻¹) '' Y
  have hY'_sub : Y' ⊆ (H : Set G) := by
    rintro _ ⟨y, hy, rfl⟩
    exact (Subgroup.mem_normalizer_iff.mp hgN y).mp (hY hy)
  have hY'_card : Y'.ncard = Y.ncard :=
    ncard_image_of_injective Y (fun _ _ h ↦ mul_left_cancel (mul_right_cancel h))
  have hXY' : X⁻¹ * Y' = (H : Set G) :=
    Subgroup.inv_mul_eq_coe_of_ncard_lt_add hH hX hY'_sub (hY'_card.symm ▸ hgt)
  rintro _ ⟨h, hh, rfl⟩
  dsimp only
  have hh' : g * h * g⁻¹ ∈ (H : Set G) := (Subgroup.mem_normalizer_iff.mp hgN h).mp hh
  rw [← hXY'] at hh'
  obtain ⟨u, hu, _, ⟨y, hy, rfl⟩, huw⟩ := mem_mul.mp hh'
  have heq : u * (g • y) = g • h := by
    calc
      u * (g • y) = (u * (g * y * g⁻¹)) * g := by simp only [smul_eq_mul]; group
      _ = (g * h * g⁻¹) * g := by rw [huw]
      _ = g • h := by simp only [smul_eq_mul]; group
  exact heq ▸ mul_mem_mul hu (smul_mem_smul_set hy)

/-- If `H ≤ G` is a finite subgroup and `A ⊆ a • H ∪ b • H` with
`a⁻¹ * b ∈ Subgroup.normalizer (H : Set G)`, `(a⁻¹ * b) ^ 2 ∉ H`, and
`(9 / 5) * H.ncard < A.ncard`, then `(A⁻¹ * A).ncard < (5 / 3) * A.ncard` and `A⁻¹ * A` is the
pairwise disjoint union of `H`, `doubleCoset (a⁻¹ * b) H H`, and `doubleCoset (b⁻¹ * a) H H`, each
of cardinality `H.ncard`. -/
theorem ncard_inv_mul_self_lt_five_thirds_and_eq_union_doubleCoset_of_mem_normalizer
    {H : Subgroup G} (hH : (H : Set G).Finite)
    {A : Set G} {a b : G} (hA_sub : A ⊆ a • (H : Set G) ∪ b • (H : Set G))
    (hnorm : a⁻¹ * b ∈ Subgroup.normalizer (H : Set G))
    (hsq : (a⁻¹ * b) ^ 2 ∉ H)
    (hA_gt : (9 / 5 : ℝ) * (H : Set G).ncard < A.ncard) :
    ((A⁻¹ * A).ncard : ℝ) < (5 / 3 : ℝ) * A.ncard ∧
    A⁻¹ * A = (H : Set G) ∪ DoubleCoset.doubleCoset (a⁻¹ * b) (H : Set G) H ∪
      DoubleCoset.doubleCoset (b⁻¹ * a) (H : Set G) H ∧
    Disjoint (H : Set G) (DoubleCoset.doubleCoset (a⁻¹ * b) (H : Set G) H) ∧
    Disjoint (H : Set G) (DoubleCoset.doubleCoset (b⁻¹ * a) (H : Set G) H) ∧
    Disjoint (DoubleCoset.doubleCoset (a⁻¹ * b) (H : Set G) H)
      (DoubleCoset.doubleCoset (b⁻¹ * a) (H : Set G) H) ∧
    (DoubleCoset.doubleCoset (a⁻¹ * b) (H : Set G) H).ncard = (H : Set G).ncard ∧
    (DoubleCoset.doubleCoset (b⁻¹ * a) (H : Set G) H).ncard = (H : Set G).ncard := by
  obtain ⟨_, hab_notMem, hX_sub, hY_sub, _, h95_XY, _, hAA⟩ :=
    two_leftCosets_slice_decomp hH hA_sub hA_gt
  have hba_eq_inv : b⁻¹ * a = (a⁻¹ * b)⁻¹ := by group
  have hnorm_ba : b⁻¹ * a ∈ Subgroup.normalizer (H : Set G) :=
    hba_eq_inv ▸ (Subgroup.normalizer (H : Set G)).inv_mem hnorm
  have hba_notMem : b⁻¹ * a ∉ H :=
    hba_eq_inv ▸ fun h ↦ hab_notMem (H.inv_mem_iff.mp h)
  have hcross1 :=
    inv_mul_smul_eq_doubleCoset_of_mem_normalizer hH hX_sub hY_sub (by omega) hnorm
  have hcross2 :=
    inv_mul_smul_eq_doubleCoset_of_mem_normalizer hH hY_sub hX_sub (by omega) hnorm_ba
  have hAA_eq :
      A⁻¹ * A = (H : Set G) ∪ DoubleCoset.doubleCoset (a⁻¹ * b) (H : Set G) H ∪
        DoubleCoset.doubleCoset (b⁻¹ * a) (H : Set G) H := by
    rw [hAA, hcross1, hcross2]
  have hdisj1 := disjoint_coe_doubleCoset_of_notMem hab_notMem
  have hdisj2 := disjoint_coe_doubleCoset_of_notMem hba_notMem
  have hdisj12 :
      Disjoint (DoubleCoset.doubleCoset (a⁻¹ * b) (H : Set G) H)
        (DoubleCoset.doubleCoset (b⁻¹ * a) (H : Set G) H) := by
    rw [doubleCoset_eq_leftCoset_of_mem_normalizer hnorm,
      doubleCoset_eq_leftCoset_of_mem_normalizer hnorm_ba, disjoint_left]
    intro x hx1 hx2
    have hh1 : (a⁻¹ * b)⁻¹ * x ∈ H := (mem_leftCoset_iff (a⁻¹ * b)).mp hx1
    have hh2 : (b⁻¹ * a)⁻¹ * x ∈ H := (mem_leftCoset_iff (b⁻¹ * a)).mp hx2
    have hsq_eq : (a⁻¹ * b) ^ 2 = ((b⁻¹ * a)⁻¹ * x) * ((a⁻¹ * b)⁻¹ * x)⁻¹ := by
      rw [sq]; group
    exact hsq (hsq_eq ▸ H.mul_mem hh2 (H.inv_mem hh1))
  have hdc1_card :=
    (DoubleCoset.ncard_doubleCoset_eq_ncard_iff_mem_normalizer hH (a⁻¹ * b)).mpr hnorm
  have hdc2_card :=
    (DoubleCoset.ncard_doubleCoset_eq_ncard_iff_mem_normalizer hH (b⁻¹ * a)).mpr hnorm_ba
  have hfin1 := DoubleCoset.finite_doubleCoset hH (a⁻¹ * b)
  have hfin2 := DoubleCoset.finite_doubleCoset hH (b⁻¹ * a)
  have hQ_card : (A⁻¹ * A).ncard = 3 * (H : Set G).ncard := by
    rw [hAA_eq, ncard_union_eq (hdisj2.union_left hdisj12) (hH.union hfin1) hfin2,
      ncard_union_eq hdisj1 hH hfin1, hdc1_card, hdc2_card]; ring
  have hQ_lt : ((A⁻¹ * A).ncard : ℝ) < (5 / 3 : ℝ) * A.ncard := by
    rw [hQ_card]; push_cast; linarith
  exact ⟨hQ_lt, hAA_eq, hdisj1, hdisj2, hdisj12, hdc1_card, hdc2_card⟩

/-- Under the normalizer two-coset hypotheses `A ⊆ a • H ∪ b • H`, `a⁻¹ * b ∈ normalizer H`,
`(a⁻¹ * b) ^ 2 ∉ H`, and `(9 / 5) * H.ncard < A.ncard` for a finite subgroup `H ≤ G`, the quotient
set `A⁻¹ * A` has exact cardinality `3 * H.ncard`. -/
theorem ncard_inv_mul_self_eq_three_mul_of_mem_normalizer
    {H : Subgroup G} (hH : (H : Set G).Finite)
    {A : Set G} {a b : G} (hA_sub : A ⊆ a • (H : Set G) ∪ b • (H : Set G))
    (hnorm : a⁻¹ * b ∈ Subgroup.normalizer (H : Set G))
    (hsq : (a⁻¹ * b) ^ 2 ∉ H)
    (hA_gt : (9 / 5 : ℝ) * (H : Set G).ncard < A.ncard) :
    (A⁻¹ * A).ncard = 3 * (H : Set G).ncard := by
  obtain ⟨_, hAA_eq, hdisj1, hdisj2, hdisj12, hdc1, hdc2⟩ :=
    ncard_inv_mul_self_lt_five_thirds_and_eq_union_doubleCoset_of_mem_normalizer
      hH hA_sub hnorm hsq hA_gt
  have hfin1 := DoubleCoset.finite_doubleCoset hH (a⁻¹ * b)
  have hfin2 := DoubleCoset.finite_doubleCoset hH (b⁻¹ * a)
  rw [hAA_eq, ncard_union_eq (hdisj2.union_left hdisj12) (hH.union hfin1) hfin2,
    ncard_union_eq hdisj1 hH hfin1, hdc1, hdc2]; ring

/-! ### 2. Sufficiency of the self-inverse double-coset branch -/

private lemma mul_ncard_rightCoset_inter_leftCoset_eq {H : Subgroup G} (hH : (H : Set G).Finite)
    {g : G} {d : ℕ}
    (hdc : (DoubleCoset.doubleCoset g (H : Set G) H).ncard = (H : Set G).ncard * d) :
    d * ((op g • (H : Set G)) ∩ (g • (H : Set G))).ncard = (H : Set G).ncard := by
  have hprod_eq := DoubleCoset.ncard_doubleCoset_mul_ncard_rightCoset_inter_leftCoset hH g
  rw [hdc, sq] at hprod_eq
  refine Nat.eq_of_mul_eq_mul_left (ncard_pos_coe_subgroup hH) ?_
  calc
    (H : Set G).ncard * (d * ((op g • (H : Set G)) ∩ (g • (H : Set G))).ncard)
      = ((H : Set G).ncard * d) * ((op g • (H : Set G)) ∩ (g • (H : Set G))).ncard := by ring
    _ = (H : Set G).ncard * (H : Set G).ncard := hprod_eq

private lemma inv_mul_smul_eq_doubleCoset_of_ncard_eq_two_mul {H : Subgroup G}
    (hH : (H : Set G).Finite) {X Y : Set G} (hX : X ⊆ (H : Set G)) (hY : Y ⊆ (H : Set G))
    (hgt : 3 * (H : Set G).ncard < 2 * (X.ncard + Y.ncard)) {g : G}
    (hdc_card : (DoubleCoset.doubleCoset g (H : Set G) H).ncard = 2 * (H : Set G).ncard) :
    X⁻¹ * (g • Y) = DoubleCoset.doubleCoset g (H : Set G) H := by
  refine Subset.antisymm (inv_mul_smul_subset_doubleCoset hX hY g) fun z hz ↦ ?_
  let F : Set (G × G) := {xy ∈ (H : Set G) ×ˢ (H : Set G) | xy.1 * g * xy.2 = z}
  have hF_two : 2 * F.ncard = (H : Set G).ncard := by
    dsimp only [F]
    rw [DoubleCoset.ncard_mul_fiber_eq_ncard_rightCoset_inter_leftCoset hH hz]
    exact mul_ncard_rightCoset_inter_leftCoset_eq hH (hdc_card.trans (mul_comm _ _))
  have hF_fin : F.Finite := (hH.prod hH).subset fun _ h ↦ h.1
  let F₁ : Set (G × G) := {xy ∈ F | xy.1 ∈ (H : Set G) \ X⁻¹}
  let F₂ : Set (G × G) := {xy ∈ F | xy.2 ∈ (H : Set G) \ Y}
  have hinj1 : InjOn Prod.fst F₁ := by
    rintro ⟨u₁, y₁⟩ ⟨⟨_, hy₁⟩, _⟩ ⟨u₂, y₂⟩ ⟨⟨_, hy₂⟩, _⟩ hu
    dsimp only at hu hy₁ hy₂; subst hu
    exact Prod.ext rfl (mul_left_cancel (hy₁.trans hy₂.symm))
  have hinj2 : InjOn Prod.snd F₂ := by
    rintro ⟨u₁, y₁⟩ ⟨⟨_, hy₁⟩, _⟩ ⟨u₂, y₂⟩ ⟨⟨_, hy₂⟩, _⟩ hy
    dsimp only at hy hy₁ hy₂; subst hy
    have heq : u₁ * (g * y₁) = u₂ * (g * y₁) := by simpa [mul_assoc] using hy₁.trans hy₂.symm
    exact Prod.ext (mul_right_cancel heq) rfl
  have hF₁_le : F₁.ncard ≤ ((H : Set G) \ X⁻¹).ncard := by
    rw [← hinj1.ncard_image]
    exact ncard_le_ncard (by rintro _ ⟨xy, hxy, rfl⟩; exact hxy.2) hH.sdiff
  have hF₂_le : F₂.ncard ≤ ((H : Set G) \ Y).ncard := by
    rw [← hinj2.ncard_image]
    exact ncard_le_ncard (by rintro _ ⟨xy, hxy, rfl⟩; exact hxy.2) hH.sdiff
  have hXinv_sub : X⁻¹ ⊆ (H : Set G) := by
    simpa only [inv_coe_set] using inv_subset_inv.mpr hX
  have hXinv_card : X⁻¹.ncard = X.ncard := by
    rw [← image_inv_eq_inv]; exact ncard_image_of_injective X inv_injective
  have hsdiff_X := ncard_sdiff_add_ncard_of_subset hXinv_sub hH
  have hsdiff_Y := ncard_sdiff_add_ncard_of_subset hY hH
  have hmeet : (F ∩ (X⁻¹ ×ˢ Y)).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hF_sub : F ⊆ F₁ ∪ F₂ := by
      rintro ⟨u, y⟩ hFxy
      by_cases hu : u ∈ X⁻¹
      · by_cases hy : y ∈ Y
        · have hmem : (u, y) ∈ F ∩ (X⁻¹ ×ˢ Y) := ⟨hFxy, hu, hy⟩
          rw [hemp] at hmem; exact False.elim hmem
        · exact Or.inr ⟨hFxy, hFxy.1.2, hy⟩
      · exact Or.inl ⟨hFxy, hFxy.1.1, hu⟩
    have hF_le : F.ncard ≤ F₁.ncard + F₂.ncard :=
      (ncard_le_ncard hF_sub ((hF_fin.subset (sep_subset _ _)).union
        (hF_fin.subset (sep_subset _ _)))).trans (ncard_union_le F₁ F₂)
    omega
  obtain ⟨⟨u, y⟩, ⟨_, hprod_z⟩, hu, hy⟩ := hmeet
  dsimp only at hprod_z
  have hrew : u * (g • y) = z := by simpa [smul_eq_mul, mul_assoc] using hprod_z
  exact hrew ▸ mul_mem_mul hu (smul_mem_smul_set hy)

private lemma ncard_doubleCoset_inv (H : Subgroup G) (g : G) :
    (DoubleCoset.doubleCoset g⁻¹ (H : Set G) H).ncard =
      (DoubleCoset.doubleCoset g (H : Set G) H).ncard := by
  rw [← DoubleCoset.inv_doubleCoset_self, ← image_inv_eq_inv]
  exact ncard_image_of_injective _ inv_injective

/-- If `H ≤ G` is a finite subgroup and `A ⊆ a • H ∪ b • H` satisfies
`(doubleCoset (a⁻¹ * b) H H).ncard = 2 * H.ncard`,
`doubleCoset (a⁻¹ * b) H H = doubleCoset (b⁻¹ * a) H H`, and `(9 / 5) * H.ncard < A.ncard`, then
`(A⁻¹ * A).ncard < (5 / 3) * A.ncard` and `A⁻¹ * A` is the disjoint union of `H` and
`doubleCoset (a⁻¹ * b) H H`, of cardinality `3 * H.ncard`. -/
theorem ncard_inv_mul_self_lt_five_thirds_and_eq_union_selfInv_doubleCoset
    {H : Subgroup G} (hH : (H : Set G).Finite)
    {A : Set G} {a b : G} (hA_sub : A ⊆ a • (H : Set G) ∪ b • (H : Set G))
    (hdc_card : (DoubleCoset.doubleCoset (a⁻¹ * b) (H : Set G) H).ncard =
      2 * (H : Set G).ncard)
    (hdc_symm : DoubleCoset.doubleCoset (a⁻¹ * b) (H : Set G) H =
      DoubleCoset.doubleCoset (b⁻¹ * a) (H : Set G) H)
    (hA_gt : (9 / 5 : ℝ) * (H : Set G).ncard < A.ncard) :
    ((A⁻¹ * A).ncard : ℝ) < (5 / 3 : ℝ) * A.ncard ∧
    A⁻¹ * A = (H : Set G) ∪ DoubleCoset.doubleCoset (a⁻¹ * b) (H : Set G) H ∧
    Disjoint (H : Set G) (DoubleCoset.doubleCoset (a⁻¹ * b) (H : Set G) H) ∧
    (A⁻¹ * A).ncard = 3 * (H : Set G).ncard := by
  obtain ⟨_, hab_notMem, hX_sub, hY_sub, _, h95_XY, _, hAA⟩ :=
    two_leftCosets_slice_decomp hH hA_sub hA_gt
  have hcross1 :=
    inv_mul_smul_eq_doubleCoset_of_ncard_eq_two_mul hH hX_sub hY_sub (by omega) hdc_card
  have hcross2 :=
    inv_mul_smul_eq_doubleCoset_of_ncard_eq_two_mul hH hY_sub hX_sub (by omega)
      (hdc_symm ▸ hdc_card)
  have hAA_eq : A⁻¹ * A = (H : Set G) ∪ DoubleCoset.doubleCoset (a⁻¹ * b) (H : Set G) H := by
    rw [hAA, hcross1, hcross2, ← hdc_symm, union_assoc, union_self]
  have hdisj := disjoint_coe_doubleCoset_of_notMem hab_notMem
  have hQ_card : (A⁻¹ * A).ncard = 3 * (H : Set G).ncard := by
    rw [hAA_eq, ncard_union_eq hdisj hH (DoubleCoset.finite_doubleCoset hH (a⁻¹ * b)), hdc_card]
    ring
  have hQ_lt : ((A⁻¹ * A).ncard : ℝ) < (5 / 3 : ℝ) * A.ncard := by
    rw [hQ_card]; push_cast; linarith
  exact ⟨hQ_lt, hAA_eq, hdisj, hQ_card⟩

end Sufficiency

end Set

/-! ### 3. Dihedral disproofs and sharp repair of the two-coset criterion -/

namespace DihedralGroup

open _root_.DihedralGroup

private lemma not_exists_leftCoset_or_normalizer_two_cosets_of_le_three_mul_aux {n : ℕ}
    (h2 : (2 : ZMod n) ≠ 0) (h3 : (3 : ZMod n) ≠ 0)
    (h_no_branch_two_of_eq_two :
      ∀ (K : Subgroup (DihedralGroup n)) (x y : DihedralGroup n),
        (K : Set (DihedralGroup n)).Finite →
        (K : Set (DihedralGroup n)).ncard = 2 →
        (K : Set (DihedralGroup n)) ⊆ (selfInvQuotientSet n)⁻¹ * selfInvQuotientSet n →
        x⁻¹ * y ∈ Subgroup.normalizer (K : Set (DihedralGroup n)) →
        (x⁻¹ * y) ^ 2 ∈ K) :
    (reflectionSubgroup n : Set (DihedralGroup n)).Finite ∧
    selfInvQuotientSet n ⊆
      (1 : DihedralGroup n) • (reflectionSubgroup n : Set (DihedralGroup n)) ∪
        (sr 1 : DihedralGroup n) • (reflectionSubgroup n : Set (DihedralGroup n)) ∧
    (9 / 5 : ℝ) * (reflectionSubgroup n : Set (DihedralGroup n)).ncard <
      (selfInvQuotientSet n).ncard ∧
    ((selfInvQuotientSet n)⁻¹ * selfInvQuotientSet n).ncard ≤
      3 * (reflectionSubgroup n : Set (DihedralGroup n)).ncard ∧
    ((1 : DihedralGroup n)⁻¹ * sr 1) ^ 2 ∈ reflectionSubgroup n ∧
    (¬ ∃ (K : Subgroup (DihedralGroup n)) (x : DihedralGroup n),
      (K : Set (DihedralGroup n)).Finite ∧
        selfInvQuotientSet n ⊆ x • (K : Set (DihedralGroup n)) ∧
        (3 / 5 : ℝ) * (K : Set (DihedralGroup n)).ncard < (selfInvQuotientSet n).ncard) ∧
    (¬ ∃ (K : Subgroup (DihedralGroup n)) (x y : DihedralGroup n),
      (K : Set (DihedralGroup n)).Finite ∧
        (x⁻¹ * y) ^ 2 ∉ K ∧
        x⁻¹ * y ∈ Subgroup.normalizer (K : Set (DihedralGroup n)) ∧
        selfInvQuotientSet n ⊆
          x • (K : Set (DihedralGroup n)) ∪ y • (K : Set (DihedralGroup n)) ∧
        (9 / 5 : ℝ) * (K : Set (DihedralGroup n)).ncard < (selfInvQuotientSet n).ncard) := by
  refine ⟨finite_reflectionSubgroup n, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [one_smul, ← selfInvQuotientSet_eq_union_leftCoset]
  · rw [ncard_reflectionSubgroup, ncard_selfInvQuotientSet h2]; norm_num
  · rw [ncard_inv_mul_self_selfInvQuotientSet h2, ncard_reflectionSubgroup]
  · rw [inv_one, one_mul]; exact sr_one_sq_mem_reflectionSubgroup n
  · rintro ⟨K, x, hK_fin, hsub, hgt⟩
    exact not_exists_subgroup_coe_eq_inv_mul_self_selfInvQuotientSet h2 h3
      ⟨K, (Set.inv_mul_self_eq_and_ncard_lt_five_thirds_of_subset_leftCoset hK_fin hsub hgt).1.symm⟩
  · rintro ⟨K, x, y, hK_fin, hsq, hnorm, hsub, hgt⟩
    obtain ⟨_, hQ_eq, _, _, _, _, _⟩ :=
      Set.ncard_inv_mul_self_lt_five_thirds_and_eq_union_doubleCoset_of_mem_normalizer
        hK_fin hsub hnorm hsq hgt
    have hQ_three :=
      Set.ncard_inv_mul_self_eq_three_mul_of_mem_normalizer hK_fin hsub hnorm hsq hgt
    rw [ncard_inv_mul_self_selfInvQuotientSet h2] at hQ_three
    exact hsq (h_no_branch_two_of_eq_two K x y hK_fin (by omega)
      (hQ_eq ▸ Set.subset_union_left.trans Set.subset_union_left) hnorm)

/-- In the infinite dihedral group `DihedralGroup 0`, `selfInvQuotientSet 0` is contained in
`1 • reflectionSubgroup 0 ∪ (sr 1) • reflectionSubgroup 0` with
`(9 / 5) * (reflectionSubgroup 0).ncard < (selfInvQuotientSet 0).ncard`,
`((selfInvQuotientSet 0)⁻¹ * selfInvQuotientSet 0).ncard ≤ 3 * (reflectionSubgroup 0).ncard`, and
`(1⁻¹ * sr 1) ^ 2 ∈ reflectionSubgroup 0`, yet admits neither a finite subgroup `K` and element
`x` with `selfInvQuotientSet 0 ⊆ x • K` and `(3 / 5) * K.ncard < (selfInvQuotientSet 0).ncard` nor
a finite subgroup `K` and elements `x, y` with `(x⁻¹ * y) ^ 2 ∉ K`, `x⁻¹ * y ∈ K.normalizer`,
`selfInvQuotientSet 0 ⊆ x • K ∪ y • K`, and `(9 / 5) * K.ncard < (selfInvQuotientSet 0).ncard`.
-/
theorem not_exists_leftCoset_or_normalizer_two_cosets_of_le_three_mul_zero :
    (reflectionSubgroup 0 : Set (DihedralGroup 0)).Finite ∧
    selfInvQuotientSet 0 ⊆
      (1 : DihedralGroup 0) • (reflectionSubgroup 0 : Set (DihedralGroup 0)) ∪
        (sr 1 : DihedralGroup 0) • (reflectionSubgroup 0 : Set (DihedralGroup 0)) ∧
    (9 / 5 : ℝ) * (reflectionSubgroup 0 : Set (DihedralGroup 0)).ncard <
      (selfInvQuotientSet 0).ncard ∧
    ((selfInvQuotientSet 0)⁻¹ * selfInvQuotientSet 0).ncard ≤
      3 * (reflectionSubgroup 0 : Set (DihedralGroup 0)).ncard ∧
    ((1 : DihedralGroup 0)⁻¹ * sr 1) ^ 2 ∈ reflectionSubgroup 0 ∧
    (¬ ∃ (K : Subgroup (DihedralGroup 0)) (x : DihedralGroup 0),
      (K : Set (DihedralGroup 0)).Finite ∧
        selfInvQuotientSet 0 ⊆ x • (K : Set (DihedralGroup 0)) ∧
        (3 / 5 : ℝ) * (K : Set (DihedralGroup 0)).ncard < (selfInvQuotientSet 0).ncard) ∧
    (¬ ∃ (K : Subgroup (DihedralGroup 0)) (x y : DihedralGroup 0),
      (K : Set (DihedralGroup 0)).Finite ∧ (x⁻¹ * y) ^ 2 ∉ K ∧
        x⁻¹ * y ∈ Subgroup.normalizer (K : Set (DihedralGroup 0)) ∧
        selfInvQuotientSet 0 ⊆
          x • (K : Set (DihedralGroup 0)) ∪ y • (K : Set (DihedralGroup 0)) ∧
        (9 / 5 : ℝ) * (K : Set (DihedralGroup 0)).ncard < (selfInvQuotientSet 0).ncard) := by
  refine not_exists_leftCoset_or_normalizer_two_cosets_of_le_three_mul_aux
    (by decide) (by decide) ?_
  intro K x y hK_fin hK_two _ hn
  rw [normalizer_eq_self_of_ncard_eq_two_zero hK_fin hK_two] at hn
  exact K.pow_mem hn 2

/-- In the dihedral group `DihedralGroup 4` of order `8`, `selfInvQuotientSet 4` is contained in
`1 • reflectionSubgroup 4 ∪ (sr 1) • reflectionSubgroup 4` with
`(9 / 5) * (reflectionSubgroup 4).ncard < (selfInvQuotientSet 4).ncard`,
`((selfInvQuotientSet 4)⁻¹ * selfInvQuotientSet 4).ncard ≤ 3 * (reflectionSubgroup 4).ncard`, and
`(1⁻¹ * sr 1) ^ 2 ∈ reflectionSubgroup 4`, yet admits neither a finite subgroup `K` and element
`x` with `selfInvQuotientSet 4 ⊆ x • K` and `(3 / 5) * K.ncard < (selfInvQuotientSet 4).ncard` nor
a finite subgroup `K` and elements `x, y` with `(x⁻¹ * y) ^ 2 ∉ K`, `x⁻¹ * y ∈ K.normalizer`,
`selfInvQuotientSet 4 ⊆ x • K ∪ y • K`, and `(9 / 5) * K.ncard < (selfInvQuotientSet 4).ncard`.
-/
theorem not_exists_leftCoset_or_normalizer_two_cosets_of_le_three_mul_four :
    (reflectionSubgroup 4 : Set (DihedralGroup 4)).Finite ∧
    selfInvQuotientSet 4 ⊆
      (1 : DihedralGroup 4) • (reflectionSubgroup 4 : Set (DihedralGroup 4)) ∪
        (sr 1 : DihedralGroup 4) • (reflectionSubgroup 4 : Set (DihedralGroup 4)) ∧
    (9 / 5 : ℝ) * (reflectionSubgroup 4 : Set (DihedralGroup 4)).ncard <
      (selfInvQuotientSet 4).ncard ∧
    ((selfInvQuotientSet 4)⁻¹ * selfInvQuotientSet 4).ncard ≤
      3 * (reflectionSubgroup 4 : Set (DihedralGroup 4)).ncard ∧
    ((1 : DihedralGroup 4)⁻¹ * sr 1) ^ 2 ∈ reflectionSubgroup 4 ∧
    (¬ ∃ (K : Subgroup (DihedralGroup 4)) (x : DihedralGroup 4),
      (K : Set (DihedralGroup 4)).Finite ∧
        selfInvQuotientSet 4 ⊆ x • (K : Set (DihedralGroup 4)) ∧
        (3 / 5 : ℝ) * (K : Set (DihedralGroup 4)).ncard < (selfInvQuotientSet 4).ncard) ∧
    (¬ ∃ (K : Subgroup (DihedralGroup 4)) (x y : DihedralGroup 4),
      (K : Set (DihedralGroup 4)).Finite ∧ (x⁻¹ * y) ^ 2 ∉ K ∧
        x⁻¹ * y ∈ Subgroup.normalizer (K : Set (DihedralGroup 4)) ∧
        selfInvQuotientSet 4 ⊆
          x • (K : Set (DihedralGroup 4)) ∪ y • (K : Set (DihedralGroup 4)) ∧
        (9 / 5 : ℝ) * (K : Set (DihedralGroup 4)).ncard < (selfInvQuotientSet 4).ncard) := by
  refine not_exists_leftCoset_or_normalizer_two_cosets_of_le_three_mul_aux
    (by decide) (by decide) ?_
  intro K x y _ hK_two hK_sub_Q hnorm
  exact sq_mem_of_ncard_eq_two_of_subset_selfInvQuotientSet_four hK_two hK_sub_Q hnorm

end DihedralGroup

namespace Set

open _root_.Set

section TwoCosetClassification

variable {G : Type*} [Group G]

private lemma mul_ncard_mul_le_ncard_inv_mul_smul_mul {H : Subgroup G} (hH : (H : Set G).Finite)
    {X Y : Set G} (hX : X ⊆ (H : Set G)) (hY : Y ⊆ (H : Set G)) {g : G} {d : ℕ}
    (hdc : (DoubleCoset.doubleCoset g (H : Set G) H).ncard = (H : Set G).ncard * d) :
    d * (X.ncard * Y.ncard) ≤ (X⁻¹ * (g • Y)).ncard * (H : Set G).ncard := by
  classical
  have hXinv_sub : X⁻¹ ⊆ (H : Set G) := by
    simpa only [inv_coe_set] using inv_subset_inv.mpr hX
  have hP_sub_dc := inv_mul_smul_subset_doubleCoset hX hY g
  let U : Finset G := (hH.subset hXinv_sub).toFinset
  let V : Finset G := (hH.subset hY).toFinset
  let P : Finset G := ((DoubleCoset.finite_doubleCoset hH g).subset hP_sub_dc).toFinset
  have hmaps : ∀ xy ∈ U ×ˢ V, xy.1 * g * xy.2 ∈ P := by
    rintro ⟨u, y⟩ hxy
    simp only [U, V, P, Finset.mem_product, Finite.mem_toFinset] at hxy ⊢
    have hprod : u * (g • y) = u * g * y := by simp [smul_eq_mul, mul_assoc]
    exact hprod ▸ mul_mem_mul hxy.1 (smul_mem_smul_set hxy.2)
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  have hU_card : #U = X.ncard := by
    rw [← ncard_coe_finset, Finite.coe_toFinset, ← image_inv_eq_inv]
    exact ncard_image_of_injective X inv_injective
  have hV_card : #V = Y.ncard := by rw [← ncard_coe_finset, Finite.coe_toFinset]
  have hP_card : #P = (X⁻¹ * (g • Y)).ncard := by rw [← ncard_coe_finset, Finite.coe_toFinset]
  have hle_fiber : ∀ z ∈ P,
      #((U ×ˢ V).filter fun xy ↦ xy.1 * g * xy.2 = z) ≤
        ((op g • (H : Set G)) ∩ (g • (H : Set G))).ncard := by
    intro z hz
    have hz_dc : z ∈ DoubleCoset.doubleCoset g (H : Set G) H :=
      hP_sub_dc ((Finite.mem_toFinset _).mp hz)
    rw [← DoubleCoset.ncard_mul_fiber_eq_ncard_rightCoset_inter_leftCoset hH hz_dc,
      ← ncard_coe_finset]
    refine ncard_le_ncard ?_ ((hH.prod hH).subset fun _ h ↦ h.1)
    rintro ⟨u, y⟩ hxy
    simp only [U, V, Finset.coe_filter, Finset.mem_product, Finite.mem_toFinset,
      mem_ofPred_eq] at hxy
    exact ⟨⟨hXinv_sub hxy.1.1, hY hxy.1.2⟩, hxy.2⟩
  have hXY_le :
      X.ncard * Y.ncard ≤
        (X⁻¹ * (g • Y)).ncard * ((op g • (H : Set G)) ∩ (g • (H : Set G))).ncard := by
    rw [← hU_card, ← hV_card, ← Finset.card_product, hsum, ← hP_card]
    exact (Finset.sum_le_sum hle_fiber).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
  calc
    d * (X.ncard * Y.ncard)
      ≤ d * ((X⁻¹ * (g • Y)).ncard *
          ((op g • (H : Set G)) ∩ (g • (H : Set G))).ncard) :=
        Nat.mul_le_mul_left d hXY_le
    _ = (X⁻¹ * (g • Y)).ncard *
          (d * ((op g • (H : Set G)) ∩ (g • (H : Set G))).ncard) := by ring
    _ = (X⁻¹ * (g • Y)).ncard * (H : Set G).ncard := by
        rw [mul_ncard_rightCoset_inter_leftCoset_eq hH hdc]

/-- Three-way structural classification for dense subsets of two left cosets: if `H ≤ G` is a
finite subgroup and `A ⊆ a • H ∪ b • H` satisfies `(9 / 5) * H.ncard < A.ncard` and
`(A⁻¹ * A).ncard ≤ 3 * H.ncard`, then one of the following holds:
1. `a⁻¹ * b ∈ Subgroup.normalizer (H : Set G)`, `(a⁻¹ * b) ^ 2 ∈ H`, and `A` is densely contained
   in a single left coset `x • F` of a finite subgroup `F ≤ G` with `(3 / 5) * F.ncard < A.ncard`;
2. `a⁻¹ * b ∈ Subgroup.normalizer (H : Set G)` and `(a⁻¹ * b) ^ 2 ∉ H`; or
3. `a⁻¹ * b ∉ Subgroup.normalizer (H : Set G)`,
   `(doubleCoset (a⁻¹ * b) H H).ncard = 2 * H.ncard`, and
   `doubleCoset (a⁻¹ * b) H H = doubleCoset (b⁻¹ * a) H H`. -/
theorem subset_two_leftCosets_trichotomy_of_ncard_inv_mul_self_le_three_mul
    {H : Subgroup G} (hH : (H : Set G).Finite)
    {A : Set G} {a b : G} (hA_sub : A ⊆ a • (H : Set G) ∪ b • (H : Set G))
    (hA_gt : (9 / 5 : ℝ) * (H : Set G).ncard < A.ncard)
    (hQ_le : (A⁻¹ * A).ncard ≤ 3 * (H : Set G).ncard) :
    (a⁻¹ * b ∈ Subgroup.normalizer (H : Set G) ∧ (a⁻¹ * b) ^ 2 ∈ H ∧
      ∃ (F : Subgroup G) (x : G), (F : Set G).Finite ∧ A ⊆ x • (F : Set G) ∧
        (3 / 5 : ℝ) * (F : Set G).ncard < A.ncard) ∨
    (a⁻¹ * b ∈ Subgroup.normalizer (H : Set G) ∧ (a⁻¹ * b) ^ 2 ∉ H) ∨
    (a⁻¹ * b ∉ Subgroup.normalizer (H : Set G) ∧
      (DoubleCoset.doubleCoset (a⁻¹ * b) (H : Set G) H).ncard = 2 * (H : Set G).ncard ∧
      DoubleCoset.doubleCoset (a⁻¹ * b) (H : Set G) H =
        DoubleCoset.doubleCoset (b⁻¹ * a) (H : Set G) H) := by
  obtain ⟨hA_fin, hab_notMem, hX_sub, hY_sub, _, h95_XY, hprod_gt, hAA⟩ :=
    two_leftCosets_slice_decomp hH hA_sub hA_gt
  have hH_pos : 0 < (H : Set G).ncard := ncard_pos_coe_subgroup hH
  by_cases hgN : a⁻¹ * b ∈ Subgroup.normalizer (H : Set G)
  · by_cases hgsq : (a⁻¹ * b) ^ 2 ∈ H
    · left
      refine ⟨hgN, hgsq, Subgroup.unionLeftCosetSubgroup H hgN hgsq, a,
        Subgroup.finite_unionLeftCosetSubgroup hH, ?_, ?_⟩
      · refine hA_sub.trans ?_
        rw [Subgroup.coe_unionLeftCosetSubgroup, smul_set_union, smul_smul, mul_inv_cancel_left]
      · rw [Subgroup.ncard_unionLeftCosetSubgroup hH hab_notMem]
        have hH_pos_real : (0 : ℝ) < ((H : Set G).ncard : ℝ) := Nat.cast_pos.mpr hH_pos
        push_cast; linarith
    · exact Or.inr (Or.inl ⟨hgN, hgsq⟩)
  · right; right
    obtain ⟨d, hd⟩ := DoubleCoset.ncard_dvd_ncard_doubleCoset hH (a⁻¹ * b)
    have hfin_dc1 := DoubleCoset.finite_doubleCoset hH (a⁻¹ * b)
    have hdc1_pos : 0 < (DoubleCoset.doubleCoset (a⁻¹ * b) (H : Set G) H).ncard :=
      (ncard_pos hfin_dc1).mpr ⟨a⁻¹ * b, DoubleCoset.mem_doubleCoset_self H H (a⁻¹ * b)⟩
    have hd_ne_zero : d ≠ 0 := by rintro rfl; rw [mul_zero] at hd; exact Nat.ne_of_gt hdc1_pos hd
    have hd_ne_one : d ≠ 1 := by
      rintro rfl; rw [mul_one] at hd
      exact hgN ((DoubleCoset.ncard_doubleCoset_eq_ncard_iff_mem_normalizer hH (a⁻¹ * b)).mp hd)
    let X : Set G := (a⁻¹ • A) ∩ (H : Set G)
    let Y : Set G := (b⁻¹ • A) ∩ (H : Set G)
    have hmul_le := mul_ncard_mul_le_ncard_inv_mul_smul_mul hH hX_sub hY_sub hd
    have hP_sub_dc := inv_mul_smul_subset_doubleCoset hX_sub hY_sub (a⁻¹ * b)
    have hdisj_HP : Disjoint (H : Set G) (X⁻¹ * ((a⁻¹ * b) • Y)) :=
      (disjoint_coe_doubleCoset_of_notMem hab_notMem).mono_right hP_sub_dc
    have hHP_sub_Q : (H : Set G) ∪ (X⁻¹ * ((a⁻¹ * b) • Y)) ⊆ A⁻¹ * A := hAA ▸ subset_union_left
    have hHP_le :
        (H : Set G).ncard + (X⁻¹ * ((a⁻¹ * b) • Y)).ncard ≤ 3 * (H : Set G).ncard := by
      rw [← ncard_union_eq hdisj_HP hH (hfin_dc1.subset hP_sub_dc)]
      exact (ncard_le_ncard hHP_sub_Q (hA_fin.inv.mul hA_fin)).trans hQ_le
    have hP_le : (X⁻¹ * ((a⁻¹ * b) • Y)).ncard ≤ 2 * (H : Set G).ncard := by omega
    have hd_lt_three : d < 3 := by
      by_contra hd3
      have hgt12 :
          12 * (H : Set G).ncard ^ 2 <
            5 * ((X⁻¹ * ((a⁻¹ * b) • Y)).ncard * (H : Set G).ncard) :=
        calc
          12 * (H : Set G).ncard ^ 2 = 3 * (4 * (H : Set G).ncard ^ 2) := by ring
          _ < 3 * (5 * (X.ncard * Y.ncard)) := Nat.mul_lt_mul_of_pos_left hprod_gt (by decide)
          _ = 5 * (3 * (X.ncard * Y.ncard)) := by ring
          _ ≤ 5 * (d * (X.ncard * Y.ncard)) :=
              Nat.mul_le_mul_left 5 (Nat.mul_le_mul_right _ (by omega))
          _ ≤ 5 * ((X⁻¹ * ((a⁻¹ * b) • Y)).ncard * (H : Set G).ncard) :=
              Nat.mul_le_mul_left 5 hmul_le
      have hle10 :
          5 * ((X⁻¹ * ((a⁻¹ * b) • Y)).ncard * (H : Set G).ncard) ≤ 10 * (H : Set G).ncard ^ 2 :=
        (Nat.mul_le_mul_left 5 (Nat.mul_le_mul_right _ hP_le)).trans_eq (by ring)
      have hsq_pos : 0 < (H : Set G).ncard ^ 2 := Nat.pow_pos hH_pos
      omega
    have hdc1_two :
        (DoubleCoset.doubleCoset (a⁻¹ * b) (H : Set G) H).ncard = 2 * (H : Set G).ncard := by
      have hd_eq_two : d = 2 := by omega
      rw [hd, hd_eq_two, mul_comm]
    have hba_eq_inv : b⁻¹ * a = (a⁻¹ * b)⁻¹ := by group
    have hdc2_two :
        (DoubleCoset.doubleCoset (b⁻¹ * a) (H : Set G) H).ncard = 2 * (H : Set G).ncard := by
      rw [hba_eq_inv, ncard_doubleCoset_inv, hdc1_two]
    have hcross1 :=
      inv_mul_smul_eq_doubleCoset_of_ncard_eq_two_mul hH hX_sub hY_sub (by omega) hdc1_two
    have hcross2 :=
      inv_mul_smul_eq_doubleCoset_of_ncard_eq_two_mul hH hY_sub hX_sub (by omega) hdc2_two
    have hAA_dc :
        A⁻¹ * A = (H : Set G) ∪ DoubleCoset.doubleCoset (a⁻¹ * b) (H : Set G) H ∪
          DoubleCoset.doubleCoset (b⁻¹ * a) (H : Set G) H := by rw [hAA, hcross1, hcross2]
    refine ⟨hgN, hdc1_two, ?_⟩
    by_cases hdisj12 :
        Disjoint (DoubleCoset.doubleCoset (a⁻¹ * b) (H : Set G) H)
          (DoubleCoset.doubleCoset (b⁻¹ * a) (H : Set G) H)
    · exfalso
      have hba_notMem : b⁻¹ * a ∉ H := hba_eq_inv ▸ fun h ↦ hab_notMem (H.inv_mem_iff.mp h)
      have hdisj1 := disjoint_coe_doubleCoset_of_notMem hab_notMem
      have hdisj2 := disjoint_coe_doubleCoset_of_notMem hba_notMem
      have hfin_dc2 := DoubleCoset.finite_doubleCoset hH (b⁻¹ * a)
      have hQ_five : (A⁻¹ * A).ncard = 5 * (H : Set G).ncard := by
        rw [hAA_dc, ncard_union_eq (hdisj2.union_left hdisj12) (hH.union hfin_dc1) hfin_dc2,
          ncard_union_eq hdisj1 hH hfin_dc1, hdc1_two, hdc2_two]; ring
      omega
    · obtain ⟨z, hz1, hz2⟩ := not_disjoint_iff.mp hdisj12
      exact (DoubleCoset.doubleCoset_eq_of_mem hz1).symm.trans
        (DoubleCoset.doubleCoset_eq_of_mem hz2)

/-- Two-branch corollary of `subset_two_leftCosets_trichotomy_of_ncard_inv_mul_self_le_three_mul`:
when a self-inverse double coset `doubleCoset (a⁻¹ * b) H H = doubleCoset (b⁻¹ * a) H H` of
cardinality `2 * H.ncard` is excluded, `a⁻¹ * b` normalizes `H`, and `A` satisfies the single-coset
or normalizer two-coset branch according to whether `(a⁻¹ * b) ^ 2 ∈ H` or `(a⁻¹ * b) ^ 2 ∉ H`. -/
theorem subset_two_leftCosets_dichotomy_of_not_selfInv_doubleCoset
    {H : Subgroup G} (hH : (H : Set G).Finite)
    {A : Set G} {a b : G} (hA_sub : A ⊆ a • (H : Set G) ∪ b • (H : Set G))
    (hA_gt : (9 / 5 : ℝ) * (H : Set G).ncard < A.ncard)
    (hQ_le : (A⁻¹ * A).ncard ≤ 3 * (H : Set G).ncard)
    (h_no_selfInv :
      ¬ ((DoubleCoset.doubleCoset (a⁻¹ * b) (H : Set G) H).ncard = 2 * (H : Set G).ncard ∧
        DoubleCoset.doubleCoset (a⁻¹ * b) (H : Set G) H =
          DoubleCoset.doubleCoset (b⁻¹ * a) (H : Set G) H)) :
    a⁻¹ * b ∈ Subgroup.normalizer (H : Set G) ∧
    ((a⁻¹ * b) ^ 2 ∈ H →
      ∃ (F : Subgroup G) (x : G), (F : Set G).Finite ∧ A ⊆ x • (F : Set G) ∧
        (3 / 5 : ℝ) * (F : Set G).ncard < A.ncard) ∧
    ((a⁻¹ * b) ^ 2 ∉ H →
      ∃ (F : Subgroup G) (x y : G), (F : Set G).Finite ∧ (x⁻¹ * y) ^ 2 ∉ F ∧
        x⁻¹ * y ∈ Subgroup.normalizer (F : Set G) ∧
        A ⊆ x • (F : Set G) ∪ y • (F : Set G) ∧
        (9 / 5 : ℝ) * (F : Set G).ncard < A.ncard) := by
  rcases subset_two_leftCosets_trichotomy_of_ncard_inv_mul_self_le_three_mul
      hH hA_sub hA_gt hQ_le with ⟨hgN, hsq, hbranch1⟩ | ⟨hgN, hnsq⟩ | ⟨_, hdc_card, hdc_symm⟩
  · exact ⟨hgN, fun _ ↦ hbranch1, fun hnsq ↦ False.elim (hnsq hsq)⟩
  · exact ⟨hgN, fun hsq ↦ False.elim (hnsq hsq),
      fun _ ↦ ⟨H, a, b, hH, hnsq, hgN, hA_sub, hA_gt⟩⟩
  · exact False.elim (h_no_selfInv ⟨hdc_card, hdc_symm⟩)

end TwoCosetClassification

/-! ### 4. Sharpness of the 5/3 threshold and nonabelian three-coset witness -/

section ThresholdSharpness

variable {G : Type*} [Group G]

private lemma inv_zpow_smul_mul_zpow_smul_of_mem_normalizer {H : Subgroup G} {g : G}
    (hgN : g ∈ Subgroup.normalizer (H : Set G)) (j k : ℤ) :
    ((g ^ j) • (H : Set G))⁻¹ * ((g ^ k) • (H : Set G)) =
      (g ^ (k - j)) • (H : Set G) := by
  rw [inv_smul_mul_smul, ← zpow_neg, ← zpow_add, neg_add_eq_sub]
  have hgkj : g ^ (k - j) ∈ Subgroup.normalizer (H : Set G) :=
    (Subgroup.normalizer (H : Set G)).zpow_mem hgN (k - j)
  rw [← doubleCoset_eq_leftCoset_of_mem_normalizer hgkj, DoubleCoset.doubleCoset, inv_coe_set,
    ← mul_assoc, ← mul_assoc, coe_mul_coe]

private lemma disjoint_zpow_leftCosets_of_pow_notMem {H : Subgroup G} {g : G}
    (hg_pow : ∀ i ∈ ({1, 2, 3, 4} : Set ℕ), g ^ i ∉ H) {j k : ℤ}
    (hjk : j < k) (hkj_le : k - j ≤ 4) :
    Disjoint ((g ^ j) • (H : Set G)) ((g ^ k) • (H : Set G)) := by
  rw [disjoint_left]
  intro x hxj hxk
  have h1 : (g ^ j)⁻¹ * x ∈ H := (mem_leftCoset_iff (g ^ j)).mp hxj
  have h2 : (g ^ k)⁻¹ * x ∈ H := (mem_leftCoset_iff (g ^ k)).mp hxk
  have hdiff_mem : g ^ (k - j) ∈ H := by
    have hrew : g ^ (k - j) = ((g ^ j)⁻¹ * x) * ((g ^ k)⁻¹ * x)⁻¹ := by
      rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel_right, ← zpow_neg, ← zpow_add,
        sub_eq_add_neg, add_comm]
    exact hrew ▸ H.mul_mem h1 (H.inv_mem h2)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k - j = (m : ℤ) := Int.eq_ofNat_of_zero_le (by omega)
  have hm_mem : m ∈ ({1, 2, 3, 4} : Set ℕ) := by
    simp only [mem_insert_iff, mem_singleton_iff]; omega
  rw [hm, zpow_natCast] at hdiff_mem
  exact hg_pow m hm_mem hdiff_mem

/-- Sharpness of the `5 / 3` quotient-set threshold: for any finite subgroup `H ≤ G` and normalizer
element `g ∈ Subgroup.normalizer (H : Set G)` satisfying `g ^ i ∉ H` for `i ∈ {1, 2, 3, 4}`, the
three-coset union `A = g⁻¹ • H ∪ H ∪ MulOpposite.op g • H` is finite of cardinality `3 * H.ncard`,
satisfies `(A⁻¹ * A).ncard = 5 * H.ncard` and `((A⁻¹ * A).ncard : ℝ) = (5 / 3) * A.ncard`, and
satisfies none of the three structural branches for `(A⁻¹ * A).ncard < (5 / 3) * A.ncard`. -/
theorem ncard_inv_mul_self_eq_five_thirds_of_three_cosets
    {H : Subgroup G} (hH : (H : Set G).Finite)
    {g : G} (hgN : g ∈ Subgroup.normalizer (H : Set G))
    (hg_pow : ∀ i ∈ ({1, 2, 3, 4} : Set ℕ), g ^ i ∉ H) :
    let A : Set G := g⁻¹ • (H : Set G) ∪ (H : Set G) ∪ op g • (H : Set G)
    A.Finite ∧ A.ncard = 3 * (H : Set G).ncard ∧ (A⁻¹ * A).ncard = 5 * (H : Set G).ncard ∧
    ((A⁻¹ * A).ncard : ℝ) = (5 / 3 : ℝ) * A.ncard ∧
    (¬ ∃ (K : Subgroup G) (x : G),
      (K : Set G).Finite ∧ A ⊆ x • (K : Set G) ∧ (3 / 5 : ℝ) * (K : Set G).ncard < A.ncard) ∧
    (¬ ∃ (K : Subgroup G) (x y : G),
      (K : Set G).Finite ∧ (x⁻¹ * y) ^ 2 ∉ K ∧ x⁻¹ * y ∈ Subgroup.normalizer (K : Set G) ∧
        A ⊆ x • (K : Set G) ∪ y • (K : Set G) ∧ (9 / 5 : ℝ) * (K : Set G).ncard < A.ncard) ∧
    (¬ ∃ (K : Subgroup G) (x y : G),
      (K : Set G).Finite ∧ A ⊆ x • (K : Set G) ∪ y • (K : Set G) ∧
        (DoubleCoset.doubleCoset (x⁻¹ * y) (K : Set G) K).ncard = 2 * (K : Set G).ncard ∧
        DoubleCoset.doubleCoset (x⁻¹ * y) (K : Set G) K =
          DoubleCoset.doubleCoset (y⁻¹ * x) (K : Set G) K ∧
        (9 / 5 : ℝ) * (K : Set G).ncard < A.ncard) := by
  intro A
  let C : ℤ → Set G := fun k ↦ (g ^ k) • (H : Set G)
  have hC_fin : ∀ k : ℤ, (C k).Finite := fun k ↦ finite_leftCoset hH (g ^ k)
  have hC_card : ∀ k : ℤ, (C k).ncard = (H : Set G).ncard := fun k ↦ ncard_leftCoset H (g ^ k)
  have hop_eq : op g • (H : Set G) = C 1 := by
    rw [← Subgroup.mem_normalizer_iff_leftCoset_eq_rightCoset.mp hgN]; simp [C]
  have hA_C : A = C (-1) ∪ C 0 ∪ C 1 := by
    change g⁻¹ • (H : Set G) ∪ (H : Set G) ∪ op g • (H : Set G) = C (-1) ∪ C 0 ∪ C 1
    rw [hop_eq]; simp [C]
  have hdisj_lt : ∀ {j k : ℤ}, j < k → k - j ≤ 4 → Disjoint (C j) (C k) :=
    fun hjk hle ↦ disjoint_zpow_leftCosets_of_pow_notMem hg_pow hjk hle
  have hA_fin : A.Finite := ((finite_leftCoset hH g⁻¹).union hH).union (finite_rightCoset hH g)
  have hA_card : A.ncard = 3 * (H : Set G).ncard := by
    have hd1 : Disjoint (C (-1)) (C 0) := hdisj_lt (by omega) (by omega)
    have hd2 : Disjoint (C (-1) ∪ C 0) (C 1) :=
      (hdisj_lt (by omega) (by omega)).union_left (hdisj_lt (by omega) (by omega))
    rw [hA_C, ncard_union_eq hd2 ((hC_fin (-1)).union (hC_fin 0)) (hC_fin 1),
      ncard_union_eq hd1 (hC_fin (-1)) (hC_fin 0), hC_card, hC_card, hC_card]; ring
  have hC_mul : ∀ j k : ℤ, (C j)⁻¹ * (C k) = C (k - j) :=
    inv_zpow_smul_mul_zpow_smul_of_mem_normalizer hgN
  have hQ_C : A⁻¹ * A = C (-2) ∪ C (-1) ∪ C 0 ∪ C 1 ∪ C 2 := by
    rw [hA_C, union_inv, union_inv, union_mul, union_mul]
    simp only [mul_union, hC_mul]; norm_num
    ext x; simp only [mem_union]; tauto
  have hQ_card : (A⁻¹ * A).ncard = 5 * (H : Set G).ncard := by
    have hd_m2_m1 : Disjoint (C (-2)) (C (-1)) := hdisj_lt (by omega) (by omega)
    have hd_0 : Disjoint (C (-2) ∪ C (-1)) (C 0) :=
      (hdisj_lt (by omega) (by omega)).union_left (hdisj_lt (by omega) (by omega))
    have hd_1 : Disjoint (C (-2) ∪ C (-1) ∪ C 0) (C 1) :=
      ((hdisj_lt (by omega) (by omega)).union_left (hdisj_lt (by omega) (by omega))).union_left
        (hdisj_lt (by omega) (by omega))
    have hd_2 : Disjoint (C (-2) ∪ C (-1) ∪ C 0 ∪ C 1) (C 2) :=
      (((hdisj_lt (by omega) (by omega)).union_left (hdisj_lt (by omega) (by omega))).union_left
        (hdisj_lt (by omega) (by omega))).union_left (hdisj_lt (by omega) (by omega))
    have hf2 := (hC_fin (-2)).union (hC_fin (-1))
    have hf3 := hf2.union (hC_fin 0)
    have hf4 := hf3.union (hC_fin 1)
    rw [hQ_C, ncard_union_eq hd_2 hf4 (hC_fin 2), ncard_union_eq hd_1 hf3 (hC_fin 1),
      ncard_union_eq hd_0 hf2 (hC_fin 0), ncard_union_eq hd_m2_m1 (hC_fin (-2)) (hC_fin (-1)),
      hC_card, hC_card, hC_card, hC_card, hC_card]; ring
  have hQ_ratio : ((A⁻¹ * A).ncard : ℝ) = (5 / 3 : ℝ) * A.ncard := by
    rw [hQ_card, hA_card]; push_cast; ring
  refine ⟨hA_fin, hA_card, hQ_card, hQ_ratio, ?_, ?_, ?_⟩
  · rintro ⟨K, x, hK_fin, hsub, hgt⟩
    linarith [(inv_mul_self_eq_and_ncard_lt_five_thirds_of_subset_leftCoset hK_fin hsub hgt).2]
  · rintro ⟨K, x, y, hK_fin, hsq, hnorm, hsub, hgt⟩
    linarith [(ncard_inv_mul_self_lt_five_thirds_and_eq_union_doubleCoset_of_mem_normalizer
      hK_fin hsub hnorm hsq hgt).1]
  · rintro ⟨K, x, y, hK_fin, hsub, hdc_card, hdc_symm, hgt⟩
    linarith [(ncard_inv_mul_self_lt_five_thirds_and_eq_union_selfInv_doubleCoset
      hK_fin hsub hdc_card hdc_symm hgt).1]

end ThresholdSharpness

private def permThreeUnitSubgroup :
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

/-- Concrete nonabelian witness for `Set.ncard_inv_mul_self_eq_five_thirds_of_three_cosets` in
`Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)`: taking the nonabelian order-six subgroup
`H = ⊤ × ⊥` and `g = (1, Multiplicative.ofAdd 1)` yields a three-coset union `A` of cardinality
`18` with `(A⁻¹ * A).ncard = 30 = (5 / 3) * A.ncard` failing all three small quotient-set
structural branches. -/
theorem exists_nonabelian_three_cosets_eq_five_thirds :
    ∃ (H : Subgroup (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)))
      (g : Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)),
      (∃ h₁ ∈ H, ∃ h₂ ∈ H, h₁ * h₂ ≠ h₂ * h₁) ∧
      (H : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))).Finite ∧
      (H : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))).ncard = 6 ∧
      g ∈ Subgroup.normalizer (H : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))) ∧
      (∀ i ∈ ({1, 2, 3, 4} : Set ℕ), g ^ i ∉ H) ∧
      let A : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)) :=
        g⁻¹ • (H : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))) ∪
          (H : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))) ∪
          op g • (H : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)))
      A.Finite ∧ A.ncard = 18 ∧ (A⁻¹ * A).ncard = 30 ∧
      ((A⁻¹ * A).ncard : ℝ) = (5 / 3 : ℝ) * A.ncard ∧
      (¬ ∃ (K : Subgroup (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)))
          (x : Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)),
        (K : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))).Finite ∧
          A ⊆ x • (K : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))) ∧
          (3 / 5 : ℝ) *
            (K : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))).ncard < A.ncard) ∧
      (¬ ∃ (K : Subgroup (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)))
          (x y : Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)),
        (K : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))).Finite ∧ (x⁻¹ * y) ^ 2 ∉ K ∧
          x⁻¹ * y ∈
            Subgroup.normalizer (K : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))) ∧
          A ⊆ x • (K : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))) ∪
            y • (K : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))) ∧
          (9 / 5 : ℝ) *
            (K : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))).ncard < A.ncard) ∧
      (¬ ∃ (K : Subgroup (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)))
          (x y : Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)),
        (K : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))).Finite ∧
          A ⊆ x • (K : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))) ∪
            y • (K : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))) ∧
          (DoubleCoset.doubleCoset (x⁻¹ * y)
            (K : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))) K).ncard =
            2 * (K : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))).ncard ∧
          DoubleCoset.doubleCoset (x⁻¹ * y)
            (K : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))) K =
            DoubleCoset.doubleCoset (y⁻¹ * x)
              (K : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))) K ∧
          (9 / 5 : ℝ) *
            (K : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))).ncard < A.ncard) := by
  let G := Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)
  let g : G := (1, Multiplicative.ofAdd 1)
  have hH_coe : (permThreeUnitSubgroup : Set G) = univ ×ˢ {1} := rfl
  have hH_fin : (permThreeUnitSubgroup : Set G).Finite := finite_univ.prod (finite_singleton 1)
  have huniv_perm : (univ : Set (Equiv.Perm (Fin 3))).ncard = 6 := by
    rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  have hH_card : (permThreeUnitSubgroup : Set G).ncard = 6 := by
    rw [hH_coe, ncard_prod, huniv_perm, ncard_singleton]
  have hnonab : ∃ h₁ ∈ permThreeUnitSubgroup, ∃ h₂ ∈ permThreeUnitSubgroup,
      h₁ * h₂ ≠ h₂ * h₁ :=
    ⟨(Equiv.swap 0 1, 1), ⟨trivial, rfl⟩, (Equiv.swap 0 2, 1), ⟨trivial, rfl⟩, by decide⟩
  have hgN : g ∈ Subgroup.normalizer (permThreeUnitSubgroup : Set G) := by
    rw [Subgroup.mem_normalizer_iff]
    rintro ⟨σ, z⟩
    change (σ, z) ∈ univ ×ˢ {(1 : Multiplicative (ZMod 5))} ↔
      (1 * σ * 1⁻¹, g.2 * z * g.2⁻¹) ∈ univ ×ˢ {(1 : Multiplicative (ZMod 5))}
    simp only [mem_prod, mem_univ, mem_singleton_iff, true_and, mul_right_comm _ z,
      mul_inv_cancel, one_mul]
  have hg_pow : ∀ i ∈ ({1, 2, 3, 4} : Set ℕ), g ^ i ∉ permThreeUnitSubgroup := by
    rintro i (rfl | rfl | rfl | rfl) hmem
    · exact (by decide : (Multiplicative.ofAdd (1 : ZMod 5)) ^ 1 ≠ 1) hmem.2
    · exact (by decide : (Multiplicative.ofAdd (1 : ZMod 5)) ^ 2 ≠ 1) hmem.2
    · exact (by decide : (Multiplicative.ofAdd (1 : ZMod 5)) ^ 3 ≠ 1) hmem.2
    · exact (by decide : (Multiplicative.ofAdd (1 : ZMod 5)) ^ 4 ≠ 1) hmem.2
  obtain ⟨hA_fin, hA_card, hQ_card, hQ_ratio, hno1, hno2, hno3⟩ :=
    ncard_inv_mul_self_eq_five_thirds_of_three_cosets hH_fin hgN hg_pow
  rw [hH_card] at hA_card hQ_card
  exact ⟨permThreeUnitSubgroup, g, hnonab, hH_fin, hH_card, hgN, hg_pow,
    hA_fin, hA_card, hQ_card, hQ_ratio, hno1, hno2, hno3⟩

end Set

end Papers.arxiv_2404_06887
