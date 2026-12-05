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

public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Papers.arxiv_2404_06887.DihedralCounterexample

import PaperLib.Combinatorics.Additive.KempermanWehn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Sharpness and Counterexamples for the Quotient-Set Doubling Conjecture

This module formalizes Section 5 ("Concluding remarks") of V. F. Lev's paper *Quotient sets in
nonabelian groups* (`arXiv:2404.06887`):

1. **Coset-cover density and quotient-set formula**: When a finite subset $A \subseteq G$ is
   covered by at most $n$ pairwise disjoint left cosets $A_0 H$ ($A_0 \subseteq A$,
   $|A_0| \le n$, $|A_0 H| = |A_0| |H|$) of a finite subgroup $H \le G$ with $A_0$ contained in a
   single left $N(H)$-coset and $|A| > \left(2 - \frac{1}{n+1}\right)^{-1} (2 |A_0| - 1) |H|$,
   the set $A$ satisfies $|A| \le |A_0 H| < |A| + \frac{n}{2n+1} |H|$ and its quotient set equals
   $A^{-1} A = A_0^{-1} A_0 H$.
2. **Sufficiency / sharpness in the sub-doubling regime (`\label{p:sharp}`)**: If in addition
   $|A^{-1} A| < 2 |A|$, then $|A^{-1} A| < \left(2 - \frac{1}{n+1}\right) |A|$, accompanied by a
   nonabelian proper-subset witness in $\mathrm{Sym}_3 \times C_5$.
3. **Positive $n = 1$ case of `\label{j:main}`**: When $|A^{-1} A| < \frac{3}{2} |A|$, the
   Kemperman--Wehn representation inequality implies that $H = A^{-1} A$ is a finite subgroup and
   $A_0 = \{a_0\}$ ($a_0 \in A$) satisfies every clause of the conjecture for $n = 1$.
4. **Unconditional ZFC refutation of `\label{j:main}` for all $n \ge 2$**: In the infinite dihedral
   group $D_\infty = \mathrm{DihedralGroup}\, 0$, the four-element set
   $A = \mathrm{selfInvQuotientSet}\, 0$ satisfies $|A^{-1} A| = 6 < \left(2 - \frac{1}{n+1}\right)
   |A|$ for every $n \ge 2$, yet admits no finite subgroup $H \le D_\infty$ and subset
   $A_0 \subseteq A$ satisfying the conjectured normalizer-coset cover and quotient-size identity
   (and for $n \in \{2, 3\}$ refutes even the first paragraph of `\label{j:main}` alone, whereas
   for $n \ge 4$ the trivial subgroup $H = \bot$ with $A_0 = A$ satisfies the first paragraph).

## Main declarations

* `Set.ncard_le_and_ncard_mul_lt_add_of_normalizer_coset_cover`: the coset-cover density bounds
  $|A| \le |A_0 H| < |A| + \frac{n}{2n+1} |H|$.
* `Set.inv_mul_self_eq_of_normalizer_coset_cover`: exact quotient-set formula
  $A^{-1} A = A_0^{-1} A_0 H$ under dense normalizer-coset covering.
* `Set.ncard_inv_mul_self_lt_two_sub_inv_succ_of_normalizer_coset_cover`: sufficiency of the
  normalizer-coset cover conditions together with $|A^{-1} A| < 2 |A|$ for
  $|A^{-1} A| < \left(2 - \frac{1}{n+1}\right) |A|$.
* `Set.exists_nonabelian_normalizer_coset_cover_lt_two_sub_inv_succ`: nonabelian proper-subset
  witness for `Set.ncard_inv_mul_self_lt_two_sub_inv_succ_of_normalizer_coset_cover` in
  `Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)`.
* `Set.exists_normalizer_coset_cover_of_ncard_inv_mul_self_lt_three_halves`: the $n = 1$ case of
  the quotient-set doubling conjecture via the Kemperman--Wehn inequality.
* `DihedralGroup.not_exists_normalizer_coset_cover_selfInvQuotientSet_zero`: refutation of the full
  conjecture for every integer $n \ge 2$ on `DihedralGroup.selfInvQuotientSet 0`.
* `DihedralGroup.not_exists_weak_normalizer_coset_cover_selfInvQuotientSet_zero`: refutation of the
  first paragraph of the conjecture alone for $n \in \{2, 3\}$ on
  `DihedralGroup.selfInvQuotientSet 0`.
* `DihedralGroup.exists_weak_normalizer_coset_cover_selfInvQuotientSet_zero`: sharpness of
  $n \le 3$ in the weak refutation, showing that $H = \bot$ and $A_0 = A$ satisfy the first
  paragraph for all $n \ge 4$.

## Source correspondence

* `main.tex`, `\label{s:conjecture}` (lines 566–569):
  `Set.ncard_le_and_ncard_mul_lt_add_of_normalizer_coset_cover`.
* `main.tex`, `\label{s:conjecture}` (line 571):
  `Set.exists_normalizer_coset_cover_of_ncard_inv_mul_self_lt_three_halves`.
* `main.tex`, `\label{p:sharp}` (lines 577–584):
  `Set.inv_mul_self_eq_of_normalizer_coset_cover`,
  `Set.ncard_inv_mul_self_lt_two_sub_inv_succ_of_normalizer_coset_cover`,
  `Set.exists_nonabelian_normalizer_coset_cover_lt_two_sub_inv_succ`.
* `main.tex`, `\label{j:main}` (lines 554–564):
  `Set.exists_normalizer_coset_cover_of_ncard_inv_mul_self_lt_three_halves`,
  `DihedralGroup.not_exists_normalizer_coset_cover_selfInvQuotientSet_zero`,
  `DihedralGroup.not_exists_weak_normalizer_coset_cover_selfInvQuotientSet_zero`,
  `DihedralGroup.exists_weak_normalizer_coset_cover_selfInvQuotientSet_zero`.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2404_06887

/-! ### 1. Coset-cover density, quotient-set formula, and sufficiency in the sub-doubling range -/

namespace Set

open _root_.Set

section Group

variable {G : Type*} [Group G]

private lemma two_sub_one_div_succ_eq (n : ℕ) :
    (2 : ℝ) - 1 / ((n : ℝ) + 1) = (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) := by
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hn1]
  ring

private lemma inv_two_sub_one_div_succ_eq (n : ℕ) :
    ((2 : ℝ) - 1 / ((n : ℝ) + 1))⁻¹ = ((n : ℝ) + 1) / (2 * (n : ℝ) + 1) := by
  rw [two_sub_one_div_succ_eq, inv_div]

private lemma ncard_pos_coe_subgroup {H : Subgroup G} (hH : (H : Set G).Finite) :
    0 < (H : Set G).ncard :=
  (ncard_pos hH).mpr ⟨1, H.one_mem⟩

private lemma inv_mul_eq_coe_subgroup_of_ncard_lt_add {H : Subgroup G} (hH : (H : Set G).Finite)
    {X Y : Set G} (hX : X ⊆ (H : Set G)) (hY : Y ⊆ (H : Set G))
    (hcard : (H : Set G).ncard < X.ncard + Y.ncard) :
    X⁻¹ * Y = (H : Set G) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨u, hu, y, hy, rfl⟩
    have huH : u ∈ H := by simpa using H.inv_mem (hX (mem_inv.mp hu))
    exact H.mul_mem huH (hY hy)
  · intro h hh
    let T : Set G := (fun y ↦ y * h⁻¹) '' Y
    have hT_sub : T ⊆ (H : Set G) := by
      rintro _ ⟨y, hy, rfl⟩
      exact H.mul_mem (hY hy) (H.inv_mem hh)
    have hT_card : T.ncard = Y.ncard :=
      ncard_image_of_injective Y (fun _ _ ↦ mul_right_cancel)
    have hX_fin : X.Finite := hH.subset hX
    have hT_fin : T.Finite := hH.subset hT_sub
    have hunion_le : (X ∪ T).ncard ≤ (H : Set G).ncard :=
      ncard_le_ncard (union_subset hX hT_sub) hH
    have hsum := ncard_union_add_ncard_inter X T hX_fin hT_fin
    have hinter_pos : 0 < (X ∩ T).ncard := by omega
    obtain ⟨x, hxX, hxT⟩ := (ncard_pos (hX_fin.inter_of_left T)).mp hinter_pos
    obtain ⟨y, hyY, rfl⟩ := hxT
    have hx_inv : (y * h⁻¹)⁻¹ ∈ X⁻¹ := inv_mem_inv.mpr hxX
    have hprod : (y * h⁻¹)⁻¹ * y = h := by group
    exact hprod ▸ mul_mem_mul hx_inv hyY

private lemma inv_mul_smul_eq_smul_coe_subgroup_of_mem_normalizer {H : Subgroup G}
    (hH : (H : Set G).Finite) {X₁ X₂ : Set G} (hX₁ : X₁ ⊆ (H : Set G))
    (hX₂ : X₂ ⊆ (H : Set G)) (hcard : (H : Set G).ncard < X₁.ncard + X₂.ncard) {g : G}
    (hg : g ∈ Subgroup.normalizer (H : Set G)) :
    X₁⁻¹ * (g • X₂) = g • (H : Set G) := by
  let Y' : Set G := (fun y ↦ g * y * g⁻¹) '' X₂
  have hY'_sub : Y' ⊆ (H : Set G) := by
    rintro _ ⟨y, hy, rfl⟩
    exact (Subgroup.mem_normalizer_iff.mp hg y).mp (hX₂ hy)
  have hY'_card : Y'.ncard = X₂.ncard :=
    ncard_image_of_injective X₂ (fun _ _ h ↦ mul_left_cancel (mul_right_cancel h))
  have hprod_H : X₁⁻¹ * Y' = (H : Set G) :=
    inv_mul_eq_coe_subgroup_of_ncard_lt_add hH hX₁ hY'_sub (hY'_card.symm ▸ hcard)
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨u, hu, v, hv, rfl⟩
    obtain ⟨x₂, hx₂, rfl⟩ := mem_smul_set.mp hv
    have huH : u ∈ H := by simpa using H.inv_mem (hX₁ (mem_inv.mp hu))
    have hginv : g⁻¹ ∈ Subgroup.normalizer (H : Set G) := Subgroup.inv_mem _ hg
    have hconj : g⁻¹ * u * g ∈ H := by
      simpa using (Subgroup.mem_normalizer_iff.mp hginv u).mp huH
    refine ⟨(g⁻¹ * u * g) * x₂, H.mul_mem hconj (hX₂ hx₂), ?_⟩
    simp [smul_eq_mul, mul_assoc]
  · rintro _ ⟨h, hh, rfl⟩
    dsimp only
    have hh' : g * h * g⁻¹ ∈ (H : Set G) := (Subgroup.mem_normalizer_iff.mp hg h).mp hh
    rw [← hprod_H] at hh'
    obtain ⟨u, hu, w, ⟨x₂, hx₂, rfl⟩, huw⟩ := mem_mul.mp hh'
    have hgx₂ : g * x₂ ∈ g • X₂ := smul_mem_smul_set hx₂
    have heq : u * (g * x₂) = g • h := by
      calc
        u * (g * x₂) = (u * (g * x₂ * g⁻¹)) * g := by group
        _ = (g * h * g⁻¹) * g := by rw [huw]
        _ = g • h := by simp [smul_eq_mul, mul_assoc]
    rw [← heq]
    exact mul_mem_mul hu hgx₂

private lemma ncard_add_ncard_le_ncard_mul_add_slice {A A₀ : Set G} {H : Subgroup G}
    (hA₀ : A₀.Finite) (hH : (H : Set G).Finite) (hA_sub : A ⊆ A₀ * (H : Set G)) {b : G}
    (hb : b ∈ A₀) :
    A.ncard + (H : Set G).ncard ≤
      (A₀ * (H : Set G)).ncard + ((b⁻¹ • A) ∩ (H : Set G)).ncard := by
  have hbH_fin : (b • (H : Set G)).Finite := hH.map _
  have hmul_fin : (A₀ * (H : Set G)).Finite := hA₀.mul hH
  have hbH_card : (b • (H : Set G)).ncard = (H : Set G).ncard := by
    rw [← image_smul, ncard_image_of_injective _ (MulAction.injective b)]
  have hslice_eq : b • ((b⁻¹ • A) ∩ (H : Set G)) = (b • (H : Set G)) ∩ A := by
    ext z
    rw [mem_smul_set_iff_inv_smul_mem, mem_inter_iff, mem_inter_iff,
      mem_smul_set_iff_inv_smul_mem, mem_smul_set_iff_inv_smul_mem, inv_inv, smul_inv_smul,
      and_comm]
  have hslice_card : ((b⁻¹ • A) ∩ (H : Set G)).ncard = ((b • (H : Set G)) ∩ A).ncard := by
    calc
      ((b⁻¹ • A) ∩ (H : Set G)).ncard = ((b • ·) '' ((b⁻¹ • A) ∩ (H : Set G))).ncard :=
        (ncard_image_of_injective _ (MulAction.injective b)).symm
      _ = (b • ((b⁻¹ • A) ∩ (H : Set G))).ncard := by rw [image_smul]
      _ = ((b • (H : Set G)) ∩ A).ncard := by rw [hslice_eq]
  have hsplit := ncard_inter_add_ncard_sdiff_eq_ncard (b • (H : Set G)) A hbH_fin
  have hsdiff_sub : (b • (H : Set G)) \ A ⊆ (A₀ * (H : Set G)) \ A := by
    refine sdiff_subset_sdiff ?_ Subset.rfl
    rintro _ ⟨h, hh, rfl⟩
    exact mul_mem_mul hb hh
  have hsdiff_le : ((b • (H : Set G)) \ A).ncard ≤ ((A₀ * (H : Set G)) \ A).ncard :=
    ncard_le_ncard hsdiff_sub hmul_fin.sdiff
  have htot := ncard_sdiff_add_ncard_of_subset hA_sub hmul_fin
  omega

private lemma ncard_dvd_ncard_mul_subgroup {H : Subgroup G} (hH : (H : Set G).Finite) :
    ∀ {S : Set G}, S.Finite → (H : Set G).ncard ∣ (S * (H : Set G)).ncard := by
  have hmain : ∀ m : ℕ, ∀ S : Set G, S.Finite → S.ncard = m →
      (H : Set G).ncard ∣ (S * (H : Set G)).ncard := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro S hS hm
      rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
      · simp
      · let S' : Set G := S \ (s • (H : Set G))
        have hs_mem : s ∈ s • (H : Set G) := ⟨1, H.one_mem, mul_one s⟩
        have hS'_ssub : S' ⊂ S := ⟨sdiff_subset, fun hsub ↦ (hsub hs).2 hs_mem⟩
        have hS'_lt : S'.ncard < m := hm ▸ ncard_lt_ncard hS'_ssub hS
        have hS'_fin : S'.Finite := hS.subset sdiff_subset
        have hmul_eq : S * (H : Set G) = (s • (H : Set G)) ∪ (S' * (H : Set G)) := by
          refine Subset.antisymm ?_
            (union_subset (fun _ hz ↦ by
                obtain ⟨h, hh, rfl⟩ := mem_smul_set.mp hz
                exact mul_mem_mul hs hh)
              (mul_subset_mul_right sdiff_subset))
          rintro _ ⟨x, hxS, h, hh, rfl⟩
          by_cases hxs : x ∈ s • (H : Set G)
          · obtain ⟨h₀, hh₀, rfl⟩ := mem_smul_set.mp hxs
            exact Or.inl ⟨h₀ * h, H.mul_mem hh₀ hh, by simp [smul_eq_mul, mul_assoc]⟩
          · exact Or.inr (mul_mem_mul ⟨hxS, hxs⟩ hh)
        have hdisj : Disjoint (s • (H : Set G)) (S' * (H : Set G)) := by
          rw [disjoint_left]
          rintro _ ⟨h₁, hh₁, rfl⟩ ⟨x, ⟨-, hxs⟩, h₂, hh₂, heq⟩
          dsimp only [smul_eq_mul] at heq
          apply hxs
          refine ⟨h₁ * h₂⁻¹, H.mul_mem hh₁ (H.inv_mem hh₂), ?_⟩
          calc
            s * (h₁ * h₂⁻¹) = (s * h₁) * h₂⁻¹ := (mul_assoc s h₁ h₂⁻¹).symm
            _ = (x * h₂) * h₂⁻¹ := by rw [← heq]
            _ = x := mul_inv_cancel_right x h₂
        have hsH_card : (s • (H : Set G)).ncard = (H : Set G).ncard := by
          rw [← image_smul, ncard_image_of_injective _ (MulAction.injective s)]
        rw [hmul_eq, ncard_union_eq hdisj (hH.map _) (hS'_fin.mul hH), hsH_card]
        exact dvd_add dvd_rfl (ih S'.ncard hS'_lt S' hS'_fin rfl)
  exact fun {S} hS ↦ hmain S.ncard S hS rfl

/-- If a finite subset `A ⊆ G` is covered by `A₀ * H` for a finite subgroup `H ≤ G` and a subset
`A₀ ⊆ A` of cardinality `A₀.ncard ≤ n` (`0 < n`) with `(A₀ * H).ncard = A₀.ncard * H.ncard` and
`(2 - 1 / (n + 1))⁻¹ * (2 * A₀.ncard - 1) * H.ncard < A.ncard`, then `A` is densely contained in
`A₀ * H`: `A.ncard ≤ (A₀ * H).ncard < A.ncard + (n / (2 * n + 1)) * H.ncard`. -/
theorem ncard_le_and_ncard_mul_lt_add_of_normalizer_coset_cover
    {A : Set G} (hA : A.Finite) {n : ℕ} (hn : 0 < n)
    {H : Subgroup G} (hH : (H : Set G).Finite) {A₀ : Set G}
    (hA₀_sub : A₀ ⊆ A) (hA₀_card : A₀.ncard ≤ n)
    (hA_sub : A ⊆ A₀ * (H : Set G))
    (hA₀H_card : (A₀ * (H : Set G)).ncard = A₀.ncard * (H : Set G).ncard)
    (hA_dense : (2 - 1 / ((n : ℝ) + 1))⁻¹ * (2 * (A₀.ncard : ℝ) - 1) *
      (H : Set G).ncard < A.ncard) :
    A.ncard ≤ (A₀ * (H : Set G)).ncard ∧
      ((A₀ * (H : Set G)).ncard : ℝ) <
        A.ncard + ((n : ℝ) / (2 * (n : ℝ) + 1)) * (H : Set G).ncard := by
  have hA₀ : A₀.Finite := hA.subset hA₀_sub
  refine ⟨ncard_le_ncard hA_sub (hA₀.mul hH), ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by linarith
  have h2n1_ne : (2 * (n : ℝ) + 1) ≠ 0 := h2n1_pos.ne'
  have hH_pos : (0 : ℝ) < (H : Set G).ncard := Nat.cast_pos.mpr (ncard_pos_coe_subgroup hH)
  rw [hA₀H_card, Nat.cast_mul]
  rw [inv_two_sub_one_div_succ_eq] at hA_dense
  have hmul_dense : ((n : ℝ) + 1) * (2 * (A₀.ncard : ℝ) - 1) * (H : Set G).ncard <
      (2 * (n : ℝ) + 1) * A.ncard := by
    have htmp := mul_lt_mul_of_pos_left hA_dense h2n1_pos
    have hlhs : (2 * (n : ℝ) + 1) *
        (((n : ℝ) + 1) / (2 * (n : ℝ) + 1) * (2 * (A₀.ncard : ℝ) - 1) * (H : Set G).ncard) =
        ((n : ℝ) + 1) * (2 * (A₀.ncard : ℝ) - 1) * (H : Set G).ncard := by
      field_simp [h2n1_ne]
    rwa [hlhs] at htmp
  suffices hgoal : (2 * (n : ℝ) + 1) * ((A₀.ncard : ℝ) * (H : Set G).ncard) <
      (2 * (n : ℝ) + 1) *
        (A.ncard + ((n : ℝ) / (2 * (n : ℝ) + 1)) * (H : Set G).ncard) from
    lt_of_mul_lt_mul_left hgoal h2n1_pos.le
  have hrhs : (2 * (n : ℝ) + 1) *
      (A.ncard + ((n : ℝ) / (2 * (n : ℝ) + 1)) * (H : Set G).ncard) =
      (2 * (n : ℝ) + 1) * A.ncard + (n : ℝ) * (H : Set G).ncard := by
    field_simp [h2n1_ne]
  rw [hrhs]
  rcases Nat.eq_or_lt_of_le hA₀_card with hk_eq | hk_lt
  · rw [hk_eq] at hmul_dense ⊢
    have hn_one : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    nlinarith
  · rcases Nat.eq_zero_or_pos A₀.ncard with hk0 | hk_pos
    · rw [hk0, Nat.cast_zero, zero_mul, mul_zero]
      have hA_nonneg : (0 : ℝ) ≤ A.ncard := Nat.cast_nonneg _
      nlinarith
    · have hk_one : (1 : ℝ) ≤ A₀.ncard := Nat.one_le_cast.mpr hk_pos
      have hk_lt_real : (A₀.ncard : ℝ) < n := Nat.cast_lt.mpr hk_lt
      nlinarith

/-- If a finite subset `A ⊆ G` is densely covered by `A₀ * H` for a finite subgroup `H ≤ G` and a
subset `A₀ ⊆ A` of cardinality `A₀.ncard ≤ n` (`0 < n`) contained in a single left coset of
`Subgroup.normalizer H`, with `(A₀ * H).ncard = A₀.ncard * H.ncard` and
`(2 - 1 / (n + 1))⁻¹ * (2 * A₀.ncard - 1) * H.ncard < A.ncard`, then the quotient set of `A`
satisfies `A⁻¹ * A = A₀⁻¹ * A₀ * H`. -/
theorem inv_mul_self_eq_of_normalizer_coset_cover
    {A : Set G} (hA : A.Finite) {n : ℕ} (hn : 0 < n)
    {H : Subgroup G} (hH : (H : Set G).Finite) {A₀ : Set G}
    (hA₀_sub : A₀ ⊆ A) (hA₀_card : A₀.ncard ≤ n)
    (hA₀_coset : ∃ x : G, A₀ ⊆ x • (Subgroup.normalizer (H : Set G) : Set G))
    (hA_sub : A ⊆ A₀ * (H : Set G))
    (hA₀H_card : (A₀ * (H : Set G)).ncard = A₀.ncard * (H : Set G).ncard)
    (hA_dense : (2 - 1 / ((n : ℝ) + 1))⁻¹ * (2 * (A₀.ncard : ℝ) - 1) *
      (H : Set G).ncard < A.ncard) :
    A⁻¹ * A = A₀⁻¹ * A₀ * (H : Set G) := by
  have hA₀ : A₀.Finite := hA.subset hA₀_sub
  have hcov :=
    (ncard_le_and_ncard_mul_lt_add_of_normalizer_coset_cover hA hn hH hA₀_sub hA₀_card hA_sub
      hA₀H_card hA_dense).2
  obtain ⟨x, hx_coset⟩ := hA₀_coset
  have hnorm_pair : ∀ {b₁ b₂ : G}, b₁ ∈ A₀ → b₂ ∈ A₀ →
      b₁⁻¹ * b₂ ∈ Subgroup.normalizer (H : Set G) := by
    intro b₁ b₂ hb₁ hb₂
    obtain ⟨n₁, hn₁, rfl⟩ := mem_smul_set.mp (hx_coset hb₁)
    obtain ⟨n₂, hn₂, rfl⟩ := mem_smul_set.mp (hx_coset hb₂)
    have hprod : (x • n₁)⁻¹ * (x • n₂) = n₁⁻¹ * n₂ := by
      simp [smul_eq_mul, mul_assoc]
    rw [hprod]
    exact (Subgroup.normalizer (H : Set G)).mul_mem
      ((Subgroup.normalizer (H : Set G)).inv_mem hn₁) hn₂
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨u, hu, a₂, ha₂, rfl⟩
    dsimp only
    obtain ⟨b₁, hb₁, h₁, hh₁, ha₁_eq⟩ := mem_mul.mp (hA_sub (mem_inv.mp hu))
    obtain ⟨b₂, hb₂, h₂, hh₂, rfl⟩ := mem_mul.mp (hA_sub ha₂)
    have hg : b₁⁻¹ * b₂ ∈ Subgroup.normalizer (H : Set G) := hnorm_pair hb₁ hb₂
    have hginv : (b₁⁻¹ * b₂)⁻¹ ∈ Subgroup.normalizer (H : Set G) := Subgroup.inv_mem _ hg
    have hh' : (b₁⁻¹ * b₂)⁻¹ * h₁⁻¹ * (b₁⁻¹ * b₂) ∈ H := by
      simpa using (Subgroup.mem_normalizer_iff.mp hginv h₁⁻¹).mp (H.inv_mem hh₁)
    have hb₁₂ : b₁⁻¹ * b₂ ∈ A₀⁻¹ * A₀ := mul_mem_mul (inv_mem_inv.mpr hb₁) hb₂
    have hmem : (b₁⁻¹ * b₂) * (((b₁⁻¹ * b₂)⁻¹ * h₁⁻¹ * (b₁⁻¹ * b₂)) * h₂) ∈
        A₀⁻¹ * A₀ * (H : Set G) :=
      mul_mem_mul hb₁₂ (H.mul_mem hh' hh₂)
    have heq : u * (b₂ * h₂) =
        (b₁⁻¹ * b₂) * (((b₁⁻¹ * b₂)⁻¹ * h₁⁻¹ * (b₁⁻¹ * b₂)) * h₂) := by
      have hu_eq : u = (b₁ * h₁)⁻¹ := by rw [ha₁_eq, inv_inv]
      rw [hu_eq]
      group
    rw [heq]
    exact hmem
  · rintro _ ⟨w, ⟨u, hu, b₂, hb₂, rfl⟩, h, hh, rfl⟩
    dsimp only
    let b₁ : G := u⁻¹
    have hb₁ : b₁ ∈ A₀ := mem_inv.mp hu
    have hu_eq : u = b₁⁻¹ := by simp [b₁]
    rw [hu_eq]
    let X : G → Set G := fun b ↦ (b⁻¹ • A) ∩ (H : Set G)
    have hhalf_lt : ∀ {b : G}, b ∈ A₀ → (H : Set G).ncard < 2 * (X b).ncard := by
      intro b hb
      have hslice := ncard_add_ncard_le_ncard_mul_add_slice hA₀ hH hA_sub hb
      have hslice_r : (A.ncard : ℝ) + (H : Set G).ncard ≤
          (A₀ * (H : Set G)).ncard + (X b).ncard := by exact_mod_cast hslice
      have hfrac : (n : ℝ) / (2 * (n : ℝ) + 1) < 1 / 2 := by
        have h2n1 : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
        rw [div_lt_div_iff₀ h2n1 two_pos]
        linarith
      have hH_pos : (0 : ℝ) < (H : Set G).ncard := Nat.cast_pos.mpr (ncard_pos_coe_subgroup hH)
      have hcov_half : ((A₀ * (H : Set G)).ncard : ℝ) <
          A.ncard + (1 / 2 : ℝ) * (H : Set G).ncard := by
        nlinarith
      have hlt_r : ((H : Set G).ncard : ℝ) < (2 * (X b).ncard : ℕ) := by
        push_cast
        linarith
      exact Nat.cast_lt.mp hlt_r
    have hsum_gt : (H : Set G).ncard < (X b₁).ncard + (X b₂).ncard := by
      have h1 := hhalf_lt hb₁
      have h2 := hhalf_lt hb₂
      omega
    have hcoset_prod := inv_mul_smul_eq_smul_coe_subgroup_of_mem_normalizer hH
      inter_subset_right inter_subset_right hsum_gt (hnorm_pair hb₁ hb₂)
    have hz_mem : (b₁⁻¹ * b₂) • h ∈ (X b₁)⁻¹ * ((b₁⁻¹ * b₂) • X b₂) := by
      rw [hcoset_prod]
      exact smul_mem_smul_set hh
    obtain ⟨v₁, hv₁, v₂, hv₂, hv_eq⟩ := mem_mul.mp hz_mem
    obtain ⟨x₂, hx₂, rfl⟩ := mem_smul_set.mp hv₂
    have hx₁ : v₁⁻¹ ∈ X b₁ := mem_inv.mp hv₁
    have ha₁ : b₁ * v₁⁻¹ ∈ A := by
      have hmem := hx₁.1
      rwa [mem_smul_set_iff_inv_smul_mem, inv_inv, smul_eq_mul] at hmem
    have ha₂ : b₂ * x₂ ∈ A := by
      have hmem := hx₂.1
      rwa [mem_smul_set_iff_inv_smul_mem, inv_inv, smul_eq_mul] at hmem
    have hprod_eq : (b₁ * v₁⁻¹)⁻¹ * (b₂ * x₂) = b₁⁻¹ * b₂ * h := by
      calc
        (b₁ * v₁⁻¹)⁻¹ * (b₂ * x₂) = v₁ * ((b₁⁻¹ * b₂) • x₂) := by
          simp [smul_eq_mul, mul_assoc]
        _ = (b₁⁻¹ * b₂) • h := hv_eq
        _ = b₁⁻¹ * b₂ * h := by simp [smul_eq_mul, mul_assoc]
    rw [← hprod_eq]
    exact mul_mem_mul (inv_mem_inv.mpr ha₁) ha₂

/-- If a finite subset `A ⊆ G` is covered by `A₀ * H` for a finite subgroup `H ≤ G` and a subset
`A₀ ⊆ A` of cardinality `A₀.ncard ≤ n` (`0 < n`) contained in a single left coset of
`Subgroup.normalizer H`, with `(A₀ * H).ncard = A₀.ncard * H.ncard`,
`(2 - 1 / (n + 1))⁻¹ * (2 * A₀.ncard - 1) * H.ncard < A.ncard`, and `(A⁻¹ * A).ncard < 2 * A.ncard`,
then `(A⁻¹ * A).ncard < (2 - 1 / (n + 1)) * A.ncard`. -/
theorem ncard_inv_mul_self_lt_two_sub_inv_succ_of_normalizer_coset_cover
    {A : Set G} (hA : A.Finite) {n : ℕ} (hn : 0 < n)
    {H : Subgroup G} (hH : (H : Set G).Finite) {A₀ : Set G}
    (hA₀_sub : A₀ ⊆ A) (hA₀_card : A₀.ncard ≤ n)
    (hA₀_coset : ∃ x : G, A₀ ⊆ x • (Subgroup.normalizer (H : Set G) : Set G))
    (hA_sub : A ⊆ A₀ * (H : Set G))
    (hA₀H_card : (A₀ * (H : Set G)).ncard = A₀.ncard * (H : Set G).ncard)
    (hA_dense : (2 - 1 / ((n : ℝ) + 1))⁻¹ * (2 * (A₀.ncard : ℝ) - 1) *
      (H : Set G).ncard < A.ncard)
    (hQ_lt_two : ((A⁻¹ * A).ncard : ℝ) < 2 * A.ncard) :
    ((A⁻¹ * A).ncard : ℝ) < (2 - 1 / ((n : ℝ) + 1)) * A.ncard := by
  have hQ_eq : A⁻¹ * A = A₀⁻¹ * A₀ * (H : Set G) :=
    inv_mul_self_eq_of_normalizer_coset_cover hA hn hH hA₀_sub hA₀_card hA₀_coset hA_sub
      hA₀H_card hA_dense
  have hA₀ : A₀.Finite := hA.subset hA₀_sub
  have hdvd : (H : Set G).ncard ∣ (A⁻¹ * A).ncard := by
    rw [hQ_eq]
    exact ncard_dvd_ncard_mul_subgroup hH (hA₀.inv.mul hA₀)
  obtain ⟨m, hm⟩ := hdvd
  have hA_le : A.ncard ≤ A₀.ncard * (H : Set G).ncard :=
    hA₀H_card ▸ ncard_le_ncard hA_sub (hA₀.mul hH)
  have hH_pos : 0 < (H : Set G).ncard := ncard_pos_coe_subgroup hH
  have hm_lt : m < 2 * A₀.ncard := by
    have hlt_r : (((H : Set G).ncard * m : ℕ) : ℝ) <
        (((H : Set G).ncard * (2 * A₀.ncard) : ℕ) : ℝ) := by
      have hle_r : (A.ncard : ℝ) ≤ (A₀.ncard : ℝ) * (H : Set G).ncard := by exact_mod_cast hA_le
      rw [← hm]
      push_cast
      linarith
    have hlt_nat : (H : Set G).ncard * m < (H : Set G).ncard * (2 * A₀.ncard) :=
      Nat.cast_lt.mp hlt_r
    exact (Nat.mul_lt_mul_left hH_pos).mp hlt_nat
  have hm_le_r : (m : ℝ) ≤ 2 * (A₀.ncard : ℝ) - 1 := by
    have hm_le_nat : m + 1 ≤ 2 * A₀.ncard := hm_lt
    have hm_r : (m : ℝ) + 1 ≤ 2 * (A₀.ncard : ℝ) := by exact_mod_cast hm_le_nat
    linarith
  have hQ_le_r : ((A⁻¹ * A).ncard : ℝ) ≤ (2 * (A₀.ncard : ℝ) - 1) * (H : Set G).ncard := by
    rw [hm, Nat.cast_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hm_le_r (Nat.cast_nonneg _)
  have hcoef_pos : (0 : ℝ) < 2 - 1 / ((n : ℝ) + 1) := by
    rw [two_sub_one_div_succ_eq]
    positivity
  have hdense_mul : (2 * (A₀.ncard : ℝ) - 1) * (H : Set G).ncard <
      (2 - 1 / ((n : ℝ) + 1)) * A.ncard := by
    have htmp := mul_lt_mul_of_pos_left hA_dense hcoef_pos
    have hne : (2 : ℝ) - 1 / ((n : ℝ) + 1) ≠ 0 := hcoef_pos.ne'
    rwa [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hne, one_mul] at htmp
  exact hQ_le_r.trans_lt hdense_mul

end Group

/-! ### 2. Nonabelian proper-subset non-vacuity witness -/

private def permThreeProdBotSubgroup :
    Subgroup (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)) where
  carrier := univ ×ˢ {(1 : Multiplicative (ZMod 5))}
  one_mem' := ⟨trivial, rfl⟩
  mul_mem' := fun {_ _} hx hy ↦ ⟨trivial, by
    have hx2 : _ = (1 : Multiplicative (ZMod 5)) := hx.2
    have hy2 : _ = (1 : Multiplicative (ZMod 5)) := hy.2
    change _ * _ = 1
    rw [hx2, hy2, mul_one]⟩
  inv_mem' := fun {_} hx ↦ ⟨trivial, by
    have hx2 : _ = (1 : Multiplicative (ZMod 5)) := hx.2
    change _⁻¹ = 1
    rw [hx2, inv_one]⟩

private lemma permThreeWitness_inv_mul_mul_eq :
    let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let g : Multiplicative (ZMod 5) := Multiplicative.ofAdd 1
    let A₀ : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)) := {(s, 1), (s, g)}
    A₀⁻¹ * A₀ * (permThreeProdBotSubgroup : Set _) =
      univ ×ˢ ({1, g, g⁻¹} : Set (Multiplicative (ZMod 5))) := by
  intro s g A₀
  ext ⟨τ, z⟩
  rw [mem_prod]
  simp only [mem_univ, true_and, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨w, ⟨u, hu, v, hv, rfl⟩, h, hh, hprod⟩
    have hh2 : h.2 = 1 := hh.2
    have hz_eq : (u.2 * v.2) * h.2 = z := congrArg Prod.snd hprod
    rw [hh2, mul_one] at hz_eq
    have hu' : u⁻¹ ∈ A₀ := mem_inv.mp hu
    rcases hu' with hu1 | hug <;> rcases hv with rfl | rfl
    · left
      have hu2 : u.2 = 1 := inv_eq_one.mp (congrArg Prod.snd hu1)
      change u.2 * 1 = z at hz_eq
      rw [hu2, mul_one] at hz_eq
      exact hz_eq.symm
    · right; left
      have hu2 : u.2 = 1 := inv_eq_one.mp (congrArg Prod.snd hu1)
      change u.2 * g = z at hz_eq
      rw [hu2, one_mul] at hz_eq
      exact hz_eq.symm
    · right; right
      have hu2 : u.2 = g⁻¹ := inv_eq_iff_eq_inv.mp (congrArg Prod.snd hug)
      change u.2 * 1 = z at hz_eq
      rw [hu2, mul_one] at hz_eq
      exact hz_eq.symm
    · left
      have hu2 : u.2 = g⁻¹ := inv_eq_iff_eq_inv.mp (congrArg Prod.snd hug)
      change u.2 * g = z at hz_eq
      rw [hu2, inv_mul_cancel] at hz_eq
      exact hz_eq.symm
  · have hh_mem : (τ, (1 : Multiplicative (ZMod 5))) ∈
        (permThreeProdBotSubgroup : Set _) := ⟨trivial, rfl⟩
    rintro (rfl | rfl | rfl)
    · refine ⟨(1, 1), ?_, (τ, 1), hh_mem, Prod.ext (one_mul τ) (one_mul 1)⟩
      exact ⟨(s, 1)⁻¹, inv_mem_inv.mpr (Or.inl rfl), (s, 1), Or.inl rfl,
        Prod.ext (inv_mul_cancel s) (inv_mul_cancel 1)⟩
    · refine ⟨(1, g), ?_, (τ, 1), hh_mem, Prod.ext (one_mul τ) (mul_one g)⟩
      exact ⟨(s, 1)⁻¹, inv_mem_inv.mpr (Or.inl rfl), (s, g), Or.inr rfl,
        Prod.ext (inv_mul_cancel s) (by change (1 : Multiplicative (ZMod 5))⁻¹ * g = g; simp)⟩
    · refine ⟨(1, g⁻¹), ?_, (τ, 1), hh_mem, Prod.ext (one_mul τ) (mul_one g⁻¹)⟩
      exact ⟨(s, g)⁻¹, inv_mem_inv.mpr (Or.inr rfl), (s, 1), Or.inl rfl,
        Prod.ext (inv_mul_cancel s) (mul_one g⁻¹)⟩

/-- Concrete nonabelian witness for
`Set.ncard_inv_mul_self_lt_two_sub_inv_succ_of_normalizer_coset_cover` in
`Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)`: taking `n = 2`, the nonabelian order-six subgroup
`H = ⊤ × ⊥`, a two-element set `A₀`, and the `11`-element strict subset
`A = (A₀ * H) \ {(1, 1)} ⊂ A₀ * H` yields `(A⁻¹ * A).ncard = 18 < 55 / 3 < 22`. -/
theorem exists_nonabelian_normalizer_coset_cover_lt_two_sub_inv_succ :
    ∃ (A : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))) (n : ℕ)
      (H : Subgroup (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)))
      (A₀ : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))),
      (∃ g₁ ∈ H, ∃ g₂ ∈ H, g₁ * g₂ ≠ g₂ * g₁) ∧
      A.Finite ∧ 0 < n ∧
      (H : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))).Finite ∧
      A₀ ⊆ A ∧ A₀.ncard ≤ n ∧
      (∃ x : Equiv.Perm (Fin 3) × Multiplicative (ZMod 5),
        A₀ ⊆ x • (Subgroup.normalizer
          (H : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))) :
            Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)))) ∧
      A ⊂ A₀ * (H : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))) ∧
      (A₀ * (H : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)))).ncard =
        A₀.ncard * (H : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))).ncard ∧
      (2 - 1 / ((n : ℝ) + 1))⁻¹ * (2 * (A₀.ncard : ℝ) - 1) *
        (H : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))).ncard < A.ncard ∧
      ((A⁻¹ * A).ncard : ℝ) < 2 * A.ncard ∧
      ((A⁻¹ * A).ncard : ℝ) < (2 - 1 / ((n : ℝ) + 1)) * A.ncard := by
  let G := Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let g : Multiplicative (ZMod 5) := Multiplicative.ofAdd 1
  let A₀ : Set G := {(s, 1), (s, g)}
  let A : Set G := (A₀ * (permThreeProdBotSubgroup : Set G)) \ {(1, 1)}
  have huniv_perm : (univ : Set (Equiv.Perm (Fin 3))).ncard = 6 := by
    rw [ncard_univ, Nat.card_eq_fintype_card]
    decide
  have hH_coe : (permThreeProdBotSubgroup : Set G) =
      univ ×ˢ {(1 : Multiplicative (ZMod 5))} := rfl
  have hH_fin : (permThreeProdBotSubgroup : Set G).Finite :=
    finite_univ.prod (finite_singleton 1)
  have hH_card : (permThreeProdBotSubgroup : Set G).ncard = 6 := by
    rw [hH_coe, ncard_prod, huniv_perm, ncard_singleton]
  have hg_ne_one : g ≠ 1 := by decide
  have hs_ne_one : s ≠ 1 := by decide
  have hA₀_card : A₀.ncard = 2 :=
    ncard_pair (fun h ↦ hg_ne_one (Prod.mk.inj h).2.symm)
  have hA₀H_eq : A₀ * (permThreeProdBotSubgroup : Set G) =
      univ ×ˢ ({1, g} : Set (Multiplicative (ZMod 5))) := by
    ext ⟨τ, z⟩
    rw [mem_prod]
    simp only [mem_univ, true_and, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨u, hu, v, hv, hprod⟩
      have hv2 : v.2 = 1 := hv.2
      have hz_eq : u.2 * v.2 = z := congrArg Prod.snd hprod
      rcases hu with rfl | rfl
      · left
        change (1 : Multiplicative (ZMod 5)) * v.2 = z at hz_eq
        rw [hv2, mul_one] at hz_eq
        exact hz_eq.symm
      · right
        change g * v.2 = z at hz_eq
        rw [hv2, mul_one] at hz_eq
        exact hz_eq.symm
    · rintro (rfl | rfl)
      · exact ⟨(s, 1), Or.inl rfl, (s⁻¹ * τ, 1), ⟨trivial, rfl⟩,
          Prod.ext (mul_inv_cancel_left s τ) (mul_one 1)⟩
      · exact ⟨(s, g), Or.inr rfl, (s⁻¹ * τ, 1), ⟨trivial, rfl⟩,
          Prod.ext (mul_inv_cancel_left s τ) (mul_one g)⟩
  have hA₀H_fin : (A₀ * (permThreeProdBotSubgroup : Set G)).Finite := by
    rw [hA₀H_eq]
    exact finite_univ.prod ((finite_singleton g).insert 1)
  have hA₀H_card_val : (A₀ * (permThreeProdBotSubgroup : Set G)).ncard = 12 := by
    rw [hA₀H_eq, ncard_prod, huniv_perm, ncard_pair hg_ne_one.symm]
  have hone_mem : ((1 : Equiv.Perm (Fin 3)), (1 : Multiplicative (ZMod 5))) ∈
      A₀ * (permThreeProdBotSubgroup : Set G) := by
    rw [hA₀H_eq]
    exact ⟨trivial, Or.inl rfl⟩
  have hA_fin : A.Finite := hA₀H_fin.sdiff
  have hA_card : A.ncard = 11 := by
    change ((A₀ * (permThreeProdBotSubgroup : Set G)) \ {(1, 1)}).ncard = 11
    rw [ncard_sdiff_singleton_of_mem hone_mem, hA₀H_card_val]
  have hA₀_sub : A₀ ⊆ A := by
    rintro _ (rfl | rfl)
    · refine ⟨?_, fun h ↦ hs_ne_one (Prod.mk.inj (mem_singleton_iff.mp h)).1⟩
      rw [hA₀H_eq]
      exact ⟨trivial, Or.inl rfl⟩
    · refine ⟨?_, fun h ↦ hs_ne_one (Prod.mk.inj (mem_singleton_iff.mp h)).1⟩
      rw [hA₀H_eq]
      exact ⟨trivial, Or.inr rfl⟩
  have hA_ssub : A ⊂ A₀ * (permThreeProdBotSubgroup : Set G) :=
    ⟨sdiff_subset, fun hsub ↦ (hsub hone_mem).2 rfl⟩
  have hA₀_coset : ∃ x : G,
      A₀ ⊆ x • (Subgroup.normalizer (permThreeProdBotSubgroup : Set G) : Set G) := by
    refine ⟨1, ?_⟩
    rw [one_smul]
    intro y _
    rw [SetLike.mem_coe, Subgroup.mem_normalizer_iff]
    rintro ⟨σ, z⟩
    change (σ, z) ∈ univ ×ˢ {(1 : Multiplicative (ZMod 5))} ↔
      (y.1 * σ * y.1⁻¹, y.2 * z * y.2⁻¹) ∈ univ ×ˢ {(1 : Multiplicative (ZMod 5))}
    simp only [mem_prod, mem_univ, mem_singleton_iff, true_and]
    constructor
    · rintro rfl
      rw [mul_one, mul_inv_cancel]
    · intro hconj
      calc
        z = y.2⁻¹ * ((y.2 * z * y.2⁻¹) * y.2) := by
          rw [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
        _ = y.2⁻¹ * (1 * y.2) := by rw [hconj]
        _ = 1 := by rw [one_mul, inv_mul_cancel]
  have hA₀H_card : (A₀ * (permThreeProdBotSubgroup : Set G)).ncard =
      A₀.ncard * (permThreeProdBotSubgroup : Set G).ncard := by
    rw [hA₀H_card_val, hA₀_card, hH_card]
  have hA_dense : (2 - 1 / ((2 : ℝ) + 1))⁻¹ * (2 * (A₀.ncard : ℝ) - 1) *
      (permThreeProdBotSubgroup : Set G).ncard < A.ncard := by
    rw [hA₀_card, hH_card, hA_card]
    norm_num
  have hn : 0 < (2 : ℕ) := by decide
  have hA₀_le : A₀.ncard ≤ 2 := hA₀_card.le
  have hQ_eq : A⁻¹ * A = A₀⁻¹ * A₀ * (permThreeProdBotSubgroup : Set G) :=
    inv_mul_self_eq_of_normalizer_coset_cover hA_fin hn hH_fin hA₀_sub hA₀_le hA₀_coset
      hA_ssub.subset hA₀H_card hA_dense
  have h3_card : ({1, g, g⁻¹} : Set (Multiplicative (ZMod 5))).ncard = 3 := by
    have h1_not : (1 : Multiplicative (ZMod 5)) ∉ ({g, g⁻¹} : Set _) := by
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨hg_ne_one.symm, by decide⟩
    have hg_ne_inv : g ≠ g⁻¹ := by decide
    rw [ncard_insert_of_notMem h1_not, ncard_pair hg_ne_inv]
  have hQ_card : (A⁻¹ * A).ncard = 18 := by
    rw [hQ_eq, permThreeWitness_inv_mul_mul_eq, ncard_prod, huniv_perm, h3_card]
  have hQ_lt_two : ((A⁻¹ * A).ncard : ℝ) < 2 * A.ncard := by
    rw [hQ_card, hA_card]
    norm_num
  have hnonab : ∃ g₁ ∈ permThreeProdBotSubgroup, ∃ g₂ ∈ permThreeProdBotSubgroup,
      g₁ * g₂ ≠ g₂ * g₁ := by
    refine ⟨(Equiv.swap 0 1, 1), ⟨trivial, rfl⟩, (Equiv.swap 1 2, 1), ⟨trivial, rfl⟩, ?_⟩
    intro heq
    have hperm : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 =
        Equiv.swap 1 2 * Equiv.swap 0 1 :=
      (Prod.mk.inj heq).1
    revert hperm
    decide
  exact ⟨A, 2, permThreeProdBotSubgroup, A₀, hnonab, hA_fin, hn, hH_fin, hA₀_sub, hA₀_le,
    hA₀_coset, hA_ssub, hA₀H_card, hA_dense, hQ_lt_two,
    ncard_inv_mul_self_lt_two_sub_inv_succ_of_normalizer_coset_cover hA_fin hn hH_fin hA₀_sub
      hA₀_le hA₀_coset hA_ssub.subset hA₀H_card hA_dense hQ_lt_two⟩

/-! ### 3. Positive `n = 1` case of the quotient-set doubling conjecture -/

/-- The `n = 1` case of the quotient-set doubling conjecture: for any finite subset `A` of a group
`G` satisfying `(A⁻¹ * A).ncard < (2 - 1 / (1 + 1)) * A.ncard`, the quotient set `A⁻¹ * A` is the
carrier of a finite subgroup `H ≤ G`, and choosing `A₀ = {a₀}` for any `a₀ ∈ A` satisfies all
clauses of the normalizer-coset cover characterization and quotient-set formulas. -/
theorem exists_normalizer_coset_cover_of_ncard_inv_mul_self_lt_three_halves
    {G : Type*} [Group G] {A : Set G} (hA : A.Finite)
    (hQ : ((A⁻¹ * A).ncard : ℝ) < (2 - 1 / ((1 : ℝ) + 1)) * A.ncard) :
    ∃ (H : Subgroup G) (A₀ : Set G),
      (H : Set G).Finite ∧
      A₀ ⊆ A ∧
      A₀.ncard ≤ 1 ∧
      (∃ x : G, A₀ ⊆ x • (Subgroup.normalizer (H : Set G) : Set G)) ∧
      A ⊆ A₀ * (H : Set G) ∧
      (A₀ * (H : Set G)).ncard = A₀.ncard * (H : Set G).ncard ∧
      (2 - 1 / ((1 : ℝ) + 1))⁻¹ * (2 * (A₀.ncard : ℝ) - 1) * (H : Set G).ncard < A.ncard ∧
      A⁻¹ * A = A₀⁻¹ * A₀ * (H : Set G) ∧
      (A⁻¹ * A).ncard = (2 * A₀.ncard - 1) * (H : Set G).ncard := by
  have h2Q_lt : 2 * (A⁻¹ * A).ncard < 3 * A.ncard := by
    have hlt_r : ((2 * (A⁻¹ * A).ncard : ℕ) : ℝ) < ((3 * A.ncard : ℕ) : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_lt.mp hlt_r
  have hA_pos : 0 < A.ncard := by omega
  obtain ⟨a₀, ha₀⟩ := (ncard_pos hA).mp hA_pos
  have hAinv_card : A⁻¹.ncard = A.ncard := by
    rw [← image_inv_eq_inv, ncard_image_of_injective A inv_injective]
  have hconv_gt : ∀ {g : G}, g ∈ A⁻¹ * A → A.ncard < 2 * A⁻¹.convolution A g := by
    intro g hg
    have hkw := ncard_add_ncard_le_ncard_mul_add_convolution hA.inv hA hg
    rw [hAinv_card] at hkw
    omega
  have hskew : ∀ {g₁ g₂ : G}, g₁ ∈ A⁻¹ * A → g₂ ∈ A⁻¹ * A → g₂⁻¹ * g₁ ∈ A⁻¹ * A := by
    intro g₁ g₂ hg₁ hg₂
    let T₁ : Set G := A⁻¹ ∩ (g₁ • A⁻¹)
    let T₂ : Set G := A⁻¹ ∩ (g₂ • A⁻¹)
    have hT₁_card : T₁.ncard = A⁻¹.convolution A g₁ := ncard_inter_smul_inv A⁻¹ A g₁
    have hT₂_card : T₂.ncard = A⁻¹.convolution A g₂ := ncard_inter_smul_inv A⁻¹ A g₂
    have hT₁_fin : T₁.Finite := hA.inv.inter_of_left _
    have hT₂_fin : T₂.Finite := hA.inv.inter_of_left _
    have hunion_le : (T₁ ∪ T₂).ncard ≤ A.ncard :=
      hAinv_card ▸ ncard_le_ncard (union_subset inter_subset_left inter_subset_left) hA.inv
    have hsum := ncard_union_add_ncard_inter T₁ T₂ hT₁_fin hT₂_fin
    have hc₁ := hconv_gt hg₁
    have hc₂ := hconv_gt hg₂
    have hinter_pos : 0 < (T₁ ∩ T₂).ncard := by omega
    obtain ⟨u, ⟨-, hu₁⟩, ⟨-, hu₂⟩⟩ :=
      (ncard_pos (hT₁_fin.inter_of_left T₂)).mp hinter_pos
    obtain ⟨v₁, hv₁, rfl⟩ := mem_smul_set.mp hu₁
    obtain ⟨v₂, hv₂, huv⟩ := mem_smul_set.mp hu₂
    have heq : g₂⁻¹ * g₁ = v₂ * v₁⁻¹ := by
      have hm : g₂ * v₂ = g₁ * v₁ := huv
      calc
        g₂⁻¹ * g₁ = g₂⁻¹ * (g₁ * v₁) * v₁⁻¹ := by group
        _ = g₂⁻¹ * (g₂ * v₂) * v₁⁻¹ := by rw [← hm]
        _ = v₂ * v₁⁻¹ := by group
    exact heq ▸ mul_mem_mul hv₂ (mem_inv.mp hv₁)
  have hone_Q : (1 : G) ∈ A⁻¹ * A := by
    have hprod : a₀⁻¹ * a₀ = 1 := inv_mul_cancel a₀
    exact hprod ▸ mul_mem_mul (inv_mem_inv.mpr ha₀) ha₀
  have hinv_Q : ∀ {x : G}, x ∈ A⁻¹ * A → x⁻¹ ∈ A⁻¹ * A := by
    intro x hx
    simpa using hskew hone_Q hx
  let H : Subgroup G :=
    { carrier := A⁻¹ * A
      one_mem' := hone_Q
      mul_mem' := fun {x y} hx hy ↦ by simpa using hskew hy (hinv_Q hx)
      inv_mem' := fun {x} hx ↦ hinv_Q hx }
  have hH_coe : (H : Set G) = A⁻¹ * A := rfl
  let A₀ : Set G := {a₀}
  have hA₀H_eq : A₀ * (H : Set G) = a₀ • (H : Set G) := singleton_mul
  refine ⟨H, A₀, hA.inv.mul hA, singleton_subset_iff.mpr ha₀, (ncard_singleton a₀).le,
    ⟨a₀, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [singleton_subset_iff]
    exact ⟨1, (Subgroup.normalizer (H : Set G)).one_mem, mul_one a₀⟩
  · intro a ha
    have hmem : a₀⁻¹ * a ∈ (H : Set G) := mul_mem_mul (inv_mem_inv.mpr ha₀) ha
    have heq : a₀ * (a₀⁻¹ * a) = a := mul_inv_cancel_left a₀ a
    exact heq ▸ mul_mem_mul (mem_singleton a₀) hmem
  · rw [hA₀H_eq, ← image_smul, ncard_image_of_injective _ (MulAction.injective a₀),
      ncard_singleton, one_mul]
  · rw [ncard_singleton, hH_coe]
    linarith
  · have hA₀_inv_mul : A₀⁻¹ * A₀ = {(1 : G)} := by
      simp [A₀]
    rw [hA₀_inv_mul]
    simp [hH_coe]
  · rw [ncard_singleton, hH_coe]
    simp

end Set

/-! ### 4. Refutation of the quotient-set doubling conjecture for all `n ≥ 2` -/

namespace DihedralGroup

open _root_.DihedralGroup

private lemma inv_mul_self_lt_two_sub_inv_succ_selfInvQuotientSet_zero {n : ℕ} (hn : 2 ≤ n) :
    (((selfInvQuotientSet 0)⁻¹ * selfInvQuotientSet 0).ncard : ℝ) <
      (2 - 1 / ((n : ℝ) + 1)) * (selfInvQuotientSet 0).ncard := by
  have h2 : (2 : ZMod 0) ≠ 0 := two_ne_zero
  rw [ncard_inv_mul_self_selfInvQuotientSet h2, ncard_selfInvQuotientSet h2]
  have hn_r : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := hn1_pos.ne'
  suffices hmul : ((n : ℝ) + 1) * (6 : ℝ) <
      ((n : ℝ) + 1) * ((2 - 1 / ((n : ℝ) + 1)) * (4 : ℝ)) from
    lt_of_mul_lt_mul_left hmul hn1_pos.le
  have hrhs : ((n : ℝ) + 1) * ((2 - 1 / ((n : ℝ) + 1)) * (4 : ℝ)) = 8 * (n : ℝ) + 4 := by
    field_simp [hn1_ne]
    ring
  rw [hrhs]
  linarith

private lemma ncard_coe_eq_one_and_ncard_eq_four_of_cover_selfInvQuotientSet_zero
    {H : Subgroup (DihedralGroup 0)} {A₀ : Set (DihedralGroup 0)}
    (hH : (H : Set (DihedralGroup 0)).Finite)
    (hA₀_sub : A₀ ⊆ selfInvQuotientSet 0)
    (hA₀_coset : ∃ x : DihedralGroup 0,
      A₀ ⊆ x • (Subgroup.normalizer (H : Set (DihedralGroup 0)) : Set (DihedralGroup 0)))
    (hA_sub : selfInvQuotientSet 0 ⊆ A₀ * (H : Set (DihedralGroup 0)))
    (hA₀H_card : (A₀ * (H : Set (DihedralGroup 0))).ncard =
      A₀.ncard * (H : Set (DihedralGroup 0)).ncard) :
    (H : Set (DihedralGroup 0)).ncard = 1 ∧ A₀.ncard = 4 := by
  have h2 : (2 : ZMod 0) ≠ 0 := two_ne_zero
  have hA_fin : (selfInvQuotientSet 0).Finite := finite_selfInvQuotientSet 0
  have hA_card : (selfInvQuotientSet 0).ncard = 4 := ncard_selfInvQuotientSet h2
  have hH_pos : 0 < (H : Set (DihedralGroup 0)).ncard :=
    (Set.ncard_pos hH).mpr ⟨1, H.one_mem⟩
  have hH_le : (H : Set (DihedralGroup 0)).ncard ≤ 2 :=
    ncard_le_two_of_finite_subgroup_zero hH
  have hH_cases : (H : Set (DihedralGroup 0)).ncard = 1 ∨
      (H : Set (DihedralGroup 0)).ncard = 2 := by omega
  rcases hH_cases with hH1 | hH2
  · refine ⟨hH1, ?_⟩
    have hA₀_fin : A₀.Finite := hA_fin.subset hA₀_sub
    have hle4 : A₀.ncard ≤ 4 := hA_card ▸ Set.ncard_le_ncard hA₀_sub hA_fin
    have hge4 : 4 ≤ A₀.ncard := by
      have hcov : (selfInvQuotientSet 0).ncard ≤ (A₀ * (H : Set (DihedralGroup 0))).ncard :=
        Set.ncard_le_ncard hA_sub (hA₀_fin.mul hH)
      rw [hA_card, hA₀H_card, hH1, mul_one] at hcov
      exact hcov
    omega
  · exfalso
    have hnorm : Subgroup.normalizer (H : Set (DihedralGroup 0)) = H :=
      normalizer_eq_self_of_ncard_eq_two_zero hH hH2
    obtain ⟨x, hx⟩ := hA₀_coset
    rw [hnorm] at hx
    have hsub_coset : selfInvQuotientSet 0 ⊆ x • (H : Set (DihedralGroup 0)) := by
      intro y hy
      obtain ⟨a₀, ha₀, h, hh, rfl⟩ := Set.mem_mul.mp (hA_sub hy)
      obtain ⟨h₀, hh₀, rfl⟩ := Set.mem_smul_set.mp (hx ha₀)
      exact ⟨h₀ * h, H.mul_mem hh₀ hh, by simp [smul_eq_mul, mul_assoc]⟩
    have hcoset_card : (x • (H : Set (DihedralGroup 0))).ncard = 2 := by
      rw [← Set.image_smul, Set.ncard_image_of_injective _ (MulAction.injective x), hH2]
    have hle2 : (selfInvQuotientSet 0).ncard ≤ (x • (H : Set (DihedralGroup 0))).ncard :=
      Set.ncard_le_ncard hsub_coset (hH.map _)
    rw [hA_card, hcoset_card] at hle2
    omega

/-- For every integer `n ≥ 2`, the four-element subset `selfInvQuotientSet 0` of `DihedralGroup 0`
is finite and satisfies `(A⁻¹ * A).ncard < (2 - 1 / (n + 1)) * A.ncard`, yet admits no finite
subgroup `H ≤ DihedralGroup 0` and subset `A₀ ⊆ A` satisfying the normalizer-coset cover conditions
together with the quotient-set formulas `A⁻¹ * A = A₀⁻¹ * A₀ * H` and
`(A⁻¹ * A).ncard = (2 * A₀.ncard - 1) * H.ncard`. -/
theorem not_exists_normalizer_coset_cover_selfInvQuotientSet_zero {n : ℕ} (hn : 2 ≤ n) :
    (selfInvQuotientSet 0).Finite ∧
      (((selfInvQuotientSet 0)⁻¹ * selfInvQuotientSet 0).ncard : ℝ) <
        (2 - 1 / ((n : ℝ) + 1)) * (selfInvQuotientSet 0).ncard ∧
      ¬ ∃ (H : Subgroup (DihedralGroup 0)) (A₀ : Set (DihedralGroup 0)),
        (H : Set (DihedralGroup 0)).Finite ∧
        A₀ ⊆ selfInvQuotientSet 0 ∧
        A₀.ncard ≤ n ∧
        (∃ x : DihedralGroup 0,
          A₀ ⊆ x • (Subgroup.normalizer (H : Set (DihedralGroup 0)) : Set (DihedralGroup 0))) ∧
        selfInvQuotientSet 0 ⊆ A₀ * (H : Set (DihedralGroup 0)) ∧
        (A₀ * (H : Set (DihedralGroup 0))).ncard =
          A₀.ncard * (H : Set (DihedralGroup 0)).ncard ∧
        (2 - 1 / ((n : ℝ) + 1))⁻¹ * (2 * (A₀.ncard : ℝ) - 1) *
          (H : Set (DihedralGroup 0)).ncard < (selfInvQuotientSet 0).ncard ∧
        (selfInvQuotientSet 0)⁻¹ * selfInvQuotientSet 0 =
          A₀⁻¹ * A₀ * (H : Set (DihedralGroup 0)) ∧
        ((selfInvQuotientSet 0)⁻¹ * selfInvQuotientSet 0).ncard =
          (2 * A₀.ncard - 1) * (H : Set (DihedralGroup 0)).ncard := by
  refine ⟨finite_selfInvQuotientSet 0,
    inv_mul_self_lt_two_sub_inv_succ_selfInvQuotientSet_zero hn, ?_⟩
  rintro ⟨H, A₀, hH, hA₀_sub, -, hA₀_coset, hA_sub, hA₀H_card, -, -, hQ_card_eq⟩
  obtain ⟨hH1, hA₀4⟩ :=
    ncard_coe_eq_one_and_ncard_eq_four_of_cover_selfInvQuotientSet_zero hH hA₀_sub hA₀_coset
      hA_sub hA₀H_card
  have hQ6 : ((selfInvQuotientSet 0)⁻¹ * selfInvQuotientSet 0).ncard = 6 :=
    ncard_inv_mul_self_selfInvQuotientSet two_ne_zero
  rw [hQ6, hA₀4, hH1] at hQ_card_eq
  omega

/-- For `n ∈ {2, 3}`, `selfInvQuotientSet 0` in `DihedralGroup 0` satisfies `(A⁻¹ * A).ncard <
(2 - 1 / (n + 1)) * A.ncard` and admits no finite subgroup `H ≤ DihedralGroup 0` and subset
`A₀ ⊆ A` satisfying even the normalizer-coset cover conditions alone (without assuming the two
quotient-set formulas). -/
theorem not_exists_weak_normalizer_coset_cover_selfInvQuotientSet_zero
    {n : ℕ} (hn2 : 2 ≤ n) (hn3 : n ≤ 3) :
    (selfInvQuotientSet 0).Finite ∧
      (((selfInvQuotientSet 0)⁻¹ * selfInvQuotientSet 0).ncard : ℝ) <
        (2 - 1 / ((n : ℝ) + 1)) * (selfInvQuotientSet 0).ncard ∧
      ¬ ∃ (H : Subgroup (DihedralGroup 0)) (A₀ : Set (DihedralGroup 0)),
        (H : Set (DihedralGroup 0)).Finite ∧
        A₀ ⊆ selfInvQuotientSet 0 ∧
        A₀.ncard ≤ n ∧
        (∃ x : DihedralGroup 0,
          A₀ ⊆ x • (Subgroup.normalizer (H : Set (DihedralGroup 0)) : Set (DihedralGroup 0))) ∧
        selfInvQuotientSet 0 ⊆ A₀ * (H : Set (DihedralGroup 0)) ∧
        (A₀ * (H : Set (DihedralGroup 0))).ncard =
          A₀.ncard * (H : Set (DihedralGroup 0)).ncard ∧
        (2 - 1 / ((n : ℝ) + 1))⁻¹ * (2 * (A₀.ncard : ℝ) - 1) *
          (H : Set (DihedralGroup 0)).ncard < (selfInvQuotientSet 0).ncard := by
  refine ⟨finite_selfInvQuotientSet 0,
    inv_mul_self_lt_two_sub_inv_succ_selfInvQuotientSet_zero hn2, ?_⟩
  rintro ⟨H, A₀, hH, hA₀_sub, hA₀_card, hA₀_coset, hA_sub, hA₀H_card, -⟩
  obtain ⟨-, hA₀4⟩ :=
    ncard_coe_eq_one_and_ncard_eq_four_of_cover_selfInvQuotientSet_zero hH hA₀_sub hA₀_coset
      hA_sub hA₀H_card
  omega

/-- Sharpness of the upper bound `n ≤ 3` in
`DihedralGroup.not_exists_weak_normalizer_coset_cover_selfInvQuotientSet_zero`: for every integer
`n ≥ 4`, choosing the trivial subgroup `H = ⊥` and `A₀ = selfInvQuotientSet 0` satisfies all
normalizer-coset cover conditions on `selfInvQuotientSet 0`, while still failing the quotient-size
formula `(A⁻¹ * A).ncard = (2 * A₀.ncard - 1) * H.ncard`. -/
theorem exists_weak_normalizer_coset_cover_selfInvQuotientSet_zero {n : ℕ} (hn : 4 ≤ n) :
    ∃ (H : Subgroup (DihedralGroup 0)) (A₀ : Set (DihedralGroup 0)),
      (H : Set (DihedralGroup 0)).Finite ∧
      A₀ ⊆ selfInvQuotientSet 0 ∧
      A₀.ncard ≤ n ∧
      (∃ x : DihedralGroup 0,
        A₀ ⊆ x • (Subgroup.normalizer (H : Set (DihedralGroup 0)) : Set (DihedralGroup 0))) ∧
      selfInvQuotientSet 0 ⊆ A₀ * (H : Set (DihedralGroup 0)) ∧
      (A₀ * (H : Set (DihedralGroup 0))).ncard =
        A₀.ncard * (H : Set (DihedralGroup 0)).ncard ∧
      (2 - 1 / ((n : ℝ) + 1))⁻¹ * (2 * (A₀.ncard : ℝ) - 1) *
        (H : Set (DihedralGroup 0)).ncard < (selfInvQuotientSet 0).ncard ∧
      ((selfInvQuotientSet 0)⁻¹ * selfInvQuotientSet 0).ncard ≠
        (2 * A₀.ncard - 1) * (H : Set (DihedralGroup 0)).ncard := by
  have h2 : (2 : ZMod 0) ≠ 0 := two_ne_zero
  have hA_card : (selfInvQuotientSet 0).ncard = 4 := ncard_selfInvQuotientSet h2
  have hQ_card : ((selfInvQuotientSet 0)⁻¹ * selfInvQuotientSet 0).ncard = 6 :=
    ncard_inv_mul_self_selfInvQuotientSet h2
  have hbot_coe : ((⊥ : Subgroup (DihedralGroup 0)) : Set (DihedralGroup 0)) = {1} :=
    Subgroup.coe_bot
  have hbot_card : ((⊥ : Subgroup (DihedralGroup 0)) : Set (DihedralGroup 0)).ncard = 1 := by
    rw [hbot_coe, Set.ncard_singleton]
  refine ⟨⊥, selfInvQuotientSet 0, ?_, Set.Subset.rfl, hA_card.symm ▸ hn, ⟨1, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hbot_coe]
    exact Set.finite_singleton 1
  · rw [one_smul]
    intro y _
    rw [SetLike.mem_coe, Subgroup.mem_normalizer_iff]
    intro h
    simp
  · rw [hbot_coe]
    simp
  · rw [hbot_coe, Set.ncard_singleton]
    simp
  · rw [hA_card, hbot_card, Nat.cast_one, mul_one, Set.inv_two_sub_one_div_succ_eq]
    push_cast
    have hn_r : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by linarith
    rw [div_mul_eq_mul_div, div_lt_iff₀ h2n1_pos]
    linarith
  · rw [hQ_card, hA_card, hbot_card]
    decide

end DihedralGroup

end Papers.arxiv_2404_06887
