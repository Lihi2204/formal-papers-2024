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

public import Papers.arxiv_2404_06887.ConjectureSharpness
public import Papers.arxiv_2404_06887.CosetDecomposition
public import Papers.arxiv_2404_06887.StabilizerReduction

/-!
# Full Quotient-Set Structure Theorem, Right-Coset Symmetry, and Abelian Specialization

This module completes the formalization of V. F. Lev's paper *Quotient sets in nonabelian groups*
(`arXiv:2404.06887`) by establishing the lexicographic necessity proof in Section 4
(`\label{s:proof}`), assembling the repaired three-branch characterization and quotient-set
structure theorem (`\label{t:main}`), proving its right-coset formulations for both $A^{-1} A$ and
$A A^{-1}$ (lines 144–146), and deriving the abelian two-branch specialization together with the
commutative $n = 2$ case of the quotient-set doubling conjecture (`\label{j:main}`, line 572):

1. **Lexicographic necessity (`\label{s:proof}`)**: Well-founded lexicographic induction on
   $(|A^{-1} A|, |A^{-1} A| - |A|)$ combining stabilizer extension $A F$ (`StabilizerReduction`),
   divisibility $k = |A| / |F|$ with $k \in \{1, 2\}$ (`Sufficiency`), and half-threshold
   reduction $Q_1 = A.\mathrm{halfRepSet}$ for $k \ge 3$ (`CosetDecomposition`).
2. **Repaired main theorem (`\label{t:main}`)**: Full if-and-only-if classification of finite
   subsets $A \subseteq G$ with $|A^{-1} A| < \frac{5}{3} |A|$ into the single-coset branch, the
   normalizer two-coset branch, and the repaired self-inverse double-coset branch, together with the
   corresponding `Moreover` quotient-set structure assertions.
3. **Right-coset formulations**: Both the conjugate right-coset classification of
   $|A^{-1} A| < \frac{5}{3} |A|$ (including an exact index-two subgroup swap for the self-inverse
   double-coset branch) and the mirrored classification of $|A A^{-1}| < \frac{5}{3} |A|$.
4. **Abelian specialization and $n = 2$ conjecture case**: In any `CommGroup`, the third branch
   vacuously vanishes and the unamended two-branch classification holds, yielding the $n = 2$
   normalizer-coset cover theorem of `\label{j:main}`.

## Main declarations

* `Set.ncard_inv_mul_self_lt_five_thirds_iff`: repaired three-branch if-and-only-if
  classification of finite sets $A \subseteq G$ satisfying $|A^{-1} A| < \frac{5}{3} |A|$.
* `Set.ncard_inv_mul_self_lt_five_thirds_iff_and_structure`: full equivalence attaching the
  `Moreover` quotient-set decomposition to each of the three structural branches.
* `Set.leftCoset_union_leftCoset_eq_rightCoset_union_rightCoset_of_mem_normalizer`,
  `Set.ncard_inv_mul_self_lt_five_thirds_iff_rightCoset`,
  `Set.ncard_mul_inv_self_lt_five_thirds_iff`: right-coset symmetry bridge for normalizer
  two-coset covers, full right-coset equivalence for $|A^{-1} A| < \frac{5}{3} |A|$, and mirrored
  right-coset classification of $|A A^{-1}| < \frac{5}{3} |A|$.
* `Set.ncard_inv_mul_self_lt_five_thirds_iff_of_commGroup`,
  `Set.exists_normalizer_coset_cover_two_of_branches`,
  `Set.exists_normalizer_coset_cover_of_ncard_inv_mul_self_lt_five_thirds`: commutative two-branch
  specialization and the $n = 2$ case of `\label{j:main}`.

## Source correspondence

* `main.tex`, `\label{s:proof}` (lines 355–549):
  `Set.ncard_inv_mul_self_lt_five_thirds_iff`.
* `main.tex`, `\label{t:main}` (lines 121–134):
  `Set.ncard_inv_mul_self_lt_five_thirds_iff`,
  `Set.ncard_inv_mul_self_lt_five_thirds_iff_and_structure`.
* `main.tex`, right-coset symmetry remark (lines 144–146):
  `Set.leftCoset_union_leftCoset_eq_rightCoset_union_rightCoset_of_mem_normalizer`,
  `Set.ncard_inv_mul_self_lt_five_thirds_iff_rightCoset`,
  `Set.ncard_mul_inv_self_lt_five_thirds_iff`.
* `main.tex`, `\label{s:conjecture}` / `\label{j:main}` (lines
  554–564, 572): `Set.ncard_inv_mul_self_lt_five_thirds_iff_of_commGroup`,
  `Set.exists_normalizer_coset_cover_two_of_branches`,
  `Set.exists_normalizer_coset_cover_of_ncard_inv_mul_self_lt_five_thirds`.
-/

public section

open MulOpposite
open scoped Pointwise

namespace Papers.arxiv_2404_06887

namespace Set

open _root_.Set

/-! ### 1. Section 4 lexicographic necessity proof -/

section Necessity

variable {G : Type*} [Group G]

private lemma inv_mul_self_lt_five_thirds_necessity :
    ∀ {A : Set G}, A.Finite →
      ((A⁻¹ * A).ncard : ℝ) < (5 / 3 : ℝ) * A.ncard →
      (∃ (H : Subgroup G) (a : G), (H : Set G).Finite ∧ A ⊆ a • (H : Set G) ∧
        (3 / 5 : ℝ) * (H : Set G).ncard < A.ncard) ∨
      (∃ (H : Subgroup G) (a b : G), (H : Set G).Finite ∧ (a⁻¹ * b) ^ 2 ∉ H ∧
        a⁻¹ * b ∈ Subgroup.normalizer (H : Set G) ∧
        A ⊆ a • (H : Set G) ∪ b • (H : Set G) ∧
        (9 / 5 : ℝ) * (H : Set G).ncard < A.ncard) ∨
      (∃ (H : Subgroup G) (a b : G), (H : Set G).Finite ∧
        a⁻¹ * b ∉ Subgroup.normalizer (H : Set G) ∧
        (DoubleCoset.doubleCoset (a⁻¹ * b) (H : Set G) H).ncard = 2 * (H : Set G).ncard ∧
        DoubleCoset.doubleCoset (a⁻¹ * b) (H : Set G) H =
          DoubleCoset.doubleCoset (b⁻¹ * a) (H : Set G) H ∧
        A ⊆ a • (H : Set G) ∪ b • (H : Set G) ∧
        (9 / 5 : ℝ) * (H : Set G).ncard < A.ncard) := by
  let μ : Set G → ℕ × ℕ := fun S ↦ ((S⁻¹ * S).ncard, (S⁻¹ * S).ncard - S.ncard)
  have hwf : WellFounded (InvImage (Prod.Lex (· < ·) (· < ·)) μ) :=
    InvImage.wf μ (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)
  intro A
  induction A using hwf.induction with
  | h A ih =>
    intro hA hQ
    have hA_le_Q : A.ncard ≤ (A⁻¹ * A).ncard := ncard_le_ncard_inv_mul_self hA
    have hA_pos : 0 < A.ncard := by
      have hQ_nn : (0 : ℝ) ≤ ((A⁻¹ * A).ncard : ℝ) := Nat.cast_nonneg _
      have hA_r : (0 : ℝ) < (A.ncard : ℝ) := by linarith
      exact Nat.cast_pos.mp hA_r
    have hF_fin : (highRepSubgroup A : Set G).Finite := finite_highRepSubgroup hA
    have hF_pos : 0 < (highRepSubgroup A : Set G).ncard :=
      (ncard_pos hF_fin).mpr ⟨1, (highRepSubgroup A).one_mem⟩
    by_cases hAF : A * (highRepSubgroup A : Set G) = A
    · obtain ⟨k, hk⟩ := ncard_highRepSubgroup_dvd_ncard hA hAF
      have hk_pos : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · simp [hk] at hA_pos
        · exact hk_pos
      rcases lt_trichotomy k 2 with hk1 | rfl | hk_ge3
      · have hk_eq : k = 1 := by omega
        rw [hk_eq, mul_one] at hk
        obtain ⟨a, _, hEq, hgt⟩ := eq_leftCoset_of_ncard_eq_ncard_highRepSubgroup hA hAF hk
        exact Or.inl ⟨highRepSubgroup A, a, hF_fin, hEq.subset, hgt⟩
      · obtain ⟨a, _, b, _, hEq, hgt, hQ_le⟩ :=
          eq_union_two_leftCosets_of_ncard_eq_two_mul_highRepSubgroup hA hQ hAF
            (by rw [hk, mul_comm])
        rcases subset_two_leftCosets_trichotomy_of_ncard_inv_mul_self_le_three_mul
            hF_fin hEq.subset hgt hQ_le with ⟨_, _, hbr1⟩ | ⟨hgN, hsq⟩ | ⟨hgN, hdc, hsym⟩
        · exact Or.inl hbr1
        · exact Or.inr (Or.inl ⟨highRepSubgroup A, a, b, hF_fin, hsq, hgN, hEq.subset, hgt⟩)
        · exact Or.inr
            (Or.inr ⟨highRepSubgroup A, a, b, hF_fin, hgN, hdc, hsym, hEq.subset, hgt⟩)
      · have hk3 : 3 * (highRepSubgroup A : Set G).ncard ≤ A.ncard := by rw [hk]; nlinarith
        have hQ₁_fin : (halfRepSet A).Finite := finite_halfRepSet hA
        have hQ₁_ge : A.ncard + (highRepSubgroup A : Set G).ncard ≤ (halfRepSet A).ncard :=
          ncard_add_ncard_highRepSubgroup_le_ncard_halfRepSet hA hQ hAF hk3
        have hA_lt_Q₁ : A.ncard < (halfRepSet A).ncard := by omega
        have hQ₁Q₁_sub : (halfRepSet A)⁻¹ * halfRepSet A ⊆ A⁻¹ * A :=
          inv_mul_self_halfRepSet_subset hA
        have hQ₁Q₁_le : ((halfRepSet A)⁻¹ * halfRepSet A).ncard ≤ (A⁻¹ * A).ncard :=
          ncard_le_ncard hQ₁Q₁_sub (hA.inv.mul hA)
        have hQ₁_lt_ratio :
            (((halfRepSet A)⁻¹ * halfRepSet A).ncard : ℝ) <
              (5 / 3 : ℝ) * (halfRepSet A).ncard := by
          have h1 : (((halfRepSet A)⁻¹ * halfRepSet A).ncard : ℝ) ≤ ((A⁻¹ * A).ncard : ℝ) :=
            Nat.cast_le.mpr hQ₁Q₁_le
          have h2 : (A.ncard : ℝ) < ((halfRepSet A).ncard : ℝ) := Nat.cast_lt.mpr hA_lt_Q₁
          linarith
        have hQ₁_le_Q₁Q₁ : (halfRepSet A).ncard ≤ ((halfRepSet A)⁻¹ * halfRepSet A).ncard :=
          ncard_le_ncard_inv_mul_self hQ₁_fin
        have hlt_μ : InvImage (Prod.Lex (· < ·) (· < ·)) μ (halfRepSet A) A := by
          change Prod.Lex (· < ·) (· < ·) (μ (halfRepSet A)) (μ A)
          rcases lt_or_eq_of_le hQ₁Q₁_le with hlt | heq
          · exact Prod.Lex.left _ _ hlt
          · dsimp only [μ]
            rw [heq]
            refine Prod.Lex.right _ ?_
            rw [heq] at hQ₁_le_Q₁Q₁
            omega
        have h1 : (1 : G) ∈ halfRepSet A := one_mem_halfRepSet hA ((ncard_pos hA).mp hA_pos)
        have hlow : ∀ g ∈ (A⁻¹ * A) \ halfRepSet A, 2 * A⁻¹.convolution A g ≤ A.ncard := by
          intro g ⟨hgQ, hgQ₁⟩
          by_contra hgt
          push Not at hgt
          exact hgQ₁ (mem_halfRepSet_iff.mpr ⟨hgQ, hgt⟩)
        have h_two : ∀ {H : Subgroup G} {a b : G}, (H : Set G).Finite →
            halfRepSet A ⊆ a • (H : Set G) ∪ b • (H : Set G) →
            (9 / 5 : ℝ) * (H : Set G).ncard < (halfRepSet A).ncard →
            ∃ (K : Subgroup G) (c : G), (K : Set G).Finite ∧ A ⊆ c • (K : Set G) ∧
              (3 / 5 : ℝ) * (K : Set G).ncard < A.ncard := by
          intro H a b hH hQ₁_sub hQ₁_gt
          obtain ⟨K, hK, hQ₁_K, hQ₁_gt_K, _⟩ :=
            exists_subgroup_subset_of_subset_two_leftCosets_of_inv_eq_self
              hH h1 (inv_halfRepSet A) hQ₁_sub hQ₁_gt
          obtain ⟨c, _, hc_sub, hc_gt⟩ :=
            exists_subset_leftCoset_of_ncard_lt_of_subset_leftCoset
              hA hQ hK h1 hA_lt_Q₁ hQ₁Q₁_sub hlow (by rwa [one_smul]) hQ₁_gt_K
          exact ⟨K, c, hK, hc_sub, hc_gt⟩
        rcases ih (halfRepSet A) hlt_μ hQ₁_fin hQ₁_lt_ratio with
            ⟨H, x, hH, hQ₁_sub, hQ₁_gt⟩ |
            ⟨H, a, b, hH, _, _, hQ₁_sub, hQ₁_gt⟩ |
            ⟨H, a, b, hH, _, _, _, hQ₁_sub, hQ₁_gt⟩
        · obtain ⟨c, _, hc_sub, hc_gt⟩ :=
            exists_subset_leftCoset_of_ncard_lt_of_subset_leftCoset
              hA hQ hH h1 hA_lt_Q₁ hQ₁Q₁_sub hlow hQ₁_sub hQ₁_gt
          exact Or.inl ⟨H, c, hH, hc_sub, hc_gt⟩
        · exact Or.inl (h_two hH hQ₁_sub hQ₁_gt)
        · exact Or.inl (h_two hH hQ₁_sub hQ₁_gt)
    · have hB_fin : (A * (highRepSubgroup A : Set G)).Finite := finite_mul_highRepSubgroup hA
      have hA_ssub_B : A ⊂ A * (highRepSubgroup A : Set G) :=
        ssubset_iff_subset_ne.mpr ⟨subset_mul_highRepSubgroup A, Ne.symm hAF⟩
      have hA_lt_B : A.ncard < (A * (highRepSubgroup A : Set G)).ncard :=
        ncard_lt_ncard hA_ssub_B hB_fin
      have hBB_eq : (A * (highRepSubgroup A : Set G))⁻¹ * (A * (highRepSubgroup A : Set G)) =
          A⁻¹ * A :=
        inv_mul_self_mul_highRepSubgroup hA
      have hB_lt_ratio :
          (((A * (highRepSubgroup A : Set G))⁻¹ *
              (A * (highRepSubgroup A : Set G))).ncard : ℝ) <
            (5 / 3 : ℝ) * (A * (highRepSubgroup A : Set G)).ncard := by
        rw [hBB_eq]
        have hAB_r : (A.ncard : ℝ) < ((A * (highRepSubgroup A : Set G)).ncard : ℝ) :=
          Nat.cast_lt.mpr hA_lt_B
        linarith
      have hB_le_BB :
          (A * (highRepSubgroup A : Set G)).ncard ≤
            ((A * (highRepSubgroup A : Set G))⁻¹ * (A * (highRepSubgroup A : Set G))).ncard :=
        ncard_le_ncard_inv_mul_self hB_fin
      have hlt_μ :
          InvImage (Prod.Lex (· < ·) (· < ·)) μ (A * (highRepSubgroup A : Set G)) A := by
        change Prod.Lex (· < ·) (· < ·) (μ (A * (highRepSubgroup A : Set G))) (μ A)
        dsimp only [μ]
        rw [hBB_eq]
        refine Prod.Lex.right _ ?_
        rw [hBB_eq] at hB_le_BB
        omega
      rcases ih (A * (highRepSubgroup A : Set G)) hlt_μ hB_fin hB_lt_ratio with
          ⟨H, x, hH, hB_sub, hB_gt⟩ |
          ⟨H, a, b, hH, hsq, hgN, hB_sub, hB_gt⟩ |
          ⟨H, a, b, hH, hgN, hdc, hsym, hB_sub, hB_gt⟩
      · have hBB_H : (A * (highRepSubgroup A : Set G))⁻¹ * (A * (highRepSubgroup A : Set G)) =
            (H : Set G) :=
          (inv_mul_self_eq_and_ncard_lt_five_thirds_of_subset_leftCoset hH hB_sub hB_gt).1
        have hQ_H : (A⁻¹ * A).ncard = (H : Set G).ncard := by rw [← hBB_eq, hBB_H]
        exact Or.inl ⟨H, x, hH, hA_ssub_B.subset.trans hB_sub, by rw [← hQ_H]; linarith⟩
      · have hBB_three : ((A * (highRepSubgroup A : Set G))⁻¹ *
            (A * (highRepSubgroup A : Set G))).ncard = 3 * (H : Set G).ncard :=
          ncard_inv_mul_self_eq_three_mul_of_mem_normalizer hH hB_sub hgN hsq hB_gt
        have hQ_three : (A⁻¹ * A).ncard = 3 * (H : Set G).ncard := by rw [← hBB_eq, hBB_three]
        exact Or.inr (Or.inl ⟨H, a, b, hH, hsq, hgN, hA_ssub_B.subset.trans hB_sub,
          by rw [hQ_three] at hQ; push_cast at hQ; linarith⟩)
      · have hBB_three : ((A * (highRepSubgroup A : Set G))⁻¹ *
            (A * (highRepSubgroup A : Set G))).ncard = 3 * (H : Set G).ncard :=
          (ncard_inv_mul_self_lt_five_thirds_and_eq_union_selfInv_doubleCoset
            hH hB_sub hdc hsym hB_gt).2.2.2
        have hQ_three : (A⁻¹ * A).ncard = 3 * (H : Set G).ncard := by rw [← hBB_eq, hBB_three]
        exact Or.inr (Or.inr ⟨H, a, b, hH, hgN, hdc, hsym, hA_ssub_B.subset.trans hB_sub,
          by rw [hQ_three] at hQ; push_cast at hQ; linarith⟩)

end Necessity

/-! ### 2. Repaired main classification and quotient-set structure theorem -/

section MainTheorem

variable {G : Type*} [Group G]

/-- Repaired three-branch classification of small quotient sets: for any finite subset `A` of a
group `G`, `((A⁻¹ * A).ncard : ℝ) < (5 / 3 : ℝ) * A.ncard` holds if and only if either
1. `A` is densely contained in a single left coset `a • H` of a finite subgroup `H ≤ G` with
   `(3 / 5) * H.ncard < A.ncard`;
2. `A` is densely contained in `a • H ∪ b • H` for a finite subgroup `H ≤ G` with
   `(a⁻¹ * b) ^ 2 ∉ H`, `a⁻¹ * b ∈ Subgroup.normalizer (H : Set G)`, and
   `(9 / 5) * H.ncard < A.ncard`; or
3. `A` is densely contained in `a • H ∪ b • H` for a finite subgroup `H ≤ G` with
   `a⁻¹ * b ∉ Subgroup.normalizer (H : Set G)`,
   `(DoubleCoset.doubleCoset (a⁻¹ * b) (H : Set G) H).ncard = 2 * H.ncard`,
   `DoubleCoset.doubleCoset (a⁻¹ * b) (H : Set G) H =`
   `DoubleCoset.doubleCoset (b⁻¹ * a) (H : Set G) H`, and `(9 / 5) * H.ncard < A.ncard`. -/
theorem ncard_inv_mul_self_lt_five_thirds_iff {A : Set G} (hA : A.Finite) :
    ((A⁻¹ * A).ncard : ℝ) < (5 / 3 : ℝ) * A.ncard ↔
      (∃ (H : Subgroup G) (a : G), (H : Set G).Finite ∧ A ⊆ a • (H : Set G) ∧
        (3 / 5 : ℝ) * (H : Set G).ncard < A.ncard) ∨
      (∃ (H : Subgroup G) (a b : G), (H : Set G).Finite ∧ (a⁻¹ * b) ^ 2 ∉ H ∧
        a⁻¹ * b ∈ Subgroup.normalizer (H : Set G) ∧
        A ⊆ a • (H : Set G) ∪ b • (H : Set G) ∧
        (9 / 5 : ℝ) * (H : Set G).ncard < A.ncard) ∨
      (∃ (H : Subgroup G) (a b : G), (H : Set G).Finite ∧
        a⁻¹ * b ∉ Subgroup.normalizer (H : Set G) ∧
        (DoubleCoset.doubleCoset (a⁻¹ * b) (H : Set G) H).ncard = 2 * (H : Set G).ncard ∧
        DoubleCoset.doubleCoset (a⁻¹ * b) (H : Set G) H =
          DoubleCoset.doubleCoset (b⁻¹ * a) (H : Set G) H ∧
        A ⊆ a • (H : Set G) ∪ b • (H : Set G) ∧
        (9 / 5 : ℝ) * (H : Set G).ncard < A.ncard) := by
  constructor
  · exact inv_mul_self_lt_five_thirds_necessity hA
  · rintro (⟨H, a, hH, hsub, hgt⟩ | ⟨H, a, b, hH, hsq, hnorm, hsub, hgt⟩ |
      ⟨H, a, b, hH, _, hdc, hsym, hsub, hgt⟩)
    · exact (inv_mul_self_eq_and_ncard_lt_five_thirds_of_subset_leftCoset hH hsub hgt).2
    · exact (ncard_inv_mul_self_lt_five_thirds_and_eq_union_doubleCoset_of_mem_normalizer
        hH hsub hnorm hsq hgt).1
    · exact (ncard_inv_mul_self_lt_five_thirds_and_eq_union_selfInv_doubleCoset
        hH hsub hdc hsym hgt).1

/-- Full equivalence for `((A⁻¹ * A).ncard : ℝ) < (5 / 3 : ℝ) * A.ncard` including the exact
quotient-set structure (`A⁻¹ * A = H`, pairwise disjoint union of `H` and two double cosets of size
`H.ncard`, or disjoint union `H ∪ DoubleCoset.doubleCoset (a⁻¹ * b) H H` of cardinality
`3 * H.ncard`) in the three structural branches. -/
theorem ncard_inv_mul_self_lt_five_thirds_iff_and_structure {A : Set G} (hA : A.Finite) :
    ((A⁻¹ * A).ncard : ℝ) < (5 / 3 : ℝ) * A.ncard ↔
      (∃ (H : Subgroup G) (a : G), (H : Set G).Finite ∧ A ⊆ a • (H : Set G) ∧
        (3 / 5 : ℝ) * (H : Set G).ncard < A.ncard ∧ A⁻¹ * A = (H : Set G)) ∨
      (∃ (H : Subgroup G) (a b : G), (H : Set G).Finite ∧ (a⁻¹ * b) ^ 2 ∉ H ∧
        a⁻¹ * b ∈ Subgroup.normalizer (H : Set G) ∧
        A ⊆ a • (H : Set G) ∪ b • (H : Set G) ∧
        (9 / 5 : ℝ) * (H : Set G).ncard < A.ncard ∧
        A⁻¹ * A = (H : Set G) ∪ DoubleCoset.doubleCoset (a⁻¹ * b) (H : Set G) H ∪
          DoubleCoset.doubleCoset (b⁻¹ * a) (H : Set G) H ∧
        Disjoint (H : Set G) (DoubleCoset.doubleCoset (a⁻¹ * b) (H : Set G) H) ∧
        Disjoint (H : Set G) (DoubleCoset.doubleCoset (b⁻¹ * a) (H : Set G) H) ∧
        Disjoint (DoubleCoset.doubleCoset (a⁻¹ * b) (H : Set G) H)
          (DoubleCoset.doubleCoset (b⁻¹ * a) (H : Set G) H) ∧
        (DoubleCoset.doubleCoset (a⁻¹ * b) (H : Set G) H).ncard = (H : Set G).ncard ∧
        (DoubleCoset.doubleCoset (b⁻¹ * a) (H : Set G) H).ncard = (H : Set G).ncard) ∨
      (∃ (H : Subgroup G) (a b : G), (H : Set G).Finite ∧
        a⁻¹ * b ∉ Subgroup.normalizer (H : Set G) ∧
        (DoubleCoset.doubleCoset (a⁻¹ * b) (H : Set G) H).ncard = 2 * (H : Set G).ncard ∧
        DoubleCoset.doubleCoset (a⁻¹ * b) (H : Set G) H =
          DoubleCoset.doubleCoset (b⁻¹ * a) (H : Set G) H ∧
        A ⊆ a • (H : Set G) ∪ b • (H : Set G) ∧
        (9 / 5 : ℝ) * (H : Set G).ncard < A.ncard ∧
        A⁻¹ * A = (H : Set G) ∪ DoubleCoset.doubleCoset (a⁻¹ * b) (H : Set G) H ∧
        Disjoint (H : Set G) (DoubleCoset.doubleCoset (a⁻¹ * b) (H : Set G) H) ∧
        (A⁻¹ * A).ncard = 3 * (H : Set G).ncard) := by
  constructor
  · intro hQ
    rcases (ncard_inv_mul_self_lt_five_thirds_iff hA).mp hQ with
        ⟨H, a, hH, hsub, hgt⟩ |
        ⟨H, a, b, hH, hsq, hnorm, hsub, hgt⟩ |
        ⟨H, a, b, hH, hnot, hdc, hsym, hsub, hgt⟩
    · refine Or.inl ⟨H, a, hH, hsub, hgt,
        (inv_mul_self_eq_and_ncard_lt_five_thirds_of_subset_leftCoset hH hsub hgt).1⟩
    · obtain ⟨_, hEq, hd1, hd2, hd12, hc1, hc2⟩ :=
        ncard_inv_mul_self_lt_five_thirds_and_eq_union_doubleCoset_of_mem_normalizer
          hH hsub hnorm hsq hgt
      exact Or.inr (Or.inl ⟨H, a, b, hH, hsq, hnorm, hsub, hgt, hEq, hd1, hd2, hd12, hc1, hc2⟩)
    · obtain ⟨_, hEq, hd, hcard⟩ :=
        ncard_inv_mul_self_lt_five_thirds_and_eq_union_selfInv_doubleCoset
          hH hsub hdc hsym hgt
      exact Or.inr (Or.inr ⟨H, a, b, hH, hnot, hdc, hsym, hsub, hgt, hEq, hd, hcard⟩)
  · rintro (⟨H, a, hH, hsub, hgt, _⟩ |
      ⟨H, a, b, hH, hsq, hnorm, hsub, hgt, _⟩ |
      ⟨H, a, b, hH, hnot, hdc, hsym, hsub, hgt, _⟩)
    · exact (ncard_inv_mul_self_lt_five_thirds_iff hA).mpr (Or.inl ⟨H, a, hH, hsub, hgt⟩)
    · exact (ncard_inv_mul_self_lt_five_thirds_iff hA).mpr
        (Or.inr (Or.inl ⟨H, a, b, hH, hsq, hnorm, hsub, hgt⟩))
    · exact (ncard_inv_mul_self_lt_five_thirds_iff hA).mpr
        (Or.inr (Or.inr ⟨H, a, b, hH, hnot, hdc, hsym, hsub, hgt⟩))

end MainTheorem

/-! ### 3. Right-coset symmetry and classifications for `A⁻¹ * A` and `A * A⁻¹` -/

section RightCosetSymmetry

variable {G : Type*} [Group G]

private lemma mem_map_conj_iff {H : Subgroup G} {a x : G} :
    x ∈ H.map (MulAut.conj a).toMonoidHom ↔ a⁻¹ * x * a ∈ H := by
  rw [Subgroup.mem_map]
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact ⟨fun ⟨_, hh, hEq⟩ ↦ hEq ▸ by simpa [mul_assoc] using hh,
    fun hx ↦ ⟨a⁻¹ * x * a, hx, by group⟩⟩

private lemma mem_normalizer_map_conj_iff {H : Subgroup G} {a g : G} :
    a * g * a⁻¹ ∈ Subgroup.normalizer ((H.map (MulAut.conj a).toMonoidHom : Subgroup G) : Set G) ↔
      g ∈ Subgroup.normalizer (H : Set G) := by
  rw [Subgroup.mem_normalizer_iff, Subgroup.mem_normalizer_iff]
  constructor
  · intro h x
    have hx := h (a * x * a⁻¹)
    rw [mem_map_conj_iff, mem_map_conj_iff] at hx
    have h1 : a⁻¹ * (a * x * a⁻¹) * a = x := by group
    have h2 : a⁻¹ * (a * g * a⁻¹ * (a * x * a⁻¹) * (a * g * a⁻¹)⁻¹) * a = g * x * g⁻¹ := by group
    rwa [h1, h2] at hx
  · intro h y
    have hy := h (a⁻¹ * y * a)
    rw [mem_map_conj_iff, mem_map_conj_iff]
    have h1 : a⁻¹ * (a * g * a⁻¹ * y * (a * g * a⁻¹)⁻¹) * a = g * (a⁻¹ * y * a) * g⁻¹ := by group
    rwa [h1]

private lemma map_conj_eq_of_inv_mul_mem_normalizer {H : Subgroup G} {a b : G}
    (hnorm : a⁻¹ * b ∈ Subgroup.normalizer (H : Set G)) :
    H.map (MulAut.conj b).toMonoidHom = H.map (MulAut.conj a).toMonoidHom := by
  ext x
  rw [mem_map_conj_iff, mem_map_conj_iff]
  have hmem := Subgroup.mem_normalizer_iff.mp hnorm (b⁻¹ * x * b)
  have hrew : a⁻¹ * b * (b⁻¹ * x * b) * (a⁻¹ * b)⁻¹ = a⁻¹ * x * a := by group
  rwa [hrew] at hmem

private lemma doubleCoset_map_conj {H : Subgroup G} (a g : G) :
    DoubleCoset.doubleCoset (a * g * a⁻¹)
        ((H.map (MulAut.conj a).toMonoidHom : Subgroup G) : Set G)
        (H.map (MulAut.conj a).toMonoidHom) =
      (fun x ↦ a * x * a⁻¹) '' DoubleCoset.doubleCoset g (H : Set G) H := by
  ext z
  rw [DoubleCoset.mem_doubleCoset, mem_image]
  constructor
  · rintro ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    rw [SetLike.mem_coe, mem_map_conj_iff] at hx₁ hx₂
    exact ⟨(a⁻¹ * x₁ * a) * g * (a⁻¹ * x₂ * a),
      DoubleCoset.mem_doubleCoset.mpr ⟨_, hx₁, _, hx₂, rfl⟩, by group⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy
    exact ⟨a * h₁ * a⁻¹, mem_map_conj_iff.mpr (by group; exact hh₁),
      a * h₂ * a⁻¹, mem_map_conj_iff.mpr (by group; exact hh₂), by group⟩

private lemma ncard_doubleCoset_map_conj {H : Subgroup G} (a g : G) :
    (DoubleCoset.doubleCoset (a * g * a⁻¹)
        ((H.map (MulAut.conj a).toMonoidHom : Subgroup G) : Set G)
        (H.map (MulAut.conj a).toMonoidHom)).ncard =
      (DoubleCoset.doubleCoset g (H : Set G) H).ncard := by
  rw [doubleCoset_map_conj]
  exact ncard_image_of_injective _ (fun _ _ h ↦ mul_left_cancel (mul_right_cancel h))

private lemma doubleCoset_map_conj_symm_iff {H : Subgroup G} (a g : G) :
    DoubleCoset.doubleCoset (a * g * a⁻¹)
        ((H.map (MulAut.conj a).toMonoidHom : Subgroup G) : Set G)
        (H.map (MulAut.conj a).toMonoidHom) =
      DoubleCoset.doubleCoset (a * g⁻¹ * a⁻¹)
        ((H.map (MulAut.conj a).toMonoidHom : Subgroup G) : Set G)
        (H.map (MulAut.conj a).toMonoidHom) ↔
      DoubleCoset.doubleCoset g (H : Set G) H = DoubleCoset.doubleCoset g⁻¹ (H : Set G) H := by
  rw [doubleCoset_map_conj, doubleCoset_map_conj]
  exact (image_injective.mpr (fun _ _ h ↦ mul_left_cancel (mul_right_cancel h))).eq_iff

private lemma mem_normalizer_of_conj_image_subset {H : Subgroup G} (hH : (H : Set G).Finite)
    {g : G} (hsub : ∀ x ∈ H, g * x * g⁻¹ ∈ H) :
    g ∈ Subgroup.normalizer (H : Set G) := by
  have hinj : Function.Injective (fun x : G ↦ g * x * g⁻¹) :=
    fun _ _ h ↦ mul_left_cancel (mul_right_cancel h)
  have himg_sub : (fun x ↦ g * x * g⁻¹) '' (H : Set G) ⊆ (H : Set G) := by
    rintro _ ⟨x, hx, rfl⟩; exact hsub x hx
  have himg_eq : (fun x ↦ g * x * g⁻¹) '' (H : Set G) = (H : Set G) :=
    eq_of_subset_of_ncard_le himg_sub (ncard_image_of_injective _ hinj).symm.le hH
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨fun hx ↦ hsub x hx, fun hgx ↦ ?_⟩
  have hgx_img : g * x * g⁻¹ ∈ (fun z ↦ g * z * g⁻¹) '' (H : Set G) := himg_eq.symm ▸ hgx
  obtain ⟨y, hyH, hy_eq⟩ := hgx_img
  exact (hinj hy_eq) ▸ hyH

private lemma index_two_coset_and_normalizer_of_ncard_eq {L H : Subgroup G}
    (hLH : L ≤ H) (hH : (H : Set G).Finite)
    (h2L : 2 * (L : Set G).ncard = (H : Set G).ncard)
    {u : G} (huH : u ∈ H) (huL : u ∉ L) :
    (H : Set G) = (L : Set G) ∪ u • (L : Set G) ∧
      (H : Set G) = (L : Set G) ∪ op u • (L : Set G) ∧
      u ∈ Subgroup.normalizer (L : Set G) ∧
      u ^ 2 ∈ L := by
  have hL_fin : (L : Set G).Finite := hH.subset hLH
  have hdisjL : Disjoint (L : Set G) (u • (L : Set G)) := by
    rw [disjoint_left]
    intro x hxL hxu
    have hux : u⁻¹ * x ∈ L := (mem_leftCoset_iff u).mp hxu
    exact huL ((by group : u = x * (u⁻¹ * x)⁻¹) ▸ L.mul_mem hxL (L.inv_mem hux))
  have hdisjR : Disjoint (L : Set G) (op u • (L : Set G)) := by
    rw [disjoint_left]
    intro x hxL hxu
    have hxu' : x * u⁻¹ ∈ L := (mem_rightCoset_iff u).mp hxu
    exact huL ((by group : u = (x * u⁻¹)⁻¹ * x) ▸ L.mul_mem (L.inv_mem hxu') hxL)
  have hHL : (L : Set G) ∪ u • (L : Set G) = (H : Set G) :=
    eq_of_subset_of_ncard_le
      (union_subset hLH (by rintro _ ⟨l, hl, rfl⟩; exact H.mul_mem huH (hLH hl)))
      (by
        rw [ncard_union_eq hdisjL hL_fin (by rw [← image_smul]; exact hL_fin.image _),
          ← image_smul, ncard_image_of_injective _ (MulAction.injective u)]
        omega) hH
  have hHR : (L : Set G) ∪ op u • (L : Set G) = (H : Set G) :=
    eq_of_subset_of_ncard_le
      (union_subset hLH (by rintro _ ⟨l, hl, rfl⟩; exact H.mul_mem (hLH hl) huH))
      (by
        rw [ncard_union_eq hdisjR hL_fin (by rw [← image_smul]; exact hL_fin.image _),
          ← image_smul, ncard_image_of_injective _ (MulAction.injective (op u))]
        omega) hH
  have huN : u ∈ Subgroup.normalizer (L : Set G) := by
    rw [Subgroup.mem_normalizer_iff_leftCoset_eq_rightCoset]
    have hL_diff : u • (L : Set G) = (H : Set G) \ (L : Set G) := by
      rw [← hHL, union_sdiff_left, hdisjL.sdiff_eq_right]
    have hR_diff : op u • (L : Set G) = (H : Set G) \ (L : Set G) := by
      rw [← hHR, union_sdiff_left, hdisjR.sdiff_eq_right]
    exact hL_diff.trans hR_diff.symm
  have husq : u ^ 2 ∈ L := by
    rcases (hHL ▸ H.inv_mem huH : u⁻¹ ∈ (L : Set G) ∪ u • (L : Set G)) with huinvL | huinv_coset
    · exact False.elim (huL (L.inv_mem_iff.mp huinvL))
    · have h2 : u⁻¹ * u⁻¹ ∈ L := (mem_leftCoset_iff u).mp huinv_coset
      exact (by group : u ^ 2 = (u⁻¹ * u⁻¹)⁻¹) ▸ L.inv_mem h2
  exact ⟨hHL.symm, hHR.symm, huN, husq⟩

private lemma doubleCoset_eq_two_mul_of_unionLeftCosetSubgroup {L : Subgroup G}
    (hL : (L : Set G).Finite) {k u : G} (hkL : k ∉ L)
    (hkN : k ∈ Subgroup.normalizer (L : Set G)) (hksq : k ^ 2 ∈ L)
    (huN : u ∈ Subgroup.normalizer (L : Set G))
    (hu_not : u ∉ Subgroup.normalizer ((Subgroup.unionLeftCosetSubgroup L hkN hksq : Subgroup G) :
      Set G)) :
    let M := Subgroup.unionLeftCosetSubgroup L hkN hksq
    (DoubleCoset.doubleCoset u (M : Set G) M).ncard = 2 * (M : Set G).ncard := by
  intro M
  have hM_fin : (M : Set G).Finite := Subgroup.finite_unionLeftCosetSubgroup hL
  have hM_card : (M : Set G).ncard = 2 * (L : Set G).ncard :=
    Subgroup.ncard_unionLeftCosetSubgroup hL hkL
  have hinter : (op u • (M : Set G)) ∩ (u • (M : Set G)) = u • (L : Set G) := by
    refine Subset.antisymm ?_ ?_
    · rintro z ⟨hzR, hzL⟩
      obtain ⟨x, hxM, rfl⟩ := mem_smul_set.mp hzL
      have huxu : u * x * u⁻¹ ∈ M := (mem_rightCoset_iff u).mp hzR
      by_cases hxL : x ∈ L
      · exact smul_mem_smul_set hxL
      · obtain ⟨l, hlL, rfl⟩ := mem_smul_set.mp
          (((Subgroup.mem_unionLeftCosetSubgroup_iff).mp hxM).resolve_left hxL)
        have huk : u * k * u⁻¹ ∈ M := by
          have hul : u * l⁻¹ * u⁻¹ ∈ L :=
            (Subgroup.mem_normalizer_iff.mp huN l⁻¹).mp (L.inv_mem hlL)
          have hrew : u * k * u⁻¹ = (u * (k * l) * u⁻¹) * (u * l⁻¹ * u⁻¹) := by group
          exact hrew ▸ M.mul_mem huxu ((Subgroup.mem_unionLeftCosetSubgroup_iff).mpr (Or.inl hul))
        exfalso
        refine hu_not (mem_normalizer_of_conj_image_subset hM_fin fun y hyM ↦ ?_)
        rcases (Subgroup.mem_unionLeftCosetSubgroup_iff).mp hyM with hyL | hy_coset
        · exact (Subgroup.mem_unionLeftCosetSubgroup_iff).mpr
            (Or.inl ((Subgroup.mem_normalizer_iff.mp huN y).mp hyL))
        · obtain ⟨l', hl'L, rfl⟩ := mem_smul_set.mp hy_coset
          have hul' : u * l' * u⁻¹ ∈ L := (Subgroup.mem_normalizer_iff.mp huN l').mp hl'L
          have hrew : u * (k • l') * u⁻¹ = (u * k * u⁻¹) * (u * l' * u⁻¹) := by
            simp only [smul_eq_mul]; group
          exact hrew ▸ M.mul_mem huk ((Subgroup.mem_unionLeftCosetSubgroup_iff).mpr (Or.inl hul'))
    · rintro z ⟨l, hlL, rfl⟩
      have hLM : (L : Set G) ⊆ (M : Set G) := fun x hx ↦
        (Subgroup.mem_unionLeftCosetSubgroup_iff).mpr (Or.inl hx)
      have huL_eq : u • (L : Set G) = op u • (L : Set G) :=
        Subgroup.mem_normalizer_iff_leftCoset_eq_rightCoset.mp huN
      exact ⟨smul_set_mono hLM (huL_eq ▸ ⟨l, hlL, rfl⟩), smul_set_mono hLM ⟨l, hlL, rfl⟩⟩
  have hprod := DoubleCoset.ncard_doubleCoset_mul_ncard_rightCoset_inter_leftCoset hM_fin u
  have hinter_card : ((op u • (M : Set G)) ∩ (u • (M : Set G))).ncard = (L : Set G).ncard := by
    rw [hinter, ← image_smul, ncard_image_of_injective _ (MulAction.injective u)]
  have hL_pos : 0 < (L : Set G).ncard := (ncard_pos hL).mpr ⟨1, L.one_mem⟩
  rw [hinter_card, hM_card] at hprod
  rw [hM_card]
  exact Nat.eq_of_mul_eq_mul_right hL_pos (by linarith [hprod])

private lemma selfInv_doubleCoset_of_sq_mem {M : Subgroup G} {u : G} (husq : u ^ 2 ∈ M) :
    DoubleCoset.doubleCoset u (M : Set G) M = DoubleCoset.doubleCoset u⁻¹ (M : Set G) M := by
  have huinv_dc : u⁻¹ ∈ DoubleCoset.doubleCoset u (M : Set G) M :=
    DoubleCoset.mem_doubleCoset.mpr
      ⟨(u ^ 2)⁻¹, M.inv_mem husq, 1, M.one_mem, by rw [sq]; group⟩
  exact (DoubleCoset.doubleCoset_eq_of_mem huinv_dc).symm

private lemma leftCoset_union_swap_rightCoset {H : Subgroup G} (hH : (H : Set G).Finite)
    {g : G} (hgN : g ∉ Subgroup.normalizer (H : Set G))
    (hdc : (DoubleCoset.doubleCoset g (H : Set G) H).ncard = 2 * (H : Set G).ncard)
    (hsymm : DoubleCoset.doubleCoset g (H : Set G) H =
      DoubleCoset.doubleCoset g⁻¹ (H : Set G) H) :
    ∃ (K : Subgroup G) (u : G), (K : Set G).Finite ∧
      (K : Set G).ncard = (H : Set G).ncard ∧
      (H : Set G) ∪ g • (H : Set G) = (K : Set G) ∪ op u • (K : Set G) ∧
      u ∉ Subgroup.normalizer (K : Set G) ∧
      (DoubleCoset.doubleCoset u (K : Set G) K).ncard = 2 * (K : Set G).ncard ∧
      DoubleCoset.doubleCoset u (K : Set G) K = DoubleCoset.doubleCoset u⁻¹ (K : Set G) K := by
  have hg_inv_mem : g⁻¹ ∈ DoubleCoset.doubleCoset g (H : Set G) H :=
    hsymm ▸ DoubleCoset.mem_doubleCoset_self H H g⁻¹
  obtain ⟨h₁, hh₁, h₂, hh₂, hg_eq⟩ := DoubleCoset.mem_doubleCoset.mp hg_inv_mem
  let k : G := g * h₁
  have hkH : k ∉ H := fun hk ↦ hgN (Subgroup.le_normalizer
    ((by simp [k] : g = k * h₁⁻¹) ▸ H.mul_mem hk (H.inv_mem hh₁)))
  have hksq : k ^ 2 ∈ H := by
    have heq : k ^ 2 = h₂⁻¹ * h₁ := by
      calc
        k ^ 2 = (g * (h₁ * g * h₂)) * (h₂⁻¹ * h₁) := by simp [k, sq]; group
        _ = (g * g⁻¹) * (h₂⁻¹ * h₁) := by rw [← hg_eq]
        _ = h₂⁻¹ * h₁ := by group
    exact heq ▸ H.mul_mem (H.inv_mem hh₂) hh₁
  have hk_coset : k • (H : Set G) = g • (H : Set G) :=
    (leftCoset_eq_iff H).mpr (by simpa [k] using H.inv_mem hh₁)
  let L : Subgroup G := H ⊓ H.comap (MulAut.conj k⁻¹).toMonoidHom
  have hLH : L ≤ H := inf_le_left
  have hL_fin : (L : Set G).Finite := hH.subset hLH
  have hL_eq : op g⁻¹ • ((op g • (H : Set G)) ∩ (g • (H : Set G))) = (L : Set G) := by
    ext y
    rw [mem_smul_set_iff_inv_smul_mem, ← op_inv, inv_inv, op_smul_eq_mul, mem_inter_iff,
      mem_rightCoset_iff, mem_leftCoset_iff, SetLike.mem_coe, SetLike.mem_coe, SetLike.mem_coe,
      Subgroup.mem_inf, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
      mul_inv_cancel_right]
    refine and_congr_right fun _ ↦ ?_
    rw [show k⁻¹ * y * k = h₁⁻¹ * (g⁻¹ * (y * g)) * h₁ by simp [k]; group]
    exact ⟨fun h ↦ by simpa [mul_assoc] using H.mul_mem (H.mul_mem (H.inv_mem hh₁) h) hh₁,
      fun h ↦ by
        have hrew : g⁻¹ * (y * g) = h₁ * (h₁⁻¹ * (g⁻¹ * (y * g)) * h₁) * h₁⁻¹ := by group
        exact hrew ▸ H.mul_mem (H.mul_mem hh₁ h) (H.inv_mem hh₁)⟩
  have h2L : 2 * (L : Set G).ncard = (H : Set G).ncard := by
    have hcard_eq : (L : Set G).ncard = ((op g • (H : Set G)) ∩ (g • (H : Set G))).ncard := by
      rw [← hL_eq, ← image_smul, ncard_image_of_injective _ (MulAction.injective (op g⁻¹))]
    have hprod := DoubleCoset.ncard_doubleCoset_mul_ncard_rightCoset_inter_leftCoset hH g
    rw [hdc, ← hcard_eq, sq] at hprod
    have hH_pos : 0 < (H : Set G).ncard := (ncard_pos hH).mpr ⟨1, H.one_mem⟩
    exact Nat.eq_of_mul_eq_mul_left hH_pos (by linarith [hprod])
  have hkN_L : k ∈ Subgroup.normalizer (L : Set G) := by
    rw [Subgroup.mem_normalizer_iff]
    intro x
    simp only [L, Subgroup.mem_inf, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply, inv_inv]
    constructor
    · rintro ⟨hxH, hkx⟩
      have hrew : k * x * k⁻¹ = k ^ 2 * (k⁻¹ * x * k) * (k ^ 2)⁻¹ := by rw [sq]; group
      exact ⟨hrew ▸ H.mul_mem (H.mul_mem hksq hkx) (H.inv_mem hksq), by simpa [mul_assoc] using hxH⟩
    · rintro ⟨hx1, hx2⟩
      have hrew : k⁻¹ * x * k = (k ^ 2)⁻¹ * (k * x * k⁻¹) * k ^ 2 := by group
      exact ⟨by simpa [mul_assoc] using hx2,
        hrew ▸ H.mul_mem (H.mul_mem (H.inv_mem hksq) hx1) hksq⟩
  have hksq_L : k ^ 2 ∈ L := ⟨hksq, by simpa [sq, mul_assoc] using hksq⟩
  let K : Subgroup G := Subgroup.unionLeftCosetSubgroup L hkN_L hksq_L
  have hkL : k ∉ L := fun hk ↦ hkH (hLH hk)
  have hK_fin : (K : Set G).Finite := Subgroup.finite_unionLeftCosetSubgroup hL_fin
  have hK_card : (K : Set G).ncard = (H : Set G).ncard := by
    rw [Subgroup.ncard_unionLeftCosetSubgroup hL_fin hkL, h2L]
  have hL_pos : 0 < (L : Set G).ncard := (ncard_pos hL_fin).mpr ⟨1, L.one_mem⟩
  have hsdiff_pos : 0 < ((H : Set G) \ (L : Set G)).ncard := by
    have hs := ncard_sdiff_add_ncard_of_subset (hLH : (L : Set G) ⊆ (H : Set G)) hH
    omega
  obtain ⟨u, huH, huL⟩ := (ncard_pos hH.sdiff).mp hsdiff_pos
  obtain ⟨hHL_eq, hHR_eq, huN_L, husq_L⟩ :=
    index_two_coset_and_normalizer_of_ncard_eq hLH hH h2L huH huL
  have hcov : (H : Set G) ∪ g • (H : Set G) = (K : Set G) ∪ op u • (K : Set G) := by
    rw [← hk_coset, Subgroup.coe_unionLeftCosetSubgroup]
    have hop_K : op u • ((L : Set G) ∪ k • (L : Set G)) =
        op u • (L : Set G) ∪ k • (op u • (L : Set G)) := by
      ext z
      simp only [mem_smul_set, mem_union, smul_eq_mul, op_smul_eq_mul]
      constructor
      · rintro ⟨w, hw | ⟨l, hl, rfl⟩, rfl⟩
        · exact Or.inl ⟨w, hw, rfl⟩
        · exact Or.inr ⟨l * u, ⟨l, hl, rfl⟩, (mul_assoc k l u).symm⟩
      · rintro (⟨l, hl, rfl⟩ | ⟨_, ⟨l, hl, rfl⟩, rfl⟩)
        · exact ⟨l, Or.inl hl, rfl⟩
        · exact ⟨k * l, Or.inr ⟨l, hl, rfl⟩, mul_assoc k l u⟩
    rw [hop_K]
    ext z
    simp only [mem_union]
    constructor
    · rintro (hzH | ⟨y, hyH, rfl⟩)
      · rcases (hHR_eq ▸ hzH) with hzL | hzu
        · exact Or.inl (Or.inl hzL)
        · exact Or.inr (Or.inl hzu)
      · rcases (hHR_eq ▸ hyH) with hyL | hyu
        · exact Or.inl (Or.inr (smul_mem_smul_set hyL))
        · exact Or.inr (Or.inr (smul_mem_smul_set hyu))
    · rintro ((hzL | hzk) | (hzu | hzk))
      · exact Or.inl (hLH hzL)
      · exact Or.inr (smul_set_mono (hLH : (L : Set G) ⊆ H) hzk)
      · exact Or.inl (hHR_eq ▸ Or.inr hzu)
      · exact Or.inr (smul_set_mono (by rw [hHR_eq]; exact subset_union_right) hzk)
  have hu_notN : u ∉ Subgroup.normalizer (K : Set G) := by
    intro huN
    have huku : u * k * u⁻¹ ∈ K := (Subgroup.mem_normalizer_iff.mp huN k).mp
      ((Subgroup.mem_unionLeftCosetSubgroup_iff).mpr (Or.inr (mem_own_leftCoset _ k)))
    rcases (Subgroup.mem_unionLeftCosetSubgroup_iff).mp huku with hukL | huk_coset
    · exact hkH ((by group : k = u⁻¹ * (u * k * u⁻¹) * u) ▸
        H.mul_mem (H.mul_mem (H.inv_mem huH) (hLH hukL)) huH)
    · obtain ⟨l, hlL, hkl⟩ := mem_smul_set.mp huk_coset
      have hkuk : k⁻¹ * u * k ∈ H := by
        have h1 : u * k * u⁻¹ = k * l := by simpa [smul_eq_mul] using hkl.symm
        have hrew : k⁻¹ * u * k = l * u := by
          calc
            k⁻¹ * u * k = k⁻¹ * (u * k * u⁻¹) * u := by group
            _ = k⁻¹ * (k * l) * u := by rw [h1]
            _ = l * u := by group
        exact hrew ▸ H.mul_mem (hLH hlL) huH
      have hk_inv_N : k⁻¹ ∈ Subgroup.normalizer (H : Set G) := by
        refine mem_normalizer_of_conj_image_subset hH fun y hyH ↦ ?_
        change y ∈ (H : Set G) at hyH
        rw [hHL_eq] at hyH
        rcases hyH with hyL | hyu
        · have hkyL := (Subgroup.mem_normalizer_iff.mp
            ((Subgroup.normalizer (L : Set G)).inv_mem hkN_L) y).mp hyL
          exact hLH (by simpa [mul_assoc] using hkyL)
        · obtain ⟨l', hl'L, rfl⟩ := mem_smul_set.mp hyu
          have hkl' := (Subgroup.mem_normalizer_iff.mp
            ((Subgroup.normalizer (L : Set G)).inv_mem hkN_L) l').mp hl'L
          have hrew : k⁻¹ * (u • l') * (k⁻¹)⁻¹ = (k⁻¹ * u * k) * (k⁻¹ * l' * k) := by
            simp only [smul_eq_mul, inv_inv]; group
          exact hrew ▸ H.mul_mem hkuk (hLH (by simpa [mul_assoc] using hkl'))
      have hkN : k ∈ Subgroup.normalizer (H : Set G) := by
        simpa using (Subgroup.normalizer (H : Set G)).inv_mem hk_inv_N
      exact hgN ((by simp [k] : g = k * h₁⁻¹) ▸
        (Subgroup.normalizer (H : Set G)).mul_mem hkN (Subgroup.le_normalizer (H.inv_mem hh₁)))
  exact ⟨K, u, hK_fin, hK_card, hcov, hu_notN,
    doubleCoset_eq_two_mul_of_unionLeftCosetSubgroup hL_fin hkL hkN_L hksq_L huN_L hu_notN,
    selfInv_doubleCoset_of_sq_mem ((Subgroup.mem_unionLeftCosetSubgroup_iff).mpr (Or.inl husq_L))⟩

private lemma rightCoset_union_swap_leftCoset {K : Subgroup G} (hK : (K : Set G).Finite)
    {g : G} (hgN : g ∉ Subgroup.normalizer (K : Set G))
    (hdc : (DoubleCoset.doubleCoset g (K : Set G) K).ncard = 2 * (K : Set G).ncard)
    (hsymm : DoubleCoset.doubleCoset g (K : Set G) K =
      DoubleCoset.doubleCoset g⁻¹ (K : Set G) K) :
    ∃ (H : Subgroup G) (u : G), (H : Set G).Finite ∧
      (H : Set G).ncard = (K : Set G).ncard ∧
      (K : Set G) ∪ op g • (K : Set G) = (H : Set G) ∪ u • (H : Set G) ∧
      u ∉ Subgroup.normalizer (H : Set G) ∧
      (DoubleCoset.doubleCoset u (H : Set G) H).ncard = 2 * (H : Set G).ncard ∧
      DoubleCoset.doubleCoset u (H : Set G) H = DoubleCoset.doubleCoset u⁻¹ (H : Set G) H := by
  have hg_inv_mem : g⁻¹ ∈ DoubleCoset.doubleCoset g (K : Set G) K :=
    hsymm ▸ DoubleCoset.mem_doubleCoset_self K K g⁻¹
  obtain ⟨k₁, hk₁, k₂, hk₂, hg_eq⟩ := DoubleCoset.mem_doubleCoset.mp hg_inv_mem
  let k : G := k₂ * g
  have hkK : k ∉ K := fun hk ↦ hgN (Subgroup.le_normalizer
    ((by simp [k] : g = k₂⁻¹ * k) ▸ K.mul_mem (K.inv_mem hk₂) hk))
  have hksq : k ^ 2 ∈ K := by
    have heq : k ^ 2 = k₂ * k₁⁻¹ := by
      calc
        k ^ 2 = k₂ * k₁⁻¹ * (k₁ * g * k₂) * g := by simp [k, sq]; group
        _ = k₂ * k₁⁻¹ * g⁻¹ * g := by rw [← hg_eq]
        _ = k₂ * k₁⁻¹ := by group
    exact heq ▸ K.mul_mem hk₂ (K.inv_mem hk₁)
  have hk_coset : op k • (K : Set G) = op g • (K : Set G) :=
    (rightCoset_eq_iff K).mpr ((by simp only [k]; group : g * k⁻¹ = k₂⁻¹) ▸ K.inv_mem hk₂)
  let L : Subgroup G := K ⊓ K.comap (MulAut.conj k).toMonoidHom
  have hLK : L ≤ K := inf_le_left
  have hL_fin : (L : Set G).Finite := hK.subset hLK
  have hL_eq : g⁻¹ • ((op g • (K : Set G)) ∩ (g • (K : Set G))) = (L : Set G) := by
    ext y
    rw [mem_smul_set_iff_inv_smul_mem, inv_inv, smul_eq_mul, mem_inter_iff,
      mem_rightCoset_iff, mem_leftCoset_iff, SetLike.mem_coe, SetLike.mem_coe, SetLike.mem_coe,
      Subgroup.mem_inf, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      inv_mul_cancel_left, and_comm]
    refine and_congr_right fun _ ↦ ?_
    rw [show k * y * k⁻¹ = k₂ * (g * y * g⁻¹) * k₂⁻¹ by simp [k]; group]
    exact ⟨fun h ↦ by simpa [mul_assoc] using K.mul_mem (K.mul_mem hk₂ h) (K.inv_mem hk₂),
      fun h ↦ by
        have hrew : g * y * g⁻¹ = k₂⁻¹ * (k₂ * (g * y * g⁻¹) * k₂⁻¹) * k₂ := by group
        exact hrew ▸ K.mul_mem (K.mul_mem (K.inv_mem hk₂) h) hk₂⟩
  have h2L : 2 * (L : Set G).ncard = (K : Set G).ncard := by
    have hcard_eq : (L : Set G).ncard = ((op g • (K : Set G)) ∩ (g • (K : Set G))).ncard := by
      rw [← hL_eq, ← image_smul, ncard_image_of_injective _ (MulAction.injective g⁻¹)]
    have hprod := DoubleCoset.ncard_doubleCoset_mul_ncard_rightCoset_inter_leftCoset hK g
    rw [hdc, ← hcard_eq, sq] at hprod
    have hK_pos : 0 < (K : Set G).ncard := (ncard_pos hK).mpr ⟨1, K.one_mem⟩
    exact Nat.eq_of_mul_eq_mul_left hK_pos (by linarith [hprod])
  have hkN_L : k ∈ Subgroup.normalizer (L : Set G) := by
    rw [Subgroup.mem_normalizer_iff]
    intro x
    simp only [L, Subgroup.mem_inf, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨hxK, hkx⟩
      have hrew : k * (k * x * k⁻¹) * k⁻¹ = k ^ 2 * x * (k ^ 2)⁻¹ := by rw [sq]; group
      exact ⟨hkx, hrew ▸ K.mul_mem (K.mul_mem hksq hxK) (K.inv_mem hksq)⟩
    · rintro ⟨hx1, hx2⟩
      have hrew : x = (k ^ 2)⁻¹ * (k * (k * x * k⁻¹) * k⁻¹) * k ^ 2 := by rw [sq]; group
      exact ⟨hrew ▸ K.mul_mem (K.mul_mem (K.inv_mem hksq) hx2) hksq, hx1⟩
  have hksq_L : k ^ 2 ∈ L := ⟨hksq, by simpa [sq, mul_assoc] using hksq⟩
  let H : Subgroup G := Subgroup.unionLeftCosetSubgroup L hkN_L hksq_L
  have hkL : k ∉ L := fun hk ↦ hkK (hLK hk)
  have hH_fin : (H : Set G).Finite := Subgroup.finite_unionLeftCosetSubgroup hL_fin
  have hH_card : (H : Set G).ncard = (K : Set G).ncard := by
    rw [Subgroup.ncard_unionLeftCosetSubgroup hL_fin hkL, h2L]
  have hL_pos : 0 < (L : Set G).ncard := (ncard_pos hL_fin).mpr ⟨1, L.one_mem⟩
  have hsdiff_pos : 0 < ((K : Set G) \ (L : Set G)).ncard := by
    have hs := ncard_sdiff_add_ncard_of_subset (hLK : (L : Set G) ⊆ (K : Set G)) hK
    omega
  obtain ⟨u, huK, huL⟩ := (ncard_pos hK.sdiff).mp hsdiff_pos
  obtain ⟨hKL_eq, _, huN_L, husq_L⟩ :=
    index_two_coset_and_normalizer_of_ncard_eq hLK hK h2L huK huL
  have hk_op_eq : k • (L : Set G) = op k • (L : Set G) :=
    Subgroup.mem_normalizer_iff_leftCoset_eq_rightCoset.mp hkN_L
  have hcov : (K : Set G) ∪ op g • (K : Set G) = (H : Set G) ∪ u • (H : Set G) := by
    rw [← hk_coset, Subgroup.coe_unionLeftCosetSubgroup, hk_op_eq]
    have hsmul_H : u • ((L : Set G) ∪ op k • (L : Set G)) =
        u • (L : Set G) ∪ op k • (u • (L : Set G)) := by
      ext z
      simp only [mem_smul_set, mem_union, smul_eq_mul, op_smul_eq_mul]
      constructor
      · rintro ⟨w, hw | ⟨l, hl, rfl⟩, rfl⟩
        · exact Or.inl ⟨w, hw, rfl⟩
        · exact Or.inr ⟨u * l, ⟨l, hl, rfl⟩, mul_assoc u l k⟩
      · rintro (⟨l, hl, rfl⟩ | ⟨_, ⟨l, hl, rfl⟩, rfl⟩)
        · exact ⟨l, Or.inl hl, rfl⟩
        · exact ⟨l * k, Or.inr ⟨l, hl, rfl⟩, (mul_assoc u l k).symm⟩
    rw [hsmul_H]
    ext z
    simp only [mem_union]
    constructor
    · rintro (hzK | ⟨y, hyK, rfl⟩)
      · rcases (hKL_eq ▸ hzK) with hzL | hzu
        · exact Or.inl (Or.inl hzL)
        · exact Or.inr (Or.inl hzu)
      · rcases (hKL_eq ▸ hyK) with hyL | hyu
        · exact Or.inl (Or.inr (smul_mem_smul_set hyL))
        · exact Or.inr (Or.inr (smul_mem_smul_set hyu))
    · rintro ((hzL | hzk) | (hzu | hzk))
      · exact Or.inl (hLK hzL)
      · exact Or.inr (smul_set_mono (hLK : (L : Set G) ⊆ K) hzk)
      · exact Or.inl (hKL_eq ▸ Or.inr hzu)
      · exact Or.inr (smul_set_mono (by rw [hKL_eq]; exact subset_union_right) hzk)
  have hu_notN : u ∉ Subgroup.normalizer (H : Set G) := by
    intro huN
    have hu_inv_N : u⁻¹ ∈ Subgroup.normalizer (H : Set G) :=
      (Subgroup.normalizer (H : Set G)).inv_mem huN
    have huku : u⁻¹ * k * u ∈ H := by
      simpa [inv_inv] using (Subgroup.mem_normalizer_iff.mp hu_inv_N k).mp
        ((Subgroup.mem_unionLeftCosetSubgroup_iff).mpr (Or.inr (mem_own_leftCoset _ k)))
    rcases (Subgroup.mem_unionLeftCosetSubgroup_iff).mp huku with hukL | huk_coset
    · exact hkK ((by group : k = u * (u⁻¹ * k * u) * u⁻¹) ▸
        K.mul_mem (K.mul_mem huK (hLK hukL)) (K.inv_mem huK))
    · rw [hk_op_eq] at huk_coset
      obtain ⟨l, hlL, hkl⟩ := mem_smul_set.mp huk_coset
      have hkuk : k * u * k⁻¹ ∈ K := by
        have h1 : u⁻¹ * k * u = l * k := by simpa [op_smul_eq_mul] using hkl.symm
        have hrew : k * u * k⁻¹ = u * l := by
          calc
            k * u * k⁻¹ = u * (u⁻¹ * k * u) * k⁻¹ := by group
            _ = u * (l * k) * k⁻¹ := by rw [h1]
            _ = u * l := by group
        exact hrew ▸ K.mul_mem huK (hLK hlL)
      have hkN : k ∈ Subgroup.normalizer (K : Set G) := by
        refine mem_normalizer_of_conj_image_subset hK fun y hyK ↦ ?_
        change y ∈ (K : Set G) at hyK
        rw [hKL_eq] at hyK
        rcases hyK with hyL | hyu
        · have hkyL := (Subgroup.mem_normalizer_iff.mp hkN_L y).mp hyL
          exact hLK (by simpa [mul_assoc] using hkyL)
        · obtain ⟨l', hl'L, rfl⟩ := mem_smul_set.mp hyu
          have hkl' := (Subgroup.mem_normalizer_iff.mp hkN_L l').mp hl'L
          have hrew : k * (u • l') * k⁻¹ = (k * u * k⁻¹) * (k * l' * k⁻¹) := by
            simp only [smul_eq_mul]; group
          exact hrew ▸ K.mul_mem hkuk (hLK hkl')
      exact hgN ((by simp [k] : g = k₂⁻¹ * k) ▸
        (Subgroup.normalizer (K : Set G)).mul_mem (Subgroup.le_normalizer (K.inv_mem hk₂)) hkN)
  exact ⟨H, u, hH_fin, hH_card, hcov, hu_notN,
    doubleCoset_eq_two_mul_of_unionLeftCosetSubgroup hL_fin hkL hkN_L hksq_L huN_L hu_notN,
    selfInv_doubleCoset_of_sq_mem ((Subgroup.mem_unionLeftCosetSubgroup_iff).mpr (Or.inl husq_L))⟩

/-- Single-subgroup right-coset duality for normalizer two-coset covers: if
`a⁻¹ * b ∈ Subgroup.normalizer (H : Set G)`, then `a • H ∪ b • H` equals `op a • K ∪ op b • K`
for the conjugate subgroup `K = H.map (MulAut.conj a).toMonoidHom`, with
`b * a⁻¹ ∈ Subgroup.normalizer (K : Set G)` and `(b * a⁻¹) ^ 2 ∈ K ↔ (a⁻¹ * b) ^ 2 ∈ H`. -/
theorem leftCoset_union_leftCoset_eq_rightCoset_union_rightCoset_of_mem_normalizer
    (H : Subgroup G) {a b : G}
    (hnorm : a⁻¹ * b ∈ Subgroup.normalizer (H : Set G)) :
    let K : Subgroup G := H.map (MulAut.conj a).toMonoidHom
    a • (H : Set G) ∪ b • (H : Set G) = op a • (K : Set G) ∪ op b • (K : Set G) ∧
      b * a⁻¹ ∈ Subgroup.normalizer (K : Set G) ∧
      ((b * a⁻¹) ^ 2 ∈ K ↔ (a⁻¹ * b) ^ 2 ∈ H) := by
  intro K
  have hconj_ba : b * a⁻¹ = a * (a⁻¹ * b) * a⁻¹ := by group
  refine ⟨?_, ?_, ?_⟩
  · have ha_eq := Subgroup.leftCoset_eq_rightCoset_conj H a
    have hb_eq := Subgroup.leftCoset_eq_rightCoset_conj H b
    rw [map_conj_eq_of_inv_mul_mem_normalizer hnorm] at hb_eq
    rw [ha_eq, hb_eq]
  · rw [hconj_ba]
    exact mem_normalizer_map_conj_iff.mpr hnorm
  · rw [hconj_ba, show (a * (a⁻¹ * b) * a⁻¹) ^ 2 = a * (a⁻¹ * b) ^ 2 * a⁻¹ by simp [sq]; group,
      mem_map_conj_iff]
    simp [mul_assoc]

/-- Right-coset classification of small quotient sets `A⁻¹ * A`: for any finite subset `A` of a
group `G`, `((A⁻¹ * A).ncard : ℝ) < (5 / 3 : ℝ) * A.ncard` holds if and only if `A` satisfies one
of the three dense right-coset (`op a • K` / `op a • K ∪ op b • K`) branches. -/
theorem ncard_inv_mul_self_lt_five_thirds_iff_rightCoset {A : Set G} (hA : A.Finite) :
    ((A⁻¹ * A).ncard : ℝ) < (5 / 3 : ℝ) * A.ncard ↔
      (∃ (K : Subgroup G) (a : G), (K : Set G).Finite ∧ A ⊆ op a • (K : Set G) ∧
        (3 / 5 : ℝ) * (K : Set G).ncard < A.ncard) ∨
      (∃ (K : Subgroup G) (a b : G), (K : Set G).Finite ∧ (b * a⁻¹) ^ 2 ∉ K ∧
        b * a⁻¹ ∈ Subgroup.normalizer (K : Set G) ∧
        A ⊆ op a • (K : Set G) ∪ op b • (K : Set G) ∧
        (9 / 5 : ℝ) * (K : Set G).ncard < A.ncard) ∨
      (∃ (K : Subgroup G) (a b : G), (K : Set G).Finite ∧
        b * a⁻¹ ∉ Subgroup.normalizer (K : Set G) ∧
        (DoubleCoset.doubleCoset (b * a⁻¹) (K : Set G) K).ncard = 2 * (K : Set G).ncard ∧
        DoubleCoset.doubleCoset (b * a⁻¹) (K : Set G) K =
          DoubleCoset.doubleCoset (a * b⁻¹) (K : Set G) K ∧
        A ⊆ op a • (K : Set G) ∪ op b • (K : Set G) ∧
        (9 / 5 : ℝ) * (K : Set G).ncard < A.ncard) := by
  rw [ncard_inv_mul_self_lt_five_thirds_iff hA]
  constructor
  · rintro (⟨H, a, hH, hsub, hgt⟩ | ⟨H, a, b, hH, hsq, hnorm, hsub, hgt⟩ |
      ⟨H, a, b, hH, hnot, hdc, hsym, hsub, hgt⟩)
    · refine Or.inl ⟨H.map (MulAut.conj a).toMonoidHom, a, Subgroup.finite_map_conj hH a, ?_, ?_⟩
      · rwa [← Subgroup.leftCoset_eq_rightCoset_conj]
      · rwa [Subgroup.ncard_map_conj]
    · obtain ⟨hunion, hnormK, hsq_iff⟩ :=
        leftCoset_union_leftCoset_eq_rightCoset_union_rightCoset_of_mem_normalizer H hnorm
      refine Or.inr (Or.inl ⟨H.map (MulAut.conj a).toMonoidHom, a, b,
        Subgroup.finite_map_conj hH a, hsq_iff.not.mpr hsq, hnormK, hunion ▸ hsub, ?_⟩)
      rwa [Subgroup.ncard_map_conj]
    · obtain ⟨K₀, u, hK₀_fin, hK₀_card, hcov, hu_not, hdc_u, hsym_u⟩ :=
        leftCoset_union_swap_rightCoset hH hnot hdc (by rw [hsym]; congr 1; group)
      let K : Subgroup G := K₀.map (MulAut.conj a).toMonoidHom
      have hcov_ab : a • (H : Set G) ∪ b • (H : Set G) =
          op a • (K : Set G) ∪ op (a * u) • (K : Set G) := by
        have h1 : a • (H : Set G) ∪ b • (H : Set G) =
            a • ((H : Set G) ∪ (a⁻¹ * b) • (H : Set G)) := by
          rw [smul_set_union, smul_smul, mul_inv_cancel_left]
        have h2 : a • ((K₀ : Set G) ∪ op u • (K₀ : Set G)) =
            op a • (K : Set G) ∪ op (a * u) • (K : Set G) := by
          rw [smul_set_union, Subgroup.leftCoset_eq_rightCoset_conj K₀ a]
          congr 1
          ext z
          simp only [mem_smul_set, smul_eq_mul, op_smul_eq_mul, SetLike.mem_coe, K]
          constructor
          · rintro ⟨_, ⟨k₀, hk₀, rfl⟩, rfl⟩
            exact ⟨a * k₀ * a⁻¹, mem_map_conj_iff.mpr (by group; exact hk₀), by group⟩
          · rintro ⟨k, hk, rfl⟩
            exact ⟨(a⁻¹ * k * a) * u, ⟨a⁻¹ * k * a, mem_map_conj_iff.mp hk, rfl⟩, by group⟩
        rw [h1, hcov, h2]
      have hratio : (a * u) * a⁻¹ = a * u * a⁻¹ := rfl
      have hinv_ratio : a * (a * u)⁻¹ = a * u⁻¹ * a⁻¹ := by group
      refine Or.inr (Or.inr ⟨K, a, a * u, Subgroup.finite_map_conj hK₀_fin a, ?_, ?_, ?_,
        hcov_ab ▸ hsub, ?_⟩)
      · rw [hratio]; exact (mem_normalizer_map_conj_iff (H := K₀)).not.mpr hu_not
      · rw [hratio, ncard_doubleCoset_map_conj, Subgroup.ncard_map_conj, hdc_u]
      · rw [hratio, hinv_ratio, doubleCoset_map_conj_symm_iff, hsym_u]
      · rwa [Subgroup.ncard_map_conj, hK₀_card]
  · rintro (⟨K, a, hK, hsub, hgt⟩ | ⟨K, a, b, hK, hsq, hnorm, hsub, hgt⟩ |
      ⟨K, a, b, hK, hnot, hdc, hsym, hsub, hgt⟩)
    · refine Or.inl ⟨K.map (MulAut.conj a⁻¹).toMonoidHom, a, Subgroup.finite_map_conj hK a⁻¹,
        ?_, ?_⟩
      · rwa [← Subgroup.rightCoset_eq_leftCoset_conj_inv]
      · rwa [Subgroup.ncard_map_conj]
    · let H : Subgroup G := K.map (MulAut.conj a⁻¹).toMonoidHom
      have ha_eq := Subgroup.rightCoset_eq_leftCoset_conj_inv K a
      have hb_eq : op b • (K : Set G) = b • (H : Set G) := by
        rw [Subgroup.rightCoset_eq_leftCoset_conj_inv K b]
        congr 1
        ext x
        rw [SetLike.mem_coe, SetLike.mem_coe, mem_map_conj_iff, mem_map_conj_iff, inv_inv]
        have hmem := Subgroup.mem_normalizer_iff.mp
          ((Subgroup.normalizer (K : Set G)).inv_mem hnorm) (b * x * b⁻¹)
        have hrew : (b * a⁻¹)⁻¹ * (b * x * b⁻¹) * ((b * a⁻¹)⁻¹)⁻¹ = a * x * a⁻¹ := by group
        rw [hrew] at hmem
        simpa [inv_inv] using hmem
      have hconj_ab : a⁻¹ * b = a⁻¹ * (b * a⁻¹) * (a⁻¹)⁻¹ := by group
      have hnormH : a⁻¹ * b ∈ Subgroup.normalizer (H : Set G) := by
        rw [hconj_ab]; exact mem_normalizer_map_conj_iff.mpr hnorm
      have hsqH : (a⁻¹ * b) ^ 2 ∉ H := by
        rw [hconj_ab, show (a⁻¹ * (b * a⁻¹) * (a⁻¹)⁻¹) ^ 2 =
            a⁻¹ * (b * a⁻¹) ^ 2 * (a⁻¹)⁻¹ by simp [sq]; group, mem_map_conj_iff, inv_inv]
        simpa [mul_assoc] using hsq
      refine Or.inr (Or.inl ⟨H, a, b, Subgroup.finite_map_conj hK a⁻¹, hsqH, hnormH,
        ha_eq ▸ hb_eq ▸ hsub, ?_⟩)
      rwa [Subgroup.ncard_map_conj]
    · obtain ⟨H₀, u, hH₀_fin, hH₀_card, hcov, hu_not, hdc_u, hsym_u⟩ :=
        rightCoset_union_swap_leftCoset hK hnot hdc (by rw [hsym]; congr 1; group)
      let H : Subgroup G := H₀.map (MulAut.conj a⁻¹).toMonoidHom
      have hcov_ab : op a • (K : Set G) ∪ op b • (K : Set G) =
          a • (H : Set G) ∪ (u * a) • (H : Set G) := by
        have h1 : op a • (K : Set G) ∪ op b • (K : Set G) =
            op a • ((K : Set G) ∪ op (b * a⁻¹) • (K : Set G)) := by
          rw [smul_set_union, smul_smul, ← op_mul, mul_assoc, inv_mul_cancel, mul_one]
        have h2 : op a • ((H₀ : Set G) ∪ u • (H₀ : Set G)) =
            a • (H : Set G) ∪ (u * a) • (H : Set G) := by
          rw [smul_set_union, Subgroup.rightCoset_eq_leftCoset_conj_inv H₀ a]
          congr 1
          ext z
          simp only [mem_smul_set, smul_eq_mul, op_smul_eq_mul, SetLike.mem_coe, H]
          constructor
          · rintro ⟨_, ⟨h₀, hh₀, rfl⟩, rfl⟩
            exact ⟨a⁻¹ * h₀ * a, mem_map_conj_iff.mpr (by group; exact hh₀), by group⟩
          · rintro ⟨h, hh, rfl⟩
            exact ⟨u * (a * h * a⁻¹),
              ⟨a * h * a⁻¹, by simpa [inv_inv] using mem_map_conj_iff.mp hh, rfl⟩, by group⟩
        rw [h1, hcov, h2]
      have hratio : a⁻¹ * (u * a) = a⁻¹ * u * (a⁻¹)⁻¹ := by group
      have hinv_ratio : (u * a)⁻¹ * a = a⁻¹ * u⁻¹ * (a⁻¹)⁻¹ := by group
      refine Or.inr (Or.inr ⟨H, a, u * a, Subgroup.finite_map_conj hH₀_fin a⁻¹, ?_, ?_, ?_,
        hcov_ab ▸ hsub, ?_⟩)
      · rw [hratio]; exact (mem_normalizer_map_conj_iff (H := H₀)).not.mpr hu_not
      · rw [hratio, ncard_doubleCoset_map_conj, Subgroup.ncard_map_conj, hdc_u]
      · rw [hratio, hinv_ratio, doubleCoset_map_conj_symm_iff, hsym_u]
      · rwa [Subgroup.ncard_map_conj, hH₀_card]

private lemma inv_leftCoset_eq_rightCoset_inv_set (H : Subgroup G) (g : G) :
    (g • (H : Set G))⁻¹ = op g⁻¹ • (H : Set G) := by
  ext x
  rw [mem_inv, mem_leftCoset_iff, mem_rightCoset_iff, inv_inv, SetLike.mem_coe, SetLike.mem_coe]
  rw [show g⁻¹ * x⁻¹ = (x * g)⁻¹ by group, H.inv_mem_iff]

private lemma inv_rightCoset_eq_leftCoset_inv_set (H : Subgroup G) (g : G) :
    (op g • (H : Set G))⁻¹ = g⁻¹ • (H : Set G) := by
  have h := congrArg (·⁻¹) (inv_leftCoset_eq_rightCoset_inv_set H g⁻¹)
  simp only [inv_inv] at h
  exact h.symm

/-- Mirrored right-coset classification for `A * A⁻¹`: for any finite subset `A` of a group `G`,
`((A * A⁻¹).ncard : ℝ) < (5 / 3 : ℝ) * A.ncard` holds if and only if `A` satisfies one of the
three dense right-coset (`op a • H` / `op a • H ∪ op b • H`) branches. -/
theorem ncard_mul_inv_self_lt_five_thirds_iff {A : Set G} (hA : A.Finite) :
    ((A * A⁻¹).ncard : ℝ) < (5 / 3 : ℝ) * A.ncard ↔
      (∃ (H : Subgroup G) (a : G), (H : Set G).Finite ∧ A ⊆ op a • (H : Set G) ∧
        (3 / 5 : ℝ) * (H : Set G).ncard < A.ncard) ∨
      (∃ (H : Subgroup G) (a b : G), (H : Set G).Finite ∧ (b * a⁻¹) ^ 2 ∉ H ∧
        b * a⁻¹ ∈ Subgroup.normalizer (H : Set G) ∧
        A ⊆ op a • (H : Set G) ∪ op b • (H : Set G) ∧
        (9 / 5 : ℝ) * (H : Set G).ncard < A.ncard) ∨
      (∃ (H : Subgroup G) (a b : G), (H : Set G).Finite ∧
        b * a⁻¹ ∉ Subgroup.normalizer (H : Set G) ∧
        (DoubleCoset.doubleCoset (b * a⁻¹) (H : Set G) H).ncard = 2 * (H : Set G).ncard ∧
        DoubleCoset.doubleCoset (b * a⁻¹) (H : Set G) H =
          DoubleCoset.doubleCoset (a * b⁻¹) (H : Set G) H ∧
        A ⊆ op a • (H : Set G) ∪ op b • (H : Set G) ∧
        (9 / 5 : ℝ) * (H : Set G).ncard < A.ncard) := by
  have hAinv_card : A⁻¹.ncard = A.ncard := by
    rw [← image_inv_eq_inv]; exact ncard_image_of_injective A inv_injective
  have hQ_eq : (A⁻¹)⁻¹ * A⁻¹ = A * A⁻¹ := by rw [inv_inv]
  have hiff := ncard_inv_mul_self_lt_five_thirds_iff hA.inv
  rw [hQ_eq, hAinv_card] at hiff
  refine hiff.trans ⟨?_, ?_⟩
  · rintro (⟨H, a, hH, hsub, hgt⟩ | ⟨H, a, b, hH, hsq, hnorm, hsub, hgt⟩ |
      ⟨H, a, b, hH, hnot, hdc, hsym, hsub, hgt⟩)
    · refine Or.inl ⟨H, a⁻¹, hH, ?_, hgt⟩
      have hsub' := inv_subset_inv.mpr hsub
      rwa [inv_inv, inv_leftCoset_eq_rightCoset_inv_set] at hsub'
    · refine Or.inr (Or.inl ⟨H, b⁻¹, a⁻¹, hH, by simpa using hsq, by simpa using hnorm, ?_, hgt⟩)
      have hsub' := inv_subset_inv.mpr hsub
      rw [inv_inv, union_inv, inv_leftCoset_eq_rightCoset_inv_set,
        inv_leftCoset_eq_rightCoset_inv_set, union_comm] at hsub'
      exact hsub'
    · refine Or.inr (Or.inr ⟨H, b⁻¹, a⁻¹, hH, by simpa using hnot, by simpa using hdc,
        by simpa using hsym, ?_, hgt⟩)
      have hsub' := inv_subset_inv.mpr hsub
      rw [inv_inv, union_inv, inv_leftCoset_eq_rightCoset_inv_set,
        inv_leftCoset_eq_rightCoset_inv_set, union_comm] at hsub'
      exact hsub'
  · rintro (⟨H, a, hH, hsub, hgt⟩ | ⟨H, a, b, hH, hsq, hnorm, hsub, hgt⟩ |
      ⟨H, a, b, hH, hnot, hdc, hsym, hsub, hgt⟩)
    · refine Or.inl ⟨H, a⁻¹, hH, ?_, hgt⟩
      have hsub' := inv_subset_inv.mpr hsub
      rwa [inv_rightCoset_eq_leftCoset_inv_set] at hsub'
    · refine Or.inr (Or.inl ⟨H, b⁻¹, a⁻¹, hH, by simpa using hsq, by simpa using hnorm, ?_, hgt⟩)
      have hsub' := inv_subset_inv.mpr hsub
      rw [union_inv, inv_rightCoset_eq_leftCoset_inv_set,
        inv_rightCoset_eq_leftCoset_inv_set, union_comm] at hsub'
      exact hsub'
    · refine Or.inr (Or.inr ⟨H, b⁻¹, a⁻¹, hH, by simpa using hnot, by simpa using hdc,
        by simpa using hsym, ?_, hgt⟩)
      have hsub' := inv_subset_inv.mpr hsub
      rw [union_inv, inv_rightCoset_eq_leftCoset_inv_set,
        inv_rightCoset_eq_leftCoset_inv_set, union_comm] at hsub'
      exact hsub'

end RightCosetSymmetry

/-! ### 4. Abelian specialization and the `n = 2` case of Conjecture 1 -/

section AbelianAndConjecture

/-- Abelian two-branch classification: for any finite subset `A` of a commutative group `G`,
`((A⁻¹ * A).ncard : ℝ) < (5 / 3 : ℝ) * A.ncard` holds if and only if either `A` is densely
contained in a single coset `a • H` with `(3 / 5) * H.ncard < A.ncard` or `A` is densely
contained in `a • H ∪ b • H` with `(a⁻¹ * b) ^ 2 ∉ H` and `(9 / 5) * H.ncard < A.ncard`. -/
theorem ncard_inv_mul_self_lt_five_thirds_iff_of_commGroup {G : Type*} [CommGroup G]
    {A : Set G} (hA : A.Finite) :
    ((A⁻¹ * A).ncard : ℝ) < (5 / 3 : ℝ) * A.ncard ↔
      (∃ (H : Subgroup G) (a : G), (H : Set G).Finite ∧ A ⊆ a • (H : Set G) ∧
        (3 / 5 : ℝ) * (H : Set G).ncard < A.ncard) ∨
      (∃ (H : Subgroup G) (a b : G), (H : Set G).Finite ∧ (a⁻¹ * b) ^ 2 ∉ H ∧
        A ⊆ a • (H : Set G) ∪ b • (H : Set G) ∧
        (9 / 5 : ℝ) * (H : Set G).ncard < A.ncard) := by
  rw [ncard_inv_mul_self_lt_five_thirds_iff hA]
  constructor
  · rintro (hbr1 | ⟨H, a, b, hH, hsq, _, hsub, hgt⟩ | ⟨H, a, b, hH, hnot, _⟩)
    · exact Or.inl hbr1
    · exact Or.inr ⟨H, a, b, hH, hsq, hsub, hgt⟩
    · exact False.elim (hnot (Subgroup.normalizer_eq_top H ▸ Subgroup.mem_top _))
  · rintro (hbr1 | ⟨H, a, b, hH, hsq, hsub, hgt⟩)
    · exact Or.inl hbr1
    · exact Or.inr (Or.inl ⟨H, a, b, hH, hsq,
        Subgroup.normalizer_eq_top H ▸ Subgroup.mem_top _, hsub, hgt⟩)

/-- In any group `G`, if a finite subset `A ⊆ G` satisfies either `A ⊆ a • H` with
`(3 / 5) * H.ncard < A.ncard` or `A ⊆ a • H ∪ b • H` with `a⁻¹ * b ∈ Subgroup.normalizer H`,
`(a⁻¹ * b) ^ 2 ∉ H`, and `(9 / 5) * H.ncard < A.ncard` for some finite subgroup `H ≤ G`, then
there exist a finite subgroup `K ≤ G` and `A₀ ⊆ A` with `A₀.ncard ≤ 2` contained in one left coset
of `Subgroup.normalizer K` such that `A ⊆ A₀ * K`, `(A₀ * K).ncard = A₀.ncard * K.ncard`,
`(2 - 1 / (2 + 1))⁻¹ * (2 * A₀.ncard - 1) * K.ncard < A.ncard`, `A⁻¹ * A = A₀⁻¹ * A₀ * K`, and
`(A⁻¹ * A).ncard = (2 * A₀.ncard - 1) * K.ncard`. -/
theorem exists_normalizer_coset_cover_two_of_branches {G : Type*} [Group G] {A : Set G}
    (hA : A.Finite)
    (hbr :
      (∃ (H : Subgroup G) (a : G), (H : Set G).Finite ∧ A ⊆ a • (H : Set G) ∧
        (3 / 5 : ℝ) * (H : Set G).ncard < A.ncard) ∨
      (∃ (H : Subgroup G) (a b : G), (H : Set G).Finite ∧ (a⁻¹ * b) ^ 2 ∉ H ∧
        a⁻¹ * b ∈ Subgroup.normalizer (H : Set G) ∧
        A ⊆ a • (H : Set G) ∪ b • (H : Set G) ∧
        (9 / 5 : ℝ) * (H : Set G).ncard < A.ncard)) :
    ∃ (H : Subgroup G) (A₀ : Set G),
      (H : Set G).Finite ∧
      A₀ ⊆ A ∧
      A₀.ncard ≤ 2 ∧
      (∃ x : G, A₀ ⊆ x • (Subgroup.normalizer (H : Set G) : Set G)) ∧
      A ⊆ A₀ * (H : Set G) ∧
      (A₀ * (H : Set G)).ncard = A₀.ncard * (H : Set G).ncard ∧
      (2 - 1 / ((2 : ℝ) + 1))⁻¹ * (2 * (A₀.ncard : ℝ) - 1) * (H : Set G).ncard < A.ncard ∧
      A⁻¹ * A = A₀⁻¹ * A₀ * (H : Set G) ∧
      (A⁻¹ * A).ncard = (2 * A₀.ncard - 1) * (H : Set G).ncard := by
  rcases hbr with ⟨H, a, hH, hsub, hgt⟩ | ⟨H, a, b, hH, hsq, hnorm, hsub, hgt⟩
  · have hH_pos : 0 < (H : Set G).ncard := (ncard_pos hH).mpr ⟨1, H.one_mem⟩
    have hA_pos : 0 < A.ncard := by
      have hA_r : (0 : ℝ) < (A.ncard : ℝ) := by
        have hH_r : (0 : ℝ) < ((H : Set G).ncard : ℝ) := Nat.cast_pos.mpr hH_pos
        linarith
      exact Nat.cast_pos.mp hA_r
    obtain ⟨a₀, ha₀⟩ := (ncard_pos hA).mp hA_pos
    have ha_eq : a • (H : Set G) = a₀ • (H : Set G) :=
      (leftCoset_eq_iff H).mpr ((mem_leftCoset_iff a).mp (hsub ha₀))
    let A₀ : Set G := {a₀}
    have hA₀_card : A₀.ncard = 1 := ncard_singleton a₀
    have hA₀H_eq : A₀ * (H : Set G) = a₀ • (H : Set G) := singleton_mul
    have hAA_H : A⁻¹ * A = (H : Set G) :=
      (inv_mul_self_eq_and_ncard_lt_five_thirds_of_subset_leftCoset hH hsub hgt).1
    refine ⟨H, A₀, hH, singleton_subset_iff.mpr ha₀, by omega, ⟨a₀, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [singleton_subset_iff]
      exact ⟨1, (Subgroup.normalizer (H : Set G)).one_mem, mul_one a₀⟩
    · rwa [hA₀H_eq, ← ha_eq]
    · rw [hA₀H_eq, ← image_smul, ncard_image_of_injective _ (MulAction.injective a₀),
        hA₀_card, one_mul]
    · rw [hA₀_card]; norm_num; linarith
    · have hA₀_inv : A₀⁻¹ * A₀ = {(1 : G)} := by simp [A₀]
      rw [hAA_H, hA₀_inv]; simp
    · rw [hAA_H, hA₀_card]; norm_num
  · have hH_pos : 0 < (H : Set G).ncard := (ncard_pos hH).mpr ⟨1, H.one_mem⟩
    have h95_nat : 9 * (H : Set G).ncard < 5 * A.ncard := by
      have hreal : ((9 * (H : Set G).ncard : ℕ) : ℝ) < ((5 * A.ncard : ℕ) : ℝ) := by
        push_cast; linarith
      exact Nat.cast_lt.mp hreal
    have hne_a : (A ∩ (a • (H : Set G))).Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      have hsub_b : A ⊆ b • (H : Set G) := fun x hx ↦
        (hsub hx).resolve_left fun hxa ↦ by
          have hmem : x ∈ A ∩ (a • (H : Set G)) := ⟨hx, hxa⟩
          rw [hemp] at hmem; exact hmem
      have hfin_b : (b • (H : Set G)).Finite := by rw [← image_smul]; exact hH.image _
      have hle : A.ncard ≤ (H : Set G).ncard := by
        have h1 := ncard_le_ncard hsub_b hfin_b
        rwa [← image_smul, ncard_image_of_injective _ (MulAction.injective b)] at h1
      omega
    have hne_b : (A ∩ (b • (H : Set G))).Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      have hsub_a : A ⊆ a • (H : Set G) := fun x hx ↦
        (hsub hx).resolve_right fun hxb ↦ by
          have hmem : x ∈ A ∩ (b • (H : Set G)) := ⟨hx, hxb⟩
          rw [hemp] at hmem; exact hmem
      have hfin_a : (a • (H : Set G)).Finite := by rw [← image_smul]; exact hH.image _
      have hle : A.ncard ≤ (H : Set G).ncard := by
        have h1 := ncard_le_ncard hsub_a hfin_a
        rwa [← image_smul, ncard_image_of_injective _ (MulAction.injective a)] at h1
      omega
    obtain ⟨a₀, ha₀A, ha₀_cos⟩ := hne_a
    obtain ⟨b₀, hb₀A, hb₀_cos⟩ := hne_b
    have ha_eq : a₀ • (H : Set G) = a • (H : Set G) :=
      ((leftCoset_eq_iff H).mpr ((mem_leftCoset_iff a).mp ha₀_cos)).symm
    have hb_eq : b₀ • (H : Set G) = b • (H : Set G) :=
      ((leftCoset_eq_iff H).mpr ((mem_leftCoset_iff b).mp hb₀_cos)).symm
    have hab_notH : a⁻¹ * b ∉ H := fun hab ↦ hsq (by rw [sq]; exact H.mul_mem hab hab)
    have hdisj : Disjoint (a₀ • (H : Set G)) (b₀ • (H : Set G)) := by
      rw [ha_eq, hb_eq, disjoint_left]
      intro x hxa hxb
      have hax : a⁻¹ * x ∈ H := (mem_leftCoset_iff a).mp hxa
      have hbx : b⁻¹ * x ∈ H := (mem_leftCoset_iff b).mp hxb
      exact hab_notH
        ((by group : a⁻¹ * b = (a⁻¹ * x) * (b⁻¹ * x)⁻¹) ▸ H.mul_mem hax (H.inv_mem hbx))
    have ha₀_ne_b₀ : a₀ ≠ b₀ := fun heq ↦ by
      have ha₀_mem : a₀ ∈ b₀ • (H : Set G) := by
        rw [heq]; exact mem_own_leftCoset H.toSubmonoid b₀
      exact hdisj.le_bot ⟨mem_own_leftCoset H.toSubmonoid a₀, ha₀_mem⟩
    let A₀ : Set G := {a₀, b₀}
    have hA₀_sub : A₀ ⊆ A := fun x hx ↦ by
      rcases hx with rfl | rfl <;> assumption
    have hA₀_card : A₀.ncard = 2 := ncard_pair ha₀_ne_b₀
    have hA₀_coset : ∃ x : G, A₀ ⊆ x • (Subgroup.normalizer (H : Set G) : Set G) := by
      refine ⟨a₀, fun x hx ↦ ?_⟩
      rw [mem_leftCoset_iff, SetLike.mem_coe]
      rcases hx with rfl | hxb
      · simp
      · change x = b₀ at hxb
        rw [hxb]
        have h₁ : a⁻¹ * a₀ ∈ H := (mem_leftCoset_iff a).mp ha₀_cos
        have h₂ : b⁻¹ * b₀ ∈ H := (mem_leftCoset_iff b).mp hb₀_cos
        have hrew : a₀⁻¹ * b₀ = (a⁻¹ * a₀)⁻¹ * (a⁻¹ * b) * (b⁻¹ * b₀) := by group
        exact hrew ▸ (Subgroup.normalizer (H : Set G)).mul_mem
          ((Subgroup.normalizer (H : Set G)).mul_mem
            (Subgroup.le_normalizer (H.inv_mem h₁)) hnorm)
          (Subgroup.le_normalizer h₂)
    have hA₀H_eq : A₀ * (H : Set G) = a₀ • (H : Set G) ∪ b₀ • (H : Set G) := by
      rw [show A₀ = ({a₀} : Set G) ∪ ({b₀} : Set G) from rfl, union_mul,
        singleton_mul, singleton_mul]
      simp only [← image_smul, smul_eq_mul]
    have hA_sub_A₀H : A ⊆ A₀ * (H : Set G) := by rwa [hA₀H_eq, ha_eq, hb_eq]
    have hfin_a₀ : (a₀ • (H : Set G)).Finite := by rw [← image_smul]; exact hH.image _
    have hfin_b₀ : (b₀ • (H : Set G)).Finite := by rw [← image_smul]; exact hH.image _
    have hA₀H_card : (A₀ * (H : Set G)).ncard = A₀.ncard * (H : Set G).ncard := by
      rw [hA₀H_eq, ncard_union_eq hdisj hfin_a₀ hfin_b₀, ← image_smul,
        ncard_image_of_injective _ (MulAction.injective a₀), ← image_smul,
        ncard_image_of_injective _ (MulAction.injective b₀), hA₀_card, two_mul]
    have hdense : (2 - 1 / ((2 : ℝ) + 1))⁻¹ * (2 * (A₀.ncard : ℝ) - 1) *
        (H : Set G).ncard < A.ncard := by
      rw [hA₀_card]; norm_num; linarith
    have hQ_eq := inv_mul_self_eq_of_normalizer_coset_cover hA (by decide : 0 < 2) hH hA₀_sub
      (by omega) hA₀_coset hA_sub_A₀H hA₀H_card hdense
    have hQ_card : (A⁻¹ * A).ncard = (2 * A₀.ncard - 1) * (H : Set G).ncard := by
      rw [ncard_inv_mul_self_eq_three_mul_of_mem_normalizer hH hsub hnorm hsq hgt, hA₀_card]
    exact ⟨H, A₀, hH, hA₀_sub, by omega, hA₀_coset, hA_sub_A₀H, hA₀H_card, hdense,
      hQ_eq, hQ_card⟩

/-- For any finite subset `A` of a commutative group `G` satisfying
`((A⁻¹ * A).ncard : ℝ) < (2 - 1 / (2 + 1)) * A.ncard`, there exist a finite subgroup `H ≤ G` and
`A₀ ⊆ A` with `A₀.ncard ≤ 2` contained in one left coset of `Subgroup.normalizer (H : Set G)` such
that `A ⊆ A₀ * H`, `(A₀ * H).ncard = A₀.ncard * H.ncard`,
`(2 - 1 / (2 + 1))⁻¹ * (2 * A₀.ncard - 1) * H.ncard < A.ncard`, `A⁻¹ * A = A₀⁻¹ * A₀ * H`, and
`(A⁻¹ * A).ncard = (2 * A₀.ncard - 1) * H.ncard`. -/
theorem exists_normalizer_coset_cover_of_ncard_inv_mul_self_lt_five_thirds
    {G : Type*} [CommGroup G] {A : Set G} (hA : A.Finite)
    (hQ : ((A⁻¹ * A).ncard : ℝ) < (2 - 1 / ((2 : ℝ) + 1)) * A.ncard) :
    ∃ (H : Subgroup G) (A₀ : Set G),
      (H : Set G).Finite ∧
      A₀ ⊆ A ∧
      A₀.ncard ≤ 2 ∧
      (∃ x : G, A₀ ⊆ x • (Subgroup.normalizer (H : Set G) : Set G)) ∧
      A ⊆ A₀ * (H : Set G) ∧
      (A₀ * (H : Set G)).ncard = A₀.ncard * (H : Set G).ncard ∧
      (2 - 1 / ((2 : ℝ) + 1))⁻¹ * (2 * (A₀.ncard : ℝ) - 1) * (H : Set G).ncard < A.ncard ∧
      A⁻¹ * A = A₀⁻¹ * A₀ * (H : Set G) ∧
      (A⁻¹ * A).ncard = (2 * A₀.ncard - 1) * (H : Set G).ncard := by
  have hQ' : ((A⁻¹ * A).ncard : ℝ) < (5 / 3 : ℝ) * A.ncard := by norm_num at hQ ⊢; exact hQ
  rcases (ncard_inv_mul_self_lt_five_thirds_iff_of_commGroup hA).mp hQ' with
      hbr1 | ⟨H, a, b, hH, hsq, hsub, hgt⟩
  · exact exists_normalizer_coset_cover_two_of_branches hA (Or.inl hbr1)
  · exact exists_normalizer_coset_cover_two_of_branches hA
      (Or.inr ⟨H, a, b, hH, hsq, Subgroup.normalizer_eq_top H ▸ Subgroup.mem_top _, hsub, hgt⟩)

end AbelianAndConjecture

end Set

end Papers.arxiv_2404_06887
