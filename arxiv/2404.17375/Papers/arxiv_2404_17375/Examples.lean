module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. I. Kostyukova, "Properties of the
   complementarity set for the cone of copositive matrices", arXiv:2404.17375 (v1),
   https://arxiv.org/abs/2404.17375v1, DOI: https://doi.org/10.1080/02331934.2024.2448312.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2404_17375.Auxiliary

/-!
# Counterexamples on Assumptions j)–jjj) and Condition ii)

This module formalizes Section 6 of O. I. Kostyukova, *Properties of the
complementarity set for the cone of copositive matrices* (`arXiv:2404.17375v1`), constructing six
explicit counterexamples under standard Lean axioms showing that none of Assumptions j), jj), jjj)
nor condition ii) of Proposition 3.3 can be omitted:

1. **Failure of decomposition uniqueness without Assumption jj)**: a $4 \times 4$ pair
   $(X^0, U^0) \in \mathbb{C}(\mathcal{COP}(4))$ satisfying Assumption j)
   (`IsDualStrictlyComplementary`) and violating Assumption jj) (`IsFaceSpanIndependent`),
   admitting distinct face-cone decompositions $U_1 \neq U_2$ summing to $U^0$ as well as a
   decomposition $\bar U$ violating condition iii) of Proposition 3.3.
2. **Example 1 (violation of Assumption j) in Theorem 4.1)**: Zhang's $5 \times 5$ trigonometric
   family $H(\theta)$ at $\theta^* = (\pi/5, \dots, \pi/5)$ and $\theta(\varepsilon)$ for
   $0 < \varepsilon < \pi/5$, where Assumptions jj)–jjj) hold, $X^0 + U^0 \succ 0$,
   $(X(\varepsilon), U(\varepsilon)) \in \mathbb{C}(\mathcal{COP}(5))$ converges to $(X^0, U^0)$,
   yet $X(\varepsilon) \notin \mathbb{S}_+(5)$ and
   $X(\varepsilon) U(\varepsilon) + U(\varepsilon) X(\varepsilon) \neq 0$.
3. **Example 2 (violation of Assumption jjj) in Theorem 4.1)**: a $3 \times 3$ pair satisfying
   Assumptions j) and jj) while violating Assumption jjj), with
   $(X(\varepsilon), U(\varepsilon)) \in \mathbb{C}(\mathcal{COP}(3))$ converging to $(X^0, U^0)$
   such that $X(1, \varepsilon) W(1, \varepsilon) + W(1, \varepsilon) X(1, \varepsilon) \neq 0$ and
   $U_{3q}(\varepsilon) \neq 0$.
4. **Example 3 (violation of Assumption j) in Theorem 4.2)**: a $4 \times 4$ pair satisfying
   Assumptions jj)–jjj) and conditions i)–ii) while violating Assumption j), with
   $X(1, \varepsilon) W(1, \varepsilon) + W(1, \varepsilon) X(1, \varepsilon) = 0$ and
   $X(\varepsilon) \notin \mathcal{COP}(4)$ for all $\varepsilon > 0$.
5. **Example 4 (violation of Assumption jjj) in Theorem 4.2)**: a $3 \times 3$ pair satisfying
   Assumptions j)–jj) while violating Assumption jjj), with
   $X(1, \varepsilon) W(1, \varepsilon) + W(1, \varepsilon) X(1, \varepsilon) = 0$ and
   $X(\varepsilon) \notin \mathcal{COP}(3)$ for all $\varepsilon > 0$.
6. **Example 5 (violation of condition ii) in Theorem 4.2)**: a $3 \times 3$ pair satisfying
   Assumptions jj)–jjj) and conditions i), iii) while violating condition ii), with
   $X(1, \varepsilon) W(1, \varepsilon) + W(1, \varepsilon) X(1, \varepsilon) = 0$ and
   $W(1, \varepsilon) \notin \mathcal{CP}(2)$,
   $\mathcal{B}(W(1, \varepsilon), 1) \notin \mathcal{CP}(3)$ for all $\varepsilon > 0$.

## Main declarations

- `Papers.arxiv_2404_17375.counterexample_nonUniqueDecomp_without_assumption_jj`
- `Papers.arxiv_2404_17375.counterexample_thm41_without_assumption_j`
- `Papers.arxiv_2404_17375.counterexample_thm41_without_assumption_jjj`
- `Papers.arxiv_2404_17375.counterexample_thm42_without_assumption_j`
- `Papers.arxiv_2404_17375.counterexample_thm42_without_assumption_jjj`
- `Papers.arxiv_2404_17375.counterexample_thm42_without_condition_ii`

## Source correspondence

`Complement.tex`, Section 6 (`\label{S-5}`, lines 907–1187).

## Formalization Notes

None.
-/

public section

open Set Filter
open scoped Topology Matrix

namespace Papers.arxiv_2404_17375

/-! ### Helper lemmas for extreme points, singleton covers, and zero-coordinate faces -/

section Helpers

private lemma mem_convexHull_single_props {P : Type*} [DecidableEq P]
    (Q : Finset P) {t : P → ℝ}
    (ht : t ∈ convexHull ℝ ((fun k : ↥Q ↦ Pi.single k.1 (1 : ℝ)) '' Set.univ)) :
    (∀ j, 0 ≤ t j) ∧ (∀ j ∉ Q, t j = 0) ∧ ∑ j ∈ Q, t j = 1 := by
  have hsub : ((fun k : ↥Q ↦ Pi.single k.1 (1 : ℝ)) '' Set.univ) ⊆
      { v : P → ℝ | (∀ j, 0 ≤ v j) ∧ (∀ j ∉ Q, v j = 0) ∧ ∑ j ∈ Q, v j = 1 } := by
    rintro _ ⟨k, -, rfl⟩
    refine ⟨fun j ↦ ?_, fun q hq ↦ ?_, ?_⟩
    · rcases eq_or_ne j k.1 with rfl | hne <;> simp [*]
    · have hne : q ≠ k.1 := fun h ↦ hq (h ▸ k.2)
      simp [hne]
    · simp [k.2]
  have hconv : Convex ℝ
      { v : P → ℝ | (∀ j, 0 ≤ v j) ∧ (∀ j ∉ Q, v j = 0) ∧ ∑ j ∈ Q, v j = 1 } := by
    rintro x ⟨hx0, hxout, hxsum⟩ y ⟨hy0, hyout, hysum⟩ a b ha hb hab
    refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (hx0 j)) (mul_nonneg hb (hy0 j)),
      fun j hj ↦ by simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hxout j hj, hyout j hj], ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hxsum, hysum, mul_one, hab]
  exact convexHull_min hsub hconv ht

private lemma extremePoints_convexHull_single_image {P : Type*} [DecidableEq P]
    (Q : Finset P) :
    (convexHull ℝ ((fun k : ↥Q ↦ Pi.single k.1 (1 : ℝ)) '' Set.univ)).extremePoints ℝ =
      (fun k : ↥Q ↦ Pi.single k.1 (1 : ℝ)) '' Set.univ := by
  let V : Set (P → ℝ) := (fun k : ↥Q ↦ Pi.single k.1 (1 : ℝ)) '' Set.univ
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨k, -, rfl⟩
  refine ⟨subset_convexHull ℝ V ⟨k, mem_univ k, rfl⟩, fun x hx y hy hz ↦ ?_⟩
  obtain ⟨hx0, hxout, hxsum⟩ := mem_convexHull_single_props Q hx
  obtain ⟨hy0, hyout, hysum⟩ := mem_convexHull_single_props Q hy
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hz
  have hxk_le : x k.1 ≤ 1 := hxsum ▸ Finset.single_le_sum (fun j _ ↦ hx0 j) k.2
  have hyk_le : y k.1 ≤ 1 := hysum ▸ Finset.single_le_sum (fun j _ ↦ hy0 j) k.2
  have hcomb_k : a * x k.1 + b * y k.1 = 1 := by
    have h := congrFun hcomb k.1
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
  have hax : a * x k.1 = a := by nlinarith
  have hby : b * y k.1 = b := by nlinarith
  have hxk1 : x k.1 = 1 := mul_left_cancel₀ ha.ne' (hax.trans (mul_one a).symm)
  ext q
  by_cases hqk : q = k.1
  · subst hqk; simp [hxk1]
  · by_cases hqQ : q ∈ Q
    · have hxq0 : x q = 0 := by
        have hle : x k.1 + x q ≤ ∑ j ∈ Q, x j :=
          Finset.add_le_sum (fun j _ ↦ hx0 j) k.2 hqQ (Ne.symm hqk)
        linarith [hx0 q]
      simp [hqk, hxq0]
    · simp [hqk, hxout q hqQ]

private lemma isFaceSpanIndependent_subsingleton {P ι σ : Type*} [Subsingleton σ]
    (τ : ι → P → ℝ) (S : Finset σ) (J_part : σ → Finset ι) :
    IsFaceSpanIndependent τ S J_part := by
  rw [isFaceSpanIndependent_def]
  intro i
  have hbot : (⨆ (j : ↥S) (_ : j ≠ i),
      Submodule.span ℝ (rankOneSymm '' normZeroFace τ J_part j.1)) = ⊥ := by
    simp only [iSup_eq_bot]
    intro j hij
    exact absurd (Subsingleton.elim j i) hij
  rw [hbot]
  exact disjoint_bot_right

private lemma isMaximalZeroCover_single_clique {P ι : Type*} [Fintype P] [Fintype ι]
    [Nonempty ι] {X₀ : Matrix.SymmFrobenius P} (hX₀ : X₀ ∈ copositiveCone P)
    {τ : ι → P → ℝ} (hτ : ∀ j : ι, τ j ∈ normZeroSet X₀)
    (hcompat : ∀ i j : ι, ZeroCompatible X₀ (τ i) (τ j)) :
    IsMaximalZeroCover X₀ Finset.univ τ Finset.univ (fun _ : Fin 1 ↦ Finset.univ) := by
  rw [isMaximalZeroCover_iff_maximalCliques hX₀ (fun j _ ↦ hτ j) Finset.univ_nonempty]
  have hcl : IsMaximalZeroClique X₀ Finset.univ τ Finset.univ :=
    ⟨⟨Finset.subset_univ _, Finset.univ_nonempty, fun i _ j _ ↦ hcompat i j⟩,
      fun C' _ hsub ↦ Finset.Subset.antisymm hsub (Finset.subset_univ C')⟩
  refine ⟨fun s _ s' _ _ ↦ Subsingleton.elim s s', fun _ _ ↦ hcl,
    fun C hC ↦ ⟨0, Finset.mem_univ 0, (hC.2 _ hcl.1 (Finset.subset_univ C)).symm⟩⟩

private lemma normZeroSet_eq_convexHull_succ_single {n : ℕ}
    (X₀ : Matrix.SymmFrobenius (Fin (n + 1)))
    (hzero : ∀ t : Fin (n + 1) → ℝ, (∀ k, 0 ≤ t k) →
      (t ⬝ᵥ (X₀.toMatrix *ᵥ t) = 0 ↔ t 0 = 0)) :
    normZeroSet X₀ =
      convexHull ℝ ((fun k : ↥(Finset.univ : Finset (Fin n)) ↦
        (Pi.single k.1.succ (1 : ℝ) : Fin (n + 1) → ℝ)) '' Set.univ) := by
  ext t
  rw [mem_normZeroSet_iff, mem_piStdSimplex_iff_nonneg_sum]
  refine ⟨fun ⟨⟨ht0, htsum⟩, hq0⟩ ↦ ?_, fun ht ↦ ?_⟩
  · have ht_zero : t 0 = 0 := (hzero t ht0).mp hq0
    rw [← Finset.coe_univ, mem_convexHull_image_finset_iff]
    refine ⟨fun j : ↥(Finset.univ : Finset (Fin n)) ↦ t j.1.succ,
      fun j _ ↦ ht0 j.1.succ, ?_, ?_⟩
    · rw [Finset.sum_coe_sort Finset.univ (fun j : Fin n ↦ t j.succ)]
      have htot := Fin.sum_univ_succ t
      rw [htsum, ht_zero, zero_add] at htot
      exact htot.symm
    · ext q
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_coe_sort Finset.univ
        (fun j : Fin n ↦ t j.succ * (Pi.single j.succ (1 : ℝ) : Fin (n + 1) → ℝ) q)]
      refine Fin.cases ?_ (fun i ↦ ?_) q
      · simp [ht_zero]
      · rw [Finset.sum_eq_single i
          (fun b _ hb ↦ by simp [Pi.single_eq_of_ne (Fin.succ_inj.ne.mpr (Ne.symm hb))])
          (fun h ↦ absurd (Finset.mem_univ i) h)]
        simp
  · have hsub : ((fun k : ↥(Finset.univ : Finset (Fin n)) ↦
        (Pi.single k.1.succ (1 : ℝ) : Fin (n + 1) → ℝ)) '' Set.univ) ⊆
        { v : Fin (n + 1) → ℝ | (∀ q, 0 ≤ v q) ∧ ∑ q, v q = 1 ∧ v 0 = 0 } := by
      rintro _ ⟨k, -, rfl⟩
      refine ⟨fun q ↦ ?_, by simp, by simp [Fin.succ_ne_zero]⟩
      rcases eq_or_ne q k.1.succ with rfl | hne <;> simp [*]
    have hconv : Convex ℝ
        { v : Fin (n + 1) → ℝ | (∀ q, 0 ≤ v q) ∧ ∑ q, v q = 1 ∧ v 0 = 0 } := by
      rintro x ⟨hx0, hx1, hx00⟩ y ⟨hy0, hy1, hy00⟩ a b ha hb hab
      refine ⟨fun q ↦ add_nonneg (mul_nonneg ha (hx0 q)) (mul_nonneg hb (hy0 q)), ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hx1, hy1, mul_one, hab]
      · simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx00, hy00]
    obtain ⟨ht0, htsum, ht_zero⟩ := convexHull_min hsub hconv ht
    exact ⟨⟨ht0, htsum⟩, (hzero t ht0).mpr ht_zero⟩

private lemma isZeroVertexIndexing_succ_single {n : ℕ} (X₀ : Matrix.SymmFrobenius (Fin (n + 1)))
    (hnorm : normZeroSet X₀ =
      convexHull ℝ ((fun k : ↥(Finset.univ : Finset (Fin n)) ↦
        (Pi.single k.1.succ (1 : ℝ) : Fin (n + 1) → ℝ)) '' Set.univ)) :
    IsZeroVertexIndexing X₀ Finset.univ
      (fun k : Fin n ↦ (Pi.single k.succ (1 : ℝ) : Fin (n + 1) → ℝ)) := by
  let Q : Finset (Fin (n + 1)) := Finset.univ.image Fin.succ
  refine ⟨fun i _ j _ hij ↦ ?_, ?_⟩
  · have h := congrFun hij i.succ
    by_contra hne_ij
    simp [Fin.succ_inj, Ne.symm hne_ij] at h
  · have himg : ((fun k : ↥(Finset.univ : Finset (Fin n)) ↦
        (Pi.single k.1.succ (1 : ℝ) : Fin (n + 1) → ℝ)) '' Set.univ) =
        ((fun k : ↥Q ↦ (Pi.single k.1 (1 : ℝ) : Fin (n + 1) → ℝ)) '' Set.univ) := by
      ext v
      simp only [Set.mem_image, Set.mem_univ, true_and, Subtype.exists, Finset.mem_univ,
        Finset.mem_image, exists_prop, Q]
      refine ⟨?_, ?_⟩
      · rintro ⟨k, rfl⟩
        exact ⟨k.succ, ⟨k, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
        exact ⟨k, rfl⟩
    have hidem : convexHull ℝ (convexHull ℝ
        ((fun k : ↥Q ↦ (Pi.single k.1 (1 : ℝ) : Fin (n + 1) → ℝ)) '' Set.univ)) =
        convexHull ℝ ((fun k : ↥Q ↦ (Pi.single k.1 (1 : ℝ) : Fin (n + 1) → ℝ)) '' Set.univ) :=
      Subset.antisymm (convexHull_min (fun _ h ↦ h) (convex_convexHull ℝ _))
        (subset_convexHull ℝ _)
    rw [zeroVertexSet_def, hnorm, himg, hidem, extremePoints_convexHull_single_image Q, ← himg]
    ext v; simp

private lemma succ_single_cover_props {n : ℕ} [NeZero n]
    (X₀ : Matrix.SymmFrobenius (Fin (n + 1)))
    (hX0_cop : X₀ ∈ copositiveCone (Fin (n + 1)))
    (hzero : ∀ t : Fin (n + 1) → ℝ, (∀ k, 0 ≤ t k) →
      (t ⬝ᵥ (X₀.toMatrix *ᵥ t) = 0 ↔ t 0 = 0))
    (hcompat : ∀ i j : Fin n,
      ZeroCompatible X₀ (Pi.single i.succ (1 : ℝ)) (Pi.single j.succ (1 : ℝ))) :
    let τ : Fin n → Fin (n + 1) → ℝ := fun j ↦ Pi.single j.succ 1
    let J_part : Fin 1 → Finset (Fin n) := fun _ ↦ Finset.univ
    (normZeroSet X₀).Nonempty ∧
    IsZeroVertexIndexing X₀ Finset.univ τ ∧
    IsMaximalZeroCover X₀ Finset.univ τ Finset.univ J_part ∧
    IsFaceSpanIndependent τ Finset.univ J_part ∧
    activeSupport τ J_part 0 = Finset.univ.image Fin.succ := by
  intro τ J_part
  have hnorm0 : normZeroSet X₀ =
      convexHull ℝ ((fun k : ↥(Finset.univ : Finset (Fin n)) ↦ τ k.1) '' Set.univ) :=
    normZeroSet_eq_convexHull_succ_single X₀ hzero
  have hne : (normZeroSet X₀).Nonempty := by
    rw [hnorm0]
    exact ⟨τ 0, subset_convexHull ℝ _ ⟨⟨0, Finset.mem_univ 0⟩, Set.mem_univ _, rfl⟩⟩
  have hJ : IsZeroVertexIndexing X₀ Finset.univ τ :=
    isZeroVertexIndexing_succ_single X₀ hnorm0
  have hmax : IsMaximalZeroCover X₀ Finset.univ τ Finset.univ J_part :=
    isMaximalZeroCover_single_clique hX0_cop
      (fun j ↦ by
        rw [hnorm0]
        exact subset_convexHull ℝ _ ⟨⟨j, Finset.mem_univ j⟩, Set.mem_univ _, rfl⟩)
      hcompat
  have hact : activeSupport τ J_part 0 = Finset.univ.image Fin.succ := by
    ext k
    rw [mem_activeSupport_iff]
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · simp [τ, J_part]
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, J_part, τ]
      exact ⟨fun _ ↦ ⟨i, rfl⟩, fun _ ↦ ⟨i, by simp⟩⟩
  exact ⟨hne, hJ, hmax, isFaceSpanIndependent_subsingleton _ _ _, hact⟩

end Helpers

/-! ### 1. Non-uniqueness of face-cone decomposition without Assumption jj) -/

section NonUniqueDecomposition

/-- $4 \times 4$ copositive matrix with entries $1$ at $(0,3),(3,0),(1,2),(2,1)$ and $0$ elsewhere.
-/
@[expose] noncomputable def nonUniqueDecompX0 : Matrix.SymmFrobenius (Fin 4) :=
  Matrix.SymmFrobenius.symmSingle 0 3 + Matrix.SymmFrobenius.symmSingle 1 2

/-- Standard basis vertices $\tau(j) = e_j \in \mathbb{R}^4$ of $\mathrm{conv}\,T_a(X^0)$. -/
@[expose] def nonUniqueDecompTau (j : Fin 4) : Fin 4 → ℝ :=
  Pi.single j 1

/-- Four maximal compatibility cliques $\{0,1\}, \{2,3\}, \{0,2\}, \{1,3\}$ of `nonUniqueDecompX0`.
-/
@[expose] def nonUniqueDecompPart : Fin 4 → Finset (Fin 4) :=
  ![{0, 1}, {2, 3}, {0, 2}, {1, 3}]

/-- Dual strictly complementary matrix $U^0 = \sum_{s} \sum_{(i,j) \in V(J(s))}
(\tau(i)+\tau(j))(\tau(i)+\tau(j))^\top \in \mathcal{CP}(4)$. -/
noncomputable def nonUniqueDecompU0 : Matrix.SymmFrobenius (Fin 4) :=
  ∑ s : Fin 4, ∑ p ∈ upperPairs (nonUniqueDecompPart s),
    rankOneSymm (nonUniqueDecompTau p.1 + nonUniqueDecompTau p.2)

/-- First face-cone decomposition family $U_1(s) \in \mathcal{F}(s)$ summing to `nonUniqueDecompU0`.
-/
@[expose] noncomputable def nonUniqueDecompU1 (s : Fin 4) : Matrix.SymmFrobenius (Fin 4) :=
  ∑ p ∈ upperPairs (nonUniqueDecompPart s),
    rankOneSymm (nonUniqueDecompTau p.1 + nonUniqueDecompTau p.2)

/-- Definitional formula for `nonUniqueDecompX0`. -/
lemma nonUniqueDecompX0_def : nonUniqueDecompX0 =
    Matrix.SymmFrobenius.symmSingle 0 3 + Matrix.SymmFrobenius.symmSingle 1 2 := rfl

/-- Definitional formula for `nonUniqueDecompTau`. -/
lemma nonUniqueDecompTau_def (j : Fin 4) : nonUniqueDecompTau j = Pi.single j 1 := rfl

/-- Definitional formula for `nonUniqueDecompPart`. -/
lemma nonUniqueDecompPart_def : nonUniqueDecompPart = ![{0, 1}, {2, 3}, {0, 2}, {1, 3}] := rfl

/-- Definitional formula for `nonUniqueDecompU1`. -/
lemma nonUniqueDecompU1_def (s : Fin 4) : nonUniqueDecompU1 s =
    ∑ p ∈ upperPairs (nonUniqueDecompPart s),
      rankOneSymm (nonUniqueDecompTau p.1 + nonUniqueDecompTau p.2) := rfl

/-- Second distinct face-cone decomposition family $U_2(s) \in \mathcal{F}(s)$ summing to
`nonUniqueDecompU0`, shifting $e_0 e_0^\top$ from $s = 2$ to $s = 0$. -/
noncomputable def nonUniqueDecompU2 (s : Fin 4) : Matrix.SymmFrobenius (Fin 4) :=
  if s = 0 then nonUniqueDecompU1 0 + rankOneSymm (nonUniqueDecompTau 0)
  else if s = 2 then nonUniqueDecompU1 2 - rankOneSymm (nonUniqueDecompTau 0)
  else nonUniqueDecompU1 s

/-- Alternative decomposition $\bar U(s) \in \mathcal{F}(s)$ summing to `nonUniqueDecompU0` for
which $\mathcal{A}(X^0, 0) + \mathcal{A}(\bar U(0), 0)$ fails positive definiteness. -/
noncomputable def nonUniqueDecompUBar (s : Fin 4) : Matrix.SymmFrobenius (Fin 4) :=
  if s = 0 then rankOneSymm (nonUniqueDecompTau 0 + nonUniqueDecompTau 1)
  else if s = 2 then nonUniqueDecompU1 2 + rankOneSymm (nonUniqueDecompTau 0 + nonUniqueDecompTau 0)
  else if s = 3 then nonUniqueDecompU1 3 + rankOneSymm (nonUniqueDecompTau 1 + nonUniqueDecompTau 1)
  else nonUniqueDecompU1 s

private lemma nonUniqueDecompX0_mem_copositiveCone :
    nonUniqueDecompX0 ∈ copositiveCone (Fin 4) := by
  refine mem_copositiveCone_of_nonneg_entries fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [nonUniqueDecompX0, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]

private lemma nonUniqueDecomp_quadForm (t : Fin 4 → ℝ) :
    t ⬝ᵥ (nonUniqueDecompX0.toMatrix *ᵥ t) = 2 * (t 0 * t 3 + t 1 * t 2) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, nonUniqueDecompX0, map_add,
    Matrix.add_apply, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  norm_num
  ring

private lemma nonUniqueDecomp_zeroAnnihilator (j : Fin 4) :
    zeroAnnihilator nonUniqueDecompX0 (nonUniqueDecompTau j) =
      Finset.univ.filter fun k : Fin 4 ↦
        ¬((j = 0 ∧ k = 3) ∨ (j = 3 ∧ k = 0) ∨ (j = 1 ∧ k = 2) ∨ (j = 2 ∧ k = 1)) := by
  ext k
  rw [mem_zeroAnnihilator_iff, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    nonUniqueDecompX0, nonUniqueDecompTau, map_add, Matrix.add_apply,
    Matrix.SymmFrobenius.toMatrix_symmSingle_apply, Pi.single_apply]
  fin_cases j <;> fin_cases k <;> norm_num

private lemma nonUniqueDecompPart_zero (h : 0 < 4) : nonUniqueDecompPart ⟨0, h⟩ = {0, 1} := rfl
private lemma nonUniqueDecompPart_one (h : 1 < 4) : nonUniqueDecompPart ⟨1, h⟩ = {2, 3} := rfl
private lemma nonUniqueDecompPart_two (h : 2 < 4) : nonUniqueDecompPart ⟨2, h⟩ = {0, 2} := rfl
private lemma nonUniqueDecompPart_three (h : 3 < 4) : nonUniqueDecompPart ⟨3, h⟩ = {1, 3} := rfl

private lemma nonUniqueDecomp_isMaximalZeroCover :
    IsMaximalZeroCover nonUniqueDecompX0 Finset.univ nonUniqueDecompTau
      Finset.univ nonUniqueDecompPart := by
  have hτ : ∀ j ∈ (Finset.univ : Finset (Fin 4)),
      nonUniqueDecompTau j ∈ normZeroSet nonUniqueDecompX0 := by
    intro j _
    refine ⟨Optimization.single_mem_piStdSimplex j, ?_⟩
    rw [nonUniqueDecomp_quadForm]
    fin_cases j <;> simp [nonUniqueDecompTau]
  rw [isMaximalZeroCover_iff_maximalCliques nonUniqueDecompX0_mem_copositiveCone hτ
    Finset.univ_nonempty]
  have hcl_part : ∀ s : Fin 4,
      IsMaximalZeroClique nonUniqueDecompX0 Finset.univ nonUniqueDecompTau
        (nonUniqueDecompPart s) := by
    intro s
    refine ⟨⟨Finset.subset_univ _, ?_, ?_⟩, fun C' hC' hsub ↦ ?_⟩
    · fin_cases s <;> simp [nonUniqueDecompPart]
    · intro i hi j hj
      rw [zeroCompatible_iff]
      intro k hk
      rw [mem_vecSupp_iff, nonUniqueDecompTau, Pi.single_apply] at hk
      split_ifs at hk with hik
      · subst hik
        have hmem : k ∈ zeroAnnihilator nonUniqueDecompX0 (nonUniqueDecompTau i) := by
          rw [nonUniqueDecomp_zeroAnnihilator]
          fin_cases s
          · rw [nonUniqueDecompPart_zero, Finset.mem_insert, Finset.mem_singleton] at hi hj
            rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> decide
          · rw [nonUniqueDecompPart_one, Finset.mem_insert, Finset.mem_singleton] at hi hj
            rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> decide
          · rw [nonUniqueDecompPart_two, Finset.mem_insert, Finset.mem_singleton] at hi hj
            rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> decide
          · rw [nonUniqueDecompPart_three, Finset.mem_insert, Finset.mem_singleton] at hi hj
            rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> decide
        exact mem_zeroAnnihilator_iff.mp hmem
      · simp at hk
    · apply Finset.Subset.antisymm hsub
      intro x hx
      by_contra hx_not
      have hcompat := hC'.2.2
      fin_cases s <;> dsimp only at hsub
      · rw [nonUniqueDecompPart_zero, Finset.mem_insert, Finset.mem_singleton, not_or] at hx_not
        fin_cases x <;> dsimp only at hx_not
        · exact absurd rfl hx_not.1
        · exact absurd rfl hx_not.2
        · have h := hcompat 1 (hsub (by decide)) 2 hx
            ((mem_vecSupp_iff (k := 2)).mpr (by simp [nonUniqueDecompTau]))
          rw [nonUniqueDecomp_zeroAnnihilator] at h; simp at h
        · have h := hcompat 0 (hsub (by decide)) 3 hx
            ((mem_vecSupp_iff (k := 3)).mpr (by simp [nonUniqueDecompTau]))
          rw [nonUniqueDecomp_zeroAnnihilator] at h; simp at h
      · rw [nonUniqueDecompPart_one, Finset.mem_insert, Finset.mem_singleton, not_or] at hx_not
        fin_cases x <;> dsimp only at hx_not
        · have h := hcompat 3 (hsub (by decide)) 0 hx
            ((mem_vecSupp_iff (k := 0)).mpr (by simp [nonUniqueDecompTau]))
          rw [nonUniqueDecomp_zeroAnnihilator] at h; simp at h
        · have h := hcompat 2 (hsub (by decide)) 1 hx
            ((mem_vecSupp_iff (k := 1)).mpr (by simp [nonUniqueDecompTau]))
          rw [nonUniqueDecomp_zeroAnnihilator] at h; simp at h
        · exact absurd rfl hx_not.1
        · exact absurd rfl hx_not.2
      · rw [nonUniqueDecompPart_two, Finset.mem_insert, Finset.mem_singleton, not_or] at hx_not
        fin_cases x <;> dsimp only at hx_not
        · exact absurd rfl hx_not.1
        · have h := hcompat 2 (hsub (by decide)) 1 hx
            ((mem_vecSupp_iff (k := 1)).mpr (by simp [nonUniqueDecompTau]))
          rw [nonUniqueDecomp_zeroAnnihilator] at h; simp at h
        · exact absurd rfl hx_not.2
        · have h := hcompat 0 (hsub (by decide)) 3 hx
            ((mem_vecSupp_iff (k := 3)).mpr (by simp [nonUniqueDecompTau]))
          rw [nonUniqueDecomp_zeroAnnihilator] at h; simp at h
      · rw [nonUniqueDecompPart_three, Finset.mem_insert, Finset.mem_singleton, not_or] at hx_not
        fin_cases x <;> dsimp only at hx_not
        · have h := hcompat 3 (hsub (by decide)) 0 hx
            ((mem_vecSupp_iff (k := 0)).mpr (by simp [nonUniqueDecompTau]))
          rw [nonUniqueDecomp_zeroAnnihilator] at h; simp at h
        · exact absurd rfl hx_not.1
        · have h := hcompat 1 (hsub (by decide)) 2 hx
            ((mem_vecSupp_iff (k := 2)).mpr (by simp [nonUniqueDecompTau]))
          rw [nonUniqueDecomp_zeroAnnihilator] at h; simp at h
        · exact absurd rfl hx_not.2
  refine ⟨fun s _ s' _ hne ↦ ?_, fun s _ ↦ hcl_part s, fun C hC ↦ ?_⟩
  · fin_cases s <;> fin_cases s' <;> first | rfl | exact absurd hne (by decide)
  · have hno03 : ¬ (0 ∈ C ∧ 3 ∈ C) := fun ⟨h0, h3⟩ ↦ by
      have h := hC.1.2.2 0 h0 3 h3 ((mem_vecSupp_iff (k := 3)).mpr (by simp [nonUniqueDecompTau]))
      rw [nonUniqueDecomp_zeroAnnihilator] at h; simp at h
    have hno12 : ¬ (1 ∈ C ∧ 2 ∈ C) := fun ⟨h1, h2⟩ ↦ by
      have h := hC.1.2.2 1 h1 2 h2 ((mem_vecSupp_iff (k := 2)).mpr (by simp [nonUniqueDecompTau]))
      rw [nonUniqueDecomp_zeroAnnihilator] at h; simp at h
    by_cases h0 : 0 ∈ C
    · have h3 : 3 ∉ C := fun h3 ↦ hno03 ⟨h0, h3⟩
      by_cases h1 : 1 ∈ C
      · have h2 : 2 ∉ C := fun h2 ↦ hno12 ⟨h1, h2⟩
        have hsub : C ⊆ nonUniqueDecompPart 0 := fun x hx ↦ by
          change x ∈ ({0, 1} : Finset (Fin 4))
          rw [Finset.mem_insert, Finset.mem_singleton]
          fin_cases x <;> dsimp only at hx ⊢ <;> tauto
        exact ⟨0, Finset.mem_univ _, (hC.2 _ (hcl_part 0).1 hsub).symm⟩
      · have hsub : C ⊆ nonUniqueDecompPart 2 := fun x hx ↦ by
          change x ∈ ({0, 2} : Finset (Fin 4))
          rw [Finset.mem_insert, Finset.mem_singleton]
          fin_cases x <;> dsimp only at hx ⊢ <;> tauto
        exact ⟨2, Finset.mem_univ _, (hC.2 _ (hcl_part 2).1 hsub).symm⟩
    · by_cases h1 : 1 ∈ C
      · have h2 : 2 ∉ C := fun h2 ↦ hno12 ⟨h1, h2⟩
        have hsub : C ⊆ nonUniqueDecompPart 3 := fun x hx ↦ by
          change x ∈ ({1, 3} : Finset (Fin 4))
          rw [Finset.mem_insert, Finset.mem_singleton]
          fin_cases x <;> dsimp only at hx ⊢ <;> tauto
        exact ⟨3, Finset.mem_univ _, (hC.2 _ (hcl_part 3).1 hsub).symm⟩
      · have hsub : C ⊆ nonUniqueDecompPart 1 := fun x hx ↦ by
          change x ∈ ({2, 3} : Finset (Fin 4))
          rw [Finset.mem_insert, Finset.mem_singleton]
          fin_cases x <;> dsimp only at hx ⊢ <;> tauto
        exact ⟨1, Finset.mem_univ _, (hC.2 _ (hcl_part 1).1 hsub).symm⟩

/-- **Failure of decomposition uniqueness when Assumption jj) fails** (`\label{S-5}`,
lines 917–925): for `(nonUniqueDecompX0, nonUniqueDecompU0) ∈ copositiveComplementaritySet (Fin 4)`,
Assumption j) (`IsDualStrictlyComplementary`) holds, Assumption jj) (`IsFaceSpanIndependent`)
fails, there exist two distinct families `nonUniqueDecompU1 ≠ nonUniqueDecompU2` in `faceCpCone`
summing to `U⁰`, and the alternative decomposition `nonUniqueDecompUBar` fails positive
definiteness of `X⁰(0) + W⁰(0)`. -/
theorem counterexample_nonUniqueDecomp_without_assumption_jj :
    (nonUniqueDecompX0, nonUniqueDecompU0) ∈ copositiveComplementaritySet (Fin 4) ∧
    (normZeroSet nonUniqueDecompX0).Nonempty ∧
    IsZeroVertexIndexing nonUniqueDecompX0 Finset.univ nonUniqueDecompTau ∧
    IsMaximalZeroCover nonUniqueDecompX0 Finset.univ nonUniqueDecompTau
      Finset.univ nonUniqueDecompPart ∧
    IsDualStrictlyComplementary nonUniqueDecompX0 nonUniqueDecompU0 ∧
    ¬ IsFaceSpanIndependent nonUniqueDecompTau Finset.univ nonUniqueDecompPart ∧
    ((∀ s ∈ Finset.univ,
        nonUniqueDecompU1 s ∈ faceCpCone nonUniqueDecompTau nonUniqueDecompPart s) ∧
      nonUniqueDecompU0 = ∑ s : Fin 4, nonUniqueDecompU1 s) ∧
    ((∀ s ∈ Finset.univ,
        nonUniqueDecompU2 s ∈ faceCpCone nonUniqueDecompTau nonUniqueDecompPart s) ∧
      nonUniqueDecompU0 = ∑ s : Fin 4, nonUniqueDecompU2 s) ∧
    (∃ s ∈ Finset.univ, nonUniqueDecompU1 s ≠ nonUniqueDecompU2 s) ∧
    ((∀ s ∈ Finset.univ,
        nonUniqueDecompUBar s ∈ faceCpCone nonUniqueDecompTau nonUniqueDecompPart s) ∧
      nonUniqueDecompU0 = ∑ s : Fin 4, nonUniqueDecompUBar s ∧
      ∃ s ∈ Finset.univ,
        principalSubmatrix (activeSupport nonUniqueDecompTau nonUniqueDecompPart s)
            nonUniqueDecompX0 +
          principalSubmatrix (activeSupport nonUniqueDecompTau nonUniqueDecompPart s)
            (nonUniqueDecompUBar s) ∉
          interior (ProperCone.psdCone
            ↥(activeSupport nonUniqueDecompTau nonUniqueDecompPart s) : Set _)) := by
  have hne : (normZeroSet nonUniqueDecompX0).Nonempty := by
    refine ⟨nonUniqueDecompTau 0, Optimization.single_mem_piStdSimplex 0, ?_⟩
    rw [nonUniqueDecomp_quadForm]; simp [nonUniqueDecompTau]
  have hJ : IsZeroVertexIndexing nonUniqueDecompX0 Finset.univ nonUniqueDecompTau := by
    refine ⟨fun i _ j _ hij ↦ ?_, ?_⟩
    · have h := congrFun hij i
      by_contra hne_ij
      simp [nonUniqueDecompTau, Ne.symm hne_ij] at h
    · have hconv_eq : convexHull ℝ (normZeroSet nonUniqueDecompX0) =
          convexHull ℝ ((fun k : ↥(Finset.univ : Finset (Fin 4)) ↦ Pi.single k.1 (1 : ℝ)) ''
            Set.univ) := by
        refine Subset.antisymm (convexHull_min (fun t ht ↦ ?_) (convex_convexHull ℝ _))
          (convexHull_mono ?_)
        · rw [← Finset.coe_univ, mem_convexHull_image_finset_iff]
          refine ⟨fun k : ↥(Finset.univ : Finset (Fin 4)) ↦ t k.1,
            fun k _ ↦ ht.1.1 k.1, ?_, ?_⟩
          · rw [Finset.sum_coe_sort Finset.univ t]; exact ht.1.2
          · ext q
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            rw [Finset.sum_eq_single ⟨q, Finset.mem_univ q⟩
              (fun b _ hb ↦ by simp [Pi.single_eq_of_ne (Ne.symm (Subtype.coe_ne_coe.mpr hb))])
              (fun h ↦ absurd (Finset.mem_univ _) h)]
            simp
        · rintro _ ⟨k, -, rfl⟩
          refine ⟨Optimization.single_mem_piStdSimplex k.1, ?_⟩
          rw [nonUniqueDecomp_quadForm]; fin_cases k <;> simp
      rw [zeroVertexSet_def, hconv_eq, extremePoints_convexHull_single_image]
      ext v; simp [nonUniqueDecompTau]
  have hmax := nonUniqueDecomp_isMaximalZeroCover
  have hdual : IsDualStrictlyComplementary nonUniqueDecompX0 nonUniqueDecompU0 := by
    rw [isDualStrictlyComplementary_iff_exists_pos_upperPairs nonUniqueDecompX0_mem_copositiveCone
      hne hJ hmax]
    refine ⟨nonUniqueDecompU1, fun s _ ↦ Submodule.sum_mem _ fun p hp ↦ ?_, rfl,
      fun s _ ↦ ⟨fun _ ↦ 1, 0, fun i ↦ Fin.elim0 i, fun _ _ ↦ zero_lt_one,
        fun i ↦ Fin.elim0 i, ?_⟩⟩
    · obtain ⟨hp1, hp2, -⟩ := mem_upperPairs_iff.mp hp
      exact rankOneSymm_add_mem_faceCpCone hp1 hp2
    · simp [nonUniqueDecompU1]
  have hU1_mem : ∀ s ∈ Finset.univ,
      nonUniqueDecompU1 s ∈ faceCpCone nonUniqueDecompTau nonUniqueDecompPart s := by
    intro s _
    refine Submodule.sum_mem _ fun p hp ↦ ?_
    obtain ⟨hp1, hp2, -⟩ := mem_upperPairs_iff.mp hp
    exact rankOneSymm_add_mem_faceCpCone hp1 hp2
  have hcomp : (nonUniqueDecompX0, nonUniqueDecompU0) ∈ copositiveComplementaritySet (Fin 4) :=
    hdual.mem_copositiveComplementaritySet
  have hnot_jj : ¬ IsFaceSpanIndependent nonUniqueDecompTau Finset.univ nonUniqueDecompPart := by
    intro hind
    rw [isFaceSpanIndependent_def] at hind
    let W : ↥(Finset.univ : Finset (Fin 4)) → Submodule ℝ (Matrix.SymmFrobenius (Fin 4)) :=
      fun s ↦
        Submodule.span ℝ (rankOneSymm '' normZeroFace nonUniqueDecompTau nonUniqueDecompPart s.1)
    change iSupIndep W at hind
    have hdisj : Disjoint (W ⟨0, Finset.mem_univ 0⟩) (W ⟨2, Finset.mem_univ 2⟩) :=
      (hind ⟨0, Finset.mem_univ 0⟩).mono_right
        (le_iSup_of_le (f := fun j : ↥(Finset.univ : Finset (Fin 4)) ↦
          ⨆ (_ : j ≠ ⟨0, Finset.mem_univ 0⟩), W j) ⟨2, Finset.mem_univ 2⟩
          (le_iSup (f := fun _ : (⟨2, Finset.mem_univ 2⟩ : ↥(Finset.univ : Finset (Fin 4))) ≠
            ⟨0, Finset.mem_univ 0⟩ ↦ W ⟨2, Finset.mem_univ 2⟩) (by decide)))
    have he0_mem0 : rankOneSymm (nonUniqueDecompTau 0) ∈ W ⟨0, Finset.mem_univ 0⟩ := by
      dsimp only [W]; rw [← span_faceCpCone_eq_span_rankOneSymm]
      exact Submodule.subset_span (PointedCone.subset_hull
        ⟨nonUniqueDecompTau 0, tau_mem_normZeroFace _ _ (by simp [nonUniqueDecompPart]), rfl⟩)
    have he0_mem2 : rankOneSymm (nonUniqueDecompTau 0) ∈ W ⟨2, Finset.mem_univ 2⟩ := by
      dsimp only [W]; rw [← span_faceCpCone_eq_span_rankOneSymm]
      exact Submodule.subset_span (PointedCone.subset_hull
        ⟨nonUniqueDecompTau 0, tau_mem_normZeroFace _ _ (by simp [nonUniqueDecompPart]), rfl⟩)
    have h0_eq : rankOneSymm (nonUniqueDecompTau 0) = 0 :=
      (Submodule.mem_bot ℝ).mp (Disjoint.le_bot hdisj ⟨he0_mem0, he0_mem2⟩)
    have h00 : (rankOneSymm (nonUniqueDecompTau 0)).toMatrix 0 0 = 0 := by rw [h0_eq]; rfl
    simp [nonUniqueDecompTau] at h00
  have he0_mem2_face : rankOneSymm (nonUniqueDecompTau 0) ∈
      faceCpCone nonUniqueDecompTau nonUniqueDecompPart 2 :=
    PointedCone.subset_hull
      ⟨nonUniqueDecompTau 0, tau_mem_normZeroFace _ _ (by simp [nonUniqueDecompPart]), rfl⟩
  have hU2_2_eq : nonUniqueDecompU2 2 =
      rankOneSymm (nonUniqueDecompTau 0 + nonUniqueDecompTau 2) +
        rankOneSymm (nonUniqueDecompTau 2 + nonUniqueDecompTau 2) +
        (3 : ℝ) • rankOneSymm (nonUniqueDecompTau 0) := by
    have hsub2 : nonUniqueDecompU2 2 =
        nonUniqueDecompU1 2 - rankOneSymm (nonUniqueDecompTau 0) := by
      simp [nonUniqueDecompU2]
    have hup2 : upperPairs (nonUniqueDecompPart 2) = {(0, 0), (0, 2), (2, 2)} := by decide
    rw [hsub2, nonUniqueDecompU1, hup2]
    ext i j
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.reduceEq, and_false,
      or_self, not_false_eq_true, Finset.sum_insert, map_sub, map_add,
      map_smul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      toMatrix_rankOneSymm_apply, nonUniqueDecompTau, Pi.add_apply, Pi.single_apply,
      smul_eq_mul]
    fin_cases i <;> fin_cases j <;> dsimp only <;> norm_num
  have hU2_mem : ∀ s ∈ Finset.univ,
      nonUniqueDecompU2 s ∈ faceCpCone nonUniqueDecompTau nonUniqueDecompPart s := by
    intro s _
    fin_cases s <;> dsimp only
    · simpa [nonUniqueDecompU2] using (faceCpCone nonUniqueDecompTau nonUniqueDecompPart 0).add_mem
        (hU1_mem 0 (Finset.mem_univ _))
        (PointedCone.subset_hull ⟨nonUniqueDecompTau 0,
          tau_mem_normZeroFace _ _ (by simp [nonUniqueDecompPart]), rfl⟩)
    · simpa [nonUniqueDecompU2] using hU1_mem 1 (Finset.mem_univ _)
    · rw [show (⟨2, _⟩ : Fin 4) = 2 from rfl, hU2_2_eq]
      exact (faceCpCone _ _ 2).add_mem
        ((faceCpCone _ _ 2).add_mem
          (rankOneSymm_add_mem_faceCpCone
            (by simp [nonUniqueDecompPart]) (by simp [nonUniqueDecompPart]))
          (rankOneSymm_add_mem_faceCpCone
            (by simp [nonUniqueDecompPart]) (by simp [nonUniqueDecompPart])))
        ((faceCpCone _ _ 2).smul_mem (by norm_num) he0_mem2_face)
    · simpa [nonUniqueDecompU2] using hU1_mem 3 (Finset.mem_univ _)
  have hU2_sum : nonUniqueDecompU0 = ∑ s : Fin 4, nonUniqueDecompU2 s := by
    rw [nonUniqueDecompU0, Fin.sum_univ_four, Fin.sum_univ_four]
    ext i j
    simp [nonUniqueDecompU2, nonUniqueDecompU1]
    ring
  have hU1_ne_U2 : ∃ s ∈ Finset.univ, nonUniqueDecompU1 s ≠ nonUniqueDecompU2 s := by
    refine ⟨0, Finset.mem_univ 0, fun heq ↦ ?_⟩
    have h00 := congrArg (fun M : Matrix.SymmFrobenius (Fin 4) ↦ M.toMatrix 0 0) heq
    simp [nonUniqueDecompU2, nonUniqueDecompTau] at h00
  have hUBar_mem : ∀ s ∈ Finset.univ,
      nonUniqueDecompUBar s ∈ faceCpCone nonUniqueDecompTau nonUniqueDecompPart s := by
    intro s _
    fin_cases s <;> dsimp only
    · simpa [nonUniqueDecompUBar] using
        rankOneSymm_add_mem_faceCpCone (s := (0 : Fin 4)) (by simp [nonUniqueDecompPart])
          (by simp [nonUniqueDecompPart])
    · simpa [nonUniqueDecompUBar] using hU1_mem 1 (Finset.mem_univ _)
    · simpa [nonUniqueDecompUBar] using (faceCpCone _ _ 2).add_mem
        (hU1_mem 2 (Finset.mem_univ _))
        (rankOneSymm_add_mem_faceCpCone
          (by simp [nonUniqueDecompPart]) (by simp [nonUniqueDecompPart]))
    · simpa [nonUniqueDecompUBar] using (faceCpCone _ _ 3).add_mem
        (hU1_mem 3 (Finset.mem_univ _))
        (rankOneSymm_add_mem_faceCpCone
          (by simp [nonUniqueDecompPart]) (by simp [nonUniqueDecompPart]))
  have hUBar_sum : nonUniqueDecompU0 = ∑ s : Fin 4, nonUniqueDecompUBar s := by
    have hup0 : upperPairs (nonUniqueDecompPart 0) = {(0, 0), (0, 1), (1, 1)} := by decide
    have hup2 : upperPairs (nonUniqueDecompPart 2) = {(0, 0), (0, 2), (2, 2)} := by decide
    have hup3 : upperPairs (nonUniqueDecompPart 3) = {(1, 1), (1, 3), (3, 3)} := by decide
    rw [nonUniqueDecompU0, Fin.sum_univ_four, Fin.sum_univ_four]
    ext i j
    simp only [nonUniqueDecompUBar, nonUniqueDecompU1, hup0, hup2, hup3, nonUniqueDecompTau,
      Pi.single_apply, ↓reduceIte, Fin.reduceEq, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq, and_false, or_self, not_false_eq_true, Finset.sum_insert,
      map_add, Matrix.add_apply, toMatrix_rankOneSymm_apply, Pi.add_apply]
    fin_cases i <;> fin_cases j <;> dsimp only <;> norm_num <;> linarith
  have hUBar_not_int : ∃ s ∈ Finset.univ,
      principalSubmatrix (activeSupport nonUniqueDecompTau nonUniqueDecompPart s)
          nonUniqueDecompX0 +
        principalSubmatrix (activeSupport nonUniqueDecompTau nonUniqueDecompPart s)
          (nonUniqueDecompUBar s) ∉
        interior (ProperCone.psdCone
          ↥(activeSupport nonUniqueDecompTau nonUniqueDecompPart s) : Set _) := by
    refine ⟨0, Finset.mem_univ 0, fun hint ↦ ?_⟩
    rw [ProperCone.mem_interior_psdCone_iff] at hint
    have h0_mem : (0 : Fin 4) ∈ activeSupport nonUniqueDecompTau nonUniqueDecompPart 0 :=
      mem_activeSupport_iff.mpr ⟨0, by simp [nonUniqueDecompPart], by simp [nonUniqueDecompTau]⟩
    let v : ↥(activeSupport nonUniqueDecompTau nonUniqueDecompPart 0) → ℝ :=
      fun k ↦ if k.1 = 0 then 1 else -1
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      have h := congrFun h0 ⟨0, h0_mem⟩
      simp [v] at h
    have hpos := hint.dotProduct_mulVec_pos hv_ne
    have hsub_eq : activeSupport nonUniqueDecompTau nonUniqueDecompPart 0 = {0, 1} := by
      ext k
      rw [mem_activeSupport_iff]
      fin_cases k <;> simp [nonUniqueDecompPart, nonUniqueDecompTau, Pi.single_apply]
    have hzero : star v ⬝ᵥ ((principalSubmatrix
        (activeSupport nonUniqueDecompTau nonUniqueDecompPart 0)
          (nonUniqueDecompX0 + nonUniqueDecompUBar 0)).toMatrix *ᵥ v) = 0 := by
      rw [star_trivial, dotProduct_mulVec_principalSubmatrix]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, v, hsub_eq,
        nonUniqueDecompX0, nonUniqueDecompUBar, nonUniqueDecompTau,
        Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    have hpos' : 0 < star v ⬝ᵥ ((principalSubmatrix
        (activeSupport nonUniqueDecompTau nonUniqueDecompPart 0)
          (nonUniqueDecompX0 + nonUniqueDecompUBar 0)).toMatrix *ᵥ v) := by
      simpa only [map_add] using hpos
    linarith
  exact ⟨hcomp, hne, hJ, hmax, hdual, hnot_jj, ⟨hU1_mem, rfl⟩, ⟨hU2_mem, hU2_sum⟩, hU1_ne_U2,
    ⟨hUBar_mem, hUBar_sum, hUBar_not_int⟩⟩

end NonUniqueDecomposition

/-! ### 3. Example 2: Violation of Assumption jjj) in Theorem 4.1 -/

section Example2

/-- First generating vector $a(\varepsilon) = (1, -1, \varepsilon)^\top$ for Example 2. -/
def ex2VecA (ε : ℝ) : Fin 3 → ℝ := ![1, -1, ε]

/-- Second generating vector $b(\varepsilon) = (0, -\varepsilon, 1)^\top$ for Example 2. -/
def ex2VecB (ε : ℝ) : Fin 3 → ℝ := ![0, -ε, 1]

/-- Dual generating vector $\tau(\varepsilon) = (1 - \varepsilon^2, 1, \varepsilon)^\top$ for
Example 2. -/
def ex2VecTau (ε : ℝ) : Fin 3 → ℝ := ![1 - ε ^ 2, 1, ε]

/-- Primal family $X(\varepsilon) = a(\varepsilon)a(\varepsilon)^\top +
b(\varepsilon)b(\varepsilon)^\top \in \mathbb{S}_+(3) \subset \mathcal{COP}(3)$ for Example 2. -/
noncomputable def ex2X (ε : ℝ) : Matrix.SymmFrobenius (Fin 3) :=
  rankOneSymm (ex2VecA ε) + rankOneSymm (ex2VecB ε)

/-- Dual family $U(\varepsilon) = \tau(\varepsilon)\tau(\varepsilon)^\top \in \mathcal{CP}(3)$ for
Example 2. -/
noncomputable def ex2U (ε : ℝ) : Matrix.SymmFrobenius (Fin 3) :=
  rankOneSymm (ex2VecTau ε)

/-- Normalized vertex $\tau^*(0) = (1/2, 1/2, 0)^\top \in T_a(X^0)$ for Example 2. -/
noncomputable def ex2NormTau : Fin 1 → Fin 3 → ℝ :=
  fun _ ↦ ![1 / 2, 1 / 2, 0]

/-- Trivial singleton cover $J(0) = \{0\}$ for Example 2. -/
def ex2Part : Fin 1 → Finset (Fin 1) := fun _ ↦ Finset.univ

/-- **Example 2 (violation of Assumption jjj) in Theorem 4.1)** (`\label{S-5}`, lines 1024–1061):
for `X⁰ = ex2X 0` and `U⁰ = ex2U 0`, Assumptions j) (`IsDualStrictlyComplementary`) and jj)
(`IsFaceSpanIndependent`) hold while Assumption jjj) (`IsExactZeroAnnihilator`) fails; the
convergent family `(ex2X ε, ex2U ε)` lies in `copositiveComplementaritySet (Fin 3)` for
`ε ∈ [0, 1]`, yet for `0 < ε < 1`, `X(0, ε) W(0, ε) + W(0, ε) X(0, ε) ≠ 0` and `(U(ε))_{2,q} ≠ 0`
for all `q : Fin 3`. -/
theorem counterexample_thm41_without_assumption_jjj :
    (ex2X 0, ex2U 0) ∈ copositiveComplementaritySet (Fin 3) ∧
    (normZeroSet (ex2X 0)).Nonempty ∧
    IsZeroVertexIndexing (ex2X 0) Finset.univ ex2NormTau ∧
    IsMaximalZeroCover (ex2X 0) Finset.univ ex2NormTau Finset.univ ex2Part ∧
    IsDualStrictlyComplementary (ex2X 0) (ex2U 0) ∧
    IsFaceSpanIndependent ex2NormTau Finset.univ ex2Part ∧
    ¬ IsExactZeroAnnihilator (ex2X 0) ex2NormTau Finset.univ ex2Part ∧
    (∀ ε ∈ Set.Icc (0 : ℝ) 1, (ex2X ε, ex2U ε) ∈ copositiveComplementaritySet (Fin 3)) ∧
    Tendsto (fun ε ↦ (ex2X ε, ex2U ε)) (𝓝 0) (𝓝 (ex2X 0, ex2U 0)) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      let P₀ := activeSupport ex2NormTau ex2Part 0
      (principalSubmatrix P₀ (ex2X ε)).toMatrix * (principalSubmatrix P₀ (ex2U ε)).toMatrix +
        (principalSubmatrix P₀ (ex2U ε)).toMatrix * (principalSubmatrix P₀ (ex2X ε)).toMatrix ≠ 0 ∧
      ∀ q : Fin 3, (ex2U ε).toMatrix 2 q ≠ 0) := by
  have hmem_comp : ∀ ε ∈ Set.Icc (0 : ℝ) 1,
      (ex2X ε, ex2U ε) ∈ copositiveComplementaritySet (Fin 3) := by
    rintro ε ⟨hε0, hε1⟩
    rw [mem_copositiveComplementaritySet_iff]
    refine ⟨psdCone_le_copositiveCone (Fin 3) ((ProperCone.psdCone (Fin 3)).add_mem
        (ProperCone.outerSelf_mem_psdCone _) (ProperCone.outerSelf_mem_psdCone _)),
      rankOneSymm_mem_cpCone fun k ↦ ?_, ?_⟩
    · fin_cases k <;> dsimp only [ex2VecTau]
      · change 0 ≤ 1 - ε ^ 2; nlinarith
      · exact zero_le_one
      · exact hε0
    · simp only [ex2X, ex2U, inner_add_left, inner_rankOneSymm_right, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three, ex2VecA, ex2VecB, ex2VecTau]
      norm_num
      ring
  have hcomp0 := hmem_comp 0 ⟨le_rfl, zero_le_one⟩
  have hquad0 : ∀ t : Fin 3 → ℝ,
      t ⬝ᵥ ((ex2X 0).toMatrix *ᵥ t) = (t 0 - t 1) ^ 2 + (t 2) ^ 2 := by
    intro t
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, ex2X, map_add, Matrix.add_apply,
      toMatrix_rankOneSymm_apply, ex2VecA, ex2VecB]
    norm_num
    ring
  have hnorm0 : normZeroSet (ex2X 0) =
      (fun k : ↥(Finset.univ : Finset (Fin 1)) ↦ ex2NormTau k.1) '' Set.univ := by
    ext t
    rw [mem_normZeroSet_iff, mem_piStdSimplex_iff_nonneg_sum, hquad0]
    refine ⟨fun ⟨⟨ht0, htsum⟩, hq0⟩ ↦ ?_, ?_⟩
    · have ht2 : t 2 = 0 := by nlinarith [sq_nonneg (t 0 - t 1)]
      have ht01 : t 0 = t 1 := by nlinarith [sq_nonneg (t 0 - t 1)]
      rw [Fin.sum_univ_three] at htsum
      refine ⟨⟨0, Finset.mem_univ 0⟩, Set.mem_univ _, ?_⟩
      ext q
      fin_cases q
      · change (1 / 2 : ℝ) = t 0; linarith
      · change (1 / 2 : ℝ) = t 1; linarith
      · change (0 : ℝ) = t 2; exact ht2.symm
    · rintro ⟨⟨k, -⟩, -, rfl⟩
      fin_cases k
      refine ⟨⟨fun q ↦ ?_, ?_⟩, ?_⟩
      · fin_cases q <;> simp [ex2NormTau]
      · rw [Fin.sum_univ_three]; simp [ex2NormTau]; norm_num
      · simp [ex2NormTau]
  have hne : (normZeroSet (ex2X 0)).Nonempty := by
    rw [hnorm0]; exact ⟨ex2NormTau 0, ⟨0, Finset.mem_univ 0⟩, Set.mem_univ _, rfl⟩
  have hJ : IsZeroVertexIndexing (ex2X 0) Finset.univ ex2NormTau := by
    refine ⟨fun i _ j _ _ ↦ Subsingleton.elim i j, ?_⟩
    rw [zeroVertexSet_def, hnorm0]
    have himg : ((fun k : ↥(Finset.univ : Finset (Fin 1)) ↦ ex2NormTau k.1) '' Set.univ) =
        {ex2NormTau 0} := by
      ext v; simp [eq_comm]
    rw [himg, convexHull_singleton, extremePoints_singleton]
    ext v; simp
  have hmax : IsMaximalZeroCover (ex2X 0) Finset.univ ex2NormTau Finset.univ ex2Part :=
    isMaximalZeroCover_single_clique hcomp0.1
      (fun j ↦ by rw [hnorm0]; exact ⟨⟨j, Finset.mem_univ j⟩, Set.mem_univ _, rfl⟩)
      (fun i j ↦ by
        rw [Subsingleton.elim i j]
        exact zeroCompatible_refl hcomp0.1
          (by rw [hnorm0]; exact ⟨⟨j, Finset.mem_univ j⟩, Set.mem_univ _, rfl⟩))
  have hdual : IsDualStrictlyComplementary (ex2X 0) (ex2U 0) := by
    rw [isDualStrictlyComplementary_iff_exists_pos_upperPairs hcomp0.1 hne hJ hmax]
    have hU0_eq : ex2U 0 =
        ∑ _s ∈ (Finset.univ : Finset (Fin 1)),
          rankOneSymm (ex2NormTau 0 + ex2NormTau 0) := by
      rw [Finset.univ_unique, Finset.sum_singleton]
      ext i j
      simp only [ex2U, toMatrix_rankOneSymm_apply, ex2VecTau, ex2NormTau, Pi.add_apply]
      fin_cases i <;> fin_cases j <;> dsimp only <;> norm_num
    refine ⟨fun _ ↦ rankOneSymm (ex2NormTau 0 + ex2NormTau 0),
      fun _ _ ↦ rankOneSymm_add_mem_faceCpCone (by simp [ex2Part]) (by simp [ex2Part]),
      hU0_eq, fun s _ ↦ ⟨fun _ ↦ 1, 0, fun i ↦ Fin.elim0 i, fun _ _ ↦ zero_lt_one,
        fun i ↦ Fin.elim0 i, by
          have hup : upperPairs (ex2Part s) = {(0, 0)} := by
            rw [Subsingleton.elim s 0]; decide
          simp [hup]⟩⟩
  have hnot_jjj : ¬ IsExactZeroAnnihilator (ex2X 0) ex2NormTau Finset.univ ex2Part := by
    intro hexact
    have h0 := hexact 0 (Finset.mem_univ 0) 0 (by simp [ex2Part])
    have h2_mem : (2 : Fin 3) ∈ zeroAnnihilator (ex2X 0) (ex2NormTau 0) := by
      rw [mem_zeroAnnihilator_iff]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ex2X, ex2VecA, ex2VecB, ex2NormTau]
    rw [h0, mem_activeSupport_iff] at h2_mem
    obtain ⟨j, -, hj⟩ := h2_mem
    simp [ex2NormTau] at hj
  have htend : Tendsto (fun ε ↦ (ex2X ε, ex2U ε)) (𝓝 0) (𝓝 (ex2X 0, ex2U 0)) := by
    refine Tendsto.prodMk_nhds ?_ ?_
    · exact (continuous_iff_continuous_toMatrix_apply.mpr fun i j ↦ by
        simp only [ex2X, map_add, Matrix.add_apply, toMatrix_rankOneSymm_apply, ex2VecA, ex2VecB]
        fin_cases i <;> fin_cases j <;> dsimp only <;> fun_prop).tendsto 0
    · exact (continuous_iff_continuous_toMatrix_apply.mpr fun i j ↦ by
        simp only [ex2U, toMatrix_rankOneSymm_apply, ex2VecTau]
        fin_cases i <;> fin_cases j <;> dsimp only <;> fun_prop).tendsto 0
  refine ⟨hcomp0, hne, hJ, hmax, hdual, isFaceSpanIndependent_subsingleton _ _ _,
    hnot_jjj, hmem_comp, htend, fun ε hε0 hε1 ↦ ?_⟩
  dsimp only
  have h0_act : (0 : Fin 3) ∈ activeSupport ex2NormTau ex2Part 0 :=
    mem_activeSupport_iff.mpr ⟨0, by simp [ex2Part], by simp [ex2NormTau]⟩
  have h1_act : (1 : Fin 3) ∈ activeSupport ex2NormTau ex2Part 0 :=
    mem_activeSupport_iff.mpr ⟨0, by simp [ex2Part], by simp [ex2NormTau]⟩
  have h2_nact : (2 : Fin 3) ∉ activeSupport ex2NormTau ex2Part 0 := by
    rw [mem_activeSupport_iff]; push Not; intro j _; simp [ex2NormTau]
  refine ⟨fun hanti ↦ ?_, fun q ↦ ?_⟩
  · have hact_eq : activeSupport ex2NormTau ex2Part 0 = {0, 1} := by
      ext k; fin_cases k <;> simp [h0_act, h1_act, h2_nact]
    have h00 := congrFun (congrFun hanti ⟨0, h0_act⟩) ⟨0, h0_act⟩
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply,
      toMatrix_principalSubmatrix_apply] at h00
    rw [Finset.sum_coe_sort (activeSupport ex2NormTau ex2Part 0)
        (fun j : Fin 3 ↦ (ex2X ε).toMatrix _ j * (ex2U ε).toMatrix j _),
      Finset.sum_coe_sort (activeSupport ex2NormTau ex2Part 0)
        (fun j : Fin 3 ↦ (ex2U ε).toMatrix _ j * (ex2X ε).toMatrix j _),
      hact_eq] at h00
    simp only [Finset.mem_singleton, Fin.reduceEq, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton, ex2X, ex2U, map_add, Matrix.add_apply,
      toMatrix_rankOneSymm_apply, ex2VecA, ex2VecB, ex2VecTau] at h00
    norm_num at h00
    have hprod : ε ^ 2 * (1 - ε) * (1 + ε) = 0 := by linarith
    have hpos1 : 0 < 1 - ε := sub_pos.mpr hε1
    have hpos2 : 0 < 1 + ε := by linarith
    have h1 : 0 < ε ^ 2 * (1 - ε) := mul_pos (sq_pos_of_pos hε0) hpos1
    have h2 : 0 < ε ^ 2 * (1 - ε) * (1 + ε) := mul_pos h1 hpos2
    linarith
  · simp only [ex2U, toMatrix_rankOneSymm_apply, ex2VecTau]
    fin_cases q
    · have hval : (![1 - ε ^ 2, 1, ε] : Fin 3 → ℝ) 2 * (![1 - ε ^ 2, 1, ε] : Fin 3 → ℝ) 0 =
          ε * (1 - ε ^ 2) := by simp
      change (![1 - ε ^ 2, 1, ε] : Fin 3 → ℝ) 2 * (![1 - ε ^ 2, 1, ε] : Fin 3 → ℝ) 0 ≠ 0
      rw [hval]
      have hpos1 : 0 < 1 - ε := sub_pos.mpr hε1
      have hpos2 : 0 < 1 + ε := by linarith
      nlinarith
    · have hval : (![1 - ε ^ 2, 1, ε] : Fin 3 → ℝ) 2 * (![1 - ε ^ 2, 1, ε] : Fin 3 → ℝ) 1 =
          ε := by simp
      change (![1 - ε ^ 2, 1, ε] : Fin 3 → ℝ) 2 * (![1 - ε ^ 2, 1, ε] : Fin 3 → ℝ) 1 ≠ 0
      rw [hval]
      exact hε0.ne'
    · have hval : (![1 - ε ^ 2, 1, ε] : Fin 3 → ℝ) 2 * (![1 - ε ^ 2, 1, ε] : Fin 3 → ℝ) 2 =
          ε * ε := by simp
      change (![1 - ε ^ 2, 1, ε] : Fin 3 → ℝ) 2 * (![1 - ε ^ 2, 1, ε] : Fin 3 → ℝ) 2 ≠ 0
      rw [hval]
      exact mul_ne_zero hε0.ne' hε0.ne'

end Example2

/-! ### 4. Example 3: Violation of Assumption j) in Theorem 4.2 -/

section Example3

/-- Unperturbed primal matrix $X^0$ for Example 3 (`p = 4`). -/
noncomputable def ex3X0 : Matrix.SymmFrobenius (Fin 4) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of ![
      ![1, 1, 1, 1],
      ![1, 0, 0, 0],
      ![1, 0, 0, 0],
      ![1, 0, 0, 0]])
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)

/-- Perturbed primal family $X(\varepsilon)$ for Example 3 (`p = 4`). -/
noncomputable def ex3X (ε : ℝ) : Matrix.SymmFrobenius (Fin 4) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of ![
      ![1, 1, 1, 1],
      ![1, 0, -ε, ε],
      ![1, -ε, 0, ε],
      ![1, ε, ε, -2 * ε]])
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)

/-- Dual matrix $U^0 = (e_1 + e_2 + e_3)(e_1 + e_2 + e_3)^\top \in \mathcal{CP}(4)$ for Example 3.
-/
noncomputable def ex3U0 : Matrix.SymmFrobenius (Fin 4) :=
  rankOneSymm ![0, 1, 1, 1]

/-- Normalized vertices $\tau(j) = e_{j+1}$ ($j \in \{0,1,2\}$) of $T_a(X^0)$ for Example 3. -/
def ex3Tau (j : Fin 3) : Fin 4 → ℝ := Pi.single j.succ 1

/-- Trivial singleton cover $J(0) = \{0, 1, 2\}$ for Example 3. -/
def ex3Part : Fin 1 → Finset (Fin 3) := fun _ ↦ Finset.univ

/-- Constant reduced dual family $W(0, \varepsilon) = W^0(0)$ for Example 3. -/
noncomputable def ex3W (_ : ℝ) :
    Matrix.SymmFrobenius ↥(activeSupport ex3Tau ex3Part 0) :=
  principalSubmatrix (activeSupport ex3Tau ex3Part 0) ex3U0

private lemma toMatrix_ex3X0_apply (i j : Fin 4) :
    ex3X0.toMatrix i j = (![![1, 1, 1, 1], ![1, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]] :
      Fin 4 → Fin 4 → ℝ) i j := rfl

private lemma toMatrix_ex3X_apply (ε : ℝ) (i j : Fin 4) :
    (ex3X ε).toMatrix i j =
      (![![1, 1, 1, 1], ![1, 0, -ε, ε], ![1, -ε, 0, ε], ![1, ε, ε, -2 * ε]] :
        Fin 4 → Fin 4 → ℝ) i j := rfl

/-- **Example 3 (violation of Assumption j) in Theorem 4.2)** (`\label{S-5}`, lines 1065–1102):
for `ex3X0` and `ex3U0`, Assumptions jj) (`IsFaceSpanIndependent`) and jjj)
(`IsExactZeroAnnihilator`) hold while Assumption j) (`IsDualStrictlyComplementary`) fails;
`X(0, ε) W(0, ε) + W(0, ε) X(0, ε) = 0` for all `ε : ℝ`, yet `ex3X ε ∉ copositiveCone (Fin 4)`
for all `ε > 0`. -/
theorem counterexample_thm42_without_assumption_j :
    (ex3X0, ex3U0) ∈ copositiveComplementaritySet (Fin 4) ∧
    (normZeroSet ex3X0).Nonempty ∧
    IsZeroVertexIndexing ex3X0 Finset.univ ex3Tau ∧
    IsMaximalZeroCover ex3X0 Finset.univ ex3Tau Finset.univ ex3Part ∧
    IsFaceSpanIndependent ex3Tau Finset.univ ex3Part ∧
    IsExactZeroAnnihilator ex3X0 ex3Tau Finset.univ ex3Part ∧
    ¬ IsDualStrictlyComplementary ex3X0 ex3U0 ∧
    Tendsto ex3X (𝓝 0) (𝓝 ex3X0) ∧
    Tendsto ex3W (𝓝 0) (𝓝 (principalSubmatrix (activeSupport ex3Tau ex3Part 0) ex3U0)) ∧
    (∀ ε : ℝ,
      let P₀ := activeSupport ex3Tau ex3Part 0
      (principalSubmatrix P₀ (ex3X ε)).toMatrix * (ex3W ε).toMatrix +
        (ex3W ε).toMatrix * (principalSubmatrix P₀ (ex3X ε)).toMatrix = 0) ∧
    (∀ ε : ℝ, 0 < ε → ex3X ε ∉ copositiveCone (Fin 4)) := by
  have hquad0 : ∀ t : Fin 4 → ℝ,
      t ⬝ᵥ (ex3X0.toMatrix *ᵥ t) = t 0 * (t 0 + 2 * (t 1 + t 2 + t 3)) := by
    intro t
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, toMatrix_ex3X0_apply]
    norm_num
    ring
  have hX0_cop : ex3X0 ∈ copositiveCone (Fin 4) := by
    intro t ht
    rw [hquad0]
    have h0 := ht 0; have h1 := ht 1; have h2 := ht 2; have h3 := ht 3
    nlinarith
  obtain ⟨hne, hJ, hmax, hindep, -⟩ :
      (normZeroSet ex3X0).Nonempty ∧
      IsZeroVertexIndexing ex3X0 Finset.univ ex3Tau ∧
      IsMaximalZeroCover ex3X0 Finset.univ ex3Tau Finset.univ ex3Part ∧
      IsFaceSpanIndependent ex3Tau Finset.univ ex3Part ∧
      activeSupport ex3Tau ex3Part 0 = Finset.univ.image Fin.succ :=
    succ_single_cover_props ex3X0 hX0_cop
      (fun t ht0 ↦ by
        rw [hquad0]
        refine ⟨fun hq0 ↦ ?_, fun ht00 ↦ by rw [ht00, zero_mul]⟩
        have h0 := ht0 0; have h1 := ht0 1; have h2 := ht0 2; have h3 := ht0 3
        nlinarith)
      (fun i j ↦ by
        rw [zeroCompatible_iff]
        intro k hk
        fin_cases i <;> fin_cases k <;>
          simp [Matrix.mulVec, dotProduct, toMatrix_ex3X0_apply, Pi.single_apply] at hk ⊢)
  have hcomp0 : (ex3X0, ex3U0) ∈ copositiveComplementaritySet (Fin 4) := by
    rw [mem_copositiveComplementaritySet_iff]
    refine ⟨hX0_cop, rankOneSymm_mem_cpCone fun k ↦ by fin_cases k <;> norm_num, ?_⟩
    rw [ex3U0, inner_rankOneSymm_right]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, toMatrix_ex3X0_apply]
  have hact_eq : activeSupport ex3Tau ex3Part 0 = {1, 2, 3} := by
    ext k
    rw [mem_activeSupport_iff]
    fin_cases k
    · simp [ex3Part, ex3Tau]
    · simp only [ex3Part, Finset.mem_univ, true_and, mem_vecSupp_iff, ne_eq, ex3Tau,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨0, by simp⟩⟩
    · simp only [ex3Part, Finset.mem_univ, true_and, mem_vecSupp_iff, ne_eq, ex3Tau,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ ⟨1, by simp⟩⟩
    · simp only [ex3Part, Finset.mem_univ, true_and, mem_vecSupp_iff, ne_eq, ex3Tau,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ ↦ ⟨2, by simp⟩⟩
  have hjjj : IsExactZeroAnnihilator ex3X0 ex3Tau Finset.univ ex3Part := by
    intro s _ j _
    rw [Subsingleton.elim s 0, hact_eq]
    ext k
    rw [mem_zeroAnnihilator_iff]
    fin_cases j <;> fin_cases k <;>
      simp [Matrix.mulVec, dotProduct, toMatrix_ex3X0_apply, ex3Tau, Pi.single_apply]
  have hnot_j : ¬ IsDualStrictlyComplementary ex3X0 ex3U0 := by
    intro hdual
    rw [isDualStrictlyComplementary_iff_exists_pos_upperPairs hX0_cop hne hJ hmax] at hdual
    obtain ⟨U_part, _, hsum, hpos⟩ := hdual
    obtain ⟨c, r, w, hc_pos, _, hU0⟩ := hpos 0 (Finset.mem_univ 0)
    have hU_eq : ex3U0 =
        ∑ p ∈ upperPairs (ex3Part 0), c p • rankOneSymm (ex3Tau p.1 + ex3Tau p.2) +
          ∑ i : Fin r, rankOneSymm (w i) := by
      rw [Fin.sum_univ_one] at hsum
      exact hsum.trans hU0
    have hup : upperPairs (ex3Part 0) =
        {(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)} := by decide
    let v : Fin 4 → ℝ := ![0, 1, -1, 0]
    have hquad (u : Fin 4 → ℝ) : v ⬝ᵥ ((rankOneSymm u).toMatrix *ᵥ v) = (u 1 - u 2) ^ 2 := by
      simp [v, dotProduct, Matrix.mulVec, Fin.sum_univ_four, toMatrix_rankOneSymm_apply]
      ring
    have hv := congrArg (fun M : Matrix.SymmFrobenius (Fin 4) ↦ v ⬝ᵥ (M.toMatrix *ᵥ v)) hU_eq
    rw [hup] at hv
    simp only [ex3U0, map_add, map_sum, map_smul, Matrix.add_mulVec, Matrix.sum_mulVec,
      Matrix.smul_mulVec, dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul, hquad,
      Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq, Fin.reduceEq, and_false, or_self, not_false_eq_true,
      ex3Tau, Pi.add_apply, Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] at hv
    norm_num at hv
    have hc00 := hc_pos (0, 0) (by rw [hup]; decide)
    have hc02 := hc_pos (0, 2) (by rw [hup]; decide)
    have hc11 := hc_pos (1, 1) (by rw [hup]; decide)
    have hc12 := hc_pos (1, 2) (by rw [hup]; decide)
    have hw_nn : 0 ≤ ∑ i : Fin r, (w i 1 - w i 2) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    linarith
  have htendX : Tendsto (fun ε ↦ ex3X ε) (𝓝 0) (𝓝 ex3X0) := by
    have h0 : ex3X 0 = ex3X0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [toMatrix_ex3X_apply, toMatrix_ex3X0_apply]
    rw [← h0]
    exact (continuous_iff_continuous_toMatrix_apply.mpr fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp only [toMatrix_ex3X_apply] <;> fun_prop).tendsto 0
  refine ⟨hcomp0, hne, hJ, hmax, hindep, hjjj, hnot_j,
    htendX, tendsto_const_nhds, fun ε ↦ ?_, fun ε hε hcop ↦ ?_⟩
  · dsimp only
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, ex3W,
      toMatrix_principalSubmatrix_apply]
    rw [Finset.sum_coe_sort (activeSupport ex3Tau ex3Part 0)
      (fun k : Fin 4 ↦ (ex3X ε).toMatrix i.1 k * ex3U0.toMatrix k j.1),
      Finset.sum_coe_sort (activeSupport ex3Tau ex3Part 0)
      (fun k : Fin 4 ↦ ex3U0.toMatrix i.1 k * (ex3X ε).toMatrix k j.1)]
    have hsum1 : ∑ k ∈ activeSupport ex3Tau ex3Part 0,
        (ex3X ε).toMatrix i.1 k * ex3U0.toMatrix k j.1 =
        ∑ k : Fin 4, (ex3X ε).toMatrix i.1 k * ex3U0.toMatrix k j.1 :=
      Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
        have hk0 : k = 0 := by
          rw [hact_eq] at hk; simp at hk
          fin_cases k <;> simp at hk ⊢
        subst hk0; simp [ex3U0]
    have hsum2 : ∑ k ∈ activeSupport ex3Tau ex3Part 0,
        ex3U0.toMatrix i.1 k * (ex3X ε).toMatrix k j.1 =
        ∑ k : Fin 4, ex3U0.toMatrix i.1 k * (ex3X ε).toMatrix k j.1 :=
      Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
        have hk0 : k = 0 := by
          rw [hact_eq] at hk; simp at hk
          fin_cases k <;> simp at hk ⊢
        subst hk0; simp [ex3U0]
    rw [hsum1, hsum2, Fin.sum_univ_four, Fin.sum_univ_four]
    obtain ⟨hi1, hi2⟩ := i
    obtain ⟨hj1, hj2⟩ := j
    rw [hact_eq] at hi2 hj2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi2 hj2
    rcases hi2 with rfl | rfl | rfl <;> rcases hj2 with rfl | rfl | rfl <;>
      simp [toMatrix_ex3X_apply, ex3U0] <;> ring
  · have hneg := hcop ![0, 0, 0, 1] (fun k ↦ by fin_cases k <;> norm_num)
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, toMatrix_ex3X_apply] at hneg
    norm_num at hneg
    linarith

end Example3

/-! ### 5. Example 4: Violation of Assumption jjj) in Theorem 4.2 -/

section Example4

/-- Unperturbed primal matrix $X^0 = \mathrm{diag}(1, 0, 0)$ for Example 4 (`p = 3`). -/
noncomputable def ex4X0 : Matrix.SymmFrobenius (Fin 3) :=
  Matrix.SymmFrobenius.symmSingle 0 0

/-- Perturbed primal family $X(\varepsilon)$ for Example 4 (`p = 3`). -/
noncomputable def ex4X (ε : ℝ) : Matrix.SymmFrobenius (Fin 3) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of ![
      ![1, -ε, 0],
      ![-ε, 0, 0],
      ![0, 0, 0]])
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)

/-- Dual matrix $U^0 = e_1 e_1^\top + e_2 e_2^\top + (e_1 + e_2)(e_1 + e_2)^\top \in
\mathcal{CP}(3)$ for Example 4. -/
noncomputable def ex4U0 : Matrix.SymmFrobenius (Fin 3) :=
  rankOneSymm ![0, 1, 0] + rankOneSymm ![0, 0, 1] + rankOneSymm ![0, 1, 1]

/-- Normalized vertices $\tau(0) = e_1, \tau(1) = e_2$ of $T_a(X^0)$ for Example 4. -/
def ex4Tau : Fin 2 → Fin 3 → ℝ := fun j ↦ Pi.single j.succ 1

/-- Trivial singleton cover $J(0) = \{0, 1\}$ for Example 4. -/
def ex4Part : Fin 1 → Finset (Fin 2) := fun _ ↦ Finset.univ

/-- Constant reduced dual family $W(0, \varepsilon) = W^0(0)$ for Example 4. -/
noncomputable def ex4W (_ : ℝ) :
    Matrix.SymmFrobenius ↥(activeSupport ex4Tau ex4Part 0) :=
  principalSubmatrix (activeSupport ex4Tau ex4Part 0) ex4U0

private lemma toMatrix_ex4X_apply (ε : ℝ) (i j : Fin 3) :
    (ex4X ε).toMatrix i j = (![![1, -ε, 0], ![-ε, 0, 0], ![0, 0, 0]] :
      Fin 3 → Fin 3 → ℝ) i j := rfl

/-- **Example 4 (violation of Assumption jjj) in Theorem 4.2)** (`\label{S-5}`, lines 1106–1143):
for `ex4X0` and `ex4U0`, Assumptions j) (`IsDualStrictlyComplementary`) and jj)
(`IsFaceSpanIndependent`) hold while Assumption jjj) (`IsExactZeroAnnihilator`) fails;
`X(0, ε) W(0, ε) + W(0, ε) X(0, ε) = 0` for all `ε : ℝ`, yet `ex4X ε ∉ copositiveCone (Fin 3)`
for all `ε > 0`. -/
theorem counterexample_thm42_without_assumption_jjj :
    (ex4X0, ex4U0) ∈ copositiveComplementaritySet (Fin 3) ∧
    (normZeroSet ex4X0).Nonempty ∧
    IsZeroVertexIndexing ex4X0 Finset.univ ex4Tau ∧
    IsMaximalZeroCover ex4X0 Finset.univ ex4Tau Finset.univ ex4Part ∧
    IsDualStrictlyComplementary ex4X0 ex4U0 ∧
    IsFaceSpanIndependent ex4Tau Finset.univ ex4Part ∧
    ¬ IsExactZeroAnnihilator ex4X0 ex4Tau Finset.univ ex4Part ∧
    Tendsto ex4X (𝓝 0) (𝓝 ex4X0) ∧
    Tendsto ex4W (𝓝 0) (𝓝 (principalSubmatrix (activeSupport ex4Tau ex4Part 0) ex4U0)) ∧
    (∀ ε : ℝ,
      let P₀ := activeSupport ex4Tau ex4Part 0
      (principalSubmatrix P₀ (ex4X ε)).toMatrix * (ex4W ε).toMatrix +
        (ex4W ε).toMatrix * (principalSubmatrix P₀ (ex4X ε)).toMatrix = 0) ∧
    (∀ ε : ℝ, 0 < ε → ex4X ε ∉ copositiveCone (Fin 3)) := by
  have hquad0 : ∀ t : Fin 3 → ℝ, t ⬝ᵥ (ex4X0.toMatrix *ᵥ t) = t 0 ^ 2 := by
    intro t
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, ex4X0,
      Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    norm_num
    ring
  have hX0_cop : ex4X0 ∈ copositiveCone (Fin 3) := by
    intro t _; rw [hquad0]; exact sq_nonneg (t 0)
  obtain ⟨hne, hJ, hmax, hindep, -⟩ :
      (normZeroSet ex4X0).Nonempty ∧
      IsZeroVertexIndexing ex4X0 Finset.univ ex4Tau ∧
      IsMaximalZeroCover ex4X0 Finset.univ ex4Tau Finset.univ ex4Part ∧
      IsFaceSpanIndependent ex4Tau Finset.univ ex4Part ∧
      activeSupport ex4Tau ex4Part 0 = Finset.univ.image Fin.succ :=
    succ_single_cover_props ex4X0 hX0_cop
      (fun t _ ↦ by rw [hquad0]; exact sq_eq_zero_iff)
      (fun i _ ↦ by
        rw [zeroCompatible_iff]
        intro k hk
        fin_cases i <;> fin_cases k <;>
          simp [Matrix.mulVec, dotProduct, ex4X0,
            Matrix.SymmFrobenius.toMatrix_symmSingle_apply, Pi.single_apply] at hk ⊢)
  have hcomp0 : (ex4X0, ex4U0) ∈ copositiveComplementaritySet (Fin 3) := by
    rw [mem_copositiveComplementaritySet_iff]
    refine ⟨hX0_cop, (cpCone (Fin 3)).add_mem ((cpCone (Fin 3)).add_mem
        (rankOneSymm_mem_cpCone fun k ↦ by fin_cases k <;> norm_num)
        (rankOneSymm_mem_cpCone fun k ↦ by fin_cases k <;> norm_num))
      (rankOneSymm_mem_cpCone fun k ↦ by fin_cases k <;> norm_num), ?_⟩
    simp [ex4U0, inner_add_right, inner_rankOneSymm_right, dotProduct, Matrix.mulVec,
      Fin.sum_univ_three, ex4X0, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hdual : IsDualStrictlyComplementary ex4X0 ex4U0 := by
    rw [isDualStrictlyComplementary_iff_exists_pos_upperPairs hX0_cop hne hJ hmax]
    have hup : upperPairs (ex4Part 0) = {(0, 0), (0, 1), (1, 1)} := by decide
    let c : Fin 2 × Fin 2 → ℝ := fun p ↦ if p = (0, 1) then 1 else 1 / 4
    have hU0_eq : ex4U0 =
        ∑ p ∈ upperPairs (ex4Part 0),
          (if p = (0, 1) then (1 : ℝ) else 1 / 4) • rankOneSymm (ex4Tau p.1 + ex4Tau p.2) := by
      rw [hup]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.reduceEq, and_false,
        or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, ↓reduceIte,
        and_true]
      ext i j
      simp only [ex4U0, map_add, map_smul, Matrix.add_apply, Matrix.smul_apply,
        toMatrix_rankOneSymm_apply, ex4Tau, Pi.add_apply, Pi.single_apply, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> dsimp only <;> norm_num
    refine ⟨fun _ ↦ ex4U0, fun s _ ↦ ?_, ?_, fun s _ ↦ ?_⟩
    · rw [Subsingleton.elim s 0, hU0_eq]
      refine Submodule.sum_mem _ fun p hp ↦ (faceCpCone _ _ 0).smul_mem ?_ ?_
      · split_ifs <;> norm_num
      · obtain ⟨hp1, hp2, -⟩ := mem_upperPairs_iff.mp hp
        exact rankOneSymm_add_mem_faceCpCone hp1 hp2
    · simp
    · rw [Subsingleton.elim s 0]
      refine ⟨c, 0, fun i ↦ Fin.elim0 i, fun p _ ↦ ?_, fun i ↦ Fin.elim0 i, ?_⟩
      · dsimp only [c]; split_ifs <;> norm_num
      · simp [c, hU0_eq]
  have hact_eq : activeSupport ex4Tau ex4Part 0 = {1, 2} := by
    ext k
    rw [mem_activeSupport_iff]
    fin_cases k <;> simp [ex4Part, ex4Tau]
  have hnot_jjj : ¬ IsExactZeroAnnihilator ex4X0 ex4Tau Finset.univ ex4Part := by
    intro hexact
    have h0 := hexact 0 (Finset.mem_univ 0) 0 (by simp [ex4Part])
    have h0_mem : (0 : Fin 3) ∈ zeroAnnihilator ex4X0 (ex4Tau 0) := by
      rw [mem_zeroAnnihilator_iff]
      simp [Matrix.mulVec, dotProduct, ex4X0, ex4Tau,
        Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    rw [h0, hact_eq] at h0_mem
    simp at h0_mem
  have htendX : Tendsto (fun ε ↦ ex4X ε) (𝓝 0) (𝓝 ex4X0) := by
    have h0 : ex4X 0 = ex4X0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [toMatrix_ex4X_apply, ex4X0, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    rw [← h0]
    exact (continuous_iff_continuous_toMatrix_apply.mpr fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp only [toMatrix_ex4X_apply] <;> fun_prop).tendsto 0
  refine ⟨hcomp0, hne, hJ, hmax, hdual, hindep, hnot_jjj,
    htendX, tendsto_const_nhds, fun ε ↦ ?_, fun ε hε hcop ↦ ?_⟩
  · dsimp only
    have hA0 : principalSubmatrix (activeSupport ex4Tau ex4Part 0) (ex4X ε) = 0 := by
      ext i j
      obtain ⟨hi1, hi2⟩ := i
      obtain ⟨hj1, hj2⟩ := j
      rw [hact_eq, Finset.mem_insert, Finset.mem_singleton] at hi2 hj2
      rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl <;>
        (simp only [toMatrix_principalSubmatrix_apply, toMatrix_ex4X_apply, map_zero,
          Matrix.zero_apply]; norm_num)
    rw [hA0]
    simp
  · have hneg := hcop ![ε, 1, 0] fun k ↦ by
      fin_cases k
      · exact hε.le
      · exact zero_le_one
      · exact le_rfl
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, toMatrix_ex4X_apply] at hneg
    norm_num at hneg
    nlinarith [sq_pos_of_pos hε]

end Example4

/-! ### 6. Example 5: Violation of condition ii) in Theorem 4.2 -/

section Example5

/-- Unperturbed primal matrix $X^0$ for Example 5 (`p = 3`). -/
noncomputable def ex5X0 : Matrix.SymmFrobenius (Fin 3) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of ![
      ![1, 1, 1],
      ![1, 0, 0],
      ![1, 0, 0]])
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)

/-- Dual matrix $U^0 = \mathrm{diag}(0, 1, 1) \in \mathcal{CP}(3)$ for Example 5. -/
noncomputable def ex5U0 : Matrix.SymmFrobenius (Fin 3) :=
  rankOneSymm ![0, 1, 0] + rankOneSymm ![0, 0, 1]

/-- Normalized vertices $\tau(0) = e_1, \tau(1) = e_2$ of $T_a(X^0)$ for Example 5. -/
def ex5Tau : Fin 2 → Fin 3 → ℝ := fun j ↦ Pi.single j.succ 1

/-- Trivial singleton cover $J(0) = \{0, 1\}$ for Example 5. -/
def ex5Part : Fin 1 → Finset (Fin 2) := fun _ ↦ Finset.univ

/-- Perturbed reduced dual family $W(0, \varepsilon) = \begin{pmatrix} 1 & -\varepsilon \\
-\varepsilon & 1 \end{pmatrix}$ for Example 5. -/
noncomputable def ex5W (ε : ℝ) :
    Matrix.SymmFrobenius ↥(activeSupport ex5Tau ex5Part 0) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of fun i j ↦ if i = j then 1 else -ε)
    (by ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply, eq_comm])

private lemma toMatrix_ex5X0_apply (i j : Fin 3) :
    ex5X0.toMatrix i j =
      (![![1, 1, 1], ![1, 0, 0], ![1, 0, 0]] : Fin 3 → Fin 3 → ℝ) i j := rfl

private lemma toMatrix_ex5W_apply (ε : ℝ)
    (i j : ↥(activeSupport ex5Tau ex5Part 0)) :
    (ex5W ε).toMatrix i j = if i = j then 1 else -ε := rfl

/-- **Example 5 (violation of condition ii) in Theorem 4.2)** (`\label{S-5}`, lines 1147–1182):
for `ex5X0` and `ex5U0`, Assumptions jj) and jjj) as well as conditions i) and iii) of
Proposition 3.3 hold while condition ii) (existence of an entrywise strictly positive CP
factorization $W^0(0) = M M^\top$) fails; with $X(\varepsilon) = X^0$,
$X(0, \varepsilon) W(0, \varepsilon) + W(0, \varepsilon) X(0, \varepsilon) = 0$ and
$W(0, \varepsilon) \to W^0(0)$, yet for all $\varepsilon > 0$,
$W(0, \varepsilon) \notin \mathcal{CP}$ and
$\mathcal{B}(W(0, \varepsilon), 0) \notin \mathcal{CP}(3)$. -/
theorem counterexample_thm42_without_condition_ii :
    (ex5X0, ex5U0) ∈ copositiveComplementaritySet (Fin 3) ∧
    (normZeroSet ex5X0).Nonempty ∧
    IsZeroVertexIndexing ex5X0 Finset.univ ex5Tau ∧
    IsMaximalZeroCover ex5X0 Finset.univ ex5Tau Finset.univ ex5Part ∧
    IsFaceSpanIndependent ex5Tau Finset.univ ex5Part ∧
    IsExactZeroAnnihilator ex5X0 ex5Tau Finset.univ ex5Part ∧
    principalSubmatrix (activeSupport ex5Tau ex5Part 0) ex5U0 ∈
      cpCone ↥(activeSupport ex5Tau ex5Part 0) ∧
    (principalSubmatrix (activeSupport ex5Tau ex5Part 0) ex5X0 +
      principalSubmatrix (activeSupport ex5Tau ex5Part 0) ex5U0) ∈
      interior (ProperCone.psdCone ↥(activeSupport ex5Tau ex5Part 0) : Set _) ∧
    (¬ ∃ (r : ℕ) (M : Matrix ↥(activeSupport ex5Tau ex5Part 0) (Fin r) ℝ),
      (∀ i α, 0 < M i α) ∧
      (principalSubmatrix (activeSupport ex5Tau ex5Part 0) ex5U0).toMatrix = M * Mᵀ) ∧
    Tendsto ex5W (𝓝 0) (𝓝 (principalSubmatrix (activeSupport ex5Tau ex5Part 0) ex5U0)) ∧
    (∀ ε : ℝ,
      let P₀ := activeSupport ex5Tau ex5Part 0
      (principalSubmatrix P₀ ex5X0).toMatrix * (ex5W ε).toMatrix +
        (ex5W ε).toMatrix * (principalSubmatrix P₀ ex5X0).toMatrix = 0) ∧
    (∀ ε : ℝ, 0 < ε →
      ex5W ε ∉ cpCone ↥(activeSupport ex5Tau ex5Part 0) ∧
      zeroExtendSubmatrix (activeSupport ex5Tau ex5Part 0) (ex5W ε) ∉ cpCone (Fin 3)) := by
  have hquad0 : ∀ t : Fin 3 → ℝ, t ⬝ᵥ (ex5X0.toMatrix *ᵥ t) = t 0 * (t 0 + 2 * (t 1 + t 2)) := by
    intro t
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, toMatrix_ex5X0_apply]
    norm_num
    ring
  have hX0_cop : ex5X0 ∈ copositiveCone (Fin 3) := by
    intro t ht
    rw [hquad0]
    have h0 := ht 0; have h1 := ht 1; have h2 := ht 2
    nlinarith
  obtain ⟨hne, hJ, hmax, hindep, -⟩ :
      (normZeroSet ex5X0).Nonempty ∧
      IsZeroVertexIndexing ex5X0 Finset.univ ex5Tau ∧
      IsMaximalZeroCover ex5X0 Finset.univ ex5Tau Finset.univ ex5Part ∧
      IsFaceSpanIndependent ex5Tau Finset.univ ex5Part ∧
      activeSupport ex5Tau ex5Part 0 = Finset.univ.image Fin.succ :=
    succ_single_cover_props ex5X0 hX0_cop
      (fun t ht0 ↦ by
        rw [hquad0]
        refine ⟨fun hq0 ↦ ?_, fun ht00 ↦ by rw [ht00, zero_mul]⟩
        have h0 := ht0 0; have h1 := ht0 1; have h2 := ht0 2
        nlinarith)
      (fun i _ ↦ by
        rw [zeroCompatible_iff]
        intro k hk
        fin_cases i <;> fin_cases k <;>
          simp [Matrix.mulVec, dotProduct, toMatrix_ex5X0_apply, Pi.single_apply] at hk ⊢)
  have hcomp0 : (ex5X0, ex5U0) ∈ copositiveComplementaritySet (Fin 3) := by
    rw [mem_copositiveComplementaritySet_iff]
    refine ⟨hX0_cop, (cpCone (Fin 3)).add_mem
        (rankOneSymm_mem_cpCone fun k ↦ by fin_cases k <;> norm_num)
        (rankOneSymm_mem_cpCone fun k ↦ by fin_cases k <;> norm_num), ?_⟩
    simp [ex5U0, inner_add_right, inner_rankOneSymm_right, dotProduct, Matrix.mulVec,
      Fin.sum_univ_three, toMatrix_ex5X0_apply]
  have hact_eq : activeSupport ex5Tau ex5Part 0 = {1, 2} := by
    ext k
    rw [mem_activeSupport_iff]
    fin_cases k <;> simp [ex5Part, ex5Tau]
  have hjjj : IsExactZeroAnnihilator ex5X0 ex5Tau Finset.univ ex5Part := by
    intro s _ j _
    rw [Subsingleton.elim s 0, hact_eq]
    ext k
    rw [mem_zeroAnnihilator_iff]
    fin_cases j <;> fin_cases k <;>
      simp [Matrix.mulVec, dotProduct, toMatrix_ex5X0_apply, ex5Tau, Pi.single_apply]
  have hcond_i : principalSubmatrix (activeSupport ex5Tau ex5Part 0) ex5U0 ∈
      cpCone ↥(activeSupport ex5Tau ex5Part 0) :=
    principalSubmatrix_mem_cpCone _ (mem_copositiveComplementaritySet_iff.mp hcomp0).2.1
  have hcond_iii : (principalSubmatrix (activeSupport ex5Tau ex5Part 0) ex5X0 +
      principalSubmatrix (activeSupport ex5Tau ex5Part 0) ex5U0) ∈
      interior (ProperCone.psdCone ↥(activeSupport ex5Tau ex5Part 0) : Set _) := by
    rw [ProperCone.mem_interior_psdCone_iff]
    have heq_one : (principalSubmatrix (activeSupport ex5Tau ex5Part 0) ex5X0 +
        principalSubmatrix (activeSupport ex5Tau ex5Part 0) ex5U0).toMatrix = 1 := by
      ext i j
      obtain ⟨hi1, hi2⟩ := i
      obtain ⟨hj1, hj2⟩ := j
      rw [hact_eq, Finset.mem_insert, Finset.mem_singleton] at hi2 hj2
      rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl <;>
        simp [toMatrix_ex5X0_apply, ex5U0]
    rw [heq_one]
    exact Matrix.PosDef.one
  have h1_act : (1 : Fin 3) ∈ activeSupport ex5Tau ex5Part 0 := by rw [hact_eq]; decide
  have h2_act : (2 : Fin 3) ∈ activeSupport ex5Tau ex5Part 0 := by rw [hact_eq]; decide
  have hnot_ii : ¬ ∃ (r : ℕ) (M : Matrix ↥(activeSupport ex5Tau ex5Part 0) (Fin r) ℝ),
      (∀ i α, 0 < M i α) ∧
      (principalSubmatrix (activeSupport ex5Tau ex5Part 0) ex5U0).toMatrix = M * Mᵀ := by
    rintro ⟨r, M, hM_pos, hMM⟩
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · have h00 := congrFun (congrFun hMM ⟨1, h1_act⟩) ⟨1, h1_act⟩
      simp [ex5U0, Matrix.mul_apply] at h00
    · have h01 := congrFun (congrFun hMM ⟨1, h1_act⟩) ⟨2, h2_act⟩
      simp only [toMatrix_principalSubmatrix_apply, ex5U0, map_add, Matrix.add_apply,
        toMatrix_rankOneSymm_apply, Matrix.mul_apply, Matrix.transpose_apply] at h01
      norm_num at h01
      have hpos_sum : 0 < ∑ α : Fin r, M ⟨1, h1_act⟩ α * M ⟨2, h2_act⟩ α :=
        Finset.sum_pos (fun α _ ↦ mul_pos (hM_pos _ α) (hM_pos _ α))
          ⟨⟨0, hr_pos⟩, Finset.mem_univ _⟩
      linarith
  have htendW : Tendsto (fun ε ↦ ex5W ε) (𝓝 0)
      (𝓝 (principalSubmatrix (activeSupport ex5Tau ex5Part 0) ex5U0)) := by
    have h0 : ex5W 0 = principalSubmatrix (activeSupport ex5Tau ex5Part 0) ex5U0 := by
      ext i j
      obtain ⟨hi1, hi2⟩ := i
      obtain ⟨hj1, hj2⟩ := j
      rw [hact_eq, Finset.mem_insert, Finset.mem_singleton] at hi2 hj2
      rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl <;>
        simp [toMatrix_ex5W_apply, ex5U0]
    rw [← h0]
    exact (continuous_iff_continuous_toMatrix_apply.mpr fun i j ↦ by
      simp only [toMatrix_ex5W_apply]
      split_ifs <;> fun_prop).tendsto 0
  refine ⟨hcomp0, hne, hJ, hmax, hindep, hjjj,
    hcond_i, hcond_iii, hnot_ii, htendW, fun ε ↦ ?_, fun ε hε ↦ ?_⟩
  · dsimp only
    have hA0 : principalSubmatrix (activeSupport ex5Tau ex5Part 0) ex5X0 = 0 := by
      ext i j
      obtain ⟨hi1, hi2⟩ := i
      obtain ⟨hj1, hj2⟩ := j
      rw [hact_eq, Finset.mem_insert, Finset.mem_singleton] at hi2 hj2
      rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl <;> simp [toMatrix_ex5X0_apply]
    rw [hA0]
    simp
  · refine ⟨fun hW_cp ↦ ?_, fun hB_cp ↦ ?_⟩
    · have hnn := toMatrix_apply_nonneg_of_mem_cpCone hW_cp ⟨1, h1_act⟩ ⟨2, h2_act⟩
      simp [toMatrix_ex5W_apply] at hnn
      linarith
    · have hnn := toMatrix_apply_nonneg_of_mem_cpCone hB_cp 1 2
      rw [toMatrix_zeroExtendSubmatrix_apply_mem _ _ h1_act h2_act] at hnn
      simp [toMatrix_ex5W_apply] at hnn
      linarith

end Example5

end Papers.arxiv_2404_17375
