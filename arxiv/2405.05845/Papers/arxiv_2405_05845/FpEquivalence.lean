module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinayak Ramkumar, Netanel Raviv, Itzhak
   Tamo, "Non-Binary Covering Codes for Low-Access Computations", arXiv:2405.05845 (v1),
   https://arxiv.org/abs/2405.05845v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05845.CoveringSchemes

/-!
# Arithmetic-Progression Coefficient Equivalence

This module formalizes Section III-B Proposition 1 and the
three-element arithmetic-progression equivalence remark in Section IV
of Vinayak Ramkumar, Netanel Raviv, and Itzhak Tamo, *"Non-Binary Covering Codes for Low-Access
Computations"*, `arXiv:2405.05845v1`:

1. `IsArithmeticProgressionOfCard`, cardinality `A.ncard = p`, characterization for $p \ge 2$, and
   specialization to $\mathcal{A}_p$ (`isArithmeticProgressionOfCard_coeffSetFp`) and any
   $3$-element arithmetic progression $\{a, b, c\}$ with $a \ne b$ and $b - a = c - b$
   (`isArithmeticProgressionOfCard_three`).
2. `adjoinOnesMatrix` and one-additional-node retrieval (`Protocol.toArithmeticProgression`,
   `Protocol.ofArithmeticProgression`), plus zero-extra-storage retrieval when the all-ones column
   $\mathbf{1}$ is already present (`Protocol.toArithmeticProgression_of_exists_col_ones`,
   `exists_protocol_toArithmeticProgression_at_most_one`).
3. Asymptotic equivalence of feasible pairs between $\mathcal{A}_p$ and any $p$-element arithmetic
   progression (`isFeasiblePair_iff_coeffSetFp`), specialized to any $3$-element arithmetic
   progression $\{a, b, c\}$ vs. $\{0, 1, -1\}$ (`isFeasiblePair_three_ap_iff_ternary`).

## Main declarations
* `Papers.arxiv_2405_05845.IsArithmeticProgressionOfCard`
* `Papers.arxiv_2405_05845.isArithmeticProgressionOfCard_coeffSetFp`
* `Papers.arxiv_2405_05845.isArithmeticProgressionOfCard_three`
* `Papers.arxiv_2405_05845.adjoinOnesMatrix`
* `Papers.arxiv_2405_05845.Protocol.toArithmeticProgression`
* `Papers.arxiv_2405_05845.Protocol.toArithmeticProgression_of_exists_col_ones`
* `Papers.arxiv_2405_05845.Protocol.ofArithmeticProgression`
* `Papers.arxiv_2405_05845.exists_protocol_toArithmeticProgression_at_most_one`
* `Papers.arxiv_2405_05845.isFeasiblePair_iff_coeffSetFp_of_odd`
* `Papers.arxiv_2405_05845.isFeasiblePair_iff_coeffSetFp`
* `Papers.arxiv_2405_05845.isFeasiblePair_three_ap_iff_coeffSetFp_three`
* `Papers.arxiv_2405_05845.isFeasiblePair_three_ap_iff_ternary`

## Source correspondence
* `arXiv.tex` (`arXiv:2405.05845v1`):
  * Proposition 1 (`\label{proposition:equivalence}`, lines 571–601):
    `IsArithmeticProgressionOfCard`, `adjoinOnesMatrix`, `Protocol.toArithmeticProgression`,
    `Protocol.toArithmeticProgression_of_exists_col_ones`,
    `exists_protocol_toArithmeticProgression_at_most_one`, `Protocol.ofArithmeticProgression`,
    `isFeasiblePair_iff_coeffSetFp_of_odd`, `isFeasiblePair_iff_coeffSetFp`.
  * Section IV three-element AP equivalence (line 741): `isArithmeticProgressionOfCard_three`,
    `isFeasiblePair_three_ap_iff_coeffSetFp_three`, `isFeasiblePair_three_ap_iff_ternary`.

## Formalization Notes
None.
-/

public section

open Filter Finset Function Matrix Set Topology

namespace Papers.arxiv_2405_05845

section ArithmeticProgressionEquivalence

/-- A subset $A \subseteq \mathbb{R}$ is an arithmetic progression of cardinality $p$ if there
exist an initial term $a \in \mathbb{R}$ and a positive common difference $d > 0$ such that
$A = \{a + i d \mid i \in \{0, \dots, p - 1\}\}$. -/
def IsArithmeticProgressionOfCard (A : Set ℝ) (p : ℕ) : Prop :=
  ∃ a d : ℝ, 0 < d ∧ A = Set.range (fun i : Fin p ↦ a + (i.1 : ℝ) * d)

/-- Definitional expansion of `IsArithmeticProgressionOfCard`. -/
theorem isArithmeticProgressionOfCard_def (A : Set ℝ) (p : ℕ) :
    IsArithmeticProgressionOfCard A p =
      (∃ a d : ℝ, 0 < d ∧ A = Set.range (fun i : Fin p ↦ a + (i.1 : ℝ) * d)) := by rfl

@[simp, grind =]
theorem isArithmeticProgressionOfCard_iff {A : Set ℝ} {p : ℕ} :
    IsArithmeticProgressionOfCard A p ↔
      ∃ a d : ℝ, 0 < d ∧ A = Set.range (fun i : Fin p ↦ a + (i.1 : ℝ) * d) := by rfl

/-- Every arithmetic progression of cardinality $p$ is a finite set. -/
theorem IsArithmeticProgressionOfCard.finite {A : Set ℝ} {p : ℕ}
    (hA : IsArithmeticProgressionOfCard A p) : A.Finite := by
  rcases hA with ⟨a, d, -, rfl⟩
  exact Set.finite_range _

private lemma injective_ap_term {p : ℕ} (a : ℝ) {d : ℝ} (hd : d ≠ 0) :
    Function.Injective (fun i : Fin p ↦ a + (i.1 : ℝ) * d) := by
  intro i j hij
  ext
  exact Nat.cast_injective (mul_right_cancel₀ hd (add_left_cancel hij))

/-- Every arithmetic progression of cardinality $p$ has exact cardinality `A.ncard = p`. -/
theorem IsArithmeticProgressionOfCard.ncard_eq {A : Set ℝ} {p : ℕ}
    (hA : IsArithmeticProgressionOfCard A p) : A.ncard = p := by
  rcases hA with ⟨a, d, hd, rfl⟩
  rw [Set.ncard_range_of_injective (injective_ap_term a (ne_of_gt hd)), Nat.card_fin]

/-- For $p \ge 2$, a set $A \subseteq \mathbb{R}$ satisfies `IsArithmeticProgressionOfCard A p` if
and only if `A.ncard = p` and $A = \{a + i d \mid i \in \mathrm{Fin}\ p\}$ for some
$a, d \in \mathbb{R}$. -/
theorem isArithmeticProgressionOfCard_iff_ncard_and_exists_range {A : Set ℝ} {p : ℕ}
    (hp : 2 ≤ p) :
    IsArithmeticProgressionOfCard A p ↔
      A.ncard = p ∧ ∃ a d : ℝ, A = Set.range (fun i : Fin p ↦ a + (i.1 : ℝ) * d) := by
  constructor
  · intro hA
    rcases hA with ⟨a, d, hd, hA_eq⟩
    exact ⟨IsArithmeticProgressionOfCard.ncard_eq ⟨a, d, hd, hA_eq⟩, a, d, hA_eq⟩
  · rintro ⟨hcard, a, d, rfl⟩
    have hd_ne : d ≠ 0 := by
      intro hd0
      subst hd0
      have hsub : Set.range (fun i : Fin p ↦ a + (i.1 : ℝ) * 0) ⊆ {a} := by
        rintro _ ⟨i, rfl⟩; simp
      have hle := Set.ncard_le_ncard hsub (Set.finite_singleton a)
      rw [hcard, Set.ncard_singleton] at hle
      omega
    rcases lt_or_gt_of_ne hd_ne with hd_neg | hd_pos
    · refine ⟨a + ((p - 1 : ℕ) : ℝ) * d, -d, neg_pos.mpr hd_neg, ?_⟩
      ext x
      simp only [Set.mem_range]
      have hrev : ∀ i : Fin p, ((Fin.rev i).1 : ℝ) = ((p - 1 : ℕ) : ℝ) - (i.1 : ℝ) := by
        intro i
        rw [Fin.val_rev]
        have hsub : p - (i.1 + 1) = p - 1 - i.1 := by omega
        have hi : i.1 ≤ p - 1 := by omega
        rw [hsub, Nat.cast_sub hi]
      constructor <;> rintro ⟨i, rfl⟩ <;> refine ⟨Fin.rev i, ?_⟩ <;> rw [hrev i] <;> ring
    · exact ⟨a, d, hd_pos, rfl⟩

/-- For any odd natural number $p$, the balanced coefficient set $\mathcal{A}_p$ is an arithmetic
progression of cardinality $p$. -/
theorem isArithmeticProgressionOfCard_coeffSetFp {p : ℕ} (hp : Odd p) :
    IsArithmeticProgressionOfCard (coeffSetFp p) p := by
  refine ⟨-(((p - 1 : ℕ) : ℝ) / 2), 1, zero_lt_one, ?_⟩
  rcases hp with ⟨m, rfl⟩
  have hm_real : (((2 * m + 1 - 1 : ℕ) : ℝ) / 2) = (m : ℝ) := by
    have hsub : (2 * m + 1 - 1 : ℕ) = 2 * m := Nat.add_sub_cancel _ _
    rw [hsub]; push_cast; ring
  have hm_int : (((2 * m + 1 - 1 : ℕ) : ℤ) / 2) = (m : ℤ) := by omega
  ext x
  simp only [mem_coeffSetFp, Set.mem_range, hm_real, hm_int, mul_one]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [abs_le] at hk
    have h_nonneg : 0 ≤ k + (m : ℤ) := by omega
    let idx : ℕ := (k + (m : ℤ)).toNat
    have hidx_eq : (idx : ℤ) = k + (m : ℤ) := Int.toNat_of_nonneg h_nonneg
    refine ⟨⟨idx, by omega⟩, ?_⟩
    have hreal : (idx : ℝ) = (k : ℝ) + (m : ℝ) := by exact_mod_cast hidx_eq
    linarith
  · rintro ⟨i, rfl⟩
    refine ⟨(i.1 : ℤ) - (m : ℤ), ?_, ?_⟩
    · rw [abs_le]; have hi := i.isLt; omega
    · push_cast; ring

/-- For any prime $p > 2$, the balanced coefficient set $\mathcal{A}_p$ is an arithmetic
progression of cardinality $p$. -/
theorem isArithmeticProgressionOfCard_coeffSetFp_of_prime {p : ℕ} (hp : Nat.Prime p)
    (hp2 : 2 < p) : IsArithmeticProgressionOfCard (coeffSetFp p) p :=
  isArithmeticProgressionOfCard_coeffSetFp (hp.odd_of_ne_two (by omega))

/-- For any three real numbers $a, b, c$ with $a \ne b$ and $b - a = c - b$, the three-element
set $\{a, b, c\}$ is an arithmetic progression of cardinality $3$. -/
theorem isArithmeticProgressionOfCard_three {a b c : ℝ} (hab : a ≠ b) (hbc : b - a = c - b) :
    IsArithmeticProgressionOfCard ({a, b, c} : Set ℝ) 3 := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine ⟨a, b - a, sub_pos.mpr hlt, ?_⟩
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨0, by decide⟩, by norm_num⟩
      · exact ⟨⟨1, by decide⟩, by push_cast; ring⟩
      · exact ⟨⟨2, by decide⟩, by push_cast; linarith⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · left; norm_num
      · right; left; push_cast; ring
      · right; right; push_cast; linarith
  · refine ⟨c, a - b, sub_pos.mpr hgt, ?_⟩
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨2, by decide⟩, by push_cast; linarith⟩
      · exact ⟨⟨1, by decide⟩, by push_cast; linarith⟩
      · exact ⟨⟨0, by decide⟩, by norm_num⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · right; right; norm_num
      · right; left; push_cast; linarith
      · left; push_cast; linarith

/-- Any three real numbers $a, b, c$ with $a \ne b$ and $b - a = c - b$ form a $3$-element set. -/
theorem ncard_three_ap_eq_three {a b c : ℝ} (hab : a ≠ b) (hbc : b - a = c - b) :
    ({a, b, c} : Set ℝ).ncard = 3 :=
  (isArithmeticProgressionOfCard_three hab hbc).ncard_eq

/-- The matrix obtained from $M \in \mathbb{R}^{k \times n}$ by adjoining a final column of all
ones $\mathbf{1} \in \mathbb{R}^k$, so that the additional node stores
$\mathbf{1} x^{\mathsf{T}} = \sum_{i=0}^{k-1} x_i$. -/
def adjoinOnesMatrix {k n : ℕ} (M : Matrix (Fin k) (Fin n) ℝ) :
    Matrix (Fin k) (Fin (n + 1)) ℝ :=
  fun i ↦ Fin.snoc (M i) 1

/-- Definitional expansion of `adjoinOnesMatrix`. -/
theorem adjoinOnesMatrix_def {k n : ℕ} (M : Matrix (Fin k) (Fin n) ℝ) :
    adjoinOnesMatrix M = fun i ↦ Fin.snoc (M i) 1 := by rfl

@[simp, grind =]
theorem adjoinOnesMatrix_castSucc {k n : ℕ} (M : Matrix (Fin k) (Fin n) ℝ)
    (i : Fin k) (j : Fin n) :
    adjoinOnesMatrix M i j.castSucc = M i j := by
  simp [adjoinOnesMatrix]

@[simp, grind =]
theorem adjoinOnesMatrix_last {k n : ℕ} (M : Matrix (Fin k) (Fin n) ℝ) (i : Fin k) :
    adjoinOnesMatrix M i (Fin.last n) = 1 := by
  simp [adjoinOnesMatrix]

/-- On the first $n$ columns, multiplication by `adjoinOnesMatrix M` coincides with multiplication
by $M$. -/
@[simp, grind =]
theorem vecMul_adjoinOnesMatrix_castSucc {k n : ℕ} (M : Matrix (Fin k) (Fin n) ℝ)
    (x : Fin k → ℝ) (j : Fin n) :
    (x ᵥ* adjoinOnesMatrix M) j.castSucc = (x ᵥ* M) j := by
  simp [vecMul, dotProduct]

/-- On the final adjoined column `Fin.last n`, multiplication by `adjoinOnesMatrix M` computes the
coordinate sum $\mathbf{1} x^{\mathsf{T}} = \sum_{i=0}^{k-1} x_i$. -/
@[simp, grind =]
theorem vecMul_adjoinOnesMatrix_last {k n : ℕ} (M : Matrix (Fin k) (Fin n) ℝ)
    (x : Fin k → ℝ) :
    (x ᵥ* adjoinOnesMatrix M) (Fin.last n) = ∑ i : Fin k, x i := by
  simp [vecMul, dotProduct]

/-- Appending the all-ones column preserves systematicity of an encoding matrix. -/
theorem IsSystematicMatrix.adjoinOnes {k n : ℕ} {M : Matrix (Fin k) (Fin n) ℝ}
    (hM : IsSystematicMatrix M) : IsSystematicMatrix (adjoinOnesMatrix M) := by
  rw [isSystematicMatrix_iff] at hM ⊢
  intro i
  obtain ⟨j, hj⟩ := hM i
  exact ⟨j.castSucc, fun x ↦ by rw [vecMul_adjoinOnesMatrix_castSucc, hj x]⟩

/-- Helper lemma (reused by `CoefficientComplexity`): the affine offset term belongs to
$\mathcal{A}_p$. -/
theorem coeff_sub_half_mem_coeffSetFp {p : ℕ} (hp : Odd p) (i : Fin p) :
    -(((p - 1 : ℕ) : ℝ) / 2) + (i.1 : ℝ) ∈ coeffSetFp p := by
  rcases hp with ⟨m, rfl⟩
  have hm_real : (((2 * m + 1 - 1 : ℕ) : ℝ) / 2) = (m : ℝ) := by
    have hsub : (2 * m + 1 - 1 : ℕ) = 2 * m := Nat.add_sub_cancel _ _
    rw [hsub]; push_cast; ring
  have hm_int : (((2 * m + 1 - 1 : ℕ) : ℤ) / 2) = (m : ℤ) := by omega
  rw [mem_coeffSetFp, hm_real, hm_int]
  refine ⟨(i.1 : ℤ) - (m : ℤ), ?_, ?_⟩
  · rw [abs_le]; have hi := i.isLt; omega
  · push_cast; ring

private lemma recover_add_ones_node {k n ℓ : ℕ} (M : Matrix (Fin k) (Fin n) ℝ)
    (j₁ : Fin n) (hj₁ : (fun i ↦ M i j₁) = 1) (w : Fin k → ℝ)
    (α β : ℝ) {w' : Fin k → ℝ} (hw_eq : ∀ j : Fin k, w j = α * w' j + β)
    (hrec : CanRecoverWithinAccess M ℓ w') :
    CanRecoverWithinAccess M (ℓ + 1) w := by
  classical
  obtain ⟨S₀, hS₀_card, c₀, hc₀⟩ := canRecoverWithinAccess_iff.mp hrec
  let S : Finset (Fin n) := insert j₁ S₀
  have hS_card : S.card ≤ ℓ + 1 :=
    (Finset.card_insert_le j₁ S₀).trans (Nat.add_le_add_right hS₀_card 1)
  let c : Fin n → ℝ := fun r ↦
    (if r ∈ S₀ then α * c₀ r else 0) + (if r = j₁ then β else 0)
  rw [canRecoverWithinAccess_iff]
  refine ⟨S, hS_card, c, fun x ↦ ?_⟩
  have hsplit : (∑ r ∈ S, c r * (x ᵥ* M) r) =
      (∑ r ∈ S, (if r ∈ S₀ then α * c₀ r else 0) * (x ᵥ* M) r) +
        ∑ r ∈ S, (if r = j₁ then β else 0) * (x ᵥ* M) r := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ by dsimp [c]; ring
  have h1 : (∑ r ∈ S, (if r ∈ S₀ then α * c₀ r else 0) * (x ᵥ* M) r) =
      α * ∑ r ∈ S₀, c₀ r * (x ᵥ* M) r := by
    have hsub : S₀ ⊆ S := Finset.subset_insert j₁ S₀
    rw [← Finset.sum_subset hsub]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ by simp [hr, mul_assoc]
    · intro r _ hr
      simp [hr]
  have h2 : (∑ r ∈ S, (if r = j₁ then β else 0) * (x ᵥ* M) r) = β * ∑ j : Fin k, x j := by
    have hj₁_mem : j₁ ∈ S := Finset.mem_insert_self j₁ S₀
    rw [Finset.sum_eq_single j₁ (fun r _ hr ↦ by simp [hr]) (fun h ↦ absurd hj₁_mem h)]
    simp only [↓reduceIte, vecMul, dotProduct]
    have hM1 : ∀ j : Fin k, M j j₁ = 1 := fun j ↦ congrFun hj₁ j
    simp [hM1, Finset.mul_sum]
  rw [hsplit, h1, h2, ← hc₀ x]
  simp only [dotProduct, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hw_eq j]
  ring

/-- **One-additional-node retrieval from $\mathcal{A}_p$ to any arithmetic progression**: for odd
$p$ and any arithmetic progression $A \subseteq \mathbb{R}$ of cardinality $p$, data encoded using
an $\mathcal{A}_p$-protocol $P$ of parameters $(k, n, \ell)$ together with one additional node
storing $\mathbf{1} x^{\mathsf{T}}$ yields an $A$-protocol of parameters $(k, n + 1, \ell + 1)$. -/
noncomputable def Protocol.toArithmeticProgression {p k n ℓ : ℕ} {A : Set ℝ} (hp : Odd p)
    (hA : IsArithmeticProgressionOfCard A p) (P : Protocol (coeffSetFp p) k n ℓ) :
    Protocol A k (n + 1) (ℓ + 1) where
  encodingMatrix := adjoinOnesMatrix P.encodingMatrix
  isSystematic := P.isSystematic.adjoinOnes
  recover := by
    classical
    intro w hw
    obtain ⟨a, d, -, hA_eq⟩ := hA
    have hidx : ∀ j : Fin k, ∃ i : Fin p, a + (i.1 : ℝ) * d = w j := fun j ↦
      (hA_eq ▸ hw j : w j ∈ Set.range (fun i : Fin p ↦ a + (i.1 : ℝ) * d))
    choose idx hidx_eq using hidx
    let w' : Fin k → ℝ := fun j ↦ -(((p - 1 : ℕ) : ℝ) / 2) + ((idx j).1 : ℝ)
    have hw' : ∀ j : Fin k, w' j ∈ coeffSetFp p :=
      fun j ↦ coeff_sub_half_mem_coeffSetFp hp (idx j)
    have hrec' : CanRecoverWithinAccess (adjoinOnesMatrix P.encodingMatrix) ℓ w' := by
      obtain ⟨S₀, hS₀, c₀, hc₀⟩ := canRecoverWithinAccess_iff.mp (P.recover w' hw')
      refine canRecoverWithinAccess_iff.mpr
        ⟨S₀.map Fin.castSuccEmb, by simpa using hS₀,
          fun r ↦ if h : r.1 < n then c₀ ⟨r.1, h⟩ else 0, fun x ↦ ?_⟩
      rw [Finset.sum_map]
      simp only [Fin.castSuccEmb_apply, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta,
        vecMul_adjoinOnesMatrix_castSucc]
      exact hc₀ x
    exact recover_add_ones_node (adjoinOnesMatrix P.encodingMatrix) (Fin.last n)
      (funext fun i ↦ adjoinOnesMatrix_last P.encodingMatrix i) w
      d ((((p - 1 : ℕ) : ℝ) / 2) * d + a)
      (fun j ↦ by dsimp [w']; rw [← hidx_eq j]; ring) hrec'

@[simp, grind =]
theorem Protocol.toArithmeticProgression_encodingMatrix {p k n ℓ : ℕ} {A : Set ℝ}
    (hp : Odd p) (hA : IsArithmeticProgressionOfCard A p)
    (P : Protocol (coeffSetFp p) k n ℓ) :
    (P.toArithmeticProgression hp hA).encodingMatrix = adjoinOnesMatrix P.encodingMatrix := by rfl

/-- When the all-ones column $\mathbf{1}$ is already present in $P.\mathrm{encodingMatrix}$, data
stored using $P$ already yields an $A$-protocol of parameters $(k, n, \ell + 1)$ with **zero**
additional storage nodes. -/
noncomputable def Protocol.toArithmeticProgression_of_exists_col_ones {p k n ℓ : ℕ}
    {A : Set ℝ} (hp : Odd p) (hA : IsArithmeticProgressionOfCard A p)
    (P : Protocol (coeffSetFp p) k n ℓ)
    (h1 : ∃ j₀ : Fin n, (fun i ↦ P.encodingMatrix i j₀) = 1) :
    Protocol A k n (ℓ + 1) where
  encodingMatrix := P.encodingMatrix
  isSystematic := P.isSystematic
  recover := by
    classical
    intro w hw
    obtain ⟨a, d, -, hA_eq⟩ := hA
    obtain ⟨j₀, hj₀⟩ := h1
    have hidx : ∀ j : Fin k, ∃ i : Fin p, a + (i.1 : ℝ) * d = w j := fun j ↦
      (hA_eq ▸ hw j : w j ∈ Set.range (fun i : Fin p ↦ a + (i.1 : ℝ) * d))
    choose idx hidx_eq using hidx
    let w' : Fin k → ℝ := fun j ↦ -(((p - 1 : ℕ) : ℝ) / 2) + ((idx j).1 : ℝ)
    have hw' : ∀ j : Fin k, w' j ∈ coeffSetFp p :=
      fun j ↦ coeff_sub_half_mem_coeffSetFp hp (idx j)
    exact recover_add_ones_node P.encodingMatrix j₀ hj₀ w
      d ((((p - 1 : ℕ) : ℝ) / 2) * d + a)
      (fun j ↦ by dsimp [w']; rw [← hidx_eq j]; ring) (P.recover w' hw')

@[simp, grind =]
theorem Protocol.toArithmeticProgression_of_exists_col_ones_encodingMatrix {p k n ℓ : ℕ}
    {A : Set ℝ} (hp : Odd p) (hA : IsArithmeticProgressionOfCard A p)
    (P : Protocol (coeffSetFp p) k n ℓ)
    (h1 : ∃ j₀ : Fin n, (fun i ↦ P.encodingMatrix i j₀) = 1) :
    (P.toArithmeticProgression_of_exists_col_ones hp hA h1).encodingMatrix =
      P.encodingMatrix := by rfl

/-- **Proposition 1 ("at most one additional node" formulation)**: given an
$\mathcal{A}_p$-protocol $P$ of parameters $(k, n, \ell)$ and an arithmetic progression $A$ of
cardinality $p$, adjoining $\mathbf{1}\mathbf{x}^\intercal$ if not already present produces an
$A$-protocol with $n' \in \{n, n + 1\}$ storage nodes agreeing with $P$ on the first $n$ nodes and
access budget $\ell + 1$. -/
theorem exists_protocol_toArithmeticProgression_at_most_one {p k n ℓ : ℕ} {A : Set ℝ}
    (hp : Odd p) (hA : IsArithmeticProgressionOfCard A p)
    (P : Protocol (coeffSetFp p) k n ℓ) :
    ∃ (n' : ℕ) (hn : n ≤ n') (Q : Protocol A k n' (ℓ + 1)),
      n' ≤ n + 1 ∧
      ∀ (i : Fin k) (j : Fin n), Q.encodingMatrix i (Fin.castLE hn j) = P.encodingMatrix i j := by
  by_cases h1 : ∃ j₀ : Fin n, (fun i ↦ P.encodingMatrix i j₀) = 1
  · exact ⟨n, le_rfl, P.toArithmeticProgression_of_exists_col_ones hp hA h1, Nat.le_succ n,
      fun _ _ ↦ rfl⟩
  · refine ⟨n + 1, Nat.le_succ n, P.toArithmeticProgression hp hA, le_rfl, fun i j ↦ ?_⟩
    exact adjoinOnesMatrix_castSucc P.encodingMatrix i j

/-- **One-additional-node retrieval from any arithmetic progression to $\mathcal{A}_p$**: for odd
$p$ and any arithmetic progression $A \subseteq \mathbb{R}$ of cardinality $p$, data encoded using
an $A$-protocol $P$ of parameters $(k, n, \ell)$ together with one additional node storing
$\mathbf{1} x^{\mathsf{T}}$ yields an $\mathcal{A}_p$-protocol of parameters
$(k, n + 1, \ell + 1)$. -/
noncomputable def Protocol.ofArithmeticProgression {p k n ℓ : ℕ} {A : Set ℝ} (hp : Odd p)
    (hA : IsArithmeticProgressionOfCard A p) (P : Protocol A k n ℓ) :
    Protocol (coeffSetFp p) k (n + 1) (ℓ + 1) where
  encodingMatrix := adjoinOnesMatrix P.encodingMatrix
  isSystematic := P.isSystematic.adjoinOnes
  recover := by
    classical
    intro w hw
    obtain ⟨a, d, hd, hA_eq⟩ := hA
    have hd_ne : d ≠ 0 := ne_of_gt hd
    let w' : Fin k → ℝ := fun j ↦ a + ((((p - 1 : ℕ) : ℝ) / 2) + w j) * d
    have hw' : ∀ j : Fin k, w' j ∈ A := by
      intro j
      rw [hA_eq, Set.mem_range]
      rcases hp with ⟨m, rfl⟩
      have hm_int : (((2 * m + 1 - 1 : ℕ) : ℤ) / 2) = (m : ℤ) := by omega
      rcases mem_coeffSetFp.mp (hw j) with ⟨k_int, hk_int, hwj_eq⟩
      rw [hm_int, abs_le] at hk_int
      have h_nonneg : 0 ≤ (m : ℤ) + k_int := by omega
      let idx : ℕ := ((m : ℤ) + k_int).toNat
      have hidx_eq : (idx : ℤ) = (m : ℤ) + k_int := Int.toNat_of_nonneg h_nonneg
      refine ⟨⟨idx, by omega⟩, ?_⟩
      dsimp [w']
      have hreal : (idx : ℝ) = (m : ℝ) + (k_int : ℝ) := by exact_mod_cast hidx_eq
      rw [hreal, hwj_eq]
      push_cast; ring
    have hrec' : CanRecoverWithinAccess (adjoinOnesMatrix P.encodingMatrix) ℓ w' := by
      obtain ⟨S₀, hS₀, c₀, hc₀⟩ := canRecoverWithinAccess_iff.mp (P.recover w' hw')
      refine canRecoverWithinAccess_iff.mpr
        ⟨S₀.map Fin.castSuccEmb, by simpa using hS₀,
          fun r ↦ if h : r.1 < n then c₀ ⟨r.1, h⟩ else 0, fun x ↦ ?_⟩
      rw [Finset.sum_map]
      simp only [Fin.castSuccEmb_apply, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta,
        vecMul_adjoinOnesMatrix_castSucc]
      exact hc₀ x
    exact recover_add_ones_node (adjoinOnesMatrix P.encodingMatrix) (Fin.last n)
      (funext fun i ↦ adjoinOnesMatrix_last P.encodingMatrix i) w
      (1 / d) (-((((p - 1 : ℕ) : ℝ) / 2) + a / d))
      (fun j ↦ by dsimp [w']; field_simp [hd_ne]; ring) hrec'

@[simp, grind =]
theorem Protocol.ofArithmeticProgression_encodingMatrix {p k n ℓ : ℕ} {A : Set ℝ}
    (hp : Odd p) (hA : IsArithmeticProgressionOfCard A p)
    (P : Protocol A k n ℓ) :
    (P.ofArithmeticProgression hp hA).encodingMatrix = adjoinOnesMatrix P.encodingMatrix := by rfl

private lemma tendsto_inv_natCast_comp_strictMono {k : ℕ → ℕ} (hk : StrictMono k) :
    Tendsto (fun i ↦ (1 : ℝ) / (k i : ℝ)) atTop (nhds 0) := by
  have hreal_top : Tendsto (fun i ↦ (k i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk.tendsto_atTop
  exact (tendsto_inv_atTop_zero.comp hreal_top).congr fun i ↦ (one_div (k i : ℝ)).symm

/-- Helper lemma (reused by `CoefficientComplexity`): adding 1 to numerator preserves the ratio
limit along a strictly increasing sequence `k`. -/
theorem tendsto_succ_div_of_tendsto_div {k u : ℕ → ℕ} {L : ℝ}
    (hk : StrictMono k) (hu : Tendsto (fun i ↦ (u i : ℝ) / (k i : ℝ)) atTop (nhds L)) :
    Tendsto (fun i ↦ ((u i + 1 : ℕ) : ℝ) / (k i : ℝ)) atTop (nhds L) := by
  have h_eq : (fun i ↦ ((u i + 1 : ℕ) : ℝ) / (k i : ℝ)) =
      fun i ↦ (u i : ℝ) / (k i : ℝ) + (1 : ℝ) / (k i : ℝ) := by
    ext i; push_cast; ring
  rw [h_eq, ← add_zero L]
  exact hu.add (tendsto_inv_natCast_comp_strictMono hk)

/-- For any odd natural number $p$ and any arithmetic progression $A \subseteq \mathbb{R}$ of
cardinality $p$, a pair $(\alpha, \beta)$ is $A$-feasible if and only if it is
$\mathcal{A}_p$-feasible. -/
theorem isFeasiblePair_iff_coeffSetFp_of_odd {p : ℕ} (hp : Odd p) {A : Set ℝ}
    (hA : IsArithmeticProgressionOfCard A p) (α β : ℝ) :
    IsFeasiblePair A α β ↔ IsFeasiblePair (coeffSetFp p) α β := by
  simp only [isFeasiblePair_iff]
  constructor
  · rintro ⟨k, n, ℓ, hk, hP, hn_lim, hℓ_lim⟩
    refine ⟨k, fun i ↦ n i + 1, fun i ↦ ℓ i + 1, hk,
      fun i ↦ ⟨(Classical.choice (hP i)).ofArithmeticProgression hp hA⟩,
      tendsto_succ_div_of_tendsto_div hk hn_lim,
      tendsto_succ_div_of_tendsto_div hk hℓ_lim⟩
  · rintro ⟨k, n, ℓ, hk, hP, hn_lim, hℓ_lim⟩
    refine ⟨k, fun i ↦ n i + 1, fun i ↦ ℓ i + 1, hk,
      fun i ↦ ⟨(Classical.choice (hP i)).toArithmeticProgression hp hA⟩,
      tendsto_succ_div_of_tendsto_div hk hn_lim,
      tendsto_succ_div_of_tendsto_div hk hℓ_lim⟩

/-- **Proposition 1**: for any prime $p > 2$ and any
arithmetic progression $A \subseteq \mathbb{R}$ of cardinality $p$, a pair $(\alpha, \beta)$ is
$A$-feasible if and only if it is $\mathcal{A}_p$-feasible. -/
theorem isFeasiblePair_iff_coeffSetFp {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) {A : Set ℝ}
    (hA : IsArithmeticProgressionOfCard A p) (α β : ℝ) :
    IsFeasiblePair A α β ↔ IsFeasiblePair (coeffSetFp p) α β :=
  isFeasiblePair_iff_coeffSetFp_of_odd (hp.odd_of_ne_two (by omega)) hA α β

/-- For any three-element set $\{a, b, c\} \subseteq \mathbb{R}$ with $a \ne b$ and
$b - a = c - b$, a pair $(\alpha, \beta)$ is $\{a, b, c\}$-feasible if and only if it is
$\mathcal{A}_3$-feasible. -/
theorem isFeasiblePair_three_ap_iff_coeffSetFp_three {a b c : ℝ} (hab : a ≠ b)
    (hbc : b - a = c - b) (α β : ℝ) :
    IsFeasiblePair ({a, b, c} : Set ℝ) α β ↔ IsFeasiblePair (coeffSetFp 3) α β :=
  isFeasiblePair_iff_coeffSetFp_of_odd (by decide : Odd 3)
    (isArithmeticProgressionOfCard_three hab hbc) α β

/-- For any three-element set $\{a, b, c\} \subseteq \mathbb{R}$ with $a \ne b$ and
$b - a = c - b$, a pair $(\alpha, \beta)$ is $\{a, b, c\}$-feasible if and only if it is
$\{0, 1, -1\}$-feasible. -/
theorem isFeasiblePair_three_ap_iff_ternary {a b c : ℝ} (hab : a ≠ b)
    (hbc : b - a = c - b) (α β : ℝ) :
    IsFeasiblePair ({a, b, c} : Set ℝ) α β ↔ IsFeasiblePair ({0, 1, -1} : Set ℝ) α β := by
  rw [← coeffSetFp_three]
  exact isFeasiblePair_three_ap_iff_coeffSetFp_three hab hbc α β

end ArithmeticProgressionEquivalence

end Papers.arxiv_2405_05845
