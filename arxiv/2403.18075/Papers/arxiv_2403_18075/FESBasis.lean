module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqiang Zhao, "Finite and Symmetric Euler
   Sums and Finite and Symmetric (Alternating) Multiple $T$-Values", arXiv:2403.18075 (v1),
   https://arxiv.org/abs/2403.18075, DOI: https://doi.org/10.3390/axioms13040210. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18075.FESBasisDataSmall
public import Papers.arxiv_2403_18075.FESBasisDataFive
public import Papers.arxiv_2403_18075.FESBasisDataSix
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Low-Weight Generating Sets for Finite Euler Sums (`thm:FESbasis`, $w < 7$)

This module formalizes Theorem 3.10 (`\label{thm:FESbasis}`, `main.tex` lines 742--753) of
Jianqiang Zhao, *Finite and Symmetric Euler Sums and Finite and Symmetric (Alternating) Multiple
$T$-Values* (`arXiv:2403.18075v1`, *Axioms* 2024, 13(4), 210):

- Explicit generating sets for $\mathsf{FES}_w$ for $1 \le w \le 6$ of cardinalities
  $1, 1, 2, 3, 5, 8 = F_{w-1}$.
- Corresponding $\mathbb{Q}$-dimension upper bounds `finrank_fesSubspace_one_le` through
  `finrank_fesSubspace_six_le`.
-/

@[expose] public section

namespace Papers.arxiv_2403_18075

open MultipleZeta

section LowWeightGeneratingSets

/-- Rational coordinate evaluation `vecEval gens v` lies in the $\mathbb{Q}$-span of `gens`. -/
lemma vecEval_mem_span (gens : List KanekoZagierRing) (v : List ℚ) :
    vecEval gens v ∈ Submodule.span ℚ ({x | x ∈ gens} : Set KanekoZagierRing) := by
  simp only [vecEval_def]
  induction v generalizing gens with
  | nil => simp
  | cons c cs ih =>
    cases gens with
    | nil => simp
    | cons g gs =>
      simp only [List.zipWith_cons_cons, List.sum_cons]
      refine Submodule.add_mem _
        (Submodule.smul_mem _ c (Submodule.subset_span List.mem_cons_self)) ?_
      exact Submodule.span_mono (fun z hz ↦ List.mem_cons_of_mem _ hz) (ih gs)

/-- Membership $\mathtt{q}_2 \in \mathsf{FES}_1$. -/
lemma q2_mem_fesSubspace_one : fermatQuotientTwo ∈ fesSubspace 1 := by
  have h2 := Submodule.smul_mem (fesSubspace 1) (-1 / 2 : ℚ)
    (Submodule.subset_span ⟨[.neg 1], rfl, rfl⟩)
  rw [finiteEulerSum_singleton_neg_one, smul_smul] at h2
  have hq : (-1 / 2 : ℚ) * (-2 : ℚ) = 1 := by norm_num
  rwa [hq, one_smul] at h2

/-- Membership $\beta_3 \in \mathsf{FES}_3$. -/
lemma beta3_mem_fesSubspace_three : bernoulliKanekoZagier 3 ∈ fesSubspace 3 := by
  have h2 := Submodule.smul_mem (fesSubspace 3) (-2 / 3 : ℚ)
    (Submodule.subset_span ⟨[.neg 3], rfl, rfl⟩)
  rw [finiteEulerSum_singleton_neg_of_two_le (s := 3) (by decide), PNat.val_ofNat, smul_smul] at h2
  have hq : (-2 / 3 : ℚ) * (2 * (2 / 2 ^ (3 : ℕ) - 1)) = 1 := by norm_num
  rwa [hq, one_smul] at h2

/-- Membership $\beta_5 \in \mathsf{FES}_5$. -/
lemma beta5_mem_fesSubspace_five : bernoulliKanekoZagier 5 ∈ fesSubspace 5 := by
  have h2 := Submodule.smul_mem (fesSubspace 5) (-8 / 15 : ℚ)
    (Submodule.subset_span ⟨[.neg 5], rfl, rfl⟩)
  rw [finiteEulerSum_singleton_neg_of_two_le (s := 5) (by decide), PNat.val_ofNat, smul_smul] at h2
  have hq : (-8 / 15 : ℚ) * (2 * (2 / 2 ^ (5 : ℕ) - 1)) = 1 := by norm_num
  rwa [hq, one_smul] at h2

private lemma mem_fesSubspace_of_weight {w : ℕ} (s : List SignedIndex)
    (hs : SignedIndex.weight s = w) : finiteEulerSum s ∈ fesSubspace w :=
  Submodule.subset_span ⟨s, hs, rfl⟩

private lemma q2_pow_two_mem : fermatQuotientTwo ^ 2 ∈ fesSubspace 2 := by
  rw [sq, show (2 : ℕ) = 1 + 1 from rfl]
  exact fesSubspace_mul_mem q2_mem_fesSubspace_one q2_mem_fesSubspace_one

private lemma q2_pow_three_mem : fermatQuotientTwo ^ 3 ∈ fesSubspace 3 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ]
  exact fesSubspace_mul_mem q2_pow_two_mem q2_mem_fesSubspace_one

private lemma q2_pow_four_mem : fermatQuotientTwo ^ 4 ∈ fesSubspace 4 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ]
  exact fesSubspace_mul_mem q2_pow_three_mem q2_mem_fesSubspace_one

private lemma q2_pow_five_mem : fermatQuotientTwo ^ 5 ∈ fesSubspace 5 := by
  rw [show (5 : ℕ) = 4 + 1 from rfl, pow_succ]
  exact fesSubspace_mul_mem q2_pow_four_mem q2_mem_fesSubspace_one

private lemma q2_pow_six_mem : fermatQuotientTwo ^ 6 ∈ fesSubspace 6 := by
  rw [show (6 : ℕ) = 5 + 1 from rfl, pow_succ]
  exact fesSubspace_mul_mem q2_pow_five_mem q2_mem_fesSubspace_one

private lemma fesGens_mem_four : ∀ g ∈ fesGens 4, g ∈ fesSubspace 4 := by
  intro g hg
  rw [fesGens_def] at hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact q2_pow_four_mem
  · rw [show (4 : ℕ) = 1 + 3 from rfl]
    exact fesSubspace_mul_mem q2_mem_fesSubspace_one beta3_mem_fesSubspace_three
  · exact mem_fesSubspace_of_weight [.pos 1, .neg 3] (by decide)

private lemma fesGens_mem_five : ∀ g ∈ fesGens 5, g ∈ fesSubspace 5 := by
  intro g hg
  rw [fesGens_def] at hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl
  · exact q2_pow_five_mem
  · rw [show (5 : ℕ) = 2 + 3 from rfl]
    exact fesSubspace_mul_mem q2_pow_two_mem beta3_mem_fesSubspace_three
  · exact beta5_mem_fesSubspace_five
  · exact mem_fesSubspace_of_weight [.neg 1, .pos 2, .pos 2] (by decide)
  · exact mem_fesSubspace_of_weight [.neg 1, .neg 2, .pos 2] (by decide)

private lemma fesGens_mem_six : ∀ g ∈ fesGens 6, g ∈ fesSubspace 6 := by
  intro g hg
  rw [fesGens_def] at hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact q2_pow_six_mem
  · rw [show (6 : ℕ) = 3 + 3 from rfl]
    exact fesSubspace_mul_mem q2_pow_three_mem beta3_mem_fesSubspace_three
  · rw [sq, show (6 : ℕ) = 3 + 3 from rfl]
    exact fesSubspace_mul_mem beta3_mem_fesSubspace_three beta3_mem_fesSubspace_three
  · rw [show (6 : ℕ) = 1 + 5 from rfl]
    exact fesSubspace_mul_mem q2_mem_fesSubspace_one beta5_mem_fesSubspace_five
  · exact mem_fesSubspace_of_weight [.neg 1, .pos 1, .pos 2, .pos 2] (by decide)
  · exact mem_fesSubspace_of_weight [.neg 1, .pos 2, .pos 2, .pos 1] (by decide)
  · exact mem_fesSubspace_of_weight [.neg 1, .pos 2, .pos 1, .pos 2] (by decide)
  · exact mem_fesSubspace_of_weight [.neg 1, .pos 1, .pos 1, .pos 1, .pos 2] (by decide)

/-- Every generator in `fesGens w` ($1 \le w \le 6$) belongs to `fesSubspace w`. -/
lemma fesGens_subset_fesSubspace {w : ℕ} (hw1 : 1 ≤ w) (hw6 : w ≤ 6) :
    ∀ g ∈ fesGens w, g ∈ fesSubspace w := by
  have hw : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 := by omega
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · intro g hg
    rw [fesGens_def] at hg
    simp only [List.mem_singleton] at hg; rw [hg]; exact q2_mem_fesSubspace_one
  · intro g hg
    rw [fesGens_def] at hg
    simp only [List.mem_singleton] at hg; rw [hg]; exact q2_pow_two_mem
  · intro g hg
    rw [fesGens_def] at hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact q2_pow_three_mem
    · exact beta3_mem_fesSubspace_three
  · exact fesGens_mem_four
  · exact fesGens_mem_five
  · exact fesGens_mem_six

/-- Any verified `FESWeightCert w` identifies `fesSubspace w` with `span ℚ (fesGens w)`. -/
lemma fesSubspace_eq_span_fesGens_of_cert {w D H N K : ℕ} {dAll : ℤ}
    (hw1 : 1 ≤ w) (hw6 : w ≤ 6) (C : FESWeightCert w D H N K dAll) :
    fesSubspace w = Submodule.span ℚ ({x | x ∈ fesGens w} : Set KanekoZagierRing) :=
  le_antisymm C.fesSubspace_le
    (Submodule.span_le.mpr fun g hg ↦ fesGens_subset_fesSubspace hw1 hw6 g hg)

/-- **Theorem 3.10** (`thm:FESbasis`, $w = 1$): $\mathsf{FES}_1 = \langle \mathtt{q}_2 \rangle$. -/
theorem fesSubspace_one_eq_span :
    fesSubspace 1 = Submodule.span ℚ ({fermatQuotientTwo} : Set KanekoZagierRing) := by
  rw [fesSubspace_eq_span_fesGens_of_cert (by decide) (by decide) fesCertOne]
  congr 1; ext x; simp [fesGens_def]

/-- **Theorem 3.10** (`thm:FESbasis`, $w = 2$):
$\mathsf{FES}_2 = \langle \mathtt{q}_2^2 \rangle$. -/
theorem fesSubspace_two_eq_span :
    fesSubspace 2 = Submodule.span ℚ ({fermatQuotientTwo ^ 2} : Set KanekoZagierRing) := by
  rw [fesSubspace_eq_span_fesGens_of_cert (by decide) (by decide) fesCertTwo]
  congr 1; ext x; simp [fesGens_def]

/-- **Theorem 3.10** (`thm:FESbasis`, $w = 3$):
$\mathsf{FES}_3 = \langle \mathtt{q}_2^3, \beta_3 \rangle$. -/
theorem fesSubspace_three_eq_span :
    fesSubspace 3 =
      Submodule.span ℚ
        ({fermatQuotientTwo ^ 3, bernoulliKanekoZagier 3} : Set KanekoZagierRing) := by
  rw [fesSubspace_eq_span_fesGens_of_cert (by decide) (by decide) fesCertThree]
  congr 1; ext x; simp [fesGens_def]

/-- **Theorem 3.10** (`thm:FESbasis`, $w = 4$):
$\mathsf{FES}_4 = \langle \mathtt{q}_2^4, \mathtt{q}_2\beta_3,
  \zeta_{\mathcal{A}}(1, \bar{3}) \rangle$. -/
theorem fesSubspace_four_eq_span :
    fesSubspace 4 =
      Submodule.span ℚ ({fermatQuotientTwo ^ 4, fermatQuotientTwo * bernoulliKanekoZagier 3,
        finiteEulerSum [.pos 1, .neg 3]} : Set KanekoZagierRing) := by
  rw [fesSubspace_eq_span_fesGens_of_cert (by decide) (by decide) fesCertFour]
  congr 1; ext x; simp [fesGens_def]

/-- **Theorem 3.10** (`thm:FESbasis`, $w = 5$):
$\mathsf{FES}_5 = \langle \mathtt{q}_2^5, \mathtt{q}_2^2\beta_3, \beta_5,
  \zeta_{\mathcal{A}}(\bar{1}, 2, 2), \zeta_{\mathcal{A}}(\bar{1}, \bar{2}, 2) \rangle$. -/
theorem fesSubspace_five_eq_span :
    fesSubspace 5 =
      Submodule.span ℚ ({fermatQuotientTwo ^ 5, fermatQuotientTwo ^ 2 * bernoulliKanekoZagier 3,
        bernoulliKanekoZagier 5, finiteEulerSum [.neg 1, .pos 2, .pos 2],
        finiteEulerSum [.neg 1, .neg 2, .pos 2]} : Set KanekoZagierRing) := by
  rw [fesSubspace_eq_span_fesGens_of_cert (by decide) (by decide) fesCertFive]
  congr 1; ext x; simp [fesGens_def]

/-- **Theorem 3.10** (`thm:FESbasis`, $w = 6$):
$\mathsf{FES}_6 = \langle \mathtt{q}_2^6, \mathtt{q}_2^3\beta_3, \beta_3^2, \mathtt{q}_2\beta_5,
  \zeta_{\mathcal{A}}(\bar{1}, 1, 2, 2), \zeta_{\mathcal{A}}(\bar{1}, 2, 2, 1),
  \zeta_{\mathcal{A}}(\bar{1}, 2, 1, 2), \zeta_{\mathcal{A}}(\bar{1}, \{1\}^3, 2) \rangle$. -/
theorem fesSubspace_six_eq_span :
    fesSubspace 6 =
      Submodule.span ℚ ({fermatQuotientTwo ^ 6, fermatQuotientTwo ^ 3 * bernoulliKanekoZagier 3,
        bernoulliKanekoZagier 3 ^ 2, fermatQuotientTwo * bernoulliKanekoZagier 5,
        finiteEulerSum [.neg 1, .pos 1, .pos 2, .pos 2],
        finiteEulerSum [.neg 1, .pos 2, .pos 2, .pos 1],
        finiteEulerSum [.neg 1, .pos 2, .pos 1, .pos 2],
        finiteEulerSum [.neg 1, .pos 1, .pos 1, .pos 1, .pos 2]} : Set KanekoZagierRing) := by
  rw [fesSubspace_eq_span_fesGens_of_cert (by decide) (by decide) fesCertSix]
  congr 1; ext x; simp [fesGens_def]

private lemma finrank_fesSubspace_le_of_cert {w D H N K n : ℕ} {dAll : ℤ}
    (hw1 : 1 ≤ w) (hw6 : w ≤ 6) (C : FESWeightCert w D H N K dAll)
    (hcard : (fesGens w).length ≤ n) :
    Module.finrank ℚ (fesSubspace w) ≤ n := by
  classical
  rw [fesSubspace_eq_span_fesGens_of_cert hw1 hw6 C]
  have hrange : ({x | x ∈ fesGens w} : Set KanekoZagierRing) = Set.range (fesGens w).get := by
    ext x; simp [List.mem_iff_get]
  rw [hrange]
  calc Module.finrank ℚ (Submodule.span ℚ (Set.range (fesGens w).get))
      ≤ (Set.range (fesGens w).get).toFinset.card := finrank_span_le_card _
    _ = Fintype.card (Set.range (fesGens w).get) := Set.toFinset_card _
    _ ≤ Fintype.card (Fin (fesGens w).length) := Fintype.card_range_le _
    _ = (fesGens w).length := Fintype.card_fin _
    _ ≤ n := hcard

/-- Dimension upper bound $\dim_{\mathbb{Q}} \mathsf{FES}_1 \le 1 = F_0$. -/
theorem finrank_fesSubspace_one_le : Module.finrank ℚ (fesSubspace 1) ≤ 1 :=
  finrank_fesSubspace_le_of_cert (by decide) (by decide) fesCertOne (by simp [fesGens_def])

/-- Dimension upper bound $\dim_{\mathbb{Q}} \mathsf{FES}_2 \le 1 = F_1$. -/
theorem finrank_fesSubspace_two_le : Module.finrank ℚ (fesSubspace 2) ≤ 1 :=
  finrank_fesSubspace_le_of_cert (by decide) (by decide) fesCertTwo (by simp [fesGens_def])

/-- Dimension upper bound $\dim_{\mathbb{Q}} \mathsf{FES}_3 \le 2 = F_2$. -/
theorem finrank_fesSubspace_three_le : Module.finrank ℚ (fesSubspace 3) ≤ 2 :=
  finrank_fesSubspace_le_of_cert (by decide) (by decide) fesCertThree (by simp [fesGens_def])

/-- Dimension upper bound $\dim_{\mathbb{Q}} \mathsf{FES}_4 \le 3 = F_3$. -/
theorem finrank_fesSubspace_four_le : Module.finrank ℚ (fesSubspace 4) ≤ 3 :=
  finrank_fesSubspace_le_of_cert (by decide) (by decide) fesCertFour (by simp [fesGens_def])

/-- Dimension upper bound $\dim_{\mathbb{Q}} \mathsf{FES}_5 \le 5 = F_4$. -/
theorem finrank_fesSubspace_five_le : Module.finrank ℚ (fesSubspace 5) ≤ 5 :=
  finrank_fesSubspace_le_of_cert (by decide) (by decide) fesCertFive (by simp [fesGens_def])

/-- Dimension upper bound $\dim_{\mathbb{Q}} \mathsf{FES}_6 \le 8 = F_5$. -/
theorem finrank_fesSubspace_six_le : Module.finrank ℚ (fesSubspace 6) ≤ 8 :=
  finrank_fesSubspace_le_of_cert (by decide) (by decide) fesCertSix (by simp [fesGens_def])

end LowWeightGeneratingSets

end Papers.arxiv_2403_18075
