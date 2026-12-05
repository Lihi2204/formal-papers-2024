module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Megha Pandey, Mrinal Kanti Roychowdhury,
   "Constrained quantization for the Cantor distribution with a family of constraints",
   arXiv:2401.01958, https://arxiv.org/abs/2401.01958. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Megha Pandey, Mrinal Kanti Roychowdhury,
"Constrained quantization for the Cantor distribution with a family of constraints",
arXiv:2401.01958, https://arxiv.org/abs/2401.01958. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2401_01958/README.md.
-/

public import Papers.arxiv_2401_01958.SelfSimilarity
public import Papers.arxiv_2401_01958.VoronoiBridge

/-!
# Single-Point Optimum and Dyadic Refinement Codebooks

Exact evaluation of the single-point constrained optimal set $\{(-1/4, 3/4)\}$ with $V_1(P) = 5/4$
and combinatorial and distortion formulas for the $\binom{2^{\ell(n)}}{n - 2^{\ell(n)}}$ dyadic
refinement codebooks $\alpha_n(I)$ for $n \ge 2$ with respect to the line-segment constraint
family $S_j = \{ (x, y) \in \mathbb{R}^2 : -1/j \le x \le 1 \text{ and } y = x + 1/j \}$.

## Main declarations

- `cantorConstrainedOnePointCodebook`, `planarDistortion_cantorConstrainedOnePointCodebook`,
  `constrainedQuantizationError_one`, `isConstrainedOptimalSet_one`
- `cantorDyadicRefinements`, `card_cantorDyadicRefinements`, `injOn_cantorUnconstrainedCodebook`,
  `injOn_cantorConstrainedCodebook`, `card_image_cantorConstrainedCodebook`,
  `card_cantorUnconstrainedCodebook`, `card_cantorConstrainedCodebook_eq`
- `cantorDyadicFormula`, `refinementWords`, `integrable_finset_inf'_sq`,
  `realDistortion_cantorUnconstrainedCodebook`, `planarDistortion_cantorConstrainedCodebook`,
  `cantorOffsetTerm_two_pow`

## Source correspondence

- Section 2 (`arXiv:2401.01958`): Proposition 2.6, Proposition 2.7, Proposition 2.8, and
  Corollary 2.9.
-/

@[expose] public section

namespace Papers.arxiv_2401_01958


open Filter MeasureTheory Metric Real Set
open scoped ENNReal NNReal Topology

/-! ### Single-Point Constrained Optimal Set and Error -/

section OnePointOptimal

/-- Unique constrained optimal one-point codebook $\{(-1/4, 3/4)\} \subseteq S_1$ for the Cantor
distribution. -/
noncomputable def cantorConstrainedOnePointCodebook : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {WithLp.toLp 2 ![-(1 / 4 : ℝ), 3 / 4]}

/-- Definitional unfolding of `cantorConstrainedOnePointCodebook`. -/
theorem cantorConstrainedOnePointCodebook_def :
    cantorConstrainedOnePointCodebook = {WithLp.toLp 2 ![-(1 / 4 : ℝ), 3 / 4]} := rfl

private lemma singleton_seg_one_mem_admissible {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ cantorConstraintSeg 1) :
    ({p} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ admissibleCodebooks cantorConstraintSeg 1 := by
  rw [mem_admissibleCodebooks_iff, Finset.coe_singleton, Set.singleton_subset_iff,
    Set.mem_iUnion₂]
  exact ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, hp⟩, by simp, by simp⟩

/-- The single-point codebook $\{(-1/4, 3/4)\}$ is level-$1$ admissible. -/
theorem cantorConstrainedOnePointCodebook_mem_admissible :
    cantorConstrainedOnePointCodebook ∈ admissibleCodebooks cantorConstraintSeg 1 := by
  refine singleton_seg_one_mem_admissible ?_
  rw [mem_cantorConstraintSeg_iff]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

private lemma planarDistortion_singleton_seg_one {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ cantorConstraintSeg 1) :
    planarDistortion planarCantorMeasure {p} = 2 * (p 0 + 1 / 4) ^ 2 + 5 / 4 := by
  rw [planarDistortion_planarCantorMeasure (Finset.singleton_nonempty p)]
  have hfun : (fun x : ℝ ↦ ({p} : Finset _).inf' (Finset.singleton_nonempty p)
        (fun a ↦ cantorPlanarSqDist x a)) =
      fun x : ℝ ↦ (x - p 0) ^ 2 + (p 0 + 1) ^ 2 := by
    funext x
    rw [Finset.inf'_singleton, cantorPlanarSqDist_apply, hp.2.2]
    norm_num
  rw [hfun, integral_add (integrable_cantorProbMeasure_of_continuous (by fun_prop))
    (integrable_const _), integral_sub_sq_cantorProbMeasure, cantorVariance_eq, integral_const,
    probReal_univ, one_smul]
  ring

/-- The planar distortion of $\{(-1/4, 3/4)\}$ with respect to `planarCantorMeasure` equals
$5/4$. -/
@[simp, grind =] theorem planarDistortion_cantorConstrainedOnePointCodebook :
    planarDistortion planarCantorMeasure cantorConstrainedOnePointCodebook = 5 / 4 := by
  rw [cantorConstrainedOnePointCodebook_def,
    planarDistortion_singleton_seg_one (by
      rw [mem_cantorConstraintSeg_iff]; refine ⟨?_, ?_, ?_⟩ <;> norm_num)]
  simp only [Matrix.cons_val_zero]
  ring

/-- The first constrained quantization error of the Cantor distribution equals $5/4$. -/
@[simp, grind =] theorem constrainedQuantizationError_one :
    constrainedQuantizationError planarCantorMeasure cantorConstraintSeg 1 = 5 / 4 := by
  refine le_antisymm ?_ ?_
  · calc constrainedQuantizationError planarCantorMeasure cantorConstraintSeg 1
        ≤ planarDistortion planarCantorMeasure cantorConstrainedOnePointCodebook :=
          constrainedQuantizationError_le_of_mem _ cantorConstrainedOnePointCodebook_mem_admissible
      _ = 5 / 4 := planarDistortion_cantorConstrainedOnePointCodebook
  · refine le_constrainedQuantizationError
      (cantorConstraintSeg_nonempty le_rfl) le_rfl fun α hα ↦ ?_
    obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hα.2.2 hα.2.1)
    have hp₁ : p ∈ cantorConstraintSeg 1 := by
      have hp_mem := hα.1 (Finset.mem_singleton_self p)
      obtain ⟨j, hj, hpj⟩ := Set.mem_iUnion₂.mp hp_mem
      obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
      obtain rfl : j = 1 := le_antisymm hj₂ hj₁
      exact hpj
    rw [planarDistortion_singleton_seg_one hp₁]
    linarith [sq_nonneg (p 0 + 1 / 4)]

/-- $\{(-1/4, 3/4)\}$ is a constrained optimal set of one-point for the Cantor distribution. -/
theorem isConstrainedOptimalSet_one :
    IsConstrainedOptimalSet planarCantorMeasure cantorConstraintSeg 1
      cantorConstrainedOnePointCodebook :=
  ⟨cantorConstrainedOnePointCodebook_mem_admissible,
    planarDistortion_cantorConstrainedOnePointCodebook.trans constrainedQuantizationError_one.symm⟩

end OnePointOptimal

/-! ### Dyadic Refinement Count and Codebook Injectivity -/

section DyadicRefinementCount

/-- Finite family of all subsets $I \subseteq \{0, 1\}^{\ell(n)}$ of cardinality
$n - 2^{\ell(n)}$ indexing the level-$n$ dyadic refinement codebooks $\alpha_n(I)$. -/
def cantorDyadicRefinements (n : ℕ) : Finset (Finset (List Bool)) :=
  (cantorWordsOfLen (cantorDyadicLevel n)).powersetCard (n - 2 ^ cantorDyadicLevel n)

/-- Definitional unfolding of `cantorDyadicRefinements`. -/
theorem cantorDyadicRefinements_def (n : ℕ) :
    cantorDyadicRefinements n =
      (cantorWordsOfLen (cantorDyadicLevel n)).powersetCard (n - 2 ^ cantorDyadicLevel n) := rfl

@[simp, grind =] theorem mem_cantorDyadicRefinements_iff {n : ℕ} {I : Finset (List Bool)} :
    I ∈ cantorDyadicRefinements n ↔
      I ⊆ cantorWordsOfLen (cantorDyadicLevel n) ∧ I.card = n - 2 ^ cantorDyadicLevel n :=
  Finset.mem_powersetCard

/-- There are $\binom{2^{\ell(n)}}{n - 2^{\ell(n)}}$ refinement index sets at level $n$. -/
@[simp, grind =] theorem card_cantorDyadicRefinements (n : ℕ) :
    (cantorDyadicRefinements n).card =
      Nat.choose (2 ^ cantorDyadicLevel n) (n - 2 ^ cantorDyadicLevel n) := by
  rw [cantorDyadicRefinements_def, Finset.card_powersetCard, card_cantorWordsOfLen]

private lemma cantorBasicInterval_append_subset (σ τ : List Bool) :
    cantorBasicInterval (σ ++ τ) ⊆ cantorBasicInterval σ := by
  rw [cantorBasicInterval_def, cantorBasicInterval_def]
  rintro _ ⟨t, ht, rfl⟩
  rw [cantorWordMap_append]
  refine ⟨cantorWordMap τ t, ?_, rfl⟩
  have hmem := cantorWordMean_mem_cantorBasicInterval τ
  rw [cantorWordMap_eq_cantorWordVal_add]
  have hpow : (0 : ℝ) < (3 : ℝ) ^ τ.length := by positivity
  have hv0 := cantorWordVal_nonneg (cantorWordToFin τ)
  have hv1 := cantorWordVal_add_inv_pow_le_one (cantorWordToFin τ)
  rw [Set.mem_Icc] at ht ⊢
  refine ⟨add_nonneg hv0 (div_nonneg ht.1 hpow.le), ?_⟩
  have hdiv : t / (3 : ℝ) ^ τ.length ≤ ((3 : ℝ) ^ τ.length)⁻¹ := by
    simpa only [one_div] using div_le_div_of_nonneg_right ht.2 hpow.le
  linarith

private lemma cantorWordMean_ne_child {σ τ : List Bool} (hlen : σ.length = τ.length) (b : Bool) :
    cantorWordMean σ ≠ cantorWordMean (τ ++ [b]) := by
  intro heq
  by_cases hστ : σ = τ
  · subst hστ
    rw [cantorWordMean_eq, cantorWordMean_eq, cantorWordMap_append,
      cantorWordMap_eq_cantorWordVal_add, cantorWordMap_eq_cantorWordVal_add] at heq
    have hpow : (0 : ℝ) < (3 : ℝ) ^ σ.length := by positivity
    cases b
    · simp only [cantorWordMap_cons_false, cantorWordMap_nil, cantorSim₁_apply] at heq
      have hlt : 1 / 2 / 3 / (3 : ℝ) ^ σ.length < 1 / 2 / (3 : ℝ) ^ σ.length :=
        div_lt_div_of_pos_right (by norm_num) hpow
      linarith
    · simp only [cantorWordMap_cons_true, cantorWordMap_nil, cantorSim₂_apply] at heq
      have hlt : 1 / 2 / (3 : ℝ) ^ σ.length < (1 / 2 / 3 + 2 / 3) / (3 : ℝ) ^ σ.length :=
        div_lt_div_of_pos_right (by norm_num) hpow
      linarith
  · exact Set.disjoint_left.mp
      (disjoint_cantorBasicInterval_of_ne (mem_cantorWordsOfLen_iff.mpr rfl)
        (mem_cantorWordsOfLen_iff.mpr hlen.symm) hστ)
      (cantorWordMean_mem_cantorBasicInterval σ)
      (heq ▸ cantorBasicInterval_append_subset τ [b]
        (cantorWordMean_mem_cantorBasicInterval (τ ++ [b])))

private lemma injOn_append_singleton (k : ℕ) (b : Bool) :
    Set.InjOn (fun σ : List Bool ↦ cantorWordMean (σ ++ [b])) (cantorWordsOfLen k) := by
  intro σ hσ τ hτ heq
  have hσ' : σ ++ [b] ∈ cantorWordsOfLen (k + 1) := by
    rw [mem_cantorWordsOfLen_iff, List.length_append, List.length_singleton,
      mem_cantorWordsOfLen_iff.mp hσ]
  have hτ' : τ ++ [b] ∈ cantorWordsOfLen (k + 1) := by
    rw [mem_cantorWordsOfLen_iff, List.length_append, List.length_singleton,
      mem_cantorWordsOfLen_iff.mp hτ]
  exact (List.append_inj_left' (injOn_cantorWordMean_cantorWordsOfLen (k + 1) hσ' hτ' heq) rfl)

/-- Every dyadic refinement unconstrained codebook $\beta_n(I)$ at level $n \ge 1$ has cardinality
$n$. -/
theorem card_cantorUnconstrainedCodebook {n : ℕ} (hn : 1 ≤ n) {I : Finset (List Bool)}
    (hI : I ∈ cantorDyadicRefinements n) :
    (cantorUnconstrainedCodebook n I).card = n := by
  rw [mem_cantorDyadicRefinements_iff] at hI
  set k : ℕ := cantorDyadicLevel n
  have h2pow : 2 ^ k ≤ n := (two_pow_cantorDyadicLevel_le_and_lt hn).1
  rw [cantorUnconstrainedCodebook_def, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injOn
        ((injOn_cantorWordMean_cantorWordsOfLen k).mono Finset.sdiff_subset),
      Finset.card_image_of_injOn ((injOn_append_singleton k false).mono hI.1),
      Finset.card_image_of_injOn ((injOn_append_singleton k true).mono hI.1),
      Finset.card_sdiff_of_subset hI.1, card_cantorWordsOfLen, hI.2]
    have hM := two_pow_cantorDyadicLevel_le_and_lt hn
    rw [pow_succ'] at hM
    dsimp only [k]
    omega
  · rw [Finset.disjoint_left]
    rintro _ h₁ h₂
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨τ, hτ, heq⟩ := Finset.mem_image.mp h₂
    exact cantorWordMean_ne_child
      ((mem_cantorWordsOfLen_iff.mp (Finset.mem_sdiff.mp hσ).1).trans
        (mem_cantorWordsOfLen_iff.mp (hI.1 hτ)).symm) false heq.symm
  · rw [Finset.disjoint_left]
    rintro _ h₁ h₂
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp h₂
    rcases Finset.mem_union.mp h₁ with h₁' | h₁'
    · obtain ⟨σ, hσ, heq⟩ := Finset.mem_image.mp h₁'
      exact cantorWordMean_ne_child
        ((mem_cantorWordsOfLen_iff.mp (Finset.mem_sdiff.mp hσ).1).trans
          (mem_cantorWordsOfLen_iff.mp (hI.1 hτ)).symm) true heq
    · obtain ⟨σ, hσ, heq⟩ := Finset.mem_image.mp h₁'
      have hσ' : σ ++ [false] ∈ cantorWordsOfLen (k + 1) := by
        rw [mem_cantorWordsOfLen_iff, List.length_append, List.length_singleton,
          mem_cantorWordsOfLen_iff.mp (hI.1 hσ)]
      have hτ' : τ ++ [true] ∈ cantorWordsOfLen (k + 1) := by
        rw [mem_cantorWordsOfLen_iff, List.length_append, List.length_singleton,
          mem_cantorWordsOfLen_iff.mp (hI.1 hτ)]
      have happ := injOn_cantorWordMean_cantorWordsOfLen (k + 1) hσ' hτ' heq
      exact Bool.false_ne_true (List.cons.inj (List.append_inj_right' happ rfl)).1

/-- Every dyadic refinement constrained codebook $\alpha_n(I)$ at level $n \ge 1$ has cardinality
$n$. -/
theorem card_cantorConstrainedCodebook_eq {n : ℕ} (hn : 1 ≤ n) {I : Finset (List Bool)}
    (hI : I ∈ cantorDyadicRefinements n) :
    (cantorConstrainedCodebook n I).card = n := by
  rw [card_cantorConstrainedCodebook, card_cantorUnconstrainedCodebook hn hI]

/-- Distinct dyadic refinement sets $I_1 \ne I_2$ yield distinct unconstrained codebooks
$\beta_n(I_1) \ne \beta_n(I_2)$. -/
theorem injOn_cantorUnconstrainedCodebook (n : ℕ) :
    Set.InjOn (cantorUnconstrainedCodebook n) ↑(cantorDyadicRefinements n) := by
  intro I₁ hI₁ I₂ hI₂ heq
  rw [Finset.mem_coe, mem_cantorDyadicRefinements_iff] at hI₁ hI₂
  set k : ℕ := cantorDyadicLevel n
  have hmem_iff : ∀ (I : Finset (List Bool)), I ⊆ cantorWordsOfLen k →
      ∀ σ ∈ cantorWordsOfLen k, cantorWordMean σ ∈ cantorUnconstrainedCodebook n I ↔ σ ∉ I := by
    intro I hI σ hσ
    rw [cantorUnconstrainedCodebook_def, Finset.mem_union, Finset.mem_union,
      Finset.mem_image, Finset.mem_image, Finset.mem_image]
    refine ⟨?_, fun hnot ↦ Or.inl (Or.inl ⟨σ, Finset.mem_sdiff.mpr ⟨hσ, hnot⟩, rfl⟩)⟩
    rintro ((⟨τ, hτ, hmean⟩ | ⟨τ, hτ, hmean⟩) | ⟨τ, hτ, hmean⟩)
    · have hτ' := Finset.mem_sdiff.mp hτ
      have hστ := injOn_cantorWordMean_cantorWordsOfLen k hτ'.1 hσ hmean
      exact hστ ▸ hτ'.2
    · exact absurd hmean.symm (cantorWordMean_ne_child
        ((mem_cantorWordsOfLen_iff.mp hσ).trans (mem_cantorWordsOfLen_iff.mp (hI hτ)).symm) false)
    · exact absurd hmean.symm (cantorWordMean_ne_child
        ((mem_cantorWordsOfLen_iff.mp hσ).trans (mem_cantorWordsOfLen_iff.mp (hI hτ)).symm) true)
  ext σ
  refine ⟨fun hσ₁ ↦ ?_, fun hσ₂ ↦ ?_⟩
  · by_contra hσ₂
    have hmem₂ : cantorWordMean σ ∈ cantorUnconstrainedCodebook n I₂ :=
      (hmem_iff I₂ hI₂.1 σ (hI₁.1 hσ₁)).mpr hσ₂
    exact ((hmem_iff I₁ hI₁.1 σ (hI₁.1 hσ₁)).mp (heq ▸ hmem₂)) hσ₁
  · by_contra hσ₁
    have hmem₁ : cantorWordMean σ ∈ cantorUnconstrainedCodebook n I₁ :=
      (hmem_iff I₁ hI₁.1 σ (hI₂.1 hσ₂)).mpr hσ₁
    exact ((hmem_iff I₂ hI₂.1 σ (hI₂.1 hσ₂)).mp (heq.symm ▸ hmem₁)) hσ₂

/-- Distinct dyadic refinement sets $I_1 \ne I_2$ yield distinct constrained codebooks
$\alpha_n(I_1) \ne \alpha_n(I_2)$. -/
theorem injOn_cantorConstrainedCodebook (n : ℕ) :
    Set.InjOn (cantorConstrainedCodebook n) ↑(cantorDyadicRefinements n) := by
  intro I₁ hI₁ I₂ hI₂ heq
  apply injOn_cantorUnconstrainedCodebook n hI₁ hI₂
  rw [← image_fwd_cantorConstrainedCodebook n I₁, ← image_fwd_cantorConstrainedCodebook n I₂, heq]

/-- The number of constrained dyadic refinement sets $\alpha_n(I)$ equals
$\binom{2^{\ell(n)}}{n - 2^{\ell(n)}}$. -/
theorem card_image_cantorConstrainedCodebook (n : ℕ) :
    ((cantorDyadicRefinements n).image (cantorConstrainedCodebook n)).card =
      Nat.choose (2 ^ cantorDyadicLevel n) (n - 2 ^ cantorDyadicLevel n) := by
  rw [Finset.card_image_of_injOn (injOn_cantorConstrainedCodebook n),
    card_cantorDyadicRefinements]

end DyadicRefinementCount

/-! ### Exact Distortion of Dyadic Refinement Codebooks and Corollary at $n = 2^k$ -/

section DyadicDistortionFormula

/-- Closed-form $n$th unconstrained quantization error formula
$\frac{1}{18^{\ell(n)}} V \left(2^{\ell(n)+1} - n + \frac{1}{9}(n - 2^{\ell(n)})\right)$ for the
Cantor distribution. -/
noncomputable def cantorDyadicFormula (n : ℕ) : ℝ :=
  (1 / (18 : ℝ) ^ cantorDyadicLevel n) * cantorVariance *
    ((2 : ℝ) ^ (cantorDyadicLevel n + 1) - (n : ℝ) +
      (1 / 9 : ℝ) * ((n : ℝ) - (2 : ℝ) ^ cantorDyadicLevel n))

/-- Definitional unfolding of `cantorDyadicFormula`. -/
theorem cantorDyadicFormula_def (n : ℕ) :
    cantorDyadicFormula n =
      (1 / (18 : ℝ) ^ cantorDyadicLevel n) * cantorVariance *
        ((2 : ℝ) ^ (cantorDyadicLevel n + 1) - (n : ℝ) +
          (1 / 9 : ℝ) * ((n : ℝ) - (2 : ℝ) ^ cantorDyadicLevel n)) := rfl

/-- Finite set of binary words indexing the basic intervals of a dyadic refinement codebook at
level $n$ with refinement subset $I \subseteq \{0, 1\}^{\ell(n)}$. -/
def refinementWords (n : ℕ) (I : Finset (List Bool)) : Finset (List Bool) :=
  (cantorWordsOfLen (cantorDyadicLevel n) \ I) ∪
    (I.image fun σ ↦ σ ++ [false]) ∪
    (I.image fun σ ↦ σ ++ [true])

private lemma image_cantorWordMean_refinementWords (n : ℕ) (I : Finset (List Bool)) :
    (refinementWords n I).image cantorWordMean = cantorUnconstrainedCodebook n I := by
  simp [refinementWords, cantorUnconstrainedCodebook_def, Finset.image_union, Finset.image_image,
    Function.comp_def]

/-- Membership characterization for `refinementWords`. -/
theorem mem_refinementWords_iff {n : ℕ} {I : Finset (List Bool)} {ω : List Bool} :
    ω ∈ refinementWords n I ↔
      (ω ∈ cantorWordsOfLen (cantorDyadicLevel n) \ I) ∨
        (∃ σ ∈ I, ω = σ ++ [false]) ∨
        (∃ σ ∈ I, ω = σ ++ [true]) := by
  simp only [refinementWords, Finset.mem_union, Finset.mem_image, eq_comm, or_assoc]

private lemma pairwiseDisjoint_refinementWords {n : ℕ} {I : Finset (List Bool)}
    (hI : I ⊆ cantorWordsOfLen (cantorDyadicLevel n)) :
    (↑(refinementWords n I) : Set (List Bool)).PairwiseDisjoint cantorBasicInterval := by
  intro ω₁ hω₁ ω₂ hω₂ hne
  rw [Finset.mem_coe, mem_refinementWords_iff] at hω₁ hω₂
  set k : ℕ := cantorDyadicLevel n
  rcases hω₁ with h₁ | ⟨σ₁, hσ₁, rfl⟩ | ⟨σ₁, hσ₁, rfl⟩
  · have h₁k : ω₁ ∈ cantorWordsOfLen k := (Finset.mem_sdiff.mp h₁).1
    rcases hω₂ with h₂ | ⟨σ₂, hσ₂, rfl⟩ | ⟨σ₂, hσ₂, rfl⟩
    · exact disjoint_cantorBasicInterval_of_ne h₁k (Finset.mem_sdiff.mp h₂).1 hne
    · refine (disjoint_cantorBasicInterval_of_ne h₁k (hI hσ₂) ?_).mono_right
        (cantorBasicInterval_append_subset σ₂ [false])
      rintro rfl; exact (Finset.mem_sdiff.mp h₁).2 hσ₂
    · refine (disjoint_cantorBasicInterval_of_ne h₁k (hI hσ₂) ?_).mono_right
        (cantorBasicInterval_append_subset σ₂ [true])
      rintro rfl; exact (Finset.mem_sdiff.mp h₁).2 hσ₂
  · have hσ₁k : σ₁ ∈ cantorWordsOfLen k := hI hσ₁
    rcases hω₂ with h₂ | ⟨σ₂, hσ₂, rfl⟩ | ⟨σ₂, hσ₂, rfl⟩
    · refine (disjoint_cantorBasicInterval_of_ne hσ₁k (Finset.mem_sdiff.mp h₂).1 ?_).mono_left
        (cantorBasicInterval_append_subset σ₁ [false])
      rintro rfl; exact (Finset.mem_sdiff.mp h₂).2 hσ₁
    · have hlen₁ : σ₁ ++ [false] ∈ cantorWordsOfLen (k + 1) := by
        rw [mem_cantorWordsOfLen_iff, List.length_append, List.length_singleton,
          mem_cantorWordsOfLen_iff.mp hσ₁k]
      have hlen₂ : σ₂ ++ [false] ∈ cantorWordsOfLen (k + 1) := by
        rw [mem_cantorWordsOfLen_iff, List.length_append, List.length_singleton,
          mem_cantorWordsOfLen_iff.mp (hI hσ₂)]
      exact disjoint_cantorBasicInterval_of_ne hlen₁ hlen₂ hne
    · have hlen₁ : σ₁ ++ [false] ∈ cantorWordsOfLen (k + 1) := by
        rw [mem_cantorWordsOfLen_iff, List.length_append, List.length_singleton,
          mem_cantorWordsOfLen_iff.mp hσ₁k]
      have hlen₂ : σ₂ ++ [true] ∈ cantorWordsOfLen (k + 1) := by
        rw [mem_cantorWordsOfLen_iff, List.length_append, List.length_singleton,
          mem_cantorWordsOfLen_iff.mp (hI hσ₂)]
      exact disjoint_cantorBasicInterval_of_ne hlen₁ hlen₂ hne
  · have hσ₁k : σ₁ ∈ cantorWordsOfLen k := hI hσ₁
    rcases hω₂ with h₂ | ⟨σ₂, hσ₂, rfl⟩ | ⟨σ₂, hσ₂, rfl⟩
    · refine (disjoint_cantorBasicInterval_of_ne hσ₁k (Finset.mem_sdiff.mp h₂).1 ?_).mono_left
        (cantorBasicInterval_append_subset σ₁ [true])
      rintro rfl; exact (Finset.mem_sdiff.mp h₂).2 hσ₁
    · have hlen₁ : σ₁ ++ [true] ∈ cantorWordsOfLen (k + 1) := by
        rw [mem_cantorWordsOfLen_iff, List.length_append, List.length_singleton,
          mem_cantorWordsOfLen_iff.mp hσ₁k]
      have hlen₂ : σ₂ ++ [false] ∈ cantorWordsOfLen (k + 1) := by
        rw [mem_cantorWordsOfLen_iff, List.length_append, List.length_singleton,
          mem_cantorWordsOfLen_iff.mp (hI hσ₂)]
      exact disjoint_cantorBasicInterval_of_ne hlen₁ hlen₂ hne
    · have hlen₁ : σ₁ ++ [true] ∈ cantorWordsOfLen (k + 1) := by
        rw [mem_cantorWordsOfLen_iff, List.length_append, List.length_singleton,
          mem_cantorWordsOfLen_iff.mp hσ₁k]
      have hlen₂ : σ₂ ++ [true] ∈ cantorWordsOfLen (k + 1) := by
        rw [mem_cantorWordsOfLen_iff, List.length_append, List.length_singleton,
          mem_cantorWordsOfLen_iff.mp (hI hσ₂)]
      exact disjoint_cantorBasicInterval_of_ne hlen₁ hlen₂ hne

private lemma cantorSet_subset_biUnion_refinementWords (n : ℕ) (I : Finset (List Bool)) :
    cantorSet ⊆ ⋃ ω ∈ refinementWords n I, cantorBasicInterval ω := by
  intro x hx
  set k : ℕ := cantorDyadicLevel n
  have hcov_k : cantorSet ⊆ ⋃ σ ∈ cantorWordsOfLen k, cantorBasicInterval σ := by
    rw [cantorSet_eq_iInter_nat_biUnion_cantorBasicInterval]
    exact Set.iInter_subset _ k
  obtain ⟨σ, hσk, hxσ⟩ := Set.mem_iUnion₂.mp (hcov_k hx)
  by_cases hσI : σ ∈ I
  · have hcov_1 : cantorSet ⊆ ⋃ τ ∈ cantorWordsOfLen (k + 1), cantorBasicInterval τ := by
      rw [cantorSet_eq_iInter_nat_biUnion_cantorBasicInterval]
      exact Set.iInter_subset _ (k + 1)
    obtain ⟨ω, hωk1, hxω⟩ := Set.mem_iUnion₂.mp (hcov_1 hx)
    have hωlen : ω.length = k + 1 := mem_cantorWordsOfLen_iff.mp hωk1
    obtain ⟨pre, b, rfl⟩ : ∃ (pre : List Bool) (b : Bool), ω = pre ++ [b] := by
      refine ⟨ω.dropLast, ω.getLast (by intro h; simp [h] at hωlen), ?_⟩
      exact (List.dropLast_append_getLast _).symm
    have hpre_len : pre.length = k := by simp at hωlen; omega
    have hpre_eq : pre = σ := by
      by_contra hne
      exact Set.disjoint_left.mp
        (disjoint_cantorBasicInterval_of_ne (mem_cantorWordsOfLen_iff.mpr hpre_len) hσk hne)
        (cantorBasicInterval_append_subset pre [b] hxω) hxσ
    subst hpre_eq
    refine Set.mem_iUnion₂.mpr ⟨pre ++ [b], ?_, hxω⟩
    cases b
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hσI))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hσI)
  · exact Set.mem_iUnion₂.mpr ⟨σ,
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hσk, hσI⟩)), hxσ⟩

private lemma cantorBasicInterval_subset_take (ω : List Bool) (m : ℕ) :
    cantorBasicInterval ω ⊆ cantorBasicInterval (ω.take m) := by
  have hsplit : ω = ω.take m ++ ω.drop m := (List.take_append_drop m ω).symm
  conv_lhs => rw [hsplit]
  exact cantorBasicInterval_append_subset _ _

private lemma abs_sub_le_of_disjoint_cantorBasicInterval {ω ω' : List Bool}
    (hdisj : Disjoint (cantorBasicInterval ω) (cantorBasicInterval ω'))
    {x y : ℝ} (hx : x ∈ cantorBasicInterval ω) (hy : y ∈ cantorBasicInterval ω') :
    |x - cantorWordMean ω| ≤ |x - y| := by
  have hx_le : |x - cantorWordMean ω| ≤ ((3 : ℝ) ^ ω.length)⁻¹ :=
    abs_sub_le_inv_three_pow_of_mem_cantorCylinder
      (cantorBasicInterval_eq_cantorCylinder ω ▸ hx)
      (cantorBasicInterval_eq_cantorCylinder ω ▸ cantorWordMean_mem_cantorBasicInterval ω)
  rcases le_total ω.length ω'.length with hle | hle
  · set m : ℕ := ω.length
    have htake_len : (ω'.take m).length = m := List.length_take_of_le hle
    have hne_take : ω ≠ ω'.take m := by
      intro heq
      have hy_mem : y ∈ cantorBasicInterval ω := by
        rw [heq]; exact cantorBasicInterval_subset_take ω' m hy
      exact Set.disjoint_left.mp hdisj hy_mem hy
    have hcyl₁ : x ∈ cantorCylinder
        (cantorWordsOfLenEquivFin m ⟨ω, mem_cantorWordsOfLen_iff.mpr rfl⟩) :=
      cantorCylinder_cantorWordsOfLenEquivFin _ ▸ (cantorBasicInterval_eq_cantorCylinder ω ▸ hx)
    have hy' : y ∈ cantorBasicInterval (ω'.take m) := cantorBasicInterval_subset_take ω' m hy
    have hcyl₂ : y ∈ cantorCylinder
        (cantorWordsOfLenEquivFin m ⟨ω'.take m, mem_cantorWordsOfLen_iff.mpr htake_len⟩) :=
      cantorCylinder_cantorWordsOfLenEquivFin _ ▸
        (cantorBasicInterval_eq_cantorCylinder (ω'.take m) ▸ hy')
    have hne_fin : cantorWordsOfLenEquivFin m ⟨ω, mem_cantorWordsOfLen_iff.mpr rfl⟩ ≠
        cantorWordsOfLenEquivFin m ⟨ω'.take m, mem_cantorWordsOfLen_iff.mpr htake_len⟩ := fun h ↦
      hne_take (congrArg Subtype.val ((cantorWordsOfLenEquivFin m).injective h))
    exact hx_le.trans (inv_three_pow_le_abs_sub_of_mem_cantorCylinder hne_fin hcyl₁ hcyl₂)
  · set m : ℕ := ω'.length
    have htake_len : (ω.take m).length = m := List.length_take_of_le hle
    have hne_take : ω.take m ≠ ω' := by
      intro heq
      have hx_mem : x ∈ cantorBasicInterval ω' := by
        rw [← heq]; exact cantorBasicInterval_subset_take ω m hx
      exact Set.disjoint_left.mp hdisj hx hx_mem
    have hx' : x ∈ cantorBasicInterval (ω.take m) := cantorBasicInterval_subset_take ω m hx
    have hcyl₁ : x ∈ cantorCylinder
        (cantorWordsOfLenEquivFin m ⟨ω.take m, mem_cantorWordsOfLen_iff.mpr htake_len⟩) :=
      cantorCylinder_cantorWordsOfLenEquivFin _ ▸
        (cantorBasicInterval_eq_cantorCylinder (ω.take m) ▸ hx')
    have hcyl₂ : y ∈ cantorCylinder
        (cantorWordsOfLenEquivFin m ⟨ω', mem_cantorWordsOfLen_iff.mpr rfl⟩) :=
      cantorCylinder_cantorWordsOfLenEquivFin _ ▸ (cantorBasicInterval_eq_cantorCylinder ω' ▸ hy)
    have hne_fin : cantorWordsOfLenEquivFin m ⟨ω.take m, mem_cantorWordsOfLen_iff.mpr htake_len⟩ ≠
        cantorWordsOfLenEquivFin m ⟨ω', mem_cantorWordsOfLen_iff.mpr rfl⟩ := fun h ↦
      hne_take (congrArg Subtype.val ((cantorWordsOfLenEquivFin m).injective h))
    have hpow_le : ((3 : ℝ) ^ ω.length)⁻¹ ≤ ((3 : ℝ) ^ m)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hle)
    exact (hx_le.trans hpow_le).trans
      (inv_three_pow_le_abs_sub_of_mem_cantorCylinder hne_fin hcyl₁ hcyl₂)

private lemma inf'_cantorUnconstrainedCodebook_eq_on {n : ℕ} {I : Finset (List Bool)}
    (hI : I ⊆ cantorWordsOfLen (cantorDyadicLevel n))
    {ω : List Bool} (hω : ω ∈ refinementWords n I)
    {x : ℝ} (hx : x ∈ cantorBasicInterval ω) :
    (cantorUnconstrainedCodebook n I).inf'
        (by
          rw [← image_cantorWordMean_refinementWords]
          exact ⟨cantorWordMean ω, Finset.mem_image_of_mem _ hω⟩)
        (fun a ↦ (x - a) ^ 2) = (x - cantorWordMean ω) ^ 2 := by
  have hβ_eq : cantorUnconstrainedCodebook n I = (refinementWords n I).image cantorWordMean :=
    (image_cantorWordMean_refinementWords n I).symm
  have hmem_ω : cantorWordMean ω ∈ cantorUnconstrainedCodebook n I := by
    rw [hβ_eq]; exact Finset.mem_image_of_mem _ hω
  refine le_antisymm (Finset.inf'_le _ hmem_ω) ((Finset.le_inf'_iff _ _).mpr fun a ha ↦ ?_)
  rw [hβ_eq] at ha
  obtain ⟨ω', hω', rfl⟩ := Finset.mem_image.mp ha
  by_cases heq : ω' = ω
  · subst heq; exact le_rfl
  · exact sq_le_sq.mpr <| abs_sub_le_of_disjoint_cantorBasicInterval
      (pairwiseDisjoint_refinementWords hI hω hω' (Ne.symm heq)) hx
      (cantorWordMean_mem_cantorBasicInterval ω')

/-- Integral decomposition of an integrable function against `cantorProbMeasure` over the basic
intervals indexed by `refinementWords n I`. -/
theorem integral_eq_sum_refinementWords {n : ℕ} {I : Finset (List Bool)}
    (hI : I ⊆ cantorWordsOfLen (cantorDyadicLevel n)) {f : ℝ → ℝ}
    (hf : Integrable f cantorProbMeasure) :
    ∫ x, f x ∂cantorProbMeasure =
      ∑ ω ∈ refinementWords n I, ∫ x in cantorBasicInterval ω, f x ∂cantorProbMeasure := by
  let S : Set ℝ := ⋃ ω ∈ refinementWords n I, cantorBasicInterval ω
  have hS_meas : MeasurableSet S :=
    Finset.measurableSet_biUnion _ fun ω _ ↦ measurableSet_cantorBasicInterval ω
  have hSc_null : cantorProbMeasure Sᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr (cantorSet_subset_biUnion_refinementWords n I))
      cantorProbMeasure_compl_cantorSet
  rw [← integral_add_compl hS_meas hf, setIntegral_measure_zero _ hSc_null, add_zero,
    integral_biUnion_finset (refinementWords n I) (fun ω _ ↦ measurableSet_cantorBasicInterval ω)
      (pairwiseDisjoint_refinementWords hI) fun ω _ ↦ hf.integrableOn]

/-- Splitting a finite sum over `refinementWords n I` into unrefined words in
`cantorWordsOfLen (cantorDyadicLevel n) \ I` and refined pairs in `I`. -/
theorem sum_refinementWords_split {n : ℕ} {I : Finset (List Bool)}
    (hI : I ⊆ cantorWordsOfLen (cantorDyadicLevel n)) (g : List Bool → ℝ) :
    (∑ ω ∈ refinementWords n I, g ω) =
      (∑ σ ∈ cantorWordsOfLen (cantorDyadicLevel n) \ I, g σ) +
      (∑ σ ∈ I, (g (σ ++ [false]) + g (σ ++ [true]))) := by
  classical
  set k : ℕ := cantorDyadicLevel n
  let W₀ : Finset (List Bool) := cantorWordsOfLen k \ I
  let W₁ : Finset (List Bool) := I.image fun σ ↦ σ ++ [false]
  let W₂ : Finset (List Bool) := I.image fun σ ↦ σ ++ [true]
  have hdisj₀₁ : Disjoint W₀ W₁ := by
    rw [Finset.disjoint_left]; intro ω h₀ h₁
    obtain ⟨σ, hσI, rfl⟩ := Finset.mem_image.mp h₁
    have hlen := mem_cantorWordsOfLen_iff.mp (Finset.mem_sdiff.mp h₀).1
    have hlenσ := mem_cantorWordsOfLen_iff.mp (hI hσI)
    simp at hlen; omega
  have hdisj₀₁₂ : Disjoint (W₀ ∪ W₁) W₂ := by
    rw [Finset.disjoint_left]; intro ω h₀₁ h₂
    obtain ⟨σ, hσI, rfl⟩ := Finset.mem_image.mp h₂
    rcases Finset.mem_union.mp h₀₁ with h₀ | h₁
    · have hlen := mem_cantorWordsOfLen_iff.mp (Finset.mem_sdiff.mp h₀).1
      have hlenσ := mem_cantorWordsOfLen_iff.mp (hI hσI)
      simp at hlen; omega
    · obtain ⟨τ, _, heq⟩ := Finset.mem_image.mp h₁
      exact Bool.false_ne_true (List.cons.inj (List.append_inj_right' heq rfl)).1
  have hsum : (∑ ω ∈ refinementWords n I, g ω) =
      (∑ ω ∈ W₀, g ω) + (∑ ω ∈ W₁, g ω) + (∑ ω ∈ W₂, g ω) := by
    change ∑ ω ∈ (W₀ ∪ W₁) ∪ W₂, g ω = _
    rw [Finset.sum_union hdisj₀₁₂, Finset.sum_union hdisj₀₁]
  rw [hsum, Finset.sum_image (fun σ _ τ _ h ↦ List.append_inj_left' h rfl),
    Finset.sum_image (fun σ _ τ _ h ↦ List.append_inj_left' h rfl),
    add_assoc, ← Finset.sum_add_distrib]

/-- Integrability of the finite minimum squared distance against `cantorProbMeasure`. -/
theorem integrable_finset_inf'_sq (β : Finset ℝ) (hβ : β.Nonempty) :
    Integrable (fun x : ℝ ↦ β.inf' hβ fun a ↦ (x - a) ^ 2) cantorProbMeasure := by
  refine integrable_cantorProbMeasure_of_continuousOn fun x _ ↦ ContinuousAt.continuousWithinAt ?_
  induction hβ using Finset.Nonempty.cons_induction with
  | singleton a =>
    have heq : (fun y : ℝ ↦ ({a} : Finset ℝ).inf' (Finset.singleton_nonempty a)
        fun b ↦ (y - b) ^ 2) = fun y ↦ (y - a) ^ 2 := funext fun _ ↦ Finset.inf'_singleton _
    rw [heq]; fun_prop
  | cons a s ha hs ih =>
    have heq : (fun y : ℝ ↦ (Finset.cons a s ha).inf' (Finset.cons_nonempty ha)
        fun b ↦ (y - b) ^ 2) = fun y ↦ min ((y - a) ^ 2) (s.inf' hs fun b ↦ (y - b) ^ 2) :=
      funext fun _ ↦ Finset.inf'_cons hs _
    rw [heq]; exact ((continuous_id.sub continuous_const).pow 2).continuousAt.min ih

/-- For every $n \ge 1$ and $I \in \mathrm{cantorDyadicRefinements}\;n$, the unconstrained
distortion of `cantorUnconstrainedCodebook n I` equals `cantorDyadicFormula n`. -/
theorem realDistortion_cantorUnconstrainedCodebook {n : ℕ} (hn : 1 ≤ n)
    {I : Finset (List Bool)} (hI : I ∈ cantorDyadicRefinements n) :
    realDistortion cantorProbMeasure (cantorUnconstrainedCodebook n I) = cantorDyadicFormula n := by
  have hI_raw := mem_cantorDyadicRefinements_iff.mp hI
  have hβ_ne : (cantorUnconstrainedCodebook n I).Nonempty := by
    rw [← Finset.card_pos, card_cantorUnconstrainedCodebook hn hI]; omega
  rw [realDistortion_of_nonempty _ hβ_ne,
    integral_eq_sum_refinementWords hI_raw.1 (integrable_finset_inf'_sq _ hβ_ne)]
  have hterm : ∀ ω ∈ refinementWords n I,
      (∫ x in cantorBasicInterval ω,
        (cantorUnconstrainedCodebook n I).inf' hβ_ne fun a ↦ (x - a) ^ 2 ∂cantorProbMeasure) =
      cantorVariance / (18 : ℝ) ^ ω.length := by
    intro ω hω
    have hcongr := setIntegral_congr_fun (μ := cantorProbMeasure)
      (measurableSet_cantorBasicInterval ω)
      fun x hx ↦ inf'_cantorUnconstrainedCodebook_eq_on hI_raw.1 hω hx
    have h18 : (18 : ℝ) ^ ω.length = (2 : ℝ) ^ ω.length * (9 : ℝ) ^ ω.length := by
      rw [← mul_pow]; norm_num
    rw [hcongr, setIntegral_sub_sq_cantorBasicInterval, sub_self, zero_pow two_ne_zero, add_zero,
      h18]
    field_simp
  rw [Finset.sum_congr rfl hterm, sum_refinementWords_split hI_raw.1]
  set k : ℕ := cantorDyadicLevel n
  obtain ⟨h2pow, hk_lt⟩ := two_pow_cantorDyadicLevel_le_and_lt hn
  rw [pow_succ'] at hk_lt
  set M : ℕ := 2 ^ k
  have hsum₀ : (∑ σ ∈ cantorWordsOfLen k \ I, cantorVariance / (18 : ℝ) ^ σ.length) =
      ((2 : ℝ) ^ (k + 1) - (n : ℝ)) * (cantorVariance / (18 : ℝ) ^ k) := by
    have hcongr : ∀ σ ∈ cantorWordsOfLen k \ I,
        cantorVariance / (18 : ℝ) ^ σ.length = cantorVariance / (18 : ℝ) ^ k :=
      fun σ hσ ↦ by rw [mem_cantorWordsOfLen_iff.mp (Finset.mem_sdiff.mp hσ).1]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_sdiff_of_subset hI_raw.1,
      card_cantorWordsOfLen, hI_raw.2, nsmul_eq_mul,
      Nat.cast_sub (by omega : n - M ≤ M), Nat.cast_sub (by omega : M ≤ n),
      show (M : ℝ) = (2 : ℝ) ^ k by simp [M], pow_succ]; ring
  have hsum₁ : (∑ σ ∈ I,
      (cantorVariance / (18 : ℝ) ^ (σ ++ [false]).length +
        cantorVariance / (18 : ℝ) ^ (σ ++ [true]).length)) =
      ((n : ℝ) - (2 : ℝ) ^ k) * (2 * (cantorVariance / (18 : ℝ) ^ (k + 1))) := by
    have hcongr : ∀ σ ∈ I,
        cantorVariance / (18 : ℝ) ^ (σ ++ [false]).length +
          cantorVariance / (18 : ℝ) ^ (σ ++ [true]).length =
        2 * (cantorVariance / (18 : ℝ) ^ (k + 1)) := by
      intro σ hσ
      have hlen : σ.length = k := mem_cantorWordsOfLen_iff.mp (hI_raw.1 hσ)
      simp only [List.length_append, List.length_singleton, hlen]
      ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hI_raw.2, nsmul_eq_mul,
      Nat.cast_sub (by omega : M ≤ n), show (M : ℝ) = (2 : ℝ) ^ k by simp [M]]
  rw [hsum₀, hsum₁, cantorDyadicFormula_def, pow_succ (18 : ℝ) k]; ring

/-- For every $n \ge 1$ and $I \in \mathrm{cantorDyadicRefinements}\;n$, the planar distortion of
`cantorConstrainedCodebook n I` equals `cantorDyadicFormula n + cantorOffsetTerm n I`. -/
theorem planarDistortion_cantorConstrainedCodebook {n : ℕ} (hn : 1 ≤ n)
    {I : Finset (List Bool)} (hI : I ∈ cantorDyadicRefinements n) :
    planarDistortion planarCantorMeasure (cantorConstrainedCodebook n I) =
      cantorDyadicFormula n + cantorOffsetTerm n I := by
  have hI_sub : I ⊆ cantorWordsOfLen (cantorDyadicLevel n) :=
    (mem_cantorDyadicRefinements_iff.mp hI).1
  have hβ_ne : (cantorUnconstrainedCodebook n I).Nonempty := by
    rw [← Finset.card_pos, card_cantorUnconstrainedCodebook hn hI]; omega
  rw [cantorConstrainedCodebook_def, planarDistortion_image_cantorConstraintInv n hβ_ne,
    realDistortion_cantorUnconstrainedCodebook hn hI]
  have hint : Integrable (fun x : ℝ ↦ (x + 1 / (n : ℝ)) ^ 2) cantorProbMeasure :=
    integrable_cantorProbMeasure_of_continuous (by fun_prop)
  have hdecomp : (∫ x, (x + 1 / (n : ℝ)) ^ 2 ∂cantorProbMeasure) =
      realDistortion cantorProbMeasure (cantorUnconstrainedCodebook n I) +
        2 * cantorOffsetTerm n I := by
    rw [integral_eq_sum_refinementWords hI_sub hint]
    have hterm : ∀ ω ∈ refinementWords n I,
        (∫ x in cantorBasicInterval ω, (x + 1 / (n : ℝ)) ^ 2 ∂cantorProbMeasure) =
          cantorVariance / (18 : ℝ) ^ ω.length +
            2 * ((1 / (2 : ℝ) ^ ω.length) *
              cantorPlanarSqDist (cantorWordMean ω)
                (cantorConstraintInv n (cantorWordMean ω))) := by
      intro ω _
      have h1 := setIntegral_sub_sq_cantorBasicInterval ω (-(1 / (n : ℝ)))
      have heq : (fun x : ℝ ↦ (x - -(1 / (n : ℝ))) ^ 2) = fun x ↦ (x + 1 / (n : ℝ)) ^ 2 := by
        funext x; ring
      rw [heq] at h1
      have h18_eq : (18 : ℝ) ^ ω.length = (2 : ℝ) ^ ω.length * (9 : ℝ) ^ ω.length := by
        rw [← mul_pow]; norm_num
      rw [h1, cantorPlanarSqDist_cantorConstraintInv_self, sub_neg_eq_add, h18_eq]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_refinementWords_split hI_sub (fun ω ↦ cantorVariance / (18 : ℝ) ^ ω.length),
      sum_refinementWords_split hI_sub]
    have hvar_eq :
        (∑ σ ∈ cantorWordsOfLen (cantorDyadicLevel n) \ I,
            cantorVariance / (18 : ℝ) ^ σ.length) +
          ∑ σ ∈ I,
            (cantorVariance / (18 : ℝ) ^ (σ ++ [false]).length +
              cantorVariance / (18 : ℝ) ^ (σ ++ [true]).length) =
        realDistortion cantorProbMeasure (cantorUnconstrainedCodebook n I) := by
      rw [realDistortion_cantorUnconstrainedCodebook hn hI]
      set k : ℕ := cantorDyadicLevel n
      obtain ⟨h2pow, hk_lt⟩ := two_pow_cantorDyadicLevel_le_and_lt hn
      rw [pow_succ'] at hk_lt
      have hI_raw := mem_cantorDyadicRefinements_iff.mp hI
      set M : ℕ := 2 ^ k
      have hsum₀ : (∑ σ ∈ cantorWordsOfLen k \ I, cantorVariance / (18 : ℝ) ^ σ.length) =
          ((2 : ℝ) ^ (k + 1) - (n : ℝ)) * (cantorVariance / (18 : ℝ) ^ k) := by
        have hcongr : ∀ σ ∈ cantorWordsOfLen k \ I,
            cantorVariance / (18 : ℝ) ^ σ.length = cantorVariance / (18 : ℝ) ^ k :=
          fun σ hσ ↦ by rw [mem_cantorWordsOfLen_iff.mp (Finset.mem_sdiff.mp hσ).1]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_sdiff_of_subset hI_raw.1,
          card_cantorWordsOfLen, hI_raw.2, nsmul_eq_mul,
          Nat.cast_sub (by omega : n - M ≤ M), Nat.cast_sub (by omega : M ≤ n),
          show (M : ℝ) = (2 : ℝ) ^ k by simp [M], pow_succ]; ring
      have hsum₁ : (∑ σ ∈ I,
          (cantorVariance / (18 : ℝ) ^ (σ ++ [false]).length +
            cantorVariance / (18 : ℝ) ^ (σ ++ [true]).length)) =
          ((n : ℝ) - (2 : ℝ) ^ k) * (2 * (cantorVariance / (18 : ℝ) ^ (k + 1))) := by
        have hcongr : ∀ σ ∈ I,
            cantorVariance / (18 : ℝ) ^ (σ ++ [false]).length +
              cantorVariance / (18 : ℝ) ^ (σ ++ [true]).length =
            2 * (cantorVariance / (18 : ℝ) ^ (k + 1)) := by
          intro σ hσ
          have hlen : σ.length = k := mem_cantorWordsOfLen_iff.mp (hI_raw.1 hσ)
          simp only [List.length_append, List.length_singleton, hlen]
          ring
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hI_raw.2, nsmul_eq_mul,
          Nat.cast_sub (by omega : M ≤ n), show (M : ℝ) = (2 : ℝ) ^ k by simp [M]]
      rw [hsum₀, hsum₁, cantorDyadicFormula_def, pow_succ (18 : ℝ) k]; ring
    have hoff_eq :
        (∑ σ ∈ cantorWordsOfLen (cantorDyadicLevel n) \ I,
            (1 / (2 : ℝ) ^ σ.length) *
              cantorPlanarSqDist (cantorWordMean σ) (cantorConstraintInv n (cantorWordMean σ))) +
          ∑ σ ∈ I,
            ((1 / (2 : ℝ) ^ (σ ++ [false]).length) *
                cantorPlanarSqDist (cantorWordMean (σ ++ [false]))
                  (cantorConstraintInv n (cantorWordMean (σ ++ [false]))) +
              (1 / (2 : ℝ) ^ (σ ++ [true]).length) *
                cantorPlanarSqDist (cantorWordMean (σ ++ [true]))
                  (cantorConstraintInv n (cantorWordMean (σ ++ [true])))) =
        cantorOffsetTerm n I := by
      rw [cantorOffsetTerm_def]; congr 1
      · refine Finset.sum_congr rfl fun σ hσ ↦ ?_
        rw [mem_cantorWordsOfLen_iff.mp (Finset.mem_sdiff.mp hσ).1]
      · refine Finset.sum_congr rfl fun σ hσ ↦ ?_
        simp only [List.length_append, List.length_singleton,
          mem_cantorWordsOfLen_iff.mp (hI_sub hσ), pow_succ' (2 : ℝ)]
        ring
    rw [hvar_eq, hoff_eq]
  rw [hdecomp, realDistortion_cantorUnconstrainedCodebook hn hI]; ring

/-- Closed-form evaluation of the constraint-offset term at dyadic levels $n = 2^k$
($k \in \mathbb{N}$):
$A = \frac{2^k + 1}{2 \cdot 4^k} + \frac{3 \cdot 9^k - 1}{16 \cdot 9^k}$. -/
theorem cantorOffsetTerm_two_pow (k : ℕ) :
    cantorOffsetTerm (2 ^ k) ∅ =
      ((2 : ℝ) ^ k + 1) / (2 * (4 : ℝ) ^ k) + (3 * (9 : ℝ) ^ k - 1) / (16 * (9 : ℝ) ^ k) := by
  rw [cantorOffsetTerm_empty, cantorDyadicLevel_two_pow]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  have h4eq : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h9eq : (9 : ℝ) ^ k = ((3 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hterm : ∀ σ ∈ cantorWordsOfLen k,
      (1 / (2 : ℝ) ^ k) *
        cantorPlanarSqDist (cantorWordMean σ) (cantorConstraintInv (2 ^ k) (cantorWordMean σ)) =
      (1 / (2 : ℝ) ^ (k + 1)) * (1 / (4 : ℝ) * (1 / (9 : ℝ) ^ k) *
          (2 * (3 : ℝ) ^ k * cantorWordMean σ) ^ 2 +
        (1 / (2 : ℝ) ^ k) * (1 / (3 : ℝ) ^ k) * (2 * (3 : ℝ) ^ k * cantorWordMean σ) +
        1 / (4 : ℝ) ^ k) := by
    intro σ _
    rw [cantorPlanarSqDist_cantorConstraintInv_self, Nat.cast_pow, Nat.cast_ofNat,
      pow_succ (2 : ℝ) k, h4eq, h9eq]
    field_simp [h2pos.ne', h3pos.ne']; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum,
    sum_cantorWordsOfLen_scaled_cantorWordMean k (fun y ↦ y ^ 2),
    sum_cantorWordsOfLen_scaled_cantorWordMean k (fun y ↦ y),
    Finset.sum_const, card_cantorWordsOfLen, nsmul_eq_mul]
  have hsum1 : (∑ m ∈ cantorCarlSet k, (m : ℝ)) = (6 : ℝ) ^ k := by
    have hnat : (∑ m ∈ cantorCarlSet k, m) = 6 ^ k := sum_cantorCarlSet k
    have hcast : ((∑ m ∈ cantorCarlSet k, m : ℕ) : ℝ) = ((6 ^ k : ℕ) : ℝ) := congrArg Nat.cast hnat
    simpa using hcast
  rw [hsum1, sum_sq_cantorCarlSet_real k,
    zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_one,
    show (6 : ℝ) ^ k = (2 : ℝ) ^ k * (3 : ℝ) ^ k by rw [← mul_pow]; norm_num,
    pow_succ (2 : ℝ) k, h4eq, h9eq]
  field_simp [h2pos.ne', h3pos.ne']; push_cast; ring

end DyadicDistortionFormula

end Papers.arxiv_2401_01958
