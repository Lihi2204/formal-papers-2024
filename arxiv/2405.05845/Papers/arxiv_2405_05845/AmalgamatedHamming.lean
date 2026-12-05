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

public import PaperLib.InformationTheory.Coding.AmalgamatedCovering
public import Papers.arxiv_2405_05845.AmalgamatedBridge
public import Papers.arxiv_2405_05845.CoefficientComplexity
public import Papers.arxiv_2405_05845.FpEquivalence
public import Papers.arxiv_2405_05845.TernaryRepetitionHamming

/-!
# Expanded Hamming Code, Amalgamations $\mathcal{C}_i$, and Section IV Comparisons

This module formalizes Section IV.4 (Proposition 2, and the
amalgamated family $\mathcal{C}_i$) and the concluding Section IV comparisons of Vinayak Ramkumar,
Netanel Raviv, and Itzhak Tamo, *"Non-Binary Covering Codes for Low-Access Computations"*,
`arXiv:2405.05845v1`:

1. **Expanded $[5, 3]_3$ ternary Hamming code (Proposition 2)**:
   `expandedHammingGenerator`, `expandedHammingCode` (via `Matrix.generatedBy`), cardinality $27$,
   covering radius $1$, last-coordinate norm $N^{(5)} = 5$, acceptability of `Fin.last 4`, and
   normality (`isNormalCode_expandedHammingCode`).
2. **Amalgamated ternary Hamming codes $\mathcal{C}_i \subseteq \mathbb{F}_3^{4+i}$**:
   `amalgamatedHammingGenerator`, `amalgamatedHammingCode`, generator-matrix linkage to
   `InformationTheory.amalgGeneratorMatrix` and `InformationTheory.amalgamatedDirectSumSubmodule`,
   identification `amalgamatedHammingCode_succ_eq_finAmalgamatedDirectSum`, cardinality $27$,
   covering-radius bound $1 + \lfloor 2i / 3 \rfloor$, $i = 1$ reduced size $12$ and feasible pair
   $(17/5, 2/5)$, and Erratum 3 for all $i \ge 2$ (`lowWeightSubcode_amalgamatedHammingCode`,
   `natCard_reducedCode_amalgamatedHammingCode` $= 13 \ne 12$, and repaired feasible pair
   $((i + 17) / (i + 4), (\lfloor 2i / 3 \rfloor + 2) / (i + 4))$).
3. **Section IV trade-off comparisons & Figure 1 consequences**:
   convexity along line segments (`convexCombo_isFeasiblePair_ternary`), transfer of all
   $\{0, 1, -1\}$-feasible pairs to any $3$-element arithmetic progression
   (`isFeasiblePair_three_ap_of_ternary`), $\{0, \dots, 8\}$ scaling from the $[4, 2]_3$ Hamming
   protocol giving $(2, 1)$ (`isFeasiblePair_rangeNineSet_hamming42`), and the complexity ratio
   $C_2(\{0, \dots, 8\}) = 2 C_3(\{0, \dots, 8\})$.

## Main declarations
* `Papers.arxiv_2405_05845.expandedHammingGenerator`,
  `Papers.arxiv_2405_05845.expandedHammingCode`,
  `Papers.arxiv_2405_05845.natCard_expandedHammingCode`,
  `Papers.arxiv_2405_05845.coveringRadius_expandedHammingCode`,
  `Papers.arxiv_2405_05845.coordCoveringNorm_expandedHammingCode_last`,
  `Papers.arxiv_2405_05845.isAcceptableCoord_expandedHammingCode_last`,
  `Papers.arxiv_2405_05845.isNormalCode_expandedHammingCode`
* `Papers.arxiv_2405_05845.amalgamatedHammingGenerator`,
  `Papers.arxiv_2405_05845.amalgamatedHammingCode`,
  `Papers.arxiv_2405_05845.isGeneratorMatrix_amalgGeneratorMatrix_expanded_rep`,
  `Papers.arxiv_2405_05845.amalgamatedHammingCode_succ_eq_finAmalgamatedDirectSum`,
  `Papers.arxiv_2405_05845.natCard_amalgamatedHammingCode`,
  `Papers.arxiv_2405_05845.coveringRadius_amalgamatedHammingCode_le`,
  `Papers.arxiv_2405_05845.natCard_reducedCode_amalgamatedHammingCode_one`,
  `Papers.arxiv_2405_05845.isFeasiblePair_amalgamatedHammingCode_one`,
  `Papers.arxiv_2405_05845.lowWeightSubcode_amalgamatedHammingCode`,
  `Papers.arxiv_2405_05845.natCard_reducedCode_amalgamatedHammingCode`,
  `Papers.arxiv_2405_05845.natCard_reducedCode_amalgamatedHammingCode_ne_twelve`,
  `Papers.arxiv_2405_05845.isFeasiblePair_amalgamatedHammingCode`
* `Papers.arxiv_2405_05845.convexCombo_isFeasiblePair_ternary`,
  `Papers.arxiv_2405_05845.isFeasiblePair_three_ap_of_ternary`,
  `Papers.arxiv_2405_05845.isFeasiblePair_rangeNineSet_hamming42`,
  `Papers.arxiv_2405_05845.pComplexity_two_rangeNineSet_eq_two_mul_three`

## Source correspondence
* `arXiv.tex` (`arXiv:2405.05845v1`):
  * Proposition 2 (`\label{prop:expanded_hamming}`, Section IV.4, lines 695–728):
    `expandedHammingGenerator`, `expandedHammingCode`, `natCard_expandedHammingCode`,
    `coveringRadius_expandedHammingCode`, `coordCoveringNorm_expandedHammingCode_last`,
    `isAcceptableCoord_expandedHammingCode_last`, `isNormalCode_expandedHammingCode`.
  * Section IV.4 — Amalgamated codes $\mathcal{C}_i$ (lines 730–738):
    `amalgamatedHammingGenerator`, `amalgamatedHammingCode`,
    `amalgamatedHammingCode_succ_eq_finAmalgamatedDirectSum`, `natCard_amalgamatedHammingCode`,
    `coveringRadius_amalgamatedHammingCode_le`, `natCard_reducedCode_amalgamatedHammingCode_one`,
    `isFeasiblePair_amalgamatedHammingCode_one`, `lowWeightSubcode_amalgamatedHammingCode`,
    `natCard_reducedCode_amalgamatedHammingCode`,
    `natCard_reducedCode_amalgamatedHammingCode_ne_twelve`, `isFeasiblePair_amalgamatedHammingCode`.
  * Section IV — Comparison with known results (lines 739–754, Figure 1):
    `convexCombo_isFeasiblePair_ternary`, `isFeasiblePair_three_ap_of_ternary`,
    `isFeasiblePair_rangeNineSet_hamming42`, `pComplexity_two_rangeNineSet_eq_two_mul_three`.

## Formalization Notes
* In Section IV.4 (`arXiv:2405.05845v1`, p. 4, line 738), for the amalgamated code $\mathcal{C}_i$
  of length $m = i + 4$ and size $27$, the paper states that $\tilde{c} = |\tilde{\mathcal{C}}_i|
  = 12$ and concludes $\{0, \pm 1\}$-feasibility of $((i + 16)/(i + 4), (\lfloor 2i/3 \rfloor +
  2)/(i + 4))$ for all $i \ge 1$. For $i = 1$ ($\mathcal{C}_1 = \mathrm{expandedHammingCode}$),
  the third generator row $(\bar{0}, \bar{0}, \bar{0}, \bar{0}, \bar{1})$ has Hamming weight $1$,
  so $|\mathcal{S}| = 3$ and indeed $|\tilde{\mathcal{C}}_1| = (27 - 3)/2 = 12$
  (`natCard_reducedCode_amalgamatedHammingCode_one`). However, for every $i \ge 2$, the third
  generator row $(\bar{0}, \bar{0}, \bar{0}, \bar{0}, \bar{1}^i)$ has Hamming weight $i \ge 2$, so
  $\mathcal{S} = \{0\}$ (`lowWeightSubcode_amalgamatedHammingCode`), yielding
  $|\tilde{\mathcal{C}}_i| = (27 - 1)/2 = 13 \ne 12$ (`natCard_reducedCode_amalgamatedHammingCode`,
  `natCard_reducedCode_amalgamatedHammingCode_ne_twelve`) and redundancy ratio
  $(m + |\tilde{\mathcal{C}}_i|)/m = (i + 17)/(i + 4)$ (`isFeasiblePair_amalgamatedHammingCode`).
-/

public section

open Filter Finset Function Matrix Set Topology

namespace Papers.arxiv_2405_05845

private lemma natCard_singleton_zero_fin {n : ℕ} :
    Nat.card ({0} : Set (Fin n → ZMod 3)) = 1 := by
  rw [Nat.card_coe_set_eq, Set.ncard_singleton]

private lemma sum_zmod_three_ite_ne_nat (x : ZMod 3) :
    (∑ a : ZMod 3, if x ≠ a then (1 : ℕ) else 0) = 2 := by
  fin_cases x <;> decide

/-! ### Section IV.4: Expanded $[5, 3]_3$ Hamming Code (Proposition 2) -/

section ExpandedHamming

/-- The $3 \times 5$ generator matrix
$G_{\mathrm{HE}} = \begin{pmatrix} 0 & 1 & 1 & 1 & 0 \\ 1 & 0 & 1 & 2 & 0 \\ 0 & 0 & 0 & 0 & 1
\end{pmatrix}$ of the expanded ternary Hamming code over $\mathbb{F}_3$. -/
def expandedHammingGenerator : Matrix (Fin 3) (Fin 5) (ZMod 3) :=
  Matrix.of ![![0, 1, 1, 1, 0], ![1, 0, 1, 2, 0], ![0, 0, 0, 0, 1]]

/-- The expanded ternary Hamming code realized via `TauCeti`'s canonical `Matrix.generatedBy`
linear code. -/
def expandedHammingCode : Set (Fin 5 → ZMod 3) :=
  (expandedHammingGenerator.generatedBy : Set (Fin 5 → ZMod 3))

/-- Definitional expansion of `expandedHammingCode`. -/
theorem expandedHammingCode_def :
    expandedHammingCode = (expandedHammingGenerator.generatedBy : Set (Fin 5 → ZMod 3)) := by rfl

@[simp, grind =]
theorem mem_expandedHammingCode {c : Fin 5 → ZMod 3} :
    c ∈ expandedHammingCode ↔ ∃ u : Fin 3 → ZMod 3, u ᵥ* expandedHammingGenerator = c :=
  Matrix.mem_generatedBy_iff

/-- The expanded ternary Hamming code is nonempty. -/
theorem nonempty_expandedHammingCode : expandedHammingCode.Nonempty :=
  ⟨0, expandedHammingGenerator.generatedBy.zero_mem⟩

private lemma vecMul_expandedHammingGenerator_eq_snoc (u : Fin 3 → ZMod 3) :
    u ᵥ* expandedHammingGenerator =
      Fin.snoc ((fun r : Fin 2 ↦ u ⟨r.val, by omega⟩) ᵥ* hamming42Generator) (u 2) := by
  ext j
  cases j using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    simp [expandedHammingGenerator, vecMul, dotProduct, Fin.sum_univ_three]
  | cast k =>
    rw [Fin.snoc_castSucc]
    fin_cases k <;>
      simp [expandedHammingGenerator, hamming42Generator_def, vecMul, dotProduct,
        Fin.sum_univ_three, Fin.sum_univ_two]

/-- A word $c \in \mathbb{F}_3^5$ belongs to `expandedHammingCode` if and only if its prefix
`Fin.init c` of length $4$ belongs to `hamming42Code`. -/
theorem mem_expandedHammingCode_iff_init {c : Fin 5 → ZMod 3} :
    c ∈ expandedHammingCode ↔ Fin.init c ∈ hamming42Code := by
  rw [mem_expandedHammingCode, mem_hamming42Code]
  constructor
  · rintro ⟨u, rfl⟩
    rw [vecMul_expandedHammingGenerator_eq_snoc, Fin.init_snoc]
    exact ⟨fun r : Fin 2 ↦ u ⟨r.val, by omega⟩, rfl⟩
  · rintro ⟨u', hu'⟩
    refine ⟨![u' 0, u' 1, c (Fin.last 4)], ?_⟩
    rw [vecMul_expandedHammingGenerator_eq_snoc]
    have hu'_eq : (fun r : Fin 2 ↦ (![u' 0, u' 1, c (Fin.last 4)] : Fin 3 → ZMod 3)
        ⟨r.val, by omega⟩) = u' := by
      ext r
      fin_cases r <;> rfl
    rw [hu'_eq, hu']
    exact Fin.snoc_init_self c

/-- Appending $a \in \mathbb{F}_3$ to $c \in \mathbb{F}_3^4$ produces a codeword of
`expandedHammingCode` if and only if $c \in \mathrm{hamming42Code}$. -/
@[simp]
theorem snoc_mem_expandedHammingCode_iff {c : Fin 4 → ZMod 3} {a : ZMod 3} :
    Fin.snoc c a ∈ expandedHammingCode ↔ c ∈ hamming42Code := by
  rw [mem_expandedHammingCode_iff_init, Fin.init_snoc]

/-- The encoding map $u \mapsto u G_{\mathrm{HE}}$ of the expanded ternary Hamming code is
injective. -/
theorem vecMul_expandedHammingGenerator_injective :
    Function.Injective (fun u : Fin 3 → ZMod 3 ↦ u ᵥ* expandedHammingGenerator) := by
  decide

/-- The expanded ternary Hamming code has cardinality $27$. -/
theorem natCard_expandedHammingCode : Nat.card expandedHammingCode = 27 := by
  have heq : expandedHammingCode =
      Set.range (fun u : Fin 3 → ZMod 3 ↦ u ᵥ* expandedHammingGenerator) := by
    ext c; simp [mem_expandedHammingCode]
  rw [heq, Nat.card_coe_set_eq,
    Set.ncard_range_of_injective vecMul_expandedHammingGenerator_injective,
    Nat.card_eq_fintype_card, Fintype.card_pi]
  simp

/-- For every $a \in \mathbb{F}_3$, the last-coordinate slice $\mathcal{C}_a^{(5)}$ of
`expandedHammingCode` is the image of `hamming42Code` under `c ↦ Fin.snoc c a`
($\mathcal{H} \times \{a\}$). -/
theorem coordSlice_expandedHammingCode_last (a : ZMod 3) :
    InformationTheory.coordSlice expandedHammingCode (Fin.last 4) a =
      (fun c : Fin 4 → ZMod 3 ↦ Fin.snoc c a) '' hamming42Code := by
  ext w
  simp only [InformationTheory.mem_coordSlice, Set.mem_image]
  constructor
  · rintro ⟨hw, hlast⟩
    refine ⟨Fin.init w, (mem_expandedHammingCode_iff_init.mp hw), ?_⟩
    rw [← hlast, Fin.snoc_init_self]
  · rintro ⟨c, hc, rfl⟩
    exact ⟨snoc_mem_expandedHammingCode_iff.mpr hc, by simp [Fin.snoc]⟩

/-- Every last-coordinate slice of `expandedHammingCode` is nonempty. -/
theorem nonempty_coordSlice_expandedHammingCode_last (a : ZMod 3) :
    (InformationTheory.coordSlice expandedHammingCode (Fin.last 4) a).Nonempty := by
  rw [coordSlice_expandedHammingCode_last]
  exact nonempty_hamming42Code.image _

private lemma hammingDist_snoc_four (u₁ u₂ : Fin 4 → ZMod 3) (z₁ z₂ : ZMod 3) :
    hammingDist (Fin.snoc u₁ z₁ : Fin 5 → ZMod 3) (Fin.snoc u₂ z₂ : Fin 5 → ZMod 3) =
      hammingDist u₁ u₂ + if z₁ ≠ z₂ then 1 else 0 := by
  have heq : ∀ x y : Fin 5 → ZMod 3,
      hammingDist x y = ∑ i : Fin 5, if x i ≠ y i then 1 else 0 :=
    fun x y ↦ Finset.card_filter (fun i ↦ x i ≠ y i) Finset.univ
  have heq4 : ∀ x y : Fin 4 → ZMod 3,
      hammingDist x y = ∑ i : Fin 4, if x i ≠ y i then 1 else 0 :=
    fun x y ↦ Finset.card_filter (fun i ↦ x i ≠ y i) Finset.univ
  rw [heq, heq4, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- For every word $w \in \mathbb{F}_3^5$ and $a \in \mathbb{F}_3$, the distance from $w$ to the
last-coordinate slice $\mathcal{C}_a^{(5)}$ of `expandedHammingCode` equals
$d_{\mathrm{H}}(\mathrm{init}(w), \mathcal{H}) + [w_5 \ne a]$. -/
theorem hammingDistInf_coordSlice_expandedHammingCode_last (w : Fin 5 → ZMod 3) (a : ZMod 3) :
    TauCeti.hammingDistInf w (InformationTheory.coordSlice expandedHammingCode (Fin.last 4) a) =
      TauCeti.hammingDistInf (Fin.init w) hamming42Code +
        if w (Fin.last 4) ≠ a then 1 else 0 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨c, hc, heq⟩ :=
      TauCeti.exists_mem_hammingDist_eq_hammingDistInf (Fin.init w) nonempty_hamming42Code
    rw [← heq]
    have hmem : (Fin.snoc c a : Fin 5 → ZMod 3) ∈
        InformationTheory.coordSlice expandedHammingCode (Fin.last 4) a := by
      rw [coordSlice_expandedHammingCode_last]
      exact ⟨c, hc, rfl⟩
    refine (TauCeti.hammingDistInf_le hmem).trans ?_
    have hdist : hammingDist w (Fin.snoc c a) =
        hammingDist (Fin.init w) c + if w (Fin.last 4) ≠ a then 1 else 0 := by
      have hw : w = Fin.snoc (Fin.init w) (w (Fin.last 4)) := (Fin.snoc_init_self w).symm
      conv_lhs => rw [hw]
      exact hammingDist_snoc_four (Fin.init w) c (w (Fin.last 4)) a
    rw [hdist]
  · obtain ⟨w', hw', heq⟩ :=
      TauCeti.exists_mem_hammingDist_eq_hammingDistInf w
        (nonempty_coordSlice_expandedHammingCode_last a)
    rw [← heq]
    rw [coordSlice_expandedHammingCode_last] at hw'
    rcases hw' with ⟨c, hc, rfl⟩
    have hdist : hammingDist w (Fin.snoc c a) =
        hammingDist (Fin.init w) c + if w (Fin.last 4) ≠ a then 1 else 0 := by
      have hw : w = Fin.snoc (Fin.init w) (w (Fin.last 4)) := (Fin.snoc_init_self w).symm
      conv_lhs => rw [hw]
      exact hammingDist_snoc_four (Fin.init w) c (w (Fin.last 4)) a
    rw [hdist]
    exact Nat.add_le_add_right (TauCeti.hammingDistInf_le hc) _

/-- **Proposition 2 (part 1)**: the expanded ternary Hamming code
has covering radius $1$. -/
@[simp]
theorem coveringRadius_expandedHammingCode :
    TauCeti.coveringRadius expandedHammingCode = 1 := by
  refine le_antisymm ?_ ?_
  · rw [TauCeti.coveringRadius_le_iff nonempty_expandedHammingCode]
    intro w
    obtain ⟨c, hc, hdist⟩ :=
      (TauCeti.hammingDistInf_le_iff nonempty_hamming42Code).mp
        (hammingDistInf_hamming42Code_le_one (Fin.init w))
    refine ⟨Fin.snoc c (w (Fin.last 4)), snoc_mem_expandedHammingCode_iff.mpr hc, ?_⟩
    rw [TauCeti.mem_hammingBall, hammingDist_comm]
    have hdist_eq : hammingDist w (Fin.snoc c (w (Fin.last 4))) =
        hammingDist (Fin.init w) c + if w (Fin.last 4) ≠ w (Fin.last 4) then 1 else 0 := by
      conv_lhs => rw [← Fin.snoc_init_self w]
      exact hammingDist_snoc_four (Fin.init w) c (w (Fin.last 4)) (w (Fin.last 4))
    rw [hdist_eq]
    simpa using hdist
  · let w₀ : Fin 5 → ZMod 3 := Fin.snoc (![1, 0, 0, 0] : Fin 4 → ZMod 3) 0
    have hnot : w₀ ∉ expandedHammingCode := by
      rw [snoc_mem_expandedHammingCode_iff]
      exact not_mem_hamming42Code_e0
    refine le_trans ?_
      (TauCeti.hammingDistInf_le_coveringRadius nonempty_expandedHammingCode w₀)
    obtain ⟨c, hc, heq⟩ :=
      TauCeti.exists_mem_hammingDist_eq_hammingDistInf w₀ nonempty_expandedHammingCode
    rw [← heq]
    have hne : w₀ ≠ c := fun h ↦ hnot (h ▸ hc)
    exact Nat.pos_of_ne_zero (hammingDist_ne_zero.mpr hne)

/-- The last coordinate (`Fin.last 4`) of the expanded ternary Hamming code has canonical
coordinate covering norm $N^{(5)} = 5$. -/
@[simp]
theorem coordCoveringNorm_expandedHammingCode_last :
    InformationTheory.coordCoveringNorm expandedHammingCode (Fin.last 4) = ((5 : ℕ) : ℕ∞) := by
  have hsum : ∀ w : Fin 5 → ZMod 3,
      (∑ a : ZMod 3,
        TauCeti.hammingDistInf w
          (InformationTheory.coordSlice expandedHammingCode (Fin.last 4) a)) =
        3 * TauCeti.hammingDistInf (Fin.init w) hamming42Code + 2 := by
    intro w
    simp_rw [hammingDistInf_coordSlice_expandedHammingCode_last]
    rw [Finset.sum_add_distrib, sum_zmod_three_ite_ne_nat]
    simp
  have hs : ∀ w : Fin 5 → ZMod 3, ∀ a : ZMod 3,
      InformationTheory.hammingDistInfENat w
          (InformationTheory.coordSlice expandedHammingCode (Fin.last 4) a) =
        (TauCeti.hammingDistInf w
          (InformationTheory.coordSlice expandedHammingCode (Fin.last 4) a) : ℕ∞) :=
    fun w a ↦ InformationTheory.hammingDistInfENat_of_nonempty w
      (nonempty_coordSlice_expandedHammingCode_last a)
  rw [InformationTheory.coordCoveringNorm_def]
  refine le_antisymm (iSup_le fun w ↦ ?_) ?_
  · simp_rw [hs w, ← Nat.cast_sum, hsum w, Nat.cast_le]
    have hle := hammingDistInf_hamming42Code_le_one (Fin.init w)
    omega
  · let w₀ : Fin 5 → ZMod 3 := Fin.snoc (![1, 0, 0, 0] : Fin 4 → ZMod 3) 0
    refine le_trans ?_ (le_iSup (fun w : Fin 5 → ZMod 3 ↦
      ∑ a : ZMod 3, InformationTheory.hammingDistInfENat w
        (InformationTheory.coordSlice expandedHammingCode (Fin.last 4) a)) w₀)
    simp_rw [hs w₀, ← Nat.cast_sum, hsum w₀, Nat.cast_le]
    dsimp [w₀]
    rw [Fin.init_snoc]
    have hnot : (![1, 0, 0, 0] : Fin 4 → ZMod 3) ∉ hamming42Code := not_mem_hamming42Code_e0
    obtain ⟨c, hc, heq⟩ :=
      TauCeti.exists_mem_hammingDist_eq_hammingDistInf (![1, 0, 0, 0] : Fin 4 → ZMod 3)
        nonempty_hamming42Code
    have hpos : 1 ≤ TauCeti.hammingDistInf (![1, 0, 0, 0] : Fin 4 → ZMod 3) hamming42Code := by
      rw [← heq]
      exact Nat.pos_of_ne_zero (hammingDist_ne_zero.mpr fun h ↦ hnot (h ▸ hc))
    omega

/-- **Proposition 2 (part 2)**: the last coordinate (`Fin.last 4`)
of the expanded ternary Hamming code is acceptable. -/
theorem isAcceptableCoord_expandedHammingCode_last :
    InformationTheory.IsAcceptableCoord expandedHammingCode (Fin.last 4) := by
  rw [InformationTheory.isAcceptableCoord_iff, coordCoveringNorm_expandedHammingCode_last,
    coveringRadius_expandedHammingCode, ZMod.card]
  exact ⟨nonempty_coordSlice_expandedHammingCode_last, by decide⟩

/-- **Proposition 2 (part 3)**: the expanded ternary Hamming code
is a normal covering code. -/
theorem isNormalCode_expandedHammingCode :
    InformationTheory.IsNormalCode expandedHammingCode :=
  InformationTheory.isNormalCode_iff.mpr ⟨Fin.last 4, isAcceptableCoord_expandedHammingCode_last⟩

end ExpandedHamming

/-! ### Section IV.4: Amalgamated Ternary Hamming Codes $\mathcal{C}_i$ and Erratum 3 -/

section AmalgamatedHamming

/-- The $3 \times (4 + i)$ generator matrix
$\begin{pmatrix} 0 & 1 & 1 & 1 & 0^i \\ 1 & 0 & 1 & 2 & 0^i \\ 0 & 0 & 0 & 0 & 1^i \end{pmatrix}$
of the amalgamated ternary Hamming code $\mathcal{C}_i$ over $\mathbb{F}_3$. -/
def amalgamatedHammingGenerator (i : ℕ) : Matrix (Fin 3) (Fin (4 + i)) (ZMod 3) :=
  Matrix.of fun r j ↦
    if h : j.val < 4 then
      if hr : r.val < 2 then hamming42Generator ⟨r.val, hr⟩ ⟨j.val, h⟩ else 0
    else
      if r = 2 then 1 else 0

/-- The amalgamated ternary Hamming code $\mathcal{C}_i \subseteq \mathbb{F}_3^{4 + i}$ realized
via `TauCeti`'s canonical `Matrix.generatedBy` linear code. -/
def amalgamatedHammingCode (i : ℕ) : Set (Fin (4 + i) → ZMod 3) :=
  ((amalgamatedHammingGenerator i).generatedBy : Set (Fin (4 + i) → ZMod 3))

/-- Definitional expansion of `amalgamatedHammingCode`. -/
theorem amalgamatedHammingCode_def (i : ℕ) :
    amalgamatedHammingCode i =
      ((amalgamatedHammingGenerator i).generatedBy : Set (Fin (4 + i) → ZMod 3)) := by rfl

@[simp, grind =]
theorem mem_amalgamatedHammingCode {i : ℕ} {c : Fin (4 + i) → ZMod 3} :
    c ∈ amalgamatedHammingCode i ↔
      ∃ u : Fin 3 → ZMod 3, u ᵥ* amalgamatedHammingGenerator i = c :=
  Matrix.mem_generatedBy_iff

/-- The amalgamated ternary Hamming code $\mathcal{C}_i$ is nonempty for every $i$. -/
theorem nonempty_amalgamatedHammingCode (i : ℕ) :
    (amalgamatedHammingCode i).Nonempty :=
  ⟨0, (amalgamatedHammingGenerator i).generatedBy.zero_mem⟩

/-- The amalgamated ternary Hamming code $\mathcal{C}_i$ is closed under negation. -/
theorem neg_mem_amalgamatedHammingCode {i : ℕ} {c : Fin (4 + i) → ZMod 3}
    (hc : c ∈ amalgamatedHammingCode i) : -c ∈ amalgamatedHammingCode i :=
  (amalgamatedHammingGenerator i).generatedBy.neg_mem hc

/-- At $i = 1$, `amalgamatedHammingGenerator 1` equals `expandedHammingGenerator`. -/
@[simp]
theorem amalgamatedHammingGenerator_one :
    amalgamatedHammingGenerator 1 = expandedHammingGenerator := by
  ext r j
  fin_cases r <;> fin_cases j <;>
    simp [amalgamatedHammingGenerator, expandedHammingGenerator, hamming42Generator_def]

/-- At $i = 1$, `amalgamatedHammingCode 1` equals `expandedHammingCode`. -/
@[simp]
theorem amalgamatedHammingCode_one :
    amalgamatedHammingCode 1 = expandedHammingCode := by
  rw [amalgamatedHammingCode_def, amalgamatedHammingGenerator_one, expandedHammingCode_def]

/-- Overlapping block generator matrix theorem applied to `expandedHammingGenerator` (pivot
coordinate `Fin.last 4`) and the $1 \times (i + 1)$ repetition generator matrix (pivot coordinate
`0`), showing that `InformationTheory.amalgGeneratorMatrix` generates their linear amalgamated
direct sum submodule. -/
theorem isGeneratorMatrix_amalgGeneratorMatrix_expanded_rep (i : ℕ) :
    (InformationTheory.amalgamatedDirectSumSubmodule expandedHammingGenerator.generatedBy
        (TauCeti.repetitionCode (ZMod 3) (Fin (i + 1))) (Fin.last 4) 0).IsGeneratorMatrix
      (InformationTheory.amalgGeneratorMatrix expandedHammingGenerator
        (Matrix.of fun (_ : Fin 1) (_ : Fin (i + 1)) ↦ (1 : ZMod 3)) (Fin.last 4) 0) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hrep : (Matrix.of fun (_ : Fin 1) (_ : Fin (i + 1)) ↦ (1 : ZMod 3)).generatedBy =
      TauCeti.repetitionCode (ZMod 3) (Fin (i + 1)) := by
    ext x
    rw [Matrix.mem_generatedBy_iff, TauCeti.mem_repetitionCode]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a 0, funext fun j ↦ by simp [vecMul, dotProduct]⟩
    · rintro ⟨a, rfl⟩
      exact ⟨fun _ ↦ a, funext fun j ↦ by simp [vecMul, dotProduct]⟩
  rw [← hrep]
  exact InformationTheory.isGeneratorMatrix_amalgGeneratorMatrix
    (fun r ↦ by fin_cases r <;> decide)
    (by decide)
    (by simp)
    (fun s ↦ s.elim0)

private lemma vecMul_amalgamatedHammingGenerator_lt {i : ℕ} (u : Fin 3 → ZMod 3)
    (j : Fin (4 + i)) (hj : j.val < 4) :
    (u ᵥ* amalgamatedHammingGenerator i) j =
      ((fun r : Fin 2 ↦ u ⟨r.val, by omega⟩) ᵥ* hamming42Generator) ⟨j.val, hj⟩ := by
  simp only [vecMul, dotProduct, amalgamatedHammingGenerator, Matrix.of_apply, hj, ↓reduceDIte,
    Fin.sum_univ_three, Fin.sum_univ_two]
  dsimp
  ring

private lemma vecMul_amalgamatedHammingGenerator_ge {i : ℕ} (u : Fin 3 → ZMod 3)
    (j : Fin (4 + i)) (hj : ¬ (j.val < 4)) :
    (u ᵥ* amalgamatedHammingGenerator i) j = u 2 := by
  simp only [vecMul, dotProduct, amalgamatedHammingGenerator, Matrix.of_apply, hj, ↓reduceDIte,
    Fin.sum_univ_three]
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  simp [h02, h12]

private lemma vecMul_amalgamatedHammingGenerator_succ_eq_finAmalgamatedWord {i : ℕ}
    (u : Fin 3 → ZMod 3) :
    u ᵥ* amalgamatedHammingGenerator (i + 1) =
      finAmalgamatedWord ((fun r : Fin 2 ↦ u ⟨r.val, by omega⟩) ᵥ* hamming42Generator) (u 2)
        (fun _ : Fin i ↦ u 2) := by
  ext j
  rw [finAmalgamatedWord_def]
  split_ifs with h1 h2
  · exact vecMul_amalgamatedHammingGenerator_lt u j h1
  · exact vecMul_amalgamatedHammingGenerator_ge u j h1
  · exact vecMul_amalgamatedHammingGenerator_ge u j h1

/-- For every $i \in \mathbb{N}$, the amalgamated code $\mathcal{C}_{i + 1}$ coincides with the
`Fin`-indexed amalgamated direct sum `finAmalgamatedDirectSum` of `expandedHammingCode` and
`ternaryRepetitionCode (i + 1)`. -/
theorem amalgamatedHammingCode_succ_eq_finAmalgamatedDirectSum (i : ℕ) :
    amalgamatedHammingCode (i + 1) =
      finAmalgamatedDirectSum expandedHammingCode (ternaryRepetitionCode (i + 1)) := by
  ext w
  rw [mem_amalgamatedHammingCode, mem_finAmalgamatedDirectSum]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨(fun r : Fin 2 ↦ u ⟨r.val, by omega⟩) ᵥ* hamming42Generator, u 2,
      fun _ : Fin i ↦ u 2, ?_, ?_,
      vecMul_amalgamatedHammingGenerator_succ_eq_finAmalgamatedWord u⟩
    · rw [snoc_mem_expandedHammingCode_iff, mem_hamming42Code]
      exact ⟨fun r : Fin 2 ↦ u ⟨r.val, by omega⟩, rfl⟩
    · rw [mem_ternaryRepetitionCode]
      refine ⟨u 2, ?_⟩
      ext k
      cases k using Fin.cases <;> rfl
  · rintro ⟨u₀, z, v, hu₀, hv_mem, rfl⟩
    rw [snoc_mem_expandedHammingCode_iff, mem_hamming42Code] at hu₀
    rw [mem_ternaryRepetitionCode] at hv_mem
    rcases hu₀ with ⟨u', rfl⟩
    rcases hv_mem with ⟨a, ha⟩
    have haz : a = z := by
      have h0 := congrFun ha 0
      simpa using h0
    subst haz
    have hv : v = fun _ : Fin i ↦ a := by
      ext k
      have hk := (congrFun ha k.succ).symm
      simpa using hk
    subst hv
    refine ⟨![u' 0, u' 1, a], ?_⟩
    rw [vecMul_amalgamatedHammingGenerator_succ_eq_finAmalgamatedWord]
    have hu' : (fun r : Fin 2 ↦ (![u' 0, u' 1, a] : Fin 3 → ZMod 3) ⟨r.val, by omega⟩) = u' := by
      ext r
      fin_cases r <;> rfl
    rw [hu']
    rfl

/-- For every positive $i > 0$, the encoding map $u \mapsto u G_i$ of `amalgamatedHammingCode i` is
injective. -/
theorem vecMul_amalgamatedHammingGenerator_injective {i : ℕ} (hi : 0 < i) :
    Function.Injective (fun u : Fin 3 → ZMod 3 ↦ u ᵥ* amalgamatedHammingGenerator i) := by
  intro u₁ u₂ h
  dsimp at h
  have hpre : (fun r : Fin 2 ↦ u₁ ⟨r.val, by omega⟩) ᵥ* hamming42Generator =
      (fun r : Fin 2 ↦ u₂ ⟨r.val, by omega⟩) ᵥ* hamming42Generator := by
    ext j
    have hj := congrFun h ⟨j.val, by omega⟩
    rwa [vecMul_amalgamatedHammingGenerator_lt u₁ ⟨j.val, by omega⟩ j.isLt,
      vecMul_amalgamatedHammingGenerator_lt u₂ ⟨j.val, by omega⟩ j.isLt] at hj
  have hu01 := vecMul_hamming42Generator_injective hpre
  have hu2 : u₁ 2 = u₂ 2 := by
    have h4 := congrFun h ⟨4, by omega⟩
    have hnotlt : ¬ ((⟨4, by omega⟩ : Fin (4 + i)).val < 4) := by simp
    rwa [vecMul_amalgamatedHammingGenerator_ge u₁ ⟨4, by omega⟩ hnotlt,
      vecMul_amalgamatedHammingGenerator_ge u₂ ⟨4, by omega⟩ hnotlt] at h4
  ext r
  fin_cases r
  · exact congrFun hu01 0
  · exact congrFun hu01 1
  · exact hu2

/-- For every positive $i > 0$, the amalgamated ternary Hamming code $\mathcal{C}_i$ has cardinality
$27$. -/
theorem natCard_amalgamatedHammingCode {i : ℕ} (hi : 0 < i) :
    Nat.card (amalgamatedHammingCode i) = 27 := by
  have heq : amalgamatedHammingCode i =
      Set.range (fun u : Fin 3 → ZMod 3 ↦ u ᵥ* amalgamatedHammingGenerator i) := by
    ext c; simp [mem_amalgamatedHammingCode]
  rw [heq, Nat.card_coe_set_eq,
    Set.ncard_range_of_injective (vecMul_amalgamatedHammingGenerator_injective hi),
    Nat.card_eq_fintype_card, Fintype.card_pi]
  simp

/-- For every positive $i > 0$, the amalgamated ternary Hamming code $\mathcal{C}_i$ has covering
radius at most $1 + \lfloor 2i / 3 \rfloor$. -/
theorem coveringRadius_amalgamatedHammingCode_le {i : ℕ} (hi : 0 < i) :
    TauCeti.coveringRadius (amalgamatedHammingCode i) ≤ 1 + 2 * i / 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  rw [amalgamatedHammingCode_succ_eq_finAmalgamatedDirectSum]
  refine (coveringRadius_finAmalgamatedDirectSum_le
    isAcceptableCoord_expandedHammingCode_last
    (isAcceptableCoord_ternaryRepetitionCode (0 : Fin (m + 1)))).trans ?_
  rw [coveringRadius_expandedHammingCode, coveringRadius_ternaryRepetitionCode]

private lemma hammingNorm_vecMul_amalgamatedHammingGenerator {i : ℕ} (u : Fin 3 → ZMod 3) :
    hammingNorm (u ᵥ* amalgamatedHammingGenerator i) =
      hammingNorm ((fun r : Fin 2 ↦ u ⟨r.val, by omega⟩) ᵥ* hamming42Generator) +
        if u 2 ≠ 0 then i else 0 := by
  have hnorm : ∀ {n : ℕ} (x : Fin n → ZMod 3),
      hammingNorm x = ∑ j : Fin n, if x j ≠ 0 then 1 else 0 :=
    fun x ↦ Finset.card_filter (fun j ↦ x j ≠ 0) Finset.univ
  rw [hnorm (u ᵥ* amalgamatedHammingGenerator i),
    hnorm ((fun r : Fin 2 ↦ u ⟨r.val, by omega⟩) ᵥ* hamming42Generator)]
  have hadd : (∑ j : Fin (4 + i),
      if (u ᵥ* amalgamatedHammingGenerator i) j ≠ 0 then (1 : ℕ) else 0) =
    (∑ j : Fin 4,
      if (u ᵥ* amalgamatedHammingGenerator i) (Fin.castAdd i j) ≠ 0 then (1 : ℕ) else 0) +
    (∑ k : Fin i,
      if (u ᵥ* amalgamatedHammingGenerator i) (Fin.natAdd 4 k) ≠ 0 then (1 : ℕ) else 0) :=
    Fin.sum_univ_add _
  rw [hadd]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) ?_
  · have hj : (Fin.castAdd i j).val < 4 := by simp
    rw [vecMul_amalgamatedHammingGenerator_lt u (Fin.castAdd i j) hj]
    rfl
  · have htail : ∀ k : Fin i,
        (if (u ᵥ* amalgamatedHammingGenerator i) (Fin.natAdd 4 k) ≠ 0 then (1 : ℕ) else 0) =
          if u 2 ≠ 0 then 1 else 0 := by
      intro k
      rw [vecMul_amalgamatedHammingGenerator_ge u (Fin.natAdd 4 k) (by simp)]
    simp_rw [htail]
    simp [Finset.sum_const]

/-- At $i = 1$, the low-weight subcode of $\mathcal{C}_1 = \mathrm{expandedHammingCode}$ consists of
the $3$ multiples of the fifth basis vector $(\bar{0}, \bar{0}, \bar{0}, \bar{0}, \bar{1})$ and has
cardinality $3$. -/
theorem natCard_lowWeightSubcode_amalgamatedHammingCode_one :
    Nat.card (lowWeightSubcode (amalgamatedHammingCode 1)) = 3 := by
  have heq : lowWeightSubcode (amalgamatedHammingCode 1) =
      Set.range
        (fun a : ZMod 3 ↦ (![0, 0, a] : Fin 3 → ZMod 3) ᵥ* amalgamatedHammingGenerator 1) := by
    ext c
    simp only [mem_lowWeightSubcode, mem_amalgamatedHammingCode, Set.mem_range]
    constructor
    · rintro ⟨⟨u, rfl⟩, hle⟩
      rw [hammingNorm_vecMul_amalgamatedHammingGenerator] at hle
      have h0 : (fun r : Fin 2 ↦ u ⟨r.val, by omega⟩) ᵥ* hamming42Generator = 0 := by
        have hmem : (fun r : Fin 2 ↦ u ⟨r.val, by omega⟩) ᵥ* hamming42Generator ∈
            lowWeightSubcode hamming42Code :=
          mem_lowWeightSubcode.mpr ⟨mem_hamming42Code.mpr ⟨_, rfl⟩, by omega⟩
        rwa [lowWeightSubcode_hamming42Code, Set.mem_singleton_iff] at hmem
      have hu01 : (fun r : Fin 2 ↦ u ⟨r.val, by omega⟩) = 0 :=
        vecMul_hamming42Generator_injective (by simpa using h0)
      have hu : u = ![0, 0, u 2] := by
        ext r
        fin_cases r
        · exact congrFun hu01 0
        · exact congrFun hu01 1
        · rfl
      exact ⟨u 2, by rw [← hu]⟩
    · rintro ⟨a, rfl⟩
      refine ⟨⟨![0, 0, a], rfl⟩, ?_⟩
      rw [hammingNorm_vecMul_amalgamatedHammingGenerator]
      have h0 : (fun r : Fin 2 ↦ (![0, 0, a] : Fin 3 → ZMod 3) ⟨r.val, by omega⟩) = 0 := by
        ext r
        fin_cases r <;> rfl
      rw [h0]
      split_ifs <;> simp
  have hinj : Function.Injective
      (fun a : ZMod 3 ↦ (![0, 0, a] : Fin 3 → ZMod 3) ᵥ* amalgamatedHammingGenerator 1) := by
    intro a₁ a₂ h
    have h1 := vecMul_amalgamatedHammingGenerator_injective Nat.zero_lt_one h
    exact congrFun h1 2
  rw [heq, Nat.card_coe_set_eq, Set.ncard_range_of_injective hinj, Nat.card_zmod]

/-- At $i = 1$, the reduced code of $\mathcal{C}_1 = \mathrm{expandedHammingCode}$ has cardinality
$12$. -/
theorem natCard_reducedCode_amalgamatedHammingCode_one :
    Nat.card (reducedCode (amalgamatedHammingCode 1)) = 12 := by
  have h := two_mul_natCard_reducedCode_of_neg_mem (p := 3) (m := 5) (by decide)
    (C := amalgamatedHammingCode 1) (fun _ ↦ neg_mem_amalgamatedHammingCode)
  rw [natCard_amalgamatedHammingCode Nat.zero_lt_one,
    natCard_lowWeightSubcode_amalgamatedHammingCode_one] at h
  omega

/-- At $i = 1$, applying Theorem 2 to $\mathcal{C}_1$ yields the $\mathcal{A}_3$-feasible pair
$(17/5, 2/5)$. -/
theorem isFeasiblePair_amalgamatedHammingCode_one_coeffSetFp :
    IsFeasiblePair (coeffSetFp 3) (17 / 5) (2 / 5) := by
  have hfeas := isFeasiblePair_coeffSetFp_of_isReducedCode Nat.prime_three (by decide) (m := 5)
    (r := 1) (by decide) (nonempty_amalgamatedHammingCode 1)
    (coveringRadius_amalgamatedHammingCode_le Nat.zero_lt_one)
    (isReducedCode_reducedCode (by decide) (amalgamatedHammingCode 1))
  rw [natCard_reducedCode_amalgamatedHammingCode_one] at hfeas
  norm_num at hfeas
  exact hfeas

/-- At $i = 1$, applying Corollary 1 to $\mathcal{C}_1$ yields the $\{0, 1, -1\}$-feasible pair
$(17/5, 2/5) = ((1 + 16)/(1 + 4), (\lfloor 2/3 \rfloor + 2)/(1 + 4))$. -/
theorem isFeasiblePair_amalgamatedHammingCode_one :
    IsFeasiblePair ({0, 1, -1} : Set ℝ) (17 / 5) (2 / 5) := by
  rw [← coeffSetFp_three]
  exact isFeasiblePair_amalgamatedHammingCode_one_coeffSetFp

/-- **Erratum 3**: for every $i \ge 2$, the third row $(\bar{0}, \bar{0}, \bar{0}, \bar{0},
\bar{1}^i)$ of `amalgamatedHammingGenerator i` has Hamming weight $i \ge 2$, so the only codeword
of `amalgamatedHammingCode i` of Hamming weight at most $1$ is the zero codeword. -/
@[simp]
theorem lowWeightSubcode_amalgamatedHammingCode {i : ℕ} (hi : 2 ≤ i) :
    lowWeightSubcode (amalgamatedHammingCode i) = {0} := by
  ext c
  simp only [mem_lowWeightSubcode, mem_amalgamatedHammingCode, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨u, rfl⟩, hle⟩
    rw [hammingNorm_vecMul_amalgamatedHammingGenerator] at hle
    have h0 : (fun r : Fin 2 ↦ u ⟨r.val, by omega⟩) ᵥ* hamming42Generator = 0 := by
      have hmem : (fun r : Fin 2 ↦ u ⟨r.val, by omega⟩) ᵥ* hamming42Generator ∈
          lowWeightSubcode hamming42Code :=
        mem_lowWeightSubcode.mpr ⟨mem_hamming42Code.mpr ⟨_, rfl⟩, by omega⟩
      rwa [lowWeightSubcode_hamming42Code, Set.mem_singleton_iff] at hmem
    have hu01 : (fun r : Fin 2 ↦ u ⟨r.val, by omega⟩) = 0 :=
      vecMul_hamming42Generator_injective (by simpa using h0)
    have hu2 : u 2 = 0 := by
      by_contra hne
      simp [hne] at hle
      omega
    have hu : u = 0 := by
      ext r
      fin_cases r
      · exact congrFun hu01 0
      · exact congrFun hu01 1
      · exact hu2
    simp [hu]
  · rintro rfl
    exact ⟨⟨0, by simp⟩, by simp⟩

/-- **Erratum 3**: for every $i \ge 2$, the reduced code $\tilde{\mathcal{C}}_i$ of
`amalgamatedHammingCode i` has cardinality $(27 - 1) / 2 = 13$. -/
theorem natCard_reducedCode_amalgamatedHammingCode {i : ℕ} (hi : 2 ≤ i) :
    Nat.card (reducedCode (amalgamatedHammingCode i)) = 13 := by
  have h := two_mul_natCard_reducedCode_of_neg_mem (p := 3) (m := 4 + i) (by decide)
    (C := amalgamatedHammingCode i) (fun _ ↦ neg_mem_amalgamatedHammingCode)
  have hlow : Nat.card (lowWeightSubcode (amalgamatedHammingCode i)) = 1 := by
    rw [lowWeightSubcode_amalgamatedHammingCode hi, natCard_singleton_zero_fin]
  rw [natCard_amalgamatedHammingCode (by omega), hlow] at h
  omega

/-- **Erratum 3**: for every $i \ge 2$, the reduced code $\tilde{\mathcal{C}}_i$ of
`amalgamatedHammingCode i` has cardinality $13 \ne 12$. -/
theorem natCard_reducedCode_amalgamatedHammingCode_ne_twelve {i : ℕ} (hi : 2 ≤ i) :
    Nat.card (reducedCode (amalgamatedHammingCode i)) ≠ 12 := by
  rw [natCard_reducedCode_amalgamatedHammingCode hi]
  decide

/-- For every $i \ge 2$, applying Theorem 2 to the amalgamated code $\mathcal{C}_i$ yields the
$\mathcal{A}_3$-feasible pair $((i + 17) / (i + 4), (\lfloor 2i / 3 \rfloor + 2) / (i + 4))$. -/
theorem isFeasiblePair_amalgamatedHammingCode_coeffSetFp {i : ℕ} (hi : 2 ≤ i) :
    IsFeasiblePair (coeffSetFp 3) (((i : ℝ) + 17) / ((i : ℝ) + 4))
      ((((2 * i / 3 : ℕ) : ℝ) + 2) / ((i : ℝ) + 4)) := by
  have hfeas := isFeasiblePair_coeffSetFp_of_isReducedCode Nat.prime_three (by decide)
    (m := 4 + i) (r := 1 + 2 * i / 3) (by omega)
    (nonempty_amalgamatedHammingCode i)
    (coveringRadius_amalgamatedHammingCode_le (by omega))
    (isReducedCode_reducedCode (by decide) (amalgamatedHammingCode i))
  rw [natCard_reducedCode_amalgamatedHammingCode hi] at hfeas
  have hα : (((4 + i : ℕ) : ℝ) + ((13 : ℕ) : ℝ)) / ((4 + i : ℕ) : ℝ) =
      ((i : ℝ) + 17) / ((i : ℝ) + 4) := by
    push_cast
    ring
  have hβ : (((1 + 2 * i / 3 : ℕ) : ℝ) + 1) / ((4 + i : ℕ) : ℝ) =
      (((2 * i / 3 : ℕ) : ℝ) + 2) / ((i : ℝ) + 4) := by
    push_cast
    ring
  rwa [hα, hβ] at hfeas

/-- **Erratum 3 (repaired pair for $i \ge 2$)**: applying Corollary 1 to the amalgamated code
$\mathcal{C}_i$ yields the $\{0, 1, -1\}$-feasible pair
$((i + 17) / (i + 4), (\lfloor 2i / 3 \rfloor + 2) / (i + 4))$. -/
theorem isFeasiblePair_amalgamatedHammingCode {i : ℕ} (hi : 2 ≤ i) :
    IsFeasiblePair ({0, 1, -1} : Set ℝ) (((i : ℝ) + 17) / ((i : ℝ) + 4))
      ((((2 * i / 3 : ℕ) : ℝ) + 2) / ((i : ℝ) + 4)) := by
  rw [← coeffSetFp_three]
  exact isFeasiblePair_amalgamatedHammingCode_coeffSetFp hi

end AmalgamatedHamming

/-! ### Section IV: Concluding Trade-Off Comparisons and Three-Element / Nine-Element Corollaries -/

section Comparisons

/-- Points on the line segment joining any two $\{0, 1, -1\}$-feasible pairs are
$\{0, 1, -1\}$-feasible (`arXiv.tex`, Section IV, line 740). -/
theorem convexCombo_isFeasiblePair_ternary {α₁ β₁ α₂ β₂ t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h₁ : IsFeasiblePair ({0, 1, -1} : Set ℝ) α₁ β₁)
    (h₂ : IsFeasiblePair ({0, 1, -1} : Set ℝ) α₂ β₂) :
    IsFeasiblePair ({0, 1, -1} : Set ℝ) ((1 - t) * α₁ + t * α₂) ((1 - t) * β₁ + t * β₂) :=
  h₁.convexCombo ht0 ht1 h₂

/-- By Proposition 1, every $\{0, 1, -1\}$-feasible pair (in particular all Section IV pairs) is
feasible for every $3$-element arithmetic progression $\{a, b, c\}$ with $a \ne b$ and
$b - a = c - b$ (`arXiv.tex`, Section IV, line 741). -/
theorem isFeasiblePair_three_ap_of_ternary {a b c α β : ℝ} (hab : a ≠ b) (hbc : b - a = c - b)
    (hfeas : IsFeasiblePair ({0, 1, -1} : Set ℝ) α β) :
    IsFeasiblePair ({a, b, c} : Set ℝ) α β :=
  (isFeasiblePair_three_ap_iff_ternary hab hbc α β).mpr hfeas

/-- Combining Theorem 3 (`C_3({0, ..., 8}) = 2`) with the $[4, 2]_3$ Hamming feasible pair
$(2, 1/2)$ yields the $\{0, 1, 2, 3, 4, 5, 6, 7, 8\}$-feasible pair $(2, 1)$
(`arXiv.tex`, Section IV, line 753). -/
theorem isFeasiblePair_rangeNineSet_hamming42 :
    IsFeasiblePair rangeNineSet 2 1 := by
  have h := isFeasiblePair_rangeNineSet_of_ternary isFeasiblePair_hamming42Code
  norm_num at h
  exact h

/-- Comparison of complexity overhead on $\{0, \dots, 8\}$ (`arXiv.tex`, Section IV, line 753):
$C_2(\{0, \dots, 8\}) = 2 C_3(\{0, \dots, 8\})$ ($4 = 2 \cdot 2$). -/
theorem pComplexity_two_rangeNineSet_eq_two_mul_three :
    pComplexity 2 rangeNineSet = 2 * pComplexity 3 rangeNineSet := by
  rw [pComplexity_two_rangeNineSet, pComplexity_three_rangeNineSet]

end Comparisons

end Papers.arxiv_2405_05845
