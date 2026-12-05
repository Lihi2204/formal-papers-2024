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
public import Papers.arxiv_2405_05845.CoveringSchemes
public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import TauCeti.InformationTheory.Coding.Matrix

/-!
# Ternary Entire-Space, Repetition, and $[4, 2]_3$ Hamming Covering Codes

This module formalizes Example 1 and Sections IV.1–IV.3 of Vinayak
Ramkumar, Netanel Raviv, and Itzhak Tamo, *"Non-Binary Covering Codes for Low-Access
Computations"*, `arXiv:2405.05845v1`, reusing canonical `TauCeti.repetitionCode`,
`Matrix.generatedBy`, `TauCeti.coveringRadius`, and `InformationTheory.IsNormalCode`:

1. **Section IV.1 — Entire ternary space $\mathcal{C} = \mathbb{F}_3^i$**:
   `ternaryEntireCode`, cardinality $3^i$, covering radius $0$, low-weight subcode size $2i + 1$,
   reduced code size $(3^i - (2i + 1)) / 2$, $\{0, 1, -1\}$-feasibility of
   $((3^i - 1) / (2i), 1 / i)$, and the concrete case $i = 3$ giving $(13/3, 1/3)$.
2. **Section IV.2 — Ternary repetition code `TauCeti.repetitionCode (ZMod 3) (Fin i)`**:
   `ternaryRepetitionCode`, equality with the submodule span of $\bar{1}$, cardinality $3$, covering
   radius $\lfloor 2i / 3 \rfloor$, coordinate covering norm $2i$, acceptability and normality,
   reduced code size $1$ for $i \ge 2$ (with Erratum 2 at $i = 1$, where $|\tilde{\mathcal{C}}| =
   0 \ne 1$), $\{0, 1, -1\}$-feasibility of $((i + 1) / i, (1 + \lfloor 2i / 3 \rfloor) / i)$ for
   all $i \ge 1$, and asymptotic $\{0, 1, -1\}$-feasibility of $(1, 2/3)$.
3. **Example 1 & Section IV.3 — $[4, 2]_3$ Hamming code (`hamming42Generator.generatedBy`)**:
   explicit $9$-word enumeration, $\mathcal{S} = \{0\}$, $|\mathcal{C} \setminus \mathcal{S}| = 8$,
   $|\tilde{\mathcal{C}}| = 4$, covering radius $1$, comparison of $(13/4, 1/2)$ vs. $(2, 1/2)$, and
   non-normality ($N^{(j)} = 6 > 5$ for all $j \in \mathrm{Fin}\ 4$).

## Main declarations
* `Papers.arxiv_2405_05845.ternaryEntireCode`,
  `Papers.arxiv_2405_05845.natCard_ternaryEntireCode`,
  `Papers.arxiv_2405_05845.coveringRadius_ternaryEntireCode`,
  `Papers.arxiv_2405_05845.natCard_lowWeightSubcode_ternaryEntireCode`,
  `Papers.arxiv_2405_05845.natCard_reducedCode_ternaryEntireCode`,
  `Papers.arxiv_2405_05845.isFeasiblePair_ternaryEntireCode`,
  `Papers.arxiv_2405_05845.isFeasiblePair_ternaryEntireCode_three`
* `Papers.arxiv_2405_05845.ternaryRepetitionCode`,
  `Papers.arxiv_2405_05845.ternaryRepetitionCode_eq_span`,
  `Papers.arxiv_2405_05845.natCard_ternaryRepetitionCode`,
  `Papers.arxiv_2405_05845.coveringRadius_ternaryRepetitionCode`,
  `Papers.arxiv_2405_05845.coordCoveringNorm_ternaryRepetitionCode`,
  `Papers.arxiv_2405_05845.isAcceptableCoord_ternaryRepetitionCode`,
  `Papers.arxiv_2405_05845.isNormalCode_ternaryRepetitionCode`,
  `Papers.arxiv_2405_05845.natCard_reducedCode_ternaryRepetitionCode`,
  `Papers.arxiv_2405_05845.natCard_reducedCode_ternaryRepetitionCode_one`,
  `Papers.arxiv_2405_05845.natCard_reducedCode_ternaryRepetitionCode_one_ne_one`,
  `Papers.arxiv_2405_05845.isFeasiblePair_ternaryRepetitionCode`,
  `Papers.arxiv_2405_05845.isFeasiblePair_ternaryRepetitionCode_limit`
* `Papers.arxiv_2405_05845.hamming42Generator`,
  `Papers.arxiv_2405_05845.hamming42Code`,
  `Papers.arxiv_2405_05845.hamming42Code_eq_explicit`,
  `Papers.arxiv_2405_05845.natCard_hamming42Code`,
  `Papers.arxiv_2405_05845.lowWeightSubcode_hamming42Code`,
  `Papers.arxiv_2405_05845.natCard_sdiff_lowWeightSubcode_hamming42Code`,
  `Papers.arxiv_2405_05845.natCard_reducedCode_hamming42Code`,
  `Papers.arxiv_2405_05845.coveringRadius_hamming42Code`,
  `Papers.arxiv_2405_05845.isFeasiblePair_hamming42Code_general`,
  `Papers.arxiv_2405_05845.isFeasiblePair_hamming42Code`,
  `Papers.arxiv_2405_05845.coordCoveringNorm_hamming42Code`,
  `Papers.arxiv_2405_05845.not_isAcceptableCoord_hamming42Code`,
  `Papers.arxiv_2405_05845.not_isNormalCode_hamming42Code`

## Source correspondence
* `arXiv.tex` (`arXiv:2405.05845v1`):
  * Example 1 (`\label{example:hamming}`, lines 510–523, 560) and Section IV.3 (lines 681–694):
    `hamming42Generator`, `hamming42Code`, `hamming42Code_eq_explicit`, `natCard_hamming42Code`,
    `lowWeightSubcode_hamming42Code`, `natCard_sdiff_lowWeightSubcode_hamming42Code`,
    `natCard_reducedCode_hamming42Code`, `coveringRadius_hamming42Code`,
    `isFeasiblePair_hamming42Code_general`, `isFeasiblePair_hamming42Code`,
    `coordCoveringNorm_hamming42Code`, `not_isAcceptableCoord_hamming42Code`,
    `not_isNormalCode_hamming42Code`.
  * Section IV.1 — Entire space (lines 674–675): `ternaryEntireCode`,
    `natCard_ternaryEntireCode`, `coveringRadius_ternaryEntireCode`,
    `natCard_lowWeightSubcode_ternaryEntireCode`, `natCard_reducedCode_ternaryEntireCode`,
    `isFeasiblePair_ternaryEntireCode`, `isFeasiblePair_ternaryEntireCode_three`.
  * Section IV.2 — Repetition code (lines 677–679, 730): `ternaryRepetitionCode`,
    `ternaryRepetitionCode_eq_span`, `natCard_ternaryRepetitionCode`,
    `coveringRadius_ternaryRepetitionCode`, `coordCoveringNorm_ternaryRepetitionCode`,
    `isAcceptableCoord_ternaryRepetitionCode`, `isNormalCode_ternaryRepetitionCode`,
    `natCard_reducedCode_ternaryRepetitionCode`,
    `natCard_reducedCode_ternaryRepetitionCode_one_ne_one`,
    `isFeasiblePair_ternaryRepetitionCode`, `isFeasiblePair_ternaryRepetitionCode_limit`.

## Formalization Notes
* In Section IV.2 (`arXiv:2405.05845v1`, p. 4, line 678), for the ternary repetition code
  $\mathcal{C} = \mathrm{span}_{\mathbb{F}_3}\{\bar{1}\} \subseteq \mathbb{F}_3^i$, the paper
  states $\tilde{c} = 1$ for $i \ge 1$. For $i \ge 2$, the two nonzero constant codewords have
  Hamming weight $i \ge 2$, so $|\tilde{\mathcal{C}}| = 1$
  (`natCard_reducedCode_ternaryRepetitionCode`). At $i = 1$, every codeword in $\mathbb{F}_3^1$ has
  Hamming weight at most $1$, so $|\tilde{\mathcal{C}}| = 0 \ne 1$
  (`natCard_reducedCode_ternaryRepetitionCode_one`,
  `natCard_reducedCode_ternaryRepetitionCode_one_ne_one`); the pair
  $((1 + 1)/1, (1 + 0)/1) = (2, 1)$ at $i = 1$ remains $\{0, 1, -1\}$-feasible by padding the
  $1$-node identity protocol with an unused storage node (`isFeasiblePair_ternaryRepetitionCode`).
-/

public section

open Filter Finset Function Matrix Set Topology

namespace Papers.arxiv_2405_05845

private lemma natCard_singleton_zero {n : ℕ} :
    Nat.card ({0} : Set (Fin n → ZMod 3)) = 1 := by
  rw [Nat.card_coe_set_eq, Set.ncard_singleton]

private lemma sum_zmod_three_ite_ne (x : ZMod 3) :
    (∑ a : ZMod 3, if x ≠ a then (1 : ℕ) else 0) = 2 := by
  fin_cases x <;> decide

private lemma sum_zmod_three_fun {M : Type*} [AddCommMonoid M] (f : ZMod 3 → M) :
    (∑ z : ZMod 3, f z) = f 0 + f 1 + f 2 := by
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [huniv]
  simp only [Finset.sum_insert (by decide : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3))),
    Finset.sum_insert (by decide : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3))),
    Finset.sum_singleton]
  exact (add_assoc _ _ _).symm

/-! ### Section IV.1: Entire Ternary Space $\mathcal{C} = \mathbb{F}_3^i$ -/

section EntireSpace

/-- The entire ternary word space $\mathcal{C} = \mathbb{F}_3^i$ viewed as a covering code of
length $i$. -/
def ternaryEntireCode (i : ℕ) : Set (Fin i → ZMod 3) := Set.univ

/-- Definitional expansion of `ternaryEntireCode`. -/
theorem ternaryEntireCode_def (i : ℕ) :
    ternaryEntireCode i = (Set.univ : Set (Fin i → ZMod 3)) := by rfl

@[simp]
theorem mem_ternaryEntireCode {i : ℕ} (c : Fin i → ZMod 3) :
    c ∈ ternaryEntireCode i := trivial

/-- The entire ternary code $\mathbb{F}_3^i$ is nonempty for every length $i$. -/
theorem nonempty_ternaryEntireCode (i : ℕ) : (ternaryEntireCode i).Nonempty :=
  ⟨0, trivial⟩

/-- The entire ternary code $\mathbb{F}_3^i$ has cardinality $3^i$. -/
theorem natCard_ternaryEntireCode (i : ℕ) :
    Nat.card (ternaryEntireCode i) = 3 ^ i := by
  rw [ternaryEntireCode_def, Nat.card_univ, Nat.card_eq_fintype_card, Fintype.card_pi]
  simp

/-- The entire ternary code $\mathbb{F}_3^i$ has covering radius $0$. -/
@[simp]
theorem coveringRadius_ternaryEntireCode (i : ℕ) :
    TauCeti.coveringRadius (ternaryEntireCode i) = 0 := by
  rw [← Nat.le_zero, TauCeti.coveringRadius_le_iff (nonempty_ternaryEntireCode i)]
  intro y
  exact ⟨y, trivial, by simp⟩

/-- The low-weight subcode $\mathcal{S} = \{c \in \mathbb{F}_3^i \mid w_{\mathrm{H}}(c) \le 1\}$
of the entire ternary space coincides with the closed Hamming ball of radius $1$ centered at $0$. -/
theorem lowWeightSubcode_ternaryEntireCode_eq_hammingBall (i : ℕ) :
    lowWeightSubcode (ternaryEntireCode i) =
      (TauCeti.hammingBall (0 : Fin i → ZMod 3) 1 : Set (Fin i → ZMod 3)) := by
  ext c
  simp [mem_lowWeightSubcode, ternaryEntireCode, TauCeti.mem_hammingBall, hammingDist_comm,
    hammingDist_zero_right]

/-- The low-weight subcode of $\mathbb{F}_3^i$ has cardinality $2i + 1$. -/
theorem natCard_lowWeightSubcode_ternaryEntireCode (i : ℕ) :
    Nat.card (lowWeightSubcode (ternaryEntireCode i)) = 2 * i + 1 := by
  rw [lowWeightSubcode_ternaryEntireCode_eq_hammingBall, Nat.card_coe_set_eq,
    Set.ncard_coe_finset, TauCeti.card_hammingBall]
  simp [TauCeti.hammingBallVolume_succ, TauCeti.hammingSphereVolume_def]
  ring

/-- For the entire ternary space $\mathcal{C} = \mathbb{F}_3^i$, the reduced code satisfies
$2 |\tilde{\mathcal{C}}| + (2i + 1) = 3^i$. -/
theorem two_mul_natCard_reducedCode_ternaryEntireCode (i : ℕ) :
    2 * Nat.card (reducedCode (ternaryEntireCode i)) + (2 * i + 1) = 3 ^ i := by
  have hred := two_mul_natCard_reducedCode_of_neg_mem (p := 3) (m := i) (by decide)
    (C := ternaryEntireCode i) (fun _ _ ↦ trivial)
  have hle : Nat.card (lowWeightSubcode (ternaryEntireCode i)) ≤
      Nat.card (ternaryEntireCode i) := by
    simp only [Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard (lowWeightSubcode_subset _) (Set.toFinite _)
  rw [natCard_ternaryEntireCode, natCard_lowWeightSubcode_ternaryEntireCode] at hred hle
  omega

/-- The reduced code of the entire ternary space $\mathbb{F}_3^i$ has cardinality
$(3^i - (2i + 1)) / 2$. -/
theorem natCard_reducedCode_ternaryEntireCode (i : ℕ) :
    Nat.card (reducedCode (ternaryEntireCode i)) = (3 ^ i - (2 * i + 1)) / 2 := by
  have h := two_mul_natCard_reducedCode_ternaryEntireCode i
  omega

/-- For every block length $i \ge 1$, applying the ternary covering-code protocol to the entire
space $\mathcal{C} = \mathbb{F}_3^i$ yields the $\mathcal{A}_3$-feasible pair
$((3^i - 1) / (2i), 1 / i)$. -/
theorem isFeasiblePair_coeffSetFp_ternaryEntireCode {i : ℕ} (hi : 0 < i) :
    IsFeasiblePair (coeffSetFp 3) (((3 : ℝ) ^ i - 1) / (2 * (i : ℝ))) (1 / (i : ℝ)) := by
  have hfeas := isFeasiblePair_coeffSetFp_of_coveringCode Nat.prime_three (by decide) hi
    (nonempty_ternaryEntireCode i)
  have hcard : 2 * (Nat.card (reducedCode (ternaryEntireCode i)) : ℝ) + (2 * (i : ℝ) + 1) =
      (3 : ℝ) ^ i := by
    exact_mod_cast two_mul_natCard_reducedCode_ternaryEntireCode i
  have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hα : ((i : ℝ) + (Nat.card (reducedCode (ternaryEntireCode i)) : ℝ)) / (i : ℝ) =
      ((3 : ℝ) ^ i - 1) / (2 * (i : ℝ)) := by
    rw [div_eq_div_iff hi_ne (mul_ne_zero two_ne_zero hi_ne)]
    nlinarith
  have hβ : ((TauCeti.coveringRadius (ternaryEntireCode i) : ℝ) + 1) / (i : ℝ) =
      1 / (i : ℝ) := by
    simp [coveringRadius_ternaryEntireCode]
  rwa [hα, hβ] at hfeas

/-- For every block length $i \ge 1$, applying the ternary covering-code protocol to
$\mathcal{C} = \mathbb{F}_3^i$ yields the $\{0, 1, -1\}$-feasible pair
$((3^i - 1) / (2i), 1 / i)$. -/
theorem isFeasiblePair_ternaryEntireCode {i : ℕ} (hi : 0 < i) :
    IsFeasiblePair ({0, 1, -1} : Set ℝ) (((3 : ℝ) ^ i - 1) / (2 * (i : ℝ))) (1 / (i : ℝ)) := by
  rw [← coeffSetFp_three]
  exact isFeasiblePair_coeffSetFp_ternaryEntireCode hi

/-- At $i = 3$, the entire ternary space $\mathbb{F}_3^3$ gives the $\{0, 1, -1\}$-feasible
pair $(13/3, 1/3)$ plotted in Figure 1 of the paper. -/
theorem isFeasiblePair_ternaryEntireCode_three :
    IsFeasiblePair ({0, 1, -1} : Set ℝ) (13 / 3) (1 / 3) := by
  have h := isFeasiblePair_ternaryEntireCode (i := 3) (by decide)
  norm_num at h
  exact h

end EntireSpace

/-! ### Section IV.2: Ternary Repetition Code `TauCeti.repetitionCode (ZMod 3) (Fin i)` -/

section RepetitionCode

/-- The ternary repetition code $\mathcal{C} = \mathrm{span}_{\mathbb{F}_3}\{\bar{1}\} \subseteq
\mathbb{F}_3^i$, realized as the underlying set of the canonical linear code
`TauCeti.repetitionCode (ZMod 3) (Fin i)`. -/
def ternaryRepetitionCode (i : ℕ) : Set (Fin i → ZMod 3) :=
  (TauCeti.repetitionCode (ZMod 3) (Fin i) : Set (Fin i → ZMod 3))

/-- Definitional expansion of `ternaryRepetitionCode`. -/
theorem ternaryRepetitionCode_def (i : ℕ) :
    ternaryRepetitionCode i =
      (TauCeti.repetitionCode (ZMod 3) (Fin i) : Set (Fin i → ZMod 3)) := by rfl

@[simp, grind =]
theorem mem_ternaryRepetitionCode {i : ℕ} {c : Fin i → ZMod 3} :
    c ∈ ternaryRepetitionCode i ↔ ∃ a : ZMod 3, Function.const (Fin i) a = c :=
  TauCeti.mem_repetitionCode (ZMod 3) (Fin i)

/-- The ternary repetition code is nonempty for every length $i$. -/
theorem nonempty_ternaryRepetitionCode (i : ℕ) : (ternaryRepetitionCode i).Nonempty :=
  ⟨0, (TauCeti.repetitionCode (ZMod 3) (Fin i)).zero_mem⟩

/-- The ternary repetition code is closed under negation. -/
theorem neg_mem_ternaryRepetitionCode {i : ℕ} {c : Fin i → ZMod 3}
    (hc : c ∈ ternaryRepetitionCode i) : -c ∈ ternaryRepetitionCode i :=
  (TauCeti.repetitionCode (ZMod 3) (Fin i)).neg_mem hc

/-- The ternary repetition code coincides with the $\mathbb{F}_3$-submodule span of the all-ones
word $\bar{1} \in \mathbb{F}_3^i$. -/
theorem ternaryRepetitionCode_eq_span (i : ℕ) :
    ternaryRepetitionCode i =
      (Submodule.span (ZMod 3) {fun _ : Fin i ↦ (1 : ZMod 3)} : Set (Fin i → ZMod 3)) := by
  ext c
  simp only [mem_ternaryRepetitionCode, SetLike.mem_coe,
    Submodule.mem_span_singleton, Pi.smul_def, smul_eq_mul, mul_one]
  rfl

/-- For every positive length $i > 0$, the ternary repetition code has exactly $3$ codewords. -/
theorem natCard_ternaryRepetitionCode {i : ℕ} (hi : 0 < i) :
    Nat.card (ternaryRepetitionCode i) = 3 := by
  have : Nonempty (Fin i) := ⟨⟨0, hi⟩⟩
  exact (TauCeti.natCard_repetitionCode (ZMod 3) (Fin i)).trans (Nat.card_zmod 3)

private lemma sum_hammingDist_const_zmod_three {i : ℕ} (w : Fin i → ZMod 3) :
    (∑ a : ZMod 3, hammingDist w (Function.const (Fin i) a)) = 2 * i := by
  have hdist : ∀ a : ZMod 3,
      hammingDist w (Function.const (Fin i) a) = ∑ j : Fin i, if w j ≠ a then 1 else 0 :=
    fun a ↦ Finset.card_filter (fun j : Fin i ↦ w j ≠ a) Finset.univ
  simp_rw [hdist]
  rw [Finset.sum_comm]
  simp_rw [sum_zmod_three_ite_ne]
  simp [mul_comm]

/-- For every word $w \in \mathbb{F}_3^i$, there is a constant codeword in `ternaryRepetitionCode i`
at Hamming distance at most $\lfloor 2i / 3 \rfloor$. -/
theorem hammingDistInf_ternaryRepetitionCode_le {i : ℕ} (w : Fin i → ZMod 3) :
    TauCeti.hammingDistInf w (ternaryRepetitionCode i) ≤ 2 * i / 3 := by
  rw [TauCeti.hammingDistInf_le_iff (nonempty_ternaryRepetitionCode i)]
  by_contra hall
  push Not at hall
  have hsum := sum_hammingDist_const_zmod_three w
  have hlow : ∑ _a : ZMod 3, (2 * i / 3 + 1) ≤
      ∑ a : ZMod 3, hammingDist w (Function.const (Fin i) a) :=
    Finset.sum_le_sum fun a _ ↦
      hall (Function.const (Fin i) a) (mem_ternaryRepetitionCode.mpr ⟨a, rfl⟩)
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hlow
  omega

private def repetitionFarWord (i : ℕ) (j : Fin i) : ZMod 3 :=
  if j.val < i - 2 * i / 3 then 0
  else if j.val < (i - 2 * i / 3) + i / 3 then 1
  else 2

private lemma two_mul_div_three_le_hammingDist_repetitionFarWord (i : ℕ) (a : ZMod 3) :
    2 * i / 3 ≤ hammingDist (repetitionFarWord i) (Function.const (Fin i) a) := by
  let c₀ : ℕ := i - 2 * i / 3
  let c₁ : ℕ := i / 3
  change 2 * i / 3 ≤
    (Finset.univ.filter fun j : Fin i ↦ repetitionFarWord i j ≠ a).card
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
  rcases ha with rfl | rfl | rfl
  · let f : Fin (2 * i / 3) → Fin i := fun k ↦ ⟨c₀ + k.val, by omega⟩
    have hf_inj : Set.InjOn f (Finset.univ : Finset (Fin (2 * i / 3))) := by
      intro k₁ _ k₂ _ h
      have hval := congrArg (Fin.val : Fin i → ℕ) h
      dsimp [f] at hval
      exact Fin.ext (by omega)
    have hf_maps : Set.MapsTo f (Finset.univ : Finset (Fin (2 * i / 3)))
        (Finset.univ.filter fun j : Fin i ↦ repetitionFarWord i j ≠ 0) := by
      intro k _
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp [repetitionFarWord, f]
      split_ifs with h1 h2
      · omega
      · decide
      · decide
    have hcard := Finset.card_le_card_of_injOn f hf_maps hf_inj
    simpa only [Finset.card_univ, Fintype.card_fin] using hcard
  · have hidx : ∀ k : Fin (2 * i / 3),
        (if k.val < c₀ then k.val else k.val + c₁) < i := by
      intro k
      split_ifs <;> omega
    let f : Fin (2 * i / 3) → Fin i := fun k ↦
      ⟨if k.val < c₀ then k.val else k.val + c₁, hidx k⟩
    have hf_inj : Set.InjOn f (Finset.univ : Finset (Fin (2 * i / 3))) := by
      intro k₁ _ k₂ _ h
      have hval := congrArg (Fin.val : Fin i → ℕ) h
      dsimp [f] at hval
      split_ifs at hval <;> exact Fin.ext (by omega)
    have hf_maps : Set.MapsTo f (Finset.univ : Finset (Fin (2 * i / 3)))
        (Finset.univ.filter fun j : Fin i ↦ repetitionFarWord i j ≠ 1) := by
      intro k _
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp [repetitionFarWord, f]
      split_ifs with h1 hk h2
      · decide
      · omega
      · omega
      · decide
    have hcard := Finset.card_le_card_of_injOn f hf_maps hf_inj
    simpa only [Finset.card_univ, Fintype.card_fin] using hcard
  · let f : Fin (2 * i / 3) → Fin i := fun k ↦ ⟨k.val, by omega⟩
    have hf_inj : Set.InjOn f (Finset.univ : Finset (Fin (2 * i / 3))) := by
      intro k₁ _ k₂ _ h
      exact Fin.ext (congrArg (Fin.val : Fin i → ℕ) h)
    have hf_maps : Set.MapsTo f (Finset.univ : Finset (Fin (2 * i / 3)))
        (Finset.univ.filter fun j : Fin i ↦ repetitionFarWord i j ≠ 2) := by
      intro k _
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp [repetitionFarWord, f]
      split_ifs with h1 h2
      · decide
      · decide
      · omega
    have hcard := Finset.card_le_card_of_injOn f hf_maps hf_inj
    simpa only [Finset.card_univ, Fintype.card_fin] using hcard

/-- The ternary repetition code of length $i$ has covering radius $\lfloor 2i / 3 \rfloor$. -/
@[simp]
theorem coveringRadius_ternaryRepetitionCode (i : ℕ) :
    TauCeti.coveringRadius (ternaryRepetitionCode i) = 2 * i / 3 := by
  refine le_antisymm ?_ ?_
  · rw [TauCeti.coveringRadius_le_iff (nonempty_ternaryRepetitionCode i)]
    intro y
    obtain ⟨c, hc, hdist⟩ :=
      (TauCeti.hammingDistInf_le_iff (nonempty_ternaryRepetitionCode i)).mp
        (hammingDistInf_ternaryRepetitionCode_le y)
    exact ⟨c, hc, TauCeti.mem_hammingBall.mpr ((hammingDist_comm c y).trans_le hdist)⟩
  · refine le_trans ?_
      (TauCeti.hammingDistInf_le_coveringRadius (nonempty_ternaryRepetitionCode i)
        (repetitionFarWord i))
    obtain ⟨c, hc, heq⟩ :=
      TauCeti.exists_mem_hammingDist_eq_hammingDistInf (repetitionFarWord i)
        (nonempty_ternaryRepetitionCode i)
    obtain ⟨a, rfl⟩ := mem_ternaryRepetitionCode.mp hc
    rw [← heq]
    exact two_mul_div_three_le_hammingDist_repetitionFarWord i a

/-- For any coordinate $j \in \mathrm{Fin}\ i$ and symbol $z \in \mathbb{F}_3$, the canonical
coordinate slice of `ternaryRepetitionCode i` is `{Function.const (Fin i) z}`. -/
@[simp]
theorem coordSlice_ternaryRepetitionCode {i : ℕ} (j : Fin i) (z : ZMod 3) :
    InformationTheory.coordSlice (ternaryRepetitionCode i) j z = {Function.const (Fin i) z} :=
  InformationTheory.coordSlice_repetitionCode j z

/-- Every coordinate slice of `ternaryRepetitionCode i` is nonempty. -/
theorem nonempty_coordSlice_ternaryRepetitionCode {i : ℕ} (j : Fin i) (z : ZMod 3) :
    (InformationTheory.coordSlice (ternaryRepetitionCode i) j z).Nonempty := by
  rw [coordSlice_ternaryRepetitionCode]
  exact Set.singleton_nonempty _

/-- Every coordinate $j \in \mathrm{Fin}\ i$ of the ternary repetition code has coordinate covering
norm $N^{(j)} = 2i$. -/
@[simp]
theorem coordCoveringNorm_ternaryRepetitionCode {i : ℕ} (j : Fin i) :
    InformationTheory.coordCoveringNorm (ternaryRepetitionCode i) j = ((2 * i : ℕ) : ℕ∞) := by
  rw [InformationTheory.coordCoveringNorm_def]
  have hconst : ∀ w : Fin i → ZMod 3,
      (∑ z : ZMod 3, InformationTheory.hammingDistInfENat w
        (InformationTheory.coordSlice (ternaryRepetitionCode i) j z)) = ((2 * i : ℕ) : ℕ∞) := by
    intro w
    have hslice : ∀ z : ZMod 3,
        InformationTheory.hammingDistInfENat w
            (InformationTheory.coordSlice (ternaryRepetitionCode i) j z) =
          (hammingDist w (Function.const (Fin i) z) : ℕ∞) := by
      intro z
      rw [InformationTheory.hammingDistInfENat_of_nonempty w
        (nonempty_coordSlice_ternaryRepetitionCode j z), coordSlice_ternaryRepetitionCode]
      congr 1
      refine le_antisymm (TauCeti.hammingDistInf_le (Set.mem_singleton _)) ?_
      obtain ⟨c, hc, heq⟩ := TauCeti.exists_mem_hammingDist_eq_hammingDistInf w
        (Set.singleton_nonempty (Function.const (Fin i) z))
      rw [Set.mem_singleton_iff] at hc
      subst hc
      exact heq.le
    simp_rw [hslice, ← Nat.cast_sum, sum_hammingDist_const_zmod_three]
  simp_rw [hconst]
  exact iSup_const

/-- Every coordinate $j \in \mathrm{Fin}\ i$ of the ternary repetition code is acceptable. -/
theorem isAcceptableCoord_ternaryRepetitionCode {i : ℕ} (j : Fin i) :
    InformationTheory.IsAcceptableCoord (ternaryRepetitionCode i) j := by
  rw [InformationTheory.isAcceptableCoord_iff, coordCoveringNorm_ternaryRepetitionCode,
    coveringRadius_ternaryRepetitionCode, ZMod.card]
  exact ⟨nonempty_coordSlice_ternaryRepetitionCode j, Nat.cast_le.mpr (by omega)⟩

/-- For every positive length $i > 0$, the ternary repetition code is a normal covering code. -/
theorem isNormalCode_ternaryRepetitionCode {i : ℕ} (hi : 0 < i) :
    InformationTheory.IsNormalCode (ternaryRepetitionCode i) :=
  InformationTheory.isNormalCode_iff.mpr
    ⟨⟨0, hi⟩, isAcceptableCoord_ternaryRepetitionCode ⟨0, hi⟩⟩

/-- For $i \ge 2$, the only codeword of `ternaryRepetitionCode i` of Hamming weight at most $1$ is
the zero codeword. -/
theorem lowWeightSubcode_ternaryRepetitionCode {i : ℕ} (hi : 2 ≤ i) :
    lowWeightSubcode (ternaryRepetitionCode i) = {0} := by
  ext c
  simp only [mem_lowWeightSubcode, mem_ternaryRepetitionCode, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨a, rfl⟩, hnorm⟩
    by_cases ha : a = 0
    · subst ha; rfl
    · have hcard : hammingNorm (Function.const (Fin i) a) = i := by
        change (Finset.univ.filter fun _ : Fin i ↦ a ≠ 0).card = i
        simp [ha]
      omega
  · rintro rfl
    exact ⟨⟨0, rfl⟩, by simp⟩

/-- For $i \ge 2$, the reduced code of `ternaryRepetitionCode i` has cardinality $1$. -/
theorem natCard_reducedCode_ternaryRepetitionCode {i : ℕ} (hi : 2 ≤ i) :
    Nat.card (reducedCode (ternaryRepetitionCode i)) = 1 := by
  have h2 := two_mul_natCard_reducedCode_of_neg_mem (p := 3) (m := i) (by decide)
    (C := ternaryRepetitionCode i) (fun _ ↦ neg_mem_ternaryRepetitionCode)
  rw [natCard_ternaryRepetitionCode (by omega), lowWeightSubcode_ternaryRepetitionCode hi,
    natCard_singleton_zero] at h2
  omega

/-- **Erratum 2 (exact value at $i = 1$)**: at length $i = 1$, `ternaryRepetitionCode 1` is the
entire space $\mathbb{F}_3^1$, so its reduced code has cardinality $0$. -/
theorem natCard_reducedCode_ternaryRepetitionCode_one :
    Nat.card (reducedCode (ternaryRepetitionCode 1)) = 0 := by
  have huniv : ternaryRepetitionCode 1 = Set.univ := by
    ext c
    simp only [mem_ternaryRepetitionCode, Set.mem_univ, iff_true]
    refine ⟨c 0, ?_⟩
    ext j
    fin_cases j
    rfl
  rw [huniv, reducedCode_univ_fin_one_zmod_three, Nat.card_of_isEmpty]

/-- **Erratum 2 (disproof of $\tilde{c} = 1$ at $i = 1$)**: `Nat.card (reducedCode
(ternaryRepetitionCode 1)) ≠ 1`. -/
theorem natCard_reducedCode_ternaryRepetitionCode_one_ne_one :
    Nat.card (reducedCode (ternaryRepetitionCode 1)) ≠ 1 := by
  rw [natCard_reducedCode_ternaryRepetitionCode_one]
  decide

private def protocolOneTwoOne (A : Set ℝ) : Protocol A 1 2 1 where
  encodingMatrix := Matrix.of fun _ _ ↦ 1
  isSystematic :=
    isSystematicMatrix_iff.mpr fun i ↦
      ⟨0, fun x ↦ by fin_cases i; simp [vecMul, dotProduct]⟩
  recover w _ :=
    canRecoverWithinAccess_iff.mpr
      ⟨{0}, by simp, fun _ ↦ w 0, fun x ↦ by simp [vecMul, dotProduct]⟩

/-- For every block length $i \ge 1$, the pair
$((i + 1) / i, (1 + \lfloor 2i / 3 \rfloor) / i)$ is $\mathcal{A}_3$-feasible. -/
theorem isFeasiblePair_coeffSetFp_ternaryRepetitionCode {i : ℕ} (hi : 0 < i) :
    IsFeasiblePair (coeffSetFp 3) (((i : ℝ) + 1) / (i : ℝ))
      ((1 + ((2 * i / 3 : ℕ) : ℝ)) / (i : ℝ)) := by
  by_cases hi2 : 2 ≤ i
  · have hfeas := isFeasiblePair_coeffSetFp_of_coveringCode Nat.prime_three (by decide) hi
      (nonempty_ternaryRepetitionCode i)
    rw [natCard_reducedCode_ternaryRepetitionCode hi2,
      coveringRadius_ternaryRepetitionCode] at hfeas
    simpa [add_comm] using hfeas
  · have hi1 : i = 1 := by omega
    subst hi1
    have hfeas := isFeasiblePair_of_protocol Nat.zero_lt_one (protocolOneTwoOne (coeffSetFp 3))
    norm_num at hfeas ⊢
    exact hfeas

/-- For every block length $i \ge 1$, the pair
$((i + 1) / i, (1 + \lfloor 2i / 3 \rfloor) / i)$ is $\{0, 1, -1\}$-feasible. -/
theorem isFeasiblePair_ternaryRepetitionCode {i : ℕ} (hi : 0 < i) :
    IsFeasiblePair ({0, 1, -1} : Set ℝ) (((i : ℝ) + 1) / (i : ℝ))
      ((1 + ((2 * i / 3 : ℕ) : ℝ)) / (i : ℝ)) := by
  rw [← coeffSetFp_three]
  exact isFeasiblePair_coeffSetFp_ternaryRepetitionCode hi

/-- Taking the block length $k_m = m + 2 \to \infty$ in the ternary repetition-code protocol yields
the $\mathcal{A}_3$-feasible pair $(1, 2/3)$. -/
theorem isFeasiblePair_ternaryRepetitionCode_limit_coeffSetFp :
    IsFeasiblePair (coeffSetFp 3) 1 (2 / 3) := by
  rw [isFeasiblePair_iff]
  have hp3 : Odd 3 := by decide
  have hinv : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (nhds 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine h1.congr fun m ↦ ?_
    dsimp
    push_cast
    ring
  refine ⟨fun m ↦ m + 2,
    fun m ↦ (m + 2) + Nat.card (reducedCode (ternaryRepetitionCode (m + 2))),
    fun m ↦ 2 * (m + 2) / 3 + 1, fun m₁ m₂ h ↦ Nat.add_lt_add_right h 2, fun m ↦ ?_, ?_, ?_⟩
  · exact ⟨protocolOfFpCoveringCode hp3 (nonempty_ternaryRepetitionCode (m + 2))
      (coveringRadius_ternaryRepetitionCode (m + 2)).le
      (isReducedCode_reducedCode hp3 (ternaryRepetitionCode (m + 2)))⟩
  · have h_eq : (fun m : ℕ ↦
        ((((m + 2) + Nat.card (reducedCode (ternaryRepetitionCode (m + 2))) : ℕ) : ℝ) /
          ((m + 2 : ℕ) : ℝ))) =
          fun m : ℕ ↦ 1 + 1 / ((m : ℝ) + 2) := by
      ext m
      rw [natCard_reducedCode_ternaryRepetitionCode (by omega)]
      have hm : (m : ℝ) + 2 ≠ 0 := by positivity
      push_cast
      rw [add_div, div_self hm]
    rw [h_eq]
    simpa using tendsto_const_nhds.add hinv
  · have hlow_lim : Tendsto (fun m : ℕ ↦ (2 : ℝ) / 3 + (1 / 3) * (1 / ((m : ℝ) + 2)))
        atTop (nhds (2 / 3)) := by
      simpa using tendsto_const_nhds.add (hinv.const_mul (1 / 3 : ℝ))
    have hhigh_lim : Tendsto (fun m : ℕ ↦ (2 : ℝ) / 3 + 1 / ((m : ℝ) + 2))
        atTop (nhds (2 / 3)) := by
      simpa using tendsto_const_nhds.add hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim hhigh_lim
      (fun m ↦ ?_) (fun m ↦ ?_)
    · have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hdiv_nat : 2 * (m + 2) ≤ 3 * (2 * (m + 2) / 3) + 2 := by omega
      have hdiv_real : (2 : ℝ) * ((m : ℝ) + 2) ≤
          3 * ((2 * (m + 2) / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast hdiv_nat
      have hrew : (2 : ℝ) / 3 + (1 / 3) * (1 / ((m : ℝ) + 2)) =
          (2 * ((m : ℝ) + 2) + 1) / (3 * ((m : ℝ) + 2)) := by
        field_simp
      rw [hrew]
      push_cast
      rw [div_le_div_iff₀ (by positivity) hm_pos]
      nlinarith
    · have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hdiv_nat : 3 * (2 * (m + 2) / 3) ≤ 2 * (m + 2) := Nat.mul_div_le _ 3
      have hdiv_real : (3 : ℝ) * ((2 * (m + 2) / 3 : ℕ) : ℝ) ≤ 2 * ((m : ℝ) + 2) := by
        exact_mod_cast hdiv_nat
      have hrew : (2 : ℝ) / 3 + 1 / ((m : ℝ) + 2) =
          (2 * ((m : ℝ) + 2) + 3) / (3 * ((m : ℝ) + 2)) := by
        field_simp
      rw [hrew]
      push_cast
      rw [div_le_div_iff₀ hm_pos (by positivity)]
      nlinarith

/-- Taking $k = i \to \infty$ in the ternary repetition-code protocol yields the
$\{0, 1, -1\}$-feasible pair $(1, 2/3)$. -/
theorem isFeasiblePair_ternaryRepetitionCode_limit :
    IsFeasiblePair ({0, 1, -1} : Set ℝ) 1 (2 / 3) := by
  rw [← coeffSetFp_three]
  exact isFeasiblePair_ternaryRepetitionCode_limit_coeffSetFp

end RepetitionCode

/-! ### Example 1 & Section IV.3: $[4, 2]_3$ Ternary Hamming Code -/

section Hamming42Code

/-- The $2 \times 4$ generator matrix
$G_{\mathrm{H}} = \begin{pmatrix} 0 & 1 & 1 & 1 \\ 1 & 0 & 1 & 2 \end{pmatrix}$ of the
$[4, 2]_3$ ternary Hamming code over $\mathbb{F}_3$. -/
def hamming42Generator : Matrix (Fin 2) (Fin 4) (ZMod 3) :=
  Matrix.of ![![0, 1, 1, 1], ![1, 0, 1, 2]]

/-- Definitional expansion of `hamming42Generator`. -/
theorem hamming42Generator_def :
    hamming42Generator = Matrix.of ![![0, 1, 1, 1], ![1, 0, 1, 2]] := by rfl

/-- The $[4, 2]_3$ ternary Hamming code realized via `TauCeti`'s canonical `Matrix.generatedBy`
linear code. -/
def hamming42Code : Set (Fin 4 → ZMod 3) :=
  (hamming42Generator.generatedBy : Set (Fin 4 → ZMod 3))

/-- Definitional expansion of `hamming42Code`. -/
theorem hamming42Code_def :
    hamming42Code = (hamming42Generator.generatedBy : Set (Fin 4 → ZMod 3)) := by rfl

@[simp, grind =]
theorem mem_hamming42Code {c : Fin 4 → ZMod 3} :
    c ∈ hamming42Code ↔ ∃ u : Fin 2 → ZMod 3, u ᵥ* hamming42Generator = c :=
  Matrix.mem_generatedBy_iff

private instance instDecidableMemHamming42Code : DecidablePred (· ∈ hamming42Code) :=
  fun _ ↦ decidable_of_iff' _ mem_hamming42Code

/-- The $[4, 2]_3$ ternary Hamming code is nonempty. -/
theorem nonempty_hamming42Code : hamming42Code.Nonempty :=
  ⟨0, hamming42Generator.generatedBy.zero_mem⟩

/-- The first standard basis vector `![1, 0, 0, 0]` is not a codeword of `hamming42Code`. -/
theorem not_mem_hamming42Code_e0 : (![1, 0, 0, 0] : Fin 4 → ZMod 3) ∉ hamming42Code := by
  decide

/-- The encoding map $u \mapsto u G_{\mathrm{H}}$ of the $[4, 2]_3$ ternary Hamming code is
injective. -/
theorem vecMul_hamming42Generator_injective :
    Function.Injective (fun u : Fin 2 → ZMod 3 ↦ u ᵥ* hamming42Generator) := by
  decide

/-- The $[4, 2]_3$ ternary Hamming code consists of the $9$ explicit codewords listed in
Example 1 of the paper. -/
theorem hamming42Code_eq_explicit :
    hamming42Code =
      {![0, 0, 0, 0], ![1, 0, 1, 2], ![2, 0, 2, 1],
       ![0, 1, 1, 1], ![1, 1, 2, 0], ![2, 1, 0, 2],
       ![0, 2, 2, 2], ![1, 2, 0, 1], ![2, 2, 1, 0]} := by
  ext c
  simp only [mem_hamming42Code, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert c
  decide

/-- The $[4, 2]_3$ ternary Hamming code has cardinality $9$. -/
theorem natCard_hamming42Code : Nat.card hamming42Code = 9 := by
  have heq : hamming42Code =
      Set.range (fun u : Fin 2 → ZMod 3 ↦ u ᵥ* hamming42Generator) := by
    ext c; simp [mem_hamming42Code]
  rw [heq, Nat.card_coe_set_eq,
    Set.ncard_range_of_injective vecMul_hamming42Generator_injective,
    Nat.card_eq_fintype_card, Fintype.card_pi]
  simp

/-- Every nonzero codeword of `hamming42Code` has Hamming weight $3$. -/
theorem hammingNorm_eq_three_of_mem_hamming42Code {c : Fin 4 → ZMod 3}
    (hc : c ∈ hamming42Code) (hne : c ≠ 0) : hammingNorm c = 3 := by
  rcases mem_hamming42Code.mp hc with ⟨u, rfl⟩
  revert hne u
  decide

/-- The low-weight subcode $\mathcal{S} = \{c \in \mathcal{C} \mid w_{\mathrm{H}}(c) \le 1\}$ of
the $[4, 2]_3$ ternary Hamming code is $\{0\}$. -/
@[simp]
theorem lowWeightSubcode_hamming42Code : lowWeightSubcode hamming42Code = {0} := by
  ext c
  simp only [mem_lowWeightSubcode, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hc, hle⟩
    by_contra hne
    have h3 := hammingNorm_eq_three_of_mem_hamming42Code hc hne
    omega
  · rintro rfl
    exact ⟨mem_hamming42Code.mpr ⟨0, by decide⟩, by simp⟩

/-- Removing the low-weight subcode $\mathcal{S}$ from the $[4, 2]_3$ ternary Hamming code leaves
$|\mathcal{C} \setminus \mathcal{S}| = 8$ codewords. -/
theorem natCard_sdiff_lowWeightSubcode_hamming42Code :
    Nat.card ↥(hamming42Code \ lowWeightSubcode hamming42Code) = 8 := by
  have h1 : hamming42Code.ncard = 9 := by
    rw [← Nat.card_coe_set_eq, natCard_hamming42Code]
  have h2 : (lowWeightSubcode hamming42Code).ncard = 1 := by
    rw [lowWeightSubcode_hamming42Code, Set.ncard_singleton]
  rw [Nat.card_coe_set_eq, Set.ncard_sdiff (lowWeightSubcode_subset hamming42Code), h1, h2]

/-- The $[4, 2]_3$ ternary Hamming code is closed under negation. -/
theorem neg_mem_hamming42Code {c : Fin 4 → ZMod 3} (hc : c ∈ hamming42Code) :
    -c ∈ hamming42Code :=
  hamming42Generator.generatedBy.neg_mem hc

/-- The reduced code $\tilde{\mathcal{C}}$ of the $[4, 2]_3$ ternary Hamming code has cardinality
$4$. -/
theorem natCard_reducedCode_hamming42Code :
    Nat.card (reducedCode hamming42Code) = 4 := by
  have h := two_mul_natCard_reducedCode_of_neg_mem (p := 3) (m := 4) (by decide)
    (C := hamming42Code) (fun _ ↦ neg_mem_hamming42Code)
  rw [natCard_hamming42Code, lowWeightSubcode_hamming42Code, natCard_singleton_zero] at h
  omega

/-- Every word $w \in \mathbb{F}_3^4$ lies within Hamming distance $1$ of some codeword in
`hamming42Code`. -/
theorem hammingDistInf_hamming42Code_le_one (w : Fin 4 → ZMod 3) :
    TauCeti.hammingDistInf w hamming42Code ≤ 1 := by
  rw [TauCeti.hammingDistInf_le_iff nonempty_hamming42Code]
  have hex : ∃ u : Fin 2 → ZMod 3, hammingDist w (u ᵥ* hamming42Generator) ≤ 1 := by
    revert w
    decide
  rcases hex with ⟨u, hu⟩
  exact ⟨u ᵥ* hamming42Generator, mem_hamming42Code.mpr ⟨u, rfl⟩, hu⟩

/-- The $[4, 2]_3$ ternary Hamming code has covering radius $1$. -/
@[simp]
theorem coveringRadius_hamming42Code :
    TauCeti.coveringRadius hamming42Code = 1 := by
  refine le_antisymm ?_ ?_
  · rw [TauCeti.coveringRadius_le_iff nonempty_hamming42Code]
    intro y
    obtain ⟨c, hc, hdist⟩ :=
      (TauCeti.hammingDistInf_le_iff nonempty_hamming42Code).mp
        (hammingDistInf_hamming42Code_le_one y)
    exact ⟨c, hc, TauCeti.mem_hammingBall.mpr ((hammingDist_comm c y).trans_le hdist)⟩
  · have hnot : (![1, 0, 0, 0] : Fin 4 → ZMod 3) ∉ hamming42Code := by decide
    refine le_trans ?_
      (TauCeti.hammingDistInf_le_coveringRadius nonempty_hamming42Code ![1, 0, 0, 0])
    obtain ⟨c, hc, heq⟩ :=
      TauCeti.exists_mem_hammingDist_eq_hammingDistInf (![1, 0, 0, 0] : Fin 4 → ZMod 3)
        nonempty_hamming42Code
    rw [← heq]
    have hne : (![1, 0, 0, 0] : Fin 4 → ZMod 3) ≠ c := fun h ↦ hnot (h ▸ hc)
    exact Nat.pos_of_ne_zero (hammingDist_ne_zero.mpr hne)

/-- Applying the unreduced covering-code protocol (Theorem 1) to the $[4, 2]_3$ ternary Hamming
code yields the $\mathcal{A}_3$-feasible pair $(13/4, 1/2) = (3.25, 0.5)$. -/
theorem isFeasiblePair_hamming42Code_general_coeffSetFp :
    IsFeasiblePair (coeffSetFp 3) (13 / 4) (1 / 2) := by
  have hfeas := isFeasiblePair_of_coveringCode (m := 4) (by decide) nonempty_hamming42Code
    (finite_coeffSetFp 3) (by rw [ncard_coeffSetFp (by decide), ZMod.card])
  rw [natCard_hamming42Code, coveringRadius_hamming42Code] at hfeas
  norm_num at hfeas
  exact hfeas

/-- Applying Theorem 1 to the $[4, 2]_3$ ternary Hamming code yields the $\{0, 1, -1\}$-feasible
pair $(13/4, 1/2) = (3.25, 0.5)$. -/
theorem isFeasiblePair_hamming42Code_general :
    IsFeasiblePair ({0, 1, -1} : Set ℝ) (13 / 4) (1 / 2) := by
  rw [← coeffSetFp_three]
  exact isFeasiblePair_hamming42Code_general_coeffSetFp

/-- Applying the sign- and weight-reduced $\mathbb{F}_3$ covering-code protocol to the $[4, 2]_3$
ternary Hamming code yields the $\mathcal{A}_3$-feasible pair $(2, 1/2) = (2, 0.5)$. -/
theorem isFeasiblePair_hamming42Code_coeffSetFp :
    IsFeasiblePair (coeffSetFp 3) 2 (1 / 2) := by
  have hfeas := isFeasiblePair_coeffSetFp_of_coveringCode Nat.prime_three (by decide) (m := 4)
    (by decide) nonempty_hamming42Code
  rw [natCard_reducedCode_hamming42Code, coveringRadius_hamming42Code] at hfeas
  norm_num at hfeas
  exact hfeas

/-- Applying Corollary 1 to the $[4, 2]_3$ ternary Hamming code yields the $\{0, 1, -1\}$-feasible
pair $(2, 1/2) = (2, 0.5)$. -/
theorem isFeasiblePair_hamming42Code :
    IsFeasiblePair ({0, 1, -1} : Set ℝ) 2 (1 / 2) := by
  rw [← coeffSetFp_three]
  exact isFeasiblePair_hamming42Code_coeffSetFp

/-- Every coordinate slice of `hamming42Code` is nonempty. -/
theorem nonempty_coordSlice_hamming42Code (j : Fin 4) (z : ZMod 3) :
    (InformationTheory.coordSlice hamming42Code j z).Nonempty := by
  have hex : ∃ u : Fin 2 → ZMod 3, (u ᵥ* hamming42Generator) j = z := by
    revert j z
    decide
  rcases hex with ⟨u, hu⟩
  exact ⟨u ᵥ* hamming42Generator,
    InformationTheory.mem_coordSlice.mpr ⟨mem_hamming42Code.mpr ⟨u, rfl⟩, hu⟩⟩

/-- Every coordinate $j \in \mathrm{Fin}\ 4$ of the $[4, 2]_3$ ternary Hamming code has coordinate
covering norm $N^{(j)} = 6$. -/
@[simp]
theorem coordCoveringNorm_hamming42Code (j : Fin 4) :
    InformationTheory.coordCoveringNorm hamming42Code j = ((6 : ℕ) : ℕ∞) := by
  rw [InformationTheory.coordCoveringNorm_def]
  have hle : ∀ v : Fin 4 → ZMod 3,
      (∑ z : ZMod 3, InformationTheory.hammingDistInfENat v
        (InformationTheory.coordSlice hamming42Code j z)) ≤ ((6 : ℕ) : ℕ∞) := by
    intro v
    have hs : ∀ z : ZMod 3,
        InformationTheory.hammingDistInfENat v
            (InformationTheory.coordSlice hamming42Code j z) =
          (TauCeti.hammingDistInf v (InformationTheory.coordSlice hamming42Code j z) : ℕ∞) :=
      fun z ↦ InformationTheory.hammingDistInfENat_of_nonempty v
        (nonempty_coordSlice_hamming42Code j z)
    simp_rw [hs, ← Nat.cast_sum, Nat.cast_le]
    rw [sum_zmod_three_fun]
    have hex : ∃ u₀ u₁ u₂ : Fin 2 → ZMod 3,
        (u₀ ᵥ* hamming42Generator) j = 0 ∧
        (u₁ ᵥ* hamming42Generator) j = 1 ∧
        (u₂ ᵥ* hamming42Generator) j = 2 ∧
        hammingDist v (u₀ ᵥ* hamming42Generator) +
          hammingDist v (u₁ ᵥ* hamming42Generator) +
          hammingDist v (u₂ ᵥ* hamming42Generator) ≤ 6 := by
      clear hs
      fin_cases j <;> (revert v; decide)
    rcases hex with ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, hdist⟩
    have hle₀ := TauCeti.hammingDistInf_le (y := v)
      (InformationTheory.mem_coordSlice.mpr ⟨mem_hamming42Code.mpr ⟨u₀, rfl⟩, hu₀⟩)
    have hle₁ := TauCeti.hammingDistInf_le (y := v)
      (InformationTheory.mem_coordSlice.mpr ⟨mem_hamming42Code.mpr ⟨u₁, rfl⟩, hu₁⟩)
    have hle₂ := TauCeti.hammingDistInf_le (y := v)
      (InformationTheory.mem_coordSlice.mpr ⟨mem_hamming42Code.mpr ⟨u₂, rfl⟩, hu₂⟩)
    omega
  refine le_antisymm (iSup_le hle) ?_
  refine le_trans ?_ (le_iSup (fun v : Fin 4 → ZMod 3 ↦
    ∑ z : ZMod 3, InformationTheory.hammingDistInfENat v
      (InformationTheory.coordSlice hamming42Code j z)) 0)
  have hs : ∀ z : ZMod 3,
      InformationTheory.hammingDistInfENat (0 : Fin 4 → ZMod 3)
          (InformationTheory.coordSlice hamming42Code j z) =
        (TauCeti.hammingDistInf (0 : Fin 4 → ZMod 3)
          (InformationTheory.coordSlice hamming42Code j z) : ℕ∞) :=
    fun z ↦ InformationTheory.hammingDistInfENat_of_nonempty 0
      (nonempty_coordSlice_hamming42Code j z)
  simp_rw [hs, ← Nat.cast_sum, Nat.cast_le]
  have h0 : TauCeti.hammingDistInf (0 : Fin 4 → ZMod 3)
      (InformationTheory.coordSlice hamming42Code j 0) = 0 :=
    TauCeti.hammingDistInf_eq_zero_of_mem
      (InformationTheory.mem_coordSlice.mpr ⟨mem_hamming42Code.mpr ⟨0, by decide⟩, rfl⟩)
  have h1 : TauCeti.hammingDistInf (0 : Fin 4 → ZMod 3)
      (InformationTheory.coordSlice hamming42Code j 1) = 3 := by
    obtain ⟨c, hc_slice, heq⟩ := TauCeti.exists_mem_hammingDist_eq_hammingDistInf
      (0 : Fin 4 → ZMod 3) (nonempty_coordSlice_hamming42Code j 1)
    rcases InformationTheory.mem_coordSlice.mp hc_slice with ⟨hc, hcj⟩
    rw [← heq, hammingDist_comm, hammingDist_zero_right]
    exact hammingNorm_eq_three_of_mem_hamming42Code hc (fun h0 ↦ by simp [h0] at hcj)
  have h2 : TauCeti.hammingDistInf (0 : Fin 4 → ZMod 3)
      (InformationTheory.coordSlice hamming42Code j 2) = 3 := by
    obtain ⟨c, hc_slice, heq⟩ := TauCeti.exists_mem_hammingDist_eq_hammingDistInf
      (0 : Fin 4 → ZMod 3) (nonempty_coordSlice_hamming42Code j 2)
    rcases InformationTheory.mem_coordSlice.mp hc_slice with ⟨hc, hcj⟩
    rw [← heq, hammingDist_comm, hammingDist_zero_right]
    exact hammingNorm_eq_three_of_mem_hamming42Code hc (fun h0 ↦ by
      rw [h0, Pi.zero_apply] at hcj
      exact absurd hcj (by decide))
  rw [sum_zmod_three_fun, h0, h1, h2]

/-- No coordinate $j \in \mathrm{Fin}\ 4$ of the $[4, 2]_3$ ternary Hamming code is acceptable. -/
theorem not_isAcceptableCoord_hamming42Code (j : Fin 4) :
    ¬ InformationTheory.IsAcceptableCoord hamming42Code j := by
  rw [InformationTheory.isAcceptableCoord_iff, coordCoveringNorm_hamming42Code,
    coveringRadius_hamming42Code, ZMod.card]
  rintro ⟨_, hle⟩
  exact absurd hle (by decide)

/-- The $[4, 2]_3$ ternary Hamming code is not a normal covering code. -/
theorem not_isNormalCode_hamming42Code :
    ¬ InformationTheory.IsNormalCode hamming42Code := by
  rw [InformationTheory.isNormalCode_iff]
  rintro ⟨j, hj⟩
  exact not_isAcceptableCoord_hamming42Code j hj

end Hamming42Code

end Papers.arxiv_2405_05845
