module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Walter, Omer Sabary, Antonia
   Wachter-Zeh, Eitan Yaakobi, "Coding for Composite DNA to Correct Substitutions, Strand
   Losses, and Deletions", arXiv:2404.12868 (v1), https://arxiv.org/abs/2404.12868v1, DOI:
   https://doi.org/10.1109/ISIT57864.2024.10619202. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_12868/README.md.
-/

public import PaperLib.InformationTheory.Coding.BinaryHamming
public import Papers.arxiv_2404_12868.Defs
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# Combined Strand-Loss and Substitution Error-Correcting Composite DNA Codes

This module formalizes Section 6 (*Combination of Error Types*, Construction C and Theorem 20) of
Walter, Sabary, Wachter-Zeh, and Yaakobi (*"Coding for Composite DNA to Correct Substitutions,
Strand Losses, and Deletions"*, `arXiv:2404.12868v1`):
1. **Combined error ball and equivalence**: error ball `strandLossSubBall`
   ($B_{t,1}^{\mathbb{L}, \mathbb{S}}(\mathbf{x})$), equivalence with introducing one entrywise
   substitution followed by removing $t$ rows (`mem_strandLossSubBall_iff_sub_then_loss`), and
   binary single-substitution code characterization `isSingleSubCode_iff_three_le_hammingDist`.
2. **Construction C and Theorem 20**: the combined code `strandLossSubCode`
   ($\mathcal{C}_{t,1}^{\mathbb{L}, \mathbb{S}}$), lower bound $|\mathcal{C}_H| \le
   |\mathcal{C}_{t,1}^{\mathbb{L}, \mathbb{S}}|$ for $t < M$, explicit decoding algorithm
   `decodeStrandLossSub`, exact recovery theorem `decodeStrandLossSub_eq_of_mem_strandLossSubBall`,
   and correctness for $1 \le t < M$ under any binary single-substitution-correcting code
   (`strandLossSubCode_isStrandLossSubCode`, `strandLossSubCode_isStrandLossSubCode_of_singleSub`,
   `strandLossSubCode_isStrandLossSubCode_of_hammingMinDist`).
3. **Canonical code instantiations**: explicit instantiation on the canonical binary Hamming code
   `TauCeti.binaryHammingCode m` (`strandLossSubCode_binaryHammingFinCode_isStrandLossSubCode`,
   `ncard_strandLossSubCode_binaryHammingFinCode_ge`, and concrete witness at $m = 2, M = 2, t = 1$)
   alongside the repetition code witness at $(M, n, t) = (4, 3, 1)$ of cardinality $9$.

## Main declarations

* `Papers.arxiv_2404_12868.strandLossSubBall`,
  `Papers.arxiv_2404_12868.mem_strandLossSubBall_iff_sub_then_loss`,
  `Papers.arxiv_2404_12868.IsStrandLossSubCode`,
  `Papers.arxiv_2404_12868.maxStrandLossSubCodeCard`,
  `Papers.arxiv_2404_12868.isSingleSubCode_iff_three_le_hammingDist`: combined channel model
  and binary single-substitution equivalence.
* `Papers.arxiv_2404_12868.strandLossSubCode`,
  `Papers.arxiv_2404_12868.ncard_le_ncard_strandLossSubCode`,
  `Papers.arxiv_2404_12868.decodeStrandLossSub`,
  `Papers.arxiv_2404_12868.decodeStrandLossSub_eq_of_mem_strandLossSubBall`,
  `Papers.arxiv_2404_12868.strandLossSubCode_isStrandLossSubCode`,
  `Papers.arxiv_2404_12868.strandLossSubCode_isStrandLossSubCode_of_singleSub`,
  `Papers.arxiv_2404_12868.strandLossSubCode_isStrandLossSubCode_of_hammingMinDist`:
  Construction C, explicit decoder, and Theorem 20 correctness guarantees.
* `Papers.arxiv_2404_12868.finEquivNonzeroBitVec`,
  `Papers.arxiv_2404_12868.binaryHammingFinCode`,
  `Papers.arxiv_2404_12868.strandLossSubCode_binaryHammingFinCode_isStrandLossSubCode`,
  `Papers.arxiv_2404_12868.ncard_strandLossSubCode_binaryHammingFinCode_ge`,
  `Papers.arxiv_2404_12868.strandLossSubCode_hamming_two_three_one_witness`,
  `Papers.arxiv_2404_12868.strandLossSubCode_four_three_one_witness`: canonical Hamming and
  repetition code instantiations.

## Source correspondence

* `isit-composite-dna.tex` (`arXiv:2404.12868v1`):
  * Section 6 (lines 667–696), Construction C, Theorem 20: `strandLossSubBall`,
    `mem_strandLossSubBall_iff_sub_then_loss`, `IsStrandLossSubCode`,
    `isSingleSubCode_iff_three_le_hammingDist`, `strandLossSubCode`,
    `ncard_le_ncard_strandLossSubCode`, `decodeStrandLossSub`,
    `decodeStrandLossSub_eq_of_mem_strandLossSubBall`, `strandLossSubCode_isStrandLossSubCode`,
    `strandLossSubCode_isStrandLossSubCode_of_singleSub`,
    `strandLossSubCode_isStrandLossSubCode_of_hammingMinDist`, `binaryHammingFinCode`,
    `strandLossSubCode_binaryHammingFinCode_isStrandLossSubCode`,
    `strandLossSubCode_four_three_one_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2404_12868

/-! ### Combined strand-loss and substitution error model -/

section StrandLossAndSubstitution

private lemma zmod_two_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by
  decide

private lemma zmod_two_val_le_one (a : ZMod 2) : a.val ≤ 1 := by
  fin_cases a <;> decide

/-- Combined error ball $B_{t,1}^{\mathbb{L}, \mathbb{S}}(\mathbf{x})$: all
$(M - t) \times n$ binary matrices obtained by removing $t$ rows from some
$X \in \mathcal{X}(\mathbf{x})$ (for $t \le M$) and introducing at most $1$ entrywise
substitution. -/
def strandLossSubBall (M n t : ℕ) (x : Fin n → Fin (M + 1)) :
    Set (Matrix (Fin (M - t)) (Fin n) (ZMod 2)) :=
  {R : Matrix (Fin (M - t)) (Fin n) (ZMod 2) |
    t ≤ M ∧ ∃ X ∈ matrixSet M n x, ∃ ι : Fin (M - t) ↪o Fin M,
      matrixEntryHammingDist (Matrix.of fun i j ↦ X (ι i) j) R ≤ 1}

/-- Definitional unfolding of `strandLossSubBall`. -/
theorem strandLossSubBall_def (M n t : ℕ) (x : Fin n → Fin (M + 1)) :
    strandLossSubBall M n t x =
      {R : Matrix (Fin (M - t)) (Fin n) (ZMod 2) |
        t ≤ M ∧ ∃ X ∈ matrixSet M n x, ∃ ι : Fin (M - t) ↪o Fin M,
          matrixEntryHammingDist (Matrix.of fun i j ↦ X (ι i) j) R ≤ 1} :=
  rfl

/-- Membership characterization for `strandLossSubBall`. -/
@[simp, grind =]
theorem mem_strandLossSubBall_iff {M n t : ℕ} {x : Fin n → Fin (M + 1)}
    {R : Matrix (Fin (M - t)) (Fin n) (ZMod 2)} :
    R ∈ strandLossSubBall M n t x ↔
      t ≤ M ∧ ∃ X ∈ matrixSet M n x, ∃ ι : Fin (M - t) ↪o Fin M,
        matrixEntryHammingDist (Matrix.of fun i j ↦ X (ι i) j) R ≤ 1 :=
  Iff.rfl

private lemma matrixEntryHammingDist_eq_one_iff {M n : ℕ}
    (X R : Matrix (Fin M) (Fin n) (ZMod 2)) :
    matrixEntryHammingDist X R = 1 ↔
      ∃ i₀ : Fin M, ∃ j₀ : Fin n, X i₀ j₀ ≠ R i₀ j₀ ∧
        ∀ i : Fin M, ∀ j : Fin n, (i, j) ≠ (i₀, j₀) → X i j = R i j := by
  rw [matrixEntryHammingDist_def, Finset.card_eq_one]
  constructor
  · rintro ⟨⟨i₀, j₀⟩, hflt⟩
    have hmem : (i₀, j₀) ∈ Finset.univ.filter fun p : Fin M × Fin n ↦ X p.1 p.2 ≠ R p.1 p.2 :=
      hflt ▸ Finset.mem_singleton_self (i₀, j₀)
    refine ⟨i₀, j₀, (Finset.mem_filter.mp hmem).2, fun i j hne ↦ ?_⟩
    by_contra hij
    have hmem' : (i, j) ∈ Finset.univ.filter fun p : Fin M × Fin n ↦ X p.1 p.2 ≠ R p.1 p.2 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩
    rw [hflt, Finset.mem_singleton] at hmem'
    exact hne hmem'
  · rintro ⟨i₀, j₀, hne, heq⟩
    refine ⟨(i₀, j₀), ?_⟩
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hij ↦ by_contra fun hp ↦ hij (heq i j hp), by rintro ⟨rfl, rfl⟩; exact hne⟩

private lemma matrixEntryHammingDist_single_update {M n : ℕ}
    (X : Matrix (Fin M) (Fin n) (ZMod 2)) (i₀ : Fin M) (j₀ : Fin n) {b : ZMod 2}
    (hb : X i₀ j₀ ≠ b) :
    matrixEntryHammingDist X (Matrix.of fun i j ↦ if i = i₀ ∧ j = j₀ then b else X i j) = 1 := by
  rw [matrixEntryHammingDist_eq_one_iff]
  refine ⟨i₀, j₀, by simp [hb], fun i j hp ↦ ?_⟩
  have hnot : ¬ (i = i₀ ∧ j = j₀) := fun ⟨hi, hj⟩ ↦ hp (Prod.ext hi hj)
  simp [hnot]

/-- For $1 \le t \le M$ and $1 \le n$, removing $t$ rows from $X \in \mathcal{X}(\mathbf{x})$
and introducing at most $1$ substitution is equivalent to first introducing $1$ entrywise
substitution in $X$ and then removing $t$ rows. -/
theorem mem_strandLossSubBall_iff_sub_then_loss {M n t : ℕ}
    (ht : 1 ≤ t) (htM : t ≤ M) (hn : 1 ≤ n)
    {x : Fin n → Fin (M + 1)} {R : Matrix (Fin (M - t)) (Fin n) (ZMod 2)} :
    R ∈ strandLossSubBall M n t x ↔
      ∃ X ∈ matrixSet M n x, ∃ X' : Matrix (Fin M) (Fin n) (ZMod 2),
        matrixEntryHammingDist X X' = 1 ∧
          ∃ ι : Fin (M - t) ↪o Fin M,
            ∀ i : Fin (M - t), ∀ j : Fin n, R i j = X' (ι i) j := by
  constructor
  · rintro ⟨_, X, hX, ι, hdist⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdist with h0 | h1
    · rw [matrixEntryHammingDist_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
      have hR_eq : ∀ i j, R i j = X (ι i) j := fun i j ↦
        (not_not.mp (h0 (Finset.mem_univ (i, j)))).symm
      let s : Finset (Fin M) := Finset.univ.image ι
      have hscard : s.card = M - t := by
        rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ, Fintype.card_fin]
      have hcompl_pos : 0 < (Finset.univ \ s).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, hscard]; omega
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hcompl_pos
      have hk_not : ∀ i : Fin (M - t), ι i ≠ k := fun i hi ↦
        (Finset.mem_sdiff.mp hk).2 (hi ▸ Finset.mem_image_of_mem ι (Finset.mem_univ i))
      let j₀ : Fin n := ⟨0, hn⟩
      let X' : Matrix (Fin M) (Fin n) (ZMod 2) :=
        Matrix.of fun i j ↦ if i = k ∧ j = j₀ then X k j₀ + 1 else X i j
      have hflip_ne : X k j₀ ≠ X k j₀ + 1 :=
        (by decide : ∀ a : ZMod 2, a ≠ a + 1) (X k j₀)
      refine ⟨X, hX, X', matrixEntryHammingDist_single_update X k j₀ hflip_ne, ι, fun i j ↦ ?_⟩
      have hnot : ¬ (ι i = k ∧ j = j₀) := fun ⟨hi, _⟩ ↦ hk_not i hi
      simp [X', hnot, hR_eq i j]
    · obtain ⟨i₀, j₀, hne, heq⟩ := (matrixEntryHammingDist_eq_one_iff _ _).mp h1
      simp only [Matrix.of_apply] at hne heq
      let X' : Matrix (Fin M) (Fin n) (ZMod 2) :=
        Matrix.of fun i j ↦ if i = ι i₀ ∧ j = j₀ then R i₀ j₀ else X i j
      refine ⟨X, hX, X', matrixEntryHammingDist_single_update X (ι i₀) j₀ hne, ι, fun i j ↦ ?_⟩
      by_cases hij : i = i₀ ∧ j = j₀
      · obtain ⟨rfl, rfl⟩ := hij; simp [X']
      · have hnot : ¬ (ι i = ι i₀ ∧ j = j₀) := fun ⟨hi, hj⟩ ↦ hij ⟨ι.injective hi, hj⟩
        simp only [X', Matrix.of_apply, hnot, ↓reduceIte]
        exact (heq i j (fun hp ↦ hij ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩)).symm
  · rintro ⟨X, hX, X', hdist, ι, hR_eq⟩
    refine ⟨htM, X, hX, ι, ?_⟩
    rw [matrixEntryHammingDist_def]
    let f : Fin (M - t) × Fin n → Fin M × Fin n := fun p ↦ (ι p.1, p.2)
    have hf_inj : Function.Injective f := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h ↦
      Prod.ext (ι.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
    have hmap_sub : (Finset.univ.filter fun p : Fin (M - t) × Fin n ↦
        (Matrix.of fun i j ↦ X (ι i) j) p.1 p.2 ≠ R p.1 p.2).image f ⊆
        Finset.univ.filter fun q : Fin M × Fin n ↦ X q.1 q.2 ≠ X' q.1 q.2 := by
      rintro q hq
      rw [Finset.mem_image] at hq
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := hq
      rw [Finset.mem_filter] at hij ⊢
      exact ⟨Finset.mem_univ _, by simpa [f, hR_eq i j] using hij.2⟩
    calc (Finset.univ.filter fun p : Fin (M - t) × Fin n ↦
            (Matrix.of fun i j ↦ X (ι i) j) p.1 p.2 ≠ R p.1 p.2).card
        = ((Finset.univ.filter fun p : Fin (M - t) × Fin n ↦
            (Matrix.of fun i j ↦ X (ι i) j) p.1 p.2 ≠ R p.1 p.2).image f).card :=
          (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ (Finset.univ.filter fun q : Fin M × Fin n ↦ X q.1 q.2 ≠ X' q.1 q.2).card :=
          Finset.card_le_card hmap_sub
      _ ≤ 1 := hdist.le

/-- A code $C \subseteq [0, M]^n$ corrects $t$ strand losses and $1$ substitution
($\mathcal{C}_{t,1}^{\mathbb{L}, \mathbb{S}}$) if distinct codewords have disjoint
`strandLossSubBall M n t` error balls. -/
def IsStrandLossSubCode (M n t : ℕ) (C : Set (Fin n → Fin (M + 1))) : Prop :=
  IsErrorCode (strandLossSubBall M n t) C

/-- Definitional unfolding of `IsStrandLossSubCode`. -/
theorem isStrandLossSubCode_def (M n t : ℕ) (C : Set (Fin n → Fin (M + 1))) :
    IsStrandLossSubCode M n t C = IsErrorCode (strandLossSubBall M n t) C :=
  rfl

/-- Equivalence characterization of `IsStrandLossSubCode`. -/
@[simp, grind =]
theorem isStrandLossSubCode_iff {M n t : ℕ} {C : Set (Fin n → Fin (M + 1))} :
    IsStrandLossSubCode M n t C ↔
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (strandLossSubBall M n t x) (strandLossSubBall M n t y) :=
  Iff.rfl

/-- Maximum cardinality $A_n^{\mathbb{L}, \mathbb{S}}(M, t)$ of a code correcting $t$ strand
losses and $1$ substitution in $[0, M]^n$. -/
noncomputable def maxStrandLossSubCodeCard (M n t : ℕ) : ℕ :=
  maxErrorCodeCard (strandLossSubBall M n t)

/-- Definitional unfolding of `maxStrandLossSubCodeCard`. -/
theorem maxStrandLossSubCodeCard_def (M n t : ℕ) :
    maxStrandLossSubCodeCard M n t = maxErrorCodeCard (strandLossSubBall M n t) :=
  rfl

/-- A binary code $\mathcal{C}_H \subseteq \mathbb{F}_2^n$ corrects any single substitution if
and only if any two distinct codewords have Hamming distance at least $3$. -/
theorem isSingleSubCode_iff_three_le_hammingDist {n : ℕ} (C_H : Set (Fin n → ZMod 2)) :
    (∀ u ∈ C_H, ∀ v ∈ C_H, u ≠ v →
      Disjoint {w | hammingDist u w ≤ 1} {w | hammingDist v w ≤ 1}) ↔
      (∀ u ∈ C_H, ∀ v ∈ C_H, u ≠ v → 3 ≤ hammingDist u v) := by
  constructor
  · intro hdisj u hu v hv hne
    by_contra hlt
    have hle2 : hammingDist u v ≤ 2 := by omega
    let S : Finset (Fin n) := Finset.univ.filter fun j ↦ u j ≠ v j
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (hammingDist_pos.mpr hne)
    let w : Fin n → ZMod 2 := Function.update u j₀ (v j₀)
    have huw : hammingDist u w ≤ 1 := by
      rw [hammingDist]
      have hsub : (Finset.univ.filter fun j ↦ u j ≠ w j) ⊆ {j₀} := by
        intro j hj; rw [Finset.mem_filter] at hj; rw [Finset.mem_singleton]
        by_contra hjj₀; exact hj.2 (Function.update_of_ne hjj₀ (v j₀) u).symm
      exact (Finset.card_le_card hsub).trans (by simp)
    have hvw : hammingDist v w ≤ 1 := by
      rw [hammingDist]
      have hsub : (Finset.univ.filter fun j ↦ v j ≠ w j) ⊆ S.erase j₀ := by
        intro j hj; rw [Finset.mem_filter] at hj
        by_cases hjj₀ : j = j₀
        · subst hjj₀; simp [w] at hj
        · dsimp only [w] at hj; rw [Function.update_of_ne hjj₀] at hj
          exact Finset.mem_erase.mpr ⟨hjj₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.2.symm⟩⟩
      have herase : (S.erase j₀).card = S.card - 1 := Finset.card_erase_of_mem hj₀
      have hScard : S.card = hammingDist u v := rfl
      exact (Finset.card_le_card hsub).trans (by omega)
    exact Set.disjoint_left.mp (hdisj u hu v hv hne) huw hvw
  · intro hdist u hu v hv hne
    rw [Set.disjoint_left]
    intro w huw hvw
    rw [Set.mem_ofPred_eq] at huw hvw
    have h3 := hdist u hu v hv hne
    have htri := hammingDist_triangle u w v
    rw [hammingDist_comm w v] at htri
    omega

/-- Combined $t$-strand-loss and $1$-substitution code $\mathcal{C}_{t,1}^{\mathbb{L}, \mathbb{S}}$
built from a binary single-substitution-correcting code $\mathcal{C}_H \subseteq \mathbb{F}_2^n$:
all $\mathbf{c} \in [0, M]^n$ with $c_j \equiv 0 \pmod{t + 1}$ and
$(\mathbf{c} / (t + 1)) \bmod 2 \in \mathcal{C}_H$. -/
def strandLossSubCode (M n t : ℕ) (C_H : Set (Fin n → ZMod 2)) :
    Set (Fin n → Fin (M + 1)) :=
  {c | (∀ j : Fin n, (c j).val % (t + 1) = 0) ∧
    (fun j : Fin n ↦ (((c j).val / (t + 1) : ℕ) : ZMod 2)) ∈ C_H}

/-- Definitional unfolding of `strandLossSubCode`. -/
theorem strandLossSubCode_def (M n t : ℕ) (C_H : Set (Fin n → ZMod 2)) :
    strandLossSubCode M n t C_H =
      {c | (∀ j : Fin n, (c j).val % (t + 1) = 0) ∧
        (fun j : Fin n ↦ (((c j).val / (t + 1) : ℕ) : ZMod 2)) ∈ C_H} :=
  rfl

/-- Membership characterization for `strandLossSubCode`. -/
@[simp, grind =]
theorem mem_strandLossSubCode_iff {M n t : ℕ} {C_H : Set (Fin n → ZMod 2)}
    {c : Fin n → Fin (M + 1)} :
    c ∈ strandLossSubCode M n t C_H ↔
      (∀ j : Fin n, (c j).val % (t + 1) = 0) ∧
      (fun j : Fin n ↦ (((c j).val / (t + 1) : ℕ) : ZMod 2)) ∈ C_H :=
  Iff.rfl

/-- For $t < M$, every codeword of the binary base code $\mathcal{C}_H$ embeds into
`strandLossSubCode M n t C_H` via $u_j \mapsto u_j (t + 1)$, so
$|\mathcal{C}_H| \le |\mathcal{C}_{t,1}^{\mathbb{L}, \mathbb{S}}|$. -/
theorem ncard_le_ncard_strandLossSubCode {M n t : ℕ} (ht_lt : t < M)
    (C_H : Set (Fin n → ZMod 2)) :
    C_H.ncard ≤ (strandLossSubCode M n t C_H).ncard := by
  let lift : (Fin n → ZMod 2) → (Fin n → Fin (M + 1)) := fun u j ↦
    ⟨(u j).val * (t + 1), by
      have hu : (u j).val ≤ 1 := zmod_two_val_le_one (u j)
      have hmul : (u j).val * (t + 1) ≤ 1 * (t + 1) := Nat.mul_le_mul_right (t + 1) hu
      omega⟩
  have hinj : Function.Injective lift := by
    intro u v huv; ext j
    have hj : (u j).val * (t + 1) = (v j).val * (t + 1) := congrArg Fin.val (congrFun huv j)
    exact ZMod.val_injective 2 (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos t) hj)
  have hmaps : Set.MapsTo lift C_H (strandLossSubCode M n t C_H) := by
    intro u hu
    refine ⟨fun j ↦ Nat.mul_mod_left (u j).val (t + 1), ?_⟩
    have heq : (fun j : Fin n ↦ ((((lift u j).val / (t + 1) : ℕ) : ZMod 2))) = u := by
      ext j; simp [lift, Nat.mul_div_cancel _ (Nat.succ_pos t)]
    rwa [heq]
  exact Set.ncard_le_ncard_of_injOn lift hmaps hinj.injOn (Set.toFinite _)

/-- Explicit decoder for the combined $t$-strand-loss and $1$-substitution code
`strandLossSubCode M n t C_H`:
1. Sum each column of $R \in \mathbb{F}_2^{(M - t) \times n}$ to obtain $\mathbf{r}$.
2. Round up each $r_j$ to the next multiple of $t + 1$:
   $y_j = \lceil r_j / (t + 1) \rceil (t + 1)$.
3. Decode the binary vector $w_j = (y_j / (t + 1)) \bmod 2$ to the nearest codeword
   $\mathbf{u} \in \mathcal{C}_H$.
4. At any coordinate $j$ with $w_j \neq u_j$, set $c_j = r_j + t + 1$ if $y_j = r_j$ and
   $c_j = r_j - 1$ otherwise; keep $c_j = y_j$ elsewhere. -/
noncomputable def decodeStrandLossSub (M n t : ℕ) (C_H : Set (Fin n → ZMod 2))
    (R : Matrix (Fin (M - t)) (Fin n) (ZMod 2)) : Fin n → Fin (M + 1) := by
  classical
  let r : Fin n → ℕ := fun j ↦ ∑ i : Fin (M - t), (R i j).val
  let y : Fin n → ℕ := fun j ↦ ((r j + t) / (t + 1)) * (t + 1)
  let w : Fin n → ZMod 2 := fun j ↦ (((y j / (t + 1) : ℕ) : ZMod 2))
  exact if hex : ∃ u ∈ C_H, hammingDist u w ≤ 1 then
    let u := Classical.choose hex
    let val : Fin n → ℕ := fun j ↦
      if w j = u j then y j else if y j = r j then r j + t + 1 else r j - 1
    if hbound : ∀ j : Fin n, val j < M + 1 then
      fun j ↦ ⟨val j, hbound j⟩
    else
      fun _ ↦ 0
  else
    fun _ ↦ 0

private lemma col_sum_sub_le_and_le_of_orderEmb {M n t : ℕ} (htM : t ≤ M)
    {c : Fin n → Fin (M + 1)} {X : Matrix (Fin M) (Fin n) (ZMod 2)}
    (hX : X ∈ matrixSet M n c) (ι : Fin (M - t) ↪o Fin M) (j : Fin n) :
    (c j).val - t ≤ (∑ i : Fin (M - t), (X (ι i) j).val) ∧
      (∑ i : Fin (M - t), (X (ι i) j).val) ≤ (c j).val := by
  let s : Finset (Fin M) := Finset.univ.image ι
  have hsum_img : (∑ i : Fin (M - t), (X (ι i) j).val) = ∑ k ∈ s, (X k j).val := by
    rw [Finset.sum_image]; intro a _ b _ h; exact ι.injective h
  have hsplit : (∑ k : Fin M, (X k j).val) =
      (∑ k ∈ s, (X k j).val) + ∑ k ∈ Finset.univ \ s, (X k j).val := by
    rw [← Finset.sum_sdiff (Finset.subset_univ s), add_comm]
  have hcol := hX j
  have hcompl_card : (Finset.univ \ s).card = t := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ ι.injective, Finset.card_univ, Fintype.card_fin]; omega
  have hcompl_le : (∑ k ∈ Finset.univ \ s, (X k j).val) ≤ t := by
    calc ∑ k ∈ Finset.univ \ s, (X k j).val
        ≤ ∑ _ ∈ Finset.univ \ s, 1 := Finset.sum_le_sum fun k _ ↦ zmod_two_val_le_one (X k j)
      _ = t := by simp [hcompl_card]
  omega

private lemma col_sum_diff_le_hammingDist {m : ℕ} (u v : Fin m → ZMod 2) :
    ((∑ i : Fin m, (u i).val : ℕ) : ℤ) - ((∑ i : Fin m, (v i).val : ℕ) : ℤ) ≤
      (hammingDist u v : ℤ) ∧
    ((∑ i : Fin m, (v i).val : ℕ) : ℤ) - ((∑ i : Fin m, (u i).val : ℕ) : ℤ) ≤
      (hammingDist u v : ℤ) := by
  have hle : ∀ a b : Fin m → ZMod 2,
      ((∑ i : Fin m, (a i).val : ℕ) : ℤ) - ((∑ i : Fin m, (b i).val : ℕ) : ℤ) ≤
        (hammingDist a b : ℤ) := by
    intro a b; rw [hammingDist, Finset.card_filter]; push_cast; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases zmod_two_cases (a i) with ha | ha <;> rcases zmod_two_cases (b i) with hb | hb <;>
      · rw [ha, hb]; decide
  exact ⟨hle u v, by rw [hammingDist_comm]; exact hle v u⟩

private lemma round_up_mul_eq_of_between {k t r : ℕ}
    (hlo : k * (t + 1) - t ≤ r) (hhi : r ≤ k * (t + 1)) :
    ((r + t) / (t + 1)) * (t + 1) = k * (t + 1) := by
  cases k with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0
    simp [Nat.div_eq_of_lt (Nat.lt_succ_self t)]
  | succ k' =>
    have h1 : (k' + 1) * (t + 1) ≤ r + t := by
      rw [Nat.succ_mul] at hlo
      have hle : k' * (t + 1) + 1 ≤ r := by omega
      nlinarith
    have h2 : r + t < (k' + 2) * (t + 1) := by nlinarith
    have hdiv : (r + t) / (t + 1) = k' + 1 := le_antisymm
      ((Nat.lt_succ_iff).mp ((Nat.div_lt_iff_lt_mul (Nat.succ_pos t)).mpr h2))
      ((Nat.le_div_iff_mul_le (Nat.succ_pos t)).mpr h1)
    rw [hdiv]

private lemma zmod_two_succ_ne (k : ℕ) :
    (((k + 1 : ℕ) : ZMod 2)) ≠ ((k : ℕ) : ZMod 2) := by
  intro h; have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hval; omega

/-- Exact decoding recovery for `decodeStrandLossSub`: for $1 \le t < M$ and a binary base code
$\mathcal{C}_H$ of minimum distance at least $3$, every received matrix
$R \in B_{t,1}^{\mathbb{L}, \mathbb{S}}(\mathbf{c})$ of a codeword
$\mathbf{c} \in \mathcal{C}_{t,1}^{\mathbb{L}, \mathbb{S}}$ decodes to $\mathbf{c}$. -/
theorem decodeStrandLossSub_eq_of_mem_strandLossSubBall {M n t : ℕ}
    (ht_pos : 1 ≤ t) (ht_lt : t < M) {C_H : Set (Fin n → ZMod 2)}
    (hCH : ∀ u ∈ C_H, ∀ v ∈ C_H, u ≠ v → 3 ≤ hammingDist u v)
    {c : Fin n → Fin (M + 1)} (hc : c ∈ strandLossSubCode M n t C_H)
    {R : Matrix (Fin (M - t)) (Fin n) (ZMod 2)} (hR : R ∈ strandLossSubBall M n t c) :
    decodeStrandLossSub M n t C_H R = c := by
  classical
  have htM : t ≤ M := ht_lt.le
  obtain ⟨hc_mod, hu_mem⟩ := (mem_strandLossSubCode_iff).mp hc
  obtain ⟨_, X, hX, ι, hdist⟩ := (mem_strandLossSubBall_iff).mp hR
  let Xloss : Matrix (Fin (M - t)) (Fin n) (ZMod 2) := Matrix.of fun i j ↦ X (ι i) j
  let s : Fin n → ℕ := fun j ↦ ∑ i : Fin (M - t), (Xloss i j).val
  let r : Fin n → ℕ := fun j ↦ ∑ i : Fin (M - t), (R i j).val
  let y : Fin n → ℕ := fun j ↦ ((r j + t) / (t + 1)) * (t + 1)
  let w : Fin n → ZMod 2 := fun j ↦ (((y j / (t + 1) : ℕ) : ZMod 2))
  let u : Fin n → ZMod 2 := fun j ↦ (((c j).val / (t + 1) : ℕ) : ZMod 2)
  have hcol_dist : (∑ j : Fin n, hammingDist (fun i ↦ Xloss i j) (fun i ↦ R i j)) ≤ 1 := by
    rw [← matrixEntryHammingDist_eq_sum_col]; exact hdist
  have hcoord_cases : ∀ j : Fin n,
      (hammingDist (fun i ↦ Xloss i j) (fun i ↦ R i j) = 0 →
        y j = (c j).val ∧ w j = u j) ∧
      (hammingDist (fun i ↦ Xloss i j) (fun i ↦ R i j) ≤ 1 →
        (y j = (c j).val ∧ w j = u j) ∨
        (w j ≠ u j ∧ y j = r j ∧ r j + t + 1 = (c j).val) ∨
        (w j ≠ u j ∧ y j ≠ r j ∧ r j - 1 = (c j).val)) := by
    intro j
    obtain ⟨hslo, hshi⟩ := col_sum_sub_le_and_le_of_orderEmb htM hX ι j
    obtain ⟨hd1, hd2⟩ := col_sum_diff_le_hammingDist (fun i ↦ Xloss i j) (fun i ↦ R i j)
    change (c j).val - t ≤ s j at hslo; change s j ≤ (c j).val at hshi
    change ((s j : ℤ) - (r j : ℤ)) ≤ (hammingDist (fun i ↦ Xloss i j) (fun i ↦ R i j) : ℤ) at hd1
    change ((r j : ℤ) - (s j : ℤ)) ≤ (hammingDist (fun i ↦ Xloss i j) (fun i ↦ R i j) : ℤ) at hd2
    obtain ⟨k, hck⟩ : ∃ k : ℕ, (c j).val = k * (t + 1) := by
      refine ⟨(c j).val / (t + 1), ?_⟩
      have hdiv := Nat.div_add_mod (c j).val (t + 1); rw [hc_mod j, add_zero, Nat.mul_comm] at hdiv
      exact hdiv.symm
    have huj : u j = ((k : ℕ) : ZMod 2) := by
      simp only [u, hck, Nat.mul_div_cancel _ (Nat.succ_pos t)]
    have hbetween : k * (t + 1) - t ≤ r j → r j ≤ k * (t + 1) →
        y j = (c j).val ∧ w j = u j := by
      intro hlo hhi
      have hy_eq : y j = k * (t + 1) := round_up_mul_eq_of_between hlo hhi
      exact ⟨hy_eq.trans hck.symm, by
        simp only [w, hy_eq, Nat.mul_div_cancel _ (Nat.succ_pos t), huj]⟩
    refine ⟨fun hd0 ↦ hbetween (by omega) (by omega), fun hdle1 ↦ ?_⟩
    by_cases hmid : k * (t + 1) - t ≤ r j ∧ r j ≤ k * (t + 1)
    · exact Or.inl (hbetween hmid.1 hmid.2)
    · rcases lt_or_ge (r j) (k * (t + 1) - t) with hlt | hge
      · right; left
        have hr_eq : r j + t + 1 = k * (t + 1) := by omega
        obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at hr_eq : k ≠ 0)
        have hr_mul : r j = k' * (t + 1) := by rw [hk'] at hr_eq; nlinarith
        have hy_eq : y j = k' * (t + 1) := by
          simpa [y, hr_mul] using
            round_up_mul_eq_of_between (k := k') (t := t) (r := k' * (t + 1)) (by omega) le_rfl
        have hwu : w j ≠ u j := by
          simp only [w, hy_eq, Nat.mul_div_cancel _ (Nat.succ_pos t), huj, hk']
          exact (zmod_two_succ_ne k').symm
        exact ⟨hwu, hy_eq.trans hr_mul.symm, hr_eq.trans hck.symm⟩
      · right; right
        have hr_eq : r j = k * (t + 1) + 1 := by omega
        have hy_eq : y j = (k + 1) * (t + 1) := by
          have hsum_t : r j + t = (k + 1) * (t + 1) := by nlinarith
          simp only [y, hsum_t, Nat.mul_div_cancel _ (Nat.succ_pos t)]
        have hwu : w j ≠ u j := by
          simp only [w, hy_eq, Nat.mul_div_cancel _ (Nat.succ_pos t), huj]
          exact zmod_two_succ_ne k
        have hy_ne_r : y j ≠ r j := by rw [hy_eq, hr_eq]; nlinarith
        exact ⟨hwu, hy_ne_r, by omega⟩
  have huw_le : hammingDist u w ≤ 1 := by
    rw [hammingDist]
    have hsub : (Finset.univ.filter fun j : Fin n ↦ u j ≠ w j) ⊆
        Finset.univ.filter fun j : Fin n ↦
          hammingDist (fun i ↦ Xloss i j) (fun i ↦ R i j) ≠ 0 := by
      intro j hj; rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ j, fun hd0 ↦ hj.2 ((hcoord_cases j).1 hd0).2.symm⟩
    have hcard_nz : (Finset.univ.filter fun j : Fin n ↦
        hammingDist (fun i ↦ Xloss i j) (fun i ↦ R i j) ≠ 0).card ≤ 1 := by
      calc (Finset.univ.filter fun j : Fin n ↦
              hammingDist (fun i ↦ Xloss i j) (fun i ↦ R i j) ≠ 0).card
          ≤ ∑ j : Fin n, hammingDist (fun i ↦ Xloss i j) (fun i ↦ R i j) := by
            rw [Finset.card_filter]; refine Finset.sum_le_sum fun j _ ↦ ?_
            split_ifs with h
            · exact Nat.pos_of_ne_zero h
            · exact Nat.zero_le _
        _ ≤ 1 := hcol_dist
    exact (Finset.card_le_card hsub).trans hcard_nz
  have hex : ∃ u' ∈ C_H, hammingDist u' w ≤ 1 := ⟨u, hu_mem, huw_le⟩
  have hchoose_eq : Classical.choose hex = u := by
    have hspec := Classical.choose_spec hex; by_contra hne
    have h3 := hCH (Classical.choose hex) hspec.1 u hu_mem hne
    have htri := hammingDist_triangle (Classical.choose hex) w u
    rw [hammingDist_comm w u] at htri; omega
  let val : Fin n → ℕ := fun j ↦
    if w j = Classical.choose hex j then y j else if y j = r j then r j + t + 1 else r j - 1
  have hval_eq : ∀ j : Fin n, val j = (c j).val := by
    intro j
    have hj_dist : hammingDist (fun i ↦ Xloss i j) (fun i ↦ R i j) ≤ 1 :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hcol_dist
    dsimp only [val]; rw [hchoose_eq]
    rcases (hcoord_cases j).2 hj_dist with ⟨hyc, hwu⟩ | ⟨hwu, hyr, hrc⟩ | ⟨hwu, hyr, hrc⟩
    · simp [hwu, hyc]
    · simp [hwu, hyr, hrc]
    · simp [hwu, hyr, hrc]
  have hbound : ∀ j : Fin n, val j < M + 1 := fun j ↦ (hval_eq j).symm ▸ (c j).isLt
  dsimp only [decodeStrandLossSub]
  split_ifs with h1
  · ext j; exact hval_eq j
  · exact absurd hex h1

/-- For $1 \le t < M$ and any binary single-substitution-correcting code
$\mathcal{C}_H \subseteq \mathbb{F}_2^n$ (with pairwise distance at least $3$),
`strandLossSubCode M n t C_H` corrects $t$ strand losses and $1$ substitution. -/
theorem strandLossSubCode_isStrandLossSubCode {M n t : ℕ}
    (ht_pos : 1 ≤ t) (ht_lt : t < M) {C_H : Set (Fin n → ZMod 2)}
    (hCH : ∀ u ∈ C_H, ∀ v ∈ C_H, u ≠ v → 3 ≤ hammingDist u v) :
    IsStrandLossSubCode M n t (strandLossSubCode M n t C_H) := by
  rw [isStrandLossSubCode_iff]
  intro c hc c' hc' hne
  rw [Set.disjoint_left]
  intro R hRc hRc'
  exact hne ((decodeStrandLossSub_eq_of_mem_strandLossSubBall ht_pos ht_lt hCH hc hRc).symm.trans
    (decodeStrandLossSub_eq_of_mem_strandLossSubBall ht_pos ht_lt hCH hc' hRc'))

/-- Disjoint-ball formulation: for $1 \le t < M$ and any binary code
$\mathcal{C}_H \subseteq \mathbb{F}_2^n$ with pairwise disjoint unit Hamming balls,
`strandLossSubCode M n t C_H` corrects $t$ strand losses and $1$ substitution. -/
theorem strandLossSubCode_isStrandLossSubCode_of_singleSub {M n t : ℕ}
    (ht_pos : 1 ≤ t) (ht_lt : t < M) {C_H : Set (Fin n → ZMod 2)}
    (hCH : ∀ u ∈ C_H, ∀ v ∈ C_H, u ≠ v →
      Disjoint {w | hammingDist u w ≤ 1} {w | hammingDist v w ≤ 1}) :
    IsStrandLossSubCode M n t (strandLossSubCode M n t C_H) :=
  strandLossSubCode_isStrandLossSubCode ht_pos ht_lt
    ((isSingleSubCode_iff_three_le_hammingDist C_H).mp hCH)

/-- Minimum-distance formulation: for $1 \le t < M$ and any binary code
$\mathcal{C}_H \subseteq \mathbb{F}_2^n$ with `3 ≤ Set.hammingMinDist C_H`,
`strandLossSubCode M n t C_H` corrects $t$ strand losses and $1$ substitution. -/
theorem strandLossSubCode_isStrandLossSubCode_of_hammingMinDist {M n t : ℕ}
    (ht_pos : 1 ≤ t) (ht_lt : t < M) {C_H : Set (Fin n → ZMod 2)}
    (hmin : 3 ≤ Set.hammingMinDist C_H) :
    IsStrandLossSubCode M n t (strandLossSubCode M n t C_H) :=
  strandLossSubCode_isStrandLossSubCode ht_pos ht_lt
    (fun _ hu _ hv hne ↦ hmin.trans (Set.hammingMinDist_le hu hv hne))

/-! ### Canonical binary Hamming and repetition code instantiations -/

/-- Canonical index equivalence between `Fin (2 ^ m - 1)` and `TauCeti.NonzeroBitVec m`. -/
noncomputable def finEquivNonzeroBitVec (m : ℕ) :
    Fin (2 ^ m - 1) ≃ TauCeti.NonzeroBitVec m :=
  Fintype.equivFinOfCardEq (TauCeti.card_nonzeroBitVec m) |>.symm

/-- Definitional unfolding of `finEquivNonzeroBitVec`. -/
theorem finEquivNonzeroBitVec_def (m : ℕ) :
    finEquivNonzeroBitVec m =
      (Fintype.equivFinOfCardEq (TauCeti.card_nonzeroBitVec m)).symm :=
  rfl

/-- The canonical binary Hamming code `TauCeti.binaryHammingCode m` of length $2^m - 1$
transferred onto `Fin (2 ^ m - 1) → ZMod 2`. -/
noncomputable def binaryHammingFinCode (m : ℕ) : Set (Fin (2 ^ m - 1) → ZMod 2) :=
  {u | (fun v : TauCeti.NonzeroBitVec m ↦ u ((finEquivNonzeroBitVec m).symm v)) ∈
    (TauCeti.binaryHammingCode m : Set (TauCeti.NonzeroBitVec m → ZMod 2))}

/-- Definitional unfolding of `binaryHammingFinCode`. -/
theorem binaryHammingFinCode_def (m : ℕ) :
    binaryHammingFinCode m =
      {u : Fin (2 ^ m - 1) → ZMod 2 |
        (fun v : TauCeti.NonzeroBitVec m ↦ u ((finEquivNonzeroBitVec m).symm v)) ∈
          (TauCeti.binaryHammingCode m : Set (TauCeti.NonzeroBitVec m → ZMod 2))} :=
  rfl

/-- Membership characterization for `binaryHammingFinCode`. -/
@[simp, grind =]
theorem mem_binaryHammingFinCode_iff {m : ℕ} {u : Fin (2 ^ m - 1) → ZMod 2} :
    u ∈ binaryHammingFinCode m ↔
      (fun v : TauCeti.NonzeroBitVec m ↦ u ((finEquivNonzeroBitVec m).symm v)) ∈
        (TauCeti.binaryHammingCode m : Set (TauCeti.NonzeroBitVec m → ZMod 2)) :=
  Iff.rfl

private lemma hammingDist_comp_equiv {α β γ : Type*} [Fintype α] [Fintype β]
    [DecidableEq γ] (e : β ≃ α) (u v : α → γ) :
    hammingDist (u ∘ e) (v ∘ e) = hammingDist u v := by
  classical
  rw [hammingDist, hammingDist]
  refine Finset.card_nbij (fun b ↦ e b) ?_ e.injective.injOn ?_
  · intro b hb
    rw [Finset.mem_coe, Finset.mem_filter] at hb ⊢
    exact ⟨Finset.mem_univ _, hb.2⟩
  · intro a ha
    rw [Finset.mem_coe, Finset.mem_filter] at ha
    exact ⟨e.symm a, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa using ha.2⟩), e.apply_symm_apply a⟩

/-- For every $m \ge 2$ and $1 \le t < M$, instantiating `strandLossSubCode` with the canonical
binary Hamming code $\mathcal{H}_m$ (`TauCeti.binaryHammingCode m`) yields a code correcting $t$
strand losses and $1$ substitution. -/
theorem strandLossSubCode_binaryHammingFinCode_isStrandLossSubCode {M m t : ℕ}
    (hm : 2 ≤ m) (ht_pos : 1 ≤ t) (ht_lt : t < M) :
    IsStrandLossSubCode M (2 ^ m - 1) t
      (strandLossSubCode M (2 ^ m - 1) t (binaryHammingFinCode m)) := by
  refine strandLossSubCode_isStrandLossSubCode ht_pos ht_lt fun u hu v hv hne ↦ ?_
  have hne' :
      (fun w : TauCeti.NonzeroBitVec m ↦ u ((finEquivNonzeroBitVec m).symm w)) ≠
      (fun w : TauCeti.NonzeroBitVec m ↦ v ((finEquivNonzeroBitVec m).symm w)) := by
    intro h
    apply hne
    ext j
    have hj := congrFun h (finEquivNonzeroBitVec m j)
    simpa using hj
  have hdist := Set.hammingMinDist_le
    ((mem_binaryHammingFinCode_iff).mp hu) ((mem_binaryHammingFinCode_iff).mp hv) hne'
  rw [TauCeti.hammingMinDist_binaryHammingCode hm] at hdist
  have heq : hammingDist u v =
      hammingDist
        (fun w : TauCeti.NonzeroBitVec m ↦ u ((finEquivNonzeroBitVec m).symm w))
        (fun w : TauCeti.NonzeroBitVec m ↦ v ((finEquivNonzeroBitVec m).symm w)) := by
    symm
    exact hammingDist_comp_equiv (finEquivNonzeroBitVec m).symm u v
  omega

/-- Exact cardinality of `binaryHammingFinCode m`: $2^{2^m - 1 - m}$. -/
theorem ncard_binaryHammingFinCode_eq (m : ℕ) :
    (binaryHammingFinCode m).ncard = 2 ^ (2 ^ m - 1 - m) := by
  have himg : (fun x : TauCeti.NonzeroBitVec m → ZMod 2 ↦
      fun j : Fin (2 ^ m - 1) ↦ x (finEquivNonzeroBitVec m j)) ''
        (TauCeti.binaryHammingCode m : Set (TauCeti.NonzeroBitVec m → ZMod 2)) =
      binaryHammingFinCode m := by
    ext u
    rw [Set.mem_image, mem_binaryHammingFinCode_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      convert hx using 1
      ext w
      simp
    · intro hu
      refine ⟨fun w ↦ u ((finEquivNonzeroBitVec m).symm w), hu, ?_⟩
      ext j
      simp
  have hinj : Function.Injective
      (fun (x : TauCeti.NonzeroBitVec m → ZMod 2) (j : Fin (2 ^ m - 1)) ↦
        x (finEquivNonzeroBitVec m j)) := by
    intro x y hxy
    ext w
    have hw := congrFun hxy ((finEquivNonzeroBitVec m).symm w)
    simpa using hw
  rw [← himg, Set.ncard_image_of_injective _ hinj, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe,
    TauCeti.natCard_binaryHammingCode m]

/-- Cardinality lower bound for `strandLossSubCode` instantiated on the canonical binary Hamming
code $\mathcal{H}_m$: for $t < M$,
$2^{2^m - 1 - m} \le |\mathcal{C}_{t,1}^{\mathbb{L}, \mathbb{S}}(\mathcal{H}_m)|$. -/
theorem ncard_strandLossSubCode_binaryHammingFinCode_ge {M m t : ℕ} (ht_lt : t < M) :
    2 ^ (2 ^ m - 1 - m) ≤
      (strandLossSubCode M (2 ^ m - 1) t (binaryHammingFinCode m)).ncard := by
  rw [← ncard_binaryHammingFinCode_eq m]
  exact ncard_le_ncard_strandLossSubCode ht_lt (binaryHammingFinCode m)

/-- Concrete Hamming-code witness: at $m = 2$ ($n = 3$), $M = 2$, and $t = 1$,
`strandLossSubCode 2 3 1 (binaryHammingFinCode 2)` corrects $1$ strand loss and $1$ substitution
and has cardinality at least $2$. -/
theorem strandLossSubCode_hamming_two_three_one_witness :
    IsStrandLossSubCode 2 (2 ^ 2 - 1) 1
        (strandLossSubCode 2 (2 ^ 2 - 1) 1 (binaryHammingFinCode 2)) ∧
      2 ≤ (strandLossSubCode 2 (2 ^ 2 - 1) 1 (binaryHammingFinCode 2)).ncard := by
  refine ⟨strandLossSubCode_binaryHammingFinCode_isStrandLossSubCode
    (by omega) (by omega) (by omega), ?_⟩
  have hge := ncard_strandLossSubCode_binaryHammingFinCode_ge (M := 2) (m := 2) (t := 1) (by omega)
  simpa using hge

/-- Concrete intended-domain witness: for $M = 4$, $n = 3$, $t = 1$ and the binary length-$3$
repetition code $\mathcal{C}_H = \{000, 111\}$, the combined code
$\mathcal{C}_{1,1}^{\mathbb{L}, \mathbb{S}}$ corrects $1$ strand loss and $1$ substitution and has
cardinality $9$. -/
theorem strandLossSubCode_four_three_one_witness :
    IsStrandLossSubCode 4 3 1
        (strandLossSubCode 4 3 1
          (TauCeti.repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2))) ∧
      (strandLossSubCode 4 3 1
        (TauCeti.repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2))).ncard = 9 := by
  refine ⟨?_, ?_⟩
  · refine strandLossSubCode_isStrandLossSubCode_of_hammingMinDist (by omega) (by omega) ?_
    rw [TauCeti.hammingMinDist_repetitionCode]; simp
  · let S : Finset (Fin 3 → Fin 5) := Finset.univ.filter fun c ↦
      (∀ j : Fin 3, (c j).val % 2 = 0) ∧
      (((c 0).val / 2 : ℕ) : ZMod 2) = (((c 1).val / 2 : ℕ) : ZMod 2) ∧
      (((c 1).val / 2 : ℕ) : ZMod 2) = (((c 2).val / 2 : ℕ) : ZMod 2)
    have hset : strandLossSubCode 4 3 1
        (TauCeti.repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) =
        (S : Set (Fin 3 → Fin 5)) := by
      ext c
      simp only [mem_strandLossSubCode_iff, SetLike.mem_coe, TauCeti.mem_repetitionCode, S,
        Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
      · rintro ⟨a, ha⟩
        exact ⟨(congrFun ha 0).symm.trans (congrFun ha 1),
          (congrFun ha 1).symm.trans (congrFun ha 2)⟩
      · rintro ⟨h01, h12⟩
        refine ⟨(((c 0).val / 2 : ℕ) : ZMod 2), funext fun j ↦ ?_⟩
        fin_cases j <;> simp [h01, h12]
    rw [hset, Set.ncard_coe_finset]
    decide

end StrandLossAndSubstitution

end Papers.arxiv_2404_12868
