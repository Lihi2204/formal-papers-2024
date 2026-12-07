module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taichiro Takagi, "A polynomial bosonic form
   of statistical configuration sums and the odd/even minimal excludant in integer partitions",
   arXiv:2412.19503 (v4), https://arxiv.org/abs/2412.19503, DOI:
   https://doi.org/10.1007/s00026-025-00792-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19503.BosonicRecursion
public import Papers.arxiv_2412_19503.ModularMex
public import PaperLib.RepresentationTheory.Crystal.WordTensor

/-!
# Canonical Partition Functions and Crystal Structure on Bit Sequences

Formalization of Section 4.2 of Taichiro Takagi, *A polynomial bosonic form of
statistical configuration sums and the odd/even minimal excludant in integer partitions*
(`arXiv:2412.19503v4`, `takagi2024_2_revised_eps.tex`).

## Main declarations

- `Papers.arxiv_2412_19503.bitWeight`, `Papers.arxiv_2412_19503.BitSeq`,
  `Papers.arxiv_2412_19503.localH`, `Papers.arxiv_2412_19503.bitEnergy`,
  `Papers.arxiv_2412_19503.bitZ`, `Papers.arxiv_2412_19503.bitZ_eq_qBinom`: bit sequences
  $\mathcal{H}(L,s)$, local energy $H$, energy $E(\eta)$, and $Z_{L,s}(q) = \binom{L}{s}_q$.
- `Papers.arxiv_2412_19503.pathEnc`, `Papers.arxiv_2412_19503.epsilonOne`,
  `Papers.arxiv_2412_19503.BitSeqEps`, `Papers.arxiv_2412_19503.kashiwaraF1Raw`,
  `Papers.arxiv_2412_19503.kashiwaraE1Raw`, `Papers.arxiv_2412_19503.bitSeqEpsEquiv`,
  `Papers.arxiv_2412_19503.wordCrystal_ε_ofFn`,
  `Papers.arxiv_2412_19503.wordCrystal_e_ofFn_eq_some`,
  `Papers.arxiv_2412_19503.wordCrystal_f_ofFn_eq_some`: path encoding $S(\eta)$, depth
  $\varepsilon_1(\eta)$, Kashiwara bijections, and `typeAOneStdCrystal.wordCrystal` bridge.
- `Papers.arxiv_2412_19503.bitZEps`, `Papers.arxiv_2412_19503.bitZEps_eq_sub_intQBinom`,
  `Papers.arxiv_2412_19503.bitZEps_eq_sub_intQBinom_of_two_mul_le`,
  `Papers.arxiv_2412_19503.bitZEps_two_mul_add_a`,
  `Papers.arxiv_2412_19503.prop10_counterexamples`: restricted partition functions
  $Z^{(r)}_{L,s}(q)$, bosonic difference formulas, and sharp domain counterexamples.

## Source correspondence

- `takagi2024_2_revised_eps.tex` (`arXiv:2412.19503v4`,
  Section 4.2):
  - `\eqref{eq:2024july3_9}` and Example 4: `Papers.arxiv_2412_19503.bitWeight`,
    `Papers.arxiv_2412_19503.BitSeq`, `Papers.arxiv_2412_19503.localH`,
    `Papers.arxiv_2412_19503.bitEnergy`, `Papers.arxiv_2412_19503.bitZ`,
    `Papers.arxiv_2412_19503.example4_bitSeq_five_two_energies`,
    `Papers.arxiv_2412_19503.bitZ_five_two`.
  - Proposition `\ref{prop:2024nov27_1}` (`\eqref{eq:2024july3_5}`):
    `Papers.arxiv_2412_19503.BitSeqLastZero`,
    `Papers.arxiv_2412_19503.bitSeqEquivSigmaLastZero`,
    `Papers.arxiv_2412_19503.bitSeqLastZeroEquiv`, `Papers.arxiv_2412_19503.bitZ_rec`,
    `Papers.arxiv_2412_19503.bitZ_eq_bosonicX`, `Papers.arxiv_2412_19503.bitZ_eq_qBinom`.
  - `\eqref{eq:2024nov27_4}`–`\eqref{eq:2024july3_10}` and Figure 4:
    `Papers.arxiv_2412_19503.pathEnc`, `Papers.arxiv_2412_19503.epsilonOne`,
    `Papers.arxiv_2412_19503.BitSeqEps`, `Papers.arxiv_2412_19503.bitSeqEquivSigmaEps`,
    `Papers.arxiv_2412_19503.fig4BitSeq`, `Papers.arxiv_2412_19503.fig4_pathEnc_and_epsilonOne`.
  - Proposition 8, Figure 5, and Remark 4:
    `Papers.arxiv_2412_19503.kashiwaraF1Raw`, `Papers.arxiv_2412_19503.kashiwaraE1Raw`,
    `Papers.arxiv_2412_19503.prop5_f1_cases`, `Papers.arxiv_2412_19503.prop5_e1_cases`,
    `Papers.arxiv_2412_19503.bitSeqEpsEquiv`, `Papers.arxiv_2412_19503.fig5BitSeq`,
    `Papers.arxiv_2412_19503.fig5_kashiwara_and_energy`,
    `Papers.arxiv_2412_19503.wordCrystal_ε_ofFn`, `Papers.arxiv_2412_19503.wordCrystal_φ_ofFn`,
    `Papers.arxiv_2412_19503.wordCrystal_e_ofFn_eq_some`,
    `Papers.arxiv_2412_19503.wordCrystal_f_ofFn_eq_some`.
  - `\eqref{eq:2024oct18_1}`, Proposition 9 (`\label{prop:10}`, `\eqref{eq:2024july3_6}`), and
    Example 5:
    `Papers.arxiv_2412_19503.bitZEps`, `Papers.arxiv_2412_19503.BitSeqPlusLastZero`,
    `Papers.arxiv_2412_19503.bitZEps_zero_rec`,
    `Papers.arxiv_2412_19503.bitZEps_eq_sub_intQBinom`,
    `Papers.arxiv_2412_19503.bitZEps_eq_sub_intQBinom_of_two_mul_le`,
    `Papers.arxiv_2412_19503.bitZEps_two_mul_add_a`,
    `Papers.arxiv_2412_19503.prop10_counterexamples`,
    `Papers.arxiv_2412_19503.example5_slices_five_two`,
    `Papers.arxiv_2412_19503.example5_bitZEps_five_two`.

## Formalization Notes

- Proposition 9 (`\label{prop:10}`, `\eqref{eq:2024july3_6}`) states
  $Z^{(r)}_{L,s}(q) = \binom{L}{s - r}_q - \binom{L}{s - r - 1}_q$ without recording the
  half-domain condition from Propositions 6 and 8. For
  $2s > L + r$ (away from $r = 0, L = 2s - 1$), $\mathcal{H}^{(r)}(L, s) = \emptyset$ while at
  $(2, 2, 0)$ and $(4, 3, 1)$ the RHS is $-q \ne 0$ and $q^2 + q^4 \ne 0$
  (`prop10_counterexamples`); the sharp repair holds under
  $(r = 0 \land 2s \le L + 1) \lor 2s \le L + r$ (`bitZEps_eq_sub_intQBinom`).
-/

public section

namespace Papers.arxiv_2412_19503

open QAnalogue TauCeti TauCeti.NormalCrystal
open scoped Finset Polynomial

/-! ### 1. Bit Sequences, Local Energy, Configuration Energy, and $Z_{L,s}(q)$ -/

section BitSequencesAndEnergy

/-- Number $|\eta| = \sum_{i=1}^{L} \eta_i$ of `true` (`1`) bits in $\eta \in \{0, 1\}^L$. -/
def bitWeight {L : ℕ} (η : Fin L → Bool) : ℕ := (Finset.univ.filter fun i : Fin L ↦ η i).card
theorem bitWeight_def {L : ℕ} (η : Fin L → Bool) :
    bitWeight η = (Finset.univ.filter fun i : Fin L ↦ η i).card := by rfl
@[simp, grind =] theorem bitWeight_zero (η : Fin 0 → Bool) : bitWeight η = 0 := by
  simp [bitWeight_def]
@[simp, grind =] theorem bitWeight_const_false (L : ℕ) : bitWeight (fun _ : Fin L ↦ false) = 0 := by
  simp [bitWeight_def]
@[simp, grind =] theorem bitWeight_const_true (L : ℕ) : bitWeight (fun _ : Fin L ↦ true) = L := by
  simp [bitWeight_def]
theorem bitWeight_le {L : ℕ} (η : Fin L → Bool) : bitWeight η ≤ L :=
  (Finset.card_filter_le _ _).trans (by simp)
/-- Sum representation $|\eta| = \sum_{i : \mathrm{Fin}\,L} \eta_i$. -/
theorem bitWeight_eq_sum {L : ℕ} (η : Fin L → Bool) :
    bitWeight η = ∑ i : Fin L, if η i then 1 else 0 := by rw [bitWeight_def, Finset.card_filter]
theorem bitWeight_snoc {L : ℕ} (η : Fin L → Bool) (b : Bool) :
    bitWeight (Fin.snoc (α := fun _ ↦ Bool) η b) = bitWeight η + if b then 1 else 0 := by
  rw [bitWeight_eq_sum, Fin.sum_univ_castSucc, ← bitWeight_eq_sum]; simp
theorem bitWeight_eq_zero_iff {L : ℕ} {η : Fin L → Bool} :
    bitWeight η = 0 ↔ η = fun _ ↦ false := by
  rw [bitWeight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h _ _ ↦ by simp [h]⟩
  have hi := h (Finset.mem_univ i); cases hη : η i <;> simp_all
theorem bitWeight_eq_self_iff {L : ℕ} {η : Fin L → Bool} :
    bitWeight η = L ↔ η = fun _ ↦ true := by
  have hcard : (Finset.univ : Finset (Fin L)).card = L := by simp
  refine (congrArg (bitWeight η = ·) hcard.symm).to_iff.trans ?_
  rw [bitWeight_def, Finset.card_filter_eq_iff]
  exact ⟨fun h ↦ funext fun i ↦ h i (Finset.mem_univ i), fun h i _ ↦ by simp [h]⟩

/-- Bit sequences $\mathcal{H}(L, s) = \{\eta \in \{0, 1\}^L \mid |\eta| = s\}$. -/
abbrev BitSeq (L s : ℕ) : Type := {η : Fin L → Bool // bitWeight η = s}
theorem isEmpty_bitSeq_of_lt {L s : ℕ} (h : L < s) : IsEmpty (BitSeq L s) :=
  ⟨fun η ↦ absurd (η.2 ▸ bitWeight_le η.1) (by omega)⟩

/-- Local energy $H : \{0, 1\}^2 \to \{0, 1\}$ with $H(0, 1) = 1$ and $0$ otherwise. -/
def localH (a b : Bool) : ℕ := if !a && b then 1 else 0
theorem localH_def (a b : Bool) : localH a b = if !a && b then 1 else 0 := by rfl
@[simp, grind =] theorem localH_false_true : localH false true = 1 := by decide
@[grind =] theorem localH_false_false : localH false false = 0 := by decide
@[grind =] theorem localH_true_false : localH true false = 0 := by decide
@[grind =] theorem localH_true_true : localH true true = 0 := by decide
@[simp, grind =] theorem localH_true_left (b : Bool) : localH true b = 0 := by cases b <;> decide
@[simp, grind =] theorem localH_false_right (a : Bool) : localH a false = 0 := by cases a <;> decide

/-- Configuration energy $E(\eta) = \sum_{j=1}^{L-1} j\, H(\eta_j, \eta_{j+1})$. -/
def bitEnergy {L : ℕ} (η : Fin L → Bool) : ℕ :=
  ∑ j : Fin (L - 1), (j.1 + 1) * localH (η ⟨j.1, by omega⟩) (η ⟨j.1 + 1, by omega⟩)
theorem bitEnergy_def {L : ℕ} (η : Fin L → Bool) : bitEnergy η =
    ∑ j : Fin (L - 1), (j.1 + 1) * localH (η ⟨j.1, by omega⟩) (η ⟨j.1 + 1, by omega⟩) := by rfl
@[simp, grind =] theorem bitEnergy_zero (η : Fin 0 → Bool) : bitEnergy η = 0 := by
  simp [bitEnergy_def]
@[simp, grind =] theorem bitEnergy_one (η : Fin 1 → Bool) : bitEnergy η = 0 := by
  simp [bitEnergy_def]
@[simp, grind =] theorem bitEnergy_const_false (L : ℕ) : bitEnergy (fun _ : Fin L ↦ false) = 0 := by
  simp [bitEnergy_def]
@[simp, grind =] theorem bitEnergy_const_true (L : ℕ) : bitEnergy (fun _ : Fin L ↦ true) = 0 := by
  simp [bitEnergy_def]

private def snocBool {n : ℕ} (η : Fin n → Bool) (b : Bool) : Fin (n + 1) → Bool :=
  fun j ↦ if hj : j.1 < n then η ⟨j.1, hj⟩ else b
private lemma snocBool_eq_snoc {n : ℕ} (η : Fin n → Bool) (b : Bool) :
    snocBool η b = Fin.snoc (α := fun _ ↦ Bool) η b := by
  funext j; exact Fin.lastCases (by simp [snocBool]) (fun i ↦ by simp [snocBool, i.2]) j
theorem bitEnergy_snoc {L : ℕ} (η : Fin (L + 1) → Bool) (b : Bool) :
    bitEnergy (Fin.snoc (α := fun _ ↦ Bool) η b) =
      bitEnergy η + (L + 1) * localH (η (Fin.last L)) b := by
  rw [← snocBool_eq_snoc]
  change (∑ j : Fin (L + 1),
      (j.1 + 1) * localH (snocBool η b ⟨j.1, by omega⟩) (snocBool η b ⟨j.1 + 1, by omega⟩)) = _
  rw [Fin.sum_univ_castSucc]; congr 1
  · rw [bitEnergy_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have := j.2; simp only [Fin.val_castSucc, snocBool, show j.1 < L + 1 by omega,
      show j.1 + 1 < L + 1 by omega, ↓reduceDIte]
  · simp only [Fin.val_last, snocBool, Nat.lt_succ_self L, Nat.lt_irrefl (L + 1), ↓reduceDIte]; rfl
@[simp, grind =] theorem bitEnergy_snoc_false {L : ℕ} (η : Fin L → Bool) :
    bitEnergy (Fin.snoc (α := fun _ ↦ Bool) η false) = bitEnergy η := by
  cases L <;> simp [bitEnergy_snoc]

/-- Canonical partition function $Z_{L,s}(q) = \sum_{\eta \in \mathcal{H}(L,s)} q^{E(\eta)}$. -/
noncomputable def bitZ (R : Type*) [Semiring R] (L s : ℕ) : R[X] :=
  ∑ η : BitSeq L s, Polynomial.X ^ bitEnergy η.1
theorem bitZ_def (R : Type*) [Semiring R] (L s : ℕ) :
    bitZ R L s = ∑ η : BitSeq L s, Polynomial.X ^ bitEnergy η.1 := by rfl
theorem map_bitZ {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (L s : ℕ) :
    (bitZ R L s).map f = bitZ S L s := by simp [bitZ_def, Polynomial.map_sum]
theorem bitZ_eq_zero_of_lt {R : Type*} [Semiring R] {L s : ℕ} (h : L < s) : bitZ R L s = 0 := by
  have := isEmpty_bitSeq_of_lt h; simp [bitZ_def]
@[simp, grind =] theorem bitZ_zero_right (R : Type*) [Semiring R] (L : ℕ) : bitZ R L 0 = 1 := by
  rw [bitZ_def, Finset.sum_eq_single ⟨fun _ ↦ false, bitWeight_const_false L⟩]; · simp
  · exact fun η _ hne ↦ absurd (Subtype.ext (bitWeight_eq_zero_iff.mp η.2)) hne
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
@[simp, grind =] theorem bitZ_self (R : Type*) [Semiring R] (L : ℕ) : bitZ R L L = 1 := by
  rw [bitZ_def, Finset.sum_eq_single ⟨fun _ ↦ true, bitWeight_const_true L⟩]; · simp
  · exact fun η _ hne ↦ absurd (Subtype.ext (bitWeight_eq_self_iff.mp η.2)) hne
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- Cardinality $|\mathcal{H}(5, 2)| = 10$ and explicit energies of all ten elements of
$\mathcal{H}(5, 2)$. -/
theorem example4_bitSeq_five_two_energies :
    Fintype.card (BitSeq 5 2) = 10 ∧
      bitEnergy ![true, true, false, false, false] = 0 ∧
      bitEnergy ![false, true, true, false, false] = 1 ∧
      bitEnergy ![false, false, true, true, false] = 2 ∧
      bitEnergy ![true, false, true, false, false] = 2 ∧
      bitEnergy ![false, false, false, true, true] = 3 ∧
      bitEnergy ![true, false, false, true, false] = 3 ∧
      bitEnergy ![false, true, false, true, false] = 4 ∧
      bitEnergy ![true, false, false, false, true] = 4 ∧
      bitEnergy ![false, true, false, false, true] = 5 ∧
      bitEnergy ![false, false, true, false, true] = 6 := by decide

end BitSequencesAndEnergy

/-! ### 2. Last-Zero Classification and Gaussian Polynomial Formula for $Z_{L,s}(q)$ -/

section LastZeroAndFullPartitionFunction

private lemma bitWeight_comp_cast {M N : ℕ} (h : M = N) (η : Fin N → Bool) :
    bitWeight (η ∘ Fin.cast h) = bitWeight η := by subst h; rfl
private lemma bitEnergy_comp_cast {M N : ℕ} (h : M = N) (η : Fin N → Bool) :
    bitEnergy (η ∘ Fin.cast h) = bitEnergy η := by subst h; rfl
private def extendZeroOnes (m k : ℕ) (ξ : Fin m → Bool) : Fin ((m + 1) + k) → Bool :=
  fun j ↦ if hj : j.1 < m then ξ ⟨j.1, hj⟩ else decide (m < j.1)
private lemma extendZeroOnes_lt {m : ℕ} (k : ℕ) (ξ : Fin m → Bool) (j : Fin ((m + 1) + k))
    (hj : j.1 < m) : extendZeroOnes m k ξ j = ξ ⟨j.1, hj⟩ := by simp [extendZeroOnes, hj]
private lemma extendZeroOnes_eq {m : ℕ} (k : ℕ) (ξ : Fin m → Bool) (j : Fin ((m + 1) + k))
    (hj : j.1 = m) : extendZeroOnes m k ξ j = false := by simp [extendZeroOnes, hj]
private lemma extendZeroOnes_gt {m : ℕ} (k : ℕ) (ξ : Fin m → Bool) (j : Fin ((m + 1) + k))
    (hj : m < j.1) : extendZeroOnes m k ξ j = true := by
  simp [extendZeroOnes, Nat.not_lt.mpr hj.le, hj]
private lemma extendZeroOnes_zero (m : ℕ) (ξ : Fin m → Bool) :
    extendZeroOnes m 0 ξ = Fin.snoc (α := fun _ ↦ Bool) ξ false := by
  rw [← snocBool_eq_snoc]; funext j; dsimp only [extendZeroOnes, snocBool]
  split_ifs with hj
  · rfl
  · have := j.2; exact decide_eq_false (by omega)
private lemma extendZeroOnes_succ (m k : ℕ) (ξ : Fin m → Bool) :
    extendZeroOnes m (k + 1) ξ = Fin.snoc (α := fun _ ↦ Bool) (extendZeroOnes m k ξ) true := by
  rw [← snocBool_eq_snoc]; funext j; dsimp only [extendZeroOnes, snocBool]
  split_ifs with h1 h2
  · rfl
  · omega
  · rfl
  · exact decide_eq_true (by omega)
private lemma bitWeight_extendZeroOnes (m k : ℕ) (ξ : Fin m → Bool) :
    bitWeight (extendZeroOnes m k ξ) = bitWeight ξ + k := by
  induction k with
  | zero => simp [extendZeroOnes_zero, bitWeight_snoc]
  | succ k ih => simp [extendZeroOnes_succ, bitWeight_snoc, ih, Nat.add_assoc]
private lemma bitEnergy_extendZeroOnes_zero (m : ℕ) (ξ : Fin m → Bool) :
    bitEnergy (extendZeroOnes m 0 ξ) = bitEnergy ξ := by simp [extendZeroOnes_zero]
private lemma bitEnergy_extendZeroOnes_pos (m : ℕ) {k : ℕ} (hk : 1 ≤ k) (ξ : Fin m → Bool) :
    bitEnergy (extendZeroOnes m k ξ) = bitEnergy ξ + (m + 1) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); clear hk
  induction k' with
  | zero => rw [extendZeroOnes_succ, bitEnergy_snoc, bitEnergy_extendZeroOnes_zero,
      extendZeroOnes_eq 0 ξ _ (by simp), localH_false_true, mul_one]
  | succ k' ih => rw [extendZeroOnes_succ, bitEnergy_snoc,
      extendZeroOnes_gt (k' + 1) ξ _ (by simp; omega), localH_true_true, mul_zero, add_zero, ih]

/-- Subset $\mathcal{H}_{(k)}(L, s)$ of bit sequences in $\mathcal{H}(L, s)$ whose last `0` is at
1-indexed position $L - k$ (0-indexed position $L - 1 - k$). -/
abbrev BitSeqLastZero (L s k : ℕ) : Type :=
  {η : BitSeq L s // ∃ hlt : L - 1 - k < L,
    η.1 ⟨L - 1 - k, hlt⟩ = false ∧ ∀ j : Fin L, L - 1 - k < j.1 → η.1 j = true}

private lemma exists_lastZero {L s : ℕ} (hs : s < L) (η : BitSeq L s) :
    ∃! k : Fin (s + 1), ∃ hlt : L - 1 - k.1 < L,
      η.1 ⟨L - 1 - k.1, hlt⟩ = false ∧ ∀ j : Fin L, L - 1 - k.1 < j.1 → η.1 j = true := by
  have hne : (Finset.univ.filter fun i : Fin L ↦ η.1 i = false).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    have hall : η.1 = fun _ ↦ true := funext fun i ↦ by
      have := hemp (Finset.mem_univ i); cases hη : η.1 i <;> simp_all
    have hw := η.2; rw [hall, bitWeight_const_true] at hw; omega
  let imax := (Finset.univ.filter fun i : Fin L ↦ η.1 i = false).max' hne
  have himax_lt : imax.1 < L := imax.2
  have himax_false : η.1 imax = false := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
  have himax_gt : ∀ j : Fin L, imax.1 < j.1 → η.1 j = true := fun j hj ↦ by
    cases hη : η.1 j
    · exact absurd (Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hη⟩))
        (not_le.mpr hj)
    · rfl
  have hk_le : L - 1 - imax.1 ≤ s := by
    let g : Fin (L - 1 - imax.1) → Fin L := fun t ↦ ⟨imax.1 + 1 + t.1, by omega⟩
    have hinj : Function.Injective g := fun a b h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp [g] at this; omega)
    have hsub : Finset.univ.image g ⊆ Finset.univ.filter fun j : Fin L ↦ η.1 j := fun j hj ↦ by
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, himax_gt _ (by dsimp [g]; omega)⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, ← bitWeight_def, η.2] at hc
    exact hc
  have hlt0 : L - 1 - (L - 1 - imax.1) < L := by omega
  refine ⟨⟨L - 1 - imax.1, by omega⟩, ⟨hlt0, ?_, fun j hj ↦ himax_gt j (by dsimp at hj; omega)⟩, ?_⟩
  · rw [show (⟨L - 1 - (L - 1 - imax.1), hlt0⟩ : Fin L) = imax from Fin.ext (by dsimp; omega)]
    exact himax_false
  · rintro ⟨k, hk⟩ ⟨hlt, hk0, hk1⟩; ext; dsimp only at hlt hk0 hk1 ⊢
    by_contra hne_k; rcases lt_or_gt_of_ne hne_k with hlt_k | hgt_k
    · have htr := himax_gt ⟨L - 1 - k, hlt⟩ (by dsimp only; omega); rw [hk0] at htr; cases htr
    · have htr := hk1 imax (by omega); rw [himax_false] at htr; cases htr

/-- Classification of $\mathcal{H}(L, s)$ ($s < L$) by the position $L - k$ of the last `0`. -/
noncomputable def bitSeqEquivSigmaLastZero {L s : ℕ} (hs : s < L) :
    BitSeq L s ≃ Σ k : Fin (s + 1), BitSeqLastZero L s k where
  toFun η := ⟨Classical.choose (exists_lastZero hs η),
    ⟨η, (Classical.choose_spec (exists_lastZero hs η)).1⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv p := by
    obtain ⟨k, ⟨η, hη⟩⟩ := p
    have hk := (Classical.choose_spec (exists_lastZero hs η)).2 k hη; subst hk; rfl

private lemma eq_extendZeroOnes_of_mem {L s k : ℕ} (hks : k ≤ s) (hs : s < L)
    (η : BitSeqLastZero L s k) :
    η.1.1 = extendZeroOnes (L - 1 - k) k (fun j ↦ η.1.1 ⟨j.1, by omega⟩) ∘ Fin.cast (by omega) := by
  obtain ⟨hlt0, h0, h1⟩ := η.2; funext j; dsimp only [Function.comp_apply]
  rcases lt_trichotomy j.1 (L - 1 - k) with hlt | heq | hgt
  · symm; exact extendZeroOnes_lt k _ _ hlt
  · have h0' : η.1.1 j = false := by rw [show j = ⟨L - 1 - k, hlt0⟩ from Fin.ext heq, h0]
    rw [h0']; symm; exact extendZeroOnes_eq k _ _ heq
  · rw [h1 j hgt]; symm; exact extendZeroOnes_gt k _ _ hgt

/-- Truncation equivalence $\mathcal{H}_{(k)}(L, s) \simeq \mathcal{H}(L - 1 - k, s - k)$ for
$k \le s < L$. -/
def bitSeqLastZeroEquiv {L s k : ℕ} (hks : k ≤ s) (hs : s < L) :
    BitSeqLastZero L s k ≃ BitSeq (L - 1 - k) (s - k) where
  toFun η := ⟨fun j ↦ η.1.1 ⟨j.1, by omega⟩, by
    have hw := η.1.2
    rw [eq_extendZeroOnes_of_mem hks hs η, bitWeight_comp_cast, bitWeight_extendZeroOnes] at hw
    omega⟩
  invFun ξ := ⟨⟨extendZeroOnes (L - 1 - k) k ξ.1 ∘ Fin.cast (by omega), by
      rw [bitWeight_comp_cast, bitWeight_extendZeroOnes, ξ.2]; omega⟩,
    ⟨by omega, extendZeroOnes_eq k ξ.1 _ rfl, fun j hj ↦ extendZeroOnes_gt k ξ.1 _ hj⟩⟩
  left_inv η := Subtype.ext <| Subtype.ext <| (eq_extendZeroOnes_of_mem hks hs η).symm
  right_inv ξ := by ext j; exact extendZeroOnes_lt k ξ.1 _ j.2

/-- Removing the trailing `0` at $k = 0$ preserves `bitEnergy`. -/
theorem bitEnergy_bitSeqLastZeroEquiv_zero {L s : ℕ} (hs : s < L) (η : BitSeqLastZero L s 0) :
    bitEnergy (bitSeqLastZeroEquiv (Nat.zero_le s) hs η).1 = bitEnergy η.1.1 := by
  conv_rhs => rw [eq_extendZeroOnes_of_mem (Nat.zero_le s) hs η]
  rw [bitEnergy_comp_cast, bitEnergy_extendZeroOnes_zero]; rfl

/-- Removing the trailing `0 1^k` block for $1 \le k \le s < L$ shifts `bitEnergy` by $L - k$. -/
theorem bitEnergy_bitSeqLastZeroEquiv_pos {L s k : ℕ} (hk : 1 ≤ k) (hks : k ≤ s) (hs : s < L)
    (η : BitSeqLastZero L s k) :
    bitEnergy η.1.1 = bitEnergy (bitSeqLastZeroEquiv hks hs η).1 + (L - k) := by
  conv_lhs => rw [eq_extendZeroOnes_of_mem hks hs η]
  rw [bitEnergy_comp_cast, bitEnergy_extendZeroOnes_pos _ hk]
  change bitEnergy (bitSeqLastZeroEquiv hks hs η).1 + (L - 1 - k + 1) = _; omega

/-- Full boundary conditions $Z_{L,0}(q) = Z_{L,L}(q) = 1$ for `bitZ`. -/
theorem hasFullBoundary_bitZ (R : Type*) [Semiring R] : HasFullBoundary (bitZ R) :=
  (hasFullBoundary_iff _).mpr fun L ↦ ⟨bitZ_zero_right R L, bitZ_self R L⟩

private lemma sum_fin_succ_eq_bosonicRecRhs {R : Type*} [Semiring R] (G : ℕ → ℕ → R[X])
    (L s : ℕ) (hs : s < L) (F : Fin (s + 1) → R[X]) (h0 : F 0 = G (L - 1) s)
    (hpos : ∀ j : Fin s,
      F j.succ = Polynomial.X ^ (L - j.succ.1) * G (L - 1 - j.succ.1) (s - j.succ.1)) :
    ∑ k : Fin (s + 1), F k = bosonicRecRhs G L s := by
  rw [Fin.sum_univ_succ, h0, bosonicRecRhs_def]; congr 1
  rw [show Finset.Icc 1 s = Finset.Ico 1 (s + 1) from rfl, Finset.sum_Ico_eq_sum_range,
    show s + 1 - 1 = s from rfl, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hpos j, show j.succ.1 = 1 + j.1 by simp [Fin.val_succ, Nat.add_comm],
    show L - 1 - (1 + j.1) = L - (1 + j.1) - 1 by omega]

/-- Linear recursion $Z_{L,s}(q) = Z_{L-1,s}(q) + \sum_{k=1}^s q^{L-k} Z_{L-k-1,s-k}(q)$ for
$s < L$. -/
theorem bitZ_rec {R : Type*} [Semiring R] {L s : ℕ} (hs : s < L) :
    bitZ R L s = bosonicRecRhs (bitZ R) L s := by
  rw [bitZ_def]
  refine (Fintype.sum_equiv (bitSeqEquivSigmaLastZero hs) _
    (fun p ↦ (Polynomial.X : R[X]) ^ bitEnergy p.2.1.1) (fun _ ↦ rfl)).trans ?_
  rw [Fintype.sum_sigma]
  refine sum_fin_succ_eq_bosonicRecRhs (bitZ R) L s hs _ ?_ fun j ↦ ?_
  · refine (Fintype.sum_equiv (bitSeqLastZeroEquiv (Nat.zero_le s) hs) _
      (fun ξ ↦ (Polynomial.X : R[X]) ^ bitEnergy ξ.1) fun η ↦ ?_).trans (bitZ_def R (L - 1) s).symm
    exact congrArg ((Polynomial.X : R[X]) ^ ·) (bitEnergy_bitSeqLastZeroEquiv_zero hs η).symm
  · have hk1 : 1 ≤ j.succ.1 := Nat.succ_pos j.1
    have hks : j.succ.1 ≤ s := Nat.succ_le_of_lt j.2
    refine (Fintype.sum_equiv (bitSeqLastZeroEquiv hks hs) _
      (fun ξ ↦ (Polynomial.X : R[X]) ^ (L - j.succ.1) * (Polynomial.X : R[X]) ^ bitEnergy ξ.1)
      fun η ↦ ?_).trans (by rw [← Finset.mul_sum, ← bitZ_def])
    rw [bitEnergy_bitSeqLastZeroEquiv_pos hk1 hks hs η, Nat.add_comm, pow_add]

/-- Identification $Z_{L,s}(q) = X_{L,s}(q)$ for all $L, s \in \mathbb{N}$ over any semiring `R`. -/
theorem bitZ_eq_bosonicX (R : Type*) [Semiring R] (L s : ℕ) : bitZ R L s = bosonicX L s := by
  rcases le_or_gt s L with hs | hgt
  · exact eq_bosonicX_of_rec (hasFullBoundary_bitZ R) (fun _ _ h ↦ bitZ_rec h) hs
  · rw [bitZ_eq_zero_of_lt hgt, bosonicX_eq_zero_of_lt hgt]

/-- Gaussian polynomial identity $Z_{L,s}(q) = \binom{L}{s}_q$ for all $L, s \in \mathbb{N}$ over
any semiring `R`. -/
theorem bitZ_eq_qBinom (R : Type*) [Semiring R] (L s : ℕ) :
    bitZ R L s = qBinom (Polynomial.X : R[X]) L s := by
  rcases le_or_gt s L with hs | hgt
  · rw [bitZ_eq_bosonicX, bosonicX_eq_qBinom hs]
  · rw [bitZ_eq_zero_of_lt hgt, qBinom_eq_zero_of_lt _ hgt]

/-- Explicit evaluation $Z_{5,2}(q) = 1 + q + 2q^2 + 2q^3 + 2q^4 + q^5 + q^6$ over any semiring
`R`. -/
theorem bitZ_five_two (R : Type*) [Semiring R] : bitZ R 5 2 =
    1 + Polynomial.X + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 4 +
      Polynomial.X ^ 5 + Polynomial.X ^ 6 := by rw [bitZ_eq_bosonicX, bosonicX_five_two]

end LastZeroAndFullPartitionFunction

/-! ### 3. Path Encoding $S(\eta)$, Depth $\varepsilon_1(\eta)$, and Slices $\mathcal{H}^{(r)}$ -/

section PathEncodingAndSlices

/-- Path encoding $S_i(\eta) = \sum_{j=1}^{\min(i, L)} (1 - 2\eta_j)$ of $\eta \in \{0, 1\}^L$. -/
def pathEnc {L : ℕ} (η : Fin L → Bool) (i : ℕ) : ℤ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.1 < i), if η j then -1 else 1
theorem pathEnc_def {L : ℕ} (η : Fin L → Bool) (i : ℕ) :
    pathEnc η i = ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.1 < i), if η j then -1 else 1 := by
  rfl
@[simp, grind =] theorem pathEnc_zero {L : ℕ} (η : Fin L → Bool) : pathEnc η 0 = 0 := by
  simp [pathEnc_def]
theorem pathEnc_eq_of_le {L : ℕ} (η : Fin L → Bool) {i : ℕ} (hL : L ≤ i) :
    pathEnc η i = pathEnc η L := by
  rw [pathEnc_def, pathEnc_def]; congr 1; ext j; simp [j.2.trans_le hL]
/-- Step recurrence $S_{i+1}(\eta) = S_i(\eta) + (1 - 2\eta_{i+1})$ for $0 \le i < L$. -/
theorem pathEnc_succ {L : ℕ} (η : Fin L → Bool) {i : ℕ} (hi : i < L) :
    pathEnc η (i + 1) = pathEnc η i + if η ⟨i, hi⟩ then -1 else 1 := by
  have hset : (Finset.univ.filter fun j : Fin L ↦ j.1 < i + 1) =
      insert ⟨i, hi⟩ (Finset.univ.filter fun j : Fin L ↦ j.1 < i) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [pathEnc_def, pathEnc_def, hset, Finset.sum_insert (by simp), add_comm]
theorem pathEnc_self {L : ℕ} (η : Fin L → Bool) :
    pathEnc η L = (L : ℤ) - 2 * (bitWeight η : ℤ) := by
  have hset : (Finset.univ.filter fun j : Fin L ↦ j.1 < L) = Finset.univ := by ext j; simp
  rw [pathEnc_def, hset, bitWeight_eq_sum, Nat.cast_sum]
  have h1 : (∑ j : Fin L, if η j then (-1 : ℤ) else 1) =
      ∑ j : Fin L, (1 - 2 * if η j then (1 : ℤ) else 0) :=
    Finset.sum_congr rfl fun j _ ↦ by cases η j <;> rfl
  rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Int.nsmul_eq_mul, mul_one]
  congr 2; exact Finset.sum_congr rfl fun k _ ↦ by cases η k <;> rfl
theorem pathEnc_snoc_of_le {L : ℕ} (η : Fin L → Bool) (b : Bool) {i : ℕ} (hi : i ≤ L) :
    pathEnc (Fin.snoc (α := fun _ ↦ Bool) η b) i = pathEnc η i := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [pathEnc_succ _ (by omega), pathEnc_succ η (by omega), ih (by omega),
      show (⟨k, by omega⟩ : Fin (L + 1)) = (⟨k, by omega⟩ : Fin L).castSucc from rfl,
      Fin.snoc_castSucc]
theorem pathEnc_snoc_last {L : ℕ} (η : Fin L → Bool) (b : Bool) :
    pathEnc (Fin.snoc (α := fun _ ↦ Bool) η b) (L + 1) = pathEnc η L + if b then -1 else 1 := by
  rw [pathEnc_succ _ (Nat.lt_succ_self L), pathEnc_snoc_of_le η b le_rfl,
    show (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) = Fin.last L from rfl, Fin.snoc_last]

/-- Absolute minimum depth $\varepsilon_1(\eta) = -\min_{0 \le i \le L} S_i(\eta)$ in
$\mathbb{N}$. -/
def epsilonOne {L : ℕ} (η : Fin L → Bool) : ℕ :=
  Int.toNat (-((Finset.range (L + 1)).image (pathEnc η)).min' (by simp))
theorem epsilonOne_def {L : ℕ} (η : Fin L → Bool) :
    epsilonOne η = Int.toNat (-((Finset.range (L + 1)).image (pathEnc η)).min' (by simp)) := by rfl
theorem neg_epsilonOne_eq_min {L : ℕ} (η : Fin L → Bool) :
    -(epsilonOne η : ℤ) = ((Finset.range (L + 1)).image (pathEnc η)).min' (by simp) := by
  have hle : ((Finset.range (L + 1)).image (pathEnc η)).min' (by simp) ≤ 0 :=
    Finset.min'_le _ 0 (Finset.mem_image.mpr ⟨0, by simp, pathEnc_zero η⟩)
  rw [epsilonOne_def, Int.toNat_of_nonneg (by omega)]; omega
theorem neg_epsilonOne_le_pathEnc {L : ℕ} (η : Fin L → Bool) (i : ℕ) :
    -(epsilonOne η : ℤ) ≤ pathEnc η i := by
  rcases le_or_gt i L with hi | hgt
  · rw [neg_epsilonOne_eq_min]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩)
  · rw [pathEnc_eq_of_le η (by omega), neg_epsilonOne_eq_min]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨L, Finset.mem_range.mpr (by omega), rfl⟩)
theorem exists_pathEnc_eq_neg_epsilonOne {L : ℕ} (η : Fin L → Bool) :
    ∃ i ≤ L, pathEnc η i = -(epsilonOne η : ℤ) := by
  obtain ⟨i, hi, hpath⟩ := Finset.mem_image.mp
    (neg_epsilonOne_eq_min η ▸ Finset.min'_mem ((Finset.range (L + 1)).image (pathEnc η)) (by simp))
  exact ⟨i, by rw [Finset.mem_range] at hi; omega, hpath⟩
theorem epsilonOne_le_iff {L : ℕ} {η : Fin L → Bool} {r : ℕ} :
    epsilonOne η ≤ r ↔ ∀ i ≤ L, -(r : ℤ) ≤ pathEnc η i := by
  refine ⟨fun h i _ ↦ (by omega : -(r : ℤ) ≤ -(epsilonOne η : ℤ)).trans
    (neg_epsilonOne_le_pathEnc η i), fun h ↦ ?_⟩
  obtain ⟨i, hi, heq⟩ := exists_pathEnc_eq_neg_epsilonOne η; have := h i hi; omega
theorem le_epsilonOne_iff {L : ℕ} {η : Fin L → Bool} {r : ℕ} :
    r ≤ epsilonOne η ↔ ∃ i ≤ L, pathEnc η i ≤ -(r : ℤ) := by
  refine ⟨fun h ↦ ?_, fun ⟨i, _, hi⟩ ↦ by have := neg_epsilonOne_le_pathEnc η i; omega⟩
  obtain ⟨i, hi, heq⟩ := exists_pathEnc_eq_neg_epsilonOne η; exact ⟨i, hi, by omega⟩
theorem epsilonOne_eq_iff {L : ℕ} {η : Fin L → Bool} {r : ℕ} :
    epsilonOne η = r ↔ (∀ i ≤ L, -(r : ℤ) ≤ pathEnc η i) ∧ ∃ i ≤ L, pathEnc η i = -(r : ℤ) :=
  ⟨fun h ↦ ⟨epsilonOne_le_iff.mp h.le, h ▸ exists_pathEnc_eq_neg_epsilonOne η⟩,
    fun ⟨hall, i, hi, heq⟩ ↦ le_antisymm (epsilonOne_le_iff.mpr hall)
      (le_epsilonOne_iff.mpr ⟨i, hi, heq.le⟩)⟩
@[simp, grind =] theorem epsilonOne_eq_zero_iff {L : ℕ} {η : Fin L → Bool} :
    epsilonOne η = 0 ↔ ∀ i ≤ L, 0 ≤ pathEnc η i := by
  simpa using epsilonOne_le_iff (η := η) (r := 0)
@[simp, grind =] theorem epsilonOne_const_false (L : ℕ) :
    epsilonOne (fun _ : Fin L ↦ false) = 0 := by
  rw [epsilonOne_eq_zero_iff]; intro i _; rw [pathEnc_def]
  exact Finset.sum_nonneg fun _ _ ↦ by decide
/-- Upper bound $0 \le \varepsilon_1(\eta) \le |\eta|$. -/
theorem epsilonOne_le_bitWeight {L : ℕ} (η : Fin L → Bool) : epsilonOne η ≤ bitWeight η := by
  rw [epsilonOne_le_iff]; intro i _
  have hle : ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.1 < i), (if η j then 1 else 0) ≤
      bitWeight η := by
    rw [bitWeight_eq_sum]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hneg : -((∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.1 < i),
      if η j then 1 else 0 : ℕ) : ℤ) ≤ pathEnc η i := by
    rw [Nat.cast_sum, ← Finset.sum_neg_distrib, pathEnc_def]
    exact Finset.sum_le_sum fun j _ ↦ by cases η j <;> decide
  exact (by omega : -(bitWeight η : ℤ) ≤ _).trans hneg

/-- Slice $\mathcal{H}^{(r)}(L, s) = \{\eta \in \mathcal{H}(L, s) \mid \varepsilon_1(\eta) = r\}$
of bit sequences of depth $r$. -/
abbrev BitSeqEps (L s r : ℕ) : Type := {η : BitSeq L s // epsilonOne η.1 = r}
theorem isEmpty_bitSeqEps_of_lt {L s r : ℕ} (h : s < r) : IsEmpty (BitSeqEps L s r) :=
  ⟨fun η ↦ by have hle := epsilonOne_le_bitWeight η.1.1; rw [η.2, η.1.2] at hle; omega⟩
theorem isEmpty_bitSeqEps_of_two_mul_gt {L s r : ℕ} (h : L + r < 2 * s) :
    IsEmpty (BitSeqEps L s r) :=
  ⟨fun η ↦ by have hp := neg_epsilonOne_le_pathEnc η.1.1 L
              rw [η.2, pathEnc_self, η.1.2] at hp; omega⟩

/-- Disjoint decomposition $\mathcal{H}(L, s) = \coprod_{r=0}^s \mathcal{H}^{(r)}(L, s)$. -/
def bitSeqEquivSigmaEps (L s : ℕ) : BitSeq L s ≃ Σ r : Fin (s + 1), BitSeqEps L s r where
  toFun η := ⟨⟨epsilonOne η.1, by have h := epsilonOne_le_bitWeight η.1; rw [η.2] at h; omega⟩,
    ⟨η, rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv p := by obtain ⟨⟨r, hr⟩, ⟨η, hη⟩⟩ := p; dsimp only at hη; subst hη; rfl

/-- Bit sequence $\eta = 01011001100100 \in \mathcal{H}(14, 6)$ illustrating the path encoding. -/
def fig4BitSeq : Fin 14 → Bool :=
  ![false, true, false, true, true, false, false, true, true, false, false, true, false, false]
/-- Path values $S_0(\eta), \dots, S_{14}(\eta)$ and depth $\varepsilon_1(\eta) = 1$ for
`fig4BitSeq`. -/
theorem fig4_pathEnc_and_epsilonOne :
    bitWeight fig4BitSeq = 6 ∧
      List.ofFn (fun i : Fin 15 ↦ pathEnc fig4BitSeq i.1) =
        [0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 2] ∧
      epsilonOne fig4BitSeq = 1 := by decide

end PathEncodingAndSlices

/-! ### 4. Kashiwara Operators $\tilde{f}_1, \tilde{e}_1$ and Crystal Bridge -/

section KashiwaraOperatorsAndCrystalBridge

private def minPosSet {L : ℕ} (η : Fin L → Bool) : Finset ℕ :=
  (Finset.range (L + 1)).filter fun j ↦ pathEnc η j = -(epsilonOne η : ℤ)
private lemma minPosSet_nonempty {L : ℕ} (η : Fin L → Bool) : (minPosSet η).Nonempty := by
  obtain ⟨i, hi, heq⟩ := exists_pathEnc_eq_neg_epsilonOne η
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩⟩

/-- Largest index $\max \{ j \in [0, L] \mid S_j(\eta) = -\varepsilon_1(\eta) \}$. -/
def lastMinIdx {L : ℕ} (η : Fin L → Bool) : ℕ := (minPosSet η).max' (minPosSet_nonempty η)
/-- Smallest index $\min \{ j \in [0, L] \mid S_j(\eta) = -\varepsilon_1(\eta) \}$. -/
def firstMinIdx {L : ℕ} (η : Fin L → Bool) : ℕ := (minPosSet η).min' (minPosSet_nonempty η)

theorem lastMinIdx_le {L : ℕ} (η : Fin L → Bool) : lastMinIdx η ≤ L := by
  have h := (Finset.mem_filter.mp (Finset.max'_mem (minPosSet η) (minPosSet_nonempty η))).1
  rw [Finset.mem_range] at h; exact Nat.lt_succ_iff.mp h
theorem pathEnc_lastMinIdx {L : ℕ} (η : Fin L → Bool) :
    pathEnc η (lastMinIdx η) = -(epsilonOne η : ℤ) :=
  (Finset.mem_filter.mp (Finset.max'_mem (minPosSet η) (minPosSet_nonempty η))).2
private lemma lt_pathEnc_of_lastMinIdx_lt {L : ℕ} (η : Fin L → Bool) {j : ℕ} (hj : j ≤ L)
    (hlt : lastMinIdx η < j) : -(epsilonOne η : ℤ) < pathEnc η j :=
  lt_of_le_of_ne (neg_epsilonOne_le_pathEnc η j) fun heq ↦
    not_le.mpr hlt <| Finset.le_max' (minPosSet η) j <|
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq.symm⟩
theorem lastMinIdx_lt_iff {L : ℕ} {η : Fin L → Bool} :
    lastMinIdx η < L ↔ -(epsilonOne η : ℤ) < pathEnc η L :=
  ⟨lt_pathEnc_of_lastMinIdx_lt η le_rfl, fun h ↦ lt_of_le_of_ne (lastMinIdx_le η) fun heq ↦ by
    have hp := pathEnc_lastMinIdx η; rw [heq] at hp; omega⟩
theorem firstMinIdx_le {L : ℕ} (η : Fin L → Bool) : firstMinIdx η ≤ L := by
  have h := (Finset.mem_filter.mp (Finset.min'_mem (minPosSet η) (minPosSet_nonempty η))).1
  rw [Finset.mem_range] at h; exact Nat.lt_succ_iff.mp h
theorem pathEnc_firstMinIdx {L : ℕ} (η : Fin L → Bool) :
    pathEnc η (firstMinIdx η) = -(epsilonOne η : ℤ) :=
  (Finset.mem_filter.mp (Finset.min'_mem (minPosSet η) (minPosSet_nonempty η))).2
private lemma lt_pathEnc_of_lt_firstMinIdx {L : ℕ} (η : Fin L → Bool) {j : ℕ}
    (hlt : j < firstMinIdx η) : -(epsilonOne η : ℤ) < pathEnc η j :=
  lt_of_le_of_ne (neg_epsilonOne_le_pathEnc η j) fun heq ↦
    not_le.mpr hlt <| Finset.min'_le (minPosSet η) j <|
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := firstMinIdx_le η; omega), heq.symm⟩
private lemma firstMinIdx_pos_of_pos {L : ℕ} {η : Fin L → Bool} (h : 1 ≤ epsilonOne η) :
    1 ≤ firstMinIdx η := by
  by_contra hlt; have hp := pathEnc_firstMinIdx η
  rw [show firstMinIdx η = 0 by omega, pathEnc_zero] at hp; omega

/-- Kashiwara lowering operator $\tilde{f}_1$ on $\{0, 1\}^L$. -/
def kashiwaraF1Raw {L : ℕ} (η : Fin L → Bool) : Fin L → Bool :=
  if hi : lastMinIdx η < L then Function.update η ⟨lastMinIdx η, hi⟩ true else η
/-- Kashiwara raising operator $\tilde{e}_1$ on $\{0, 1\}^L$. -/
def kashiwaraE1Raw {L : ℕ} (η : Fin L → Bool) : Fin L → Bool :=
  if _ : 1 ≤ firstMinIdx η then
    Function.update η ⟨firstMinIdx η - 1, by have := firstMinIdx_le η; omega⟩ false
  else η

private lemma bitWeight_update_true {L : ℕ} {η : Fin L → Bool} {idx : Fin L} (h0 : η idx = false) :
    bitWeight (Function.update η idx true) = bitWeight η + 1 := by
  rw [bitWeight_eq_sum, bitWeight_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ idx),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
  have hsum : ∑ x ∈ Finset.univ.erase idx, (if Function.update η idx true x then 1 else 0) =
      ∑ x ∈ Finset.univ.erase idx, (if η x then 1 else 0) :=
    Finset.sum_congr rfl fun x hx ↦ by simp [Finset.ne_of_mem_erase hx]
  simp [h0, hsum, Nat.add_comm]
private lemma pathEnc_update_true_of_le {L : ℕ} (η : Fin L → Bool) (idx : Fin L) {j : ℕ}
    (hj : j ≤ idx.1) : pathEnc (Function.update η idx true) j = pathEnc η j := by
  rw [pathEnc_def, pathEnc_def]; refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hne : t ≠ idx := fun h ↦ by subst h; rw [Finset.mem_filter] at ht; omega
  simp [hne]
private lemma pathEnc_update_true_of_gt {L : ℕ} {η : Fin L → Bool} {idx : Fin L}
    (h0 : η idx = false) {j : ℕ} (hgt : idx.1 < j) :
    pathEnc (Function.update η idx true) j = pathEnc η j - 2 := by
  have hmem : idx ∈ Finset.univ.filter (fun t : Fin L ↦ t.1 < j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hgt⟩
  rw [pathEnc_def, pathEnc_def, ← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have hrest : (∑ x ∈ (Finset.univ.filter fun t : Fin L ↦ t.1 < j).erase idx,
      if Function.update η idx true x then (-1 : ℤ) else 1) =
      ∑ x ∈ (Finset.univ.filter fun t : Fin L ↦ t.1 < j).erase idx, if η x then (-1 : ℤ) else 1 :=
    Finset.sum_congr rfl fun x hx ↦ by simp [Finset.ne_of_mem_erase hx]
  rw [hrest, Function.update_self, h0]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

private lemma f1_local_structure {L : ℕ} {η : Fin L → Bool} (hi : lastMinIdx η < L) :
    η ⟨lastMinIdx η, hi⟩ = false ∧ pathEnc η (lastMinIdx η + 1) = -(epsilonOne η : ℤ) + 1 ∧
      (∀ hi2 : lastMinIdx η + 1 < L, η ⟨lastMinIdx η + 1, hi2⟩ = false) ∧
      (∀ _ : 0 < lastMinIdx η, η ⟨lastMinIdx η - 1, by omega⟩ = true) := by
  have h1 := lt_pathEnc_of_lastMinIdx_lt η (by omega) (Nat.lt_succ_self _)
  rw [pathEnc_succ η hi, pathEnc_lastMinIdx] at h1
  have hb0 : η ⟨lastMinIdx η, hi⟩ = false := by
    by_contra h; simp only [Bool.not_eq_false] at h; rw [h] at h1; simp at h1
  have hp1 : pathEnc η (lastMinIdx η + 1) = -(epsilonOne η : ℤ) + 1 := by
    rw [pathEnc_succ η hi, pathEnc_lastMinIdx, hb0]; simp
  refine ⟨hb0, hp1, fun hi2 ↦ ?_, fun _ ↦ ?_⟩
  · have h2 := lt_pathEnc_of_lastMinIdx_lt η (by omega) (by omega : lastMinIdx η < lastMinIdx η + 2)
    rw [pathEnc_succ η hi2, hp1] at h2
    by_contra h; simp only [Bool.not_eq_false] at h; rw [h] at h2; simp at h2
  · have h0 := neg_epsilonOne_le_pathEnc η (lastMinIdx η - 1)
    have hstep := pathEnc_succ η (i := lastMinIdx η - 1) (by omega)
    rw [show lastMinIdx η - 1 + 1 = lastMinIdx η by omega, pathEnc_lastMinIdx] at hstep
    by_contra h; simp only [Bool.not_eq_true] at h; rw [h] at hstep; simp at hstep; omega

/-- Explicit two-case local bit structure of $\tilde{f}_1$ on $\mathcal{H}^{(r)}(L, s)$ when
$2(s + 1) \le L$. -/
theorem prop5_f1_cases {L s r : ℕ} (hs : 2 * (s + 1) ≤ L) (η : BitSeqEps L s r) :
    ∃ hi2 : lastMinIdx η.1.1 + 1 < L,
      (lastMinIdx η.1.1 = 0 →
        r = 0 ∧ η.1.1 ⟨0, by omega⟩ = false ∧ η.1.1 ⟨1, by omega⟩ = false) ∧
      (∀ _ : 0 < lastMinIdx η.1.1,
        η.1.1 ⟨lastMinIdx η.1.1 - 1, by omega⟩ = true ∧
          η.1.1 ⟨lastMinIdx η.1.1, by omega⟩ = false ∧
          η.1.1 ⟨lastMinIdx η.1.1 + 1, hi2⟩ = false) := by
  have hi2 : lastMinIdx η.1.1 + 1 < L := by
    have hp := pathEnc_self η.1.1; rw [η.1.2] at hp
    have hL1 := pathEnc_succ η.1.1 (i := L - 1) (by omega)
    rw [show L - 1 + 1 = L by omega] at hL1
    have hiL := lastMinIdx_le η.1.1; by_contra hgt
    rcases eq_or_lt_of_le (by omega : L - 1 ≤ lastMinIdx η.1.1) with heq | hlt
    · have hp' := pathEnc_lastMinIdx η.1.1; rw [← heq, η.2] at hp'
      cases hlast : η.1.1 ⟨L - 1, by omega⟩ <;> rw [hlast] at hL1 <;> simp at hL1 <;> omega
    · have hp' := pathEnc_lastMinIdx η.1.1; rw [show lastMinIdx η.1.1 = L by omega, η.2] at hp'
      omega
  obtain ⟨hb0, _, hb1, hbm1⟩ := f1_local_structure (by omega : lastMinIdx η.1.1 < L)
  refine ⟨hi2, fun h0 ↦ ?_, fun hi0 ↦ ⟨hbm1 hi0, hb0, hb1 hi2⟩⟩
  have hp0 := pathEnc_lastMinIdx η.1.1; rw [h0, pathEnc_zero, η.2] at hp0
  exact ⟨by omega, by simpa [h0] using hb0, by simpa [h0] using hb1 hi2⟩

theorem bitWeight_kashiwaraF1Raw {L : ℕ} {η : Fin L → Bool} (hi : lastMinIdx η < L) :
    bitWeight (kashiwaraF1Raw η) = bitWeight η + 1 := by
  simp only [kashiwaraF1Raw, hi, ↓reduceDIte]; exact bitWeight_update_true (f1_local_structure hi).1

theorem epsilonOne_kashiwaraF1Raw {L : ℕ} {η : Fin L → Bool} (hi : lastMinIdx η < L) :
    epsilonOne (kashiwaraF1Raw η) = epsilonOne η + 1 ∧
      firstMinIdx (kashiwaraF1Raw η) = lastMinIdx η + 1 := by
  obtain ⟨hb0, hp1, _, _⟩ := f1_local_structure hi
  have hfn : kashiwaraF1Raw η = Function.update η ⟨lastMinIdx η, hi⟩ true := dite_eq_left hi
  have hall : ∀ j ≤ L, -((epsilonOne η + 1 : ℕ) : ℤ) ≤ pathEnc (kashiwaraF1Raw η) j := fun j hj ↦ by
    rw [hfn]; rcases le_or_gt j (lastMinIdx η) with hle | hgt
    · rw [pathEnc_update_true_of_le η ⟨lastMinIdx η, hi⟩ hle]
      have := neg_epsilonOne_le_pathEnc η j; omega
    · rw [pathEnc_update_true_of_gt hb0 hgt]; have := lt_pathEnc_of_lastMinIdx_lt η hj hgt; omega
  have hach : pathEnc (kashiwaraF1Raw η) (lastMinIdx η + 1) = -((epsilonOne η + 1 : ℕ) : ℤ) := by
    rw [hfn, pathEnc_update_true_of_gt hb0 (Nat.lt_succ_self _), hp1]; omega
  have heps : epsilonOne (kashiwaraF1Raw η) = epsilonOne η + 1 :=
    epsilonOne_eq_iff.mpr ⟨hall, lastMinIdx η + 1, by omega, hach⟩
  refine ⟨heps, le_antisymm (Finset.min'_le _ _ (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), heps ▸ hach⟩)) (not_lt.mp fun hlt ↦ ?_)⟩
  let m0 := firstMinIdx (kashiwaraF1Raw η)
  have hp : pathEnc (kashiwaraF1Raw η) m0 = -(epsilonOne (kashiwaraF1Raw η) : ℤ) :=
    pathEnc_firstMinIdx (kashiwaraF1Raw η)
  have hle_idx : m0 ≤ (⟨lastMinIdx η, hi⟩ : Fin L).1 := by dsimp [m0]; omega
  have hp2 : pathEnc (kashiwaraF1Raw η) m0 = pathEnc η m0 := by
    rw [hfn]; exact pathEnc_update_true_of_le η ⟨lastMinIdx η, hi⟩ hle_idx
  rw [heps, hp2] at hp; have := neg_epsilonOne_le_pathEnc η m0; omega

theorem bitEnergy_kashiwaraF1Raw {L : ℕ} {η : Fin L → Bool} (hi : lastMinIdx η < L) :
    bitEnergy (kashiwaraF1Raw η) = bitEnergy η := by
  obtain ⟨hb0, _, hb1, hbm1⟩ := f1_local_structure hi
  simp only [kashiwaraF1Raw, hi, ↓reduceDIte, bitEnergy_def]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg ((j.1 + 1) * ·) ?_
  have hjL : j.1 + 1 < L := by have := j.2; omega
  by_cases hj_eq : j.1 = lastMinIdx η
  · have hi2 : lastMinIdx η + 1 < L := by omega
    have hne : (⟨lastMinIdx η + 1, hi2⟩ : Fin L) ≠ ⟨lastMinIdx η, hi⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp only at this; omega
    rw [show (⟨j.1, by omega⟩ : Fin L) = ⟨lastMinIdx η, hi⟩ from Fin.ext hj_eq,
      show (⟨j.1 + 1, by omega⟩ : Fin L) = ⟨lastMinIdx η + 1, hi2⟩ from Fin.ext (by dsimp; omega),
      Function.update_self, Function.update_of_ne hne, hb0, hb1 hi2]; simp
  · by_cases hj_pred : j.1 + 1 = lastMinIdx η
    · have hi0 : 0 < lastMinIdx η := by omega
      have hne : (⟨lastMinIdx η - 1, by omega⟩ : Fin L) ≠ ⟨lastMinIdx η, hi⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp only at this; omega
      rw [show (⟨j.1, by omega⟩ : Fin L) = ⟨lastMinIdx η - 1, by omega⟩ from
          Fin.ext (by dsimp; omega),
        show (⟨j.1 + 1, by omega⟩ : Fin L) = ⟨lastMinIdx η, hi⟩ from Fin.ext hj_pred,
        Function.update_of_ne hne, Function.update_self, hbm1 hi0, hb0]; simp
    · rw [Function.update_of_ne (fun h ↦ hj_eq (congrArg Fin.val h)),
        Function.update_of_ne (fun h ↦ hj_pred (congrArg Fin.val h))]

theorem kashiwaraE1Raw_kashiwaraF1Raw {L : ℕ} {η : Fin L → Bool} (hi : lastMinIdx η < L) :
    kashiwaraE1Raw (kashiwaraF1Raw η) = η := by
  have hf := (epsilonOne_kashiwaraF1Raw hi).2; have hb0 := (f1_local_structure hi).1
  have h1 : 1 ≤ firstMinIdx (kashiwaraF1Raw η) := by omega
  rw [kashiwaraE1Raw, dite_eq_left h1,
    show (⟨firstMinIdx (kashiwaraF1Raw η) - 1,
      by have := firstMinIdx_le (kashiwaraF1Raw η); omega⟩ : Fin L) = ⟨lastMinIdx η, hi⟩ from
      Fin.ext (by dsimp; omega),
    show kashiwaraF1Raw η = Function.update η ⟨lastMinIdx η, hi⟩ true from dite_eq_left hi]
  ext k; by_cases hk : k = ⟨lastMinIdx η, hi⟩ <;> simp [hk, hb0]

private lemma e1_core {L : ℕ} {η' : Fin L → Bool} (hpos : 1 ≤ epsilonOne η') :
    ∃ hi : firstMinIdx η' - 1 < L, η' ⟨firstMinIdx η' - 1, hi⟩ = true ∧
      epsilonOne (kashiwaraE1Raw η') = epsilonOne η' - 1 ∧
      lastMinIdx (kashiwaraE1Raw η') = firstMinIdx η' - 1 ∧
      kashiwaraF1Raw (kashiwaraE1Raw η') = η' := by
  have hk1 := firstMinIdx_pos_of_pos hpos; have hkL := firstMinIdx_le η'
  let i := firstMinIdx η' - 1; have hi : i < L := by omega
  have hpi := lt_pathEnc_of_lt_firstMinIdx η' (by omega : i < firstMinIdx η')
  have hstep := pathEnc_succ η' hi
  rw [show i + 1 = firstMinIdx η' by omega, pathEnc_firstMinIdx] at hstep
  have hbit1 : η' ⟨i, hi⟩ = true := by
    by_contra h; simp only [Bool.not_eq_true] at h; rw [h] at hstep; simp at hstep; omega
  let η := kashiwaraE1Raw η'
  have hη_def : η = Function.update η' ⟨i, hi⟩ false := dite_eq_left hk1
  have hupd : Function.update η ⟨i, hi⟩ true = η' := by
    ext k; by_cases hk : k = ⟨i, hi⟩
    · subst hk; simp [hbit1]
    · simp [hη_def, hk]
  have hη0 : η ⟨i, hi⟩ = false := by simp [hη_def]
  have hcast : ((epsilonOne η' - 1 : ℕ) : ℤ) = (epsilonOne η' : ℤ) - 1 := by
    rw [Nat.cast_sub hpos, Nat.cast_one]
  have hall : ∀ j ≤ L, -((epsilonOne η' - 1 : ℕ) : ℤ) ≤ pathEnc η j := fun j hj ↦ by
    rw [hcast]; rcases le_or_gt j i with hle | hgt
    · have hp := pathEnc_update_true_of_le η ⟨i, hi⟩ (by dsimp; omega); rw [hupd] at hp
      have := lt_pathEnc_of_lt_firstMinIdx η' (by omega : j < firstMinIdx η'); omega
    · have hp := pathEnc_update_true_of_gt hη0 hgt; rw [hupd] at hp
      have := neg_epsilonOne_le_pathEnc η' j; omega
  have hach : pathEnc η i = -((epsilonOne η' - 1 : ℕ) : ℤ) := by
    have hp := pathEnc_update_true_of_le η ⟨i, hi⟩ (show i ≤ (⟨i, hi⟩ : Fin L).1 from le_rfl)
    rw [hupd] at hp; rw [hbit1] at hstep; simp only [↓reduceIte] at hstep; rw [hcast]; omega
  have heps : epsilonOne η = epsilonOne η' - 1 := epsilonOne_eq_iff.mpr ⟨hall, i, by omega, hach⟩
  have hlast : lastMinIdx η = i := by
    refine le_antisymm (not_lt.mp fun hgt ↦ ?_) (Finset.le_max' _ _
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heps ▸ hach⟩))
    have hp2 := pathEnc_update_true_of_gt hη0 hgt; rw [hupd] at hp2
    have hp3 := pathEnc_lastMinIdx η; rw [heps, hcast] at hp3
    have := neg_epsilonOne_le_pathEnc η' (lastMinIdx η); omega
  have hlast_lt : lastMinIdx η < L := by omega
  refine ⟨hi, hbit1, heps, hlast, ?_⟩
  change kashiwaraF1Raw η = η'; rw [kashiwaraF1Raw, dite_eq_left hlast_lt,
    show (⟨lastMinIdx η, hlast_lt⟩ : Fin L) = ⟨i, hi⟩ from Fin.ext hlast, hupd]

theorem bitWeight_kashiwaraE1Raw {L : ℕ} {η' : Fin L → Bool} (hpos : 1 ≤ epsilonOne η') :
    bitWeight (kashiwaraE1Raw η') + 1 = bitWeight η' := by
  obtain ⟨hi, _, _, hlast, hf⟩ := e1_core hpos
  have hw := bitWeight_kashiwaraF1Raw (η := kashiwaraE1Raw η') (by omega)
  rw [hf] at hw; exact hw.symm

theorem bitEnergy_kashiwaraE1Raw {L : ℕ} {η' : Fin L → Bool} (hpos : 1 ≤ epsilonOne η') :
    bitEnergy (kashiwaraE1Raw η') = bitEnergy η' := by
  obtain ⟨hi, _, _, hlast, hf⟩ := e1_core hpos
  have hE := bitEnergy_kashiwaraF1Raw (η := kashiwaraE1Raw η') (by omega)
  rw [hf] at hE; exact hE.symm

/-- Sharp energy-preserving Kashiwara bijection
$\mathcal{H}^{(r)}(L, s) \simeq \mathcal{H}^{(r + 1)}(L, s + 1)$ whenever $2s < L + r$. -/
def bitSeqEpsEquivOfLt {L s r : ℕ} (h : 2 * s < L + r) :
    BitSeqEps L s r ≃ BitSeqEps L (s + 1) (r + 1) where
  toFun η :=
    have hi : lastMinIdx η.1.1 < L := by rw [lastMinIdx_lt_iff, η.2, pathEnc_self, η.1.2]; omega
    ⟨⟨kashiwaraF1Raw η.1.1, by rw [bitWeight_kashiwaraF1Raw hi, η.1.2]⟩,
      by rw [(epsilonOne_kashiwaraF1Raw hi).1, η.2]⟩
  invFun η' :=
    have hpos : 1 ≤ epsilonOne η'.1.1 := by rw [η'.2]; omega
    ⟨⟨kashiwaraE1Raw η'.1.1, by have hw := bitWeight_kashiwaraE1Raw hpos; rw [η'.1.2] at hw; omega⟩,
      by obtain ⟨_, _, heps, _, _⟩ := e1_core hpos; rw [heps, η'.2]; omega⟩
  left_inv η := by
    have hi : lastMinIdx η.1.1 < L := by rw [lastMinIdx_lt_iff, η.2, pathEnc_self, η.1.2]; omega
    ext j; exact congrFun (kashiwaraE1Raw_kashiwaraF1Raw hi) j
  right_inv η' := by
    obtain ⟨_, _, _, _, hf⟩ := e1_core (by rw [η'.2]; omega : 1 ≤ epsilonOne η'.1.1)
    ext j; exact congrFun hf j

theorem bitEnergy_bitSeqEpsEquivOfLt {L s r : ℕ} (h : 2 * s < L + r) (η : BitSeqEps L s r) :
    bitEnergy (bitSeqEpsEquivOfLt h η).1.1 = bitEnergy η.1.1 :=
  bitEnergy_kashiwaraF1Raw (by rw [lastMinIdx_lt_iff, η.2, pathEnc_self, η.1.2]; omega)

/-- Explicit two-case local bit structure of $\tilde{e}_1$ on $\mathcal{H}^{(r+1)}(L, s+1)$ when
$2(s + 1) \le L$. -/
theorem prop5_e1_cases {L s r : ℕ} (hs : 2 * (s + 1) ≤ L) (η' : BitSeqEps L (s + 1) (r + 1)) :
    1 ≤ firstMinIdx η'.1.1 ∧ ∃ hi : firstMinIdx η'.1.1 < L,
      (firstMinIdx η'.1.1 = 1 →
        r = 0 ∧ η'.1.1 ⟨0, by omega⟩ = true ∧ η'.1.1 ⟨1, by omega⟩ = false) ∧
      (∀ _ : 1 < firstMinIdx η'.1.1,
        η'.1.1 ⟨firstMinIdx η'.1.1 - 2, by omega⟩ = true ∧
          η'.1.1 ⟨firstMinIdx η'.1.1 - 1, by omega⟩ = true ∧
          η'.1.1 ⟨firstMinIdx η'.1.1, hi⟩ = false) := by
  have hpos : 1 ≤ epsilonOne η'.1.1 := by rw [η'.2]; omega
  have hk1 := firstMinIdx_pos_of_pos hpos
  let η := (bitSeqEpsEquivOfLt (by omega : 2 * s < L + r)).symm η'
  obtain ⟨_, hbit1, _, hlast, hf⟩ := e1_core hpos
  have hη : η.1.1 = kashiwaraE1Raw η'.1.1 := rfl
  rw [← hη] at hlast hf
  obtain ⟨hi2, hc0, hcpos⟩ := prop5_f1_cases hs η
  have hi : firstMinIdx η'.1.1 < L := by omega
  have hlast_lt : lastMinIdx η.1.1 < L := by omega
  have hupd : η'.1.1 = Function.update η.1.1 ⟨lastMinIdx η.1.1, hlast_lt⟩ true := by
    rw [← hf, kashiwaraF1Raw, dite_eq_left hlast_lt]
  have h0_right : η'.1.1 ⟨firstMinIdx η'.1.1, hi⟩ = false := by
    rw [show (⟨firstMinIdx η'.1.1, hi⟩ : Fin L) = ⟨lastMinIdx η.1.1 + 1, hi2⟩ from
        Fin.ext (by dsimp; omega), hupd, Function.update_of_ne]
    · exact (f1_local_structure hlast_lt).2.2.1 hi2
    · intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
  refine ⟨hk1, hi, fun h1 ↦ ?_, fun hgt1 ↦ ⟨?_, hbit1, h0_right⟩⟩
  · exact ⟨(hc0 (by omega)).1, by simpa [h1] using hbit1, by simpa [h1] using h0_right⟩
  · rw [show (⟨firstMinIdx η'.1.1 - 2, by omega⟩ : Fin L) = ⟨lastMinIdx η.1.1 - 1, by omega⟩ from
        Fin.ext (by dsimp; omega), hupd, Function.update_of_ne]
    · exact (hcpos (by omega)).1
    · intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega

/-- Energy-preserving Kashiwara bijection
$\mathcal{H}^{(r)}(L, s) \simeq \mathcal{H}^{(r + 1)}(L, s + 1)$ for $L \ge 2$ and
$s \le \lfloor L / 2 \rfloor - 1$ (holding for all $r \in \mathbb{N}$ since both slices are empty
when $s < r$). -/
def bitSeqEpsEquiv {L s r : ℕ} (hL : 2 ≤ L) (hs : s ≤ L / 2 - 1) :
    BitSeqEps L s r ≃ BitSeqEps L (s + 1) (r + 1) := bitSeqEpsEquivOfLt (by omega)
theorem bitEnergy_bitSeqEpsEquiv {L s r : ℕ} (hL : 2 ≤ L) (hs : s ≤ L / 2 - 1)
    (η : BitSeqEps L s r) : bitEnergy (bitSeqEpsEquiv hL hs η).1.1 = bitEnergy η.1.1 :=
  bitEnergy_bitSeqEpsEquivOfLt (by omega) η

private def bitSeqEpsIterEquivAux (L m : ℕ) : ∀ k : ℕ, 2 * m + k ≤ L →
    {e : BitSeqEps L m 0 ≃ BitSeqEps L (m + k) k // ∀ η, bitEnergy (e η).1.1 = bitEnergy η.1.1}
  | 0, _ => ⟨Equiv.refl _, fun _ ↦ rfl⟩
  | k + 1, _ =>
    let ⟨e₀, hE₀⟩ := bitSeqEpsIterEquivAux L m k (by omega)
    let e₁ := bitSeqEpsEquivOfLt (L := L) (s := m + k) (r := k) (by omega)
    ⟨e₀.trans e₁, fun η ↦ (bitEnergy_bitSeqEpsEquivOfLt (by omega) (e₀ η)).trans (hE₀ η)⟩

/-- Iterated energy-preserving Kashiwara bijection
$\mathcal{H}^{(0)}(L, s - r) \simeq \mathcal{H}^{(r)}(L, s)$ for $r \le s$ and $2s \le L + r$. -/
def bitSeqEpsZeroEquiv {L s r : ℕ} (hr : r ≤ s) (hL : 2 * s ≤ L + r) :
    BitSeqEps L (s - r) 0 ≃ BitSeqEps L s r :=
  (bitSeqEpsIterEquivAux L (s - r) r (by omega)).1.trans
    (Equiv.cast (by rw [Nat.sub_add_cancel hr]))
theorem bitEnergy_bitSeqEpsZeroEquiv {L s r : ℕ} (hr : r ≤ s) (hL : 2 * s ≤ L + r)
    (η : BitSeqEps L (s - r) 0) :
    bitEnergy (bitSeqEpsZeroEquiv hr hL η).1.1 = bitEnergy η.1.1 := by
  let p := bitSeqEpsIterEquivAux L (s - r) r (by omega)
  have hcast : ∀ {s' : ℕ} (hs' : s - r + r = s') (x : BitSeqEps L (s - r + r) r),
      bitEnergy (Equiv.cast (by rw [hs']) x : BitSeqEps L s' r).1.1 = bitEnergy x.1.1 := by
    intro s' hs' x; subst hs'; rfl
  exact (hcast (Nat.sub_add_cancel hr) (p.1 η)).trans (p.2 η)

/-- Bit sequence $\tilde{f}_1(01011001100100) = 01011001110100 \in \mathcal{H}^{(2)}(14, 7)$. -/
def fig5BitSeq : Fin 14 → Bool :=
  ![false, true, false, true, true, false, false, true, true, true, false, true, false, false]
/-- Action of $\tilde{f}_1, \tilde{e}_1$ and common energy $22$ on `fig4BitSeq` and `fig5BitSeq`. -/
theorem fig5_kashiwara_and_energy :
    kashiwaraF1Raw fig4BitSeq = fig5BitSeq ∧ kashiwaraE1Raw fig5BitSeq = fig4BitSeq ∧
      bitWeight fig5BitSeq = 7 ∧ epsilonOne fig5BitSeq = 2 ∧
      bitEnergy fig4BitSeq = 22 ∧ bitEnergy fig5BitSeq = 22 := by decide

/-- Unique simple root index of the simply connected root datum of type $A_1$. -/
def typeAOneSimpleRoot : (DynkinType.typeASimplyConnectedBase 1).support :=
  ⟨DynkinType.typeASimpleIndex 1 0, DynkinType.mem_typeASimplyConnectedBase_support.mpr (by simp)⟩

private lemma epsilonOne_snoc_false {L : ℕ} (ξ : Fin L → Bool) :
    epsilonOne (Fin.snoc (α := fun _ ↦ Bool) ξ false) = epsilonOne ξ := by
  refine epsilonOne_eq_iff.mpr ⟨fun i hi ↦ ?_, ?_⟩
  · rcases le_or_gt i L with hle | hgt
    · rw [pathEnc_snoc_of_le ξ false hle]; exact neg_epsilonOne_le_pathEnc ξ i
    · rw [show i = L + 1 by omega, pathEnc_snoc_last]; simp only [Bool.false_eq_true, ↓reduceIte]
      have := neg_epsilonOne_le_pathEnc ξ L; omega
  · obtain ⟨i, hi, heq⟩ := exists_pathEnc_eq_neg_epsilonOne ξ
    exact ⟨i, by omega, by rw [pathEnc_snoc_of_le ξ false hi, heq]⟩

private lemma epsilonOne_snoc_true {L : ℕ} (ξ : Fin L → Bool) :
    epsilonOne (Fin.snoc (α := fun _ ↦ Bool) ξ true) =
      if (epsilonOne ξ : ℤ) + pathEnc ξ L = 0 then epsilonOne ξ + 1 else epsilonOne ξ := by
  have hge := neg_epsilonOne_le_pathEnc ξ L
  split_ifs with heq
  · refine epsilonOne_eq_iff.mpr ⟨fun i hi ↦ ?_, L + 1, le_rfl, ?_⟩
    · rcases le_or_gt i L with hle | hgt
      · rw [pathEnc_snoc_of_le ξ true hle]; have := neg_epsilonOne_le_pathEnc ξ i; omega
      · rw [show i = L + 1 by omega, pathEnc_snoc_last]; simp only [↓reduceIte]; omega
    · rw [pathEnc_snoc_last]; simp only [↓reduceIte]; omega
  · refine epsilonOne_eq_iff.mpr ⟨fun i hi ↦ ?_, ?_⟩
    · rcases le_or_gt i L with hle | hgt
      · rw [pathEnc_snoc_of_le ξ true hle]; exact neg_epsilonOne_le_pathEnc ξ i
      · rw [show i = L + 1 by omega, pathEnc_snoc_last]; simp only [↓reduceIte]; omega
    · obtain ⟨i, hi, hp⟩ := exists_pathEnc_eq_neg_epsilonOne ξ
      exact ⟨i, by omega, by rw [pathEnc_snoc_of_le ξ true hi, hp]⟩

private lemma wordCrystal_ε_φ_ofFn_aux : ∀ {L : ℕ} (η : Fin L → Bool),
    typeAOneStdCrystal.wordCrystal.ε typeAOneSimpleRoot (List.ofFn η) = epsilonOne η ∧
      (typeAOneStdCrystal.wordCrystal.φ typeAOneSimpleRoot (List.ofFn η) : ℤ) =
        (epsilonOne η : ℤ) + pathEnc η L
  | 0, η => by simp [epsilonOne_eq_zero_iff.mpr fun i hi ↦ by simp [Nat.le_zero.mp hi]]
  | L + 1, η => by
    let ξ := Fin.init η; let b := η (Fin.last L)
    have hη : η = Fin.snoc (α := fun _ ↦ Bool) ξ b := (Fin.snoc_init_self η).symm
    have hofFn : List.ofFn η = List.ofFn ξ ++ [b] := by
      rw [List.ofFn_succ', List.concat_eq_append]; rfl
    obtain ⟨ihε, ihφ⟩ := wordCrystal_ε_φ_ofFn_aux ξ
    rw [hofFn, hη, wordCrystal_ε_append, wordCrystal_φ_append, wordCrystal_ε_singleton,
      wordCrystal_φ_singleton, ihε]
    cases b
    · rw [epsilonOne_snoc_false, pathEnc_snoc_last]
      simp only [typeAOneStdCrystal_ε, typeAOneStdCrystal_φ, Bool.false_eq_true, ↓reduceIte,
        Nat.zero_sub, add_zero, Nat.sub_zero]
      exact ⟨trivial, by omega⟩
    · simp only [typeAOneStdCrystal_ε, typeAOneStdCrystal_φ, ↓reduceIte, zero_add,
        epsilonOne_snoc_true, pathEnc_snoc_last]
      split_ifs with hz <;> omega

/-- Identification of `typeAOneStdCrystal.wordCrystal.ε` on `List.ofFn η` with
$\varepsilon_1(\eta)$. -/
theorem wordCrystal_ε_ofFn {L : ℕ} (η : Fin L → Bool) :
    typeAOneStdCrystal.wordCrystal.ε typeAOneSimpleRoot (List.ofFn η) = epsilonOne η :=
  (wordCrystal_ε_φ_ofFn_aux η).1
/-- Identification of `typeAOneStdCrystal.wordCrystal.φ` on `List.ofFn η` with
$\varepsilon_1(\eta) + S_L(\eta)$. -/
theorem wordCrystal_φ_ofFn {L : ℕ} (η : Fin L → Bool) :
    (typeAOneStdCrystal.wordCrystal.φ typeAOneSimpleRoot (List.ofFn η) : ℤ) =
      (epsilonOne η : ℤ) + pathEnc η L :=
  (wordCrystal_ε_φ_ofFn_aux η).2

private lemma ofFn_split_at {L : ℕ} (η : Fin L → Bool) (idx : Fin L) : List.ofFn η =
    List.ofFn (fun j : Fin idx.1 ↦ η ⟨j.1, by omega⟩) ++
      (η idx :: List.ofFn (fun j : Fin (L - (idx.1 + 1)) ↦ η ⟨idx.1 + 1 + j.1, by omega⟩)) := by
  have hi : idx.1 < L := idx.2
  refine List.ext_getElem (by simp; omega) fun k hk1 hk2 ↦ ?_
  rw [List.getElem_ofFn]; rcases lt_trichotomy k idx.1 with hlt | rfl | hgt
  · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
  · rw [List.getElem_append_right (by simp)]; simp
  · rw [List.getElem_append_right (by simp; omega)]
    have hlen : (List.ofFn fun j : Fin idx.1 ↦ η ⟨j.1, by omega⟩).length = idx.1 := List.length_ofFn
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - idx.1 ≠ 0)
    simp only [show k - (List.ofFn fun j : Fin idx.1 ↦ η ⟨j.1, by omega⟩).length = m + 1 by omega,
      List.getElem_cons_succ, List.getElem_ofFn]
    congr 1; ext; dsimp only; omega

private lemma pathEnc_prefix {L : ℕ} (η : Fin L → Bool) {m : ℕ} (hm : m ≤ L) :
    ∀ {j : ℕ}, j ≤ m → pathEnc (fun t : Fin m ↦ η ⟨t.1, by omega⟩) j = pathEnc η j
  | 0, _ => by simp
  | j + 1, hj => by rw [pathEnc_succ _ (by omega), pathEnc_succ η (by omega),
      pathEnc_prefix η hm (by omega)]
private lemma pathEnc_suffix {L : ℕ} (η : Fin L → Bool) {m : ℕ} (hm : m ≤ L) : ∀ {j : ℕ},
    j ≤ L - m → pathEnc (fun t : Fin (L - m) ↦ η ⟨m + t.1, by omega⟩) j =
      pathEnc η (m + j) - pathEnc η m
  | 0, _ => by simp
  | j + 1, hj => by
    have hlt1 : j < L - m := by omega
    have hlt2 : m + j < L := by omega
    rw [pathEnc_succ _ hlt1, pathEnc_suffix η hm (by omega),
      show m + (j + 1) = (m + j) + 1 by omega, pathEnc_succ η hlt2]
    dsimp only; omega

/-- Agreement of Kashiwara raising `typeAOneStdCrystal.wordCrystal.e` on `List.ofFn η` with
`kashiwaraE1Raw` whenever $1 \le \varepsilon_1(\eta)$. -/
theorem wordCrystal_e_ofFn_eq_some {L : ℕ} {η : Fin L → Bool} (hpos : 1 ≤ epsilonOne η) :
    typeAOneStdCrystal.wordCrystal.e typeAOneSimpleRoot (List.ofFn η) =
      some (List.ofFn (kashiwaraE1Raw η)) := by
  have hk1 := firstMinIdx_pos_of_pos hpos; have hkL := firstMinIdx_le η
  let idx : Fin L := ⟨firstMinIdx η - 1, by omega⟩
  have hidx_val : idx.1 = firstMinIdx η - 1 := rfl
  obtain ⟨_, hη1, _, _, _⟩ := e1_core hpos
  let ξL : Fin idx.1 → Bool := fun j ↦ η ⟨j.1, by omega⟩
  let ξR : Fin (L - (idx.1 + 1)) → Bool := fun j ↦ η ⟨idx.1 + 1 + j.1, by omega⟩
  have hsplit1 : List.ofFn η = List.ofFn ξL ++ (true :: List.ofFn ξR) := by
    simpa [ξL, ξR, show η idx = true from hη1] using ofFn_split_at η idx
  have hsplit2 : List.ofFn (kashiwaraE1Raw η) = List.ofFn ξL ++ (false :: List.ofFn ξR) := by
    rw [show kashiwaraE1Raw η = Function.update η idx false from dite_eq_left hk1,
      ofFn_split_at (Function.update η idx false) idx, Function.update_self]
    congr 1
    · congr 1; funext j; rw [Function.update_of_ne]
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; have := j.2; omega
    · congr 2; funext j; rw [Function.update_of_ne]
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
  have hm1 : idx.1 + 1 = firstMinIdx η := by omega
  have hεR : epsilonOne ξR = 0 := by
    rw [epsilonOne_eq_zero_iff]; intro j hj
    rw [show ξR = fun t : Fin (L - (idx.1 + 1)) ↦ η ⟨(idx.1 + 1) + t.1, by omega⟩ from rfl,
      pathEnc_suffix η (by omega) hj, hm1, pathEnc_firstMinIdx]
    have := neg_epsilonOne_le_pathEnc η (firstMinIdx η + j); omega
  have hφL : typeAOneStdCrystal.wordCrystal.φ typeAOneSimpleRoot (List.ofFn ξL) = 0 := by
    have hstep := pathEnc_succ η idx.2
    rw [hm1, pathEnc_firstMinIdx, show η idx = true from hη1] at hstep
    simp only [↓reduceIte] at hstep
    have hepsL : epsilonOne ξL = epsilonOne η - 1 := by
      refine epsilonOne_eq_iff.mpr ⟨fun j hj ↦ ?_, idx.1, le_rfl, ?_⟩
      · rw [pathEnc_prefix η (by omega) hj]
        have := lt_pathEnc_of_lt_firstMinIdx η (by omega : j < firstMinIdx η); omega
      · rw [pathEnc_prefix η (by omega) le_rfl]; omega
    have hφ := wordCrystal_φ_ofFn ξL
    rw [hepsL, pathEnc_prefix η (by omega) le_rfl] at hφ; omega
  have hε_cons :
      typeAOneStdCrystal.wordCrystal.ε typeAOneSimpleRoot (true :: List.ofFn ξR) = 1 := by
    rw [wordCrystal_ε_cons, wordCrystal_ε_ofFn, hεR]; simp
  rw [hsplit1, hsplit2,
    wordCrystal_e_append_of_lt (c := typeAOneStdCrystal) (by rw [hφL, hε_cons]; omega),
    wordCrystal_e_cons_of_le (c := typeAOneStdCrystal) (by rw [wordCrystal_ε_ofFn, hεR]; simp)]
  simp

/-- Agreement of Kashiwara lowering `typeAOneStdCrystal.wordCrystal.f` on `List.ofFn η` with
`kashiwaraF1Raw` whenever $2 |\eta| < L + \varepsilon_1(\eta)$. -/
theorem wordCrystal_f_ofFn_eq_some {L : ℕ} {η : Fin L → Bool}
    (h : 2 * bitWeight η < L + epsilonOne η) :
    typeAOneStdCrystal.wordCrystal.f typeAOneSimpleRoot (List.ofFn η) =
      some (List.ofFn (kashiwaraF1Raw η)) := by
  have hi : lastMinIdx η < L := by rw [lastMinIdx_lt_iff, pathEnc_self]; omega
  rw [typeAOneStdCrystal.wordCrystal.f_eq_some_iff,
    wordCrystal_e_ofFn_eq_some (by rw [(epsilonOne_kashiwaraF1Raw hi).1]; omega),
    kashiwaraE1Raw_kashiwaraF1Raw hi]

end KashiwaraOperatorsAndCrystalBridge

/-! ### 5. Restricted Partition Functions $Z^{(r)}_{L,s}(q)$ and Bosonic Difference Formulas -/

section RestrictedPartitionFunctionsAndProp10

/-- Restricted partition function
$Z^{(r)}_{L,s}(q) = \sum_{\eta \in \mathcal{H}^{(r)}(L,s)} q^{E(\eta)}$. -/
noncomputable def bitZEps (R : Type*) [Semiring R] (L s r : ℕ) : R[X] :=
  ∑ η : BitSeqEps L s r, Polynomial.X ^ bitEnergy η.1.1
theorem bitZEps_def (R : Type*) [Semiring R] (L s r : ℕ) :
    bitZEps R L s r = ∑ η : BitSeqEps L s r, Polynomial.X ^ bitEnergy η.1.1 := by rfl
theorem map_bitZEps {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (L s r : ℕ) :
    (bitZEps R L s r).map f = bitZEps S L s r := by simp [bitZEps_def, Polynomial.map_sum]
/-- Slice decomposition $Z_{L,s}(q) = \sum_{r=0}^s Z^{(r)}_{L,s}(q)$. -/
theorem bitZ_eq_sum_bitZEps (R : Type*) [Semiring R] (L s : ℕ) :
    bitZ R L s = ∑ r ∈ Finset.range (s + 1), bitZEps R L s r := by
  rw [bitZ_def]
  refine (Fintype.sum_equiv (bitSeqEquivSigmaEps L s) _
    (fun p ↦ (Polynomial.X : R[X]) ^ bitEnergy p.2.1.1) (fun _ ↦ rfl)).trans ?_
  rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]; rfl
theorem bitZEps_eq_zero_of_lt {R : Type*} [Semiring R] {L s r : ℕ} (h : s < r) :
    bitZEps R L s r = 0 := by have := isEmpty_bitSeqEps_of_lt (L := L) h; simp [bitZEps_def]
theorem bitZEps_eq_zero_of_two_mul_gt {R : Type*} [Semiring R] {L s r : ℕ} (h : L + r < 2 * s) :
    bitZEps R L s r = 0 := by have := isEmpty_bitSeqEps_of_two_mul_gt h; simp [bitZEps_def]
/-- Reduction $Z^{(r)}_{L,s}(q) = Z^{(0)}_{L,s-r}(q)$ for $r \le s$ and $2s \le L + r$. -/
theorem bitZEps_eq_bitZEps_zero {R : Type*} [Semiring R] {L s r : ℕ} (hr : r ≤ s)
    (hL : 2 * s ≤ L + r) : bitZEps R L s r = bitZEps R L (s - r) 0 :=
  (Fintype.sum_equiv (bitSeqEpsZeroEquiv hr hL) _ _ fun η ↦ by
    rw [bitEnergy_bitSeqEpsZeroEquiv hr hL η]).symm
@[simp, grind =] theorem bitZEps_zero_zero (R : Type*) [Semiring R] (L : ℕ) :
    bitZEps R L 0 0 = 1 := by
  let z0 : BitSeqEps L 0 0 := ⟨⟨fun _ ↦ false, bitWeight_const_false L⟩, epsilonOne_const_false L⟩
  rw [bitZEps_def, Finset.sum_eq_single z0]; · simp [z0]
  · exact fun η _ hne ↦ absurd (Subtype.ext (Subtype.ext (bitWeight_eq_zero_iff.mp η.1.2))) hne
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
/-- Half-domain boundary conditions $Z^{(0)}_{L,0}(q) = 1$ and $Z^{(0)}_{2s-1,s}(q) = 0$ for
$s \ge 1$. -/
theorem hasHalfBoundary_bitZEps_zero (R : Type*) [Semiring R] :
    HasHalfBoundary (fun L s ↦ bitZEps R L s 0) :=
  (hasHalfBoundary_iff _).mpr ⟨bitZEps_zero_zero R,
    fun _ hs ↦ bitZEps_eq_zero_of_two_mul_gt (by omega)⟩

private lemma pathEnc_comp_cast {M N : ℕ} (h : M = N) (η : Fin N → Bool) (i : ℕ) :
    pathEnc (η ∘ Fin.cast h) i = pathEnc η i := by subst h; rfl
private lemma epsilonOne_comp_cast {M N : ℕ} (h : M = N) (η : Fin N → Bool) :
    epsilonOne (η ∘ Fin.cast h) = epsilonOne η := by subst h; rfl
private lemma pathEnc_extendZeroOnes_le (m k : ℕ) (ξ : Fin m → Bool) {i : ℕ} (hi : i ≤ m) :
    pathEnc (extendZeroOnes m k ξ) i = pathEnc ξ i := by
  induction k with
  | zero => rw [extendZeroOnes_zero, pathEnc_snoc_of_le ξ false hi]
  | succ k ih => rw [extendZeroOnes_succ, pathEnc_snoc_of_le _ true (by omega), ih]
private lemma pathEnc_extendZeroOnes_gt (m k : ℕ) (ξ : Fin m → Bool) : ∀ {i : ℕ}, m < i →
    i ≤ (m + 1) + k →
      pathEnc (extendZeroOnes m k ξ) i = pathEnc ξ m + 1 - ((i - (m + 1) : ℕ) : ℤ) := by
  induction k with
  | zero =>
    intro i hgt hi; obtain rfl : i = m + 1 := by omega
    rw [extendZeroOnes_zero, pathEnc_snoc_last]; simp
  | succ k ih =>
    intro i hgt hi; rcases le_or_gt i ((m + 1) + k) with hle | hlast
    · rw [extendZeroOnes_succ, pathEnc_snoc_of_le _ true hle, ih hgt hle]
    · obtain rfl : i = ((m + 1) + k) + 1 := by omega
      rw [extendZeroOnes_succ, pathEnc_snoc_last, ih (by omega) le_rfl]; simp only [↓reduceIte]
      omega

/-- Subset $\mathcal{H}^+_{(k)}(L, s)$ of $\mathcal{H}^{(0)}(L, s)$ with last `0` at $L - k$. -/
abbrev BitSeqPlusLastZero (L s k : ℕ) : Type :=
  {η : BitSeqLastZero L s k // epsilonOne η.1.1 = 0}
/-- Emptiness of $\mathcal{H}^+_{(0)}(2s, s)$ for $1 \le s$. -/
theorem isEmpty_bitSeqPlusLastZero_two_mul {s : ℕ} (hs : 1 ≤ s) :
    IsEmpty (BitSeqPlusLastZero (2 * s) s 0) :=
  ⟨fun η ↦ by
    let ξ := bitSeqLastZeroEquiv (Nat.zero_le s) (by omega : s < 2 * s) η.1
    have hp : pathEnc ξ.1 (2 * s - 1 - 0) = -1 := by rw [pathEnc_self, ξ.2]; omega
    have h0 := epsilonOne_eq_zero_iff.mp η.2 (2 * s - 1 - 0) (by omega)
    rw [eq_extendZeroOnes_of_mem (Nat.zero_le s) (by omega) η.1, pathEnc_comp_cast,
      pathEnc_extendZeroOnes_le _ _ _ le_rfl] at h0
    change 0 ≤ pathEnc ξ.1 (2 * s - 1 - 0) at h0; omega⟩

/-- Classification of $\mathcal{H}^{(0)}(L, s)$ ($s < L$) by the position of the last `0`. -/
noncomputable def bitSeqEpsZeroEquivSigmaLastZero {L s : ℕ} (hs : s < L) :
    BitSeqEps L s 0 ≃ Σ k : Fin (s + 1), BitSeqPlusLastZero L s k where
  toFun η := ⟨Classical.choose (exists_lastZero hs η.1),
    ⟨⟨η.1, (Classical.choose_spec (exists_lastZero hs η.1)).1⟩, η.2⟩⟩
  invFun p := ⟨p.2.1.1, p.2.2⟩
  left_inv _ := rfl
  right_inv p := by
    obtain ⟨k, ⟨⟨η, hη⟩, _⟩⟩ := p
    have hk := (Classical.choose_spec (exists_lastZero hs η)).2 k hη; subst hk; rfl

/-- Truncation equivalence $\mathcal{H}^+_{(k)}(L, s) \simeq \mathcal{H}^{(0)}(L - 1 - k, s - k)$
for $k \le s$ and $2s \le L$ ($s \ge 1$). -/
def bitSeqPlusLastZeroEquiv {L s k : ℕ} (hks : k ≤ s) (hs : 1 ≤ s) (hL : 2 * s ≤ L) :
    BitSeqPlusLastZero L s k ≃ BitSeqEps (L - 1 - k) (s - k) 0 := by
  have hslt : s < L := by omega
  let e := bitSeqLastZeroEquiv hks hslt
  have hiff : ∀ ξ : BitSeq (L - 1 - k) (s - k),
      epsilonOne (e.symm ξ).1.1 = 0 ↔ epsilonOne ξ.1 = 0 := fun ξ ↦ by
    change epsilonOne (extendZeroOnes (L - 1 - k) k ξ.1 ∘ Fin.cast _) = 0 ↔ _
    rw [epsilonOne_comp_cast, epsilonOne_eq_zero_iff, epsilonOne_eq_zero_iff]
    refine ⟨fun hall i hi ↦ ?_, fun hall i hi ↦ ?_⟩
    · rw [← pathEnc_extendZeroOnes_le (L - 1 - k) k ξ.1 hi]; exact hall i (by omega)
    · rcases le_or_gt i (L - 1 - k) with hle | hgt
      · rw [pathEnc_extendZeroOnes_le (L - 1 - k) k ξ.1 hle]; exact hall i hle
      · rw [pathEnc_extendZeroOnes_gt (L - 1 - k) k ξ.1 hgt (by omega), pathEnc_self, ξ.2]; omega
  exact
    { toFun := fun η ↦ ⟨e η.1, (hiff (e η.1)).mp (by rw [e.symm_apply_apply]; exact η.2)⟩
      invFun := fun ξ ↦ ⟨e.symm ξ, (hiff ξ).mpr ξ.2⟩
      left_inv := fun η ↦ Subtype.ext (e.left_inv η.1)
      right_inv := fun ξ ↦ Subtype.ext (e.right_inv ξ.1) }

/-- Linear recursion for $Z^{(0)}_{L,s}(q)$ when $1 \le s$ and $2s \le L$. -/
theorem bitZEps_zero_rec {R : Type*} [Semiring R] {L s : ℕ} (hs : 1 ≤ s) (hL : 2 * s ≤ L) :
    bitZEps R L s 0 = bosonicRecRhs (fun a b ↦ bitZEps R a b 0) L s := by
  have hslt : s < L := by omega
  rw [bitZEps_def]
  refine (Fintype.sum_equiv (bitSeqEpsZeroEquivSigmaLastZero hslt) _
    (fun p ↦ (Polynomial.X : R[X]) ^ bitEnergy p.2.1.1.1) (fun _ ↦ rfl)).trans ?_
  rw [Fintype.sum_sigma]
  refine sum_fin_succ_eq_bosonicRecRhs (fun a b ↦ bitZEps R a b 0) L s hslt _ ?_ fun j ↦ ?_
  · refine (Fintype.sum_equiv (bitSeqPlusLastZeroEquiv (Nat.zero_le s) hs hL) _
      (fun ξ ↦ (Polynomial.X : R[X]) ^ bitEnergy ξ.1.1) fun η ↦ ?_).trans
      (bitZEps_def R (L - 1) s 0).symm
    exact congrArg ((Polynomial.X : R[X]) ^ ·)
      (bitEnergy_bitSeqLastZeroEquiv_zero hslt η.1).symm
  · have hks : j.succ.1 ≤ s := Nat.succ_le_of_lt j.2
    refine (Fintype.sum_equiv (bitSeqPlusLastZeroEquiv hks hs hL) _
      (fun ξ ↦ (Polynomial.X : R[X]) ^ (L - j.succ.1) * (Polynomial.X : R[X]) ^ bitEnergy ξ.1.1)
      fun η ↦ ?_).trans (by rw [← Finset.mul_sum, ← bitZEps_def])
    exact congrArg ((Polynomial.X : R[X]) ^ ·)
      (bitEnergy_bitSeqLastZeroEquiv_pos (Nat.succ_pos j.1) hks hslt η.1) |>.trans
      (by rw [Nat.add_comm, pow_add]; rfl)

/-- Identification $Z^{(0)}_{L,s}(q) = X^+_{L,s}(q)$ for $s \le \lfloor (L + 1) / 2 \rfloor$. -/
theorem bitZEps_zero_eq_bosonicXPlus (R : Type*) [Semiring R] {L s : ℕ} (hs : s ≤ (L + 1) / 2) :
    bitZEps R L s 0 = bosonicXPlus L s :=
  eq_bosonicXPlus_of_rec (hasHalfBoundary_bitZEps_zero R)
    (fun _ _ hs1 h2s ↦ bitZEps_zero_rec hs1 h2s) hs

/-- Bosonic difference formula $Z^{(r)}_{L,s}(q) = \binom{L}{s - r}_q - \binom{L}{s - r - 1}_q$
over any ring `R` whenever $(r = 0 \land 2s \le L + 1) \lor 2s \le L + r$. -/
theorem bitZEps_eq_sub_intQBinom (R : Type*) [Ring R] {L s r : ℕ}
    (h : (r = 0 ∧ 2 * s ≤ L + 1) ∨ 2 * s ≤ L + r) :
    bitZEps R L s r = intQBinom (Polynomial.X : R[X]) L ((s : ℤ) - r) -
      intQBinom (Polynomial.X : R[X]) L ((s : ℤ) - r - 1) := by
  have hzero : ∀ {m : ℕ}, 2 * m ≤ L + 1 → bitZEps R L m 0 =
      intQBinom (Polynomial.X : R[X]) L (m : ℤ) -
        intQBinom (Polynomial.X : R[X]) L ((m : ℤ) - 1) := fun {m} hm ↦ by
    rw [bitZEps_zero_eq_bosonicXPlus R (by omega), bosonicXPlus_eq_sub_qBinom (by omega),
      intQBinom_natCast]; congr 1
    rcases eq_or_ne m 0 with rfl | hm0; · simp
    · simp [hm0, show (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) by omega]
  rcases h with ⟨rfl, h0⟩ | hlr
  · simpa using hzero h0
  · rcases lt_or_ge s r with hlt | hr
    · rw [bitZEps_eq_zero_of_lt hlt, intQBinom_of_neg _ _ (by omega),
        intQBinom_of_neg _ _ (by omega), sub_zero]
    · rw [bitZEps_eq_bitZEps_zero hr hlr, hzero (by omega),
        show ((s - r : ℕ) : ℤ) = (s : ℤ) - r by omega]

/-- Bosonic difference formula $Z^{(r)}_{L,s}(q) = \binom{L}{s - r}_q - \binom{L}{s - r - 1}_q$
over any ring `R` whenever $2s \le L$, for all $r \in \mathbb{N}$. -/
theorem bitZEps_eq_sub_intQBinom_of_two_mul_le (R : Type*) [Ring R] {L s : ℕ} (hL : 2 * s ≤ L)
    (r : ℕ) : bitZEps R L s r = intQBinom (Polynomial.X : R[X]) L ((s : ℤ) - r) -
      intQBinom (Polynomial.X : R[X]) L ((s : ℤ) - r - 1) :=
  bitZEps_eq_sub_intQBinom R (Or.inr (by omega))

/-- Agreement $Z^{(r)}_{2n+a,n}(q) = \mathrm{bosonicZ}(q, n, a, r)$ over any ring `R`. -/
theorem bitZEps_two_mul_add_a (R : Type*) [Ring R] (n a r : ℕ) :
    bitZEps R (2 * n + a) n r = bosonicZ (Polynomial.X : R[X]) n a r := by
  rw [bosonicZ_def]; exact bitZEps_eq_sub_intQBinom_of_two_mul_le R (by omega) r

/-- Nonnegativity of all coefficients of $Z^{(r)}_{2n+a,n}(q)$ in any ordered ring `R`. -/
theorem bosonicZ_coeff_nonneg {R : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    (n a r j : ℕ) : (0 : R) ≤ (bosonicZ (Polynomial.X : R[X]) n a r).coeff j := by
  rw [← bitZEps_two_mul_add_a R n a r, ← map_bitZEps (Nat.castRingHom R), Polynomial.coeff_map]
  exact Nat.cast_nonneg _

/-- Genuine-carrier counterexamples showing $Z^{(r)}_{L,s}(q) \ne \binom{L}{s-r}_q -
\binom{L}{s-r-1}_q$ when $2s > L + r$ at $(L, s, r) = (2, 2, 0)$ and $(4, 3, 1)$. -/
theorem prop10_counterexamples :
    (bitZEps ℤ 2 2 0 = 0 ∧
      intQBinom (Polynomial.X : ℤ[X]) 2 2 - intQBinom (Polynomial.X : ℤ[X]) 2 1 = -Polynomial.X ∧
      bitZEps ℤ 2 2 0 ≠
        intQBinom (Polynomial.X : ℤ[X]) 2 2 - intQBinom (Polynomial.X : ℤ[X]) 2 1) ∧
    (bitZEps ℤ 4 3 1 = 0 ∧
      intQBinom (Polynomial.X : ℤ[X]) 4 2 - intQBinom (Polynomial.X : ℤ[X]) 4 1 =
        Polynomial.X ^ 2 + Polynomial.X ^ 4 ∧
      bitZEps ℤ 4 3 1 ≠
        intQBinom (Polynomial.X : ℤ[X]) 4 2 - intQBinom (Polynomial.X : ℤ[X]) 4 1) := by
  have h0_220 : bitZEps ℤ 2 2 0 = 0 := bitZEps_eq_zero_of_two_mul_gt (by omega)
  have h0_431 : bitZEps ℤ 4 3 1 = 0 := bitZEps_eq_zero_of_two_mul_gt (by omega)
  have h21 : qBinom (Polynomial.X : ℤ[X]) 2 1 = 1 + Polynomial.X := by
    rw [qBinom_one_right, qInt_succ, qInt_one_right, pow_one]
  have h31 : qBinom (Polynomial.X : ℤ[X]) 3 1 = 1 + Polynomial.X + Polynomial.X ^ 2 := by
    rw [qBinom_one_right, qInt_succ, qInt_succ, qInt_one_right, pow_one]
  have h32 : qBinom (Polynomial.X : ℤ[X]) 3 2 = 1 + Polynomial.X + Polynomial.X ^ 2 := by
    rw [qBinom_eq_qBinom_sub _ (by omega : 2 ≤ 3)]; exact h31
  have h41 : qBinom (Polynomial.X : ℤ[X]) 4 1 =
      1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
    rw [qBinom_one_right, qInt_succ, qInt_succ, qInt_succ, qInt_one_right, pow_one]
  have h42 : qBinom (Polynomial.X : ℤ[X]) 4 2 =
      1 + Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
    rw [qBinom_succ_succ, h32, h31]; ring
  have hrhs1 : intQBinom (Polynomial.X : ℤ[X]) 2 2 - intQBinom (Polynomial.X : ℤ[X]) 2 1 =
      -Polynomial.X := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
      intQBinom_natCast, intQBinom_natCast, qBinom_self, h21]; ring
  have hrhs2 : intQBinom (Polynomial.X : ℤ[X]) 4 2 - intQBinom (Polynomial.X : ℤ[X]) 4 1 =
      Polynomial.X ^ 2 + Polynomial.X ^ 4 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
      intQBinom_natCast, intQBinom_natCast, h42, h41]; ring
  refine ⟨⟨h0_220, hrhs1, ?_⟩, ⟨h0_431, hrhs2, ?_⟩⟩
  · rw [h0_220, hrhs1]; intro heq; have := congrArg (fun p : ℤ[X] ↦ p.coeff 1) heq; simp at this
  · rw [h0_431, hrhs2]; intro heq; have := congrArg (fun p : ℤ[X] ↦ p.coeff 2) heq; simp at this

/-- Explicit depth values $\varepsilon_1(\eta)$ classifying the ten elements of $\mathcal{H}(5, 2)$
into $\mathcal{H}^{(0)}(5, 2)$, $\mathcal{H}^{(1)}(5, 2)$, and $\mathcal{H}^{(2)}(5, 2)$. -/
theorem example5_slices_five_two :
    epsilonOne ![false, false, true, true, false] = 0 ∧
      epsilonOne ![false, false, false, true, true] = 0 ∧
      epsilonOne ![false, true, false, true, false] = 0 ∧
      epsilonOne ![false, true, false, false, true] = 0 ∧
      epsilonOne ![false, false, true, false, true] = 0 ∧
      epsilonOne ![false, true, true, false, false] = 1 ∧
      epsilonOne ![true, false, true, false, false] = 1 ∧
      epsilonOne ![true, false, false, true, false] = 1 ∧
      epsilonOne ![true, false, false, false, true] = 1 ∧
      epsilonOne ![true, true, false, false, false] = 2 := by decide

/-- Slice cardinalities and restricted partition functions $Z^{(r)}_{5,2}(q)$ for $r = 0, 1, 2$
over any semiring `R`. -/
theorem example5_bitZEps_five_two (R : Type*) [Semiring R] :
    Fintype.card (BitSeqEps 5 2 0) = 5 ∧ Fintype.card (BitSeqEps 5 2 1) = 4 ∧
      Fintype.card (BitSeqEps 5 2 2) = 1 ∧
      bitZEps R 5 2 0 = Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 +
        Polynomial.X ^ 5 + Polynomial.X ^ 6 ∧
      bitZEps R 5 2 1 = Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 ∧
      bitZEps R 5 2 2 = 1 := by
  have hz0 : bitZEps R 5 2 0 = Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 +
      Polynomial.X ^ 5 + Polynomial.X ^ 6 := by
    rw [bitZEps_zero_eq_bosonicXPlus R (by omega), bosonicXPlus_five_two]
  have hz2 : bitZEps R 5 2 2 = 1 := by
    rw [bitZEps_eq_bitZEps_zero (le_refl 2) (by omega), Nat.sub_self, bitZEps_zero_zero]
  have hz1_nat : bitZEps ℕ 5 2 1 =
      Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
    apply Polynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
    rw [map_bitZEps]; simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X]
    have hsum := bitZ_eq_sum_bitZEps ℤ 5 2
    have hz0Z : bitZEps ℤ 5 2 0 = Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 +
        Polynomial.X ^ 5 + Polynomial.X ^ 6 := by
      rw [bitZEps_zero_eq_bosonicXPlus ℤ (by omega), bosonicXPlus_five_two]
    have hz2Z : bitZEps ℤ 5 2 2 = 1 := by
      rw [bitZEps_eq_bitZEps_zero (le_refl 2) (by omega), Nat.sub_self, bitZEps_zero_zero]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      bitZ_five_two ℤ, hz0Z, hz2Z] at hsum
    linear_combination -hsum
  have hz1 : bitZEps R 5 2 1 =
      Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
    rw [← map_bitZEps (Nat.castRingHom R), hz1_nat]; simp
  exact ⟨by decide, by decide, by decide, hz0, hz1, hz2⟩

end RestrictedPartitionFunctionsAndProp10

end Papers.arxiv_2412_19503
