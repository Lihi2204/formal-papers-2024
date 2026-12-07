module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Verónica Becher, Olivier Carton, and Santiago Figueira, "Rauzy complexity and block entropy",
arXiv:2406.18383 (v2), https://arxiv.org/abs/2406.18383v2. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2406_18383.MarkovChain

/-!
# Generic Binary Sequences and Asymptotic Word-Frequency Formulas

Generic infinite binary sequences for finite-state symbol-labeled Markov chains, asymptotic
word-frequency formulas for block entropy and Rauzy complexities $\beta_\ell, \gamma_\ell$, and
constructive existence of generic and Borel normal binary sequences.

## Main declarations
- `IsGenericFor`, `isGenericFor_def`, `isGenericFor_iff_nonempty`:
  generic binary sequences whose empirical word frequencies converge to $\mu([w])$.
- `tendsto_rauzyGammaWord_of_tendsto_freq`, `tendsto_rauzyBetaWord_of_tendsto_freq`,
  `IsGenericFor.tendsto_blockEntropyWord`, `IsGenericFor.lowerBlockEntropyLen_eq`,
  `IsGenericFor.upperBlockEntropyLen_eq`, `IsGenericFor.tendsto_rauzyGammaWord`,
  `IsGenericFor.tendsto_rauzyBetaWord`, `IsGenericFor.lowerRauzyGammaLen_eq`,
  `IsGenericFor.upperRauzyGammaLen_eq`, `IsGenericFor.lowerRauzyBetaLen_eq`,
  `IsGenericFor.upperRauzyBetaLen_eq`:
  asymptotic block-entropy and Rauzy complexity formulas from word frequencies and Markov chains.
- `exists_generic_seq`, `exists_normal_seq`:
  constructive existence of generic sequences for any finite-state labeled Markov chain and of
  Borel normal binary sequences.

## Source correspondence
In `rauzydim_R2.tex` (`arXiv:2406.18383v2`), Sections 4 and 5:
- Generic sequences for a Markov chain (Section 4, lines 1066–1070):
  `IsGenericFor`, `exists_generic_seq`.
- Existence of Borel normal sequences (Section 4, line 1082): `exists_normal_seq`.
- Word-frequency formulas for $\beta_\ell$ and $\gamma_\ell$ (Section 5,
  `Lemma~\ref{lem:freqs2betagamma}`):
  `tendsto_rauzyBetaWord_of_tendsto_freq`, `tendsto_rauzyGammaWord_of_tendsto_freq`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Topology
open Filter

namespace Papers.arxiv_2406_18383

/-! ### 1. Generic Sequences and Asymptotic Word-Frequency Formulas -/

section GenericAndFrequencies

/-- An infinite binary sequence `x : ℕ → Bool` is generic for `M` if every finite word `u`
appears in `x[0 : n)` with asymptotic frequency `cylProb M u`. -/
def IsGenericFor {Q : Type*} [Fintype Q] (x : ℕ → Bool) (M : LabeledMarkovChain Q) : Prop :=
  ∀ u : List Bool,
    Tendsto (fun n : ℕ ↦ InfiniteWord.wordFrequency u (List.infPrefix x n))
      atTop (nhds (cylProb M u))

lemma isGenericFor_def {Q : Type*} [Fintype Q] (x : ℕ → Bool) (M : LabeledMarkovChain Q) :
    IsGenericFor x M =
      ∀ u : List Bool,
        Tendsto (fun n : ℕ ↦ InfiniteWord.wordFrequency u (List.infPrefix x n))
          atTop (nhds (cylProb M u)) := rfl

lemma isGenericFor_iff_nonempty {Q : Type*} [Fintype Q] (x : ℕ → Bool) (M : LabeledMarkovChain Q) :
    IsGenericFor x M ↔
      ∀ u : List Bool, 1 ≤ u.length →
        Tendsto (fun n : ℕ ↦ InfiniteWord.wordFrequency u (List.infPrefix x n))
          atTop (nhds (cylProb M u)) := by
  refine ⟨fun h u _ ↦ h u, fun h u ↦ ?_⟩
  cases u with
  | nil =>
    rw [cylProb_nil]
    refine (tendsto_const_nhds (x := (1 : ℝ))).congr' (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
    dsimp only
    rw [InfiniteWord.wordFrequency_def, InfiniteWord.wordOccurrenceCount_nil,
      List.length_infPrefix, div_self (Nat.cast_ne_zero.mpr (by omega))]
  | cons b ws =>
    exact h (b :: ws) (by simp)

private lemma tendsto_nat_div_nat_add_sub (ℓ : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + 1 - ℓ : ℕ) : ℝ)) atTop (nhds 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((ℓ : ℝ) - 1) / ((n : ℝ) + 1 - (ℓ : ℝ)))
      atTop (nhds 1) := by
    have hsub : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1 - (ℓ : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (ℓ : ℝ) - 1)).div_atTop hsub)
  refine h1.congr' (eventually_atTop.2 ⟨ℓ + 1, fun n hn ↦ ?_⟩)
  dsimp only
  have hcast : ((n + 1 - ℓ : ℕ) : ℝ) = (n : ℝ) + 1 - (ℓ : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have hne : (n : ℝ) + 1 - (ℓ : ℝ) ≠ 0 := by
    have : (ℓ : ℝ) < (n : ℝ) := Nat.cast_lt.2 (by omega)
    linarith
  rw [hcast]
  field_simp
  ring

private lemma tendsto_nat_div_nat_sub (ℓ : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n - ℓ : ℕ) : ℝ)) atTop (nhds 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (ℓ : ℝ) / ((n : ℝ) - (ℓ : ℝ)))
      atTop (nhds 1) := by
    have hsub : Tendsto (fun n : ℕ ↦ (n : ℝ) - (ℓ : ℝ)) atTop atTop := by
      simpa [sub_eq_add_neg] using
        tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := -(ℓ : ℝ)))
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (ℓ : ℝ))).div_atTop hsub)
  refine h1.congr' (eventually_atTop.2 ⟨ℓ + 1, fun n hn ↦ ?_⟩)
  dsimp only
  have hcast : ((n - ℓ : ℕ) : ℝ) = (n : ℝ) - (ℓ : ℝ) := Nat.cast_sub (by omega)
  have hne : (n : ℝ) - (ℓ : ℝ) ≠ 0 := by
    have : (ℓ : ℝ) < (n : ℝ) := Nat.cast_lt.2 (by omega)
    linarith
  rw [hcast]
  field_simp
  ring

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma tendsto_blockFreq_of_tendsto_freq {x : ℕ → Bool} {u : List Bool} {p : ℝ}
    (hu : 1 ≤ u.length)
    (ht : Tendsto (fun n : ℕ ↦ InfiniteWord.wordFrequency u (List.infPrefix x n))
      atTop (nhds p)) :
    Tendsto (fun n : ℕ ↦ blockFreq u (List.infPrefix x n)) atTop (nhds p) := by
  have hmul : Tendsto (fun n : ℕ ↦
      InfiniteWord.wordFrequency u (List.infPrefix x n) *
        ((n : ℝ) / ((n + 1 - u.length : ℕ) : ℝ))) atTop (nhds (p * 1)) :=
    ht.mul (tendsto_nat_div_nat_add_sub u.length)
  rw [mul_one] at hmul
  refine hmul.congr' (eventually_atTop.2 ⟨u.length, fun n hn ↦ ?_⟩)
  dsimp only
  rw [InfiniteWord.wordFrequency_def, blockFreq_def, List.length_infPrefix]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_mul_div_cancel₀ hn_ne]

/-- Forward Rauzy complexity limit $\gamma_\ell(x[0:n)) \to \sum_w \min(\alpha_{w0}, \alpha_{w1})$
from convergence of $(\ell+1)$-word frequencies (`Lemma~\ref{lem:freqs2betagamma}`, second part). -/
theorem tendsto_rauzyGammaWord_of_tendsto_freq {x : ℕ → Bool} {ℓ : ℕ}
    {α : List Bool → ℝ}
    (hfreq : ∀ u : List Bool, u.length = ℓ + 1 →
      Tendsto (fun n : ℕ ↦ InfiniteWord.wordFrequency u (List.infPrefix x n))
        atTop (nhds (α u))) :
    Tendsto (fun n : ℕ ↦ rauzyGammaWord (List.infPrefix x n) ℓ) atTop
      (nhds (∑ w : Fin ℓ → Bool,
        min (α (blockToWord w ++ [false])) (α (blockToWord w ++ [true])))) := by
  have hsum : Tendsto (fun n : ℕ ↦
      ∑ w : Fin ℓ → Bool,
        min (InfiniteWord.wordFrequency (blockToWord w ++ [false]) (List.infPrefix x n))
          (InfiniteWord.wordFrequency (blockToWord w ++ [true]) (List.infPrefix x n)))
      atTop (nhds (∑ w : Fin ℓ → Bool,
        min (α (blockToWord w ++ [false])) (α (blockToWord w ++ [true])))) := by
    refine tendsto_finset_sum_real Finset.univ fun w _ ↦ ?_
    exact (hfreq (blockToWord w ++ [false]) (by simp)).min
      (hfreq (blockToWord w ++ [true]) (by simp))
  have hmul : Tendsto (fun n : ℕ ↦
      (∑ w : Fin ℓ → Bool,
        min (InfiniteWord.wordFrequency (blockToWord w ++ [false]) (List.infPrefix x n))
          (InfiniteWord.wordFrequency (blockToWord w ++ [true]) (List.infPrefix x n))) *
        ((n : ℝ) / ((n - ℓ : ℕ) : ℝ)))
      atTop (nhds ((∑ w : Fin ℓ → Bool,
        min (α (blockToWord w ++ [false])) (α (blockToWord w ++ [true]))) * 1)) :=
    hsum.mul (tendsto_nat_div_nat_sub ℓ)
  rw [mul_one] at hmul
  refine hmul.congr' (eventually_atTop.2 ⟨ℓ + 1, fun n hn ↦ ?_⟩)
  dsimp only
  rw [rauzyGammaWord_eq_sum_min, List.length_infPrefix, Finset.sum_div, Finset.sum_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [InfiniteWord.wordFrequency_def, List.length_infPrefix]
  rw [min_div_div_right hn_pos.le, div_mul_div_cancel₀ hn_pos.ne']

/-- Backward Rauzy complexity limit $\beta_\ell(x[0:n)) \to \sum_w \min(\alpha_{0w}, \alpha_{1w})$
from convergence of $(\ell+1)$-word frequencies (`Lemma~\ref{lem:freqs2betagamma}`, first part). -/
theorem tendsto_rauzyBetaWord_of_tendsto_freq {x : ℕ → Bool} {ℓ : ℕ}
    {α : List Bool → ℝ}
    (hfreq : ∀ u : List Bool, u.length = ℓ + 1 →
      Tendsto (fun n : ℕ ↦ InfiniteWord.wordFrequency u (List.infPrefix x n))
        atTop (nhds (α u))) :
    Tendsto (fun n : ℕ ↦ rauzyBetaWord (List.infPrefix x n) ℓ) atTop
      (nhds (∑ w : Fin ℓ → Bool,
        min (α (false :: blockToWord w)) (α (true :: blockToWord w)))) := by
  have hsum : Tendsto (fun n : ℕ ↦
      ∑ w : Fin ℓ → Bool,
        min (InfiniteWord.wordFrequency (false :: blockToWord w) (List.infPrefix x n))
          (InfiniteWord.wordFrequency (true :: blockToWord w) (List.infPrefix x n)))
      atTop (nhds (∑ w : Fin ℓ → Bool,
        min (α (false :: blockToWord w)) (α (true :: blockToWord w)))) := by
    refine tendsto_finset_sum_real Finset.univ fun w _ ↦ ?_
    exact (hfreq (false :: blockToWord w) (by simp)).min
      (hfreq (true :: blockToWord w) (by simp))
  have hmul : Tendsto (fun n : ℕ ↦
      (∑ w : Fin ℓ → Bool,
        min (InfiniteWord.wordFrequency (false :: blockToWord w) (List.infPrefix x n))
          (InfiniteWord.wordFrequency (true :: blockToWord w) (List.infPrefix x n))) *
        ((n : ℝ) / ((n - ℓ : ℕ) : ℝ)))
      atTop (nhds ((∑ w : Fin ℓ → Bool,
        min (α (false :: blockToWord w)) (α (true :: blockToWord w))) * 1)) :=
    hsum.mul (tendsto_nat_div_nat_sub ℓ)
  rw [mul_one] at hmul
  refine hmul.congr' (eventually_atTop.2 ⟨ℓ + 1, fun n hn ↦ ?_⟩)
  dsimp only
  rw [rauzyBetaWord_eq_sum_min, List.length_infPrefix, Finset.sum_div, Finset.sum_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [InfiniteWord.wordFrequency_def, List.length_infPrefix]
  rw [min_div_div_right hn_pos.le, div_mul_div_cancel₀ hn_pos.ne']

namespace IsGenericFor

variable {Q : Type*} [Fintype Q] {x : ℕ → Bool} {M : LabeledMarkovChain Q}

lemma tendsto_blockEntropyWord (hx : IsGenericFor x M) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Tendsto (fun n : ℕ ↦ blockEntropyWord (List.infPrefix x n) ℓ) atTop
      (nhds ((1 / (ℓ : ℝ)) * ∑ a : Fin ℓ → Bool, negMulLog2 (cylProb M (blockToWord a)))) := by
  have hcont : Continuous negMulLog2 := Real.continuous_negMulLog.div_const (Real.log 2)
  have hsum : Tendsto (fun n : ℕ ↦
      ∑ a : Fin ℓ → Bool, negMulLog2 (blockFreq (blockToWord a) (List.infPrefix x n)))
      atTop (nhds (∑ a : Fin ℓ → Bool, negMulLog2 (cylProb M (blockToWord a)))) := by
    refine tendsto_finset_sum_real Finset.univ fun a _ ↦ ?_
    exact hcont.continuousAt.tendsto.comp
      (tendsto_blockFreq_of_tendsto_freq (by simpa using hℓ) (hx (blockToWord a)))
  simpa [blockEntropyWord_def] using hsum.const_mul (1 / (ℓ : ℝ))

lemma lowerBlockEntropyLen_eq (hx : IsGenericFor x M) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    lowerBlockEntropyLen ℓ x =
      (1 / (ℓ : ℝ)) * ∑ a : Fin ℓ → Bool, negMulLog2 (cylProb M (blockToWord a)) :=
  (hx.tendsto_blockEntropyWord hℓ).liminf_eq

lemma upperBlockEntropyLen_eq (hx : IsGenericFor x M) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    upperBlockEntropyLen ℓ x =
      (1 / (ℓ : ℝ)) * ∑ a : Fin ℓ → Bool, negMulLog2 (cylProb M (blockToWord a)) :=
  (hx.tendsto_blockEntropyWord hℓ).limsup_eq

lemma tendsto_rauzyGammaWord (hx : IsGenericFor x M) (ℓ : ℕ) :
    Tendsto (fun n : ℕ ↦ rauzyGammaWord (List.infPrefix x n) ℓ) atTop
      (nhds (∑ w : Fin ℓ → Bool,
        min (cylProb M (blockToWord w ++ [false])) (cylProb M (blockToWord w ++ [true])))) :=
  tendsto_rauzyGammaWord_of_tendsto_freq fun u _ ↦ hx u

lemma tendsto_rauzyBetaWord (hx : IsGenericFor x M) (ℓ : ℕ) :
    Tendsto (fun n : ℕ ↦ rauzyBetaWord (List.infPrefix x n) ℓ) atTop
      (nhds (∑ w : Fin ℓ → Bool,
        min (cylProb M (false :: blockToWord w)) (cylProb M (true :: blockToWord w)))) :=
  tendsto_rauzyBetaWord_of_tendsto_freq fun u _ ↦ hx u

lemma lowerRauzyGammaLen_eq (hx : IsGenericFor x M) (ℓ : ℕ) :
    lowerRauzyGammaLen ℓ x =
      ∑ w : Fin ℓ → Bool,
        min (cylProb M (blockToWord w ++ [false])) (cylProb M (blockToWord w ++ [true])) :=
  (hx.tendsto_rauzyGammaWord ℓ).liminf_eq

lemma upperRauzyGammaLen_eq (hx : IsGenericFor x M) (ℓ : ℕ) :
    upperRauzyGammaLen ℓ x =
      ∑ w : Fin ℓ → Bool,
        min (cylProb M (blockToWord w ++ [false])) (cylProb M (blockToWord w ++ [true])) :=
  (hx.tendsto_rauzyGammaWord ℓ).limsup_eq

lemma lowerRauzyBetaLen_eq (hx : IsGenericFor x M) (ℓ : ℕ) :
    lowerRauzyBetaLen ℓ x =
      ∑ w : Fin ℓ → Bool,
        min (cylProb M (false :: blockToWord w)) (cylProb M (true :: blockToWord w)) :=
  (hx.tendsto_rauzyBetaWord ℓ).liminf_eq

lemma upperRauzyBetaLen_eq (hx : IsGenericFor x M) (ℓ : ℕ) :
    upperRauzyBetaLen ℓ x =
      ∑ w : Fin ℓ → Bool,
        min (cylProb M (false :: blockToWord w)) (cylProb M (true :: blockToWord w)) :=
  (hx.tendsto_rauzyBetaWord ℓ).limsup_eq

end IsGenericFor

end GenericAndFrequencies

/-! ### 2. Constructive Existence of Generic and Normal Sequences -/

section ConstructGeneric

private def stageDenom (k : ℕ) : ℕ :=
  (k + 1) * 2 ^ k

private def stageCount {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q)
    (k : ℕ) (w : Fin k → Bool) : ℕ :=
  ⌊(stageDenom k : ℝ) * cylProb M (blockToWord w)⌋₊

private def stageBlocks {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q) (k : ℕ) :
    List (List Bool) :=
  (Finset.univ : Finset (Fin k → Bool)).toList.flatMap
    fun w ↦ List.replicate (stageCount M k w) (blockToWord w)

private def stageWord {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q) (k : ℕ) : List Bool :=
  (stageBlocks M k).flatten

private lemma sum_flatMap_nat {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun a ↦ (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp [List.flatMap_cons, List.sum_append, ih]

private lemma sum_toList_nat {α : Type*} (s : Finset α) (f : α → ℕ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private lemma sum_map_stageBlocks {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q)
    (k : ℕ) (g : List Bool → ℕ) :
    ((stageBlocks M k).map g).sum =
      ∑ w : Fin k → Bool, stageCount M k w * g (blockToWord w) := by
  dsimp only [stageBlocks]
  rw [List.map_flatMap, sum_flatMap_nat]
  have hterm : ∀ w : Fin k → Bool,
      ((List.replicate (stageCount M k w) (blockToWord w)).map g).sum =
        stageCount M k w * g (blockToWord w) := by
    intro w
    rw [List.map_replicate, List.sum_replicate, smul_eq_mul]
  simp_rw [hterm]
  exact sum_toList_nat Finset.univ (fun w : Fin k → Bool ↦ stageCount M k w * g (blockToWord w))

private lemma length_stageBlocks_eq_sum {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q)
    (k : ℕ) :
    (stageBlocks M k).length = ∑ w : Fin k → Bool, stageCount M k w := by
  have h := sum_map_stageBlocks M k (fun _ ↦ 1)
  simpa using h

private lemma length_stageWord_eq {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q) (k : ℕ) :
    (stageWord M k).length = (stageBlocks M k).length * k := by
  rw [stageWord, List.length_flatten, sum_map_stageBlocks, length_stageBlocks_eq_sum]
  simp_rw [blockToWord_length, Finset.sum_mul]

private lemma length_stageBlocks_bounds {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q)
    (k : ℕ) :
    k * 2 ^ k ≤ (stageBlocks M k).length ∧ (stageBlocks M k).length ≤ (k + 1) * 2 ^ k := by
  have hsum_cyl := sum_cylProb_blockToWord M k
  have hcard : (Finset.univ : Finset (Fin k → Bool)).card = 2 ^ k := by simp
  have hreal_le : ((stageBlocks M k).length : ℝ) ≤ (stageDenom k : ℝ) := by
    rw [length_stageBlocks_eq_sum, Nat.cast_sum]
    calc ∑ w : Fin k → Bool, (stageCount M k w : ℝ)
        ≤ ∑ w : Fin k → Bool, (stageDenom k : ℝ) * cylProb M (blockToWord w) := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (cylProb_nonneg M _))
      _ = (stageDenom k : ℝ) * ∑ w : Fin k → Bool, cylProb M (blockToWord w) := by
          rw [← Finset.mul_sum]
      _ = (stageDenom k : ℝ) := by rw [hsum_cyl, mul_one]
  have hreal_ge : (k * 2 ^ k : ℝ) ≤ ((stageBlocks M k).length : ℝ) := by
    rw [length_stageBlocks_eq_sum, Nat.cast_sum]
    have hlt_sum : (stageDenom k : ℝ) - (2 : ℝ) ^ k <
        ∑ w : Fin k → Bool, (stageCount M k w : ℝ) := by
      have hterm : ∀ w : Fin k → Bool,
          (stageDenom k : ℝ) * cylProb M (blockToWord w) - 1 < (stageCount M k w : ℝ) := by
        intro w
        have hlt := Nat.lt_floor_add_one ((stageDenom k : ℝ) * cylProb M (blockToWord w))
        dsimp only [stageCount]
        linarith
      have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun w _ ↦ hterm w)
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_cyl, mul_one,
        Finset.sum_const, hcard, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat] at hsum_lt
      exact hsum_lt
    have hdenom : (stageDenom k : ℝ) = ((k : ℝ) + 1) * (2 : ℝ) ^ k := by
      dsimp only [stageDenom]
      push_cast
      ring
    linarith
  have hle : (stageBlocks M k).length ≤ (k + 1) * 2 ^ k := by
    exact_mod_cast hreal_le
  have hge : k * 2 ^ k ≤ (stageBlocks M k).length := by
    exact_mod_cast hreal_ge
  exact ⟨hge, hle⟩

private lemma length_stageWord_pos {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q)
    {k : ℕ} (hk : 1 ≤ k) :
    0 < (stageWord M k).length := by
  rw [length_stageWord_eq]
  have hge := (length_stageBlocks_bounds M k).1
  have hpos : 0 < k * 2 ^ k := Nat.mul_pos hk (Nat.two_pow_pos k)
  exact Nat.mul_pos (lt_of_lt_of_le hpos hge) hk

private lemma tendsto_wordFrequency_stageWord {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q)
    {u : List Bool} (hu : 1 ≤ u.length) :
    Tendsto (fun k : ℕ ↦ InfiniteWord.wordFrequency u (stageWord M k))
      atTop (nhds (cylProb M u)) := by
  let m := u.length
  have hm : 1 ≤ m := hu
  have hlow_lim : Tendsto (fun k : ℕ ↦
      (1 - ((m - 1 : ℕ) : ℝ) / (k : ℝ)) * cylProb M u - 1 / (k : ℝ))
      atTop (nhds (cylProb M u)) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((m - 1 : ℕ) : ℝ) / (k : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).mul_const (cylProb M u) |>.sub h2
  have hup_lim : Tendsto (fun k : ℕ ↦
      (1 + 1 / (k : ℝ)) * cylProb M u + ((m - 1 : ℕ) : ℝ) / (k : ℝ))
      atTop (nhds (cylProb M u)) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun k : ℕ ↦ ((m - 1 : ℕ) : ℝ) / (k : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h1).mul_const (cylProb M u) |>.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim ?_ ?_
  · refine eventually_atTop.2 ⟨m, fun k hk ↦ ?_⟩
    have hk1 : 1 ≤ k := hm.trans hk
    have hlen_pos : 0 < (stageWord M k).length := length_stageWord_pos M hk1
    have hlen_eq : (stageWord M k).length = (stageBlocks M k).length * k :=
      length_stageWord_eq M k
    have hN_bounds := length_stageBlocks_bounds M k
    let N : ℝ := ((stageBlocks M k).length : ℝ)
    have hN_pos : 0 < N := by
      dsimp only [N]
      exact Nat.cast_pos.2 (lt_of_lt_of_le (Nat.mul_pos hk1 (Nat.two_pow_pos k)) hN_bounds.1)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk1
    have hflat_ge := InfiniteWord.wordOccurrenceCount_flatten_ge u (stageBlocks M k)
    rw [sum_map_stageBlocks] at hflat_ge
    have hcast_ge : (∑ w : Fin k → Bool,
        (stageCount M k w : ℝ) * (InfiniteWord.wordOccurrenceCount u (blockToWord w) : ℝ)) ≤
        (InfiniteWord.wordOccurrenceCount u (stageWord M k) : ℝ) := by
      rw [stageWord]
      exact_mod_cast hflat_ge
    have hsum_low : (stageDenom k : ℝ) * ((k + 1 - m : ℕ) : ℝ) * cylProb M u -
        (2 ^ k : ℝ) * (k : ℝ) ≤
        ∑ w : Fin k → Bool,
          (stageCount M k w : ℝ) * (InfiniteWord.wordOccurrenceCount u (blockToWord w) : ℝ) := by
      have hterm : ∀ w : Fin k → Bool,
          (stageDenom k : ℝ) * cylProb M (blockToWord w) *
            (InfiniteWord.wordOccurrenceCount u (blockToWord w) : ℝ) - (k : ℝ) ≤
            (stageCount M k w : ℝ) *
              (InfiniteWord.wordOccurrenceCount u (blockToWord w) : ℝ) := by
        intro w
        have hfl := Nat.lt_floor_add_one ((stageDenom k : ℝ) * cylProb M (blockToWord w))
        have hocc_le : (InfiniteWord.wordOccurrenceCount u (blockToWord w) : ℝ) ≤ (k : ℝ) := by
          have := InfiniteWord.wordOccurrenceCount_le_length u (blockToWord w)
          rw [blockToWord_length] at this
          exact_mod_cast this
        have hocc_nn : 0 ≤ (InfiniteWord.wordOccurrenceCount u (blockToWord w) : ℝ) :=
          Nat.cast_nonneg _
        dsimp only [stageCount]
        nlinarith
      calc (stageDenom k : ℝ) * ((k + 1 - m : ℕ) : ℝ) * cylProb M u - (2 ^ k : ℝ) * (k : ℝ)
          = ∑ w : Fin k → Bool,
              ((stageDenom k : ℝ) * cylProb M (blockToWord w) *
                (InfiniteWord.wordOccurrenceCount u (blockToWord w) : ℝ) - (k : ℝ)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
              Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
            congr 1
            have hexp := sum_cylProb_mul_occ M hm hk (u := u) rfl
            simp_rw [mul_assoc]
            rw [← Finset.mul_sum, hexp, ← mul_assoc]
        _ ≤ ∑ w : Fin k → Bool,
              (stageCount M k w : ℝ) *
                (InfiniteWord.wordOccurrenceCount u (blockToWord w) : ℝ) :=
            Finset.sum_le_sum fun w _ ↦ hterm w
    rw [InfiniteWord.wordFrequency_def, hlen_eq]
    have hden_eq : (((stageBlocks M k).length * k : ℕ) : ℝ) = N * (k : ℝ) := by
      dsimp only [N]; push_cast; rfl
    rw [hden_eq]
    have hdiv_ge : ((stageDenom k : ℝ) * ((k + 1 - m : ℕ) : ℝ) * cylProb M u -
        (2 ^ k : ℝ) * (k : ℝ)) / (N * (k : ℝ)) ≤
        (InfiniteWord.wordOccurrenceCount u (stageWord M k) : ℝ) / (N * (k : ℝ)) :=
      div_le_div_of_nonneg_right (hsum_low.trans hcast_ge) (mul_nonneg hN_pos.le hk_pos.le)
    have hN_le_D : N ≤ (stageDenom k : ℝ) := by
      dsimp only [N, stageDenom]; exact_mod_cast hN_bounds.2
    have hN_ge_k2 : (k : ℝ) * (2 : ℝ) ^ k ≤ N := by
      dsimp only [N]; exact_mod_cast hN_bounds.1
    have h1_term : (1 - ((m - 1 : ℕ) : ℝ) / (k : ℝ)) * cylProb M u ≤
        (stageDenom k : ℝ) * ((k + 1 - m : ℕ) : ℝ) * cylProb M u / (N * (k : ℝ)) := by
      have hfrac1 : 1 - ((m - 1 : ℕ) : ℝ) / (k : ℝ) = ((k + 1 - m : ℕ) : ℝ) / (k : ℝ) := by
        have hsub1 : ((k + 1 - m : ℕ) : ℝ) = (k : ℝ) - ((m - 1 : ℕ) : ℝ) := by
          have hnat : k + 1 - m + (m - 1) = k := by omega
          have hcast : ((k + 1 - m + (m - 1) : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hnat
          push_cast at hcast
          linarith
        rw [hsub1, sub_div, div_self hk_pos.ne']
      have hfrac2 : ((k + 1 - m : ℕ) : ℝ) / (k : ℝ) ≤
          (stageDenom k : ℝ) * ((k + 1 - m : ℕ) : ℝ) / (N * (k : ℝ)) := by
        rw [div_le_div_iff₀ hk_pos (mul_pos hN_pos hk_pos)]
        have hnn : 0 ≤ ((k + 1 - m : ℕ) : ℝ) := Nat.cast_nonneg _
        have hstep1 : ((k + 1 - m : ℕ) : ℝ) * (N * (k : ℝ)) =
            (N * ((k + 1 - m : ℕ) : ℝ)) * (k : ℝ) := by ring
        have hstep2 : (N * ((k + 1 - m : ℕ) : ℝ)) * (k : ℝ) ≤
            ((stageDenom k : ℝ) * ((k + 1 - m : ℕ) : ℝ)) * (k : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN_le_D hnn) hk_pos.le
        exact hstep1.trans_le hstep2
      calc (1 - ((m - 1 : ℕ) : ℝ) / (k : ℝ)) * cylProb M u
          = (((k + 1 - m : ℕ) : ℝ) / (k : ℝ)) * cylProb M u := by rw [hfrac1]
        _ ≤ ((stageDenom k : ℝ) * ((k + 1 - m : ℕ) : ℝ) / (N * (k : ℝ))) * cylProb M u :=
            mul_le_mul_of_nonneg_right hfrac2 (cylProb_nonneg M u)
        _ = (stageDenom k : ℝ) * ((k + 1 - m : ℕ) : ℝ) * cylProb M u / (N * (k : ℝ)) := by ring
    have h2_term : (2 ^ k : ℝ) * (k : ℝ) / (N * (k : ℝ)) ≤ 1 / (k : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hN_pos hk_pos) hk_pos]
      nlinarith
    rw [sub_div] at hdiv_ge
    linarith
  · refine eventually_atTop.2 ⟨m, fun k hk ↦ ?_⟩
    have hk1 : 1 ≤ k := hm.trans hk
    have hlen_eq : (stageWord M k).length = (stageBlocks M k).length * k :=
      length_stageWord_eq M k
    have hN_bounds := length_stageBlocks_bounds M k
    let N : ℝ := ((stageBlocks M k).length : ℝ)
    have hN_pos : 0 < N := by
      dsimp only [N]
      exact Nat.cast_pos.2 (lt_of_lt_of_le (Nat.mul_pos hk1 (Nat.two_pow_pos k)) hN_bounds.1)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk1
    have hflat_le := InfiniteWord.wordOccurrenceCount_flatten_le u (stageBlocks M k)
    rw [sum_map_stageBlocks] at hflat_le
    have hcast_le : (InfiniteWord.wordOccurrenceCount u (stageWord M k) : ℝ) ≤
        (∑ w : Fin k → Bool,
          (stageCount M k w : ℝ) * (InfiniteWord.wordOccurrenceCount u (blockToWord w) : ℝ)) +
          N * ((m - 1 : ℕ) : ℝ) := by
      have hsub_le : ((stageBlocks M k).length - 1) * (m - 1) ≤
          (stageBlocks M k).length * (m - 1) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      have htot := hflat_le.trans (Nat.add_le_add_left hsub_le _)
      rw [stageWord]
      dsimp only [N]
      exact_mod_cast htot
    have hsum_up : (∑ w : Fin k → Bool,
        (stageCount M k w : ℝ) * (InfiniteWord.wordOccurrenceCount u (blockToWord w) : ℝ)) ≤
        (stageDenom k : ℝ) * ((k + 1 - m : ℕ) : ℝ) * cylProb M u := by
      have hexp := sum_cylProb_mul_occ M hm hk (u := u) rfl
      calc ∑ w : Fin k → Bool,
            (stageCount M k w : ℝ) * (InfiniteWord.wordOccurrenceCount u (blockToWord w) : ℝ)
          ≤ ∑ w : Fin k → Bool,
              ((stageDenom k : ℝ) * cylProb M (blockToWord w)) *
                (InfiniteWord.wordOccurrenceCount u (blockToWord w) : ℝ) := by
            refine Finset.sum_le_sum fun w _ ↦ ?_
            exact mul_le_mul_of_nonneg_right
              (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (cylProb_nonneg M _)))
              (Nat.cast_nonneg _)
        _ = (stageDenom k : ℝ) * ∑ w : Fin k → Bool,
              cylProb M (blockToWord w) *
                (InfiniteWord.wordOccurrenceCount u (blockToWord w) : ℝ) := by
            simp_rw [mul_assoc, ← Finset.mul_sum]
        _ = (stageDenom k : ℝ) * ((k + 1 - m : ℕ) : ℝ) * cylProb M u := by
            rw [hexp, mul_assoc]
    rw [InfiniteWord.wordFrequency_def, hlen_eq]
    have hden_eq : (((stageBlocks M k).length * k : ℕ) : ℝ) = N * (k : ℝ) := by
      dsimp only [N]; push_cast; rfl
    rw [hden_eq]
    have hdiv_le : (InfiniteWord.wordOccurrenceCount u (stageWord M k) : ℝ) / (N * (k : ℝ)) ≤
        ((stageDenom k : ℝ) * ((k + 1 - m : ℕ) : ℝ) * cylProb M u +
          N * ((m - 1 : ℕ) : ℝ)) / (N * (k : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith) (mul_nonneg hN_pos.le hk_pos.le)
    have hN_ge_k2 : (k : ℝ) * (2 : ℝ) ^ k ≤ N := by
      dsimp only [N]; exact_mod_cast hN_bounds.1
    have h1_term : (stageDenom k : ℝ) * ((k + 1 - m : ℕ) : ℝ) * cylProb M u / (N * (k : ℝ)) ≤
        (1 + 1 / (k : ℝ)) * cylProb M u := by
      have hkm_le : ((k + 1 - m : ℕ) : ℝ) ≤ (k : ℝ) :=
        Nat.cast_le.2 (show k + 1 - m ≤ k by omega)
      have hfrac : (stageDenom k : ℝ) * ((k + 1 - m : ℕ) : ℝ) / (N * (k : ℝ)) ≤
          1 + 1 / (k : ℝ) := by
        have h1_eq : 1 + 1 / (k : ℝ) = ((k : ℝ) + 1) / (k : ℝ) := by
          rw [add_div, div_self hk_pos.ne']
        rw [h1_eq, div_le_div_iff₀ (mul_pos hN_pos hk_pos) hk_pos]
        have hdenom_eq : (stageDenom k : ℝ) = ((k : ℝ) + 1) * (2 : ℝ) ^ k := by
          dsimp only [stageDenom]; push_cast; ring
        rw [hdenom_eq]
        have hsub_le : ((k : ℝ) + 1) * (2 : ℝ) ^ k * ((k + 1 - m : ℕ) : ℝ) ≤
            ((k : ℝ) + 1) * (2 : ℝ) ^ k * (k : ℝ) := by
          gcongr
        have hmul_le : ((k : ℝ) + 1) * ((k : ℝ) * (2 : ℝ) ^ k) ≤ ((k : ℝ) + 1) * N :=
          mul_le_mul_of_nonneg_left hN_ge_k2 (by positivity)
        nlinarith
      calc (stageDenom k : ℝ) * ((k + 1 - m : ℕ) : ℝ) * cylProb M u / (N * (k : ℝ))
          = ((stageDenom k : ℝ) * ((k + 1 - m : ℕ) : ℝ) / (N * (k : ℝ))) * cylProb M u := by ring
        _ ≤ (1 + 1 / (k : ℝ)) * cylProb M u :=
            mul_le_mul_of_nonneg_right hfrac (cylProb_nonneg M u)
    have h2_term : N * ((m - 1 : ℕ) : ℝ) / (N * (k : ℝ)) = ((m - 1 : ℕ) : ℝ) / (k : ℝ) :=
      mul_div_mul_left _ _ hN_pos.ne'
    rw [add_div] at hdiv_le
    linarith

private def prefixLen {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    prefixLen M k +
      ((k + 2) * (prefixLen M k + (stageWord M (k + 2)).length + 1)) *
        (stageWord M (k + 1)).length

private def repCount {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q) (k : ℕ) : ℕ :=
  (k + 2) * (prefixLen M k + (stageWord M (k + 2)).length + 1)

private def stageRepWord {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q) (k : ℕ) : List Bool :=
  (List.replicate (repCount M k) (stageWord M (k + 1))).flatten

private def prefixWord {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q) : ℕ → List Bool
  | 0 => []
  | k + 1 => prefixWord M k ++ stageRepWord M k

private lemma length_stageRepWord {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q) (k : ℕ) :
    (stageRepWord M k).length = repCount M k * (stageWord M (k + 1)).length := by
  dsimp only [stageRepWord]
  rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]

private lemma length_prefixWord {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q) (k : ℕ) :
    (prefixWord M k).length = prefixLen M k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [prefixWord, List.length_append, ih, length_stageRepWord, prefixLen, repCount]

private lemma prefixLen_lt_succ {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q) (k : ℕ) :
    prefixLen M k < prefixLen M (k + 1) := by
  simp only [prefixLen]
  have h1 : 0 < (k + 2) * (prefixLen M k + (stageWord M (k + 2)).length + 1) := by positivity
  have h2 : 0 < (stageWord M (k + 1)).length := length_stageWord_pos M (by omega)
  have hprod : 0 < ((k + 2) * (prefixLen M k + (stageWord M (k + 2)).length + 1)) *
      (stageWord M (k + 1)).length := Nat.mul_pos h1 h2
  omega

private lemma prefixLen_mono {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q) :
    Monotone (prefixLen M) :=
  monotone_nat_of_le_succ fun k ↦ (prefixLen_lt_succ M k).le

private lemma id_le_prefixLen {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q) (k : ℕ) :
    k ≤ prefixLen M k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have hlt := prefixLen_lt_succ M k
    omega

private lemma prefixWord_append_of_le {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q)
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    ∃ suf : List Bool, prefixWord M k₂ = prefixWord M k₁ ++ suf := by
  induction k₂, h using Nat.le_induction with
  | base =>
    exact ⟨[], by simp⟩
  | succ k hle ih =>
    obtain ⟨suf, hsuf⟩ := ih
    exact ⟨suf ++ stageRepWord M k, by simp [prefixWord, hsuf, List.append_assoc]⟩

private lemma prefixWord_getElem_eq {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q)
    {k₁ k₂ i : ℕ} (hi₁ : i < (prefixWord M k₁).length) (hi₂ : i < (prefixWord M k₂).length) :
    (prefixWord M k₁)[i]'hi₁ = (prefixWord M k₂)[i]'hi₂ := by
  rcases le_total k₁ k₂ with hle | hle
  · obtain ⟨suf, hsuf⟩ := prefixWord_append_of_le M hle
    have hi_suf : i < (prefixWord M k₁ ++ suf).length := by simpa [hsuf] using hi₂
    have heq := List.getElem_append_left hi₁ (bs := suf) (h' := hi_suf)
    simpa [hsuf] using heq.symm
  · obtain ⟨suf, hsuf⟩ := prefixWord_append_of_le M hle
    have hi_suf : i < (prefixWord M k₂ ++ suf).length := by simpa [hsuf] using hi₁
    have heq := List.getElem_append_left hi₂ (bs := suf) (h' := hi_suf)
    simpa [hsuf] using heq

private def genericSeq {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q) (n : ℕ) : Bool :=
  (prefixWord M (n + 1)).getD n false

private lemma infPrefix_genericSeq_prefixLen {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q)
    (k : ℕ) :
    List.infPrefix (genericSeq M) (prefixLen M k) = prefixWord M k := by
  refine List.ext_getElem (by rw [List.length_infPrefix, length_prefixWord]) fun i hi1 hi2 ↦ ?_
  rw [List.getElem_infPrefix]
  dsimp only [genericSeq]
  have hi_n : i < (prefixWord M (i + 1)).length := by
    rw [length_prefixWord]
    have := id_le_prefixLen M (i + 1)
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_n, Option.getD_some]
  exact prefixWord_getElem_eq M hi_n hi2

private lemma infPrefix_genericSeq_eq_take {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q)
    {n k : ℕ} (hnk : n ≤ prefixLen M k) :
    List.infPrefix (genericSeq M) n = (prefixWord M k).take n := by
  have htake : (List.infPrefix (genericSeq M) (prefixLen M k)).take n =
      List.infPrefix (genericSeq M) n := by
    refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
    simp [List.getElem_infPrefix]
  rw [← htake, infPrefix_genericSeq_prefixLen]

private lemma take_flatten_replicate {B : List Bool} (hB : 0 < B.length) (R r : ℕ)
    (hr : r < R * B.length) :
    (List.replicate R B).flatten.take r =
      (List.replicate (r / B.length) B).flatten ++ B.take (r % B.length) := by
  induction R generalizing r with
  | zero =>
    simp at hr
  | succ R ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    by_cases hlt : r < B.length
    · rw [List.take_append_of_le_length hlt.le, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
      simp
    · push Not at hlt
      rw [List.take_append, List.take_of_length_le hlt]
      have hr' : r - B.length < R * B.length := by
        rw [Nat.succ_mul] at hr
        omega
      rw [ih (r - B.length) hr', ← List.append_assoc]
      have hdiv : r / B.length = (r - B.length) / B.length + 1 := by
        have h1 := Nat.div_eq_sub_div hB hlt
        omega
      have hmod : r % B.length = (r - B.length) % B.length :=
        Nat.mod_eq_sub_mod hlt
      rw [hdiv, hmod, List.replicate_succ, List.flatten_cons]

private lemma exists_stage_index {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q)
    {n : ℕ} (hn : prefixLen M 2 ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ prefixLen M (m + 1) ≤ n ∧ n < prefixLen M (m + 2) := by
  classical
  have hex : ∃ k : ℕ, n < prefixLen M k := ⟨n + 1, by have := id_le_prefixLen M (n + 1); omega⟩
  let k := Nat.find hex
  have hk_lt : n < prefixLen M k := Nat.find_spec hex
  have hk_ge3 : 3 ≤ k := by
    by_contra hlt
    have hk_le2 : k ≤ 2 := by omega
    have hle := prefixLen_mono M hk_le2
    omega
  refine ⟨k - 2, by omega, ?_, ?_⟩
  · have hpred : ¬ n < prefixLen M (k - 1) := Nat.find_min hex (by omega)
    rw [show k - 2 + 1 = k - 1 by omega]
    omega
  · rwa [show k - 2 + 2 = k by omega]

private lemma infPrefix_genericSeq_decomp {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q)
    {n m : ℕ} (hlo : prefixLen M (m + 1) ≤ n) (hhi : n < prefixLen M (m + 2)) :
    let B₂ := stageWord M (m + 2)
    let r := n - prefixLen M (m + 1)
    List.infPrefix (genericSeq M) n =
      prefixWord M m ++ stageRepWord M m ++
        ((List.replicate (r / B₂.length) B₂).flatten ++ B₂.take (r % B₂.length)) := by
  dsimp only
  have hB2_pos : 0 < (stageWord M (m + 2)).length := length_stageWord_pos M (by omega)
  have hr_lt : n - prefixLen M (m + 1) < repCount M (m + 1) * (stageWord M (m + 2)).length := by
    have hstep : prefixLen M (m + 2) =
        prefixLen M (m + 1) + repCount M (m + 1) * (stageWord M (m + 2)).length := rfl
    omega
  rw [infPrefix_genericSeq_eq_take M hhi.le]
  have hpw : prefixWord M (m + 2) =
      (prefixWord M m ++ stageRepWord M m) ++ stageRepWord M (m + 1) := rfl
  have hlen_pre : (prefixWord M m ++ stageRepWord M m).length = prefixLen M (m + 1) := by
    rw [List.length_append, length_prefixWord, length_stageRepWord]
    rfl
  rw [hpw, List.take_append, List.take_of_length_le (by omega), hlen_pre]
  congr 1
  exact take_flatten_replicate hB2_pos (repCount M (m + 1)) (n - prefixLen M (m + 1)) hr_lt

private lemma wordFrequency_infPrefix_genericSeq_ge {Q : Type*} [Fintype Q]
    (M : LabeledMarkovChain Q) (u : List Bool) {n m : ℕ}
    (hn1 : 1 ≤ n) (hm1 : 1 ≤ m) (hlo : prefixLen M (m + 1) ≤ n) (hhi : n < prefixLen M (m + 2)) :
    (1 - 2 / ((m : ℝ) + 2)) *
        min (InfiniteWord.wordFrequency u (stageWord M (m + 1)))
          (InfiniteWord.wordFrequency u (stageWord M (m + 2))) ≤
      InfiniteWord.wordFrequency u (List.infPrefix (genericSeq M) n) := by
  have hB1_pos : 0 < (stageWord M (m + 1)).length := length_stageWord_pos M (by omega)
  have hB2_pos : 0 < (stageWord M (m + 2)).length := length_stageWord_pos M (by omega)
  have hdecomp := infPrefix_genericSeq_decomp M hlo hhi
  dsimp only at hdecomp
  have hocc_ge : repCount M m * InfiniteWord.wordOccurrenceCount u (stageWord M (m + 1)) +
      ((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length) *
        InfiniteWord.wordOccurrenceCount u (stageWord M (m + 2)) ≤
      InfiniteWord.wordOccurrenceCount u (List.infPrefix (genericSeq M) n) := by
    rw [hdecomp]
    have h1 := InfiniteWord.wordOccurrenceCount_append_ge u
      (prefixWord M m ++ stageRepWord M m)
      ((List.replicate ((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length)
        (stageWord M (m + 2))).flatten ++
        (stageWord M (m + 2)).take ((n - prefixLen M (m + 1)) % (stageWord M (m + 2)).length))
    have h2 := InfiniteWord.wordOccurrenceCount_append_ge u (prefixWord M m) (stageRepWord M m)
    have h3 := InfiniteWord.wordOccurrenceCount_append_ge u
      (List.replicate ((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length)
        (stageWord M (m + 2))).flatten
      ((stageWord M (m + 2)).take ((n - prefixLen M (m + 1)) % (stageWord M (m + 2)).length))
    have h4 := InfiniteWord.wordOccurrenceCount_flatten_ge u
      (List.replicate (repCount M m) (stageWord M (m + 1)))
    have h5 := InfiniteWord.wordOccurrenceCount_flatten_ge u
      (List.replicate ((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length)
        (stageWord M (m + 2)))
    rw [List.map_replicate, List.sum_replicate, smul_eq_mul] at h4 h5
    change _ ≤ InfiniteWord.wordOccurrenceCount u
      (prefixWord M m ++ stageRepWord M m ++
        ((List.replicate ((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length)
          (stageWord M (m + 2))).flatten ++
          (stageWord M (m + 2)).take ((n - prefixLen M (m + 1)) % (stageWord M (m + 2)).length)))
    have h4' : repCount M m * InfiniteWord.wordOccurrenceCount u (stageWord M (m + 1)) ≤
        InfiniteWord.wordOccurrenceCount u (stageRepWord M m) := h4
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
  have hB1_ne : ((stageWord M (m + 1)).length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB1_pos.ne'
  have hB2_ne : ((stageWord M (m + 2)).length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB2_pos.ne'
  have hreal_ge : ((repCount M m * (stageWord M (m + 1)).length : ℕ) : ℝ) *
        InfiniteWord.wordFrequency u (stageWord M (m + 1)) +
      (((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length *
        (stageWord M (m + 2)).length : ℕ) : ℝ) *
        InfiniteWord.wordFrequency u (stageWord M (m + 2)) ≤
      (InfiniteWord.wordOccurrenceCount u (List.infPrefix (genericSeq M) n) : ℝ) := by
    have hcast : ((repCount M m * InfiniteWord.wordOccurrenceCount u (stageWord M (m + 1)) +
        ((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length) *
          InfiniteWord.wordOccurrenceCount u (stageWord M (m + 2)) : ℕ) : ℝ) ≤
        (InfiniteWord.wordOccurrenceCount u (List.infPrefix (genericSeq M) n) : ℝ) := by
      exact_mod_cast hocc_ge
    have hL1_eq : ((repCount M m * (stageWord M (m + 1)).length : ℕ) : ℝ) *
          InfiniteWord.wordFrequency u (stageWord M (m + 1)) =
        (repCount M m : ℝ) * (InfiniteWord.wordOccurrenceCount u (stageWord M (m + 1)) : ℝ) := by
      rw [InfiniteWord.wordFrequency_def]
      push_cast
      rw [mul_assoc, mul_div_cancel₀ _ hB1_ne]
    have hL2_eq : (((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length *
          (stageWord M (m + 2)).length : ℕ) : ℝ) *
          InfiniteWord.wordFrequency u (stageWord M (m + 2)) =
        (((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length : ℕ) : ℝ) *
          (InfiniteWord.wordOccurrenceCount u (stageWord M (m + 2)) : ℝ) := by
      rw [InfiniteWord.wordFrequency_def]
      push_cast
      rw [mul_assoc, mul_div_cancel₀ _ hB2_ne]
    push_cast at hcast
    linarith
  have hn_eq : n = prefixLen M m + repCount M m * (stageWord M (m + 1)).length +
      ((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length) * (stageWord M (m + 2)).length +
      (n - prefixLen M (m + 1)) % (stageWord M (m + 2)).length := by
    have h1 : n = prefixLen M (m + 1) + (n - prefixLen M (m + 1)) := by omega
    have h2 : prefixLen M (m + 1) =
        prefixLen M m + repCount M m * (stageWord M (m + 1)).length := rfl
    have h3 : n - prefixLen M (m + 1) =
        ((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length) * (stageWord M (m + 2)).length +
          (n - prefixLen M (m + 1)) % (stageWord M (m + 2)).length := by
      rw [mul_comm]
      exact (Nat.div_add_mod _ _).symm
    omega
  have hn_ge_rep : (m + 2) * (prefixLen M m + (stageWord M (m + 2)).length + 1) ≤ n := by
    have h1 : repCount M m ≤ repCount M m * (stageWord M (m + 1)).length :=
      Nat.le_mul_of_pos_right _ hB1_pos
    have h2 : repCount M m * (stageWord M (m + 1)).length ≤ prefixLen M (m + 1) := by
      have : prefixLen M (m + 1) =
          prefixLen M m + repCount M m * (stageWord M (m + 1)).length := rfl
      omega
    exact h1.trans (h2.trans hlo)
  have hrem_lt : (n - prefixLen M (m + 1)) % (stageWord M (m + 2)).length <
      (stageWord M (m + 2)).length := Nat.mod_lt _ hB2_pos
  have hpre_rem : (prefixLen M m : ℝ) +
      (((n - prefixLen M (m + 1)) % (stageWord M (m + 2)).length : ℕ) : ℝ) ≤
      2 * ((n : ℝ) / ((m : ℝ) + 2)) := by
    have hnat : (m + 2) *
        (prefixLen M m + (n - prefixLen M (m + 1)) % (stageWord M (m + 2)).length) ≤ 2 * n := by
      nlinarith
    have hcast : ((m : ℝ) + 2) * ((prefixLen M m : ℝ) +
        (((n - prefixLen M (m + 1)) % (stageWord M (m + 2)).length : ℕ) : ℝ)) ≤ 2 * (n : ℝ) := by
      exact_mod_cast hnat
    have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    rw [mul_div_assoc', le_div_iff₀ hm2_pos]
    linarith
  have hn_cast : (n : ℝ) = (prefixLen M m : ℝ) +
      ((repCount M m * (stageWord M (m + 1)).length : ℕ) : ℝ) +
      (((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length *
        (stageWord M (m + 2)).length : ℕ) : ℝ) +
      (((n - prefixLen M (m + 1)) % (stageWord M (m + 2)).length : ℕ) : ℝ) := by
    exact_mod_cast hn_eq
  have hm2_ne : (m : ℝ) + 2 ≠ 0 := by positivity
  have hid : (n : ℝ) * (1 - 2 / ((m : ℝ) + 2)) = (n : ℝ) - 2 * ((n : ℝ) / ((m : ℝ) + 2)) := by
    ring
  have hL_sum : (n : ℝ) * (1 - 2 / ((m : ℝ) + 2)) ≤
      ((repCount M m * (stageWord M (m + 1)).length : ℕ) : ℝ) +
      (((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length *
        (stageWord M (m + 2)).length : ℕ) : ℝ) := by linarith
  have hlow_nn : 0 ≤ min (InfiniteWord.wordFrequency u (stageWord M (m + 1)))
      (InfiniteWord.wordFrequency u (stageWord M (m + 2))) :=
    le_min (InfiniteWord.wordFrequency_nonneg _ _) (InfiniteWord.wordFrequency_nonneg _ _)
  have hmin_ge : (((repCount M m * (stageWord M (m + 1)).length : ℕ) : ℝ) +
        (((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length *
          (stageWord M (m + 2)).length : ℕ) : ℝ)) *
        min (InfiniteWord.wordFrequency u (stageWord M (m + 1)))
          (InfiniteWord.wordFrequency u (stageWord M (m + 2))) ≤
      ((repCount M m * (stageWord M (m + 1)).length : ℕ) : ℝ) *
        InfiniteWord.wordFrequency u (stageWord M (m + 1)) +
      (((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length *
        (stageWord M (m + 2)).length : ℕ) : ℝ) *
        InfiniteWord.wordFrequency u (stageWord M (m + 2)) := by
    have h1 := min_le_left (InfiniteWord.wordFrequency u (stageWord M (m + 1)))
      (InfiniteWord.wordFrequency u (stageWord M (m + 2)))
    have h2 := min_le_right (InfiniteWord.wordFrequency u (stageWord M (m + 1)))
      (InfiniteWord.wordFrequency u (stageWord M (m + 2)))
    have hnn1 : (0 : ℝ) ≤ ((repCount M m * (stageWord M (m + 1)).length : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    have hnn2 : (0 : ℝ) ≤ (((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length *
        (stageWord M (m + 2)).length : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  conv_rhs => rw [InfiniteWord.wordFrequency_def, List.length_infPrefix]
  rw [le_div_iff₀ hn_pos]
  have hmul_le : (n : ℝ) * (1 - 2 / ((m : ℝ) + 2)) *
        min (InfiniteWord.wordFrequency u (stageWord M (m + 1)))
          (InfiniteWord.wordFrequency u (stageWord M (m + 2))) ≤
      (((repCount M m * (stageWord M (m + 1)).length : ℕ) : ℝ) +
        (((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length *
          (stageWord M (m + 2)).length : ℕ) : ℝ)) *
        min (InfiniteWord.wordFrequency u (stageWord M (m + 1)))
          (InfiniteWord.wordFrequency u (stageWord M (m + 2))) :=
    mul_le_mul_of_nonneg_right hL_sum hlow_nn
  linarith

private lemma wordFrequency_infPrefix_genericSeq_le {Q : Type*} [Fintype Q]
    (M : LabeledMarkovChain Q) (u : List Bool) {n m : ℕ}
    (hn1 : 1 ≤ n) (hm1 : 1 ≤ m) (hlo : prefixLen M (m + 1) ≤ n) (hhi : n < prefixLen M (m + 2)) :
    InfiniteWord.wordFrequency u (List.infPrefix (genericSeq M) n) ≤
      max (InfiniteWord.wordFrequency u (stageWord M (m + 1)))
        (InfiniteWord.wordFrequency u (stageWord M (m + 2))) +
        2 / ((m : ℝ) + 2) + ((u.length - 1 : ℕ) : ℝ) / ((m : ℝ) + 1) +
        ((u.length - 1 : ℕ) : ℝ) / ((m : ℝ) + 2) + 3 * ((u.length - 1 : ℕ) : ℝ) / (n : ℝ) := by
  have hB1_pos : 0 < (stageWord M (m + 1)).length := length_stageWord_pos M (by omega)
  have hB2_pos : 0 < (stageWord M (m + 2)).length := length_stageWord_pos M (by omega)
  have hdecomp := infPrefix_genericSeq_decomp M hlo hhi
  dsimp only at hdecomp
  have hocc_le : InfiniteWord.wordOccurrenceCount u (List.infPrefix (genericSeq M) n) ≤
      prefixLen M m + repCount M m * InfiniteWord.wordOccurrenceCount u (stageWord M (m + 1)) +
        repCount M m * (u.length - 1) +
        ((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length) *
          InfiniteWord.wordOccurrenceCount u (stageWord M (m + 2)) +
        ((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length) * (u.length - 1) +
        (n - prefixLen M (m + 1)) % (stageWord M (m + 2)).length + 3 * (u.length - 1) := by
    rw [hdecomp]
    have h1 := InfiniteWord.wordOccurrenceCount_append_le u
      (prefixWord M m ++ stageRepWord M m)
      ((List.replicate ((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length)
        (stageWord M (m + 2))).flatten ++
        (stageWord M (m + 2)).take ((n - prefixLen M (m + 1)) % (stageWord M (m + 2)).length))
    have h2 := InfiniteWord.wordOccurrenceCount_append_le u (prefixWord M m) (stageRepWord M m)
    have h3 := InfiniteWord.wordOccurrenceCount_append_le u
      (List.replicate ((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length)
        (stageWord M (m + 2))).flatten
      ((stageWord M (m + 2)).take ((n - prefixLen M (m + 1)) % (stageWord M (m + 2)).length))
    have h4 := InfiniteWord.wordOccurrenceCount_flatten_le u
      (List.replicate (repCount M m) (stageWord M (m + 1)))
    have h5 := InfiniteWord.wordOccurrenceCount_flatten_le u
      (List.replicate ((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length)
        (stageWord M (m + 2)))
    have h6 : InfiniteWord.wordOccurrenceCount u (prefixWord M m) ≤ prefixLen M m := by
      simpa [length_prefixWord] using InfiniteWord.wordOccurrenceCount_le_length u (prefixWord M m)
    have h7 : InfiniteWord.wordOccurrenceCount u
        ((stageWord M (m + 2)).take ((n - prefixLen M (m + 1)) % (stageWord M (m + 2)).length)) ≤
        (n - prefixLen M (m + 1)) % (stageWord M (m + 2)).length :=
      (InfiniteWord.wordOccurrenceCount_le_length u _).trans (List.length_take_le _ _)
    rw [List.map_replicate, List.sum_replicate, smul_eq_mul, List.length_replicate] at h4 h5
    have h4' : InfiniteWord.wordOccurrenceCount u (stageRepWord M m) ≤
        repCount M m * InfiniteWord.wordOccurrenceCount u (stageWord M (m + 1)) +
          repCount M m * (u.length - 1) := by
      have hsub : (repCount M m - 1) * (u.length - 1) ≤ repCount M m * (u.length - 1) :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      have h4_eq : InfiniteWord.wordOccurrenceCount u (stageRepWord M m) ≤
          repCount M m * InfiniteWord.wordOccurrenceCount u (stageWord M (m + 1)) +
            (repCount M m - 1) * (u.length - 1) := h4
      omega
    have h5' : InfiniteWord.wordOccurrenceCount u
        (List.replicate ((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length)
          (stageWord M (m + 2))).flatten ≤
        ((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length) *
          InfiniteWord.wordOccurrenceCount u (stageWord M (m + 2)) +
          ((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length) * (u.length - 1) := by
      have hsub : ((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length - 1) * (u.length - 1) ≤
          ((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length) * (u.length - 1) :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      omega
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
  have hB1_ne : ((stageWord M (m + 1)).length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB1_pos.ne'
  have hB2_ne : ((stageWord M (m + 2)).length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB2_pos.ne'
  have hn_eq : n = prefixLen M m + repCount M m * (stageWord M (m + 1)).length +
      ((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length) * (stageWord M (m + 2)).length +
      (n - prefixLen M (m + 1)) % (stageWord M (m + 2)).length := by
    have h1 : n = prefixLen M (m + 1) + (n - prefixLen M (m + 1)) := by omega
    have h2 : prefixLen M (m + 1) =
        prefixLen M m + repCount M m * (stageWord M (m + 1)).length := rfl
    have h3 : n - prefixLen M (m + 1) =
        ((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length) * (stageWord M (m + 2)).length +
          (n - prefixLen M (m + 1)) % (stageWord M (m + 2)).length := by
      rw [mul_comm]
      exact (Nat.div_add_mod _ _).symm
    omega
  have hL_le_n : ((repCount M m * (stageWord M (m + 1)).length : ℕ) : ℝ) +
      (((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length *
        (stageWord M (m + 2)).length : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show repCount M m * (stageWord M (m + 1)).length +
      ((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length) *
        (stageWord M (m + 2)).length ≤ n by omega)
  have hB1_ge : (m : ℝ) + 1 ≤ ((stageWord M (m + 1)).length : ℝ) := by
    have h1 : (m + 1) * 2 ^ (m + 1) * (m + 1) ≤ (stageWord M (m + 1)).length := by
      rw [length_stageWord_eq]
      exact Nat.mul_le_mul_right _ (length_stageBlocks_bounds M (m + 1)).1
    have h2 : m + 1 ≤ (m + 1) * 2 ^ (m + 1) * (m + 1) := by
      have : 1 ≤ 2 ^ (m + 1) * (m + 1) := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
      nlinarith
    exact_mod_cast h2.trans h1
  have hB2_ge : (m : ℝ) + 2 ≤ ((stageWord M (m + 2)).length : ℝ) := by
    have h1 : (m + 2) * 2 ^ (m + 2) * (m + 2) ≤ (stageWord M (m + 2)).length := by
      rw [length_stageWord_eq]
      exact Nat.mul_le_mul_right _ (length_stageBlocks_bounds M (m + 2)).1
    have h2 : m + 2 ≤ (m + 2) * 2 ^ (m + 2) * (m + 2) := by
      have : 1 ≤ 2 ^ (m + 2) * (m + 2) := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
      nlinarith
    exact_mod_cast h2.trans h1
  have hn_ge_rep : (m + 2) * (prefixLen M m + (stageWord M (m + 2)).length + 1) ≤ n := by
    have h1 : repCount M m ≤ repCount M m * (stageWord M (m + 1)).length :=
      Nat.le_mul_of_pos_right _ hB1_pos
    have h2 : repCount M m * (stageWord M (m + 1)).length ≤ prefixLen M (m + 1) := by
      have : prefixLen M (m + 1) =
          prefixLen M m + repCount M m * (stageWord M (m + 1)).length := rfl
      omega
    exact h1.trans (h2.trans hlo)
  have hrem_lt : (n - prefixLen M (m + 1)) % (stageWord M (m + 2)).length <
      (stageWord M (m + 2)).length := Nat.mod_lt _ hB2_pos
  have hpre_rem : (prefixLen M m : ℝ) +
      (((n - prefixLen M (m + 1)) % (stageWord M (m + 2)).length : ℕ) : ℝ) ≤
      (n : ℝ) * (2 / ((m : ℝ) + 2)) := by
    have hnat : (m + 2) *
        (prefixLen M m + (n - prefixLen M (m + 1)) % (stageWord M (m + 2)).length) ≤ 2 * n := by
      nlinarith
    have hcast : ((m : ℝ) + 2) * ((prefixLen M m : ℝ) +
        (((n - prefixLen M (m + 1)) % (stageWord M (m + 2)).length : ℕ) : ℝ)) ≤ 2 * (n : ℝ) := by
      exact_mod_cast hnat
    have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    rw [mul_div_assoc', le_div_iff₀ hm2_pos]
    linarith
  have h1_bound : ((repCount M m * (stageWord M (m + 1)).length : ℕ) : ℝ) *
        ((u.length - 1 : ℕ) : ℝ) / ((stageWord M (m + 1)).length : ℝ) ≤
      (n : ℝ) * (((u.length - 1 : ℕ) : ℝ) / ((m : ℝ) + 1)) := by
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hB1_pos_r : (0 : ℝ) < ((stageWord M (m + 1)).length : ℝ) := Nat.cast_pos.2 hB1_pos
    have h_nn : 0 ≤ ((u.length - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hL1_le_n : ((repCount M m * (stageWord M (m + 1)).length : ℕ) : ℝ) ≤ (n : ℝ) := by
      have : (0 : ℝ) ≤ (((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length *
          (stageWord M (m + 2)).length : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    calc ((repCount M m * (stageWord M (m + 1)).length : ℕ) : ℝ) *
          ((u.length - 1 : ℕ) : ℝ) / ((stageWord M (m + 1)).length : ℝ)
        ≤ (n : ℝ) * ((u.length - 1 : ℕ) : ℝ) / ((m : ℝ) + 1) := by
          rw [div_le_div_iff₀ hB1_pos_r hm1_pos]
          have h1 : ((repCount M m * (stageWord M (m + 1)).length : ℕ) : ℝ) *
              ((u.length - 1 : ℕ) : ℝ) * ((m : ℝ) + 1) ≤
              (n : ℝ) * ((u.length - 1 : ℕ) : ℝ) * ((m : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL1_le_n h_nn) hm1_pos.le
          have h2 : (n : ℝ) * ((u.length - 1 : ℕ) : ℝ) * ((m : ℝ) + 1) ≤
              (n : ℝ) * ((u.length - 1 : ℕ) : ℝ) * ((stageWord M (m + 1)).length : ℝ) :=
            mul_le_mul_of_nonneg_left hB1_ge (mul_nonneg hn_pos.le h_nn)
          exact h1.trans h2
      _ = (n : ℝ) * (((u.length - 1 : ℕ) : ℝ) / ((m : ℝ) + 1)) := by ring
  have h2_bound : (((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length *
        (stageWord M (m + 2)).length : ℕ) : ℝ) *
        ((u.length - 1 : ℕ) : ℝ) / ((stageWord M (m + 2)).length : ℝ) ≤
      (n : ℝ) * (((u.length - 1 : ℕ) : ℝ) / ((m : ℝ) + 2)) := by
    have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hB2_pos_r : (0 : ℝ) < ((stageWord M (m + 2)).length : ℝ) := Nat.cast_pos.2 hB2_pos
    have h_nn : 0 ≤ ((u.length - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hL2_le_n : (((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length *
        (stageWord M (m + 2)).length : ℕ) : ℝ) ≤ (n : ℝ) := by
      have : (0 : ℝ) ≤ ((repCount M m * (stageWord M (m + 1)).length : ℕ) : ℝ) :=
        Nat.cast_nonneg _
      linarith
    calc (((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length *
          (stageWord M (m + 2)).length : ℕ) : ℝ) *
          ((u.length - 1 : ℕ) : ℝ) / ((stageWord M (m + 2)).length : ℝ)
        ≤ (n : ℝ) * ((u.length - 1 : ℕ) : ℝ) / ((m : ℝ) + 2) := by
          rw [div_le_div_iff₀ hB2_pos_r hm2_pos]
          have h1 : (((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length *
              (stageWord M (m + 2)).length : ℕ) : ℝ) *
              ((u.length - 1 : ℕ) : ℝ) * ((m : ℝ) + 2) ≤
              (n : ℝ) * ((u.length - 1 : ℕ) : ℝ) * ((m : ℝ) + 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL2_le_n h_nn) hm2_pos.le
          have h2 : (n : ℝ) * ((u.length - 1 : ℕ) : ℝ) * ((m : ℝ) + 2) ≤
              (n : ℝ) * ((u.length - 1 : ℕ) : ℝ) * ((stageWord M (m + 2)).length : ℝ) :=
            mul_le_mul_of_nonneg_left hB2_ge (mul_nonneg hn_pos.le h_nn)
          exact h1.trans h2
      _ = (n : ℝ) * (((u.length - 1 : ℕ) : ℝ) / ((m : ℝ) + 2)) := by ring
  have hmax_le : ((repCount M m * (stageWord M (m + 1)).length : ℕ) : ℝ) *
        InfiniteWord.wordFrequency u (stageWord M (m + 1)) +
      (((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length *
        (stageWord M (m + 2)).length : ℕ) : ℝ) *
        InfiniteWord.wordFrequency u (stageWord M (m + 2)) ≤
      (n : ℝ) * max (InfiniteWord.wordFrequency u (stageWord M (m + 1)))
        (InfiniteWord.wordFrequency u (stageWord M (m + 2))) := by
    have h1 := le_max_left (InfiniteWord.wordFrequency u (stageWord M (m + 1)))
      (InfiniteWord.wordFrequency u (stageWord M (m + 2)))
    have h2 := le_max_right (InfiniteWord.wordFrequency u (stageWord M (m + 1)))
      (InfiniteWord.wordFrequency u (stageWord M (m + 2)))
    have hup_nn : 0 ≤ max (InfiniteWord.wordFrequency u (stageWord M (m + 1)))
        (InfiniteWord.wordFrequency u (stageWord M (m + 2))) :=
      (InfiniteWord.wordFrequency_nonneg _ _).trans h1
    have hnn1 : (0 : ℝ) ≤ ((repCount M m * (stageWord M (m + 1)).length : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    have hnn2 : (0 : ℝ) ≤ (((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length *
        (stageWord M (m + 2)).length : ℕ) : ℝ) := Nat.cast_nonneg _
    have hstep1 : ((repCount M m * (stageWord M (m + 1)).length : ℕ) : ℝ) *
          InfiniteWord.wordFrequency u (stageWord M (m + 1)) +
        (((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length *
          (stageWord M (m + 2)).length : ℕ) : ℝ) *
          InfiniteWord.wordFrequency u (stageWord M (m + 2)) ≤
        (((repCount M m * (stageWord M (m + 1)).length : ℕ) : ℝ) +
          (((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length *
            (stageWord M (m + 2)).length : ℕ) : ℝ)) *
          max (InfiniteWord.wordFrequency u (stageWord M (m + 1)))
            (InfiniteWord.wordFrequency u (stageWord M (m + 2))) := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 hnn1) (mul_le_mul_of_nonneg_left h2 hnn2)
    exact hstep1.trans (mul_le_mul_of_nonneg_right hL_le_n hup_nn)
  have hcast_le : (InfiniteWord.wordOccurrenceCount u (List.infPrefix (genericSeq M) n) : ℝ) ≤
      (prefixLen M m : ℝ) +
        ((repCount M m * (stageWord M (m + 1)).length : ℕ) : ℝ) *
          InfiniteWord.wordFrequency u (stageWord M (m + 1)) +
        ((repCount M m * (stageWord M (m + 1)).length : ℕ) : ℝ) *
          ((u.length - 1 : ℕ) : ℝ) / ((stageWord M (m + 1)).length : ℝ) +
        (((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length *
          (stageWord M (m + 2)).length : ℕ) : ℝ) *
          InfiniteWord.wordFrequency u (stageWord M (m + 2)) +
        (((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length *
          (stageWord M (m + 2)).length : ℕ) : ℝ) *
          ((u.length - 1 : ℕ) : ℝ) / ((stageWord M (m + 2)).length : ℝ) +
        (((n - prefixLen M (m + 1)) % (stageWord M (m + 2)).length : ℕ) : ℝ) +
        3 * ((u.length - 1 : ℕ) : ℝ) := by
    have hc : (InfiniteWord.wordOccurrenceCount u (List.infPrefix (genericSeq M) n) : ℝ) ≤
        ((prefixLen M m + repCount M m * InfiniteWord.wordOccurrenceCount u (stageWord M (m + 1)) +
          repCount M m * (u.length - 1) +
          ((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length) *
            InfiniteWord.wordOccurrenceCount u (stageWord M (m + 2)) +
          ((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length) * (u.length - 1) +
          (n - prefixLen M (m + 1)) % (stageWord M (m + 2)).length +
          3 * (u.length - 1) : ℕ) : ℝ) := by
      exact_mod_cast hocc_le
    have hL1_occ : ((repCount M m * (stageWord M (m + 1)).length : ℕ) : ℝ) *
          InfiniteWord.wordFrequency u (stageWord M (m + 1)) =
        (repCount M m : ℝ) * (InfiniteWord.wordOccurrenceCount u (stageWord M (m + 1)) : ℝ) := by
      rw [InfiniteWord.wordFrequency_def]; push_cast; rw [mul_assoc, mul_div_cancel₀ _ hB1_ne]
    have hL2_occ : (((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length *
          (stageWord M (m + 2)).length : ℕ) : ℝ) *
          InfiniteWord.wordFrequency u (stageWord M (m + 2)) =
        (((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length : ℕ) : ℝ) *
          (InfiniteWord.wordOccurrenceCount u (stageWord M (m + 2)) : ℝ) := by
      rw [InfiniteWord.wordFrequency_def]; push_cast; rw [mul_assoc, mul_div_cancel₀ _ hB2_ne]
    have hL1_err : ((repCount M m * (stageWord M (m + 1)).length : ℕ) : ℝ) *
          ((u.length - 1 : ℕ) : ℝ) / ((stageWord M (m + 1)).length : ℝ) =
        (repCount M m : ℝ) * ((u.length - 1 : ℕ) : ℝ) := by
      push_cast
      rw [mul_comm (repCount M m : ℝ) ((stageWord M (m + 1)).length : ℝ), mul_assoc,
        mul_div_cancel_left₀ _ hB1_ne]
    have hL2_err : (((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length *
          (stageWord M (m + 2)).length : ℕ) : ℝ) *
          ((u.length - 1 : ℕ) : ℝ) / ((stageWord M (m + 2)).length : ℝ) =
        (((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length : ℕ) : ℝ) *
          ((u.length - 1 : ℕ) : ℝ) := by
      push_cast
      rw [mul_comm (((n - prefixLen M (m + 1)) / (stageWord M (m + 2)).length : ℕ) : ℝ)
        ((stageWord M (m + 2)).length : ℝ), mul_assoc, mul_div_cancel_left₀ _ hB2_ne]
    push_cast at hc
    linarith
  conv_lhs => rw [InfiniteWord.wordFrequency_def, List.length_infPrefix]
  rw [div_le_iff₀ hn_pos]
  have h3_eq : (n : ℝ) * (3 * ((u.length - 1 : ℕ) : ℝ) / (n : ℝ)) = 3 * ((u.length - 1 : ℕ) : ℝ) :=
    mul_div_cancel₀ _ hn_pos.ne'
  have hdist : (n : ℝ) * (max (InfiniteWord.wordFrequency u (stageWord M (m + 1)))
        (InfiniteWord.wordFrequency u (stageWord M (m + 2))) +
        2 / ((m : ℝ) + 2) + ((u.length - 1 : ℕ) : ℝ) / ((m : ℝ) + 1) +
        ((u.length - 1 : ℕ) : ℝ) / ((m : ℝ) + 2) + 3 * ((u.length - 1 : ℕ) : ℝ) / (n : ℝ)) =
      (n : ℝ) * max (InfiniteWord.wordFrequency u (stageWord M (m + 1)))
        (InfiniteWord.wordFrequency u (stageWord M (m + 2))) +
        (n : ℝ) * (2 / ((m : ℝ) + 2)) +
        (n : ℝ) * (((u.length - 1 : ℕ) : ℝ) / ((m : ℝ) + 1)) +
        (n : ℝ) * (((u.length - 1 : ℕ) : ℝ) / ((m : ℝ) + 2)) +
        (n : ℝ) * (3 * ((u.length - 1 : ℕ) : ℝ) / (n : ℝ)) := by ring
  linarith

/-- Every finite-state symbol-labeled Markov chain admits a constructive generic binary sequence.
-/
theorem exists_generic_seq {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q) :
    ∃ x : ℕ → Bool, IsGenericFor x M := by
  refine ⟨genericSeq M, (isGenericFor_iff_nonempty (genericSeq M) M).2 fun u hu ↦ ?_⟩
  let m₀ := u.length
  have ht_stage := tendsto_wordFrequency_stageWord M hu
  let lowStage : ℕ → ℝ := fun m ↦
    min (InfiniteWord.wordFrequency u (stageWord M (m + 1)))
      (InfiniteWord.wordFrequency u (stageWord M (m + 2)))
  let upStage : ℕ → ℝ := fun m ↦
    max (InfiniteWord.wordFrequency u (stageWord M (m + 1)))
      (InfiniteWord.wordFrequency u (stageWord M (m + 2)))
  have ht_lowStage : Tendsto lowStage atTop (nhds (cylProb M u)) := by
    simpa using (ht_stage.comp (tendsto_add_atTop_nat 1)).min
      (ht_stage.comp (tendsto_add_atTop_nat 2))
  have ht_upStage : Tendsto upStage atTop (nhds (cylProb M u)) := by
    simpa using (ht_stage.comp (tendsto_add_atTop_nat 1)).max
      (ht_stage.comp (tendsto_add_atTop_nat 2))
  let stageOf : ℕ → ℕ := fun n ↦
    if h : prefixLen M 2 ≤ n then Classical.choose (exists_stage_index M h) else 1
  have hstageOf_spec : ∀ n ≥ prefixLen M 2,
      1 ≤ stageOf n ∧ prefixLen M (stageOf n + 1) ≤ n ∧ n < prefixLen M (stageOf n + 2) := by
    intro n hn
    dsimp only [stageOf]
    rw [dite_eq_left hn]
    exact Classical.choose_spec (exists_stage_index M hn)
  have ht_stageOf : Tendsto stageOf atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro K
    refine ⟨max (prefixLen M 2) (prefixLen M (K + 2)), fun n hn ↦ ?_⟩
    have hn2 : prefixLen M 2 ≤ n := (le_max_left _ _).trans hn
    have hnK : prefixLen M (K + 2) ≤ n := (le_max_right _ _).trans hn
    have hlt := (hstageOf_spec n hn2).2.2
    by_contra hltK
    have hle : stageOf n + 2 ≤ K + 2 := by omega
    have hmono := prefixLen_mono M hle
    omega
  have ht_low_n : Tendsto (fun n : ℕ ↦
      (1 - 2 / ((stageOf n : ℝ) + 2)) * lowStage (stageOf n))
      atTop (nhds (cylProb M u)) := by
    have h1 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((stageOf n : ℝ) + 2)) atTop (nhds 0) := by
      have hden : Tendsto (fun n : ℕ ↦ (stageOf n : ℝ) + 2) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp ht_stageOf).atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop hden
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).mul (ht_lowStage.comp ht_stageOf)
  have ht_up_n : Tendsto (fun n : ℕ ↦
      upStage (stageOf n) + 2 / ((stageOf n : ℝ) + 2) +
        ((m₀ - 1 : ℕ) : ℝ) / ((stageOf n : ℝ) + 1) +
        ((m₀ - 1 : ℕ) : ℝ) / ((stageOf n : ℝ) + 2) +
        3 * ((m₀ - 1 : ℕ) : ℝ) / (n : ℝ))
      atTop (nhds (cylProb M u)) := by
    have hden1 : Tendsto (fun n : ℕ ↦ (stageOf n : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp ht_stageOf).atTop_add tendsto_const_nhds
    have hden2 : Tendsto (fun n : ℕ ↦ (stageOf n : ℝ) + 2) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp ht_stageOf).atTop_add tendsto_const_nhds
    have h1 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((stageOf n : ℝ) + 2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hden2
    have h2 : Tendsto (fun n : ℕ ↦ ((m₀ - 1 : ℕ) : ℝ) / ((stageOf n : ℝ) + 1))
        atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hden1
    have h3 : Tendsto (fun n : ℕ ↦ ((m₀ - 1 : ℕ) : ℝ) / ((stageOf n : ℝ) + 2))
        atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hden2
    have h4 : Tendsto (fun n : ℕ ↦ 3 * ((m₀ - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using ((((ht_upStage.comp ht_stageOf).add h1).add h2).add h3).add h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_low_n ht_up_n ?_ ?_
  · refine eventually_atTop.2 ⟨max (prefixLen M 2) 1, fun n hn ↦ ?_⟩
    obtain ⟨hm1, hlo, hhi⟩ := hstageOf_spec n ((le_max_left _ _).trans hn)
    exact wordFrequency_infPrefix_genericSeq_ge M u ((le_max_right _ _).trans hn) hm1 hlo hhi
  · refine eventually_atTop.2 ⟨max (prefixLen M 2) 1, fun n hn ↦ ?_⟩
    obtain ⟨hm1, hlo, hhi⟩ := hstageOf_spec n ((le_max_left _ _).trans hn)
    exact wordFrequency_infPrefix_genericSeq_le M u ((le_max_right _ _).trans hn) hm1 hlo hhi

/-- Constructive existence of a Borel normal binary sequence. -/
theorem exists_normal_seq : ∃ y : ℕ → Bool, InfiniteWord.IsNormal y := by
  obtain ⟨y, hy⟩ := exists_generic_seq (bernoulliChain (1 / 2) (by norm_num) (by norm_num))
  refine ⟨y, InfiniteWord.isNormal_iff.2 fun u _ ↦ ?_⟩
  have ht := hy u
  rw [cylProb_bernoulliChain_half] at ht
  simpa using ht

end ConstructGeneric

end Papers.arxiv_2406_18383
