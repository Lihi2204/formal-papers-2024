module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Verónica Becher, Olivier Carton, and Santiago Figueira, "Rauzy complexity and block entropy",
arXiv:2406.18383 (v2), https://arxiv.org/abs/2406.18383v2. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2406_18383.BlockVariables

/-!
# Conditional Block Entropy Characterization of Non-Aligned Block Entropy

Proof that lower and upper non-aligned block entropies $\underline{h}, \overline{h}$ coincide
with lower and upper conditional block entropies $\underline{hc}, \overline{hc}$, together with
existence of the block-length limits $\lim_{\ell \to \infty} \underline{h}_\ell(x)$,
$\lim_{\ell \to \infty} \overline{h}_\ell(x)$, $\lim_{\ell \to \infty} \underline{hc}_\ell(x)$,
and $\lim_{\ell \to \infty} \overline{hc}_\ell(x)$.

## Main declarations
- `wordBlockJointEntropy_eq_sum_condEntropy`, `wordBlockCondEntropy_le_of_le`:
  multi-variable chain rule and conditioning-reduces-entropy monotonicity for sliding-window block
  random variables.
- `prop_probabilities`, `cor_probi_probk`, `cor_conditionalEntropy`, `cor_ell_prime`,
  `cor_H_ell_ell_prime`, `from_ell_prime_to_ell`:
  marginal block-probability formulas and asymptotic invariance of conditional entropies across
  window shifts and block lengths.
- `exists_threshold_blockEntropyWord_ge_cond`, `exists_threshold_blockEntropyWord_le_cond`:
  uniform finite-word upper and lower bounds relating $h_{\ell+1}(w)$ and
  $H(X_\ell^{n,\ell} \mid X_0^{n,\ell}, \dots, X_{\ell-1}^{n,\ell})$.
- `tendsto_lowerBlockEntropyLen`, `tendsto_upperBlockEntropyLen`,
  `tendsto_lowerCondBlockEntropyLen`, `tendsto_upperCondBlockEntropyLen`,
  `thm_hc_equals_h_lower`, `thm_hc_equals_h_upper`, `thm_hc_equals_h`:
  convergence in block length $\ell$ and equality $\underline{h} = \underline{hc}$,
  $\overline{h} = \overline{hc}$.

## Source correspondence
In `rauzydim_R2.tex` (`arXiv:2406.18383v2`), Section 2:
- `Proposition~\ref{prop:probabilities}`: `prop_probabilities`.
- `Corollary~\ref{cor:probi_probk}`: `cor_probi_probk`.
- `Corollary~\ref{cor:conditionalEntropy}`: `cor_conditionalEntropy`.
- `Corollary~\ref{cor:ell_prime}`: `cor_ell_prime`.
- `Corollary~\ref{cor:H_ell_ell_prime}`: `cor_H_ell_ell_prime`.
- `Proposition~\ref{from_ell_prime_to_ell}`: `from_ell_prime_to_ell`.
- `Theorem~\ref{thm:hc_equals_h}`: `thm_hc_equals_h_lower`, `thm_hc_equals_h_upper`,
  `thm_hc_equals_h`.

## Formalization Notes
See `README.md#formalization-notes` for two statement discrepancies in `arXiv:2406.18383v2`
concerning the unnumbered marginal display on line 548 and the cylinder-measure product formula
on line 1062.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2406_18383

/-! ### 1. Chain Rule, Conditioning Monotonicity, and Marginal Probabilities -/

section ChainRuleAndMarginals

/-- Multi-variable chain rule
`H(X_0^{n,ℓ}, ..., X_ℓ^{n,ℓ}) = ∑_{i=0}^ℓ H(X_i^{n,ℓ} | X_0^{n,ℓ}, ..., X_{i-1}^{n,ℓ})`. -/
lemma wordBlockJointEntropy_eq_sum_condEntropy {w : List Bool} {ℓ : ℕ} (hℓ : ℓ < w.length) :
    wordBlockJointEntropy w ℓ ℓ = ∑ i : Fin (ℓ + 1), wordBlockCondEntropy w ℓ i.1 0 := by
  have _ : IsProbabilityMeasure (blockSampleMeasure w.length ℓ) :=
    isProbabilityMeasure_blockSampleMeasure hℓ
  rw [wordBlockJointEntropy_def, shannonEntropyBase2_def]
  have htuple : wordTupleRV w ℓ 0 ℓ =
      fun k (r : Fin (ℓ + 1)) ↦ wordBlockRV w ℓ r.1 k := by
    funext k r
    simp [wordTupleRV_def]
  rw [htuple, InformationTheory.shannonEntropyRVReal_pi_fin
    (fun _ ↦ Measurable.of_discrete.aemeasurable), Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [wordBlockCondEntropy_def, condEntropyBase2_def]
  congr 1
  let e : (Fin (i.1 - 0) → Bool) ≃ᵐ (Fin i.1 → Bool) :=
    { toFun := fun f r ↦ f ⟨r.1, by omega⟩
      invFun := fun f r ↦ f ⟨r.1, by omega⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have hcomp : (fun k (r : Fin i.1) ↦ wordBlockRV w ℓ r.1 k) =
      e ∘ (fun k (r : Fin (i.1 - 0)) ↦ wordBlockRV w ℓ (0 + r.1) k) := by
    funext k r
    simp [e]
  rw [hcomp]
  exact (InformationTheory.condEntropyRVReal_comp_equiv_right e
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable).symm

/-- Conditioning on a larger window cannot increase conditional block entropy. -/
lemma wordBlockCondEntropy_le_of_le {w : List Bool} {ℓ m s₁ s₂ : ℕ} (hℓ : ℓ < w.length)
    (hs : s₁ ≤ s₂) (hsm : s₂ ≤ m) :
    wordBlockCondEntropy w ℓ m s₁ ≤ wordBlockCondEntropy w ℓ m s₂ := by
  have _ : IsProbabilityMeasure (blockSampleMeasure w.length ℓ) :=
    isProbabilityMeasure_blockSampleMeasure hℓ
  rw [wordBlockCondEntropy_def, wordBlockCondEntropy_def, condEntropyBase2_def,
    condEntropyBase2_def]
  refine div_le_div_of_nonneg_right ?_ log_two_pos.le
  let d₀ := s₂ - s₁
  let d₁ := m - s₁
  let d₂ := m - s₂
  let e : (Fin d₁ → Bool) ≃ᵐ ((Fin d₀ → Bool) × (Fin d₂ → Bool)) :=
    { toFun := fun f ↦ (fun r ↦ f ⟨r.1, by omega⟩, fun r ↦ f ⟨d₀ + r.1, by omega⟩)
      invFun := fun p r ↦ if h : r.1 < d₀ then p.1 ⟨r.1, h⟩ else p.2 ⟨r.1 - d₀, by omega⟩
      left_inv := fun f ↦ by
        funext r
        dsimp only
        split_ifs with h
        · rfl
        · exact congrArg f (Fin.ext (by dsimp only; omega))
      right_inv := fun p ↦ by
        ext1
        · funext r
          dsimp only
          split_ifs with h
          · rfl
          · omega
        · funext r
          dsimp only
          split_ifs with h
          · omega
          · exact congrArg p.2 (Fin.ext (by dsimp only; omega))
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  let V₀ : Fin (w.length - ℓ) → (Fin d₀ → Bool) :=
    fun k r ↦ wordBlockRV w ℓ (s₁ + r.1) k
  let V₂ : Fin (w.length - ℓ) → (Fin d₂ → Bool) :=
    fun k r ↦ wordBlockRV w ℓ (s₂ + r.1) k
  have hcomp : (e ∘ fun k (r : Fin (m - s₁)) ↦ wordBlockRV w ℓ (s₁ + r.1) k) =
      fun k ↦ (V₀ k, V₂ k) := by
    funext k
    ext1
    · rfl
    · funext r
      change wordBlockRV w ℓ (s₁ + (d₀ + r.1)) k = V₂ k r
      dsimp only [V₂, d₀]
      congr 1
      omega
  rw [← InformationTheory.condEntropyRVReal_comp_equiv_right e
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable, hcomp]
  exact InformationTheory.condEntropyRVReal_prod_right_le
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable

private lemma wordBlockCondEntropy_eq_shannon_of_eq {w : List Bool} {ℓ m : ℕ}
    (hℓ : ℓ < w.length) :
    wordBlockCondEntropy w ℓ m m =
      shannonEntropyBase2 (wordTupleRV w ℓ m 0) (blockSampleMeasure w.length ℓ) := by
  have _ : IsProbabilityMeasure (blockSampleMeasure w.length ℓ) :=
    isProbabilityMeasure_blockSampleMeasure hℓ
  rw [wordBlockCondEntropy_def, condEntropyBase2_def, shannonEntropyBase2_def]
  congr 1
  have hconst : (fun k (r : Fin (m - m)) ↦ wordBlockRV w ℓ (m + r.1) k) =
      fun _ ↦ (fun r : Fin (m - m) ↦ Fin.elim0 (r.cast (Nat.sub_self m))) := by
    funext k r
    exact Fin.elim0 (r.cast (Nat.sub_self m))
  rw [hconst, InformationTheory.condEntropyRVReal_const_right _ Measurable.of_discrete.aemeasurable]
  let e : Bool ≃ᵐ (Fin (0 + 1) → Bool) :=
    { toFun := fun b _ ↦ b
      invFun := fun f ↦ f ⟨0, Nat.zero_lt_one⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ by
        funext r
        exact congrArg f (Fin.ext (by dsimp only; omega))
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have hcomp : wordTupleRV w ℓ m 0 = e ∘ wordBlockRV w ℓ m := by
    funext k r
    simp [wordTupleRV_def, e]
  rw [hcomp]
  exact (InformationTheory.shannonEntropyRVReal_comp_equiv e
    Measurable.of_discrete.aemeasurable).symm

private lemma wordBlockCondEntropy_sub_eq_joint_sub {w : List Bool} {ℓ i j : ℕ}
    (hℓ : ℓ < w.length) (hj : 0 < j) (hji : j ≤ i) :
    wordBlockCondEntropy w ℓ i (i - j) =
      shannonEntropyBase2 (wordTupleRV w ℓ (i - j) j) (blockSampleMeasure w.length ℓ) -
        shannonEntropyBase2 (wordTupleRV w ℓ (i - j) (j - 1)) (blockSampleMeasure w.length ℓ) := by
  have _ : IsProbabilityMeasure (blockSampleMeasure w.length ℓ) :=
    isProbabilityMeasure_blockSampleMeasure hℓ
  rw [wordBlockCondEntropy_def, condEntropyBase2_def, shannonEntropyBase2_def,
    shannonEntropyBase2_def, ← sub_div]
  congr 1
  let e : (Fin (j + 1) → Bool) ≃ᵐ (Bool × (Fin ((j - 1) + 1) → Bool)) :=
    { toFun := fun f ↦ (f ⟨j, by omega⟩, fun r ↦ f ⟨r.1, by omega⟩)
      invFun := fun p r ↦ if h : r.1 = j then p.1 else p.2 ⟨r.1, by omega⟩
      left_inv := fun f ↦ by
        funext r
        dsimp only
        split_ifs with h
        · exact congrArg f (Fin.ext h.symm)
        · rfl
      right_inv := fun p ↦ by
        ext1
        · dsimp only
          split_ifs with h
          · rfl
          · exact absurd rfl h
        · funext r
          dsimp only
          split_ifs with h
          · omega
          · rfl
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have hcomp : (e ∘ wordTupleRV w ℓ (i - j) j) =
      fun k ↦ (wordBlockRV w ℓ i k, wordTupleRV w ℓ (i - j) (j - 1) k) := by
    funext k
    ext1
    · change wordBlockRV w ℓ (i - j + j) k = wordBlockRV w ℓ i k
      rw [Nat.sub_add_cancel hji]
    · rfl
  let ec : (Fin (i - (i - j)) → Bool) ≃ᵐ (Fin ((j - 1) + 1) → Bool) :=
    { toFun := fun f r ↦ f ⟨r.1, by omega⟩
      invFun := fun f r ↦ f ⟨r.1, by omega⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have hcond : wordTupleRV w ℓ (i - j) (j - 1) =
      ec ∘ (fun k (r : Fin (i - (i - j))) ↦ wordBlockRV w ℓ ((i - j) + r.1) k) := rfl
  rw [← InformationTheory.shannonEntropyRVReal_comp_equiv e Measurable.of_discrete.aemeasurable,
    hcomp, InformationTheory.shannonEntropyRVReal_prod_eq_right
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
    hcond, InformationTheory.condEntropyRVReal_comp_equiv_right ec
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  ring

/-- Marginal probability formula `p(X_{i-j}^{n,ℓ} = a_0, ..., X_i^{n,ℓ} = a_j) =
occ(w[i-j : n-ℓ+i), a_0 ... a_j) / (n - ℓ)` for `0 ≤ j ≤ i ≤ ℓ < |w|`
(`Proposition~\ref{prop:probabilities}`). -/
theorem prop_probabilities {w : List Bool} {ℓ i j : ℕ} (hℓ : ℓ < w.length) (hji : j ≤ i)
    (hiℓ : i ≤ ℓ) (a : Fin (j + 1) → Bool) :
    ((blockSampleMeasure w.length ℓ).map (wordTupleRV w ℓ (i - j) j)).real {a} =
      (InfiniteWord.wordOccurrenceCount (blockToWord a)
        (wordSlice w (i - j) (w.length - ℓ + i)) : ℝ) / ((w.length - ℓ : ℕ) : ℝ) := by
  have h := wordTupleRV_prob hℓ (s := i - j) (j := j) (by omega) a
  rwa [show w.length - ℓ + (i - j + j) = w.length - ℓ + i by omega] at h

private lemma abs_wordTupleRV_prob_sub_le {w : List Bool} {ℓ i j k : ℕ} (hℓ : ℓ < w.length)
    (hji : j ≤ i) (hiℓ : i ≤ ℓ) (hjk : j ≤ k) (hkℓ : k ≤ ℓ) (a : Fin (j + 1) → Bool) :
    |((blockSampleMeasure w.length ℓ).map (wordTupleRV w ℓ (i - j) j)).real {a} -
     ((blockSampleMeasure w.length ℓ).map (wordTupleRV w ℓ (k - j) j)).real {a}| ≤
      (2 * (ℓ : ℝ)) / ((w.length - ℓ : ℕ) : ℝ) := by
  rw [prop_probabilities hℓ hji hiℓ a, prop_probabilities hℓ hjk hkℓ a, ← sub_div, abs_div]
  have hpos : (0 : ℝ) < ((w.length - ℓ : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  rw [abs_of_pos hpos]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  have hu : 1 ≤ (blockToWord a).length := by simp
  have hb1 := occ_wordSlice_bounds (w := w) hu (i := i - j) (j := w.length - ℓ + i)
    (by omega) (by omega)
  have hb2 := occ_wordSlice_bounds (w := w) hu (i := k - j) (j := w.length - ℓ + k)
    (by omega) (by omega)
  have h1_le : (InfiniteWord.wordOccurrenceCount (blockToWord a)
      (wordSlice w (i - j) (w.length - ℓ + i)) : ℝ) ≤
      (InfiniteWord.wordOccurrenceCount (blockToWord a) w : ℝ) := Nat.cast_le.2 hb1.1
  have h1_ge : (InfiniteWord.wordOccurrenceCount (blockToWord a) w : ℝ) ≤
      (InfiniteWord.wordOccurrenceCount (blockToWord a)
        (wordSlice w (i - j) (w.length - ℓ + i)) : ℝ) + (ℓ : ℝ) := by
    have hnat : InfiniteWord.wordOccurrenceCount (blockToWord a) w ≤
        InfiniteWord.wordOccurrenceCount (blockToWord a)
          (wordSlice w (i - j) (w.length - ℓ + i)) + ℓ := by omega
    exact_mod_cast hnat
  have h2_le : (InfiniteWord.wordOccurrenceCount (blockToWord a)
      (wordSlice w (k - j) (w.length - ℓ + k)) : ℝ) ≤
      (InfiniteWord.wordOccurrenceCount (blockToWord a) w : ℝ) := Nat.cast_le.2 hb2.1
  have h2_ge : (InfiniteWord.wordOccurrenceCount (blockToWord a) w : ℝ) ≤
      (InfiniteWord.wordOccurrenceCount (blockToWord a)
        (wordSlice w (k - j) (w.length - ℓ + k)) : ℝ) + (ℓ : ℝ) := by
    have hnat : InfiniteWord.wordOccurrenceCount (blockToWord a) w ≤
        InfiniteWord.wordOccurrenceCount (blockToWord a)
          (wordSlice w (k - j) (w.length - ℓ + k)) + ℓ := by omega
    exact_mod_cast hnat
  rw [abs_le]
  constructor <;> linarith

private lemma tendsto_const_div_nat_sub (c : ℝ) (ℓ : ℕ) :
    Tendsto (fun n : ℕ ↦ c / ((n - ℓ : ℕ) : ℝ)) atTop (nhds 0) := by
  have hsub : Tendsto (fun n : ℕ ↦ (n : ℝ) - (ℓ : ℝ)) atTop atTop := by
    simpa [sub_eq_add_neg] using
      tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := -(ℓ : ℝ)))
  have hdiv : Tendsto (fun n : ℕ ↦ c / ((n : ℝ) - (ℓ : ℝ))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsub
  refine hdiv.congr' (eventually_atTop.2 ⟨ℓ + 1, fun n hn ↦ ?_⟩)
  dsimp only
  rw [Nat.cast_sub (by omega)]

/-- Asymptotic shift-invariance of marginal block probabilities (`Corollary~\ref{cor:probi_probk}`).
-/
theorem cor_probi_probk (x : ℕ → Bool) {ℓ i j k : ℕ} (hji : j ≤ i) (hiℓ : i ≤ ℓ)
    (hjk : j ≤ k) (hkℓ : k ≤ ℓ) (a : Fin (j + 1) → Bool) :
    Tendsto (fun n : ℕ ↦
      |((blockSampleMeasure (List.infPrefix x n).length ℓ).map
          (wordTupleRV (List.infPrefix x n) ℓ (i - j) j)).real {a} -
       ((blockSampleMeasure (List.infPrefix x n).length ℓ).map
          (wordTupleRV (List.infPrefix x n) ℓ (k - j) j)).real {a}|)
      atTop (nhds 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_const_div_nat_sub (2 * (ℓ : ℝ)) ℓ)
  refine eventually_atTop.2 ⟨ℓ + 1, fun n hn ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_abs]
  simpa using abs_wordTupleRV_prob_sub_le (w := List.infPrefix x n) (by simp; omega)
    hji hiℓ hjk hkℓ a

private lemma abs_wordTupleRV_prob_ell_prime_sub_le {w : List Bool} {ℓ ℓ' : ℕ} (hℓ : ℓ ≤ ℓ')
    (hℓ' : ℓ' < w.length) (a : Fin (ℓ + 1) → Bool) :
    |((blockSampleMeasure w.length ℓ').map (wordTupleRV w ℓ' (ℓ' - ℓ) ℓ)).real {a} -
     ((blockSampleMeasure w.length ℓ).map (wordTupleRV w ℓ 0 ℓ)).real {a}| ≤
      (2 * (ℓ' : ℝ)) / ((w.length - ℓ' : ℕ) : ℝ) := by
  have hp1 := wordTupleRV_prob (w := w) hℓ' (s := ℓ' - ℓ) (j := ℓ) (by omega) a
  have hp2 := wordTupleRV_prob (w := w) (by omega : ℓ < w.length) (s := 0) (j := ℓ)
    (by omega) a
  have hslice1 : w.length - ℓ' + (ℓ' - ℓ + ℓ) = w.length := by omega
  have hslice2 : w.length - ℓ + (0 + ℓ) = w.length := by omega
  rw [hslice1] at hp1
  rw [hslice2, wordSlice_zero_length] at hp2
  rw [hp1, hp2]
  have hu : 1 ≤ (blockToWord a).length := by simp
  have hb := occ_wordSlice_bounds (w := w) hu (i := ℓ' - ℓ) (j := w.length)
    (by omega) le_rfl
  let c₁ : ℝ := (InfiniteWord.wordOccurrenceCount (blockToWord a)
    (wordSlice w (ℓ' - ℓ) w.length) : ℝ)
  let c₂ : ℝ := (InfiniteWord.wordOccurrenceCount (blockToWord a) w : ℝ)
  let d₁ : ℝ := ((w.length - ℓ' : ℕ) : ℝ)
  let d₂ : ℝ := ((w.length - ℓ : ℕ) : ℝ)
  have hd1_pos : 0 < d₁ := Nat.cast_pos.2 (by omega)
  have hd2_pos : 0 < d₂ := Nat.cast_pos.2 (by omega)
  have hc1_le_c2 : c₁ ≤ c₂ := Nat.cast_le.2 hb.1
  have hc2_le_c1 : c₂ ≤ c₁ + (ℓ' : ℝ) := by
    have hnat : InfiniteWord.wordOccurrenceCount (blockToWord a) w ≤
        InfiniteWord.wordOccurrenceCount (blockToWord a) (wordSlice w (ℓ' - ℓ) w.length) + ℓ' := by
      omega
    dsimp [c₁, c₂]
    exact_mod_cast hnat
  have hc2_le_d2 : c₂ ≤ d₂ := by
    have hnat : InfiniteWord.wordOccurrenceCount (blockToWord a) w ≤ w.length - ℓ := by
      have := occ_le_sub (w := w) hu
      simp only [blockToWord_length] at this
      omega
    dsimp [c₂, d₂]
    exact_mod_cast hnat
  have hd2_sub_d1 : d₂ - d₁ = ((ℓ' - ℓ : ℕ) : ℝ) := by
    dsimp [d₁, d₂]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub hℓ]
    ring
  have hdiff_le : ((ℓ' - ℓ : ℕ) : ℝ) ≤ (ℓ' : ℝ) := Nat.cast_le.2 (by omega)
  have h1 : c₁ / d₁ - c₂ / d₂ ≤ (ℓ' : ℝ) / d₁ := by
    calc c₁ / d₁ - c₂ / d₂
        ≤ c₂ / d₁ - c₂ / d₂ := by gcongr
      _ = c₂ * (d₂ - d₁) / (d₁ * d₂) := by
          field_simp [hd1_pos.ne', hd2_pos.ne']
      _ ≤ d₂ * (ℓ' : ℝ) / (d₁ * d₂) := by
          gcongr
          · rw [hd2_sub_d1]
            exact Nat.cast_nonneg _
          · exact hd2_sub_d1.le.trans hdiff_le
      _ = (ℓ' : ℝ) / d₁ := by
          rw [mul_comm d₂ (ℓ' : ℝ), mul_div_mul_right _ _ hd2_pos.ne']
  have h2 : c₂ / d₂ - c₁ / d₁ ≤ (ℓ' : ℝ) / d₁ := by
    calc c₂ / d₂ - c₁ / d₁
        ≤ c₂ / d₁ - c₁ / d₁ := by
          gcongr
          dsimp [d₁, d₂]
          exact Nat.cast_le.2 (by omega)
      _ = (c₂ - c₁) / d₁ := by rw [sub_div]
      _ ≤ (ℓ' : ℝ) / d₁ := by
          gcongr
          linarith
  rw [abs_le]
  constructor <;> linarith [show (ℓ' : ℝ) / d₁ ≤ (2 * (ℓ' : ℝ)) / d₁ by
    gcongr
    linarith [show (0 : ℝ) ≤ (ℓ' : ℝ) by positivity]]

/-- Asymptotic equality of marginal block probabilities across window lengths `ℓ ≤ ℓ'`
(`Corollary~\ref{cor:ell_prime}`). -/
theorem cor_ell_prime (x : ℕ → Bool) {ℓ ℓ' : ℕ} (hℓ : ℓ ≤ ℓ') (a : Fin (ℓ + 1) → Bool) :
    Tendsto (fun n : ℕ ↦
      |((blockSampleMeasure (List.infPrefix x n).length ℓ').map
          (wordTupleRV (List.infPrefix x n) ℓ' (ℓ' - ℓ) ℓ)).real {a} -
       ((blockSampleMeasure (List.infPrefix x n).length ℓ).map
          (wordTupleRV (List.infPrefix x n) ℓ 0 ℓ)).real {a}|) atTop (nhds 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_const_div_nat_sub (2 * (ℓ' : ℝ)) ℓ')
  refine eventually_atTop.2 ⟨ℓ' + 1, fun n hn ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_abs]
  simpa using abs_wordTupleRV_prob_ell_prime_sub_le (w := List.infPrefix x n) hℓ
    (by simp; omega) a

end ChainRuleAndMarginals

/-! ### 2. Uniform Continuity of Entropy and Conditional Entropy Corollaries -/

section ConditionalEntropyCorollaries

private lemma shannonEntropyBase2_eq_sum {Ω X : Type*} [MeasurableSpace Ω] [Fintype X]
    [MeasurableSpace X] (U : Ω → X) (P : Measure Ω) :
    shannonEntropyBase2 U P = ∑ a : X, negMulLog2 ((P.map U).real {a}) := by
  rw [shannonEntropyBase2_def, InformationTheory.shannonEntropyRVReal_def,
    InformationTheory.shannonEntropyReal_def, Finset.sum_div]
  rfl

private lemma map_real_singleton_mem_Icc {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (U : Ω → X) (P : Measure Ω) [IsProbabilityMeasure P] (a : X) :
    (P.map U).real {a} ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨measureReal_nonneg, probReal_univ (μ := P.map U) ▸ measureReal_mono (Set.subset_univ _)⟩

private lemma negMulLog2_uniformContinuousOn :
    UniformContinuousOn negMulLog2 (Set.Icc (0 : ℝ) 1) :=
  isCompact_Icc.uniformContinuousOn_of_continuous
    (Real.continuous_negMulLog.div_const (Real.log 2)).continuousOn

private lemma exists_delta_sum_negMulLog2 (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p q : (Fin m → Bool) → ℝ,
      (∀ a, p a ∈ Set.Icc (0 : ℝ) 1) →
      (∀ a, q a ∈ Set.Icc (0 : ℝ) 1) →
      (∀ a, |p a - q a| < δ) →
      |∑ a : Fin m → Bool, negMulLog2 (p a) - ∑ a : Fin m → Bool, negMulLog2 (q a)| < ε := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin m → Bool) : ℝ) :=
    Nat.cast_pos.2 Fintype.card_pos
  have hη : 0 < ε / (Fintype.card (Fin m → Bool) : ℝ) := div_pos hε hcard_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1 negMulLog2_uniformContinuousOn
    (ε / (Fintype.card (Fin m → Bool) : ℝ)) hη
  refine ⟨δ, hδ_pos, fun p q hp hq hpq ↦ ?_⟩
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  calc ∑ a : Fin m → Bool, |negMulLog2 (p a) - negMulLog2 (q a)|
      < ∑ _a : Fin m → Bool, (ε / (Fintype.card (Fin m → Bool) : ℝ)) := by
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ ↦ ?_
        have hdist := hδ (p a) (hp a) (q a) (hq a) (by simpa [Real.dist_eq] using hpq a)
        simpa [Real.dist_eq] using hdist
    _ = ε := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne']

private lemma exists_threshold_wordBlockCondEntropy_sub (ℓ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ℓ < N₀ ∧ ∀ w : List Bool, N₀ ≤ w.length →
      ∀ j i k : ℕ, j ≤ i → i ≤ ℓ → j ≤ k → k ≤ ℓ →
        |wordBlockCondEntropy w ℓ i (i - j) - wordBlockCondEntropy w ℓ k (k - j)| < ε := by
  have hex : ∀ m ≤ ℓ + 1, ∃ δ > 0, ∀ p q : (Fin m → Bool) → ℝ,
      (∀ a, p a ∈ Set.Icc (0 : ℝ) 1) →
      (∀ a, q a ∈ Set.Icc (0 : ℝ) 1) →
      (∀ a, |p a - q a| < δ) →
      |∑ a : Fin m → Bool, negMulLog2 (p a) - ∑ a : Fin m → Bool, negMulLog2 (q a)| < ε / 2 :=
    fun m _ ↦ exists_delta_sum_negMulLog2 m (half_pos hε)
  choose δ hδ_pos hδ_spec using fun m : Fin (ℓ + 2) ↦ hex m.1 (by omega)
  let δ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
  have hδ_min_pos : 0 < δ_min := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun m _ ↦ hδ_pos m
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((2 * (ℓ : ℝ)) / δ_min)
  refine ⟨ℓ + M₀ + 1, by omega, fun w hw j i k hji hiℓ hjk hkℓ ↦ ?_⟩
  have hℓw : ℓ < w.length := by omega
  have _ : IsProbabilityMeasure (blockSampleMeasure w.length ℓ) :=
    isProbabilityMeasure_blockSampleMeasure hℓw
  have hdiff_lt : (2 * (ℓ : ℝ)) / ((w.length - ℓ : ℕ) : ℝ) < δ_min := by
    have hpos : (0 : ℝ) < ((w.length - ℓ : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    rw [div_lt_iff₀ hpos]
    have hlt : (2 * (ℓ : ℝ)) / δ_min < ((w.length - ℓ : ℕ) : ℝ) :=
      hM₀.trans (Nat.cast_lt.2 (by omega))
    rw [div_lt_iff₀ hδ_min_pos] at hlt
    linarith
  have hjoint_close : ∀ r ≤ j,
      |shannonEntropyBase2 (wordTupleRV w ℓ (i - j) r) (blockSampleMeasure w.length ℓ) -
       shannonEntropyBase2 (wordTupleRV w ℓ (k - j) r) (blockSampleMeasure w.length ℓ)| <
        ε / 2 := by
    intro r hrj
    rw [shannonEntropyBase2_eq_sum, shannonEntropyBase2_eq_sum]
    have hδ_le : δ_min ≤ δ ⟨r + 1, by omega⟩ := Finset.inf'_le _ (Finset.mem_univ _)
    refine hδ_spec ⟨r + 1, by omega⟩ _ _
      (fun a ↦ map_real_singleton_mem_Icc _ _ a)
      (fun a ↦ map_real_singleton_mem_Icc _ _ a) fun a ↦ ?_
    have hsub_eq : i - j = (i - (j - r)) - r := by omega
    have hsub_eq' : k - j = (k - (j - r)) - r := by omega
    have hp := abs_wordTupleRV_prob_sub_le (w := w) hℓw
      (i := i - (j - r)) (j := r) (k := k - (j - r))
      (by omega) (by omega) (by omega) (by omega) a
    rw [← hsub_eq, ← hsub_eq'] at hp
    exact hp.trans_lt hdiff_lt |>.trans_le hδ_le
  cases j with
  | zero =>
    simp only [Nat.sub_zero]
    rw [wordBlockCondEntropy_eq_shannon_of_eq hℓw, wordBlockCondEntropy_eq_shannon_of_eq hℓw]
    simpa using (hjoint_close 0 le_rfl).trans (half_lt_self hε)
  | succ j' =>
    rw [wordBlockCondEntropy_sub_eq_joint_sub hℓw (Nat.succ_pos j') hji,
      wordBlockCondEntropy_sub_eq_joint_sub hℓw (Nat.succ_pos j') hjk]
    simp only [Nat.succ_sub_one]
    have h1 := hjoint_close (j' + 1) le_rfl
    have h2 := hjoint_close j' (Nat.le_succ j')
    have htri : |(shannonEntropyBase2 (wordTupleRV w ℓ (i - (j' + 1)) (j' + 1))
          (blockSampleMeasure w.length ℓ) -
        shannonEntropyBase2 (wordTupleRV w ℓ (i - (j' + 1)) j')
          (blockSampleMeasure w.length ℓ)) -
        (shannonEntropyBase2 (wordTupleRV w ℓ (k - (j' + 1)) (j' + 1))
          (blockSampleMeasure w.length ℓ) -
        shannonEntropyBase2 (wordTupleRV w ℓ (k - (j' + 1)) j')
          (blockSampleMeasure w.length ℓ))| ≤
        |shannonEntropyBase2 (wordTupleRV w ℓ (i - (j' + 1)) (j' + 1))
          (blockSampleMeasure w.length ℓ) -
        shannonEntropyBase2 (wordTupleRV w ℓ (k - (j' + 1)) (j' + 1))
          (blockSampleMeasure w.length ℓ)| +
        |shannonEntropyBase2 (wordTupleRV w ℓ (i - (j' + 1)) j')
          (blockSampleMeasure w.length ℓ) -
        shannonEntropyBase2 (wordTupleRV w ℓ (k - (j' + 1)) j')
          (blockSampleMeasure w.length ℓ)| := by
      rw [show ∀ a b c d : ℝ, (a - b) - (c - d) = (a - c) - (b - d) by intro _ _ _ _; ring]
      exact abs_sub _ _
    linarith

/-- Asymptotic shift-invariance of conditional block entropy
(`Corollary~\ref{cor:conditionalEntropy}`). -/
theorem cor_conditionalEntropy (x : ℕ → Bool) {ℓ j i k : ℕ} (hji : j ≤ i)
    (hiℓ : i ≤ ℓ) (hjk : j ≤ k) (hkℓ : k ≤ ℓ) :
    Tendsto (fun n : ℕ ↦
      |wordBlockCondEntropy (List.infPrefix x n) ℓ i (i - j) -
       wordBlockCondEntropy (List.infPrefix x n) ℓ k (k - j)|) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, _, hN₀⟩ := exists_threshold_wordBlockCondEntropy_sub ℓ hε
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_abs]
  exact hN₀ (List.infPrefix x n) (by simpa using hn) j i k hji hiℓ hjk hkℓ

private lemma exists_threshold_wordBlockCondEntropy_ell_prime {ℓ ℓ' : ℕ} (hℓ : ℓ ≤ ℓ')
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ℓ' < N₀ ∧ ∀ w : List Bool, N₀ ≤ w.length →
      |wordBlockCondEntropy w ℓ' ℓ' (ℓ' - ℓ) - wordBlockCondEntropy w ℓ ℓ 0| < ε := by
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_delta_sum_negMulLog2 (ℓ + 1) (half_pos hε)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := exists_delta_sum_negMulLog2 ℓ (half_pos hε)
  let δ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((3 * (ℓ' : ℝ)) / δ)
  refine ⟨ℓ' + M₀ + 1, by omega, fun w hw ↦ ?_⟩
  have hℓ'w : ℓ' < w.length := by omega
  have hℓw : ℓ < w.length := by omega
  have _ : IsProbabilityMeasure (blockSampleMeasure w.length ℓ') :=
    isProbabilityMeasure_blockSampleMeasure hℓ'w
  have _ : IsProbabilityMeasure (blockSampleMeasure w.length ℓ) :=
    isProbabilityMeasure_blockSampleMeasure hℓw
  have hdiff_lt : (3 * (ℓ' : ℝ)) / ((w.length - ℓ' : ℕ) : ℝ) < δ := by
    have hpos : (0 : ℝ) < ((w.length - ℓ' : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    rw [div_lt_iff₀ hpos]
    have hlt : (3 * (ℓ' : ℝ)) / δ < ((w.length - ℓ' : ℕ) : ℝ) :=
      hM₀.trans (Nat.cast_lt.2 (by omega))
    rw [div_lt_iff₀ hδ_pos] at hlt
    linarith
  have h1 : |shannonEntropyBase2 (wordTupleRV w ℓ' (ℓ' - ℓ) ℓ) (blockSampleMeasure w.length ℓ') -
      shannonEntropyBase2 (wordTupleRV w ℓ 0 ℓ) (blockSampleMeasure w.length ℓ)| < ε / 2 := by
    rw [shannonEntropyBase2_eq_sum, shannonEntropyBase2_eq_sum]
    refine hδ₁ _ _ (fun a ↦ map_real_singleton_mem_Icc _ _ a)
      (fun a ↦ map_real_singleton_mem_Icc _ _ a) fun a ↦ ?_
    have hsub := abs_wordTupleRV_prob_ell_prime_sub_le hℓ hℓ'w a
    have hle23 : (2 * (ℓ' : ℝ)) / ((w.length - ℓ' : ℕ) : ℝ) ≤
        (3 * (ℓ' : ℝ)) / ((w.length - ℓ' : ℕ) : ℝ) := by
      gcongr
      linarith [show (0 : ℝ) ≤ (ℓ' : ℝ) by positivity]
    exact (hsub.trans hle23).trans_lt (hdiff_lt.trans_le (min_le_left _ _))
  cases ℓ with
  | zero =>
    simp only [Nat.sub_zero]
    rw [wordBlockCondEntropy_eq_shannon_of_eq hℓ'w, wordBlockCondEntropy_eq_shannon_of_eq hℓw]
    exact h1.trans (half_lt_self hε)
  | succ m =>
    change |wordBlockCondEntropy w ℓ' ℓ' (ℓ' - (m + 1)) -
      wordBlockCondEntropy w (m + 1) (m + 1) 0| < ε
    have hsub0 : m + 1 - (m + 1) = 0 := Nat.sub_self _
    have h2 : |shannonEntropyBase2 (wordTupleRV w ℓ' (ℓ' - (m + 1)) m)
          (blockSampleMeasure w.length ℓ') -
        shannonEntropyBase2 (wordTupleRV w (m + 1) 0 m) (blockSampleMeasure w.length (m + 1))| <
          ε / 2 := by
      rw [shannonEntropyBase2_eq_sum, shannonEntropyBase2_eq_sum]
      refine hδ₂ _ _ (fun a ↦ map_real_singleton_mem_Icc _ _ a)
        (fun a ↦ map_real_singleton_mem_Icc _ _ a) fun a ↦ ?_
      have hp1 := wordTupleRV_prob (w := w) hℓ'w (s := ℓ' - (m + 1)) (j := m) (by omega) a
      have hp2 := wordTupleRV_prob (w := w) hℓw (s := 0) (j := m) (by omega) a
      rw [hp1, hp2]
      have hu : 1 ≤ (blockToWord a).length := by simp
      have hb1 := occ_wordSlice_bounds (w := w) hu
        (i := ℓ' - (m + 1)) (j := w.length - ℓ' + (ℓ' - (m + 1) + m)) (by omega) (by omega)
      have hb2 := occ_wordSlice_bounds (w := w) hu
        (i := 0) (j := w.length - (m + 1) + (0 + m)) (Nat.zero_le _) (by omega)
      let c₁ : ℝ := (InfiniteWord.wordOccurrenceCount (blockToWord a)
        (wordSlice w (ℓ' - (m + 1)) (w.length - ℓ' + (ℓ' - (m + 1) + m))) : ℝ)
      let c₂ : ℝ := (InfiniteWord.wordOccurrenceCount (blockToWord a)
        (wordSlice w 0 (w.length - (m + 1) + (0 + m))) : ℝ)
      let cw : ℝ := (InfiniteWord.wordOccurrenceCount (blockToWord a) w : ℝ)
      let d₁ : ℝ := ((w.length - ℓ' : ℕ) : ℝ)
      let d₂ : ℝ := ((w.length - (m + 1) : ℕ) : ℝ)
      have hd1_pos : 0 < d₁ := Nat.cast_pos.2 (by omega)
      have hd2_pos : 0 < d₂ := Nat.cast_pos.2 (by omega)
      have hc1_le : c₁ ≤ cw := Nat.cast_le.2 hb1.1
      have hcw_le1 : cw ≤ c₁ + (ℓ' : ℝ) := by
        have hnat : InfiniteWord.wordOccurrenceCount (blockToWord a) w ≤
            InfiniteWord.wordOccurrenceCount (blockToWord a)
              (wordSlice w (ℓ' - (m + 1)) (w.length - ℓ' + (ℓ' - (m + 1) + m))) + ℓ' := by omega
        dsimp [c₁, cw]
        exact_mod_cast hnat
      have hc2_le : c₂ ≤ cw := Nat.cast_le.2 hb2.1
      have hcw_le2 : cw ≤ c₂ + (ℓ' : ℝ) := by
        have hnat : InfiniteWord.wordOccurrenceCount (blockToWord a) w ≤
            InfiniteWord.wordOccurrenceCount (blockToWord a)
              (wordSlice w 0 (w.length - (m + 1) + (0 + m))) + ℓ' := by omega
        dsimp [c₂, cw]
        exact_mod_cast hnat
      have hcw_le_2d2 : cw ≤ 2 * d₂ := by
        have hnat : InfiniteWord.wordOccurrenceCount (blockToWord a) w ≤
            2 * (w.length - (m + 1)) := by
          have := occ_le_sub (w := w) hu
          simp only [blockToWord_length] at this
          omega
        dsimp [cw, d₂]
        exact_mod_cast hnat
      have hd2_sub_d1 : d₂ - d₁ ≤ (ℓ' : ℝ) := by
        dsimp [d₁, d₂]
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        linarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
      have hd1_le_d2 : d₁ ≤ d₂ := by
        dsimp [d₁, d₂]
        exact Nat.cast_le.2 (by omega)
      have ha1 : c₁ / d₁ - c₂ / d₂ < δ₂ := by
        calc c₁ / d₁ - c₂ / d₂
            ≤ cw / d₁ - (cw - (ℓ' : ℝ)) / d₂ := by gcongr; linarith
          _ = cw * (d₂ - d₁) / (d₁ * d₂) + (ℓ' : ℝ) / d₂ := by
              field_simp [hd1_pos.ne', hd2_pos.ne']; ring
          _ ≤ (2 * d₂) * (ℓ' : ℝ) / (d₁ * d₂) + (ℓ' : ℝ) / d₁ := by
              gcongr
          _ = (3 * (ℓ' : ℝ)) / d₁ := by
              rw [show (2 * d₂) * (ℓ' : ℝ) / (d₁ * d₂) = 2 * (ℓ' : ℝ) / d₁ by
                rw [mul_assoc, mul_comm d₂ (ℓ' : ℝ), ← mul_assoc,
                  mul_div_mul_right _ _ hd2_pos.ne']]
              ring
          _ < δ := hdiff_lt
          _ ≤ δ₂ := min_le_right _ _
      have ha2 : c₂ / d₂ - c₁ / d₁ < δ₂ := by
        calc c₂ / d₂ - c₁ / d₁
            ≤ cw / d₁ - (cw - (ℓ' : ℝ)) / d₁ := by
              gcongr
              linarith
          _ = (ℓ' : ℝ) / d₁ := by ring
          _ ≤ (3 * (ℓ' : ℝ)) / d₁ := by gcongr; linarith [show (0 : ℝ) ≤ (ℓ' : ℝ) by positivity]
          _ < δ := hdiff_lt
          _ ≤ δ₂ := min_le_right _ _
      exact abs_lt.2 ⟨by linarith, ha1⟩
    rw [wordBlockCondEntropy_sub_eq_joint_sub hℓ'w (Nat.succ_pos m) hℓ]
    have h0_eq : wordBlockCondEntropy w (m + 1) (m + 1) 0 =
        wordBlockCondEntropy w (m + 1) (m + 1) ((m + 1) - (m + 1)) := by rw [hsub0]
    rw [h0_eq, wordBlockCondEntropy_sub_eq_joint_sub hℓw (Nat.succ_pos m) le_rfl, hsub0]
    have htri : |(shannonEntropyBase2 (wordTupleRV w ℓ' (ℓ' - (m + 1)) (m + 1))
          (blockSampleMeasure w.length ℓ') -
        shannonEntropyBase2 (wordTupleRV w ℓ' (ℓ' - (m + 1)) m)
          (blockSampleMeasure w.length ℓ')) -
        (shannonEntropyBase2 (wordTupleRV w (m + 1) 0 (m + 1))
          (blockSampleMeasure w.length (m + 1)) -
        shannonEntropyBase2 (wordTupleRV w (m + 1) 0 m)
          (blockSampleMeasure w.length (m + 1)))| ≤
        |shannonEntropyBase2 (wordTupleRV w ℓ' (ℓ' - (m + 1)) (m + 1))
          (blockSampleMeasure w.length ℓ') -
        shannonEntropyBase2 (wordTupleRV w (m + 1) 0 (m + 1))
          (blockSampleMeasure w.length (m + 1))| +
        |shannonEntropyBase2 (wordTupleRV w ℓ' (ℓ' - (m + 1)) m)
          (blockSampleMeasure w.length ℓ') -
        shannonEntropyBase2 (wordTupleRV w (m + 1) 0 m)
          (blockSampleMeasure w.length (m + 1))| := by
      rw [show ∀ a b c d : ℝ, (a - b) - (c - d) = (a - c) - (b - d) by intro _ _ _ _; ring]
      exact abs_sub _ _
    exact htri.trans_lt (by linarith)

/-- Asymptotic equality of conditional block entropies across block lengths `ℓ ≤ ℓ'`
(`Corollary~\ref{cor:H_ell_ell_prime}`). -/
theorem cor_H_ell_ell_prime (x : ℕ → Bool) {ℓ ℓ' : ℕ} (hℓ : ℓ ≤ ℓ') :
    Tendsto (fun n : ℕ ↦
      |wordBlockCondEntropy (List.infPrefix x n) ℓ' ℓ' (ℓ' - ℓ) -
       wordBlockCondEntropy (List.infPrefix x n) ℓ ℓ 0|) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, _, hN₀⟩ := exists_threshold_wordBlockCondEntropy_ell_prime hℓ hε
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_abs]
  exact hN₀ (List.infPrefix x n) (by simpa using hn)

/-- Eventual upper bound `H(X_{ℓ'}^{n,ℓ'} | X_{ℓ'-i}^{n,ℓ'}, ..., X_{ℓ'-1}^{n,ℓ'}) <
H(X_ℓ^{n,ℓ} | X_0^{n,ℓ}, ..., X_{ℓ-1}^{n,ℓ}) + ε` for `ℓ ≤ i ≤ ℓ'`
(`Proposition~\ref{from_ell_prime_to_ell}`). -/
theorem from_ell_prime_to_ell (x : ℕ → Bool) {ℓ i ℓ' : ℕ} (hℓi : ℓ ≤ i) (hiℓ' : i ≤ ℓ')
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      wordBlockCondEntropy (List.infPrefix x n) ℓ' ℓ' (ℓ' - i) <
        wordBlockCondEntropy (List.infPrefix x n) ℓ ℓ 0 + ε := by
  obtain ⟨N₀, hN₀_gt, hN₀⟩ := exists_threshold_wordBlockCondEntropy_ell_prime (hℓi.trans hiℓ') hε
  refine eventually_atTop.2 ⟨N₀, fun n hn ↦ ?_⟩
  have hlen : ℓ' < (List.infPrefix x n).length := by simp; omega
  have hmono := wordBlockCondEntropy_le_of_le (w := List.infPrefix x n) hlen
    (s₁ := ℓ' - i) (s₂ := ℓ' - ℓ) (m := ℓ') (by omega) (by omega)
  have hclose := hN₀ (List.infPrefix x n) (by simp; omega)
  linarith [(abs_lt.1 hclose).2]

end ConditionalEntropyCorollaries

/-! ### 3. Sandwich Bounds and Equality of Block Entropies -/

section EqualityTheorem

/-- Uniform finite-word lower bound `hc(w, ℓ, ℓ, 0) - ε ≤ h_{ℓ+1}(w)` for sufficiently long
words `w` (Equation `\eqref{eqn:lower}`). -/
theorem exists_threshold_blockEntropyWord_ge_cond (ℓ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ℓ < N₀ ∧ ∀ w : List Bool, N₀ ≤ w.length →
      wordBlockCondEntropy w ℓ ℓ 0 - ε ≤ blockEntropyWord w (ℓ + 1) := by
  obtain ⟨N₀, hN₀_gt, hN₀⟩ := exists_threshold_wordBlockCondEntropy_sub ℓ hε
  refine ⟨N₀, hN₀_gt, fun w hw ↦ ?_⟩
  have hℓw : ℓ < w.length := hN₀_gt.trans_le hw
  have hpos : (0 : ℝ) < ((ℓ + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos ℓ)
  have hjoint := wordBlockJointEntropy_eq_blockEntropyWord (w := w) hℓw
  have hchain := wordBlockJointEntropy_eq_sum_condEntropy (w := w) hℓw
  have hsum : ((ℓ + 1 : ℕ) : ℝ) * (wordBlockCondEntropy w ℓ ℓ 0 - ε) ≤
      ∑ i : Fin (ℓ + 1), wordBlockCondEntropy w ℓ i.1 0 := by
    calc ((ℓ + 1 : ℕ) : ℝ) * (wordBlockCondEntropy w ℓ ℓ 0 - ε)
        = ∑ _i : Fin (ℓ + 1), (wordBlockCondEntropy w ℓ ℓ 0 - ε) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin (ℓ + 1), wordBlockCondEntropy w ℓ i.1 0 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hclose := hN₀ w hw i.1 i.1 ℓ le_rfl (by omega) (by omega) le_rfl
          rw [Nat.sub_self] at hclose
          have hadd := wordBlockCondEntropy_le_of_le (w := w) hℓw
            (s₁ := 0) (s₂ := ℓ - i.1) (m := ℓ) (Nat.zero_le _) (by omega)
          linarith [(abs_lt.1 hclose).1]
  rw [← hchain, hjoint, mul_comm] at hsum
  exact (le_div_iff₀ hpos).2 hsum |>.trans_eq (mul_div_cancel_right₀ _ hpos.ne')

/-- Uniform finite-word upper bound `h_{ℓ'+1}(w) ≤ hc(w, ℓ, ℓ, 0) + ℓ / (ℓ' + 1) + ε` for
`1 ≤ ℓ ≤ ℓ'` and sufficiently long words `w` (Equation `\eqref{eqn:upper}`). -/
theorem exists_threshold_blockEntropyWord_le_cond {ℓ ℓ' : ℕ} (hℓ : 1 ≤ ℓ) (hℓℓ' : ℓ ≤ ℓ')
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ℓ' < N₀ ∧ ∀ w : List Bool, N₀ ≤ w.length →
      blockEntropyWord w (ℓ' + 1) ≤
        wordBlockCondEntropy w ℓ ℓ 0 + (ℓ : ℝ) / ((ℓ' + 1 : ℕ) : ℝ) + ε := by
  obtain ⟨N₁, hN₁_gt, hN₁⟩ :=
    exists_threshold_wordBlockCondEntropy_ell_prime hℓℓ' (half_pos hε)
  obtain ⟨N₂, hN₂_gt, hN₂⟩ :=
    exists_threshold_wordBlockCondEntropy_sub ℓ' (half_pos hε)
  refine ⟨max N₁ N₂, hN₁_gt.trans_le (le_max_left _ _), fun w hw ↦ ?_⟩
  have hℓ'w : ℓ' < w.length := hN₁_gt.trans_le ((le_max_left _ _).trans hw)
  have hpos : (0 : ℝ) < ((ℓ' + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos ℓ')
  have hjoint := wordBlockJointEntropy_eq_blockEntropyWord (w := w) hℓ'w
  have hchain := wordBlockJointEntropy_eq_sum_condEntropy (w := w) hℓ'w
  have hsum_le : ∑ i : Fin (ℓ' + 1), wordBlockCondEntropy w ℓ' i.1 0 ≤
      (ℓ : ℝ) + ((ℓ' + 1 : ℕ) : ℝ) * (wordBlockCondEntropy w ℓ ℓ 0 + ε) := by
    let S₁ : Finset (Fin (ℓ' + 1)) := Finset.univ.filter fun i ↦ i.1 < ℓ
    let S₂ : Finset (Fin (ℓ' + 1)) := Finset.univ.filter fun i ↦ ¬ i.1 < ℓ
    have hsplit : ∑ i : Fin (ℓ' + 1), wordBlockCondEntropy w ℓ' i.1 0 =
        (∑ i ∈ S₁, wordBlockCondEntropy w ℓ' i.1 0) +
          (∑ i ∈ S₂, wordBlockCondEntropy w ℓ' i.1 0) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (ℓ' + 1) ↦ i.1 < ℓ) _).symm
    have hS1_card : S₁.card ≤ ℓ := by
      have himg : S₁.image Fin.val ⊆ Finset.range ℓ := by
        intro m hm
        rcases Finset.mem_image.1 hm with ⟨i, hi, rfl⟩
        exact Finset.mem_range.2 (Finset.mem_filter.1 hi).2
      rw [← Finset.card_image_of_injective S₁ Fin.val_injective]
      exact (Finset.card_le_card himg).trans_eq (Finset.card_range ℓ)
    have hS1_le : ∑ i ∈ S₁, wordBlockCondEntropy w ℓ' i.1 0 ≤ (ℓ : ℝ) := by
      calc ∑ i ∈ S₁, wordBlockCondEntropy w ℓ' i.1 0
          ≤ ∑ _i ∈ S₁, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ (wordBlockCondEntropy_bounds w ℓ' i.1 0).2
        _ = (S₁.card : ℝ) := by simp
        _ ≤ (ℓ : ℝ) := Nat.cast_le.2 hS1_card
    have hterm_nonneg : 0 ≤ wordBlockCondEntropy w ℓ ℓ 0 + ε :=
      add_nonneg (wordBlockCondEntropy_bounds w ℓ ℓ 0).1 hε.le
    have hS2_le : ∑ i ∈ S₂, wordBlockCondEntropy w ℓ' i.1 0 ≤
        ((ℓ' + 1 : ℕ) : ℝ) * (wordBlockCondEntropy w ℓ ℓ 0 + ε) := by
      calc ∑ i ∈ S₂, wordBlockCondEntropy w ℓ' i.1 0
          ≤ ∑ _i ∈ S₂, (wordBlockCondEntropy w ℓ ℓ 0 + ε) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi_ge : ℓ ≤ i.1 := not_lt.1 (Finset.mem_filter.1 hi).2
            have h1 := hN₁ w ((le_max_left _ _).trans hw)
            have h2 := hN₂ w ((le_max_right _ _).trans hw) i.1 i.1 ℓ'
              le_rfl (by omega) (by omega) le_rfl
            rw [Nat.sub_self] at h2
            have hmono := wordBlockCondEntropy_le_of_le (w := w) hℓ'w
              (s₁ := ℓ' - i.1) (s₂ := ℓ' - ℓ) (m := ℓ') (by omega) (by omega)
            linarith [(abs_lt.1 h1).2, (abs_lt.1 h2).2]
        _ = (S₂.card : ℝ) * (wordBlockCondEntropy w ℓ ℓ 0 + ε) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((ℓ' + 1 : ℕ) : ℝ) * (wordBlockCondEntropy w ℓ ℓ 0 + ε) := by
            gcongr
            exact_mod_cast (Finset.card_le_univ S₂).trans_eq (Fintype.card_fin (ℓ' + 1))
    linarith
  rw [← hchain, hjoint] at hsum_le
  have hdiv : blockEntropyWord w (ℓ' + 1) ≤
      (((ℓ' + 1 : ℕ) : ℝ) * (wordBlockCondEntropy w ℓ ℓ 0 + ε) + (ℓ : ℝ)) /
        ((ℓ' + 1 : ℕ) : ℝ) := (le_div_iff₀ hpos).2 (by linarith)
  calc blockEntropyWord w (ℓ' + 1)
      ≤ (((ℓ' + 1 : ℕ) : ℝ) * (wordBlockCondEntropy w ℓ ℓ 0 + ε) + (ℓ : ℝ)) /
          ((ℓ' + 1 : ℕ) : ℝ) := hdiv
    _ = wordBlockCondEntropy w ℓ ℓ 0 + (ℓ : ℝ) / ((ℓ' + 1 : ℕ) : ℝ) + ε := by
        rw [add_div, mul_div_cancel_left₀ _ hpos.ne']
        ring

private lemma lowerCondBlockEntropyLen_le_succ (ℓ : ℕ) (x : ℕ → Bool) :
    lowerCondBlockEntropyLen ℓ x ≤ lowerBlockEntropyLen (ℓ + 1) x := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N₀, _, hN₀⟩ := exists_threshold_blockEntropyWord_ge_cond ℓ hε
  have hev : ∀ᶠ n : ℕ in atTop,
      wordBlockCondEntropy (List.infPrefix x n) ℓ ℓ 0 ≤
        blockEntropyWord (List.infPrefix x n) (ℓ + 1) + ε :=
    eventually_atTop.2 ⟨N₀, fun n hn ↦ by linarith [hN₀ (List.infPrefix x n) (by simp; omega)]⟩
  have h0 : ∀ n, 0 ≤ wordBlockCondEntropy (List.infPrefix x n) ℓ ℓ 0 :=
    fun n ↦ (wordBlockCondEntropy_bounds _ ℓ ℓ 0).1
  have h1 : ∀ n, blockEntropyWord (List.infPrefix x n) (ℓ + 1) ≤ 1 :=
    fun n ↦ (blockEntropyWord_bounds _ (ℓ + 1)).2
  have h0' : ∀ n, 0 ≤ blockEntropyWord (List.infPrefix x n) (ℓ + 1) :=
    fun n ↦ (blockEntropyWord_bounds _ (ℓ + 1)).1
  calc lowerCondBlockEntropyLen ℓ x
      ≤ liminf (fun n ↦ blockEntropyWord (List.infPrefix x n) (ℓ + 1) + ε) atTop :=
        liminf_le_liminf hev (isBoundedUnder_ge_of_ge h0)
          (isCoboundedUnder_ge_of_le (C := 1 + ε) fun n ↦ by linarith [h1 n])
    _ = lowerBlockEntropyLen (ℓ + 1) x + ε :=
        liminf_add_const atTop _ ε (isCoboundedUnder_ge_of_le h1) (isBoundedUnder_ge_of_ge h0')

private lemma upperCondBlockEntropyLen_le_succ (ℓ : ℕ) (x : ℕ → Bool) :
    upperCondBlockEntropyLen ℓ x ≤ upperBlockEntropyLen (ℓ + 1) x := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N₀, _, hN₀⟩ := exists_threshold_blockEntropyWord_ge_cond ℓ hε
  have hev : ∀ᶠ n : ℕ in atTop,
      wordBlockCondEntropy (List.infPrefix x n) ℓ ℓ 0 ≤
        blockEntropyWord (List.infPrefix x n) (ℓ + 1) + ε :=
    eventually_atTop.2 ⟨N₀, fun n hn ↦ by linarith [hN₀ (List.infPrefix x n) (by simp; omega)]⟩
  have h0 : ∀ n, 0 ≤ wordBlockCondEntropy (List.infPrefix x n) ℓ ℓ 0 :=
    fun n ↦ (wordBlockCondEntropy_bounds _ ℓ ℓ 0).1
  have h1 : ∀ n, blockEntropyWord (List.infPrefix x n) (ℓ + 1) ≤ 1 :=
    fun n ↦ (blockEntropyWord_bounds _ (ℓ + 1)).2
  have h0' : ∀ n, 0 ≤ blockEntropyWord (List.infPrefix x n) (ℓ + 1) :=
    fun n ↦ (blockEntropyWord_bounds _ (ℓ + 1)).1
  calc upperCondBlockEntropyLen ℓ x
      ≤ limsup (fun n ↦ blockEntropyWord (List.infPrefix x n) (ℓ + 1) + ε) atTop :=
        limsup_le_limsup hev (isCoboundedUnder_le_of_ge h0)
          (isBoundedUnder_le_of_le (C := 1 + ε) fun n ↦ by linarith [h1 n])
    _ = upperBlockEntropyLen (ℓ + 1) x + ε :=
        limsup_add_const atTop _ ε (isBoundedUnder_le_of_le h1) (isCoboundedUnder_le_of_ge h0')

private lemma lowerBlockEntropyLen_succ_le {ℓ ℓ' : ℕ} (hℓ : 1 ≤ ℓ) (hℓℓ' : ℓ ≤ ℓ')
    (x : ℕ → Bool) :
    lowerBlockEntropyLen (ℓ' + 1) x ≤
      lowerCondBlockEntropyLen ℓ x + (ℓ : ℝ) / ((ℓ' + 1 : ℕ) : ℝ) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N₀, _, hN₀⟩ := exists_threshold_blockEntropyWord_le_cond hℓ hℓℓ' hε
  let c : ℝ := (ℓ : ℝ) / ((ℓ' + 1 : ℕ) : ℝ) + ε
  have hev : ∀ᶠ n : ℕ in atTop,
      blockEntropyWord (List.infPrefix x n) (ℓ' + 1) ≤
        wordBlockCondEntropy (List.infPrefix x n) ℓ ℓ 0 + c :=
    eventually_atTop.2 ⟨N₀, fun n hn ↦ by
      have h := hN₀ (List.infPrefix x n) (by simp; omega)
      dsimp only [c]
      linarith⟩
  have h0 : ∀ n, 0 ≤ blockEntropyWord (List.infPrefix x n) (ℓ' + 1) :=
    fun n ↦ (blockEntropyWord_bounds _ (ℓ' + 1)).1
  have h0' : ∀ n, 0 ≤ wordBlockCondEntropy (List.infPrefix x n) ℓ ℓ 0 :=
    fun n ↦ (wordBlockCondEntropy_bounds _ ℓ ℓ 0).1
  have h1' : ∀ n, wordBlockCondEntropy (List.infPrefix x n) ℓ ℓ 0 ≤ 1 :=
    fun n ↦ (wordBlockCondEntropy_bounds _ ℓ ℓ 0).2
  calc lowerBlockEntropyLen (ℓ' + 1) x
      ≤ liminf (fun n ↦ wordBlockCondEntropy (List.infPrefix x n) ℓ ℓ 0 + c) atTop :=
        liminf_le_liminf hev (isBoundedUnder_ge_of_ge h0)
          (isCoboundedUnder_ge_of_le (C := 1 + c) fun n ↦ by linarith [h1' n])
    _ = lowerCondBlockEntropyLen ℓ x + c :=
        liminf_add_const atTop _ c (isCoboundedUnder_ge_of_le h1') (isBoundedUnder_ge_of_ge h0')
    _ = lowerCondBlockEntropyLen ℓ x + (ℓ : ℝ) / ((ℓ' + 1 : ℕ) : ℝ) + ε := by
        dsimp only [c]
        ring

private lemma upperBlockEntropyLen_succ_le {ℓ ℓ' : ℕ} (hℓ : 1 ≤ ℓ) (hℓℓ' : ℓ ≤ ℓ')
    (x : ℕ → Bool) :
    upperBlockEntropyLen (ℓ' + 1) x ≤
      upperCondBlockEntropyLen ℓ x + (ℓ : ℝ) / ((ℓ' + 1 : ℕ) : ℝ) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N₀, _, hN₀⟩ := exists_threshold_blockEntropyWord_le_cond hℓ hℓℓ' hε
  let c : ℝ := (ℓ : ℝ) / ((ℓ' + 1 : ℕ) : ℝ) + ε
  have hev : ∀ᶠ n : ℕ in atTop,
      blockEntropyWord (List.infPrefix x n) (ℓ' + 1) ≤
        wordBlockCondEntropy (List.infPrefix x n) ℓ ℓ 0 + c :=
    eventually_atTop.2 ⟨N₀, fun n hn ↦ by
      have h := hN₀ (List.infPrefix x n) (by simp; omega)
      dsimp only [c]
      linarith⟩
  have h0 : ∀ n, 0 ≤ blockEntropyWord (List.infPrefix x n) (ℓ' + 1) :=
    fun n ↦ (blockEntropyWord_bounds _ (ℓ' + 1)).1
  have h0' : ∀ n, 0 ≤ wordBlockCondEntropy (List.infPrefix x n) ℓ ℓ 0 :=
    fun n ↦ (wordBlockCondEntropy_bounds _ ℓ ℓ 0).1
  have h1' : ∀ n, wordBlockCondEntropy (List.infPrefix x n) ℓ ℓ 0 ≤ 1 :=
    fun n ↦ (wordBlockCondEntropy_bounds _ ℓ ℓ 0).2
  calc upperBlockEntropyLen (ℓ' + 1) x
      ≤ limsup (fun n ↦ wordBlockCondEntropy (List.infPrefix x n) ℓ ℓ 0 + c) atTop :=
        limsup_le_limsup hev (isCoboundedUnder_le_of_ge h0)
          (isBoundedUnder_le_of_le (C := 1 + c) fun n ↦ by linarith [h1' n])
    _ = upperCondBlockEntropyLen ℓ x + c :=
        limsup_add_const atTop _ c (isBoundedUnder_le_of_le h1') (isCoboundedUnder_le_of_ge h0')
    _ = upperCondBlockEntropyLen ℓ x + (ℓ : ℝ) / ((ℓ' + 1 : ℕ) : ℝ) + ε := by
        dsimp only [c]
        ring

private lemma lowerCondBlockEntropyLen_antitone (x : ℕ → Bool) (ℓ : ℕ) :
    lowerCondBlockEntropyLen (ℓ + 1) x ≤ lowerCondBlockEntropyLen ℓ x := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N₀, _, hN₀⟩ := exists_threshold_wordBlockCondEntropy_ell_prime (Nat.le_succ ℓ) hε
  have hev : ∀ᶠ n : ℕ in atTop,
      wordBlockCondEntropy (List.infPrefix x n) (ℓ + 1) (ℓ + 1) 0 ≤
        wordBlockCondEntropy (List.infPrefix x n) ℓ ℓ 0 + ε := by
    refine eventually_atTop.2 ⟨N₀, fun n hn ↦ ?_⟩
    have hlen : ℓ + 1 < (List.infPrefix x n).length := by simp; omega
    have hmono := wordBlockCondEntropy_le_of_le (w := List.infPrefix x n) hlen
      (s₁ := 0) (s₂ := (ℓ + 1) - ℓ) (m := ℓ + 1) (Nat.zero_le _) (by omega)
    have hclose := hN₀ (List.infPrefix x n) (by simp; omega)
    linarith [(abs_lt.1 hclose).2]
  have h0 : ∀ n, 0 ≤ wordBlockCondEntropy (List.infPrefix x n) (ℓ + 1) (ℓ + 1) 0 :=
    fun n ↦ (wordBlockCondEntropy_bounds _ (ℓ + 1) (ℓ + 1) 0).1
  have h0' : ∀ n, 0 ≤ wordBlockCondEntropy (List.infPrefix x n) ℓ ℓ 0 :=
    fun n ↦ (wordBlockCondEntropy_bounds _ ℓ ℓ 0).1
  have h1' : ∀ n, wordBlockCondEntropy (List.infPrefix x n) ℓ ℓ 0 ≤ 1 :=
    fun n ↦ (wordBlockCondEntropy_bounds _ ℓ ℓ 0).2
  calc lowerCondBlockEntropyLen (ℓ + 1) x
      ≤ liminf (fun n ↦ wordBlockCondEntropy (List.infPrefix x n) ℓ ℓ 0 + ε) atTop :=
        liminf_le_liminf hev (isBoundedUnder_ge_of_ge h0)
          (isCoboundedUnder_ge_of_le (C := 1 + ε) fun n ↦ by linarith [h1' n])
    _ = lowerCondBlockEntropyLen ℓ x + ε :=
        liminf_add_const atTop _ ε (isCoboundedUnder_ge_of_le h1') (isBoundedUnder_ge_of_ge h0')

private lemma upperCondBlockEntropyLen_antitone (x : ℕ → Bool) (ℓ : ℕ) :
    upperCondBlockEntropyLen (ℓ + 1) x ≤ upperCondBlockEntropyLen ℓ x := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N₀, _, hN₀⟩ := exists_threshold_wordBlockCondEntropy_ell_prime (Nat.le_succ ℓ) hε
  have hev : ∀ᶠ n : ℕ in atTop,
      wordBlockCondEntropy (List.infPrefix x n) (ℓ + 1) (ℓ + 1) 0 ≤
        wordBlockCondEntropy (List.infPrefix x n) ℓ ℓ 0 + ε := by
    refine eventually_atTop.2 ⟨N₀, fun n hn ↦ ?_⟩
    have hlen : ℓ + 1 < (List.infPrefix x n).length := by simp; omega
    have hmono := wordBlockCondEntropy_le_of_le (w := List.infPrefix x n) hlen
      (s₁ := 0) (s₂ := (ℓ + 1) - ℓ) (m := ℓ + 1) (Nat.zero_le _) (by omega)
    have hclose := hN₀ (List.infPrefix x n) (by simp; omega)
    linarith [(abs_lt.1 hclose).2]
  have h0 : ∀ n, 0 ≤ wordBlockCondEntropy (List.infPrefix x n) (ℓ + 1) (ℓ + 1) 0 :=
    fun n ↦ (wordBlockCondEntropy_bounds _ (ℓ + 1) (ℓ + 1) 0).1
  have h0' : ∀ n, 0 ≤ wordBlockCondEntropy (List.infPrefix x n) ℓ ℓ 0 :=
    fun n ↦ (wordBlockCondEntropy_bounds _ ℓ ℓ 0).1
  have h1' : ∀ n, wordBlockCondEntropy (List.infPrefix x n) ℓ ℓ 0 ≤ 1 :=
    fun n ↦ (wordBlockCondEntropy_bounds _ ℓ ℓ 0).2
  calc upperCondBlockEntropyLen (ℓ + 1) x
      ≤ limsup (fun n ↦ wordBlockCondEntropy (List.infPrefix x n) ℓ ℓ 0 + ε) atTop :=
        limsup_le_limsup hev (isCoboundedUnder_le_of_ge h0)
          (isBoundedUnder_le_of_le (C := 1 + ε) fun n ↦ by linarith [h1' n])
    _ = upperCondBlockEntropyLen ℓ x + ε :=
        limsup_add_const atTop _ ε (isBoundedUnder_le_of_le h1') (isCoboundedUnder_le_of_ge h0')

/-- Convergence of `lowerCondBlockEntropyLen ℓ x` to `lowerCondBlockEntropy x` as `ℓ → ∞`. -/
theorem tendsto_lowerCondBlockEntropyLen (x : ℕ → Bool) :
    Tendsto (fun ℓ : ℕ ↦ lowerCondBlockEntropyLen ℓ x) atTop (nhds (lowerCondBlockEntropy x)) :=
  tendsto_liminf_of_antitone_eventually (N := 0) (C := 0)
    (fun ℓ _ ↦ lowerCondBlockEntropyLen_antitone x ℓ)
    (fun ℓ _ ↦ (lowerCondBlockEntropyLen_bounds ℓ x).1)

/-- Convergence of `upperCondBlockEntropyLen ℓ x` to `upperCondBlockEntropy x` as `ℓ → ∞`. -/
theorem tendsto_upperCondBlockEntropyLen (x : ℕ → Bool) :
    Tendsto (fun ℓ : ℕ ↦ upperCondBlockEntropyLen ℓ x) atTop (nhds (upperCondBlockEntropy x)) := by
  have ht := tendsto_liminf_of_antitone_eventually (N := 0) (C := 0)
    (fun ℓ _ ↦ upperCondBlockEntropyLen_antitone x ℓ)
    (fun ℓ _ ↦
      (lowerCondBlockEntropyLen_bounds ℓ x).1.trans (lowerCondBlockEntropyLen_bounds ℓ x).2.1)
  have hsup : upperCondBlockEntropy x =
      liminf (fun ℓ : ℕ ↦ upperCondBlockEntropyLen ℓ x) atTop :=
    ht.limsup_eq
  rwa [hsup]

private lemma upperCondBlockEntropy_eq_liminf (x : ℕ → Bool) :
    upperCondBlockEntropy x = liminf (fun ℓ : ℕ ↦ upperCondBlockEntropyLen ℓ x) atTop :=
  (tendsto_liminf_of_antitone_eventually (N := 0) (C := 0)
    (fun ℓ _ ↦ upperCondBlockEntropyLen_antitone x ℓ)
    (fun ℓ _ ↦ (lowerCondBlockEntropyLen_bounds ℓ x).1.trans
      (lowerCondBlockEntropyLen_bounds ℓ x).2.1)).limsup_eq

private lemma tendsto_const_div_nat_succ (c : ℝ) :
    Tendsto (fun m : ℕ ↦ c / ((m + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
  have hsub : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  simpa [Nat.cast_add, Nat.cast_one] using tendsto_const_nhds.div_atTop hsub

private lemma limsup_blockEntropyLen_le_cond (f : ℕ → ℝ) (g : ℕ → ℝ)
    (hf0 : ∀ k, 0 ≤ f k)
    (hstep : ∀ ℓ ≥ 1, ∀ ℓ' ≥ ℓ, f (ℓ' + 1) ≤ g ℓ + (ℓ : ℝ) / ((ℓ' + 1 : ℕ) : ℝ))
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    limsup f atTop ≤ g ℓ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.1 (tendsto_const_div_nat_succ (ℓ : ℝ)) ε hε
  refine limsup_le_of_le (isCoboundedUnder_le_of_ge hf0) ?_
  refine eventually_atTop.2 ⟨max (ℓ + 1) (M₀ + 1), fun k hk ↦ ?_⟩
  have hk_eq : (k - 1) + 1 = k := by omega
  have h1 := hstep ℓ hℓ (k - 1) (by omega)
  rw [hk_eq] at h1
  have h2 := hM₀ (k - 1) (by omega)
  rw [hk_eq, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
  linarith

private lemma liminf_cond_le_liminf_blockEntropyLen (f : ℕ → ℝ) (g : ℕ → ℝ)
    (hg0 : ∀ ℓ, 0 ≤ g ℓ) (hf1 : ∀ k, f k ≤ 1)
    (hstep : ∀ ℓ : ℕ, g ℓ ≤ f (ℓ + 1)) :
    liminf g atTop ≤ liminf f atTop := by
  rw [← liminf_nat_add f 1]
  exact liminf_le_liminf (Eventually.of_forall hstep)
    (isBoundedUnder_ge_of_ge hg0)
    (isCoboundedUnder_ge_of_le (C := 1) fun ℓ ↦ hf1 (ℓ + 1))

/-- Convergence of `lowerBlockEntropyLen ℓ x` to `lowerBlockEntropy x` as `ℓ → ∞`. -/
theorem tendsto_lowerBlockEntropyLen (x : ℕ → Bool) :
    Tendsto (fun ℓ : ℕ ↦ lowerBlockEntropyLen ℓ x) atTop (nhds (lowerBlockEntropy x)) := by
  have hf0 : ∀ k, 0 ≤ lowerBlockEntropyLen k x := fun k ↦ (lowerBlockEntropyLen_bounds k x).1
  have hf1 : ∀ k, lowerBlockEntropyLen k x ≤ 1 := fun k ↦
    (lowerBlockEntropyLen_bounds k x).2.1.trans (lowerBlockEntropyLen_bounds k x).2.2
  have hg0 : ∀ ℓ, 0 ≤ lowerCondBlockEntropyLen ℓ x :=
    fun ℓ ↦ (lowerCondBlockEntropyLen_bounds ℓ x).1
  have hg1 : ∀ ℓ, lowerCondBlockEntropyLen ℓ x ≤ 1 := fun ℓ ↦
    (lowerCondBlockEntropyLen_bounds ℓ x).2.1.trans (lowerCondBlockEntropyLen_bounds ℓ x).2.2
  have hub : IsBoundedUnder (· ≤ ·) atTop (fun ℓ ↦ lowerBlockEntropyLen ℓ x) :=
    isBoundedUnder_le_of_le hf1
  have hlb : IsBoundedUnder (· ≥ ·) atTop (fun ℓ ↦ lowerBlockEntropyLen ℓ x) :=
    isBoundedUnder_ge_of_ge hf0
  have h1 : limsup (fun ℓ ↦ lowerBlockEntropyLen ℓ x) atTop ≤
      liminf (fun ℓ ↦ lowerCondBlockEntropyLen ℓ x) atTop := by
    refine le_liminf_of_le (isCoboundedUnder_ge_of_le hg1) ?_
    exact eventually_atTop.2 ⟨1, fun ℓ hℓ ↦
      limsup_blockEntropyLen_le_cond _ _ hf0
        (fun ℓ₁ hℓ₁ ℓ' hℓℓ' ↦ lowerBlockEntropyLen_succ_le hℓ₁ hℓℓ' x) hℓ⟩
  have h2 : liminf (fun ℓ ↦ lowerCondBlockEntropyLen ℓ x) atTop ≤
      liminf (fun ℓ ↦ lowerBlockEntropyLen ℓ x) atTop :=
    liminf_cond_le_liminf_blockEntropyLen _ _ hg0 hf1 (fun ℓ ↦ lowerCondBlockEntropyLen_le_succ ℓ x)
  have heq : liminf (fun ℓ ↦ lowerBlockEntropyLen ℓ x) atTop =
      limsup (fun ℓ ↦ lowerBlockEntropyLen ℓ x) atTop :=
    le_antisymm (liminf_le_limsup hub hlb) (h1.trans h2)
  exact tendsto_of_liminf_eq_limsup rfl heq.symm hub hlb

/-- Convergence of `upperBlockEntropyLen ℓ x` to `upperBlockEntropy x` as `ℓ → ∞`. -/
theorem tendsto_upperBlockEntropyLen (x : ℕ → Bool) :
    Tendsto (fun ℓ : ℕ ↦ upperBlockEntropyLen ℓ x) atTop (nhds (upperBlockEntropy x)) := by
  have hf0 : ∀ k, 0 ≤ upperBlockEntropyLen k x :=
    fun k ↦ (lowerBlockEntropyLen_bounds k x).1.trans (lowerBlockEntropyLen_bounds k x).2.1
  have hf1 : ∀ k, upperBlockEntropyLen k x ≤ 1 := fun k ↦ (lowerBlockEntropyLen_bounds k x).2.2
  have hg0 : ∀ ℓ, 0 ≤ upperCondBlockEntropyLen ℓ x :=
    fun ℓ ↦ (lowerCondBlockEntropyLen_bounds ℓ x).1.trans (lowerCondBlockEntropyLen_bounds ℓ x).2.1
  have hg1 : ∀ ℓ, upperCondBlockEntropyLen ℓ x ≤ 1 :=
    fun ℓ ↦ (lowerCondBlockEntropyLen_bounds ℓ x).2.2
  have hub : IsBoundedUnder (· ≤ ·) atTop (fun ℓ ↦ upperBlockEntropyLen ℓ x) :=
    isBoundedUnder_le_of_le hf1
  have hlb : IsBoundedUnder (· ≥ ·) atTop (fun ℓ ↦ upperBlockEntropyLen ℓ x) :=
    isBoundedUnder_ge_of_ge hf0
  have h1 : limsup (fun ℓ ↦ upperBlockEntropyLen ℓ x) atTop ≤
      liminf (fun ℓ ↦ upperCondBlockEntropyLen ℓ x) atTop := by
    refine le_liminf_of_le (isCoboundedUnder_ge_of_le hg1) ?_
    exact eventually_atTop.2 ⟨1, fun ℓ hℓ ↦
      limsup_blockEntropyLen_le_cond _ _ hf0
        (fun ℓ₁ hℓ₁ ℓ' hℓℓ' ↦ upperBlockEntropyLen_succ_le hℓ₁ hℓℓ' x) hℓ⟩
  have h2 : liminf (fun ℓ ↦ upperCondBlockEntropyLen ℓ x) atTop ≤
      liminf (fun ℓ ↦ upperBlockEntropyLen ℓ x) atTop :=
    liminf_cond_le_liminf_blockEntropyLen _ _ hg0 hf1 (fun ℓ ↦ upperCondBlockEntropyLen_le_succ ℓ x)
  have heq : liminf (fun ℓ ↦ upperBlockEntropyLen ℓ x) atTop =
      limsup (fun ℓ ↦ upperBlockEntropyLen ℓ x) atTop :=
    le_antisymm (liminf_le_limsup hub hlb) (h1.trans h2)
  exact tendsto_of_liminf_eq_limsup heq rfl hub hlb

/-- Equality `lowerBlockEntropy x = lowerCondBlockEntropy x` (`Theorem~\ref{thm:hc_equals_h}`). -/
theorem thm_hc_equals_h_lower (x : ℕ → Bool) :
    lowerBlockEntropy x = lowerCondBlockEntropy x := by
  have hf0 : ∀ k, 0 ≤ lowerBlockEntropyLen k x := fun k ↦ (lowerBlockEntropyLen_bounds k x).1
  have hf1 : ∀ k, lowerBlockEntropyLen k x ≤ 1 := fun k ↦
    (lowerBlockEntropyLen_bounds k x).2.1.trans (lowerBlockEntropyLen_bounds k x).2.2
  have hg0 : ∀ ℓ, 0 ≤ lowerCondBlockEntropyLen ℓ x :=
    fun ℓ ↦ (lowerCondBlockEntropyLen_bounds ℓ x).1
  have hg1 : ∀ ℓ, lowerCondBlockEntropyLen ℓ x ≤ 1 := fun ℓ ↦
    (lowerCondBlockEntropyLen_bounds ℓ x).2.1.trans (lowerCondBlockEntropyLen_bounds ℓ x).2.2
  have h1 : limsup (fun ℓ ↦ lowerBlockEntropyLen ℓ x) atTop ≤
      liminf (fun ℓ ↦ lowerCondBlockEntropyLen ℓ x) atTop := by
    refine le_liminf_of_le (isCoboundedUnder_ge_of_le hg1) ?_
    exact eventually_atTop.2 ⟨1, fun ℓ hℓ ↦
      limsup_blockEntropyLen_le_cond _ _ hf0
        (fun ℓ₁ hℓ₁ ℓ' hℓℓ' ↦ lowerBlockEntropyLen_succ_le hℓ₁ hℓℓ' x) hℓ⟩
  have h2 : liminf (fun ℓ ↦ lowerCondBlockEntropyLen ℓ x) atTop ≤
      liminf (fun ℓ ↦ lowerBlockEntropyLen ℓ x) atTop :=
    liminf_cond_le_liminf_blockEntropyLen _ _ hg0 hf1 (fun ℓ ↦ lowerCondBlockEntropyLen_le_succ ℓ x)
  have h3 : liminf (fun ℓ ↦ lowerBlockEntropyLen ℓ x) atTop ≤
      limsup (fun ℓ ↦ lowerBlockEntropyLen ℓ x) atTop :=
    liminf_le_limsup (isBoundedUnder_le_of_le hf1) (isBoundedUnder_ge_of_ge hf0)
  exact le_antisymm (h3.trans h1) h2

/-- Equality `upperBlockEntropy x = upperCondBlockEntropy x` (`Theorem~\ref{thm:hc_equals_h}`). -/
theorem thm_hc_equals_h_upper (x : ℕ → Bool) :
    upperBlockEntropy x = upperCondBlockEntropy x := by
  have hf0 : ∀ k, 0 ≤ upperBlockEntropyLen k x :=
    fun k ↦ (lowerBlockEntropyLen_bounds k x).1.trans (lowerBlockEntropyLen_bounds k x).2.1
  have hf1 : ∀ k, upperBlockEntropyLen k x ≤ 1 := fun k ↦ (lowerBlockEntropyLen_bounds k x).2.2
  have hg0 : ∀ ℓ, 0 ≤ upperCondBlockEntropyLen ℓ x :=
    fun ℓ ↦ (lowerCondBlockEntropyLen_bounds ℓ x).1.trans (lowerCondBlockEntropyLen_bounds ℓ x).2.1
  have hg1 : ∀ ℓ, upperCondBlockEntropyLen ℓ x ≤ 1 :=
    fun ℓ ↦ (lowerCondBlockEntropyLen_bounds ℓ x).2.2
  have h1 : limsup (fun ℓ ↦ upperBlockEntropyLen ℓ x) atTop ≤
      liminf (fun ℓ ↦ upperCondBlockEntropyLen ℓ x) atTop := by
    refine le_liminf_of_le (isCoboundedUnder_ge_of_le hg1) ?_
    exact eventually_atTop.2 ⟨1, fun ℓ hℓ ↦
      limsup_blockEntropyLen_le_cond _ _ hf0
        (fun ℓ₁ hℓ₁ ℓ' hℓℓ' ↦ upperBlockEntropyLen_succ_le hℓ₁ hℓℓ' x) hℓ⟩
  have h2 : liminf (fun ℓ ↦ upperCondBlockEntropyLen ℓ x) atTop ≤
      liminf (fun ℓ ↦ upperBlockEntropyLen ℓ x) atTop :=
    liminf_cond_le_liminf_blockEntropyLen _ _ hg0 hf1 (fun ℓ ↦ upperCondBlockEntropyLen_le_succ ℓ x)
  have h3 : liminf (fun ℓ ↦ upperBlockEntropyLen ℓ x) atTop ≤
      limsup (fun ℓ ↦ upperBlockEntropyLen ℓ x) atTop :=
    liminf_le_limsup (isBoundedUnder_le_of_le hf1) (isBoundedUnder_ge_of_ge hf0)
  rw [upperCondBlockEntropy_eq_liminf]
  exact le_antisymm h1 (h2.trans h3)

/-- Equality of non-aligned block entropies and conditional block entropies:
`lowerBlockEntropy = lowerCondBlockEntropy` and `upperBlockEntropy = upperCondBlockEntropy`
(`Theorem~\ref{thm:hc_equals_h}`). -/
theorem thm_hc_equals_h :
    lowerBlockEntropy = lowerCondBlockEntropy ∧ upperBlockEntropy = upperCondBlockEntropy :=
  ⟨funext thm_hc_equals_h_lower, funext thm_hc_equals_h_upper⟩

end EqualityTheorem

end Papers.arxiv_2406_18383
