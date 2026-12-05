module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Verónica Becher, Olivier Carton, and Santiago Figueira, "Rauzy complexity and block entropy",
arXiv:2406.18383 (v1), https://arxiv.org/abs/2406.18383v1. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2406_18383.CondEntropyEq
public import Papers.arxiv_2406_18383.MarkovGeneric

import Mathlib.Analysis.Convex.Jensen

/-!
# Bounds Relating Rauzy Complexity and Non-Aligned Block Entropy

Proof of `Theorem~\ref{thm:main}`, item 1:
- Upper and lower bounds $2 \underline{\gamma}(x) \le \underline{h}(x) \le
  \mathfrak{h}(\underline{\gamma}(x))$, $2 \overline{\gamma}(x) \le \overline{h}(x) \le
  \mathfrak{h}(\overline{\gamma}(x))$, $2 \underline{\beta}(x) \le \underline{h}(x) \le
  \mathfrak{h}(\underline{\beta}(x))$, and $2 \overline{\beta}(x) \le \overline{h}(x) \le
  \mathfrak{h}(\overline{\beta}(x))$ for every $x \in \mathbb{B}^\mathbb{N}$.

## Main declarations
- `condEntropyBase2_bounds_of_bool`:
  finite-alphabet binary conditional entropy sandwich $2 \sum_a \min(p(0, a), p(1, a)) \le
  H(U \mid V) \le \mathfrak{h}(\sum_a \min(p(0, a), p(1, a)))$.
- `rauzyGammaWord_condEntropy_bounds`:
  finite-word sandwich $2 \gamma_\ell(w) \le H(X_\ell^{n,\ell} \mid X_0^{n,\ell}, \dots,
  X_{\ell-1}^{n,\ell}) \le \mathfrak{h}(\gamma_\ell(w))$.
- `thm_main_part1`:
  the eight inequalities relating $\underline{\gamma}, \overline{\gamma}, \underline{\beta},
  \overline{\beta}$ and $\underline{h}, \overline{h}$ (`Theorem~\ref{thm:main}`, item 1).

## Source correspondence
In `rauzydim_R2.tex` (`arXiv:2406.18383v1`), Sections 1 and 4:
- `Theorem~\ref{thm:main}`, item 1 (Section 1, lines 460–473; Section 4, lines 964–1041):
  `thm_main_part1` (for item 2 and the combined theorem, see
  `Papers.arxiv_2406_18383.Sharpness`).

## Formalization Notes
See `README.md#formalization-notes` for two statement discrepancies in `arXiv:2406.18383v1`
concerning the unnumbered marginal display on line 548 and the cylinder-measure product formula
on line 1062.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2406_18383

/-! ### 1. Binary Conditional Entropy Bounds in Terms of Error Probability -/

section CondEntropyErrorBounds

private lemma binEntropy_two_terms_eq {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : s = a + b) :
    (a * Real.log (s / a) + b * Real.log (s / b)) / Real.log 2 =
      s * binaryEntropy (if s = 0 then 0 else min a b / s) := by
  by_cases hs0 : s = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [hs0, ha0, hb0]
  · rw [ite_eq_right hs0]
    have hs_pos : 0 < s := lt_of_le_of_ne (by linarith) (Ne.symm hs0)
    by_cases ha0 : a = 0
    · have hbs : b = s := by linarith
      have hmin : min 0 s = 0 := min_eq_left hs_pos.le
      simp [ha0, hbs, hmin, div_self hs0]
    · by_cases hb0 : b = 0
      · have has : a = s := by linarith
        have hmin : min s 0 = 0 := min_eq_right hs_pos.le
        simp [hb0, has, hmin, div_self hs0]
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        have hcalc : ∀ {u v : ℝ}, 0 < u → 0 < v → u + v = s →
            u * Real.log (s / u) + v * Real.log (s / v) = s * Real.binEntropy (u / s) := by
          intro u v hu hv huv
          have h1sub : 1 - u / s = v / s := by
            rw [one_sub_div hs0]
            congr 1
            linarith
          have hinv1 : s / u = (u / s)⁻¹ := (inv_div u s).symm
          have hinv2 : s / v = (v / s)⁻¹ := (inv_div v s).symm
          rw [hinv1, hinv2, Real.log_inv, Real.log_inv,
            Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, h1sub,
            Real.negMulLog, Real.negMulLog]
          field_simp [hs0]
        rcases le_total a b with hab | hba
        · rw [min_eq_left hab, binaryEntropy_def, ← mul_div_assoc,
            hcalc ha_pos hb_pos hs.symm]
        · rw [min_eq_right hba, binaryEntropy_def, ← mul_div_assoc, add_comm,
            hcalc hb_pos ha_pos (by linarith)]

private lemma measureReal_snd_singleton_bool {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (ρ : Measure (Bool × α)) [IsFiniteMeasure ρ] (y : α) :
    ρ.snd.real {y} = ρ.real {(false, y)} + ρ.real {(true, y)} := by
  have hun : Prod.snd ⁻¹' ({y} : Set α) = {(false, y)} ∪ {(true, y)} := by
    ext ⟨b, a⟩
    cases b <;> simp
  rw [Measure.real, Measure.snd_apply (measurableSet_singleton y), hun,
    measure_union (Set.disjoint_singleton.2 (by simp)) (measurableSet_singleton _),
    ENNReal.toReal_add (measure_ne_top ρ _) (measure_ne_top ρ _)]
  rfl

private lemma sum_measureReal_singleton_univ {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    ∑ y : α, μ.real {y} = 1 := by
  have h1 : (∑ y : α, μ {y}) = μ Set.univ := by
    simp [sum_measure_singleton]
  have h2 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μ _)] at h2
  simp [Measure.real, h2]

/-- Binary conditional entropy sandwich in terms of the minimum Bayes error sum:
$2 \sum_a \min(p(0, a), p(1, a)) \le H(U \mid V) \le \mathfrak{h}(\sum_a \min(p(0, a), p(1, a)))$.
-/
theorem condEntropyBase2_bounds_of_bool {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (U : Ω → Bool) (V : Ω → α)
    (P : Measure Ω) [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    let ρ := P.map (fun ω ↦ (U ω, V ω))
    let errSum := ∑ y : α, min (ρ.real {(false, y)}) (ρ.real {(true, y)})
    2 * errSum ≤ condEntropyBase2 U V P ∧ condEntropyBase2 U V P ≤ binaryEntropy errSum := by
  dsimp only
  set ρ : Measure (Bool × α) := P.map (fun ω ↦ (U ω, V ω))
  have _ : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (hU.prodMk hV)).2 inferInstance
  have _ : IsProbabilityMeasure ρ.snd :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  let e : α → ℝ := fun y ↦
    if ρ.snd.real {y} = 0 then 0
    else min (ρ.real {(false, y)}) (ρ.real {(true, y)}) / ρ.snd.real {y}
  have he_bounds : ∀ y : α, 0 ≤ e y ∧ e y ≤ 1 / 2 := by
    intro y
    dsimp only [e]
    by_cases hy : ρ.snd.real {y} = 0
    · simp [hy]
    · rw [ite_eq_right hy]
      have hy_pos : 0 < ρ.snd.real {y} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hy)
      have h0 : 0 ≤ min (ρ.real {(false, y)}) (ρ.real {(true, y)}) :=
        le_min measureReal_nonneg measureReal_nonneg
      have hsnd := measureReal_snd_singleton_bool ρ y
      have h2 : 2 * min (ρ.real {(false, y)}) (ρ.real {(true, y)}) ≤ ρ.snd.real {y} := by
        linarith [min_le_left (ρ.real {(false, y)}) (ρ.real {(true, y)}),
          min_le_right (ρ.real {(false, y)}) (ρ.real {(true, y)})]
      refine ⟨div_nonneg h0 hy_pos.le, ?_⟩
      rw [div_le_div_iff₀ hy_pos zero_lt_two]
      linarith
  have hmul_e : ∀ y : α,
      ρ.snd.real {y} * e y = min (ρ.real {(false, y)}) (ρ.real {(true, y)}) := by
    intro y
    dsimp only [e]
    by_cases hy : ρ.snd.real {y} = 0
    · have hsnd := measureReal_snd_singleton_bool ρ y
      have h0 : ρ.real {(false, y)} = 0 := by
        linarith [measureReal_nonneg (μ := ρ) (s := {(false, y)}),
          measureReal_nonneg (μ := ρ) (s := {(true, y)})]
      have h1 : ρ.real {(true, y)} = 0 := by
        linarith [measureReal_nonneg (μ := ρ) (s := {(false, y)}),
          measureReal_nonneg (μ := ρ) (s := {(true, y)})]
      simp [hy, h0, h1]
    · rw [ite_eq_right hy, mul_div_cancel₀ _ hy]
  have hcond_eq : condEntropyBase2 U V P = ∑ y : α, ρ.snd.real {y} * binaryEntropy (e y) := by
    rw [condEntropyBase2_def, InformationTheory.condEntropyRVReal_def,
      InformationTheory.condEntropyReal_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Fintype.sum_bool, add_comm]
    change (ρ.real {(false, y)} * Real.log (ρ.snd.real {y} / ρ.real {(false, y)}) +
        ρ.real {(true, y)} * Real.log (ρ.snd.real {y} / ρ.real {(true, y)})) / Real.log 2 =
      ρ.snd.real {y} * binaryEntropy (e y)
    exact binEntropy_two_terms_eq measureReal_nonneg measureReal_nonneg
      (measureReal_snd_singleton_bool ρ y)
  have hsum_snd : ∑ y : α, ρ.snd.real {y} = 1 := sum_measureReal_singleton_univ ρ.snd
  refine ⟨?_, ?_⟩
  · rw [hcond_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    have hmul_b :
        ρ.snd.real {y} * (2 * e y) = 2 * min (ρ.real {(false, y)}) (ρ.real {(true, y)}) := by
      rw [← mul_assoc, mul_comm (ρ.snd.real {y}) 2, mul_assoc, hmul_e y]
    rw [← hmul_b]
    exact mul_le_mul_of_nonneg_left
      (two_mul_le_binaryEntropy (he_bounds y).1 (he_bounds y).2) measureReal_nonneg
  · rw [hcond_eq]
    have hconc := concaveOn_binaryEntropy.le_map_sum (t := Finset.univ)
      (w := fun y : α ↦ ρ.snd.real {y}) (p := e)
      (fun _ _ ↦ measureReal_nonneg) hsum_snd
      (fun y _ ↦ ⟨(he_bounds y).1, (he_bounds y).2.trans (by norm_num)⟩)
    simpa only [smul_eq_mul, hmul_e] using hconc

private def snocBlockEquiv (ℓ : ℕ) : (Bool × (Fin ℓ → Bool)) ≃ (Fin (ℓ + 1) → Bool) where
  toFun p := Fin.snoc p.2 p.1
  invFun f := (f (Fin.last ℓ), fun r : Fin ℓ ↦ f r.castSucc)
  left_inv p := by
    ext1
    · simp
    · funext r
      simp
  right_inv f := by
    funext r
    refine Fin.lastCases ?_ ?_ r <;> simp

private lemma blockToWord_snoc_fin (ℓ : ℕ) (b : Bool) (a : Fin ℓ → Bool) :
    blockToWord (Fin.snoc a b) = blockToWord a ++ [b] := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  have hilt : i < ℓ + 1 := by simpa using hi1
  simp only [blockToWord_def, List.getElem_ofFn]
  by_cases hi : i < ℓ
  · rw [List.getElem_append_left (by simp [hi])]
    have hidx : (⟨i, hilt⟩ : Fin (ℓ + 1)) = Fin.castSucc ⟨i, hi⟩ := Fin.ext rfl
    rw [hidx, Fin.snoc_castSucc]
    simp
  · have hieq : i = ℓ := by omega
    rw [List.getElem_append_right (by simp; omega)]
    have hidx : (⟨i, hilt⟩ : Fin (ℓ + 1)) = Fin.last ℓ := Fin.ext hieq
    rw [hidx, Fin.snoc_last]
    simp [hieq]

/-- Finite-word sandwich $2 \gamma_\ell(w) \le H(X_\ell^{n,\ell} \mid X_0^{n,\ell}, \dots,
X_{\ell-1}^{n,\ell}) \le \mathfrak{h}(\gamma_\ell(w))$ for $\ell < |w|$. -/
lemma rauzyGammaWord_condEntropy_bounds {w : List Bool} {ℓ : ℕ} (hℓ : ℓ < w.length) :
    2 * rauzyGammaWord w ℓ ≤ wordBlockCondEntropy w ℓ ℓ 0 ∧
      wordBlockCondEntropy w ℓ ℓ 0 ≤ binaryEntropy (rauzyGammaWord w ℓ) := by
  have _ : IsProbabilityMeasure (blockSampleMeasure w.length ℓ) :=
    isProbabilityMeasure_blockSampleMeasure hℓ
  let U : Fin (w.length - ℓ) → Bool := wordBlockRV w ℓ ℓ
  let V : Fin (w.length - ℓ) → (Fin ℓ → Bool) := fun k r ↦ wordBlockRV w ℓ r.1 k
  have hbounds := condEntropyBase2_bounds_of_bool U V (blockSampleMeasure w.length ℓ)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  dsimp only at hbounds
  have hcomp : (snocBlockEquiv ℓ) ∘ (fun k ↦ (U k, V k)) = wordTupleRV w ℓ 0 ℓ := by
    funext k r
    refine Fin.lastCases ?_ ?_ r
    · simp [snocBlockEquiv, U, wordTupleRV_def]
    · intro j
      simp [snocBlockEquiv, V, wordTupleRV_def]
  have hprob : ∀ (b : Bool) (a : Fin ℓ → Bool),
      ((blockSampleMeasure w.length ℓ).map (fun k ↦ (U k, V k))).real {(b, a)} =
        (InfiniteWord.wordOccurrenceCount (blockToWord a ++ [b]) w : ℝ) /
          ((w.length - ℓ : ℕ) : ℝ) := by
    intro b a
    have hpre : (fun k ↦ (U k, V k)) ⁻¹' ({(b, a)} : Set (Bool × (Fin ℓ → Bool))) =
        wordTupleRV w ℓ 0 ℓ ⁻¹' ({Fin.snoc a b} : Set (Fin (ℓ + 1) → Bool)) := by
      ext k
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h
        have hk : snocBlockEquiv ℓ (U k, V k) = snocBlockEquiv ℓ (b, a) :=
          congrArg (snocBlockEquiv ℓ) h
        have hcompk : snocBlockEquiv ℓ (U k, V k) = wordTupleRV w ℓ 0 ℓ k := congrFun hcomp k
        exact hcompk.symm.trans hk
      · intro h
        have hk : snocBlockEquiv ℓ (U k, V k) = snocBlockEquiv ℓ (b, a) :=
          (congrFun hcomp k).trans h
        exact (snocBlockEquiv ℓ).injective hk
    have hm1 : ((blockSampleMeasure w.length ℓ).map (fun k ↦ (U k, V k))).real {(b, a)} =
        ((blockSampleMeasure w.length ℓ).map (wordTupleRV w ℓ 0 ℓ)).real {Fin.snoc a b} := by
      rw [Measure.real, Measure.real,
        Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
        Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), hpre]
    rw [hm1, wordTupleRV_prob (w := w) hℓ (s := 0) (j := ℓ) (by omega) (Fin.snoc a b)]
    have hslice : wordSlice w 0 (w.length - ℓ + (0 + ℓ)) = w := by
      have heq : w.length - ℓ + (0 + ℓ) = w.length := by omega
      rw [heq, wordSlice_zero_length]
    rw [hslice, blockToWord_snoc_fin]
  have herr_eq : (∑ a : Fin ℓ → Bool,
      min (((blockSampleMeasure w.length ℓ).map (fun k ↦ (U k, V k))).real {(false, a)})
        (((blockSampleMeasure w.length ℓ).map (fun k ↦ (U k, V k))).real {(true, a)})) =
      rauzyGammaWord w ℓ := by
    rw [rauzyGammaWord_eq_sum_min, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hprob false a, hprob true a, min_div_div_right (Nat.cast_nonneg _), ← Nat.cast_min]
  have hcond_eq : condEntropyBase2 U V (blockSampleMeasure w.length ℓ) =
      wordBlockCondEntropy w ℓ ℓ 0 := by
    rw [wordBlockCondEntropy_def]
    congr 1
    funext k r
    simp [V]
  rw [herr_eq, hcond_eq] at hbounds
  exact hbounds

end CondEntropyErrorBounds

/-! ### 2. Liminf/Limsup Composition, Word Reversal, and First Main Theorem -/

section MainPart1

private lemma two_mul_liminf_eq {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hf1 : ∀ n, f n ≤ 1 / 2) :
    2 * liminf f atTop = liminf (fun n ↦ 2 * f n) atTop := by
  have hmono : Monotone (fun r : ℝ ↦ 2 * r) := fun _ _ h ↦ by linarith
  have hcont : ContinuousAt (fun r : ℝ ↦ 2 * r) (liminf f atTop) :=
    (continuous_const.mul continuous_id).continuousAt
  exact hmono.map_liminf_of_continuousAt f hcont (isCoboundedUnder_ge_of_le hf1)
    (isBoundedUnder_ge_of_ge hf0)

private lemma two_mul_limsup_eq {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hf1 : ∀ n, f n ≤ 1 / 2) :
    2 * limsup f atTop = limsup (fun n ↦ 2 * f n) atTop := by
  have hmono : Monotone (fun r : ℝ ↦ 2 * r) := fun _ _ h ↦ by linarith
  have hcont : ContinuousAt (fun r : ℝ ↦ 2 * r) (limsup f atTop) :=
    (continuous_const.mul continuous_id).continuousAt
  exact hmono.map_limsup_of_continuousAt f hcont (isBoundedUnder_le_of_le hf1)
    (isCoboundedUnder_le_of_ge hf0)

private lemma binaryEntropy_liminf_eq {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hf1 : ∀ n, f n ≤ 1 / 2) :
    binaryEntropy (liminf f atTop) = liminf (fun n ↦ binaryEntropy (f n)) atTop := by
  have hmem : liminf f atTop ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨le_liminf_of_le (isCoboundedUnder_ge_of_le hf1) (Eventually.of_forall hf0),
      liminf_le_of_le (isBoundedUnder_ge_of_ge hf0) (fun b hb ↦ by
        obtain ⟨n, hn⟩ := hb.exists
        exact hn.trans (hf1 n))⟩
  rw [← binaryEntropyClamped_eq_of_mem_Icc hmem.1 hmem.2,
    monotone_binaryEntropyClamped.map_liminf_of_continuousAt f
      continuous_binaryEntropyClamped.continuousAt (isCoboundedUnder_ge_of_le hf1)
      (isBoundedUnder_ge_of_ge hf0)]
  refine liminf_congr (Eventually.of_forall fun n ↦ ?_)
  exact binaryEntropyClamped_eq_of_mem_Icc (hf0 n) (hf1 n)

private lemma binaryEntropy_limsup_eq {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hf1 : ∀ n, f n ≤ 1 / 2) :
    binaryEntropy (limsup f atTop) = limsup (fun n ↦ binaryEntropy (f n)) atTop := by
  have hmem : limsup f atTop ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨le_limsup_of_le (isBoundedUnder_le_of_le hf1) (fun b hb ↦ by
        obtain ⟨n, hn⟩ := hb.exists
        exact (hf0 n).trans hn),
      limsup_le_of_le (isCoboundedUnder_le_of_ge hf0) (Eventually.of_forall hf1)⟩
  rw [← binaryEntropyClamped_eq_of_mem_Icc hmem.1 hmem.2,
    monotone_binaryEntropyClamped.map_limsup_of_continuousAt f
      continuous_binaryEntropyClamped.continuousAt (isBoundedUnder_le_of_le hf1)
      (isCoboundedUnder_le_of_ge hf0)]
  refine limsup_congr (Eventually.of_forall fun n ↦ ?_)
  exact binaryEntropyClamped_eq_of_mem_Icc (hf0 n) (hf1 n)

private lemma wordSlice_reverse {w : List Bool} {i j : ℕ} (hij : i ≤ j) (hj : j ≤ w.length) :
    wordSlice w.reverse i j = (wordSlice w (w.length - j) (w.length - i)).reverse := by
  refine List.ext_getElem ?_ fun k hk1 hk2 ↦ ?_
  · rw [wordSlice_length (by simpa using hj), List.length_reverse, wordSlice_length (by omega)]
    omega
  · have hlen1 : (wordSlice w.reverse i j).length = j - i := wordSlice_length (by simpa using hj)
    have hlen2 : (wordSlice w (w.length - j) (w.length - i)).length = j - i := by
      rw [wordSlice_length (by omega)]; omega
    have hk_lt : k < j - i := by simpa [hlen1] using hk1
    rw [getElem_wordSlice hk1, List.getElem_reverse, List.getElem_reverse, getElem_wordSlice]
    congr 1
    rw [hlen2]
    omega

private lemma occ_reverse (u w : List Bool) (hu : 1 ≤ u.length) :
    InfiniteWord.wordOccurrenceCount u.reverse w.reverse =
      InfiniteWord.wordOccurrenceCount u w := by
  rw [occ_eq_card_filter (by simpa using hu), occ_eq_card_filter hu,
    List.length_reverse, List.length_reverse]
  refine Finset.card_bij (fun i _ ↦ w.length - u.length - i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    have hi_le : i + u.length ≤ w.length := by omega
    refine ⟨by omega, ?_⟩
    have hrev := wordSlice_reverse (w := w) (i := i) (j := i + u.length) (by omega) hi_le
    have hrev' : (wordSlice w.reverse i (i + u.length)).reverse =
        wordSlice w (w.length - (i + u.length)) (w.length - i) := by
      rw [hrev, List.reverse_reverse]
    have hcon := congrArg List.reverse hi.2
    rw [List.reverse_reverse, hrev'] at hcon
    have hid1 : w.length - (i + u.length) = w.length - u.length - i := by omega
    have hid2 : w.length - i = w.length - u.length - i + u.length := by omega
    simpa [hid1, hid2] using hcon
  · intro i₁ hi₁ i₂ hi₂ h
    simp only [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    refine ⟨w.length - u.length - j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩,
      by omega⟩
    have hrev := wordSlice_reverse (w := w) (i := w.length - u.length - j)
      (j := w.length - u.length - j + u.length) (by omega) (by omega)
    have hid1 : w.length - (w.length - u.length - j + u.length) = j := by omega
    have hid2 : w.length - (w.length - u.length - j) = j + u.length := by omega
    rw [hrev, hid1, hid2, hj.2]

private lemma blockToWord_reverse {ℓ : ℕ} (a : Fin ℓ → Bool) :
    (blockToWord a).reverse = blockToWord (fun k : Fin ℓ ↦ a k.rev) := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  have hilt : i < ℓ := by simpa using hi1
  rw [List.getElem_reverse]
  simp only [blockToWord_def, List.getElem_ofFn, List.length_ofFn]
  congr 1
  ext
  simp
  omega

private lemma rauzyBetaWord_eq_rauzyGammaWord_reverse (w : List Bool) (ℓ : ℕ) :
    rauzyBetaWord w ℓ = rauzyGammaWord w.reverse ℓ := by
  rw [rauzyBetaWord_eq_sum_min, rauzyGammaWord_eq_sum_min, List.length_reverse]
  congr 1
  let e : (Fin ℓ → Bool) ≃ (Fin ℓ → Bool) :=
    { toFun := fun a k ↦ a k.rev
      invFun := fun a k ↦ a k.rev
      left_inv := fun a ↦ by funext k; simp
      right_inv := fun a ↦ by funext k; simp }
  conv_lhs => rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hrev_ea : (blockToWord (e a)).reverse = blockToWord a := by
    have h1 := blockToWord_reverse a
    have h2 : blockToWord (e a) = (blockToWord a).reverse := h1.symm
    rw [h2, List.reverse_reverse]
  have hrev0' : (false :: blockToWord (e a)).reverse = blockToWord a ++ [false] := by
    rw [List.reverse_cons, hrev_ea]
  have hrev1' : (true :: blockToWord (e a)).reverse = blockToWord a ++ [true] := by
    rw [List.reverse_cons, hrev_ea]
  have h0' := (occ_reverse (false :: blockToWord (e a)) w (by simp)).symm
  have h1' := (occ_reverse (true :: blockToWord (e a)) w (by simp)).symm
  rw [hrev0'] at h0'
  rw [hrev1'] at h1'
  rw [h0', h1']

private lemma blockEntropyWord_reverse (w : List Bool) (k : ℕ) :
    blockEntropyWord w.reverse k = blockEntropyWord w k := by
  cases k with
  | zero =>
    simp [blockEntropyWord_def]
  | succ m =>
    rw [blockEntropyWord_def, blockEntropyWord_def]
    congr 1
    let e : (Fin (m + 1) → Bool) ≃ (Fin (m + 1) → Bool) :=
      { toFun := fun a j ↦ a j.rev
        invFun := fun a j ↦ a j.rev
        left_inv := fun a ↦ by funext j; simp
        right_inv := fun a ↦ by funext j; simp }
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hrev_ea : (blockToWord (e a)).reverse = blockToWord a := by
      have h1 : blockToWord (e a) = (blockToWord a).reverse := (blockToWord_reverse a).symm
      rw [h1, List.reverse_reverse]
    have hocc : InfiniteWord.wordOccurrenceCount (blockToWord a) w.reverse =
        InfiniteWord.wordOccurrenceCount (blockToWord (e a)) w := by
      rw [← hrev_ea]
      exact occ_reverse (blockToWord (e a)) w (by simp)
    congr 1
    rw [blockFreq_def, blockFreq_def, List.length_reverse, blockToWord_length, blockToWord_length,
      hocc]

private lemma upperRauzyGamma_eq_liminf (x : ℕ → Bool) :
    upperRauzyGamma x = liminf (fun ℓ ↦ upperRauzyGammaLen ℓ x) atTop := rfl

private lemma upperCondBlockEntropy_eq_liminf_len (x : ℕ → Bool) :
    upperCondBlockEntropy x = liminf (fun ℓ ↦ upperCondBlockEntropyLen ℓ x) atTop :=
  (tendsto_upperCondBlockEntropyLen x).liminf_eq.symm

private lemma rauzyGamma_bounds_cond (x : ℕ → Bool) :
    (2 * lowerRauzyGamma x ≤ lowerCondBlockEntropy x ∧
      lowerCondBlockEntropy x ≤ binaryEntropy (lowerRauzyGamma x)) ∧
    (2 * upperRauzyGamma x ≤ upperCondBlockEntropy x ∧
      upperCondBlockEntropy x ≤ binaryEntropy (upperRauzyGamma x)) := by
  have hlow_len : ∀ ℓ ≥ 1,
      2 * lowerRauzyGammaLen ℓ x ≤ lowerCondBlockEntropyLen ℓ x ∧
        lowerCondBlockEntropyLen ℓ x ≤ binaryEntropy (lowerRauzyGammaLen ℓ x) := by
    intro ℓ hℓ
    have hf0 : ∀ n, 0 ≤ rauzyGammaWord (List.infPrefix x n) ℓ :=
      fun n ↦ rauzyGammaWord_nonneg _ ℓ
    have hf1 : ∀ n, rauzyGammaWord (List.infPrefix x n) ℓ ≤ 1 / 2 :=
      fun n ↦ rauzyGammaWord_le_half _ ℓ
    have hg0 : ∀ n, 0 ≤ wordBlockCondEntropy (List.infPrefix x n) ℓ ℓ 0 :=
      fun n ↦ (wordBlockCondEntropy_bounds _ ℓ ℓ 0).1
    have hg1 : ∀ n, wordBlockCondEntropy (List.infPrefix x n) ℓ ℓ 0 ≤ 1 :=
      fun n ↦ (wordBlockCondEntropy_bounds _ ℓ ℓ 0).2
    have hev1 : ∀ᶠ n : ℕ in atTop,
        2 * rauzyGammaWord (List.infPrefix x n) ℓ ≤
          wordBlockCondEntropy (List.infPrefix x n) ℓ ℓ 0 :=
      eventually_atTop.2 ⟨ℓ + 1, fun n hn ↦
        (rauzyGammaWord_condEntropy_bounds (w := List.infPrefix x n) (by simp; omega)).1⟩
    have hev2 : ∀ᶠ n : ℕ in atTop,
        wordBlockCondEntropy (List.infPrefix x n) ℓ ℓ 0 ≤
          binaryEntropy (rauzyGammaWord (List.infPrefix x n) ℓ) :=
      eventually_atTop.2 ⟨ℓ + 1, fun n hn ↦
        (rauzyGammaWord_condEntropy_bounds (w := List.infPrefix x n) (by simp; omega)).2⟩
    refine ⟨?_, ?_⟩
    · rw [lowerRauzyGammaLen_def, two_mul_liminf_eq hf0 hf1, lowerCondBlockEntropyLen_def]
      exact liminf_le_liminf hev1
        (isBoundedUnder_ge_of_ge (C := 0) fun n ↦ by linarith [hf0 n])
        (isCoboundedUnder_ge_of_le hg1)
    · rw [lowerCondBlockEntropyLen_def, lowerRauzyGammaLen_def, binaryEntropy_liminf_eq hf0 hf1]
      exact liminf_le_liminf hev2
        (isBoundedUnder_ge_of_ge hg0)
        (isCoboundedUnder_ge_of_le (C := 1) fun n ↦ binaryEntropy_le_one _)
  have hup_len : ∀ ℓ ≥ 1,
      2 * upperRauzyGammaLen ℓ x ≤ upperCondBlockEntropyLen ℓ x ∧
        upperCondBlockEntropyLen ℓ x ≤ binaryEntropy (upperRauzyGammaLen ℓ x) := by
    intro ℓ hℓ
    have hf0 : ∀ n, 0 ≤ rauzyGammaWord (List.infPrefix x n) ℓ :=
      fun n ↦ rauzyGammaWord_nonneg _ ℓ
    have hf1 : ∀ n, rauzyGammaWord (List.infPrefix x n) ℓ ≤ 1 / 2 :=
      fun n ↦ rauzyGammaWord_le_half _ ℓ
    have hg0 : ∀ n, 0 ≤ wordBlockCondEntropy (List.infPrefix x n) ℓ ℓ 0 :=
      fun n ↦ (wordBlockCondEntropy_bounds _ ℓ ℓ 0).1
    have hg1 : ∀ n, wordBlockCondEntropy (List.infPrefix x n) ℓ ℓ 0 ≤ 1 :=
      fun n ↦ (wordBlockCondEntropy_bounds _ ℓ ℓ 0).2
    have hev1 : ∀ᶠ n : ℕ in atTop,
        2 * rauzyGammaWord (List.infPrefix x n) ℓ ≤
          wordBlockCondEntropy (List.infPrefix x n) ℓ ℓ 0 :=
      eventually_atTop.2 ⟨ℓ + 1, fun n hn ↦
        (rauzyGammaWord_condEntropy_bounds (w := List.infPrefix x n) (by simp; omega)).1⟩
    have hev2 : ∀ᶠ n : ℕ in atTop,
        wordBlockCondEntropy (List.infPrefix x n) ℓ ℓ 0 ≤
          binaryEntropy (rauzyGammaWord (List.infPrefix x n) ℓ) :=
      eventually_atTop.2 ⟨ℓ + 1, fun n hn ↦
        (rauzyGammaWord_condEntropy_bounds (w := List.infPrefix x n) (by simp; omega)).2⟩
    refine ⟨?_, ?_⟩
    · rw [upperRauzyGammaLen_def, two_mul_limsup_eq hf0 hf1, upperCondBlockEntropyLen_def]
      exact limsup_le_limsup hev1
        (isCoboundedUnder_le_of_ge (C := 0) fun n ↦ by linarith [hf0 n])
        (isBoundedUnder_le_of_le hg1)
    · rw [upperCondBlockEntropyLen_def, upperRauzyGammaLen_def, binaryEntropy_limsup_eq hf0 hf1]
      exact limsup_le_limsup hev2
        (isCoboundedUnder_le_of_ge hg0)
        (isBoundedUnder_le_of_le (C := 1) fun n ↦ binaryEntropy_le_one _)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have hf0 : ∀ ℓ, 0 ≤ lowerRauzyGammaLen ℓ x := fun ℓ ↦ (lowerRauzyGammaLen_bounds ℓ x).1
    have hf1 : ∀ ℓ, lowerRauzyGammaLen ℓ x ≤ 1 / 2 :=
      fun ℓ ↦ (lowerRauzyGammaLen_bounds ℓ x).2.1.trans (lowerRauzyGammaLen_bounds ℓ x).2.2
    have hg1 : ∀ ℓ, lowerCondBlockEntropyLen ℓ x ≤ 1 :=
      fun ℓ ↦ (lowerCondBlockEntropyLen_bounds ℓ x).2.1.trans
        (lowerCondBlockEntropyLen_bounds ℓ x).2.2
    rw [lowerRauzyGamma_def, two_mul_liminf_eq hf0 hf1, lowerCondBlockEntropy_def]
    exact liminf_le_liminf (eventually_atTop.2 ⟨1, fun ℓ hℓ ↦ (hlow_len ℓ hℓ).1⟩)
      (isBoundedUnder_ge_of_ge (C := 0) fun ℓ ↦ by linarith [hf0 ℓ])
      (isCoboundedUnder_ge_of_le hg1)
  · have hf0 : ∀ ℓ, 0 ≤ lowerRauzyGammaLen ℓ x := fun ℓ ↦ (lowerRauzyGammaLen_bounds ℓ x).1
    have hf1 : ∀ ℓ, lowerRauzyGammaLen ℓ x ≤ 1 / 2 :=
      fun ℓ ↦ (lowerRauzyGammaLen_bounds ℓ x).2.1.trans (lowerRauzyGammaLen_bounds ℓ x).2.2
    have hg0 : ∀ ℓ, 0 ≤ lowerCondBlockEntropyLen ℓ x :=
      fun ℓ ↦ (lowerCondBlockEntropyLen_bounds ℓ x).1
    rw [lowerCondBlockEntropy_def, lowerRauzyGamma_def, binaryEntropy_liminf_eq hf0 hf1]
    exact liminf_le_liminf (eventually_atTop.2 ⟨1, fun ℓ hℓ ↦ (hlow_len ℓ hℓ).2⟩)
      (isBoundedUnder_ge_of_ge hg0)
      (isCoboundedUnder_ge_of_le (C := 1) fun ℓ ↦ binaryEntropy_le_one _)
  · have hf0 : ∀ ℓ, 0 ≤ upperRauzyGammaLen ℓ x :=
      fun ℓ ↦ (lowerRauzyGammaLen_bounds ℓ x).1.trans (lowerRauzyGammaLen_bounds ℓ x).2.1
    have hf1 : ∀ ℓ, upperRauzyGammaLen ℓ x ≤ 1 / 2 :=
      fun ℓ ↦ (lowerRauzyGammaLen_bounds ℓ x).2.2
    have hg1 : ∀ ℓ, upperCondBlockEntropyLen ℓ x ≤ 1 :=
      fun ℓ ↦ (lowerCondBlockEntropyLen_bounds ℓ x).2.2
    rw [upperRauzyGamma_eq_liminf, two_mul_liminf_eq hf0 hf1, upperCondBlockEntropy_eq_liminf_len]
    exact liminf_le_liminf (eventually_atTop.2 ⟨1, fun ℓ hℓ ↦ (hup_len ℓ hℓ).1⟩)
      (isBoundedUnder_ge_of_ge (C := 0) fun ℓ ↦ by linarith [hf0 ℓ])
      (isCoboundedUnder_ge_of_le hg1)
  · have hf0 : ∀ ℓ, 0 ≤ upperRauzyGammaLen ℓ x :=
      fun ℓ ↦ (lowerRauzyGammaLen_bounds ℓ x).1.trans (lowerRauzyGammaLen_bounds ℓ x).2.1
    have hf1 : ∀ ℓ, upperRauzyGammaLen ℓ x ≤ 1 / 2 :=
      fun ℓ ↦ (lowerRauzyGammaLen_bounds ℓ x).2.2
    have hg0 : ∀ ℓ, 0 ≤ upperCondBlockEntropyLen ℓ x :=
      fun ℓ ↦ (lowerCondBlockEntropyLen_bounds ℓ x).1.trans
        (lowerCondBlockEntropyLen_bounds ℓ x).2.1
    rw [upperCondBlockEntropy_eq_liminf_len, upperRauzyGamma_eq_liminf,
      binaryEntropy_liminf_eq hf0 hf1]
    exact liminf_le_liminf (eventually_atTop.2 ⟨1, fun ℓ hℓ ↦ (hup_len ℓ hℓ).2⟩)
      (isBoundedUnder_ge_of_ge hg0)
      (isCoboundedUnder_ge_of_le (C := 1) fun ℓ ↦ binaryEntropy_le_one _)

private lemma beta_word_sandwich_ge {w : List Bool} {ℓ N₀ : ℕ} {ε : ℝ}
    (hN₀_gt : ℓ < N₀)
    (hN₀ : ∀ u : List Bool, N₀ ≤ u.length →
      wordBlockCondEntropy u ℓ ℓ 0 - ε ≤ blockEntropyWord u (ℓ + 1))
    (hw : N₀ ≤ w.length) :
    2 * rauzyBetaWord w ℓ ≤ blockEntropyWord w (ℓ + 1) + ε := by
  have hlen : ℓ < w.reverse.length := by rw [List.length_reverse]; exact hN₀_gt.trans_le hw
  have hge := hN₀ w.reverse (by simpa using hw)
  have hsand := rauzyGammaWord_condEntropy_bounds hlen
  rw [← rauzyBetaWord_eq_rauzyGammaWord_reverse] at hsand
  rw [blockEntropyWord_reverse] at hge
  linarith

private lemma beta_word_sandwich_le {w : List Bool} {ℓ ℓ' N₀ : ℕ} {ε : ℝ}
    (hN₀_gt : ℓ' < N₀)
    (hN₀ : ∀ u : List Bool, N₀ ≤ u.length →
      blockEntropyWord u (ℓ' + 1) ≤
        wordBlockCondEntropy u ℓ ℓ 0 + (ℓ : ℝ) / ((ℓ' + 1 : ℕ) : ℝ) + ε)
    (hℓℓ' : ℓ ≤ ℓ') (hw : N₀ ≤ w.length) :
    blockEntropyWord w (ℓ' + 1) ≤
      binaryEntropy (rauzyBetaWord w ℓ) + (ℓ : ℝ) / ((ℓ' + 1 : ℕ) : ℝ) + ε := by
  have hlen' : ℓ' < w.reverse.length := by rw [List.length_reverse]; exact hN₀_gt.trans_le hw
  have hlen : ℓ < w.reverse.length := hℓℓ'.trans_lt hlen'
  have hle := hN₀ w.reverse (by simpa using hw)
  have hsand := rauzyGammaWord_condEntropy_bounds hlen
  rw [← rauzyBetaWord_eq_rauzyGammaWord_reverse] at hsand
  rw [blockEntropyWord_reverse] at hle
  linarith

private lemma lowerRauzyBeta_le_lowerBlockEntropy (x : ℕ → Bool) :
    2 * lowerRauzyBeta x ≤ lowerBlockEntropy x := by
  have hlen : ∀ ℓ : ℕ, 2 * lowerRauzyBetaLen ℓ x ≤ lowerBlockEntropyLen (ℓ + 1) x := by
    intro ℓ
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N₀, hN₀_gt, hN₀⟩ := exists_threshold_blockEntropyWord_ge_cond ℓ hε
    have hf0 : ∀ n, 0 ≤ rauzyBetaWord (List.infPrefix x n) ℓ :=
      fun n ↦ rauzyBetaWord_nonneg _ ℓ
    have hf1 : ∀ n, rauzyBetaWord (List.infPrefix x n) ℓ ≤ 1 / 2 :=
      fun n ↦ rauzyBetaWord_le_half _ ℓ
    have hg0 : ∀ n, 0 ≤ blockEntropyWord (List.infPrefix x n) (ℓ + 1) :=
      fun n ↦ (blockEntropyWord_bounds _ (ℓ + 1)).1
    have hg1 : ∀ n, blockEntropyWord (List.infPrefix x n) (ℓ + 1) ≤ 1 :=
      fun n ↦ (blockEntropyWord_bounds _ (ℓ + 1)).2
    have hev : ∀ᶠ n : ℕ in atTop,
        2 * rauzyBetaWord (List.infPrefix x n) ℓ ≤
          blockEntropyWord (List.infPrefix x n) (ℓ + 1) + ε :=
      eventually_atTop.2 ⟨N₀, fun n hn ↦
        beta_word_sandwich_ge hN₀_gt hN₀ (by simpa using hn)⟩
    calc 2 * lowerRauzyBetaLen ℓ x
        = liminf (fun n ↦ 2 * rauzyBetaWord (List.infPrefix x n) ℓ) atTop := by
          rw [lowerRauzyBetaLen_def, two_mul_liminf_eq hf0 hf1]
      _ ≤ liminf (fun n ↦ blockEntropyWord (List.infPrefix x n) (ℓ + 1) + ε) atTop :=
          liminf_le_liminf hev
            (isBoundedUnder_ge_of_ge (C := 0) fun n ↦ by linarith [hf0 n])
            (isCoboundedUnder_ge_of_le (C := 1 + ε) fun n ↦ by linarith [hg1 n])
      _ = lowerBlockEntropyLen (ℓ + 1) x + ε := by
          rw [lowerBlockEntropyLen_def, liminf_add_const atTop _ ε
            (isCoboundedUnder_ge_of_le hg1) (isBoundedUnder_ge_of_ge hg0)]
  have ht_lhs : Tendsto (fun ℓ ↦ 2 * lowerRauzyBetaLen ℓ x) atTop (nhds (2 * lowerRauzyBeta x)) :=
    (tendsto_lowerRauzyBetaLen x).const_mul 2
  have ht_rhs : Tendsto (fun ℓ ↦ lowerBlockEntropyLen (ℓ + 1) x) atTop
      (nhds (lowerBlockEntropy x)) :=
    (tendsto_lowerBlockEntropyLen x).comp (tendsto_add_atTop_nat 1)
  exact le_of_tendsto_of_tendsto' ht_lhs ht_rhs hlen

private lemma upperRauzyBeta_le_upperBlockEntropy (x : ℕ → Bool) :
    2 * upperRauzyBeta x ≤ upperBlockEntropy x := by
  have hlen : ∀ ℓ : ℕ, 2 * upperRauzyBetaLen ℓ x ≤ upperBlockEntropyLen (ℓ + 1) x := by
    intro ℓ
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N₀, hN₀_gt, hN₀⟩ := exists_threshold_blockEntropyWord_ge_cond ℓ hε
    have hf0 : ∀ n, 0 ≤ rauzyBetaWord (List.infPrefix x n) ℓ :=
      fun n ↦ rauzyBetaWord_nonneg _ ℓ
    have hf1 : ∀ n, rauzyBetaWord (List.infPrefix x n) ℓ ≤ 1 / 2 :=
      fun n ↦ rauzyBetaWord_le_half _ ℓ
    have hg0 : ∀ n, 0 ≤ blockEntropyWord (List.infPrefix x n) (ℓ + 1) :=
      fun n ↦ (blockEntropyWord_bounds _ (ℓ + 1)).1
    have hg1 : ∀ n, blockEntropyWord (List.infPrefix x n) (ℓ + 1) ≤ 1 :=
      fun n ↦ (blockEntropyWord_bounds _ (ℓ + 1)).2
    have hev : ∀ᶠ n : ℕ in atTop,
        2 * rauzyBetaWord (List.infPrefix x n) ℓ ≤
          blockEntropyWord (List.infPrefix x n) (ℓ + 1) + ε :=
      eventually_atTop.2 ⟨N₀, fun n hn ↦
        beta_word_sandwich_ge hN₀_gt hN₀ (by simpa using hn)⟩
    calc 2 * upperRauzyBetaLen ℓ x
        = limsup (fun n ↦ 2 * rauzyBetaWord (List.infPrefix x n) ℓ) atTop := by
          rw [upperRauzyBetaLen_def, two_mul_limsup_eq hf0 hf1]
      _ ≤ limsup (fun n ↦ blockEntropyWord (List.infPrefix x n) (ℓ + 1) + ε) atTop :=
          limsup_le_limsup hev
            (isCoboundedUnder_le_of_ge (C := 0) fun n ↦ by linarith [hf0 n])
            (isBoundedUnder_le_of_le (C := 1 + ε) fun n ↦ by linarith [hg1 n])
      _ = upperBlockEntropyLen (ℓ + 1) x + ε := by
          rw [upperBlockEntropyLen_def, limsup_add_const atTop _ ε
            (isBoundedUnder_le_of_le hg1) (isCoboundedUnder_le_of_ge hg0)]
  have ht_lhs : Tendsto (fun ℓ ↦ 2 * upperRauzyBetaLen ℓ x) atTop (nhds (2 * upperRauzyBeta x)) :=
    (tendsto_upperRauzyBetaLen x).const_mul 2
  have ht_rhs : Tendsto (fun ℓ ↦ upperBlockEntropyLen (ℓ + 1) x) atTop
      (nhds (upperBlockEntropy x)) :=
    (tendsto_upperBlockEntropyLen x).comp (tendsto_add_atTop_nat 1)
  exact le_of_tendsto_of_tendsto' ht_lhs ht_rhs hlen

private lemma lowerBlockEntropy_le_binaryEntropy_lowerRauzyBeta (x : ℕ → Bool) :
    lowerBlockEntropy x ≤ binaryEntropy (lowerRauzyBeta x) := by
  have hlen : ∀ {ℓ ℓ' : ℕ}, 1 ≤ ℓ → ℓ ≤ ℓ' →
      lowerBlockEntropyLen (ℓ' + 1) x ≤
        binaryEntropy (lowerRauzyBetaLen ℓ x) + (ℓ : ℝ) / ((ℓ' + 1 : ℕ) : ℝ) := by
    intro ℓ ℓ' hℓ hℓℓ'
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N₀, hN₀_gt, hN₀⟩ := exists_threshold_blockEntropyWord_le_cond hℓ hℓℓ' hε
    let c : ℝ := (ℓ : ℝ) / ((ℓ' + 1 : ℕ) : ℝ) + ε
    have hf0 : ∀ n, 0 ≤ rauzyBetaWord (List.infPrefix x n) ℓ :=
      fun n ↦ rauzyBetaWord_nonneg _ ℓ
    have hf1 : ∀ n, rauzyBetaWord (List.infPrefix x n) ℓ ≤ 1 / 2 :=
      fun n ↦ rauzyBetaWord_le_half _ ℓ
    have hg0 : ∀ n, 0 ≤ blockEntropyWord (List.infPrefix x n) (ℓ' + 1) :=
      fun n ↦ (blockEntropyWord_bounds _ (ℓ' + 1)).1
    have hb0 : ∀ n, 0 ≤ binaryEntropy (rauzyBetaWord (List.infPrefix x n) ℓ) :=
      fun n ↦ binaryEntropy_nonneg (hf0 n) ((hf1 n).trans (by norm_num))
    have hb1 : ∀ n, binaryEntropy (rauzyBetaWord (List.infPrefix x n) ℓ) ≤ 1 :=
      fun n ↦ binaryEntropy_le_one _
    have hev : ∀ᶠ n : ℕ in atTop,
        blockEntropyWord (List.infPrefix x n) (ℓ' + 1) ≤
          binaryEntropy (rauzyBetaWord (List.infPrefix x n) ℓ) + c :=
      eventually_atTop.2 ⟨N₀, fun n hn ↦ by
        have h :=
          beta_word_sandwich_le hN₀_gt hN₀ hℓℓ' (w := List.infPrefix x n) (by simpa using hn)
        dsimp only [c]
        linarith⟩
    calc lowerBlockEntropyLen (ℓ' + 1) x
        ≤ liminf (fun n ↦ binaryEntropy (rauzyBetaWord (List.infPrefix x n) ℓ) + c) atTop := by
          rw [lowerBlockEntropyLen_def]
          exact liminf_le_liminf hev (isBoundedUnder_ge_of_ge hg0)
            (isCoboundedUnder_ge_of_le (C := 1 + c) fun n ↦ by linarith [hb1 n])
      _ = liminf (fun n ↦ binaryEntropy (rauzyBetaWord (List.infPrefix x n) ℓ)) atTop + c :=
          liminf_add_const atTop _ c (isCoboundedUnder_ge_of_le hb1) (isBoundedUnder_ge_of_ge hb0)
      _ = binaryEntropy (lowerRauzyBetaLen ℓ x) + (ℓ : ℝ) / ((ℓ' + 1 : ℕ) : ℝ) + ε := by
          rw [← binaryEntropy_liminf_eq hf0 hf1, ← lowerRauzyBetaLen_def]
          dsimp only [c]
          ring
  have hℓ_bound : ∀ ℓ : ℕ, 1 ≤ ℓ →
      lowerBlockEntropy x ≤ binaryEntropy (lowerRauzyBetaLen ℓ x) := by
    intro ℓ hℓ
    have ht_lhs : Tendsto (fun ℓ' ↦ lowerBlockEntropyLen (ℓ' + 1) x) atTop
        (nhds (lowerBlockEntropy x)) :=
      (tendsto_lowerBlockEntropyLen x).comp (tendsto_add_atTop_nat 1)
    have ht_div : Tendsto (fun ℓ' : ℕ ↦ (ℓ : ℝ) / ((ℓ' + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
      have hden : Tendsto (fun ℓ' : ℕ ↦ (ℓ' : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa [Nat.cast_add, Nat.cast_one] using tendsto_const_nhds.div_atTop hden
    have ht_rhs : Tendsto (fun ℓ' ↦
        binaryEntropy (lowerRauzyBetaLen ℓ x) + (ℓ : ℝ) / ((ℓ' + 1 : ℕ) : ℝ)) atTop
        (nhds (binaryEntropy (lowerRauzyBetaLen ℓ x))) := by
      simpa only [add_zero] using tendsto_const_nhds.add ht_div
    exact le_of_tendsto_of_tendsto' ht_lhs ht_rhs fun ℓ' ↦ by
      by_cases hle : ℓ ≤ ℓ'
      · exact hlen hℓ hle
      · have h1 : lowerBlockEntropyLen (ℓ' + 1) x ≤ 1 :=
          (lowerBlockEntropyLen_bounds _ x).2.1.trans (lowerBlockEntropyLen_bounds _ x).2.2
        have hpos : (1 : ℝ) ≤ (ℓ : ℝ) / ((ℓ' + 1 : ℕ) : ℝ) := by
          have hden_pos : (0 : ℝ) < ((ℓ' + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos ℓ')
          rw [one_le_div hden_pos]
          exact_mod_cast (by omega : ℓ' + 1 ≤ ℓ)
        have hbin_nn : 0 ≤ binaryEntropy (lowerRauzyBetaLen ℓ x) :=
          binaryEntropy_nonneg (lowerRauzyBetaLen_bounds ℓ x).1
            (((lowerRauzyBetaLen_bounds ℓ x).2.1.trans (lowerRauzyBetaLen_bounds ℓ x).2.2).trans
              (by norm_num))
        linarith
  have ht_bin : Tendsto (fun ℓ ↦ binaryEntropy (lowerRauzyBetaLen ℓ x)) atTop
      (nhds (binaryEntropy (lowerRauzyBeta x))) :=
    binaryEntropy_continuous.continuousAt.tendsto.comp (tendsto_lowerRauzyBetaLen x)
  exact ge_of_tendsto ht_bin (eventually_atTop.2 ⟨1, fun ℓ hℓ ↦ hℓ_bound ℓ hℓ⟩)

private lemma upperBlockEntropy_le_binaryEntropy_upperRauzyBeta (x : ℕ → Bool) :
    upperBlockEntropy x ≤ binaryEntropy (upperRauzyBeta x) := by
  have hlen : ∀ {ℓ ℓ' : ℕ}, 1 ≤ ℓ → ℓ ≤ ℓ' →
      upperBlockEntropyLen (ℓ' + 1) x ≤
        binaryEntropy (upperRauzyBetaLen ℓ x) + (ℓ : ℝ) / ((ℓ' + 1 : ℕ) : ℝ) := by
    intro ℓ ℓ' hℓ hℓℓ'
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N₀, hN₀_gt, hN₀⟩ := exists_threshold_blockEntropyWord_le_cond hℓ hℓℓ' hε
    let c : ℝ := (ℓ : ℝ) / ((ℓ' + 1 : ℕ) : ℝ) + ε
    have hf0 : ∀ n, 0 ≤ rauzyBetaWord (List.infPrefix x n) ℓ :=
      fun n ↦ rauzyBetaWord_nonneg _ ℓ
    have hf1 : ∀ n, rauzyBetaWord (List.infPrefix x n) ℓ ≤ 1 / 2 :=
      fun n ↦ rauzyBetaWord_le_half _ ℓ
    have hg0 : ∀ n, 0 ≤ blockEntropyWord (List.infPrefix x n) (ℓ' + 1) :=
      fun n ↦ (blockEntropyWord_bounds _ (ℓ' + 1)).1
    have hb0 : ∀ n, 0 ≤ binaryEntropy (rauzyBetaWord (List.infPrefix x n) ℓ) :=
      fun n ↦ binaryEntropy_nonneg (hf0 n) ((hf1 n).trans (by norm_num))
    have hb1 : ∀ n, binaryEntropy (rauzyBetaWord (List.infPrefix x n) ℓ) ≤ 1 :=
      fun n ↦ binaryEntropy_le_one _
    have hev : ∀ᶠ n : ℕ in atTop,
        blockEntropyWord (List.infPrefix x n) (ℓ' + 1) ≤
          binaryEntropy (rauzyBetaWord (List.infPrefix x n) ℓ) + c :=
      eventually_atTop.2 ⟨N₀, fun n hn ↦ by
        have h :=
          beta_word_sandwich_le hN₀_gt hN₀ hℓℓ' (w := List.infPrefix x n) (by simpa using hn)
        dsimp only [c]
        linarith⟩
    calc upperBlockEntropyLen (ℓ' + 1) x
        ≤ limsup (fun n ↦ binaryEntropy (rauzyBetaWord (List.infPrefix x n) ℓ) + c) atTop := by
          rw [upperBlockEntropyLen_def]
          exact limsup_le_limsup hev (isCoboundedUnder_le_of_ge hg0)
            (isBoundedUnder_le_of_le (C := 1 + c) fun n ↦ by linarith [hb1 n])
      _ = limsup (fun n ↦ binaryEntropy (rauzyBetaWord (List.infPrefix x n) ℓ)) atTop + c :=
          limsup_add_const atTop _ c (isBoundedUnder_le_of_le hb1) (isCoboundedUnder_le_of_ge hb0)
      _ = binaryEntropy (upperRauzyBetaLen ℓ x) + (ℓ : ℝ) / ((ℓ' + 1 : ℕ) : ℝ) + ε := by
          rw [← binaryEntropy_limsup_eq hf0 hf1, ← upperRauzyBetaLen_def]
          dsimp only [c]
          ring
  have hℓ_bound : ∀ ℓ : ℕ, 1 ≤ ℓ →
      upperBlockEntropy x ≤ binaryEntropy (upperRauzyBetaLen ℓ x) := by
    intro ℓ hℓ
    have ht_lhs : Tendsto (fun ℓ' ↦ upperBlockEntropyLen (ℓ' + 1) x) atTop
        (nhds (upperBlockEntropy x)) :=
      (tendsto_upperBlockEntropyLen x).comp (tendsto_add_atTop_nat 1)
    have ht_div : Tendsto (fun ℓ' : ℕ ↦ (ℓ : ℝ) / ((ℓ' + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
      have hden : Tendsto (fun ℓ' : ℕ ↦ (ℓ' : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa [Nat.cast_add, Nat.cast_one] using tendsto_const_nhds.div_atTop hden
    have ht_rhs : Tendsto (fun ℓ' ↦
        binaryEntropy (upperRauzyBetaLen ℓ x) + (ℓ : ℝ) / ((ℓ' + 1 : ℕ) : ℝ)) atTop
        (nhds (binaryEntropy (upperRauzyBetaLen ℓ x))) := by
      simpa only [add_zero] using tendsto_const_nhds.add ht_div
    exact le_of_tendsto_of_tendsto' ht_lhs ht_rhs fun ℓ' ↦ by
      by_cases hle : ℓ ≤ ℓ'
      · exact hlen hℓ hle
      · have h1 : upperBlockEntropyLen (ℓ' + 1) x ≤ 1 :=
          (lowerBlockEntropyLen_bounds _ x).2.2
        have hpos : (1 : ℝ) ≤ (ℓ : ℝ) / ((ℓ' + 1 : ℕ) : ℝ) := by
          have hden_pos : (0 : ℝ) < ((ℓ' + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos ℓ')
          rw [one_le_div hden_pos]
          exact_mod_cast (by omega : ℓ' + 1 ≤ ℓ)
        have hbin_nn : 0 ≤ binaryEntropy (upperRauzyBetaLen ℓ x) :=
          binaryEntropy_nonneg
            ((lowerRauzyBetaLen_bounds ℓ x).1.trans (lowerRauzyBetaLen_bounds ℓ x).2.1)
            ((lowerRauzyBetaLen_bounds ℓ x).2.2.trans (by norm_num))
        linarith
  have ht_bin : Tendsto (fun ℓ ↦ binaryEntropy (upperRauzyBetaLen ℓ x)) atTop
      (nhds (binaryEntropy (upperRauzyBeta x))) :=
    binaryEntropy_continuous.continuousAt.tendsto.comp (tendsto_upperRauzyBetaLen x)
  exact ge_of_tendsto ht_bin (eventually_atTop.2 ⟨1, fun ℓ hℓ ↦ hℓ_bound ℓ hℓ⟩)

/-- Bounds relating Rauzy complexity and non-aligned block entropy
(`Theorem~\ref{thm:main}`, item 1). -/
theorem thm_main_part1 (x : ℕ → Bool) :
    (2 * lowerRauzyGamma x ≤ lowerBlockEntropy x ∧
      lowerBlockEntropy x ≤ binaryEntropy (lowerRauzyGamma x)) ∧
    (2 * upperRauzyGamma x ≤ upperBlockEntropy x ∧
      upperBlockEntropy x ≤ binaryEntropy (upperRauzyGamma x)) ∧
    (2 * lowerRauzyBeta x ≤ lowerBlockEntropy x ∧
      lowerBlockEntropy x ≤ binaryEntropy (lowerRauzyBeta x)) ∧
    (2 * upperRauzyBeta x ≤ upperBlockEntropy x ∧
      upperBlockEntropy x ≤ binaryEntropy (upperRauzyBeta x)) := by
  have hg := rauzyGamma_bounds_cond x
  rw [← thm_hc_equals_h_lower x, ← thm_hc_equals_h_upper x] at hg
  exact ⟨hg.1, hg.2,
    ⟨lowerRauzyBeta_le_lowerBlockEntropy x, lowerBlockEntropy_le_binaryEntropy_lowerRauzyBeta x⟩,
    ⟨upperRauzyBeta_le_upperBlockEntropy x, upperBlockEntropy_le_binaryEntropy_upperRauzyBeta x⟩⟩

end MainPart1

end Papers.arxiv_2406_18383
